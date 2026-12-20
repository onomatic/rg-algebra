import RGAlgebra.Forward
import RGAlgebra.SpecFamily
import Std.WP

/-!
# Programs under a rely, for Lean's `vcgen`

A prototype: programs under a rely `r`, guaranteeing `g` (`RGProg C r g`), given a weakest
precondition interpretation in Lean's program logic `Std.WP`, so that Lean's own `vcgen`
generates their verification conditions, and `grind` closes them.

The assertions are relations between the initial state and the current one, `α → α → Prop`.
The weakest precondition of `m` for `Q` relates the pairs `(s, t)` from which, under the rely
and guarantee, running `m` ends related by `Q` (`RGProg.rwp`): `rgt r g {(s, t)}` is below the
weakest precondition, in the algebra, of the specification `Q` stands for. A relation stands for
the join of the specifications of its pairs (`RGProg.embed`): `rgt r g` of it, except that the
empty relation stands for magic, not for `rgt r g ∅`, which still has the runs on which the
environment acts forever. With that, `pure` and `bind` are sound for any result types
(`RGProg.instWPMonad`), so `vcgen` takes the program's binds and loops, and Lean lifts the
interpretation through `StateT`, `ExceptT`, `ReaderT` and `OptionT` itself: local state, which
no rely reaches, and exceptions, come for free.

The primitives' specifications are `rg_vcgen`'s rules restated as triples (`@[spec]`): atomic
steps and reads, and Lean's state operations as atomic steps on the shared state. Parallel
composition is the rely-guarantee rule, each thread by its own triple; `vcgen` computes
backwards, so it cannot infer a thread's postcondition, which is given in the program, as a
loop's invariant is (`RGProg.parWith`).

A triple from the identity is the rely-guarantee specification (`RGProg.le_spec_of_triple`).

`while` and `repeat` loops are those of programs (`RGProg.instForInLoop`), the greatest solution
of their unfolding, and `vcgen` takes them by Lean's rule for loops restated for them
(`RGProg.forIn_loop_spec`): an invariant that says whether the loop is done, and a measure each
iteration decreases, which may be on the shared state if the rely does not increase it. A loop
in code written for any monad, or under a transformer such as `StateT`, is Lean's own loop for
that monad, some solution of its unfolding; over these programs it unfolds
(`RGProg.instMonadTail`), so Lean's own rule (`Std.WP.Spec.forIn_loop`) takes it, with the same
annotations.

Not yet: `Comp.spec` leaves, and data refinement. The rule for `∥` asks that its
postcondition relates something, a side condition `grind` does not close.

## Main results

* `RGProg.instWPMonad` : the interpretation, for `vcgen`.
* `RGProg.le_spec_of_triple` : a triple is a rely-guarantee specification.
* `RGProg.atomic_spec`, `RGProg.read_spec`, `RGProg.modify_spec`, ... : the primitives.
* `RGProg.forIn_loop_spec` : `while` and `repeat` loops, with an invariant and a measure.
* `RGProg.parWith_spec` : the rely-guarantee rule.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open Std.WP
open scoped SetRel

set_option linter.unusedSectionVars false

variable {α : Type} {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Magic, then anything, is magic. -/
theorem bot_seq' (d : C) : (⊥ : C) ⨾ d = ⊥ := by
  rw [← sSup_empty, SeqAlgebra.sSup_seq]
  simp

/-- A specification related by nothing never ends: it aborts, or the environment acts
forever. -/
theorem rgt_empty_seq_bot (r g : Set (α × α)) : (rgt r g ∅ : C) ⨾ ⊥ = rgt r g ∅ := by
  have himg : ∀ s : α, relImage (∅ : Set (α × α)) s = ∅ := fun s => by
    ext t
    simp [relImage]
  have hspec : (tspec (∅ : Set (α × α)) : C) = (⨆ s : α, τ {s} ⨾ terminate) ⨾ τ (∅ : Set α) := by
    rw [tspec_eq, relSpec, seq_iSup_left]
    simp only [himg, SeqAlgebra.seq_assoc]
  have h : (rgt r g ∅ : C) = (guar g ⋒ rely r ⋒ (⨆ s : α, τ {s} ⨾ terminate)) ⨾ τ (∅ : Set α) := by
    rw [rgt, hspec, conj_seq_test]
  rw [h, SeqAlgebra.seq_assoc, show (∅ : Set α) = ⊥ from rfl, test_bot, bot_seq']

/-- Programs under rely `r`, guaranteeing `g`: programs, whose specifications are under `r` and
`g`. -/
def RGProg (C : Type) [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
    (_r _g : Set (α × α)) (β : Type) : Type :=
  Comp C β

namespace RGProg

variable {r g : Set (α × α)} {β γ : Type}

instance : Monad (RGProg C r g) := inferInstanceAs (Monad (Comp C))

instance : LawfulMonad (RGProg C r g) := inferInstanceAs (LawfulMonad (Comp C))

/-- `while` and `repeat` loops are those of programs (`Comp.forInLoop`), the greatest solution of
their unfolding, not Lean's own loop for any monad, which is only some solution. -/
instance (priority := high) instForInLoop : ForIn (RGProg C r g) Lean.Loop Unit :=
  inferInstanceAs (ForIn (Comp C) Lean.Loop Unit)

/-- Lean's own loops, in code written for any monad, unfold over these programs
(`Comp.instMonadTail`), so Lean's own rule for them (`Std.WP.Spec.forIn_loop`) applies, under
transformers such as `StateT` too. -/
instance instMonadTail : Lean.Order.MonadTail (RGProg C r g) :=
  inferInstanceAs (Lean.Order.MonadTail (Comp C))

/-- The program. -/
def toComp (m : RGProg C r g β) : Comp C β := m

/-- A relation, as a specification: the join of the specifications of its pairs, so magic for
the empty relation. -/
noncomputable def embed (r g : Set (α × α)) (P : α → α → Prop) : C :=
  ⨆ p : {p : α × α // P p.1 p.2}, rgt r g {p.1}

/-- The weakest relational precondition: the pairs of initial and current state from which `m`
ends related by `Q`. -/
noncomputable def rwp (r g : Set (α × α)) (m : Comp C β) (Q : β → α → α → Prop) : α → α → Prop :=
  fun s t => (rgt r g {(s, t)} : C) ≤ Comp.wp m fun b => embed r g (Q b)

@[gcongr] theorem embed_mono {P P' : α → α → Prop} (h : ∀ s t, P s t → P' s t) :
    (embed r g P : C) ≤ embed r g P' :=
  iSup_le fun p => le_iSup_of_le ⟨p.1, h _ _ p.2⟩ le_rfl

theorem rgt_le_embed {P : α → α → Prop} {s t : α} (h : P s t) :
    (rgt r g {(s, t)} : C) ≤ embed r g P :=
  le_iSup_of_le (⟨(s, t), h⟩ : {p : α × α // P p.1 p.2}) le_rfl

theorem embed_le_rgt (P : α → α → Prop) : (embed r g P : C) ≤ rgt r g {x | P x.1 x.2} :=
  iSup_le fun p => rgt_mono (Set.singleton_subset_iff.mpr p.2)

/-- A relation relating something stands for its specification. -/
theorem embed_eq_rgt {P : α → α → Prop} (h : ∃ s t, P s t) :
    (embed r g P : C) = rgt r g {x | P x.1 x.2} := by
  obtain ⟨s, t, hst⟩ := h
  have : Nonempty {p : α × α // P p.1 p.2} := ⟨⟨(s, t), hst⟩⟩
  rw [embed, ← rgt_iUnion]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨p, hp⟩ => hp ▸ p.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

theorem embed_le_wp (m : Comp C β) (Q : β → α → α → Prop) :
    (embed r g (rwp r g m Q) : C) ≤ Comp.wp m fun b => embed r g (Q b) :=
  iSup_le fun p => p.2

/-- The interpretation of a program. -/
noncomputable instance instWP : WP (RGProg C r g β) β (α → α → Prop) EStack⟨⟩ where
  trans m := ⟨fun Q _ => rwp r g (toComp m) Q⟩
  trans_monotone _ := fun _ _ _ _ _ hQ _ _ h =>
    h.trans (Comp.wp_mono fun b => embed_mono fun s t => hQ b s t)

theorem wp_eq (m : RGProg C r g β) (Q : β → α → α → Prop) (e : EStack⟨⟩) :
    wp m Q e = rwp r g (toComp m) Q := rfl

/-- A program that never returns meets anything after it that it meets. -/
theorem bind_le_wp_bind_empty [IsEmpty β] {x : C} (m : Comp C β) (f : β → Comp C γ)
    (R : γ → C) (Q : β → C) (h : x ≤ Comp.wp m Q) : x ≤ Comp.wp (m >>= f) R := by
  rw [Comp.le_wp_iff, Comp.le_def] at h ⊢
  have hdiv : x ⨾ m.div ≤ ⊥ := h.1.trans (by simp [Comp.spec_div])
  have hbind : ∀ d : β → C, x ⨾ (m.div ⊔ ⨆ b, m.ret b ⨾ d b) ≤ ⊥ := fun d => by
    simpa [iSup_of_empty] using hdiv
  exact ⟨(hbind fun b => (f b).div).trans bot_le,
    fun c => (hbind fun b => (f b).ret c).trans bot_le⟩

noncomputable instance instWPMonad : WPMonad (RGProg C r g) (α → α → Prop) EStack⟨⟩ where
  toWP _ := instWP
  pure_le_wp_pure x Q _ := fun s t h => by
    change (rgt r g {(s, t)} : C) ≤ Comp.wp (pure x) fun b => embed r g (Q b)
    rw [Comp.wp_pure, Comp.spec_ret]
    exact le_sup_of_le_left (rgt_le_embed h)
  bind_le_wp_bind {α' β'} x f Q _ := fun s t h => by
    change (rgt r g {(s, t)} : C)
      ≤ Comp.wp (toComp x) (fun a => embed r g (rwp r g (toComp (f a)) Q)) at h
    change (rgt r g {(s, t)} : C) ≤ Comp.wp (toComp x >>= fun a => toComp (f a))
      fun b => embed r g (Q b)
    rcases isEmpty_or_nonempty α' with hα | hα
    · exact bind_le_wp_bind_empty _ _ _ _ h
    · exact Comp.le_wp_bind (fun a => embed_le_wp _ _) h

/-- A relational specification is below the one its relation stands for, up to the runs that
never end, which another relation relating something has. -/
theorem rgt_le_embed_sup {P Q₀ : α → α → Prop} {s₀ t₀ : α} (h₀ : Q₀ s₀ t₀) :
    (rgt r g {x | P x.1 x.2} : C) ≤ embed r g P ⊔ embed r g Q₀ ⨾ ⊥ := by
  by_cases hP : ∃ s t, P s t
  · exact (embed_eq_rgt hP).ge.trans le_sup_left
  · have hempty : {x : α × α | P x.1 x.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hP ⟨x.1, x.2, hx⟩
    rw [hempty, ← rgt_empty_seq_bot]
    exact le_sup_of_le_right (seq_mono_left
      ((rgt_mono (Set.empty_subset _)).trans (rgt_le_embed h₀)) _)

/-- So, once some result's relation relates something, a weakest precondition for the
specifications of the relations is one for what they stand for. -/
theorem wp_rgt_le_wp_embed {m : Comp C β} {Q : β → α → α → Prop} {b₀ : β} {s₀ t₀ : α}
    (h₀ : Q b₀ s₀ t₀) :
    Comp.wp m (fun b => (rgt r g {x | Q b x.1 x.2} : C)) ≤ Comp.wp m fun b => embed r g (Q b) := by
  have hB : ∀ b, (rgt r g {x | Q b x.1 x.2} : C) ≤
      (Comp.spec fun b => embed r g (Q b)).ret b := fun b => by
    rw [Comp.spec_ret]
    exact (rgt_le_embed_sup h₀).trans
      (sup_le_sup_left (le_iSup (fun b' => (embed r g (Q b') : C) ⨾ ⊥) b₀) _)
  have hD : ∀ b, (rgt r g {x | Q b x.1 x.2} : C) ⨾ ⊥ ≤
      (Comp.spec fun b => embed r g (Q b)).div := fun b => by
    rw [Comp.spec_div]
    refine (seq_mono_left (rgt_le_embed_sup (P := Q b) h₀) _).trans ?_
    rw [seq_sup_left, SeqAlgebra.seq_assoc, bot_seq']
    exact sup_le (le_iSup_of_le b le_rfl) (le_iSup_of_le b₀ le_rfl)
  have hspec : (Comp.spec fun b => (rgt r g {x | Q b x.1 x.2} : C)) ≤
      Comp.spec fun b => embed r g (Q b) := by
    refine Comp.le_def.mpr ⟨?_, fun b => ?_⟩
    · rw [Comp.spec_div]
      exact iSup_le hD
    · rw [Comp.spec_ret]
      exact sup_le (hB b) (iSup_le fun b' => (hD b').trans (by
        rw [Comp.spec_ret, Comp.spec_div]; exact le_sup_right))
  exact Comp.le_wp_iff.mpr ((Comp.seqL_wp_le _ _).trans hspec)

/-! ### Primitives -/

/-- An atomic step. -/
noncomputable def atomic (f : α → γ × α) : RGProg C r g γ := Comp.atomic f

/-- Reading the state. -/
noncomputable def read (f : α → γ) : RGProg C r g γ := Comp.read f

/-- An atomic step: from where the postcondition holds after rely steps, the step, and rely
steps, keeping to the guarantee. -/
@[spec] theorem atomic_spec [SetRel.IsRefl r] [SetRel.IsTrans r] [Nonempty γ] (f : α → γ × α)
    (hg : Set.diagonal α ∪ {x | x.2 = (f x.1).2} ⊆ g) (Q : γ → α → α → Prop) :
    ⦃ fun s t => ∀ a u, (t, u) ∈ r ○ {y : α × α | f y.1 = (a, y.2)} ○ r → Q a s u ⦄
      (atomic f : RGProg C r g γ) ⦃ Q ⦄ := by
  refine ⟨fun s t h => ?_⟩
  change (rgt r g {(s, t)} : C) ≤ Comp.wp (Comp.atomic f) fun b => embed r g (Q b)
  have hstep : (t, (f t).2) ∈ r ○ {y : α × α | f y.1 = ((f t).1, y.2)} ○ r :=
    ⟨(f t).2, ⟨t, SetRel.refl r t, rfl⟩, SetRel.refl r _⟩
  refine (le_trans ?_ (rgtFamily.le_wp_atomic (C := C) (s := false) hg
    fun a => {x | Q a x.1 x.2})).trans
    (wp_rgt_le_wp_embed (h _ _ hstep))
  refine rgt_mono (Set.singleton_subset_iff.mpr fun a u hu => h a u hu.2)

/-- Reading: the postcondition at the value read. -/
@[spec] theorem read_spec [Nonempty γ] (f : α → γ) (Q : γ → α → α → Prop) :
    ⦃ fun s t => Q (f t) s t ⦄ (read f : RGProg C r g γ) ⦃ Q ⦄ := by
  refine ⟨fun s t h => ?_⟩
  change (rgt r g {(s, t)} : C) ≤ Comp.wp (Comp.read f) fun b => embed r g (Q b)
  exact (le_trans (rgt_mono (Set.singleton_subset_iff.mpr h))
    (rgtFamily.le_wp_read (C := C) (r := r) (g := g) (s := false) f
      fun b => {x | Q b x.1 x.2})).trans
    (wp_rgt_le_wp_embed h)

/-! ### Lean's state operations, on the shared state -/

/-- The state operations: atomic steps on the shared state. -/
noncomputable instance : MonadStateOf α (RGProg C r g) where
  get := read id
  set s := atomic fun _ => ((), s)
  modifyGet f := atomic f

@[spec] theorem get_spec [Nonempty α] (Q : α → α → α → Prop) :
    ⦃ fun s t => Q t s t ⦄ (MonadStateOf.get : RGProg C r g α) ⦃ Q ⦄ :=
  read_spec id Q

@[spec] theorem set_spec [SetRel.IsRefl r] [SetRel.IsTrans r] (v : α)
    (hg : Set.diagonal α ∪ {x | x.2 = v} ⊆ g) (Q : PUnit → α → α → Prop) :
    ⦃ fun s t => ∀ u, (t, u) ∈ r ○ {y : α × α | y.2 = v} ○ r → Q ⟨⟩ s u ⦄
      (MonadStateOf.set v : RGProg C r g PUnit) ⦃ Q ⦄ :=
  ⟨fun s t h => (atomic_spec (C := C) (fun _ => ((), v)) hg Q).le_wp s t
      fun _ u ⟨w, ⟨w', hw, hs⟩, hu⟩ =>
    h u ⟨w, ⟨w', hw, (Prod.mk.inj hs).2.symm⟩, hu⟩⟩

@[spec] theorem modifyGet_spec [SetRel.IsRefl r] [SetRel.IsTrans r] [Nonempty γ]
    (f : α → γ × α) (hg : Set.diagonal α ∪ {x | x.2 = (f x.1).2} ⊆ g) (Q : γ → α → α → Prop) :
    ⦃ fun s t => ∀ a u, (t, u) ∈ r ○ {y : α × α | f y.1 = (a, y.2)} ○ r → Q a s u ⦄
      (MonadStateOf.modifyGet f : RGProg C r g γ) ⦃ Q ⦄ :=
  atomic_spec f hg Q

@[spec] theorem modify_spec [SetRel.IsRefl r] [SetRel.IsTrans r] (f : α → α)
    (hg : Set.diagonal α ∪ {x | x.2 = f x.1} ⊆ g) (Q : PUnit → α → α → Prop) :
    ⦃ fun s t => ∀ u, (t, u) ∈ r ○ {y : α × α | y.2 = f y.1} ○ r → Q ⟨⟩ s u ⦄
      (modify f : RGProg C r g PUnit) ⦃ Q ⦄ :=
  ⟨fun s t h => (atomic_spec (C := C) (fun s => (PUnit.unit, f s)) hg Q).le_wp s t
    fun _ u ⟨w, ⟨w', hw, hs⟩, hu⟩ => h u ⟨w, ⟨w', hw, (Prod.mk.inj hs).2.symm⟩, hu⟩⟩

/-- A triple from the identity is a rely-guarantee specification. -/
theorem le_spec_of_triple [Nonempty α] {m : RGProg C r g β} {Q : β → α → α → Prop}
    (h : ⦃ fun s t => s = t ⦄ m ⦃ Q ⦄) :
    toComp m ≤ Comp.spec fun b => (rgt r g {x | Q b x.1 x.2} : C) := by
  have hdiag : (embed r g fun s t => s = t : C) ≤ Comp.wp (toComp m) fun b => embed r g (Q b) :=
    iSup_le fun p => h.le_wp _ _ p.2
  have hnil : (nil : C) ≤ embed r g fun s t => s = t := by
    obtain ⟨a⟩ := ‹Nonempty α›
    rw [embed_eq_rgt ⟨a, a, rfl⟩]
    exact nil_le_rgt fun _ => rfl
  exact (Comp.le_spec_of_le_wp hdiag hnil).trans (Comp.spec_mono fun b => embed_le_rgt _)

/-! ### `while` and `repeat` loops -/

/-- A `while` or `repeat` loop runs its body, then exits or loops again. -/
theorem forIn_loop_unfold (l : Lean.Loop) (f : Unit → β → RGProg C r g (ForInStep β)) (b : β) :
    forIn l b f = f () b >>= fun s => match s with
      | .done c => pure c
      | .yield b' => forIn l b' f := by
  cases l
  exact Comp.forIn_loop_unfold f b

/-- **A `while` or `repeat` loop**, for `vcgen`: Lean's rule (`Std.WP.Spec.forIn_loop`), with
an invariant that says whether the loop is done and a measure that each iteration decreases,
for the loop programs have (`Comp.forInLoop`, the greatest solution of its unfolding). The
measure may depend on the state: each iteration's postcondition is reached after the
environment's steps too, so a measure on the shared state must be one the rely does not
increase. The proof is Lean's for its own loop (`Std.WP.Spec.repeatM`), by well-founded
induction on the measure, unfolding the loop once at each step. -/
@[spec] theorem forIn_loop_spec [∀ P : α → α → Prop, Lean.Order.PreservesSup (Lean.Order.meet P)]
    {l : Lean.Loop} {init : β} {f : Unit → β → RGProg C r g (ForInStep β)}
    (measure : Variant β (α → α → Prop)) (inv : WhileInvariant β (α → α → Prop))
    (einv : EStack⟨⟩)
    (step : ∀ b (mb : measure.γ),
      Triple (f () b) (Lean.Order.meet (measure.EvalsTo b mb) (inv false b))
        (fun res => match res with
          | .yield b' => Lean.Order.meet (measure.EvalsBelow b' mb) (inv false b')
          | .done b' => inv true b')
        einv) :
    Triple (forIn l init f) (inv false init) (fun b => inv true b) einv := by
  refine Triple.intro <| measure.le_of_total_le init ?_
  refine Lean.Order.iSup_le _ _ fun minit => ?_
  suffices key : ∀ n : measure.γ, Acc measure.rel n → ∀ b,
      Triple (forIn l b f) (Lean.Order.meet (measure.EvalsTo b n) (inv false b))
        (fun b => inv true b) einv
    from (key minit (measure.wf.apply minit) init).le_wp
  intro n hacc
  induction hacc with
  | intro n _ ih =>
    intro b
    rw [forIn_loop_unfold]
    refine Triple.bind (f := fun s => match s with
        | .done c => Pure.pure c
        | .yield b' => forIn l b' f) (f () b)
      (fun res => match res with
        | .yield b' => Lean.Order.meet (measure.EvalsBelow b' n) (inv false b')
        | .done b' => inv true b') (step b n) ?_
    rintro (c | b')
    · exact Triple.pure c Lean.Order.PartialOrder.rel_refl
    · refine Triple.intro ?_
      refine Lean.Order.iSup_meet_le fun ma' => ?_
      rw [Lean.Order.meet_comm (P := measure.EvalsTo b' ma'), Lean.Order.meet_assoc]
      exact Lean.Order.CompleteLattice.ofProp_meet_le fun hlt => (ih ma' hlt b').le_wp

/-! ### Parallel composition -/

/-- Two threads in parallel, each under its own rely and guarantee. -/
noncomputable def par {β₁ β₂ : Type} {r₁ g₁ r₂ g₂ : Set (α × α)} (m₁ : RGProg C r₁ g₁ β₁)
    (m₂ : RGProg C r₂ g₂ β₂) : RGProg C r g (β₁ × β₂) :=
  Comp.par (toComp m₁) (toComp m₂)

/-- Two threads in parallel, annotated with their postconditions, as a loop is with its
invariant: `vcgen` computes preconditions backwards, so it cannot infer them. It is `par`. -/
noncomputable def parWith {β₁ β₂ : Type} {r₁ g₁ r₂ g₂ : Set (α × α)}
    (_Q₁ : β₁ → α → α → Prop) (_Q₂ : β₂ → α → α → Prop) (m₁ : RGProg C r₁ g₁ β₁)
    (m₂ : RGProg C r₂ g₂ β₂) : RGProg C r g (β₁ × β₂) :=
  par m₁ m₂

/-- The rely-guarantee rule: each thread from the identity by its triple, relying on the
context's rely and the other's guarantee, and keeping within the context's guarantee; the
postcondition holds wherever both threads' do from the current state. The postcondition must
relate something, as any reachable one does. -/
@[spec] theorem parWith_spec [InfiniteSync C α] [Nonempty α] {β₁ β₂ : Type} [Nonempty β₁]
    [Nonempty β₂] {r₁ g₁ r₂ g₂ : Set (α × α)} {m₁ : RGProg C r₁ g₁ β₁}
    {m₂ : RGProg C r₂ g₂ β₂} {Q₁ : β₁ → α → α → Prop} {Q₂ : β₂ → α → α → Prop}
    {Q : β₁ × β₂ → α → α → Prop}
    (h₁ : ⦃ fun s t => s = t ⦄ m₁ ⦃ Q₁ ⦄) (h₂ : ⦃ fun s t => s = t ⦄ m₂ ⦃ Q₂ ⦄)
    (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g) (hQ : ∃ p s u, Q p s u) :
    ⦃ fun s t => ∀ p u, Q₁ p.1 t u → Q₂ p.2 t u → Q p s u ⦄
      (parWith Q₁ Q₂ m₁ m₂ : RGProg C r g (β₁ × β₂)) ⦃ Q ⦄ := by
  refine ⟨fun s t h => ?_⟩
  change (rgt r g {(s, t)} : C) ≤ Comp.wp (Comp.par (toComp m₁) (toComp m₂))
    fun b => embed r g (Q b)
  have hpar := Comp.par_le_spec_rgt (r := r) (le_spec_of_triple h₁) (le_spec_of_triple h₂) hr₁ hr₂
  obtain ⟨b₀, s₀, u₀, h₀⟩ := hQ
  calc (rgt r g {(s, t)} : C)
      ≤ rgt r g {x | ∀ b, x ∈ relResid {x | Q b x.1 x.2}
          (relRTC (r ∪ g) ∩ ({x | Q₁ b.1 x.1 x.2} ∩ {x | Q₂ b.2 x.1 x.2}))} :=
        rgt_mono (Set.singleton_subset_iff.mpr fun b u hu => h b u hu.2.1 hu.2.2)
    _ ≤ Comp.wp (Comp.spec fun b => (rgt r (g₁ ∪ g₂)
          ({x | Q₁ b.1 x.1 x.2} ∩ {x | Q₂ b.2 x.1 x.2}) : C)) fun b => rgt r g {x | Q b x.1 x.2} :=
        rgtFamily.le_wp_spec_rgt_rg (C := C) (s := false) subset_rfl hg
    _ ≤ Comp.wp (Comp.par (toComp m₁) (toComp m₂)) fun b => rgt r g {x | Q b x.1 x.2} :=
        Comp.wp_anti hpar _
    _ ≤ _ := wp_rgt_le_wp_embed h₀

end RGProg

end RGAlgebra
