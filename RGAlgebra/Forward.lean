import RGAlgebra.RGWp
import RGAlgebra.Trading

/-!
# Pushing a precondition forward

A rely-guarantee triple (`Comp.RGTriple`) is a test below a weakest precondition, so the rules
of `RGAlgebra.RGWp`, which compute preconditions backwards, also push a precondition forwards
through a program, one primitive at a time:

* bind: what the first part ends in is where the rest starts (`RGTriple.bind`);
* a padded step: from `p`, stable under the rely, the step lands in `q`, stable under the rely
  (`RGTriple.pstep`);
* reading `f` where the precondition fixes its value `v`: the read returns `v`, and the rest
  runs at `v` (`RGTriple.read_bind`);
* returning: the precondition is the postcondition (`RGTriple.pure`);
* weakening (`RGTriple.conseq`).

Stability is where the rely enters: the environment acts before and after a padded step, so
what is pushed through it must survive the environment's steps. Without interference, every
predicate is stable (`stable_diagonal`).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

variable {α : Type*}

/-- Without interference, everything is stable. -/
theorem stable_diagonal (p : Set α) : Stable p (Set.diagonal α) := fun x hx h => by
  have : x.1 = x.2 := hx
  exact this ▸ h

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- A stable predicate stays true along the relation's steps. -/
theorem Stable.relRTC {p : Set α} {r : Set (α × α)} (h : Stable p r) {x : α × α}
    (hx : x ∈ RGAlgebra.relRTC r) (h₁ : x.1 ∈ p) : x.2 ∈ p := by
  obtain ⟨a, b⟩ := x
  change Relation.ReflTransGen (fun a b => (a, b) ∈ r) a b at hx
  induction hx with
  | refl => exact h₁
  | @tail b c _ hbc ih => exact h (b, c) hbc (ih h₁)

/-! ### Specifications of unions -/

omit [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α] in
/-- Weak conjunction distributes over nonempty joins. -/
theorem conj_iSup {D : Type*} [RelyGuaranteeAlgebra D] {ι : Sort*} [Nonempty ι] (a : D)
    (f : ι → D) : a ⋒ ⨆ i, f i = ⨆ i, a ⋒ f i := by
  rw [iSup, RelyGuaranteeAlgebra.conj_sSup a (Set.range_nonempty f), iSup_range]

/-- A relational specification of a union is the join of theirs. -/
theorem relSpec_iUnion {ι : Sort*} [Nonempty ι] (c : C) (q : ι → Set (α × α)) :
    relSpec c (⋃ i, q i) = ⨆ i, relSpec c (q i) := by
  have himg : ∀ s, relImage (⋃ i, q i) s = ⨆ i, relImage (q i) s := fun s => by
    ext t
    simp [relImage]
  simp only [relSpec, himg, test_iSup, seq_iSup_right]
  exact iSup_comm

/-- So is a rely-guarantee specification. -/
theorem rgt_iUnion {ι : Sort*} [Nonempty ι] (r g : Set (α × α)) (q : ι → Set (α × α)) :
    (rgt r g (⋃ i, q i) : C) = ⨆ i, rgt r g (q i) := by
  simp only [rgt, tspec_eq, relSpec_iUnion, conj_iSup]

namespace Comp

variable {β γ : Type} {r g : Set (α × α)} {p p' : Set α}

/-- Running a command first, then a specification, is the specification with the command in
front of each result. -/
theorem seqL_spec [Nonempty β] (x : C) (Q : β → C) : seqL x (spec Q) = spec fun b => x ⨾ Q b := by
  refine ext ?_ fun b => ?_
  · change x ⨾ ⨆ b, Q b ⨾ ⊥ = ⨆ b, x ⨾ Q b ⨾ ⊥
    rw [seq_iSup_right]
    simp_rw [SeqAlgebra.seq_assoc]
  · change x ⨾ (Q b ⊔ ⨆ b', Q b' ⨾ ⊥) = x ⨾ Q b ⊔ ⨆ b', x ⨾ Q b' ⨾ ⊥
    rw [seq_sup_iSup_right]
    simp_rw [SeqAlgebra.seq_assoc]

@[gcongr] theorem seqL_mono_right (x : C) {m m' : Comp C β} (h : m ≤ m') : seqL x m ≤ seqL x m' :=
  le_def.mpr ⟨seq_mono_right _ (le_def.mp h).1, fun b => seq_mono_right _ ((le_def.mp h).2 b)⟩

/-- From where a relational specification ends in `q`, a precondition `q` of the rest. -/
theorem rgt_le_wp_of_test_le_wp [Nonempty γ] {m : Comp C γ} {q : Set α} {q' : γ → Set α}
    (h : (τ q : C) ≤ wp m fun c => rgt r g {x | x.2 ∈ q' c}) :
    (rgt r g {x | x.2 ∈ q} : C) ≤ wp m fun c => rgt r g {x | x.2 ∈ q' c} := by
  rw [← rgt_seq_test_eq (q := {x : α × α | x.2 ∈ q}) (p := q) fun _ hx => hx]
  refine le_wp_iff.mpr ?_
  rw [← seqL_seqL]
  refine (seqL_mono_right _ (le_wp_iff.mp h)).trans (le_wp_iff.mp (le_wp_spec fun c => ?_))
  exact (rgt_seq _ _ _ _).trans (rgt_mono fun _ ⟨_, _, hy⟩ => hy)

/-- From any of several preconditions. -/
theorem RGTriple.pre_iUnion {ι : Sort*} {m : Comp C β} {q : β → Set α} {p : ι → Set α}
    (h : ∀ i, RGTriple r g (p i) m q) : RGTriple r g (⋃ i, p i) m q :=
  rgTriple_iff_le_wp.mpr (by
    rw [show (⋃ i, p i) = ⨆ i, p i from rfl, test_iSup]
    exact iSup_le fun i => rgTriple_iff_le_wp.mp (h i))

/-- Weakening. -/
theorem RGTriple.conseq {m : Comp C β} {q q' : β → Set α} (hp : p' ⊆ p) (hq : ∀ b, q b ⊆ q' b)
    (h : RGTriple r g p m q) : RGTriple r g p' m q' :=
  rgTriple_iff_le_wp.mpr ((test_mono hp).trans ((rgTriple_iff_le_wp.mp h).trans
    (wp_mono fun b => rgt_mono fun _ hx => hq b hx)))

/-- A stronger rely and a weaker guarantee. -/
@[gcongr]
theorem RGTriple.mono_rg {r' g' : Set (α × α)} {m : Comp C β} {q : β → Set α} (hr : r' ⊆ r)
    (hg : g ⊆ g') (h : RGTriple r g p m q) : RGTriple r' g' p m q :=
  rgTriple_iff_le_wp.mpr ((rgTriple_iff_le_wp.mp h).trans
    (wp_mono fun _ => rgt_mono_rg hr hg))

/-- From nowhere, anything. -/
theorem RGTriple.of_empty {m : Comp C β} {q : β → Set α} : RGTriple r g ∅ m q :=
  rgTriple_iff_le_wp.mpr (by
    rw [show (∅ : Set α) = ⊥ from rfl, test_bot]
    exact bot_le)

/-- Bind: what the first part ends in is where the rest starts. -/
theorem RGTriple.bind [Nonempty β] [Nonempty γ] {m : Comp C β} {k : β → Comp C γ}
    {q : β → Set α} {q' : γ → Set α} (hm : RGTriple r g p m q)
    (hk : ∀ b, RGTriple r g (q b) (k b) q') : RGTriple r g p (m >>= k) q' :=
  rgTriple_iff_le_wp.mpr (le_wp_bind
    (fun b => rgt_le_wp_of_test_le_wp (rgTriple_iff_le_wp.mp (hk b)))
    (rgTriple_iff_le_wp.mp hm))

/-- A program on its own is the program followed by returning. -/
theorem RGTriple.of_bind_pure {m : Comp C β} {q : β → Set α}
    (h : RGTriple r g p (m >>= pure) q) : RGTriple r g p m q := by
  rwa [bind_pure] at h

/-- Returning: the precondition is the postcondition. -/
theorem RGTriple.pure {b : β} {q : β → Set α} (h : p ⊆ q b) :
    RGTriple r g p (Pure.pure b : Comp C β) q :=
  rgTriple_iff_le_wp.mpr (le_wp_pure ((test_le_rgt p r g).trans
    (rgt_mono fun x ⟨hx, hp⟩ => by
      change x.2 ∈ q b
      rw [hx]
      exact h hp)))

/-- A padded step: from `p`, stable under the rely, the step lands in `q`, stable under the
rely. -/
theorem RGTriple.pstep [SetRel.IsRefl r] [SetRel.IsTrans r] {w : Set (α × α)} {q : Set α}
    (hg : Set.diagonal α ∪ w ⊆ g) (hp : Stable p r) (hq : Stable q r)
    (hw : ∀ x ∈ w, x.1 ∈ p → x.2 ∈ q) : RGTriple r g p (Comp.pstep (C := C) w) fun _ => q := by
  refine rgTriple_iff_le_wp.mpr ((test_le_rgt p r g).trans ((rgt_mono ?_).trans
    (le_wp_pstep hg fun _ => {x | x.2 ∈ q})))
  rintro ⟨a, b⟩ ⟨hab, ha⟩ y ⟨c, ⟨d, hbd, hdc⟩, hcy⟩
  change b = a at hab
  subst hab
  exact hq (c, y) hcy (hw (d, c) hdc (hp (b, d) hbd ha))

/-- A checked atomic step: from `p`, stable under the rely and within the check, each step
lands in its result's postcondition, stable under the rely. -/
theorem RGTriple.atomicRelAssert {γ : Type} [Nonempty γ] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {c : Set α} {t : γ → Set (α × α)} {q : γ → Set α} (hg : ∀ a, Set.diagonal α ∪ t a ⊆ g)
    (hp : Stable p r) (hc : p ⊆ c) (hq : ∀ a, Stable (q a) r)
    (ht : ∀ a, ∀ x ∈ t a, x.1 ∈ p → x.2 ∈ q a) :
    RGTriple r g p (Comp.atomicRelAssert (C := C) c t) q := by
  refine rgTriple_iff_le_wp.mpr ((test_le_rgt p r g).trans ((rgt_mono ?_).trans
    (le_wp_atomicRelAssert hg fun a => {x | x.2 ∈ q a})))
  rintro ⟨s, b⟩ ⟨hbs, hs⟩
  change b = s at hbs
  subst hbs
  refine ⟨fun y hy => hc (hp (b, y) hy hs), fun a y ⟨m, ⟨k, hk, hkm⟩, hmy⟩ => ?_⟩
  exact hq a (m, y) hmy (ht a (k, m) hkm (hp (b, k) hk hs))

/-- Reading `f`: the precondition, knowing the value read. -/
theorem RGTriple.read [Nonempty β] (f : α → β) :
    RGTriple r g p (read (C := C) f) fun b => p ∩ {s | f s = b} :=
  by
  refine rgTriple_iff_le_wp.mpr ((test_le_rgt p r g).trans ((rgt_mono ?_).trans
    (le_wp_read f fun b => {x | x.2 ∈ p ∩ {s | f s = b}})))
  rintro x ⟨hx, hp⟩
  change x.2 ∈ p ∧ f x.2 = f x.2
  rw [hx]
  exact ⟨hp, rfl⟩

/-- Reading where the precondition fixes the value: the rest runs at that value. -/
theorem RGTriple.read_bind [Nonempty β] [Nonempty γ] {f : α → β} {v : β} {k : β → Comp C γ}
    {q : γ → Set α} (hv : ∀ s ∈ p, f s = v) (h : RGTriple r g p (k v) q) :
    RGTriple r g p (Comp.read f >>= k) q :=
  RGTriple.bind (RGTriple.read f) fun b => by
    by_cases hb : b = v
    · subst hb
      exact h.conseq (fun _ hs => hs.1) fun _ => subset_rfl
    · exact RGTriple.of_empty.conseq
        (fun s hs => (hb (hs.2.symm.trans (hv s hs.1))).elim) fun _ => subset_rfl

/-- An invariant, stable under the rely and the guarantee, holds throughout. -/
theorem RGTriple.inv [Nonempty β] {m : Comp C β} {q : β → Set α} {i : Set α}
    (hi : Stable i (r ∪ g)) (h : RGTriple r g p m q) :
    RGTriple r g (p ∩ i) m fun b => q b ∩ i := by
  refine rgTriple_iff_le_wp.mpr (le_wp_iff.mpr ?_)
  have hpi : (τ (p ∩ i) : C) = τ i ⨾ τ p := by rw [test_seq, Set.inter_comm]; rfl
  rw [hpi, ← seqL_seqL]
  refine (seqL_mono_right _ (le_wp_iff.mp (rgTriple_iff_le_wp.mp h))).trans
    (le_wp_iff.mp (le_wp_spec fun b => ?_))
  rw [rgt_trading]
  refine (test_seq_rgt _ _ _ _).trans (rgt_mono ?_)
  rintro x ⟨⟨hx, hq⟩, hx₁⟩
  exact ⟨hq, hi.relRTC hx hx₁⟩

/-- Parallel composition: each thread relying on the environment and the other's guarantee,
from both preconditions, both postconditions. -/
theorem RGTriple.par [InfiniteSync C α] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r₁ r₂ g₁ g₂ : Set (α × α)} {p₁ p₂ : Set α}
    {q₁ : β₁ → Set α} {q₂ : β₂ → Set α} (h₁ : RGTriple r₁ g₁ p₁ m₁ q₁)
    (h₂ : RGTriple r₂ g₂ p₂ m₂ q₂) (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g) :
    RGTriple r g (p₁ ∩ p₂) (Comp.par m₁ m₂) fun b => q₁ b.1 ∩ q₂ b.2 := by
  rw [rgTriple_iff_le_assert] at h₁ h₂ ⊢
  rw [seqL_spec] at h₁ h₂ ⊢
  refine par_le_spec h₁ h₂ fun b₁ b₂ => (assert_par subset_rfl _ _).trans (seq_mono_right _ ?_)
  refine ((RGAlgebra.par_mono (rgt_mono_rg hr₁ subset_rfl) (rgt_mono_rg hr₂ subset_rfl)).trans
    (rgt_par_rgt_le _ _ _ _ _)).trans ((rgt_mono_rg subset_rfl hg).trans (rgt_mono ?_))
  exact fun _ hx => hx

/-- A triple gives a relational precondition for any relational postcondition: what ends in
the triple's precondition, and is related as the postcondition asks to every state the triple
ends in. -/
theorem rgt_le_wp_of_rgTriple [Nonempty β] {m : Comp C β} {q' : β → Set α}
    {q : β → Set (α × α)} {D : Set (α × α)} (ht : RGTriple r g p m q')
    (hD : ∀ x ∈ D, x.2 ∈ p ∧ ∀ b y, y ∈ q' b → (x.1, y) ∈ q b) :
    (rgt r g D : C) ≤ wp m fun b => rgt r g (q b) := by
  rw [← rgt_seq_test_eq (q := D) (p := p) fun x hx => (hD x hx).1]
  refine le_wp_iff.mpr ?_
  rw [← seqL_seqL]
  refine (seqL_mono_right _ ht).trans (le_wp_iff.mp (le_wp_spec fun b => ?_))
  refine (rgt_seq _ _ _ _).trans (rgt_mono ?_)
  rintro ⟨x₁, z⟩ ⟨y, hy, hz⟩
  exact (hD (x₁, y) hy).2 b z hz

/-- A triple is a refinement: the program meets, result by result, its precondition asserted
and then the relational specification of its postcondition. -/
theorem rgTriple_iff_le_spec_assert [Nonempty β] {m : Comp C β} {q : β → Set α} :
    RGTriple r g p m q ↔ m ≤ spec fun b => assert p ⨾ rgt r g {x | x.2 ∈ q b} := by
  rw [rgTriple_iff_le_assert, seqL_spec]

/-- A `for` loop over a list, by an invariant indexed by what is left of the list and the
accumulator: each iteration, at any split of the list, goes from the invariant before it to the
invariant after it, or exits early to `Q`; with nothing left, the invariant gives `Q`. -/
theorem RGTriple.forIn_list {κ γ : Type} [Nonempty γ] {L : List κ}
    {f : κ → γ → Comp C (ForInStep γ)} {I : List κ → γ → Set α} {Q : γ → Set α}
    (hstep : ∀ pre a suf b, pre ++ a :: suf = L → RGTriple r g (I (a :: suf) b) (f a b)
      fun s => match s with
        | .done b' => Q b'
        | .yield b' => I suf b')
    (hnil : ∀ b, I [] b ⊆ Q b) (b : γ) : RGTriple r g (I L b) (forIn L b f) Q := by
  have : Nonempty (ForInStep γ) := ⟨.done (Classical.arbitrary γ)⟩
  refine rgTriple_iff_le_spec_assert.mpr (forIn_le_spec
    (S := fun suf b c => assert (I suf b) ⨾ rgt r g {x | x.2 ∈ Q c})
    (fun pre a suf b h => rgTriple_iff_le_spec_assert.mp ?_)
    (fun b => rgTriple_iff_le_spec_assert.mp (RGTriple.pure (hnil b))) b)
  refine RGTriple.bind (hstep pre a suf b h) fun s => ?_
  cases s with
  | done b' => exact RGTriple.pure subset_rfl
  | yield b' => exact rgTriple_iff_le_spec_assert.mpr le_rfl

/-- A `while` or `repeat` loop, by an invariant and a variant on the accumulator: each iteration
goes from the invariant to the invariant, or exits to `Q`, and every iteration that continues
decreases the variant, or only diverges. -/
theorem RGTriple.loop {γ : Type} [Nonempty γ] {f : Unit → γ → Comp C (ForInStep γ)}
    {I Q : γ → Set α} (v : γ → ℕ)
    (hdec : ∀ b b', ¬ v b' < v b → (f () b).ret (.yield b') = (f () b).div)
    (hstep : ∀ b, RGTriple r g (I b) (f () b) fun s => match s with
      | .done b' => Q b'
      | .yield b' => I b') (b : γ) :
    RGTriple r g (I b) (forIn Lean.Loop.mk b f) Q := by
  have : Nonempty (ForInStep γ) := ⟨.done (Classical.arbitrary γ)⟩
  refine rgTriple_iff_le_spec_assert.mpr (loopForIn_le_spec
    (S := fun b c => assert (I b) ⨾ rgt r g {x | x.2 ∈ Q c}) hdec
    (fun b => rgTriple_iff_le_spec_assert.mp ?_) b)
  refine RGTriple.bind (hstep b) fun s => ?_
  cases s with
  | done b' => exact RGTriple.pure subset_rfl
  | yield b' => exact rgTriple_iff_le_spec_assert.mpr le_rfl

/-- A `while` or `repeat` loop whose termination rests on the state, by a ghost variant: an
invariant indexed by a bound, each iteration going from the invariant at `k` to the invariant
at some smaller bound, or exiting to `Q`. Nothing is asked of the rely: the triples' own
postconditions already hold after the environment's steps. By strong induction on the bound. -/
theorem RGTriple.loop_ghost {γ : Type} [Nonempty γ] {f : Unit → γ → Comp C (ForInStep γ)}
    {I : ℕ → γ → Set α} {Q : γ → Set α}
    (hstep : ∀ k b, RGTriple r g (I k b) (f () b) fun s => match s with
      | .done b' => Q b'
      | .yield b' => ⋃ n, ⋃ (_ : n < k), I n b') (b : γ) :
    RGTriple r g (⋃ k, I k b) (forIn Lean.Loop.mk b f) Q := by
  have : Nonempty (ForInStep γ) := ⟨.done (Classical.arbitrary γ)⟩
  have h : ∀ k b, RGTriple r g (I k b) (forIn Lean.Loop.mk b f) Q := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro b
      change RGTriple r g _ (Lean.Loop.forIn _ b f) Q
      rw [Lean.Loop.forIn_eq_of_monadTail]
      refine RGTriple.bind (hstep k b) fun s => ?_
      cases s with
      | done b' => exact RGTriple.pure subset_rfl
      | yield b' => exact RGTriple.pre_iUnion fun n => RGTriple.pre_iUnion fun hn => ih n hn b'
  exact RGTriple.pre_iUnion fun k => h k b

end Comp

end RGAlgebra
