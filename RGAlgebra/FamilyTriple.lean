import RGAlgebra.PartialWp
import RGAlgebra.Forward

/-!
# One-state triples over a family of specifications

The one-state triples of `RGAlgebra.Forward`, for any family of specifications (`RGFamily`):
from `p`, `m` meets the family's unflagged member ending in `q b` of its result `b`
(`Comp.FTriple`). Total triples (`Comp.RGTriple`) are those of `rgtFamily`, partial ones
(`Comp.RGPTriple`) those of `rgpFamily`, both by definition.

A loop that need not exit asks each iteration that continues to take a step. Computed backwards,
whether a step is still owed is a flag on the precondition, as in `rg_vcgen`: `Comp.FTripleS`
asks `m` to take a step on the results `b` with `S b`, unless one was taken before (`s`). What
does not step passes the flag back, a step clears it, and a conditional owes a step if either
branch does. A triple with `s` owes nothing, and is the plain one.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

set_option linter.unusedSectionVars false

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  {r g : Set (α × α)}

namespace RGFamily

variable (F : RGFamily C α)

/-- Sequencing, with the flag of either. -/
theorem seq_or {s₁ s₂ : Bool} {a b : Set (α × α)} :
    F.spec s₁ r g a ⨾ F.spec s₂ r g b ≤ F.spec (s₁ || s₂) r g (a ○ b) := by
  cases s₁
  · exact F.seq_right
  · exact (seq_mono_right _ (F.mono (fun h => absurd h Bool.false_ne_true) subset_rfl)).trans
      F.seq_left

end RGFamily

namespace Comp

variable {β γ : Type} {F : RGFamily C α} {p p' : Set α}

/-- Under rely `r`, guaranteeing `g`, from `p`, `m` ends in `q b` of its result `b`, by the
family's unflagged members. -/
def FTriple (F : RGFamily C α) (r g : Set (α × α)) (p : Set α) (m : Comp C β)
    (q : β → Set α) : Prop :=
  STriple p m fun b => F.spec false r g {x | x.2 ∈ q b}

/-- The same, taking a step on the results `b` with `S b`, unless one was taken before (`s`). -/
def FTripleS (F : RGFamily C α) (s : Bool) (r g : Set (α × α)) (p : Set α) (m : Comp C β)
    (S : β → Bool) (q : β → Set α) : Prop :=
  STriple p m fun b => F.spec (!s && S b) r g {x | x.2 ∈ q b}

theorem RGTriple.iff_fTriple {m : Comp C β} {q : β → Set α} :
    RGTriple r g p m q ↔ FTriple rgtFamily r g p m q := Iff.rfl

theorem RGPTriple.iff_fTriple {m : Comp C β} {q : β → Set α} :
    RGPTriple r g p m q ↔ FTriple rgpFamily r g p m q := Iff.rfl

/-- A step taken before: nothing is owed. -/
theorem FTriple.iff_fTripleS {m : Comp C β} {S : β → Bool} {q : β → Set α} :
    FTriple F r g p m q ↔ FTripleS F true r g p m S q := Iff.rfl

/-- Total triples are triples of any family. -/
theorem FTriple.of_rgTriple {m : Comp C β} {q : β → Set α} (h : RGTriple r g p m q) :
    FTriple F r g p m q :=
  STriple.conseq subset_rfl (fun _ => F.rgt_le) h

/-- What owes nothing owes no step where none is asked for, or where one is taken before. -/
theorem FTripleS.of_fTriple {m : Comp C β} {s : Bool} {S : β → Bool} {q : β → Set α}
    (h : FTriple F r g p m q) (hs : ∀ b, S b = true → s = true) : FTripleS F s r g p m S q :=
  STriple.conseq subset_rfl (fun b => F.mono (fun h' => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
    exact absurd (hs b h'.2) (by rw [h'.1]; decide)) subset_rfl) h

/-- A triple taking steps on the results `S'` owes a step asked for only where it takes none. -/
theorem FTripleS.of_steps {m : Comp C β} {s : Bool} {S S' : β → Bool} {q : β → Set α}
    (h : FTripleS F false r g p m S' q) (hs : ∀ b, S b = true → S' b = false → s = true) :
    FTripleS F s r g p m S q :=
  STriple.conseq subset_rfl (fun b => F.mono (fun h' => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
    cases hS' : S' b
    · exact absurd (hs b h'.2 hS') (by simp [h'.1])
    · rfl) subset_rfl) h

/-- A step taken before where one was not. -/
theorem FTripleS.mono_flag {m : Comp C β} {s s' : Bool} {S : β → Bool} {q : β → Set α}
    (h : FTripleS F s' r g p m S q) (hs : s' = true → s = true) : FTripleS F s r g p m S q :=
  STriple.conseq subset_rfl (fun b => F.mono (fun h' => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h' ⊢
    exact ⟨by cases s' <;> simp_all, h'.2⟩) subset_rfl) h

theorem FTripleS.conseq {m : Comp C β} {s : Bool} {S : β → Bool} {q q' : β → Set α}
    (hp : p' ⊆ p) (hq : ∀ b, q b ⊆ q' b) (h : FTripleS F s r g p m S q) :
    FTripleS F s r g p' m S q' :=
  STriple.conseq hp (fun b => F.mono id fun _ hx => hq b hx) h

theorem FTriple.conseq {m : Comp C β} {q q' : β → Set α} (hp : p' ⊆ p) (hq : ∀ b, q b ⊆ q' b)
    (h : FTriple F r g p m q) : FTriple F r g p' m q' :=
  FTripleS.conseq (S := fun _ => false) (s := true) hp hq h

/-- A stronger rely and a weaker guarantee. -/
@[gcongr] theorem FTriple.mono_rg {r' g' : Set (α × α)} {m : Comp C β} {q : β → Set α} (hr : r' ⊆ r)
    (hg : g ⊆ g') (h : FTriple F r g p m q) : FTriple F r' g' p m q :=
  STriple.conseq subset_rfl (fun _ => F.mono_rg hr hg) h

/-- From any of several preconditions. -/
theorem FTripleS.pre_iUnion {ι : Sort*} {m : Comp C β} {s : Bool} {S : β → Bool}
    {q : β → Set α} {p : ι → Set α} (h : ∀ i, FTripleS F s r g (p i) m S q) :
    FTripleS F s r g (⋃ i, p i) m S q :=
  sTriple_iff_le_wp.mpr (by
    rw [show (⋃ i, p i) = ⨆ i, p i from rfl, test_iSup]
    exact iSup_le fun i => sTriple_iff_le_wp.mp (h i))

theorem FTriple.pre_iUnion {ι : Sort*} {m : Comp C β} {q : β → Set α} {p : ι → Set α}
    (h : ∀ i, FTriple F r g (p i) m q) : FTriple F r g (⋃ i, p i) m q :=
  FTripleS.pre_iUnion (S := fun _ => false) (s := true) h

/-- From nowhere, anything. -/
theorem FTripleS.of_empty {m : Comp C β} {s : Bool} {S : β → Bool} {q : β → Set α} :
    FTripleS F s r g ∅ m S q :=
  sTriple_iff_le_wp.mpr (by
    rw [show (∅ : Set α) = ⊥ from rfl, test_bot]
    exact bot_le)

theorem FTriple.of_empty {m : Comp C β} {q : β → Set α} : FTriple F r g ∅ m q :=
  FTripleS.of_empty (S := fun _ => false) (s := true)

/-- Bind: what the first part ends in is where the rest starts; the rest owes a step where the
first part is asked for one. -/
theorem FTripleS.bind [Nonempty β] [Nonempty γ] {m : Comp C β} {k : β → Comp C γ} {s : Bool}
    {S₁ : β → Bool} {S : γ → Bool} {q₁ : β → Set α} {q : γ → Set α}
    (hm : FTripleS F s r g p m S₁ q₁) (hk : ∀ b, FTripleS F (S₁ b) r g (q₁ b) (k b) S q) :
    FTripleS F s r g p (m >>= k) S q :=
  STriple.bind hm (fun _ => F.seq_test fun _ h => h) hk fun b c =>
    (F.seq_or).trans (F.mono (fun h => by
      generalize S₁ b = x at h ⊢
      generalize S c = y at h ⊢
      cases s <;> cases x <;> cases y <;> simp_all) fun _ ⟨_, _, h⟩ => h)

theorem FTriple.bind [Nonempty β] [Nonempty γ] {m : Comp C β} {k : β → Comp C γ}
    {q₁ : β → Set α} {q : γ → Set α} (hm : FTriple F r g p m q₁)
    (hk : ∀ b, FTriple F r g (q₁ b) (k b) q) : FTriple F r g p (m >>= k) q :=
  FTripleS.bind (S₁ := fun _ => true) (S := fun _ => false) (s := true) hm hk

/-- A program on its own is the program followed by returning. -/
theorem FTripleS.of_bind_pure {m : Comp C β} {s : Bool} {S : β → Bool} {q : β → Set α}
    (h : FTripleS F s r g p (m >>= pure) S q) : FTripleS F s r g p m S q := by
  rwa [bind_pure] at h

/-- Returning: the precondition is the postcondition. It takes no step, so one is owed where
asked for. -/
theorem FTripleS.pure {b : β} {s : Bool} {S : β → Bool} {q : β → Set α} (h : p ⊆ q b)
    (hs : S b = true → s = true) : FTripleS F s r g p (Pure.pure b : Comp C β) S q :=
  STriple.pure ((F.test_le p r g).trans (F.mono (fun h' => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
      simp [hs h'.2] at h') fun x ⟨hx, hp⟩ => by
    change x.2 ∈ q b
    rw [hx]
    exact h hp))

theorem FTriple.pure {b : β} {q : β → Set α} (h : p ⊆ q b) :
    FTriple F r g p (Pure.pure b : Comp C β) q :=
  FTripleS.pure (S := fun _ => false) (s := true) h fun _ => rfl

/-- A padded step: from `p`, stable under the rely, the step lands in `q`, stable under the rely.
It steps, so nothing is owed before it. -/
theorem FTripleS.pstep [SetRel.IsRefl r] [SetRel.IsTrans r] {w : Set (α × α)} {q : Set α}
    {S : Unit → Bool} (hg : Set.diagonal α ∪ w ⊆ g) (hp : Stable p r) (hq : Stable q r)
    (hw : ∀ x ∈ w, x.1 ∈ p → x.2 ∈ q) :
    FTripleS F false r g p (Comp.pstep (C := C) w) S fun _ => q := by
  refine sTriple_iff_le_wp.mpr ((F.test_le p r g).trans ((F.mono id ?_).trans
    (F.le_wp_pstep (s := S ()) hg fun _ => {x | x.2 ∈ q})))
  rintro ⟨a, b⟩ ⟨hab, ha⟩ y ⟨c, ⟨d, hbd, hdc⟩, hcy⟩
  change b = a at hab
  subst hab
  exact hq (c, y) hcy (hw (d, c) hdc (hp (b, d) hbd ha))

/-- Reading where the precondition fixes the value: the rest runs at that value, and what it
owes is owed before. -/
theorem FTripleS.read_bind [Nonempty β] {f : α → β} {v : β} {k : β → Comp C γ} {s : Bool}
    {S : γ → Bool} {q : γ → Set α} (hv : ∀ x ∈ p, f x = v) (h : FTripleS F s r g p (k v) S q) :
    FTripleS F s r g p (Comp.read f >>= k) S q :=
  STriple.read_bind fun b => by
    by_cases hb : b = v
    · subst hb
      exact h.conseq (fun _ hs => hs.1) fun _ => subset_rfl
    · exact FTripleS.of_empty.conseq
        (fun x hx => (hb (hx.2.symm.trans (hv x hx.1))).elim) fun _ => subset_rfl

/-- A triple is a refinement: the program meets, result by result, its precondition asserted
and then the family's member of its postcondition. -/
theorem fTriple_iff_le_spec_assert [Nonempty β] {m : Comp C β} {q : β → Set α} :
    FTriple F r g p m q ↔ m ≤ spec fun b => assert p ⨾ F.spec false r g {x | x.2 ∈ q b} := by
  rw [FTriple, STriple, ← seqL_spec, le_def, le_def]
  exact ⟨fun ⟨hd, hr⟩ => ⟨le_assert_seq_iff.mpr hd, fun b => le_assert_seq_iff.mpr (hr b)⟩,
    fun ⟨hd, hr⟩ => ⟨le_assert_seq_iff.mp hd, fun b => le_assert_seq_iff.mp (hr b)⟩⟩

/-- An invariant, stable under the rely and the guarantee, holds throughout (`RGTriple.inv`). -/
theorem FTripleS.inv [Nonempty β] {m : Comp C β} {s : Bool} {S : β → Bool} {q : β → Set α}
    {i : Set α} (hi : Stable i (r ∪ g)) (h : FTripleS F s r g p m S q) :
    FTripleS F s r g (p ∩ i) m S fun b => q b ∩ i := by
  refine sTriple_iff_le_wp.mpr (le_wp_iff.mpr ?_)
  have hpi : (τ (p ∩ i) : C) = τ i ⨾ τ p := by rw [test_seq, Set.inter_comm]; rfl
  rw [hpi, ← seqL_seqL]
  refine (seqL_mono_right _ (le_wp_iff.mp (sTriple_iff_le_wp.mp h))).trans
    (le_wp_iff.mp (le_wp_spec fun b => ?_))
  refine (seq_mono (F.test_le i r g) F.trading).trans (F.seq_right.trans (F.mono id ?_))
  rintro ⟨a, c⟩ ⟨y, ⟨hy, hx₁⟩, hx, hq⟩
  change y = a at hy
  subst hy
  exact ⟨hq, hi.relRTC hx hx₁⟩

theorem FTriple.inv [Nonempty β] {m : Comp C β} {q : β → Set α} {i : Set α}
    (hi : Stable i (r ∪ g)) (h : FTriple F r g p m q) : FTriple F r g (p ∩ i) m fun b => q b ∩ i :=
  FTripleS.inv (S := fun _ => false) (s := true) hi h

/-- A stronger rely and a weaker guarantee. -/
@[gcongr] theorem FTripleS.mono_rg {r' g' : Set (α × α)} {m : Comp C β} {s : Bool} {S : β → Bool}
    {q : β → Set α} (hr : r' ⊆ r) (hg : g ⊆ g') (h : FTripleS F s r g p m S q) :
    FTripleS F s r' g' p m S q :=
  STriple.conseq subset_rfl (fun _ => F.mono_rg hr hg) h

/-- A triple taking the steps asked of it is a refinement, as `fTriple_iff_le_spec_assert`. -/
theorem fTripleS_iff_le_spec_assert [Nonempty β] {m : Comp C β} {S : β → Bool}
    {q : β → Set α} :
    FTripleS F false r g p m S q ↔
      m ≤ spec fun b => assert p ⨾ F.spec (S b) r g {x | x.2 ∈ q b} := by
  rw [FTripleS, STriple, ← seqL_spec, le_def, le_def]
  exact ⟨fun ⟨hd, hr⟩ => ⟨le_assert_seq_iff.mpr hd, fun b => le_assert_seq_iff.mpr (hr b)⟩,
    fun ⟨hd, hr⟩ => ⟨le_assert_seq_iff.mp hd, fun b => le_assert_seq_iff.mp (hr b)⟩⟩

/-- Parallel composition of triples taking steps: the composition steps where either thread
does (`RGFamily.par_le`). -/
theorem FTripleS.par [InfiniteSync C α] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r₁ r₂ g₁ g₂ : Set (α × α)} {p₁ p₂ : Set α}
    {S₁ : β₁ → Bool} {S₂ : β₂ → Bool} {q₁ : β₁ → Set α} {q₂ : β₂ → Set α}
    (h₁ : FTripleS F false r₁ g₁ p₁ m₁ S₁ q₁) (h₂ : FTripleS F false r₂ g₂ p₂ m₂ S₂ q₂)
    (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g) :
    FTripleS F false r g (p₁ ∩ p₂) (Comp.par m₁ m₂) (fun b => S₁ b.1 || S₂ b.2)
      fun b => q₁ b.1 ∩ q₂ b.2 := by
  rw [fTripleS_iff_le_spec_assert] at h₁ h₂ ⊢
  refine par_le_spec h₁ h₂ fun b₁ b₂ => (assert_par subset_rfl _ _).trans (seq_mono_right _ ?_)
  exact ((RGAlgebra.par_mono (F.mono_rg hr₁ subset_rfl) (F.mono_rg hr₂ subset_rfl)).trans
    F.par_le).trans ((F.mono_rg subset_rfl hg).trans (F.mono id fun _ hx => hx))

/-- Parallel composition: each thread relying on the environment and the other's guarantee,
from both preconditions, both postconditions (`RGTriple.par`). -/
theorem FTriple.par [InfiniteSync C α] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r₁ r₂ g₁ g₂ : Set (α × α)} {p₁ p₂ : Set α}
    {q₁ : β₁ → Set α} {q₂ : β₂ → Set α} (h₁ : FTriple F r₁ g₁ p₁ m₁ q₁)
    (h₂ : FTriple F r₂ g₂ p₂ m₂ q₂) (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g) :
    FTriple F r g (p₁ ∩ p₂) (Comp.par m₁ m₂) fun b => q₁ b.1 ∩ q₂ b.2 := by
  rw [fTriple_iff_le_spec_assert] at h₁ h₂ ⊢
  refine par_le_spec h₁ h₂ fun b₁ b₂ => (assert_par subset_rfl _ _).trans (seq_mono_right _ ?_)
  exact ((RGAlgebra.par_mono (F.mono_rg hr₁ subset_rfl) (F.mono_rg hr₂ subset_rfl)).trans
    F.par_le).trans ((F.mono_rg subset_rfl hg).trans (F.mono id fun _ hx => hx))

/-- A `for` loop over a list, by an invariant indexed by what is left of the list and the
accumulator (`RGTriple.forIn_list`). -/
theorem FTriple.forIn_list {κ : Type} [Nonempty γ] {L : List κ}
    {f : κ → γ → Comp C (ForInStep γ)} {I : List κ → γ → Set α} {Q : γ → Set α}
    (hstep : ∀ pre a suf b, pre ++ a :: suf = L → FTriple F r g (I (a :: suf) b) (f a b)
      fun s => match s with
        | .done b' => Q b'
        | .yield b' => I suf b')
    (hnil : ∀ b, I [] b ⊆ Q b) (b : γ) : FTriple F r g (I L b) (forIn L b f) Q := by
  have : Nonempty (ForInStep γ) := ⟨.done (Classical.arbitrary γ)⟩
  refine fTriple_iff_le_spec_assert.mpr (forIn_le_spec
    (S := fun suf b c => assert (I suf b) ⨾ F.spec false r g {x | x.2 ∈ Q c})
    (fun pre a suf b h => fTriple_iff_le_spec_assert.mp ?_)
    (fun b => fTriple_iff_le_spec_assert.mp (FTriple.pure (hnil b))) b)
  refine FTriple.bind (hstep pre a suf b h) fun s => ?_
  cases s with
  | done b' => exact FTriple.pure subset_rfl
  | yield b' => exact fTriple_iff_le_spec_assert.mpr le_rfl

/-- A `while` or `repeat` loop, by an invariant and a variant on the accumulator
(`RGTriple.loop`). -/
theorem FTriple.loop [Nonempty γ] {f : Unit → γ → Comp C (ForInStep γ)} {I Q : γ → Set α}
    (v : γ → ℕ) (hdec : ∀ b b', ¬ v b' < v b → (f () b).ret (.yield b') = (f () b).div)
    (hstep : ∀ b, FTriple F r g (I b) (f () b) fun s => match s with
      | .done b' => Q b'
      | .yield b' => I b') (b : γ) :
    FTriple F r g (I b) (forIn Lean.Loop.mk b f) Q := by
  have : Nonempty (ForInStep γ) := ⟨.done (Classical.arbitrary γ)⟩
  refine fTriple_iff_le_spec_assert.mpr (loopForIn_le_spec
    (S := fun b c => assert (I b) ⨾ F.spec false r g {x | x.2 ∈ Q c}) hdec
    (fun b => fTriple_iff_le_spec_assert.mp ?_) b)
  refine FTriple.bind (hstep b) fun s => ?_
  cases s with
  | done b' => exact FTriple.pure subset_rfl
  | yield b' => exact fTriple_iff_le_spec_assert.mpr le_rfl

/-- A `while` or `repeat` loop whose termination rests on the state, by an invariant indexed by
a bound (`RGTriple.loop_ghost`). -/
theorem FTriple.loop_ghost [Nonempty γ] {f : Unit → γ → Comp C (ForInStep γ)}
    {I : ℕ → γ → Set α} {Q : γ → Set α}
    (hstep : ∀ k b, FTriple F r g (I k b) (f () b) fun s => match s with
      | .done b' => Q b'
      | .yield b' => ⋃ n, ⋃ (_ : n < k), I n b') (b : γ) :
    FTriple F r g (⋃ k, I k b) (forIn Lean.Loop.mk b f) Q := by
  have : Nonempty (ForInStep γ) := ⟨.done (Classical.arbitrary γ)⟩
  have h : ∀ k b, FTriple F r g (I k b) (forIn Lean.Loop.mk b f) Q := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro b
      rw [forIn_loop_unfold]
      refine FTriple.bind (hstep k b) fun s => ?_
      cases s with
      | done b' => exact FTriple.pure subset_rfl
      | yield b' => exact FTriple.pre_iUnion fun n => FTriple.pre_iUnion fun hn => ih n hn b'
  exact FTriple.pre_iUnion fun k => h k b

/-- A `while` or `repeat` loop that need not exit, by an invariant: each iteration either
continues, taking a step, into the invariant, or exits into the postcondition
(`RGPTriple.while_`). -/
theorem FTriple.while_partial (f : Unit → γ → Comp C (ForInStep γ)) {I Q : γ → Set α}
    (hstep : ∀ b, FTripleS rgpFamily false r g (I b) (f () b)
      (fun s => match s with
        | .yield _ => true
        | .done _ => false)
      fun s => match s with
        | .yield b' => I b'
        | .done c => Q c) (b : γ) :
    FTriple rgpFamily r g (I b) (forIn Lean.Loop.mk b f) Q :=
  RGPTriple.while_ f (fun b => STriple.conseq subset_rfl (fun s => by cases s <;> exact le_rfl)
    (hstep b)) b

/-- A total specification from where `S` holds meets one whose rely and guarantee agree with its
own on steps from `S`, when its rely and guarantee keep `S`: as for partial ones
(`test_seq_rgSpec_le`), the rely and guarantee making up one specification
(`rely_conj_guar_eq`). -/
theorem _root_.RGAlgebra.test_seq_rgt_le_restrict [InfiniteSync C α] {S : Set α}
    {r g r' g' q : Set (α × α)} (hS : Stable S (r' ∪ g')) (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r')
    (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g) : (τ S : C) ⨾ rgt r' g' q ≤ rgt r g q := by
  rw [rgt_eq, rgt_eq, rely_conj_guar_eq, rely_conj_guar_eq]
  exact (test_seq_conj_le _ _ _).trans (conj_mono (test_seq_rgSpec_le hS hr hg)
    ((seq_mono_left (test_le_nil _) _).trans (nil_seq _).le))

/-- A partial specification of a union is the join of the parts'. -/
theorem _root_.RGAlgebra.rgp_iUnion {ι : Sort*} [Nonempty ι] (r g : Set (α × α))
    (q : ι → Set (α × α)) : (rgp r g (⋃ i, q i) : C) = ⨆ i, rgp r g (q i) := by
  simp only [rgp, pspec, relSpec_iUnion, conj_iSup]

/-- A partial triple gives a partial precondition: from where its precondition holds, and every
result its postcondition allows is related as asked (`rgt_le_wp_of_rgTriple`, partially). -/
theorem rgp_le_wp_of_rgpTriple [Nonempty β] {m : Comp C β} {q' : β → Set α}
    {q : β → Set (α × α)} {D : Set (α × α)} (ht : RGPTriple r g p m q')
    (hD : ∀ x ∈ D, x.2 ∈ p ∧ ∀ b y, y ∈ q' b → (x.1, y) ∈ q b) :
    (rgp r g D : C) ≤ wp m fun b => rgp r g (q b) := by
  rw [← rgp_seq_test_eq (q := D) (p := p) fun x hx => (hD x hx).1]
  refine le_wp_iff.mpr ?_
  rw [← seqL_seqL]
  refine (seqL_mono_right _ ht).trans (le_wp_iff.mp (le_wp_spec fun b => ?_))
  refine (rgp_seq _ _).trans (rgp_mono ?_)
  rintro ⟨x₁, z⟩ ⟨y, hy, hz⟩
  exact (hD (x₁, y) hy).2 b z hz

/-- A total triple run inside `S`, which its rely and guarantee keep, holds under any rely and
guarantee agreeing with its own on steps from `S` (`RGPTriple.restrict`, totally). -/
theorem RGTriple.restrict [InfiniteSync C α] [Nonempty β] {S : Set α} {r g r' g' : Set (α × α)}
    {m : Comp C β} {q : β → Set α} (hp : p ⊆ S) (hS : Stable S (r' ∪ g'))
    (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r') (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g)
    (h : RGTriple r' g' p m q) : RGTriple r g p m q := by
  have hpS : (τ p : C) = τ S ⨾ τ p := by
    rw [test_seq]
    exact congrArg _ (inf_eq_right.mpr hp).symm
  unfold RGTriple at h ⊢
  rw [hpS, ← seqL_seqL]
  refine (seqL_mono_right _ h).trans ?_
  rw [seqL_spec]
  exact spec_mono fun _ => test_seq_rgt_le_restrict hS hr hg

end Comp

/-- From a phase `S` that its rely and guarantee keep, a total specification restricted to `S`
meets one whose rely and guarantee agree with its own on steps from `S`, and ends in `S`. -/
theorem test_seq_rgt_le_phase [InfiniteSync C α] {S : Set α} {r' g' : Set (α × α)}
    (hS : Stable S (r' ∪ g')) (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r') (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g)
    (q : Set (α × α)) : (τ S : C) ⨾ rgt r' g' q ≤ rgt r g ({p | p.1 ∈ S → p.2 ∈ S} ∩ q) :=
  (seq_mono_right _ (rgt_trading _ _ _).le).trans ((test_seq_rgt_le_restrict hS hr hg).trans
    (rgt_mono fun _ hp => ⟨fun h => hS.relRTC hp.1 h, hp.2⟩))

namespace RGFamily

/-- A total specification leaf, used from a phase `S` that its rely and guarantee keep, under
any family whose rely and guarantee agree with its own on steps from `S`: the state is in `S`
before it, and the leaf ends in `S`. -/
theorem le_wp_spec_rgt_phase [InfiniteSync C α] (F : RGFamily C α) {β : Type} [Nonempty β]
    {S : Set α} {r' g' : Set (α × α)} {t q : β → Set (α × α)} {s : Bool}
    (hS : Stable S (r' ∪ g')) (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r') (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g) :
    F.spec s r g {x | (∀ b, x ∈ relResid (q b)
        (relRTC (r ∪ g) ∩ ({p | p.1 ∈ S → p.2 ∈ S} ∩ t b))) ∧ x.2 ∈ S} ≤
      Comp.wp (Comp.spec fun b => (rgt r' g' (t b) : C)) fun b => F.spec s r g (q b) :=
  F.le_wp_spec_phase fun b => (test_seq_rgt_le_phase hS hr hg (t b)).trans F.rgt_le

end RGFamily

end RGAlgebra
