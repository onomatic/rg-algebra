import RGAlgebra.SpecFamily
import RGAlgebra.RGSpecAttr

/-!
# Contracts and nondeterminism inside programs

Statements a program may contain, in the style of Dafny, and their rules for `rg_vcgen`:

* `Comp.assertion p`, Dafny's `assert`: abort where `p` fails. Proving a program against a
  specification that does not abort proves that the assertion holds there
  (`RGFamily.le_wp_assertion`).
* `Comp.assume p`: go on only where `p` holds; elsewhere the program has no runs
  (`RGFamily.le_wp_assume`).
* `Comp.choice m m'`, Dafny's `if *`, and `Comp.nondet f`, a choice over a family: every branch
  must meet the specification (`RGFamily.le_wp_choice`, `RGFamily.le_wp_nondet`).
* `Comp.pick P`, Dafny's `var b :| P b`: some `b` with `P s b` in the current state `s`, any of
  them; that one exists is asserted.
* `Comp.method pre post body`, a method with its contract written into it: `pre` is asserted on
  entry, and `post b`, relating the entry state to the exit state, Dafny's `old`, on exit.
* `Comp.contract r g pre post`, the contract as a program of its own: the specification
  statement, from `pre`, relating by `post` under rely `r` and guarantee `g`; it aborts outside
  `pre`. It may stand in a program for code not yet written, and code meeting the contract
  refines it.

These are not a second kind of specification: an assertion is a command of the algebra
(`assert`), and so is a contract (`assert` then `rgt`). Their rules are those of the algebra,
written for any family of specifications.
-/

namespace RGAlgebra

open SeqAlgebra RelyGuaranteeAlgebra

variable {α : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  {β : Type}

namespace Comp

/-- Dafny's `assert p`: abort where `p` fails. -/
def assertion (p : Set α) : Comp C Unit := cmd (assert p)

/-- Go on only where `p` holds. -/
def assume (p : Set α) : Comp C Unit := test p

/-- Some `b` with `P s b`, `s` the current state, any of them: that one exists is asserted. -/
def pick (P : α → β → Prop) : Comp C β := do
  assertion (C := C) {s | ∃ b, P s b}
  nondet fun b => do
    assume (C := C) {s | P s b}
    pure b

/-- A method with its contract: `pre` asserted on entry, and `post b`, relating the entry
state to the exit state, on exit. -/
def method (pre : Set α) (post : β → Set (α × α)) (body : Comp C β) : Comp C β := do
  let s₀ ← read (C := C) (id : α → α)
  assertion (C := C) pre
  let b ← body
  assertion (C := C) {s | (s₀, s) ∈ post b}
  pure b

/-- The contract as a program: from `pre`, relating by `post b`, under rely `r` and guarantee
`g`; it aborts outside `pre`. -/
def contract (r g : Set (α × α)) (pre : Set α) (post : β → Set (α × α)) : Comp C β :=
  seqL (assert pre) (spec fun b => rgt r g (post b))

omit [SyncSteps C α] in
@[rg_unfold] theorem pick_eq (P : α → β → Prop) :
    (pick P : Comp C β) = (do
      assertion (C := C) {s | ∃ b, P s b}
      nondet fun b => do
        assume (C := C) {s | P s b}
        pure b) := rfl

omit [SyncSteps C α] in
@[rg_unfold] theorem method_eq (pre : Set α) (post : β → Set (α × α)) (body : Comp C β) :
    method pre post body = (do
      let s₀ ← read (C := C) (id : α → α)
      assertion (C := C) pre
      let b ← body
      assertion (C := C) {s | (s₀, s) ∈ post b}
      pure b) := rfl

@[rg_unfold] theorem contract_eq (r g : Set (α × α)) (pre : Set α) (post : β → Set (α × α)) :
    (contract r g pre post : Comp C β) = seqL (assert pre) (spec fun b => rgt r g (post b)) :=
  rfl

/-- Either branch meets what the choice must. -/
theorem le_wp_choice {x : C} {m m' : Comp C β} {Q : β → C} (h : x ≤ wp m Q)
    (h' : x ≤ wp m' Q) : x ≤ wp (choice m m') Q := by
  rw [le_wp_iff] at *
  refine ⟨?_, fun b => ?_⟩
  · change x ⨾ (m.div ⊔ m'.div) ≤ _
    rw [seq_sup_right]
    exact sup_le h.1 h'.1
  · change x ⨾ (m.ret b ⊔ m'.ret b) ≤ _
    rw [seq_sup_right]
    exact sup_le (h.2 b) (h'.2 b)

/-- Every branch meets what the choice must. -/
theorem le_wp_nondet {ι : Type*} [Nonempty ι] {x : C} {f : ι → Comp C β} {Q : β → C}
    (h : ∀ i, x ≤ wp (f i) Q) : x ≤ wp (nondet f) Q := by
  have h := fun i => le_wp_iff.mp (h i)
  refine le_wp_iff.mpr ⟨?_, fun b => ?_⟩
  · change x ⨾ (⨆ i, (f i).div) ≤ _
    rw [seq_iSup_right]
    exact iSup_le fun i => (h i).1
  · change x ⨾ (⨆ i, (f i).ret b) ≤ _
    rw [seq_iSup_right]
    exact iSup_le fun i => (h i).2 b

end Comp

namespace RGFamily

variable (F : RGFamily C α) {r g : Set (α × α)}

/-- An assertion: it must hold, and then the postcondition. -/
theorem le_wp_assertion {s : Bool} (p : Set α) (q : Set (α × α)) :
    F.spec s r g {x | x.2 ∈ p ∧ x ∈ q} ≤
      Comp.wp (Comp.assertion (C := C) p) fun _ => F.spec s r g q :=
  Comp.le_wp_cmd ((F.seq_assert (q := {x | x.2 ∈ p ∧ x ∈ q}) fun _ hx => hx.1).trans_le
    (F.mono id fun _ hx => hx.2))

/-- An assumption: where it holds, the postcondition. -/
theorem le_wp_assume {s : Bool} (p : Set α) (q : Set (α × α)) :
    F.spec s r g {x | x.2 ∈ p → x ∈ q} ≤
      Comp.wp (Comp.assume (C := C) p) fun _ => F.spec s r g q := by
  refine Comp.le_wp_cmd ((seq_mono_right _ (F.test_le p r g)).trans
    (F.seq_left.trans (F.mono id ?_)))
  rintro ⟨a, c⟩ ⟨b, hab, hbc, hb⟩
  obtain rfl : c = b := hbc
  exact hab hb

/-- A choice: the preconditions of both branches. A step owed by either is owed. -/
theorem le_wp_choice {m m' : Comp C β} {Q : β → C} {s₁ s₂ : Bool} {q₁ q₂ : Set (α × α)}
    (h : F.spec s₁ r g q₁ ≤ Comp.wp m Q) (h' : F.spec s₂ r g q₂ ≤ Comp.wp m' Q) :
    F.spec (s₁ || s₂) r g (q₁ ∩ q₂) ≤ Comp.wp (Comp.choice m m') Q :=
  Comp.le_wp_choice ((F.mono (fun h => by simp [h]) Set.inter_subset_left).trans h)
    ((F.mono (fun h => by simp [h]) Set.inter_subset_right).trans h')

/-- A choice over a family: the preconditions of every branch. -/
theorem le_wp_nondet {ι : Type*} [Nonempty ι] {f : ι → Comp C β} {Q : β → C} {s : Bool}
    {q : ι → Set (α × α)} (h : ∀ i, F.spec s r g (q i) ≤ Comp.wp (f i) Q) :
    F.spec s r g (⋂ i, q i) ≤ Comp.wp (Comp.nondet f) Q :=
  Comp.le_wp_nondet fun i => (F.mono id (Set.iInter_subset q i)).trans (h i)

end RGFamily

end RGAlgebra
