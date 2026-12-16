import RGAlgebra.Presheaf.Basic
import RGAlgebra.GuarSeq

/-!
# Running a program on a larger state

A program over `ρ` runs on a larger state `σ` that maps to it, with its own steps kept within a
relation `E` (`keep`): pull it back along the map, then guarantee `E`. With `GuarSeq` this is a
map of command algebras, so `keep` carries a program along (`Comp.map`). A program that never
touches a ghost component of the state, run on the state with the ghost, its steps keeping the
ghost unchanged, is how an implementation's code is related to the same code in proofs with
ghost state: each atomic step goes to the one that changes the real part alike and keeps the
rest (`map_keep_atomic_le`).
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

/-! ### Running a program on a larger state, its steps kept within a relation -/

section Keep

open Presheaf

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, GuarSeq (K σ) σ] {σ ρ : Type} (h : σ → ρ)
  (E : Set (σ × σ))

/-- Run commands over `ρ` on the states `σ` that map to it, with every program step within
`E`: pull back along `h`, then guarantee `E`. -/
noncomputable def keep : SeqHom (K ρ) (K σ) := (guarHom E).comp (pull h)

theorem keep_apply (c : K ρ) : keep h E c = guar E ⋒ pull h c :=
  rfl

/-- A padded step, run on `σ`: a padded step of what `E` allows, when a step that `E` allows and
that `h` sees as no change changes nothing. -/
theorem keep_pstep_le (hE : E ∩ relPre h (Set.diagonal ρ) ⊆ Set.diagonal σ) (w : Set (ρ × ρ)) :
    keep h E (pstep w : K ρ) ≤ (pstep (E ∩ relPre h w) : K σ) := by
  rw [keep_apply, pstep, idle, (pull h).map_seq, (pull h).map_seq, (pull h).map_seq,
    pull_fiter, pull_atom, pull_skip, pull_step, relPre_univ]
  exact guar_conj_pstep_le hE (relPre h w)

/-- An atomic step, run on `σ`: the atomic step that, wherever `E` allows, changes the state as
the original does what `h` sees, and returns the same. -/
theorem map_keep_atomic_le (hE : E ∩ relPre h (Set.diagonal ρ) ⊆ Set.diagonal σ) {γ : Type}
    {f : ρ → γ × ρ} {f' : σ → γ × σ}
    (hf : ∀ x ∈ E, ∀ a, f (h x.1) = (a, h x.2) → f' x.1 = (a, x.2)) :
    Comp.map (keep h E) (Comp.atomic f : Comp (K ρ) γ) ≤ Comp.atomic f' := by
  unfold Comp.atomic
  rw [Comp.map_spec]
  refine Comp.spec_mono fun a => (keep_pstep_le h E hE _).trans ?_
  exact seq_mono (seq_mono le_rfl (step_mono fun x hx => hf x hx.1 a hx.2)) le_rfl

end Keep

end RGAlgebra
