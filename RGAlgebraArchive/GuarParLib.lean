import RGAlgebraArchive.ParLiberation
import RGAlgebraArchive.LibSpec
import RGAlgebra.AtomicSteps

/-!
# Running a havoc thread alongside is not a liberation

Archived with `RGAlgebraArchive.ParLiberation`. The probes of `P ∥ ·` step by step are in
`RGAlgebra.GuarPar`.

The least choice of remainders is the commands `P` already absorbs, `P ∥ a = a`. On these
`P ∥ ·` is the identity, so it preserves every meet, and the adjunction exists with no
hypotheses (`relAdj_absorb`): `L = P ∥ ·`. But the result is not a liberation. It adds
interference by `P` and nothing else, and it fails the cylindric law (20)
(`not_isLiberation_guar_par`): an environment step in `H` and a program step in `H` have no
meet, yet alongside `P` both contain the program step (`guar_par_inf`).
-/

namespace RGAlgebra.Archive

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-! ### The commands `P` absorbs -/

/-- On the commands it absorbs, `P ∥ ·` is the identity, so it is its own relative left
adjoint there. -/
theorem relAdj_absorb {P : C} (hskip : skip ≤ P) (hPP : P ∥ P ≤ P) :
    RelAdj P (fun a => P ∥ a = a) (P ∥ ·) := by
  have hle : ∀ c : C, c ≤ P ∥ c := fun c =>
    calc c = skip ∥ c := (skip_par c).symm
      _ ≤ P ∥ c := par_mono hskip le_rfl
  refine ⟨fun c => ?_, fun c a ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← par_assoc]
    exact le_antisymm (par_mono hPP le_rfl) (par_mono (hle P) le_rfl)
  · exact (hle c).trans (h.trans (hle a))
  · rw [ha] at h
    exact (par_mono_right P h).trans ha.le

section Atomic

variable [AtomicSteps C α] {H H' : Set (α × α)}

/-- `P ∥ ·` does not preserve meets: an environment and a program step in `H` have no meet,
yet alongside `P` both contain the program step. -/
theorem guar_par_inf (hH : H' ⊆ H) :
    (guar H ∥ ε H' : C) ⊓ guar H ∥ π H' = π H' ∧ (guar H ∥ (ε H' ⊓ π H') : C) = ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [guar_par_env hH, guar_par_step, ← atom_step, AtomicSteps.atom_inf, Set.inter_self,
      Set.inter_empty]
  · rw [inf_comm, step_inf_env, guar_par_bot]

/-- So running `guar H` alongside is not a liberation: it fails the cylindric law (20). -/
theorem not_isLiberation_guar_par (hne : H.Nonempty) :
    ¬ IsLiberation (fun c : C => guar H ∥ c) := by
  intro hE
  have h := hE.lib_inf (ε H) (π H)
  rw [guar_par_step, (guar_par_inf le_rfl).2, guar_par_env le_rfl, ← atom_step,
    AtomicSteps.atom_inf, Set.inter_self, Set.inter_empty, atom_step] at h
  exact hne.ne_empty (step_eq_bot_iff.mp h.symm)

end Atomic

end RGAlgebra.Archive
