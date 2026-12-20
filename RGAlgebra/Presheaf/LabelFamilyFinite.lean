import RGAlgebra.Presheaf.LabelFamily
import RGAlgebra.RGSpec
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Finitely many threads

For a finite family of threads, parallel composition of the family (`Labelled.bigPar`) is the
fold of `∥` over it (`parBig`), in any rely-guarantee algebra on the commands over thread labels
whose `∥` is the span (`bigPar_eq_parBig`), as the runs model's is (`Obs.Cmd.labelled_par`).
So the rely-guarantee rule for finitely many threads (`rgt_introduce_parBig`) applies to it, and
no law beyond those of weak meets is needed. The proof adds one thread at a time
(`Labelled.bigPar_option`), over `Fin (n + 1)`, then renames.

## Main results

* `Labelled.bigPar_fin` : over `Fin (n + 1)`, the fold.
* `Labelled.bigPar_eq_parBig` : over any finite nonempty type, the fold.
-/

universe u

namespace RGAlgebra

open Labelled

namespace Labelled

variable {K : Type → Type u} [∀ L, ConjAlgebra (K L)] [Labelled K] [∀ L, WeakComplete (K L)]
  [LabelledComplete K] [RelyGuaranteeAlgebra (K Thread)]
  (hpar : ∀ c d : K Thread, Labelled.par c d = RelyGuaranteeAlgebra.par c d)
include hpar

/-- Over `Fin (n + 1)`, parallel composition of the family is the fold of `∥`. -/
theorem bigPar_fin (n : ℕ) (c : Fin (n + 1) → K Thread) :
    bigPar (Fin (n + 1)) c = parBig Finset.univ c := by
  induction n with
  | zero =>
    rw [← bigPar_equiv (Equiv.equivPUnit.{1} (Fin 1)).symm, bigPar_unique, parBig, Fin.univ_succ,
      Finset.fold_cons, Finset.univ_eq_empty, Finset.map_empty, Finset.fold_empty, par_skip]
    rfl
  | succ n ih =>
    have : Nonempty (Fin (n + 1)) := ⟨0⟩
    rw [← bigPar_equiv (finSuccEquiv (n + 1)).symm, bigPar_option, hpar, parBig, Fin.univ_succ,
      Finset.fold_cons, Finset.fold_map]
    rw [ih, parBig]
    congr 1

/-- **Over any finite nonempty type, parallel composition of the family is the fold of `∥`.** -/
theorem bigPar_eq_parBig (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (c : I → K Thread) : bigPar I c = parBig Finset.univ c := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e : I ≃ Fin (n + 1) := (Fintype.equivFin I).trans (finCongr hn)
  rw [← bigPar_equiv e.symm, bigPar_fin hpar, parBig, parBig,
    ← Finset.univ_map_equiv_to_embedding e.symm, Finset.fold_map]
  rfl

end Labelled

end RGAlgebra
