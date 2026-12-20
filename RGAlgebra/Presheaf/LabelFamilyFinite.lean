import RGAlgebra.Presheaf.LabelFamily
import RGAlgebra.RGSpec
import RGAlgebra.Presheaf.LabelSteps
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
* `Labelled.bigPar_empty` : over no threads, `skip`.
* `Labelled.bigPar_eq_parBig` : over any finite nonempty type, the fold.
* `Labelled.bigPar_eq_parBig_of_skip` : over any finite type, the fold, given the same `skip`.
-/

universe u

namespace RGAlgebra

open Labelled

namespace Labelled

section Empty

variable {K : Type → Type u} {σ : Type} [∀ L, ConjAlgebra (K L)] [∀ L, SeqTests (K L) (Set σ)]
  [Labelled K] [LabelledSteps K σ] [∀ L, WeakComplete (K L)]

/-- **No threads: `skip`**, the unit of `∥`. The weak meet of no commands is `chaos`, over the
labels of the environment alone, and pushed to one thread's labels it lets only the environment
act. -/
theorem bigPar_empty (I : Type) [DecidableEq I] [IsEmpty I] (c : I → K Thread) :
    bigPar I c = Labelled.skip := by
  rw [bigPar, Set.range_eq_empty, ConjAlgebra.sConj_empty, LabelledSteps.chaos_eq,
    push_iter_latom, LabelledSteps.push_latom, Labelled.skip]
  congr 2
  funext l'
  ext x
  cases l' <;> simp only [ThreadI.merge, onThread, Set.mem_iUnion, Set.mem_univ, exists_prop,
    and_true, Set.mem_empty_iff_false, iff_false, iff_true]
  · rintro (_ | i)
    · simp_all
    · exact isEmptyElim i
  · exact ⟨none, rfl⟩

end Empty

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

/-- **Over any finite type, the fold of `∥`**, none included, when the algebra's `skip` is the
labelled one, as the runs model's is (`Obs.Cmd.labelled_skip`). -/
theorem bigPar_eq_parBig_of_skip {σ : Type} [∀ L, SeqTests (K L) (Set σ)] [LabelledSteps K σ]
    (hskip : (Labelled.skip : K Thread) = RelyGuaranteeAlgebra.skip) (I : Type) [Fintype I]
    [DecidableEq I] (c : I → K Thread) : bigPar I c = parBig Finset.univ c := by
  rcases isEmpty_or_nonempty I with hI | hI
  · rw [bigPar_empty, hskip, Finset.univ_eq_empty, parBig_empty]
  · exact bigPar_eq_parBig hpar I c

end Labelled

end RGAlgebra
