import Obs
import RGAlgebra.Presheaf.LabelFamilyFinite

/-!
# Weak meets of sets, and parallel composition of families, over runs

Commands over runs have weak meets of every set (`RGAlgebra.WeakComplete`) and, over label
types, pulling back preserves them (`RGAlgebra.LabelledComplete`). So parallel composition of a
family of threads (`RGAlgebra.Labelled.bigPar`) applies to them: over `Bool` it is the runs
model's `∥`, threads in two groups are the groups in parallel, and replication unfolds. For
finitely many threads it is the runs model's fold of `∥`, so the rely-guarantee rule for
finitely many threads applies; any finite number of copies has its own rule.
-/

open Obs RGAlgebra

namespace RGAlgebraTest.BigPar

variable {S : Type}

/-- Commands over runs, over label types. -/
abbrev K (S : Type) : Type → Type := fun L => Cmd (Flagged.fails (Runs S L))

/-- The weak meet is the greatest lower bound in the weak order. -/
example (T : Set (K S Thread)) (X : K S Thread) (h : ∀ c ∈ T, X ⋒ c = X) :
    X ⋒ ConjAlgebra.sConj T = X :=
  ConjAlgebra.conj_sConj_of_forall h

/-- Over `Bool`, parallel composition of the family is the runs model's `∥`. -/
example (c d : K S Thread) : Labelled.bigPar (K := K S) Bool (fun b => cond b c d) = c ∥ d :=
  (Labelled.bigPar_pair c d).trans (Cmd.labelled_par c d)

/-- Infinitely many threads, in two infinite groups. -/
example (c : ℕ ⊕ ℕ → K S Thread) :
    Labelled.bigPar (K := K S) (ℕ ⊕ ℕ) c =
      Labelled.par (Labelled.bigPar ℕ (c ∘ Sum.inl)) (Labelled.bigPar ℕ (c ∘ Sum.inr)) :=
  Labelled.bigPar_sum c

/-- One thread of infinitely many aborting aborts them all. -/
example (c : ℕ → K S Thread) (h : c 7 = ⊤) : Labelled.bigPar (K := K S) ℕ c = ⊤ :=
  Labelled.bigPar_top h

/-- Infinitely many copies of a command: one more beside them changes nothing. -/
example (c : K S Thread) : Labelled.rep c = Labelled.par c (Labelled.rep c) :=
  Labelled.rep_unfold c

/-- No threads: the runs model's `skip`. -/
example (c : Empty → K S Thread) : Labelled.bigPar Empty c = Cmd.skip (P := Runs S) :=
  (Labelled.bigPar_empty Empty c).trans Cmd.labelled_skip

/-- Finitely many threads: the runs model's fold of `∥`. -/
example (c : Fin 3 → K S Thread) : Labelled.bigPar (Fin 3) c = parBig Finset.univ c :=
  Labelled.bigPar_eq_parBig Cmd.labelled_par (Fin 3) c

/-- So the rely-guarantee rule for finitely many threads applies. -/
example (r : Set (S × S)) (g q : Fin 3 → Set (S × S)) :
    Labelled.bigPar (K := K S) (Fin 3)
        (fun i => rgt (r ∪ ⋃ j ∈ Finset.univ.erase i, g j) (g i) (q i)) ≤
      rgt r (⋃ i ∈ Finset.univ, g i) (⋂ i ∈ Finset.univ, q i) := by
  rw [Labelled.bigPar_eq_parBig Cmd.labelled_par]
  exact rgt_introduce_parBig _ r g q

/-- Any finite number of copies, each relying on the others' guarantee. -/
example (r g q : Set (S × S)) (h : (RelyGuaranteeAlgebra.skip : K S Thread) ≤ rgt r g q) :
    parStar (rgt (r ∪ g) g q : K S Thread) ≤ rgt r g q :=
  rgt_introduce_parStar r g q h

end RGAlgebraTest.BigPar
