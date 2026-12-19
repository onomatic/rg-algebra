import Obs

/-!
# Weak meets of sets, and parallel composition of families, over runs

Commands over runs have weak meets of every set (`RGAlgebra.WeakComplete`) and, over label
types, pulling back preserves them (`RGAlgebra.LabelledComplete`). So parallel composition of a
family of threads (`RGAlgebra.Labelled.bigPar`) applies to them: over `Bool` it is the runs
model's `∥`, threads in two groups are the groups in parallel, and replication unfolds.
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

end RGAlgebraTest.BigPar
