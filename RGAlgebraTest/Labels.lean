import RGAlgebra
import Obs

/-!
# Parallel composition as a span, over runs

Commands over runs with labels of any type form a `Labelled` family with labelled steps
(`Obs.Cmd.instLabelled`, `Obs.Cmd.instLabelledSteps`). So over the labels of one thread they form a
rely-guarantee algebra with tests and synchronised steps in which `∥` is not a primitive: it is
the span over two threads, and each of its laws is a theorem (`RGAlgebra.Labelled.rga`,
`RGAlgebra.Labelled.syncSteps`).
-/

namespace RGAlgebraTest.Labels

open RGAlgebra Obs

/-- Commands over runs of states `σ`, with labels `L`. -/
abbrev K (σ L : Type) := Cmd (Flagged.fails (Runs σ L))

variable (σ : Type)

/-- A rely-guarantee algebra over runs whose `∥` is the span over two threads. -/
noncomputable example : RelyGuaranteeAlgebra (K σ Thread) := Labelled.rga (K σ)

/-- With tests and steps synchronised by `∥` and `⋒`. -/
noncomputable example :
    letI := Labelled.rga (K σ)
    letI := Labelled.tests (K σ) (σ := σ)
    SyncSteps (K σ Thread) σ :=
  Labelled.syncSteps (K σ)

/-- The span: pull back to two threads, conjoin, forget which thread acted. -/
example (c d : K σ Thread) :
    Labelled.par c d = Labelled.push Thread2.merge
      (ConjAlgebra.conj (Labelled.pull Thread2.fst c) (Labelled.pull Thread2.snd d)) := rfl

end RGAlgebraTest.Labels
