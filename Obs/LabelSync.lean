import Obs.Labels
import RGAlgebra.Presheaf.LabelSync

/-!
# Runs of two threads synchronise

Commands over runs of two threads are a two-thread algebra in their own right
(`Cmd.instTwoThreadAlgebra`), and also the labelled layer's commands over the labels of two
threads (`RGAlgebra.Labelled.twoThread`), whose two threads' views synchronise step by step
(`RGAlgebra.Labelled.twoThreadSync`). The two are the same algebra: a step of one thread is a
step labelled by it (`Cmd.stepCmd_eq`). So runs synchronise (`Cmd.instTwoThreadSync`), and the
rely-guarantee rule for coupled refinement (`RGAlgebra.CoupledRefS.par_rg`) holds over runs.

## Main results

* `Cmd.instTwoThreadAlgebra_eq` : runs of two threads are the labelled layer's two threads.
* `Cmd.instTwoThreadSync` : runs of two threads synchronise.
-/

namespace Obs

open RGAlgebra

namespace Cmd

variable (S : Type)

/-- Runs of two threads are the labelled layer's commands over two threads' labels. -/
theorem instTwoThreadAlgebra_eq :
    (instTwoThreadAlgebra : TwoThreadAlgebra (Cmd (Flagged.fails (Runs S Agent2))) S) =
      Labelled.twoThread (fun L => Cmd (Flagged.fails (Runs S L))) := by
  unfold instTwoThreadAlgebra Labelled.twoThread
  dsimp only
  congr 1 <;> funext r <;> rw [stepCmd_eq] <;> congr 1 <;> ext ⟨a, l, b⟩ <;>
    cases l <;> simp [labelled, stepsOf, Labelled.onThread2]

/-- **Runs of two threads synchronise.** -/
instance instTwoThreadSync : TwoThreadSync (Cmd (Flagged.fails (Runs S Agent2))) S :=
  (instTwoThreadAlgebra_eq S) ▸ Labelled.twoThreadSync (fun L => Cmd (Flagged.fails (Runs S L))) S

end Cmd

end Obs
