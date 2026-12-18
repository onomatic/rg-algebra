import Obs.LibStages
import RGAlgebraTest.LocalVar

/-!
# Liberation at the first and last states, over runs

Commands over runs of three cells have Meinicke and Hayes's stage laws
(`Obs.Cmd.instLiberationStages`), so the theorems the algebra derives from them hold there:
liberating a sequence lies within the sequence of liberations, and freedom of a variable is
closed under `⨾`.
-/

namespace LibStagesTest

open RGAlgebra RGAlgebra.SeqAlgebra RGAlgebra.Steps Obs LocalVarTest

/-- Commands over runs of the three cells have liberation at the first and last states. -/
noncomputable example : LiberationStages K St (Fin 3) := inferInstance

/-- Liberating the junction of a sequence at either side is the same. -/
example (c d : K) :
    Liberation.lib xa (c ⨾ LiberationStages.first xa d) =
      Liberation.lib xa (LiberationStages.last xa c ⨾ d) :=
  LiberationStages.lib_seq_first_eq_last xa c d

/-- Freedom of a variable is closed under `⨾`, from the stage laws. -/
example {c d : K} (hc : Liberation.Free xa c) (hd : Liberation.Free xa d) :
    Liberation.Free xa (c ⨾ d) :=
  LiberationStages.Free.seq hc hd

/-- A step is liberated at its first state as its relation is. -/
example (r : Set (St × St)) :
    LiberationStages.first (C := K) yc (π r) = π (firstR yc r) :=
  LiberationStages.first_step yc r

/-- And at its last state. -/
example (r : Set (St × St)) :
    LiberationStages.last (C := K) yc (π r) = π (lastR yc r) :=
  LiberationStages.last_step yc r

end LibStagesTest
