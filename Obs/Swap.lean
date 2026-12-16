import Obs.Atomic
import Obs.RGA
import RGAlgebra.GuarSeq

/-!
# Swapping the program and the environment

Relabelling every step of the program as the environment's and back (`Agent.swap`) is an
involution of the labels, so pulling commands back along it is an involutive automorphism of
their order (`Cmd.swapIso`). It is a map of command algebras, as any pullback along a
relabelling is, and commutes with `⋒`, as pullback along a surjection does. It takes a program
step command to the environment step command on the same states and back
(`Cmd.pull_swap_stepCmd`). So runs have the mixin `RGAlgebra.Swap` (`Cmd.instSwap`), and with
`RGAlgebra.GuarSeq` every iterated atom splits over `⨾`.

## Main results

* `Cmd.swapIso` : pulling back along the swap, as an order automorphism.
* `Cmd.pull_swap_stepCmd` : it exchanges program and environment steps.
* `Cmd.instSwap` : runs have the mixin `RGAlgebra.Swap`.
-/

namespace Obs

/-- The program's steps as the environment's, and the environment's as the program's. -/
def Agent.swap : Agent → Agent
  | .prog => .env
  | .env => .prog

theorem Agent.swap_surjective : Function.Surjective Agent.swap := by decide

namespace Cmd

open Set SeqObs StepObs Flagged Indexed

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  {S : Type}

omit [StepObs P] in
theorem pull_swap_pull_swap (c : Cmd (Flagged.fails (P S Agent))) :
    pull (rel (P := P S) Agent.swap) (pull (rel (P := P S) Agent.swap) c) = c :=
  Cmd.ext (SetLike.ext fun x => by
    change rel (P := P S) Agent.swap (rel (P := P S) Agent.swap x) ∈ c.carrier ↔ x ∈ c.carrier
    rw [rel_rel (P := P S) (k := id) (by decide), rel_id (P := P S)])

omit [StepObs P] in
/-- Pulling back along the swap, as an order automorphism. -/
noncomputable def swapIso :
    Cmd (Flagged.fails (P S Agent)) ≃o Cmd (Flagged.fails (P S Agent)) where
  toFun := pull (rel (P := P S) Agent.swap)
  invFun := pull (rel (P := P S) Agent.swap)
  left_inv := pull_swap_pull_swap
  right_inv := pull_swap_pull_swap
  map_rel_iff' {a b} := by
    refine ⟨fun h => ?_, fun h => (gc_push_pull _).monotone_u h⟩
    have := (gc_push_pull (rel (P := P S) Agent.swap)).monotone_u h
    change pull _ (pull _ a) ≤ pull _ (pull _ b) at this
    rwa [pull_swap_pull_swap, pull_swap_pull_swap] at this

theorem preSteps_swap (l : Agent) (r : Set (S × S)) :
    preSteps Agent.swap (labelled l r) = labelled (Agent.swap l) r := by
  ext ⟨a, k, b⟩
  cases l <;> cases k <;> simp [preSteps, labelled, Agent.swap]

/-- The swap exchanges program and environment steps. -/
theorem pull_swap_stepCmd (l : Agent) (r : Set (S × S)) :
    pull (rel (P := P S) Agent.swap) (stepCmd (P := P) l r) =
      stepCmd (P := P) (Agent.swap l) r := by
  have h := pull_stepsCmd_seq (P := P) Agent.swap (labelled l r) nil
  rw [seq_nil, preSteps_swap] at h
  have hn : pull (rel (P := P S) Agent.swap) (nil : Cmd (Flagged.fails (P S Agent))) = nil :=
    IndexedObs.pull_map_nil id Agent.swap _
  rw [hn, seq_nil] at h
  rw [stepCmd_eq, stepCmd_eq, h]

/-- Runs have the mixin: swapping the program and the environment. -/
noncomputable instance instSwap [CompleteSteps P] :
    RGAlgebra.Swap (Cmd (Flagged.fails (P S Agent))) S where
  swap := swapIso
  swap_swap := pull_swap_pull_swap
  swap_seq c d := IndexedObs.pull_map_seq id Agent.swap _ c d
  swap_conj c d :=
    pull_conj _ (resp_rel (P := P S) _) (wlift_rel (P := P S) Agent.swap_surjective) c d
  swap_nil := IndexedObs.pull_map_nil id Agent.swap _
  swap_step r := pull_swap_stepCmd .prog r
  swap_env r := pull_swap_stepCmd .env r

end Cmd

end Obs
