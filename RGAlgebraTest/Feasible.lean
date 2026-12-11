import Obs.Feasible

/-!
# Feasibility, by a genuine run

That a command can do something is shown by a run that it allows and does not abort along
(`RGAlgebra.Genuine`): both are refinements, proved here from the structure of the command.
The run is a command too (`Obs.runCmd`, `Obs.infRunCmd`), so nothing below looks at
observations.
-/

namespace RGAlgebraTest.Feasible

open Set RGAlgebra SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Obs

/-- Commands over runs of a counter. -/
abbrev K := Obs.Cmd (Obs.Flagged.fails (Obs.Runs ℕ Obs.Agent))

/-- Add one. -/
def inc : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

/-- The counter only grows. -/
def Grow : Set (ℕ × ℕ) := {x | x.1 ≤ x.2}

/-- Two increments from `0` can end at `2`, beside an environment that only grows the counter.
The run takes the program's two steps, and the rely, which aborts only on an environment step
that shrinks the counter, has no environment step to abort on. -/
example : Feasible ((τ {0} ⨾ (π inc ⨾ π inc) ⨾ τ {2} : K) ⋒ rely Grow) := by
  have hrun : (runCmd 0 [(.prog, 1), (.prog, 2)] : K) ≤ τ {0} ⨾ (π inc ⨾ π inc) ⨾ τ {2} :=
    runCmd_le_seq_test rfl (runCmd_le_test_seq rfl
      (runCmd_cons_le (l := .prog) (show 1 = 0 + 1 from rfl)
        (runCmd_single_le (show 2 = 1 + 1 from rfl))))
  refine feasible_of_genuine_runCmd (Genuine.conj (genuine_of_le_chaos hrun ?_) ?_)
  · exact seq_le_chaos (seq_le_chaos (test_le_chaos _)
      (seq_le_chaos (step_le_chaos _) (step_le_chaos _))) (test_le_chaos _)
  · exact genuine_runCmd_rgSpec (G := univ) (E := ∅) subset_rfl (empty_subset _)
      ⟨mem_univ _, mem_univ _, trivial⟩

/-- One increment, then the environment: a run in which the environment moves the counter from
`1` to `5`, which the rely allows. -/
example : Feasible ((π inc ⨾ skip : K) ⋒ rely Grow) := by
  have hskip : (skip : K) = iter (atom ∅ univ) := by rw [atom_empty, skip_eq]
  have hst : StepsIn inc Grow 0 [(.prog, 1), (.env, 5)] :=
    ⟨show 1 = 0 + 1 from rfl, show 1 ≤ 5 by omega, trivial⟩
  refine feasible_of_genuine_runCmd (Genuine.conj (genuine_of_le_chaos ?_ ?_)
    (genuine_runCmd_rgSpec (subset_univ _) subset_rfl hst))
  · refine runCmd_cons_le (l := .prog) (show 1 = 0 + 1 from rfl) ?_
    rw [hskip]
    exact runCmd_le_iter (G := ∅) (E := univ) ⟨mem_univ _, trivial⟩
  · rw [hskip]
    exact seq_le_chaos (step_le_chaos _) (iter_atom_le_chaos _ _)

/-- A command allows anything after an abort, and does none of it. -/
example : ¬ Feasible (π inc ⨾ ⊤ : K) := not_feasible_seq_top _

example : ¬ Feasible (⊤ : K) := not_feasible_top

/-- The finite test for abort: along a genuine run, the abort of the first `n` steps, if the
command has it, is the run's own. -/
example (c d : K) (n : ℕ) (h : Genuine c d)
    (hn : d ⋒ (seqPow (atom univ univ) n ⨾ ⊤) ≤ c) : d ⋒ (seqPow (atom univ univ) n ⨾ ⊤) ≤ d :=
  h.conj_le hn

/-- Counting up from `0`, forever. -/
def count : Stream' (Agent × ℕ) := fun n => (.prog, n + 1)

theorem infState_count (n : ℕ) : infState 0 count n = n := by
  cases n <;> rfl

/-- Counting up from `0` can run forever, beside an environment that only grows the counter. -/
example : FeasibleForever ((τ {0} ⨾ iter (π inc) : K) ⋒ rely Grow) := by
  have hst : InfStepsIn inc ∅ 0 count := fun n => by
    rw [infState_count]
    exact show n + 1 = n + 1 from rfl
  have hiter : (iter (π inc) : K) = iter (atom inc ∅) := by rw [atom_step]
  refine feasibleForever_of_genuine_infRunCmd
    (Genuine.conj (genuine_of_le_chaos ?_ ?_) (genuine_infRunCmd_rgSpec (subset_univ _)
      (empty_subset _) hst))
  · rw [hiter]
    exact infRunCmd_le_test_seq rfl (infRunCmd_le_iter hst)
  · rw [hiter]
    exact seq_le_chaos (test_le_chaos _) (iter_atom_le_chaos _ _)

end RGAlgebraTest.Feasible
