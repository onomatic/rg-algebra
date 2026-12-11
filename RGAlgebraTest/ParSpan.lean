import Obs.ParSpan

/-!
# Constrained parallel composition, on runs

Parallel composition of commands over runs is the span over runs of two threads
(`Obs.Cmd.instParSpan`), so constraints on the two threads apply to it: a schedule that runs the
left thread's steps first is one, and what holds of `c ∥ d` by refinement holds under it. And a
law of `∥` not derivable from the rely-guarantee axioms holds, through the span: two finite
threads cut where the later finishes (`RGAlgebra.ParSpan.release_cut`).
-/

namespace RGAlgebraTest.ParSpan

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SyncSteps TwoThreadAlgebra ParSpan Obs

/-- Commands over runs of a counter, one thread's view. -/
abbrev K := Obs.Cmd (Obs.Flagged.fails (Obs.Runs ℕ Obs.Agent))

/-- Commands over runs of a counter, two threads. -/
abbrev K₂ := Obs.Cmd (Obs.Flagged.fails (Obs.Runs ℕ Obs.Agent2))

/-- With no constraint, the span is parallel composition. -/
example (c d : K) : (c ∥[(chaos₂ : K₂)] d) = c ∥ d := parWith_chaos c d

/-- Scheduling the left thread first only removes runs. -/
example (c d : K) : (c ∥[leftFirst K₂] d) ≤ c ∥ d := leftFirst_le_par c d

/-- So a rely-guarantee specification met by `c ∥ d` is met under the schedule. -/
example {r g : Set (ℕ × ℕ)} {c d : K} (h : c ∥ d ≤ rgSpec r g) :
    (c ∥[leftFirst K₂] d) ≤ rgSpec r g :=
  parWith_le_of_par_le leftFirst_le_chaos₂ h

/-- Two threads that take finitely many steps, each then idling while the environment acts:
their parallel composition cuts where the later finishes. This is the finite release cut of the
fair-parallel laws, for runs. -/
example (c d : K) (hc : c ⋒ fiter (atom Set.univ Set.univ) = c)
    (hd : d ⋒ fiter (atom Set.univ Set.univ) = d) :
    ((c ⨾ fiter (ε Set.univ)) ∥ (d ⨾ fiter (ε Set.univ))) ⨾ skip = (c ⨾ skip) ∥ (d ⨾ skip) :=
  release_cut hc hd

end RGAlgebraTest.ParSpan
