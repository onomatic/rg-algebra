/-!
# How an observation ends

An observation is flagged with how it ends: aborted, failed, or terminated (`Obs.Status`).
-/

namespace Obs

/-- How an observation ends: aborted, failed, or terminated. -/
inductive Status
  | abort
  | fail
  | done
  deriving DecidableEq

end Obs
