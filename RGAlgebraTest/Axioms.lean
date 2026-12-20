import RGAlgebra
import Obs
import RGAlgebraTest.VCGen
import RGAlgebraTest.Interp
import RGAlgebraTest.DeepEmbedding
import RGAlgebraTest.Polling
import RGAlgebraTest.Contracts
import RGAlgebraTest.DataRefMaps
import RGAlgebraTest.DataReifCounter
import RGAlgebraTest.DataReifVCGen
import RGAlgebraTest.CoupledRef
import RGAlgebraTest.StdWP
import RGAlgebraTest.GrwIn
import RGAlgebraTest.Feasible
import RGAlgebraTest.Noninterference
import RGAlgebraTest.ParSpan
import RGAlgebraTest.GuarSplit
import RGAlgebraTest.LocalVar
import RGAlgebraTest.DataReifParity
import RGAlgebraTest.DataReifCompose
import RGAlgebraTest.DataReifAssert
import RGAlgebraTest.CoupledRefFrame
import RGAlgebraTest.CoupledVCGen
import RGAlgebraTest.DataReifEnvSim
import RGAlgebraTest.LibStages
import RGAlgebraTest.Labels

/-!
# What the library rests on

Every declaration of `RGAlgebra`, `Obs` and the tests uses no axioms beyond Lean's own three:
`propext`, `Classical.choice` and `Quot.sound`. No `sorry` (which would show as `sorryAx`) and no
`native_decide` (`Lean.ofReduceBool`).
-/

namespace RGAlgebraTest

open Lean Elab Command in
/-- Check that every declaration in modules under the given roots uses only Lean's standard
axioms. -/
scoped elab "#check_axioms" roots:ident+ : command => do
  let env ← getEnv
  let roots := roots.map (·.getId)
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut ok := true
  for (name, _) in env.constants.toList do
    if name.isInternal then continue
    let some idx := env.getModuleIdxFor? name | continue
    unless roots.contains env.header.moduleNames[idx.toNat]!.getRoot do continue
    n := n + 1
    for ax in ← liftCoreM <| collectAxioms name do
      unless allowed.contains ax do
        logError m!"{name} depends on {ax}"
        ok := false
  if ok then logInfo m!"{n} declarations, using only propext, Classical.choice and Quot.sound"

end RGAlgebraTest

open RGAlgebraTest in
#check_axioms RGAlgebra Obs RGAlgebraTest
