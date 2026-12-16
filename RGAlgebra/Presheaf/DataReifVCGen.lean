import RGAlgebra.Presheaf.DataReif
import RGAlgebra.RGVCGen

/-!
# Generating the conditions of a data refinement

`dr_vcgen f` reduces a goal `Implements vc ic mc va ia spec`, or `ImplementsC` for programs
returning values, with `spec` a rely-guarantee specification `rgt ra ga qa` or a relational one
`tspec qa` (one per value, `Comp.spec fun b => …`), to the conditions of data refinement by the
retrieve function `f`:

* `hf` : `f` commutes with changing the observable part (tried by `rfl`);
* `hinit` : `f` maps initial states to initial states;
* `hmc` : the concrete program meets the abstract specification seen through `f`
  (`Implements.of_retrieve_relPre`, `Implements.of_tspec_relPre`), handed to `rg_vcgen`, which
  takes the same loop specifications: `dr_vcgen f [S₁, S₂]`. Its rely is split into the
  abstract rely seen through `f` and client steps setting the observable part
  (`mem_obsOnly`), so the conditions are about the user's own states.

`dr_vcgen f with tac` then tries `tac` on every condition left.

With the whole state hidden (`hiddenLens`), the concrete rely is the identity: the program runs
alone, and its conditions are those of sequential reasoning.
-/

namespace RGAlgebra

open Lean Meta Elab Tactic

/- The conditions `rg_vcgen` leaves mention the abstract relations seen through the retrieve
function, and client steps that set the observable part: unfold them. -/
attribute [rg_vc] mem_relPre mem_obsOnly

/-- Reduce `Implements vc ic mc va ia spec` (or `ImplementsC`), `spec` an `rgt` or `tspec`
specification, to the conditions of data refinement by the retrieve function `f`: that `f`
commutes with changing the observable part, maps initial states to initial states, and that
the concrete program meets the abstract specification seen through `f`. The last is handed to
`rg_vcgen`, with the loop specifications `[S₁, S₂]` if given. The closing tactic `with tac` is
tried on every condition left. -/
syntax (name := drVcgen) "dr_vcgen " term:max (" [" term,* "]")? (" with " tacticSeq)? : tactic

@[tactic drVcgen] def evalDrVcgen : Tactic := fun stx => do
  let f : Term := ⟨stx[1]⟩
  let invOpt := stx[2]
  let tacOpt := stx[3]
  let invs : Array Term :=
    if invOpt.getNumArgs == 3 then invOpt[1].getSepArgs.map (⟨·⟩) else #[]
  let tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
    if tacOpt.getNumArgs == 2 then some ⟨tacOpt[1]⟩ else none
  let rest := (← getGoals).drop 1
  setGoals [← getMainGoal]
  evalTactic (← `(tactic| first
    | refine RGAlgebra.Implements.of_tspec_relPre $f ?hf ?hinit ?hmc
    | refine RGAlgebra.ImplementsC.of_tspec_relPre $f ?hf ?hinit ?hmc
    | refine RGAlgebra.Implements.of_retrieve_relPre $f ?hf ?hinit ?hmc
    | refine RGAlgebra.ImplementsC.of_retrieve_relPre $f ?hf ?hinit ?hmc
    | fail "dr_vcgen: the goal is not `Implements` or `ImplementsC` of an `rgt` or `tspec` \
        specification, with a retrieve function"))
  let vcgen ← if invs.isEmpty then `(tactic| rg_vcgen) else `(tactic| rg_vcgen [$invs,*])
  let mut out := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    let tag := (← g.getTag).eraseMacroScopes.components.getLast?.getD .anonymous
    if tag == `hmc then
      evalTactic (← `(tactic| try simp only [RGAlgebra.obsOnly_hiddenLens]))
      evalTactic (← `(tactic| first | exact le_rfl | $vcgen:tactic | skip))
      -- The concrete rely is the abstract one seen through `f`, among client steps that set the
      -- observable part: split it.
      let mut split := #[]
      for g' in ← getGoals do
        setGoals [g']
        evalTactic (← `(tactic| try simp only [Set.mem_inter_iff, RGAlgebra.mem_relPre,
          RGAlgebra.mem_obsOnly] at *))
        split := split ++ (← getGoals)
      setGoals split.toList
    else if tag == `hf then
      evalTactic (← `(tactic| try (intros; rfl)))
    if let some t := tac? then
      let mut closed := #[]
      for g' in ← getGoals do
        setGoals [g']
        evalTactic (← `(tactic| try (intros; ($t); done)))
        closed := closed ++ (← getGoals)
      setGoals closed.toList
    out := out ++ (← getGoals)
  setGoals (out.toList ++ rest)

end RGAlgebra
