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

**Relational couplings.** `dr_vcgen rel R using rc, gc, qc` takes a coupling `R` that need not be
a function, and the concrete program's summary: rely `rc`, guarantee `gc` and postcondition
`qc b` for each returned `b`. With the whole state hidden it applies the rule for summaries that
take a step (`ImplementsC.of_transport_stepped_hidden`), by a forward simulation; otherwise the
general one (`ImplementsC.of_transport`). The program's triple is handed to `rg_vcgen`, that it
takes a step before it returns is proved from its structure (`comp_stepped`), and the rest are
facts about relations: a coupled start, the coupling kept, and the leaf fact
`qc b ⊆ transport R (qa b)`, which composes function by function (`transport_comp`).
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

/-- Prove `Comp.NoAbort m` from the structure of `m`: atomic steps, returning, and binds. -/
syntax "comp_noabort" : tactic

macro_rules
  | `(tactic| comp_noabort) => `(tactic| first
      | exact RGAlgebra.Comp.noAbort_atomic _
      | exact RGAlgebra.Comp.noAbort_pure _ _
      | (refine RGAlgebra.Comp.NoAbort.bind _ ?_ fun _ => ?_ <;> comp_noabort))

/-- Prove `Comp.Stepped α m`, that every run of `m` takes a step, from the structure of `m`: an
atomic step, then anything that does not abort, or something that does not abort, then a
stepped program. -/
syntax "comp_stepped" : tactic

macro_rules
  | `(tactic| comp_stepped) => `(tactic| first
      | exact RGAlgebra.Comp.stepped_atomic _
      | (refine RGAlgebra.Comp.Stepped.bind_left ?_ fun _ => ?_
         · comp_stepped
         · comp_noabort)
      | (refine RGAlgebra.Comp.Stepped.bind_right ?_ fun _ => ?_
         · comp_noabort
         · comp_stepped))

/-- Reduce `ImplementsC vc ic mc va ia (Comp.spec fun b => rgt ra univ (qa b))` to the conditions
of data refinement by the coupling `R`, a relation, with `rgt rc gc (qc b)` the concrete
program's summary: the program's triple, handed to `rg_vcgen` with the loop specifications
`[S₁, S₂]` if given; with the whole state hidden, that it takes a step (`comp_stepped`); and
facts about relations, on which `with tac` is tried. -/
syntax (name := drVcgenRel) "dr_vcgen " &"rel " term:max " using " term:max ", " term:max ", "
  term:max (" [" term,* "]")? (" with " tacticSeq)? : tactic

@[tactic drVcgenRel] def evalDrVcgenRel : Tactic := fun stx => do
  let R : Term := ⟨stx[2]⟩
  let rc : Term := ⟨stx[4]⟩
  let gc : Term := ⟨stx[6]⟩
  let qc : Term := ⟨stx[8]⟩
  let invOpt := stx[9]
  let tacOpt := stx[10]
  let invs : Array Term :=
    if invOpt.getNumArgs == 3 then invOpt[1].getSepArgs.map (⟨·⟩) else #[]
  let tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
    if tacOpt.getNumArgs == 2 then some ⟨tacOpt[1]⟩ else none
  let rest := (← getGoals).drop 1
  setGoals [← getMainGoal]
  evalTactic (← `(tactic| first
    | refine RGAlgebra.ImplementsC.of_transport_stepped_hidden (rc := $rc) (gc := $gc)
        (qc := $qc) $R ?hinit (RGAlgebra.Comp.Stepped.ret_le_rgt_conj ?hmc ?hstep) ?hr ?hgD ?hqc
    | refine RGAlgebra.ImplementsC.of_transport (rc := $rc) (gc := $gc) (qc := $qc) $R ?hR
        ?hinit ?hmc ?hr ?hgD ?hqc ?hrefl ?hobs
    | fail "dr_vcgen rel: the goal is not `ImplementsC` of an `rgt` specification with every \
        guarantee"))
  let vcgen ← if invs.isEmpty then `(tactic| rg_vcgen) else `(tactic| rg_vcgen [$invs,*])
  let mut out := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    let tag := (← g.getTag).eraseMacroScopes.components.getLast?.getD .anonymous
    if tag == `hmc then
      evalTactic (← `(tactic| first | exact le_rfl | $vcgen:tactic | skip))
    else if tag == `hstep then
      evalTactic (← `(tactic| try comp_stepped))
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
