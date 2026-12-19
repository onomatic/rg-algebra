import RGAlgebra.Presheaf.CoupledRefSim
import RGAlgebra.Presheaf.DataReifEnvSim
import RGAlgebra.Presheaf.DataReifVCGen
import RGAlgebra.CompRun
import RGAlgebra.LocalRefineSplit

/-!
# Generating the conditions of a coupled refinement

Coupled refinement, plain (`CoupledRef`) or along a simulation (`CoupledRefS`), is a congruence
for the constructs of programs. So a goal relating a concrete program to an abstract one of the
same shape reduces, construct by construct, to facts about steps and states.

`coupled_vcgen` walks the two programs in step, unfolding the user's definitions on either side:
`iter` against `iter`, `⨾` against `⨾`, `∥` against `∥` (for `CoupledRefS`, with a span over two
threads, `ParSpan`), `⊔` against `⊔`. At the leaves it leaves conditions on the coupling:

* `step`, `env` : an atom against an atom, for the program's steps and the environment's: from
  coupled states, a coupled concrete transition (of the simulation's, for `CoupledRefS`) is an
  abstract one (`CoupledRefS.atom`);
* `cond` : an assertion against an assertion, failing together (`CoupledRefS.assert_le`), a test
  against a test, or an assertion against `nil`, holding wherever the coupling does.

Where the two programs differ in shape the goal is left as it is, tagged `coupled`. The conditions
are stated over states, with membership of the library's relations unfolded, and
`coupled_vcgen with tac` tries `tac` on each. A rule that fails for want of an instance, such as
`Subsystems` for a loop, says so.

Programs (`Comp`) are first reduced to the commands they are, their runs (`Comp.run`), by the
rewrites of `RGAlgebra/CompRun.lean`: commands in sequence, choice, `∥`, and Lean's `repeat`
loops, to `iter` of their bodies. A loop that never exits ends in `⊥`, against `⊥`.

`guar_vcgen` proves `Guarantees g c`, that every step `c` takes before it aborts is in `g`,
from the structure of `c`: through `∥`, `⨾` and `⊔`, and for a loop by splitting it into what it
does without aborting and where it aborts (`AbortSplit`), each within `guar g`, which a loop is
when its body takes a step in `g` before anything else (`iter_le_guar`). Left are inclusions of
steps in `g`, tagged `guar`.

`dr_vcgen sim R using G2, gD` reduces `Implements vc ic mc va ia ma` to coupled refinement along
the simulation `G2`, the concrete program's steps in `gD` (`Implements.of_coupledRefS_guar`, or
`Implements.of_coupledRefS` without `ImmediateAborts`), and runs the two tactics above. Left are
the coupling's conditions, the start (`hinit`), and the simulation (`hsim`), which picks the
abstract state. Under explicit environments (`ImplementsE`) it goes through
`ImplementsE.of_coupledRefS_guar` or `ImplementsE.of_coupledRefS`, and leaves also the match of
the environments (`hE`). For programs returning nothing, `ImplementsC` and `ImplementsCE` are
reduced to their runs (`ImplementsC.of_run`).

`dr_vcgen local I using gD` is route A's: it reduces the hiding theorem
`hideV C y ic mc ≤ lib y (hideV C x ia ma)` to coupled refinement over one state under the
invariant `I` (`CoupledRefV`, which `coupled_vcgen` walks too), through the guarantee
(`hideV_of_coupledRefV_guar`) or a split (`hideV_of_coupledRefV`). Against the abstract block
itself, that it does not mention `y` is left (`hfreeA`).

## Main results

* `CoupledRefS.sup`, `CoupledRefS.test`, `CoupledRefS.assert`, `CoupledRefS.bot`.
* `test_le_guar`, `seq_le_guar`, `atom_le_guar`, `iter_le_guar` : bounds by `guar g`.
* tactics `coupled_vcgen`, `guar_vcgen`, `dr_vcgen sim`, `dr_vcgen local`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf Optics

/-! ### Rules -/

@[simp] theorem mem_relOn {σ : Type*} {R : Set σ} {x : σ × σ} :
    x ∈ relOn R ↔ x.1 ∈ R ∧ x.2 ∈ R := Iff.rfl

@[simp] theorem mem_cplObs {γ α U : Type} {vc : LawfulLens γ U} {va : LawfulLens α U}
    {R : Set (γ × α)} {x : γ × α} : x ∈ cplObs vc va R ↔ x ∈ R ∧ vc.get x.1 = va.get x.2 :=
  Iff.rfl

section CoupledRefS

universe u

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]
  {γ α : Type} {R : Set (γ × α)} {G E : Set ((γ × α) × (γ × α))} {c₁ c₂ : K γ} {a₁ a₂ : K α}

theorem CoupledRefS.sup (h₁ : CoupledRefS R G E c₁ a₁) (h₂ : CoupledRefS R G E c₂ a₂) :
    CoupledRefS R G E (c₁ ⊔ c₂) (a₁ ⊔ a₂) := by
  unfold CoupledRefS at *
  rw [(pull _).map_sup, seq_sup_right, conj_sup_left, conj_sup_left]
  exact sup_le (h₁.trans ((pull _).map_mono le_sup_left))
    (h₂.trans ((pull _).map_mono le_sup_right))

/-- A test refines one that holds of every coupled state where it does. -/
theorem CoupledRefS.test {p : Set γ} {q : Set α} (h : ∀ x ∈ R, x.1 ∈ p → x.2 ∈ q) :
    CoupledRefS R G E (τ p : K γ) (τ q) :=
  .of_coupledRef (CoupledRef.test h)

/-- Nothing refines nothing: what follows a loop that never exits. -/
theorem CoupledRef.bot : CoupledRef R (⊥ : K γ) (⊥ : K α) := by
  unfold CoupledRef
  rw [(pull _).map_bot, (pull _).map_bot, test_seq_bot, conj_comm]
  refine (conj_bot_of_le_chaos ((within_le_iter R).trans ?_)).le
  rw [chaos_eq_iter (α := γ × α)]
  exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))

theorem CoupledRefS.bot : CoupledRefS R G E (⊥ : K γ) (⊥ : K α) :=
  .of_coupledRef .bot

/-- An assertion holding wherever the coupling does refines doing nothing. -/
theorem CoupledRefS.assert {p : Set γ} (h : ∀ x ∈ R, x.1 ∈ p) :
    CoupledRefS R G E (RGAlgebra.assert p : K γ) nil :=
  .of_coupledRef (CoupledRef.assert h)

end CoupledRefS

section Guar

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  {g : Set (α × α)} {x y b : C}

theorem Guarantees.bot (g : Set (α × α)) : Guarantees g (⊥ : C) := .of_le bot_le

theorem test_le_guar (g : Set (α × α)) (p : Set α) : (τ p : C) ≤ guar g :=
  (test_le_nil _).trans (by rw [guar_eq_iter]; exact nil_le_iter _)

theorem seq_le_guar (hx : x ≤ guar g) (hy : y ≤ guar g) : x ⨾ y ≤ guar g := by
  rw [guar_eq_iter] at *
  exact (seq_mono hx hy).trans (iter_seq_iter _).le

theorem atom_le_guar {gc rc : Set (α × α)} (h : gc ⊆ g) : (atom gc rc : C) ≤ guar g := by
  rw [guar_eq_iter]
  exact (atom_mono h (Set.subset_univ _)).trans (le_iter_self _)

/-- A loop whose body takes a step in `g` before anything else in `g`. -/
theorem iter_le_guar (h : b ≤ atom g Set.univ ⨾ guar g) : iter b ≤ guar g := by
  rw [guar_eq_iter] at *
  exact (iter_mono h).trans (iter_seq_iter_iter _).le

theorem atom_le_step {gc rc : Set (α × α)} (h : gc ⊆ g) :
    (atom gc rc : C) ≤ atom g Set.univ ⨾ guar g :=
  (atom_mono h (Set.subset_univ _)).trans ((seq_nil _).symm.le.trans
    (seq_mono_right _ (by rw [guar_eq_iter]; exact nil_le_iter _)))

theorem test_seq_le_step (p : Set α) (h : x ≤ atom g Set.univ ⨾ guar g) :
    τ p ⨾ x ≤ atom g Set.univ ⨾ guar g :=
  (test_seq_le _ _).trans h

theorem seq_le_step (hx : x ≤ atom g Set.univ ⨾ guar g) (hy : y ≤ guar g) :
    x ⨾ y ≤ atom g Set.univ ⨾ guar g :=
  (seq_mono hx hy).trans ((SeqAlgebra.seq_assoc _ _ _).le.trans
    (seq_mono_right _ (seq_le_guar le_rfl le_rfl)))

end Guar

/-! ### Tactics -/

namespace CoupledVCGen

open Lean Meta Elab Tactic

/-- The constructs the rules know, by the head of a program. -/
def ops : List Name :=
  [``RGAlgebra.iter, ``SeqAlgebra.seq, ``RelyGuaranteeAlgebra.par, ``Max.max, ``RGAlgebra.atom,
    ``RGAlgebra.assert, ``SeqTests.test, ``Top.top, ``Bot.bot, ``SeqAlgebra.nil]

/-- The construct at the head of a program, if the rules know it. -/
def opOf (e : Expr) : Option Name :=
  e.getAppFn.constName?.filter ops.contains

/-- Unfold the user's definitions at the head of a program, until a known construct. -/
partial def normalize (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  let e ← instantiateMVars e
  if fuel == 0 || (opOf e).isSome then return e
  let some c := e.getAppFn.constName? | return e
  if (`RGAlgebra).isPrefixOf c || (← isMatcher c) || (← isProjectionFn c) || (← isInstance c) then
    return e
  let some e' ← unfoldDefinition? e | return e
  normalize (← whnfCore e') (fuel - 1)

/-- Apply a lemma, keeping the goals for its non-dependent premises. A rule that fails for want
of an instance is reported, since its goal is then left as it is. -/
def tryApply (g : MVarId) (c : Name) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    some <$> g.apply (← mkConstWithFreshMVarLevels c) { newGoals := .nonDependentOnly }
  catch e =>
    s.restore
    if (← e.toMessageData.toString).startsWith "failed to synthesize" then
      logWarning m!"`{.ofConstName c}` does not apply, an instance is missing: {e.toMessageData}"
    return none

def tagAll (gs : List MVarId) (n : Name) : MetaM (List MVarId) := do
  for g in gs do g.setTag n
  return gs

/-- Replace the last arguments of the goal's head by `new`, unfolded forms of them. -/
def setLastArgs (g : MVarId) (new : Array Expr) : MetaM MVarId := do
  let t ← instantiateMVars (← g.getType)
  let args := t.getAppArgs
  let args := args.extract 0 (args.size - new.size) ++ new
  g.replaceTargetDefEq (mkAppN t.getAppFn args)

/-! #### Coupled refinement -/

/-- The predicate and the two programs of a goal `CoupledRefS R G E c a`, `CoupledRef R c a` or,
over one state, `CoupledRefV I c a`. -/
def coupled? (g : MVarId) : MetaM (Option (Name × Expr × Expr)) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some p := t.getAppFn.constName? | return none
  unless p == ``CoupledRefS || p == ``CoupledRef || p == ``CoupledRefV do return none
  let args := t.getAppArgs
  return some (p, args[args.size - 2]!, args[args.size - 1]!)

/-- The rule for a pair of constructs, and the tag of its conditions. -/
def coupledRule (p : Name) : Option Name → Option Name → Option (Name × Name)
  | some ``RGAlgebra.iter, some ``RGAlgebra.iter => some (p ++ `iter, `coupled)
  | some ``SeqAlgebra.seq, some ``SeqAlgebra.seq => some (p ++ `seq, `coupled)
  | some ``RelyGuaranteeAlgebra.par, some ``RelyGuaranteeAlgebra.par => some (p ++ `par, `coupled)
  | some ``Max.max, some ``Max.max => some (p ++ `sup, `coupled)
  | some ``RGAlgebra.atom, some ``RGAlgebra.atom => some (p ++ `atom, `step)
  | some ``RGAlgebra.assert, some ``RGAlgebra.assert => some (p ++ `assert_le, `cond)
  | some ``SeqTests.test, some ``SeqTests.test => some (p ++ `test, `cond)
  | some ``RGAlgebra.assert, some ``SeqAlgebra.nil => some (p ++ `assert, `cond)
  | some ``Bot.bot, some ``Bot.bot => some (p ++ `bot, `coupled)
  | _, _ => none

/-- Walk the two programs in step. The goals left: conditions, and pairs no rule matches. -/
partial def coupledGoal (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let some (p, c, a) ← coupled? g | return [g]
  let c ← normalize c
  let a ← normalize a
  let g ← setLastArgs g #[c, a]
  let some (rule, tag) := coupledRule p (opOf c) (opOf a) | tagAll [g] `coupled
  let some gs ← tryApply g rule | tagAll [g] `coupled
  let mut out := #[]
  for (g', i) in gs.zipIdx do
    if (← coupled? g').isSome then
      out := out ++ (← coupledGoal g')
    else
      -- An atom's conditions: the program's steps, then the environment's.
      out := out.push g'
      g'.setTag (if tag == `step && i == 1 then `env else tag)
  return out.toList

/-! #### Guarantees -/

/-- `Guarantees g c`'s program. -/
def guarantees? (g : MVarId) : MetaM (Option Expr) := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``Guarantees do return none
  return some t.appArg!

/-- Split a program into what it does without aborting and where it aborts, from its
structure: `AbortSplit c ?n ?a`. -/
partial def splitGoal (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``AbortSplit do return [g]
  let args := t.getAppArgs
  let c ← normalize args[args.size - 3]!
  let g ← setLastArgs g #[c, args[args.size - 2]!, args[args.size - 1]!]
  let rule := match opOf c with
    | some ``RGAlgebra.assert => ``AbortSplit.assert
    | some ``SeqAlgebra.seq => ``AbortSplit.seq
    | some ``Max.max => ``AbortSplit.sup
    | some ``RGAlgebra.iter => ``AbortSplit.iter
    | _ => ``AbortSplit.self
  let some gs ← tryApply g rule | return [g]
  return (← gs.mapM splitGoal).flatten

/-- Close a side condition `gc ⊆ g` where `g` is `gc`, or a union with `gc` on one side, or
leave it tagged `guar`. -/
partial def guarSide (g : MVarId) : MetaM (List MVarId) := do
  if (← observing? (g.apply (← mkConstWithFreshMVarLevels ``Set.Subset.refl))).isSome then
    return []
  for side in [``Set.subset_union_of_subset_left, ``Set.subset_union_of_subset_right] do
    let st ← saveState
    if let some gs ← observing? (g.apply (← mkConstWithFreshMVarLevels side)) then
      let rest ← gs.mapM guarSide
      if rest.all (·.isEmpty) then return []
    st.restore
  tagAll [g] `guar

mutual

/-- Bound a program by `guar g`, from its structure. -/
partial def guarLe (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, _, x, _) := t.app4? ``LE.le | return [g]
  let x ← normalize x
  let rule := match opOf x with
    | some ``Bot.bot => some ``bot_le
    | some ``SeqTests.test => some ``test_le_guar
    | some ``SeqAlgebra.seq => some ``seq_le_guar
    | some ``Max.max => some ``sup_le
    | some ``RGAlgebra.atom => some ``atom_le_guar
    | some ``RGAlgebra.iter => some ``iter_le_guar
    | _ => none
  let some rule := rule | tagAll [g] `guar
  let some gs ← tryApply g rule | tagAll [g] `guar
  match rule with
  | ``atom_le_guar => (← gs.mapM guarSide).flatten |> pure
  | ``iter_le_guar => (← gs.mapM stepLe).flatten |> pure
  | _ => (← gs.mapM guarLe).flatten |> pure

/-- Bound a program by a step in `g` followed by `guar g`. -/
partial def stepLe (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, _, x, _) := t.app4? ``LE.le | return [g]
  let x ← normalize x
  match opOf x with
  | some ``Bot.bot =>
    let some gs ← tryApply g ``bot_le | tagAll [g] `guar
    return gs
  | some ``Max.max =>
    let some gs ← tryApply g ``sup_le | tagAll [g] `guar
    return (← gs.mapM stepLe).flatten
  | some ``RGAlgebra.atom =>
    let some gs ← tryApply g ``atom_le_step | tagAll [g] `guar
    return (← gs.mapM guarSide).flatten
  | some ``SeqAlgebra.seq =>
    if (opOf (← normalize x.appFn!.appArg!)) == some ``SeqTests.test then
      let some gs ← tryApply g ``test_seq_le_step | return ← tagAll [g] `guar
      return (← gs.mapM stepLe).flatten
    let some gs ← tryApply g ``seq_le_step | tagAll [g] `guar
    match gs with
    | [hx, hy] => return (← stepLe hx) ++ (← guarLe hy)
    | _ => return gs
  | _ => tagAll [g] `guar

end

/-- Prove `Guarantees g c` from the structure of `c`; loops through a split. -/
partial def guarGoal (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let some c ← guarantees? g | return [g]
  let c ← normalize c
  let g ← setLastArgs g #[c]
  match opOf c with
  | some ``RGAlgebra.iter =>
    let some gs ← tryApply g ``Guarantees.of_split | tagAll [g] `guar
    let [hs, hn, ha] := gs | return gs
    let left ← splitGoal hs
    return left ++ (← guarLe hn) ++ (← guarLe ha)
  | op =>
    let rule := match op with
      | some ``RelyGuaranteeAlgebra.par => some ``Guarantees.par
      | some ``SeqAlgebra.seq => some ``Guarantees.seq
      | some ``Max.max => some ``Guarantees.sup
      | some ``SeqTests.test => some ``Guarantees.test
      | some ``RGAlgebra.assert => some ``Guarantees.assert
      | some ``RGAlgebra.atom => some ``Guarantees.atom
      | some ``Top.top => some ``Guarantees.top
      | some ``Bot.bot => some ``Guarantees.bot
      | _ => none
    let some rule := rule | tagAll [g] `guar
    let some gs ← tryApply g rule | tagAll [g] `guar
    if rule == ``Guarantees.atom then return (← gs.mapM guarSide).flatten
    return (← gs.mapM guarGoal).flatten

/-! #### Programs as commands -/

/-- Unfold the user's definitions of programs, so that the rewrites of `run` see their
constructs. -/
def unfoldProgs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let some c := e.getAppFn.constName? | return .continue
    if (`RGAlgebra).isPrefixOf c || (← isMatcher c) || (← isProjectionFn c) ||
        (← isInstance c) then
      return .continue
    unless (← whnfR (← inferType e)).isAppOf ``Comp do return .continue
    let some e' ← unfoldDefinition? e | return .continue
    return .visit e'.headBeta)

/-- Programs as commands: replace the runs of each program in the goal by the command they are
(`Comp.run_forIn_unit` and the rest of `RGAlgebra/CompRun.lean`). -/
def compToCmd : TacticM Unit := do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless (t.find? (·.isAppOf ``Comp.run)).isSome do return
  replaceMainGoal [← g.replaceTargetDefEq (← g.withContext (unfoldProgs t))]
  evalTactic (← `(tactic| try simp only [RGAlgebra.Comp.run_cmd_bind,
    RGAlgebra.Comp.run_bind_pure, RGAlgebra.Comp.cmd_run, RGAlgebra.Comp.run_pure,
    RGAlgebra.Comp.run_bot, RGAlgebra.Comp.run_sup, RGAlgebra.Comp.run_choice,
    RGAlgebra.Comp.run_par, RGAlgebra.Comp.run_test, RGAlgebra.Comp.run_step,
    RGAlgebra.Comp.run_forIn_unit, RGAlgebra.Comp.yields_yield, RGAlgebra.Comp.yields_done,
    RGAlgebra.Comp.dones_done, RGAlgebra.Comp.dones_yield, bind_assoc, pure_bind,
    SeqAlgebra.seq_nil]))

/-! #### Front ends -/

/-- State a condition over states: unfold membership of the library's relations. -/
def simpSide : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [Set.subset_def, Set.mem_inter_iff, Set.mem_union,
    RGAlgebra.mem_relPre, RGAlgebra.mem_relOn, RGAlgebra.mem_cplObs, RGAlgebra.mem_envPairE,
    RGAlgebra.relPre_univ,
    Set.subset_univ, Set.mem_univ, Set.mem_ofPred_eq, and_true, true_and, implies_true, Prod.forall,
    forall_const] at ⊢))

/-- Try the closing tactic on each goal. -/
def closeWith (tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) (gs : List MVarId) :
    TacticM (List MVarId) := do
  let some t := tac? | return gs
  let mut out := #[]
  for g in gs do
    setGoals [g]
    evalTactic (← `(tactic| try (intros; ($t); done)))
    out := out ++ (← getGoals)
  return out.toList

/-- Run a core on the main goal, unfold the conditions it leaves, and try the closing tactic. -/
def runCore (core : MVarId → MetaM (List MVarId)) (name : String)
    (tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) : TacticM Unit := do
  let rest := (← getGoals).drop 1
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let gs ← core g
  if gs == [g] && (← instantiateMVars (← g.getType)) == t then
    throwError "{name}: no rule applies to{indentExpr t}"
  let mut out := #[]
  for g' in gs do
    if ← g'.isAssigned then continue
    setGoals [g']
    if (← g'.getTag) != `coupled then simpSide
    out := out ++ (← getGoals)
  setGoals ((← closeWith tac? out.toList) ++ rest)

end CoupledVCGen

open Lean Elab Tactic CoupledVCGen

/-- Reduce `CoupledRefS R G E c a`, or `CoupledRef R c a`, construct by construct, the two
programs in step, to conditions on the coupling: `step` and `env` for atoms, `cond` for
assertions and tests. Pairs of programs of different shapes are left, tagged `coupled`.
`coupled_vcgen with tac` tries `tac` on each condition. -/
syntax (name := coupledVcgen) "coupled_vcgen" (" with " tacticSeq)? : tactic

@[tactic coupledVcgen] def evalCoupledVcgen : Tactic := fun stx => do
  let tac? := if stx[1].getNumArgs == 2 then some ⟨stx[1][1]⟩ else none
  compToCmd
  runCore coupledGoal "coupled_vcgen" tac?

/-- Prove `Guarantees g c` from the structure of `c`, loops through a split into what they do
without aborting and where they abort. Inclusions of steps in `g` are left, tagged `guar`, and
`with tac` is tried on them. -/
syntax (name := guarVcgen) "guar_vcgen" (" with " tacticSeq)? : tactic

@[tactic guarVcgen] def evalGuarVcgen : Tactic := fun stx => do
  let tac? := if stx[1].getNumArgs == 2 then some ⟨stx[1][1]⟩ else none
  compToCmd
  runCore guarGoal "guar_vcgen" tac?

/-- After a bridge is applied: split, bound and walk the goals it leaves by their tags, state
the rest over states, and try the closing tactic on each. -/
def processDrGoals (tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) (rest : List MVarId) :
    TacticM Unit := do
  let goals ← getGoals
  let byTag ← goals.mapM fun g => return ((← g.getTag).eraseMacroScopes, g)
  let find (n : Name) := byTag.find? (·.1 == n) |>.map (·.2)
  -- What the program does without aborting, and where it aborts, the split finds.
  for n in [`mn, `mab] do
    if let some m := find n then m.setKind .natural
  let mut out := #[]
  -- The split first: it fixes what the bounds are of.
  if let some hs := find `hsplit then
    out := out ++ (← splitGoal hs)
    for n in [`hn, `ha] do
      if let some h := find n then
        out := out ++ (← guarLe h)
  if let some hg := find `hg then out := out ++ (← guarGoal hg)
  if let some hR := find `hR then
    setGoals [hR]
    evalTactic (← `(tactic| try (intros; assumption)))
    out := out ++ (← getGoals)
  if let some h := find `h then out := out ++ (← coupledGoal h)
  -- The rest, the start, the simulation and the environments' match among them, as they are.
  let handled := [`mn, `mab, `hsplit, `hn, `ha, `hg, `hR, `h]
  for (n, g) in byTag do
    unless handled.contains n do out := out.push g
  let mut simped := #[]
  for g in out do
    if ← g.isAssigned then continue
    setGoals [g]
    if (← g.getTag) != `coupled then simpSide
    simped := simped ++ (← getGoals)
  setGoals ((← closeWith tac? simped.toList) ++ rest)

/-- Reduce `Implements vc ic mc va ia ma`, or `ImplementsE` under explicit environments, to
coupled refinement of `mc` by `ma` along the simulation `G2` under the coupling `R`, the concrete
program's steps in `gD`. The coupled refinement is handed to `coupled_vcgen`, and that the
program's steps before it aborts are in `gD` to `guar_vcgen`. Left are the coupling's conditions,
the start `hinit`, the simulation `hsim`, and under explicit environments their match `hE`;
`with tac` is tried on each. -/
syntax (name := drVcgenSim) "dr_vcgen " &"sim " term:max " using " term ", " term
  (" with " tacticSeq)? : tactic

@[tactic drVcgenSim] def evalDrVcgenSim : Tactic := fun stx => do
  let R : Term := ⟨stx[2]⟩
  let G2 : Term := ⟨stx[4]⟩
  let gD : Term := ⟨stx[6]⟩
  let tac? := if stx[7].getNumArgs == 2 then some ⟨stx[7][1]⟩ else none
  let rest := (← getGoals).drop 1
  setGoals [← getMainGoal]
  -- Programs returning nothing, as commands: their runs.
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  if t.isAppOf ``ImplementsC then
    evalTactic (← `(tactic| first
      | refine RGAlgebra.ImplementsC.of_run ?_
      | fail "dr_vcgen sim: only programs returning nothing are reduced to their runs"))
  else if t.isAppOf ``ImplementsCE then
    evalTactic (← `(tactic| first
      | refine RGAlgebra.ImplementsCE.of_run ?_
      | fail "dr_vcgen sim: only programs returning nothing are reduced to their runs"))
  compToCmd
  -- By the head of the goal: unifying a block with a block under explicit environments would
  -- unfold the blocks' environments.
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  if t.isAppOf ``ImplementsE then
    evalTactic (← `(tactic| first
      | refine RGAlgebra.ImplementsE.of_coupledRefS_guar _ _ $R $G2 (gD := $gD) ?hE ?hinit ?hg
          ?hsim ?h
      | refine RGAlgebra.ImplementsE.of_coupledRefS _ _ $R $G2 (gD := $gD) (mn := ?mn)
          (mab := ?mab) ?hE ?hinit ?hsplit ?hn ?ha ?hsim ?h
      | fail "dr_vcgen sim: the instances of `ImplementsE.of_coupledRefS` are missing"))
  else if t.isAppOf ``Implements then
    evalTactic (← `(tactic| first
      | refine RGAlgebra.Implements.of_coupledRefS_guar _ _ $R $G2 (gD := $gD) ?hR ?hinit ?hg
          ?hsim ?h
      | refine RGAlgebra.Implements.of_coupledRefS _ _ $R $G2 (gD := $gD) (mn := ?mn)
          (mab := ?mab) ?hR ?hinit ?hsplit ?hn ?ha ?hsim ?h
      | fail "dr_vcgen sim: the instances of `Implements.of_coupledRefS` are missing"))
  else
    throwError "dr_vcgen sim: the goal is not `Implements`, `ImplementsE`, `ImplementsC` or \
      `ImplementsCE`:{indentExpr t}"
  processDrGoals tac? rest

/-- Reduce the hiding theorem of route A, `hideV C y ic mc ≤ lib y (hideV C x ia ma)`, to coupled
refinement over one state under the invariant `I`, the concrete program's steps in `gD`
(`hideV_of_coupledRefV_guar`, or `hideV_of_coupledRefV` without `ImmediateAborts`), and run
`coupled_vcgen` and `guar_vcgen`. Where the right side is not liberated by `y`, that the abstract
block does not mention `y` is left (`hfreeA`). Left besides are the coupling's conditions, the
start `hinit`, and that the concrete program and its starts do not mention `x` (`hfree`, `hic`,
`hgDf`); `with tac` is tried on each. -/
syntax (name := drVcgenLocal) "dr_vcgen " &"local " term:max " using " term
  (" with " tacticSeq)? : tactic

@[tactic drVcgenLocal] def evalDrVcgenLocal : Tactic := fun stx => do
  let I : Term := ⟨stx[2]⟩
  let gD : Term := ⟨stx[4]⟩
  let tac? := if stx[5].getNumArgs == 2 then some ⟨stx[5][1]⟩ else none
  let rest := (← getGoals).drop 1
  setGoals [← getMainGoal]
  compToCmd
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let some (_, _, _, rhs) := t.app4? ``LE.le |
    throwError "dr_vcgen local: the goal is not a refinement of blocks:{indentExpr t}"
  unless rhs.consumeMData.isAppOf ``RGAlgebra.Liberation.lib do
    let lhs := t.appFn!.appArg!.consumeMData
    unless lhs.isAppOf ``RGAlgebra.hideV do
      throwError "dr_vcgen local: the goal is not a refinement of a block `hideV`:{indentExpr t}"
    let y ← Term.exprToSyntax lhs.getAppArgs[lhs.getAppArgs.size - 3]!
    evalTactic (← `(tactic| refine RGAlgebra.le_of_le_lib_of_free (y := $y) ?_ ?hfreeA))
  evalTactic (← `(tactic| first
    | refine RGAlgebra.hideV_of_coupledRefV_guar ?hxy (I := $I) (gD := $gD) ?hI ?hinit ?hic ?hg
        ?hfree ?hgDf ?hgD ?h
    | refine RGAlgebra.hideV_of_coupledRefV ?hxy (I := $I) (gD := $gD) (mn := ?mn) (mab := ?mab)
        ?hI ?hinit ?hic ?hsplit ?hn ?ha ?hfree ?hgDf ?hgD ?h
    | fail "dr_vcgen local: the goal is not `hideV C y ic mc ≤ lib y (hideV C x ia ma)`, or the \
        instances of `hideV_of_coupledRefV` are missing"))
  processDrGoals tac? rest

end RGAlgebra
