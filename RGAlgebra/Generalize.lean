import Lean
import RGAlgebra.RGSpecAttr

/-!
# Generalising a program over its monad

Programs are usually written in a concrete monad, say `StateT S IO`, using the methods of
classes, say `get` and `modify`. `rg_generalize foo over {m : Type → Type u} [Monad m] [Cls m]`
abstracts the concrete monad: it replaces it by `m` throughout `foo`, synthesises again every
instance argument that mentions it, now from the given classes, and generalises the user's own
definitions in that monad that `foo` uses in the same way. It defines `foo.gen`, and proves
`foo.gen_eq : foo = foo.gen (m := M)` for the concrete monad `M` by `rfl`.

So the translation is checked, not trusted: the generic program at the concrete monad is the
original one, by definition. The generic program can then be instantiated at programs
(`RGAlgebra.Comp`) and proved. What it uses beyond the classes, say an `IO` action lifted in,
makes instance synthesis fail, and the error names the instance missing: that is where the
model of the classes ends.

Primitives with a method standing for them, by definition, are rewritten into the method first
(`@[rg_prim]`): so code calling `IO.Ref.get` directly is generalised over `MonadHeap`
(`RGAlgebra.Heap`).

`while` and `repeat` are generalised over their instance too (`ForIn m Lean.Loop Unit`, added
unless given): at the concrete monad it is Lean's own, and at programs it is `Comp.loop`
(`Comp.instForInLoop`), not Lean's choice of some solution of the loop's unfolding.
-/

namespace RGAlgebra.Generalize

open Lean Meta Elab Command Term

/-- What the translation works with: the concrete monad, the generic one and its instances, and
the definitions generalised so far. -/
structure Ctx where
  /-- The concrete monad. -/
  M : Expr
  /-- The binders of the generic program: the monad, then its instances. -/
  binders : Array Expr
  /-- Their universe parameters. -/
  levels : List Name
  /-- Definitions generalised so far, with the generic version's name. -/
  done : IO.Ref (Std.HashMap Name Name)
  /-- Generic versions from earlier commands, reused. -/
  reused : IO.Ref (Std.HashSet Name)

/-- The generic monad. -/
def Ctx.m (ctx : Ctx) : Expr := ctx.binders[0]!

/-- Whether `e` is the concrete monad, up to reducible unfolding. -/
def isM (ctx : Ctx) (e : Expr) : MetaM Bool := do
  if e.hasLooseBVars || e.hasMVar then return false
  if e == ctx.M then return true
  unless e.isApp || e.isConst do return false
  let some t ← observing? (inferType e) | return false
  let t ← whnfR t
  unless t.isForall do return false
  withReducible (isDefEq e ctx.M)

/-- Whether the concrete monad occurs in `e`. -/
partial def mentionsM (ctx : Ctx) (e : Expr) : MetaM Bool := do
  if ← isM ctx e then return true
  match e with
  | .app f a => return (← mentionsM ctx f) || (← mentionsM ctx a)
  | .forallE _ d b _ | .lam _ d b _ => return (← mentionsM ctx d) || (← mentionsM ctx b)
  | .letE _ t v b _ => return (← mentionsM ctx t) || (← mentionsM ctx v) || (← mentionsM ctx b)
  | .mdata _ e | .proj _ _ e => mentionsM ctx e
  | _ => return false

/-- A definition of the user's in the concrete monad, to generalise in turn. -/
def isUserDefInM (ctx : Ctx) (c : Name) : MetaM Bool := do
  let some (.defnInfo info) := (← getEnv).find? c | return false
  -- Not the libraries' own.
  if let some idx := (← getEnv).getModuleIdxFor? c then
    let mod := (← getEnv).header.moduleNames[idx.toNat]!
    if [`Init, `Std, `Lean, `Mathlib, `Batteries].any (·.isPrefixOf mod) then return false
  if ← isInstance c then return false
  mentionsM ctx info.type

/-- Rewrite a primitive into a class method, by an equation marked `@[rg_prim]` whose left side
matches `e`. -/
def rewritePrim? (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  for thm in ← labelled `rg_prim do
    let r ← observing? do
      let (_, _, ty) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels thm))
      let some (_, lhs, rhs) := ty.eq? | failure
      unless lhs.getAppFn.constName? == some c do failure
      unless ← isDefEq lhs e do failure
      instantiateMVars rhs
    if let some rhs := r then return some rhs
  return none

/-- `c` applied to `args`, with its universe levels solved again: the arguments may now live in
other universes. -/
def mkAppRelevel (c : Name) (us : List Level) (args : Array Expr) : MetaM Expr := do
  try
    let e ← mkAppOptM c (args.map some)
    let e ← instantiateMVars e
    if e.hasLevelMVar then failure
    return e
  catch _ =>
    return mkAppN (Lean.mkConst c us) args

/-- A generic definition from an earlier command, at this command's monad, its instances
synthesised from this command's classes. -/
def reusedApp (ctx : Ctx) (c' : Name) (us : List Level) : MetaM Expr := do
  let info ← getConstInfo c'
  let lvls ← (info.levelParams.drop us.length).mapM fun _ => mkFreshLevelMVar
  let mut e := Lean.mkConst c' (us ++ lvls)
  let mut ty ← inferType e
  -- The monad.
  let .forallE _ d b _ := ty | failure
  unless ← isDefEq d (← inferType ctx.m) do failure
  e := mkApp e ctx.m
  ty := b.instantiate1 ctx.m
  -- Its instances.
  repeat
    let .forallE _ d b bi := ty | break
    unless bi.isInstImplicit do break
    let inst ← synthInstance (← instantiateMVars d)
    e := mkApp e inst
    ty := b.instantiate1 inst
  let app ← instantiateMVars e
  if app.hasLevelMVar then failure
  return app

/-- The generic version of `c`, applied to this command's monad and instances. -/
def genApp (ctx : Ctx) (c' : Name) (us : List Level) (fresh : Bool) : MetaM Expr :=
  if fresh then
    return mkAppN (Lean.mkConst c' (us ++ ctx.levels.map mkLevelParam)) ctx.binders
  else reusedApp ctx c' us

mutual

/-- Replace the concrete monad by the generic one in `e`. -/
partial def visit (ctx : Ctx) (e : Expr) : MetaM Expr :=
  transform e (pre := fun e => do
    if ← isM ctx e then return .done ctx.m
    let .app .. := e | return .continue
    -- A primitive with a method standing for it: the method, by definition.
    if let some e' ← rewritePrim? e then return .done (← visit ctx e')
    let f := e.getAppFn
    let args := e.getAppArgs
    -- The monad applied: `M α`.
    for k in [1:args.size] do
      if ← isM ctx (mkAppN f (args.extract 0 k)) then
        let rest ← (args.extract k args.size).mapM (visit ctx)
        return .done (mkAppN ctx.m rest)
    let info ← getFunInfoNArgs f args.size
    let mut args' := #[]
    for h : i in [:args.size] do
      let a := args[i]
      -- An instance, by binder or by type: projections take their class's instances implicitly.
      let aTy ← instantiateMVars (← inferType a)
      let isInst := info.paramInfo[i]?.any (·.isInstImplicit) || (← isClass? aTy).isSome
      if isInst && (← mentionsM ctx aTy) then
        -- An instance at the concrete monad: synthesised again at the generic one.
        let ty ← visit ctx aTy
        let some inst ← observing? (synthInstance ty) |
          throwError "rg_generalize: no instance{indentExpr ty}\nThe program uses this at the \
            concrete monad, and the classes given do not provide it."
        args' := args'.push inst
      else
        args' := args'.push (← visit ctx a)
    -- A definition of the user's in the concrete monad: its generic version.
    if let .const c us := f then
      if ← isUserDefInM ctx c then
        let existed := (← getEnv).contains (c ++ `gen) && !(← ctx.done.get).contains c
        let c' ← generalizeConst ctx c
        let fresh := !existed && !(← ctx.reused.get).contains c'
        if existed then ctx.reused.modify (·.insert c')
        let f' ← genApp ctx c' us fresh
        return .done (mkAppN f' args')
    if let .const c us := f then
      if args' != args then return .done (← mkAppRelevel c us args')
    return .done (mkAppN (← visit ctx f) args'))

/-- Generalise a definition in the concrete monad, once. -/
partial def generalizeConst (ctx : Ctx) (c : Name) : MetaM Name := do
  if let some c' := (← ctx.done.get)[c]? then return c'
  let some (.defnInfo info) := (← getEnv).find? c |
    throwError "rg_generalize: {c} is not a definition"
  let c' := c ++ `gen
  ctx.done.modify (·.insert c c')
  -- Generalised by an earlier command: reused, its instances from this command's classes.
  if (← getEnv).contains c' then
    let us := info.levelParams.map mkLevelParam
    let some e ← observing? (reusedApp ctx c' us) |
      throwError "rg_generalize: {c'} exists, generalised over classes not given here"
    unless ← isDefEq (← inferType e) (← visit ctx info.type) do
      throwError "rg_generalize: {c'} exists, with another type"
    return c'
  let type ← mkForallFVars ctx.binders (← visit ctx info.type)
  let value ← mkLambdaFVars ctx.binders (← visit ctx info.value)
  check value
  unless ← isDefEq (← inferType value) type do
    throwError "rg_generalize: the generic {c} does not have the generic type{indentExpr type}"
  let levels := info.levelParams ++ ctx.levels
  let decl : Declaration := .defnDecl {
    name := c', levelParams := levels, type := ← instantiateMVars type,
    value := ← instantiateMVars value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
  addDecl decl
  enableRealizationsForConst c'
  -- So that the generic program runs too, where its instances do.
  try compileDecl decl catch _ => pure ()
  -- At the concrete monad, it is the original, by definition. The generic monad's universes
  -- are those of the concrete one.
  let lvs ← ctx.levels.mapM fun _ => mkFreshLevelMVar
  let mTy := (← instantiateMVars (← inferType ctx.m)).instantiateLevelParams ctx.levels lvs
  unless ← isDefEq mTy (← inferType ctx.M) do
    throwError "rg_generalize: the concrete monad does not have the generic monad's type"
  let lvs ← lvs.mapM instantiateLevelMVars
  let us := info.levelParams.map mkLevelParam ++ lvs
  let mut inst := #[]
  for b in ctx.binders do
    if b == ctx.m then
      inst := inst.push ctx.M
    else
      let ty ← instantiateMVars (← inferType b)
      let ty := (ty.instantiateLevelParams ctx.levels lvs).replaceFVars
        (ctx.binders.extract 0 inst.size) inst
      inst := inst.push (← synthInstance ty)
  let lhs := Lean.mkConst c (info.levelParams.map mkLevelParam)
  let rhs := mkAppN (Lean.mkConst c' us) inst
  unless ← isDefEq lhs rhs do
    throwError "rg_generalize: the generic {c} at the concrete monad is not {c}"
  addDecl <| .thmDecl {
    name := c ++ `gen_eq
    levelParams := info.levelParams
    type := ← mkEq lhs rhs
    value := ← mkEqRefl lhs }
  return c'

end

/-- `rg_generalize foo over {m : Type → Type u} [Monad m] [Cls m]`: define `foo.gen`, the program
`foo` with its concrete monad replaced by `m`, and prove `foo.gen_eq : foo = foo.gen` at the
concrete monad, by `rfl`. Definitions of the user's in the concrete monad that `foo` uses are
generalised too. -/
syntax (name := rgGeneralize) "rg_generalize " ident " over " bracketedBinder+ : command

@[command_elab rgGeneralize] def elabRgGeneralize : CommandElab := fun stx => do
  let c ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[1])
  let binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  runTermElabM fun _ => do
    let levelsBefore := (← getLevelNames)
    withAutoBoundImplicit <| elabBinders binders fun fvars => do
      unless fvars.size ≥ 1 do throwError "rg_generalize: give the monad first"
      -- Loops are the generic monad's own, as instantiated: over programs, `Comp.loop`.
      let loopTy ← mkAppM ``ForIn #[fvars[0]!, mkConst ``Lean.Loop, mkConst ``Unit]
      let given ← fvars.anyM fun x => do isDefEq (← inferType x) loopTy
      let withLoop (k : Array Expr → TermElabM Unit) : TermElabM Unit :=
        if given then k fvars
        else withLocalDecl `instLoop .instImplicit loopTy fun x => k (fvars.push x)
      withLoop fun fvars => do
      let some (.defnInfo info) := (← getEnv).find? c |
        throwError "rg_generalize: {c} is not a definition"
      -- The concrete monad: the head of the result type.
      let M ← forallTelescope info.type fun _ r => do
        let .app M _ := r.consumeMData |
          throwError "rg_generalize: {c} is not a computation in a monad"
        if M.hasLooseBVars || M.hasFVar then
          throwError "rg_generalize: the monad of {c} depends on its arguments"
        return M
      let levels := (← getLevelNames).filter (!levelsBefore.contains ·) |>.reverse
      let done ← IO.mkRef {}
      let reused ← IO.mkRef {}
      let ctx : Ctx := { M, binders := fvars, levels, done, reused }
      discard <| generalizeConst ctx c

end RGAlgebra.Generalize
