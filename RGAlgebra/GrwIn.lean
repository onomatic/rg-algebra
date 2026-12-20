import Mathlib.Tactic.GRewrite

/-!
# Rewriting at a pattern, in a monotone context

`grw [T]` (Mathlib) rewrites with an inequality `T : a ≤ b` wherever `a` occurs, using the
`@[gcongr]` lemmas to show that the context of each occurrence is monotone or antitone there, so
that the rewrite strengthens the goal. `grw_in` chooses the place by a pattern instead, and says
how to justify the step there:

* `grw_in P with T` finds the first subterm matching the pattern `P` (holes `_` allowed), and
  rewrites it by the theorem `T`, its left side unified with that subterm. Its hypotheses are
  left as goals. `grw_in P with ← T` uses `T` backwards: its right side is unified with the
  subterm, which is replaced by its left side.
* `grw_in P => Q` replaces the first subterm matching `P` by `Q`, leaving as a goal the
  inequality that this needs: `P ≤ Q` or `Q ≤ P`, whichever the position of the subterm asks
  for (for sets, `≤` is `⊆`). `grw_in P => Q by tac` proves it by `tac`.

Either may end with `at h`, to rewrite in a hypothesis: forwards, so that the new hypothesis
follows from the old.

The first match is in the order `rw` uses. Only that occurrence is rewritten, even where its
instance occurs again. A pattern's head is matched as written, its arguments up to definitional
equality: a definition at the head is not unfolded to make a match, so a tag that unfolds to its
argument, such as a name `y ∷ _` (`SepAlg.Named`), is respected. As with `grw`, the occurrence must
not mention bound variables.
-/

namespace RGAlgebra.GrwIn

open Lean Meta Elab Tactic Mathlib.Tactic.GRewrite

/-- Whether `e` matches the pattern `p`, assigning `p`'s holes. The head of an application is
matched as it is, and the arguments up to definitional equality: so a definition at the head is
not unfolded to make a match. A pattern `named "y" _` for a name (`SepAlg.Named`) matches only a
term named `y`, though `named` unfolds to its argument. -/
def matchHead (p e : Expr) : MetaM Bool := do
  let p ← instantiateMVars p
  let s ← saveState
  let ok ← do
    if p.isApp && e.isApp && p.getAppNumArgs == e.getAppNumArgs then
      let ps := p.getAppArgs
      let es := e.getAppArgs
      if !(← isDefEq p.getAppFn e.getAppFn) then pure false
      else (List.range ps.size).allM fun i => isDefEq ps[i]! es[i]!
    else if p.isApp || e.isApp then pure false
    else isDefEq p e
  unless ok do s.restore
  return ok

/-- The subterms of `e` in the order `kabstract` visits them, with the number of bound
variables above each. -/
partial def subterms (e : Expr) (offset : Nat := 0) : Array (Expr × Nat) :=
  let here := #[(e, offset)]
  match e with
  | .app f a => here ++ subterms f offset ++ subterms a offset
  | .mdata _ b => here ++ subterms b offset
  | .proj _ _ b => here ++ subterms b offset
  | .letE _ t v b _ => here ++ subterms t offset ++ subterms v offset ++ subterms b (offset + 1)
  | .lam _ d b _ => here ++ subterms d offset ++ subterms b (offset + 1)
  | .forallE _ d b _ => here ++ subterms d offset ++ subterms b (offset + 1)
  | _ => here

/-- The first instance of the pattern `p` in `e` (`matchHead`), assigning the pattern's holes,
and which occurrence of that instance it is, as `kabstract` counts them: so that a rewrite by
occurrence changes this one, not an earlier subterm equal to it by unfolding. -/
def firstInstance (e p : Expr) : MetaM (Expr × Nat) := do
  let p ← instantiateMVars p
  let subs := subterms e
  let some j ← (List.range subs.size).findM? fun j => do
      let (t, _) := subs[j]!
      if t.hasLooseBVars then return false
      if t.toHeadIndex != p.toHeadIndex || t.headNumArgs != p.headNumArgs then return false
      matchHead p t |
    throwError "grw_in: no instance of the pattern{indentExpr p}\nin{indentExpr e}"
  let inst ← instantiateMVars p
  -- count, as `kabstract` does, the subterms up to this one that unify with the instance
  let mut occ := 0
  for k in [0:j+1] do
    let (t, _) := subs[k]!
    if t.hasLooseBVars then continue
    if t.toHeadIndex != inst.toHeadIndex || t.headNumArgs != inst.headNumArgs then continue
    let s ← saveState
    if ← isDefEq t inst then occ := occ + 1
    s.restore
  return (inst, occ)

/-- Rewrite occurrence `occ` of `e`, the instance found, by `hrel : e ~ e'` (or `e' ~ e` with
`symm`), in the target or in the hypothesis `fvar?`. Returns the goals left. -/
def rewriteAt (goal : MVarId) (fvar? : Option FVarId) (hrel : Expr) (symm : Bool)
    (occ : Nat := 1) : MetaM (List MVarId) := goal.withContext do
  let config : Mathlib.Tactic.GRewrite.Config := { useKAbstract := true, occs := .pos [occ] }
  match fvar? with
  | none =>
    let r ← goal.grewrite (← instantiateMVars (← goal.getType)) hrel #[]
      (forwardImp := false) (symm := symm) (config := config)
    let mvarNew ← mkFreshExprSyntheticOpaqueMVar r.eNew (← goal.getTag)
    goal.assign (r.impProof.app mvarNew)
    return mvarNew.mvarId! :: r.mvarIds
  | some fvarId =>
    let r ← goal.grewrite (← instantiateMVars (← fvarId.getType)) hrel #[]
      (forwardImp := true) (symm := symm) (config := config)
    let { mvarId, .. } ← goal.replace fvarId (r.impProof.app (.fvar fvarId)) r.eNew
    return mvarId :: r.mvarIds

/-- If `e` is a relation `r a b`, its sides. -/
def relSides? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .app (.app _ lhs) rhs => some (lhs, rhs)
  | _ => none


/-- The goals among the metavariables of `e` still unassigned: hypotheses of a theorem used. -/
def leftover (e : Expr) : MetaM (List MVarId) := do
  (← getMVarsNoDelayed (← instantiateMVars e)).toList.filterM fun m => do
    return !(← m.isAssigned)

/-- `grw_in P with T` rewrites the first subterm matching the pattern `P` by the theorem `T`;
`grw_in P with ← T` uses `T` backwards. See the module documentation. -/
syntax (name := grwInWith) "grw_in " term " with " ("← ")? term
    (Lean.Parser.Tactic.location)? : tactic

/-- `grw_in P => Q` replaces the first subterm matching `P` by `Q`, leaving the inequality that
needs, in whichever direction its position asks for; `grw_in P => Q by tac` proves it by
`tac`. See the module documentation. -/
syntax (name := grwInTo) "grw_in " term " => " term
    (Lean.Parser.Tactic.location)? (" by " tacticSeq)? : tactic

/-- The hypothesis of a location `at h`, if any. -/
def locFVar? (loc : Option (TSyntax ``Lean.Parser.Tactic.location)) :
    TacticM (Option FVarId) := do
  let some loc := loc | return none
  match expandLocation loc with
  | .targets #[h] false => return some (← getFVarId h)
  | .targets #[] true => return none
  | _ => throwError "grw_in: give one hypothesis, or none for the goal"

elab_rules : tactic
  | `(tactic| grw_in $p with $[←%$back]? $t $[$loc]?) => withMainContext do
    let goal ← getMainGoal
    let fvar? ← locFVar? loc
    let e ← match fvar? with
      | some h => instantiateMVars (← h.getType)
      | none => instantiateMVars (← goal.getType)
    let pat ← Term.withoutErrToSorry <| elabTerm p none (mayPostpone := true)
    let (inst, occ) ← firstInstance e pat
    let thm ← Term.withoutErrToSorry <| elabTerm t none (mayPostpone := true)
    let (xs, _, ty) ← withReducible <|
      forallMetaTelescopeReducing (← instantiateMVars (← inferType thm))
    let some (lhs, rhs) := relSides? ty.cleanupAnnotations |
      throwError "grw_in: `{ty}` is not a relation"
    let side := if back.isSome then rhs else lhs
    unless ← isDefEq side inst do
      throwError "grw_in: the {if back.isSome then "right" else "left"} side of{indentExpr ty}\n\
        does not match{indentExpr inst}"
    let hrel ← instantiateMVars (mkAppN thm xs)
    let gs ← rewriteAt goal fvar? hrel back.isSome occ
    replaceMainGoal (gs ++ (← leftover hrel))
  | `(tactic| grw_in $p => $q $[$loc]? $[by $tac]?) => withMainContext do
    let goal ← getMainGoal
    let rest := (← getGoals).drop 1
    let fvar? ← locFVar? loc
    let e ← match fvar? with
      | some h => instantiateMVars (← h.getType)
      | none => instantiateMVars (← goal.getType)
    let pat ← Term.withoutErrToSorry <| elabTerm p none (mayPostpone := true)
    let (inst, occ) ← firstInstance e pat
    let repl ← Term.withoutErrToSorry <| elabTerm q (← inferType inst)
    Term.synthesizeSyntheticMVarsNoPostponing
    let repl ← instantiateMVars repl
    -- The direction the position asks for: try replacing upwards, then downwards.
    let attempt (up : Bool) : TacticM (Option (List MVarId × MVarId)) := do
      let saved ← saveState
      try
        let ty ← if up then mkAppM ``LE.le #[inst, repl] else mkAppM ``LE.le #[repl, inst]
        let h ← mkFreshExprSyntheticOpaqueMVar ty
        let gs ← rewriteAt goal fvar? h (symm := !up) (occ := occ)
        return some (gs, h.mvarId!)
      catch _ =>
        saved.restore
        return none
    let some (gs, h) ← (do
        if let some r ← attempt true then return some r
        attempt false : TacticM _) |
      throwError "grw_in: {inst} cannot be replaced by{indentExpr repl}\nin either direction: \
        no `@[gcongr]` lemma shows its context monotone or antitone there"
    h.setTag `ineq
    let mut side := [h]
    if let some tac := tac then
      setGoals [h]
      evalTactic tac
      side ← getUnsolvedGoals
    setGoals (gs.take 1 ++ side ++ gs.drop 1 ++ rest)

end RGAlgebra.GrwIn
