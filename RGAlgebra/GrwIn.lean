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
instance occurs again. As with `grw`, the occurrence must not mention bound variables.
-/

namespace RGAlgebra.GrwIn

open Lean Meta Elab Tactic Mathlib.Tactic.GRewrite

/-- The first instance of the pattern `p` in `e`, assigning the pattern's holes. -/
def firstInstance (e p : Expr) : MetaM Expr := do
  let eAbst ← kabstract e p (.pos [1])
  unless eAbst.hasLooseBVars do
    throwError "grw_in: no instance of the pattern{indentExpr p}\nin{indentExpr e}"
  instantiateMVars p

/-- Rewrite the first occurrence of `e`, the instance found, by `hrel : e ~ e'` (or `e' ~ e`
with `symm`), in the target or in the hypothesis `fvar?`. Returns the goals left. -/
def rewriteAt (goal : MVarId) (fvar? : Option FVarId) (hrel : Expr) (symm : Bool) :
    MetaM (List MVarId) := goal.withContext do
  let config : Mathlib.Tactic.GRewrite.Config := { useKAbstract := true, occs := .pos [1] }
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
syntax (name := grwInWith) "grw_in " term " with " ("← ")? term (Lean.Parser.Tactic.location)? : tactic

/-- `grw_in P => Q` replaces the first subterm matching `P` by `Q`, leaving the inequality that
needs, in whichever direction its position asks for; `grw_in P => Q by tac` proves it by
`tac`. See the module documentation. -/
syntax (name := grwInTo) "grw_in " term " => " term (Lean.Parser.Tactic.location)? (" by " tacticSeq)? : tactic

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
    let inst ← firstInstance e pat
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
    let gs ← rewriteAt goal fvar? hrel back.isSome
    replaceMainGoal (gs ++ (← leftover hrel))
  | `(tactic| grw_in $p => $q $[$loc]? $[by $tac]?) => withMainContext do
    let goal ← getMainGoal
    let rest := (← getGoals).drop 1
    let fvar? ← locFVar? loc
    let e ← match fvar? with
      | some h => instantiateMVars (← h.getType)
      | none => instantiateMVars (← goal.getType)
    let pat ← Term.withoutErrToSorry <| elabTerm p none (mayPostpone := true)
    let inst ← firstInstance e pat
    let repl ← Term.withoutErrToSorry <| elabTerm q (← inferType inst)
    Term.synthesizeSyntheticMVarsNoPostponing
    let repl ← instantiateMVars repl
    -- The direction the position asks for: try replacing upwards, then downwards.
    let attempt (up : Bool) : TacticM (Option (List MVarId × MVarId)) := do
      let saved ← saveState
      try
        let ty ← if up then mkAppM ``LE.le #[inst, repl] else mkAppM ``LE.le #[repl, inst]
        let h ← mkFreshExprSyntheticOpaqueMVar ty
        let gs ← rewriteAt goal fvar? h (symm := !up)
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
