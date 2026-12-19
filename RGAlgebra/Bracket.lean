import RGAlgebra.Basic

/-!
# Brackets: specifications and programs as commands

`⟦·⟧` makes a command of what it encloses:

* `⟦m⟧`, for a program `m`, is its runs (`Comp.run`);
* `⟦q⟧`, for a relation `q`, is the specification terminating related by `q` (`tspec`), as in
  Hayes's `[q]`.

Both are elaborated here, by name, since programs and specifications are defined in files that
do not import each other. A relation is elaborated once the algebra of commands is known, which
fixes the state type, so `⟦{x | x.2 = x.1 + 1}⟧` needs no type ascription
(`elabOverAlgebra`).
-/

namespace RGAlgebra

open Lean Elab Term Meta

/-- `f a₁ … aₙ`, with the algebra of commands `C` known from the expected type: the arguments are
elaborated once the instances over `C` have fixed the state type. -/
meta def elabOverAlgebra (f : Name) (args : Array Term) (expected? : Option Expr) :
    TermElabM Expr := do
  tryPostponeIfNoneOrMVar expected?
  let C ← instantiateMVars (expected?.getD (← mkFreshTypeMVar))
  if C.isMVar then
    return ← elabTerm (← `($(mkCIdent f) $args*)) expected?
  let ty ← inferType (← mkConstWithFreshMVarLevels f)
  let n ← forallTelescopeReducing ty fun xs _ => pure (xs.size - args.size)
  let holes ← (List.range (n - 1)).toArray.mapM fun _ => `(_)
  let mut g ← elabTerm (← `(@$(mkCIdent f) $(← exprToSyntax C) $holes*)) none
  synthesizeSyntheticMVarsNoPostponing
  for a in args do
    let .forallE _ aTy _ _ ← whnf (← inferType g)
      | throwError "`{f}`: expected a function over {C}"
    g := mkApp g (← elabTermEnsuringType a (← instantiateMVars aTy))
  return g

/-- `⟦m⟧`, a program's runs (`Comp.run`); `⟦q⟧`, terminating related by `q` (`tspec`). -/
scoped syntax:max (name := bracketStx) (priority := high) "⟦" term "⟧" : term

@[term_elab bracketStx] meta def elabBracket : TermElab := fun stx expected? => do
  let `(⟦$t⟧) := stx | throwUnsupportedSyntax
  -- A program: its runs, elaborated against the expected command type.
  let s ← saveState
  let isProg ← try
      let e ← withoutErrToSorry <| elabTerm t none
      pure ((← whnfR (← instantiateMVars (← inferType e))).isAppOf `RGAlgebra.Comp)
    catch _ => pure false
  s.restore
  if isProg then
    return ← elabTerm (← `($(mkCIdent `RGAlgebra.Comp.run) $t)) expected?
  -- A relation: the specification.
  elabOverAlgebra `RGAlgebra.tspec #[t] expected?

end RGAlgebra
