import RGAlgebra.FamilyTriple
import RGAlgebra.RGSpecAttr
import RGAlgebra.RGInterp
import RGAlgebra.Contracts
import RGAlgebra.GreatestLoop

/-!
# Generating verification conditions under rely and guarantee

`rg_vcgen` reduces a goal `prog ≤ Comp.spec fun b => rgt r g (q b)` to inclusions of relations.
Separation-logic goals, triples from an assertion `embed X` and families of them over frames,
it proves backwards keeping the precondition an assertion (`SepRG.SLWp`, which extends the
tactic): there the frame of a call is a wand, and one entailment is left.
It computes a relational weakest precondition backwards through the program, one rule per
construct, and asks that it hold of the identity (`RGFamily.le_spec_of_le_wp`).

The rules are those of a family of relational specifications (`RGAlgebra.SpecFamily`), so the
same goal with partial specifications, `rgp r g (q b)`, is reduced the same way: the family is
read off the goal's specification (`rgt` for `rgtFamily`, `rgp` for `rgpFamily`), and the
specifications are written as its members. A member carries a flag, that it takes a step, which
only a loop that need not exit asks for, where an iteration continues; backwards, a step clears
it, and what does not step passes it back. So the flag left at the start of an iteration says
whether an iteration may continue without a step; if so, the condition left, named `progress`,
is `False` where it may.

Going backwards matters for bind: the continuation is handled first, which fixes the
postcondition of what comes before (`Comp.le_wp_bind`). Triples `RGTriple r g p prog q` and
`RGPTriple r g p prog q`, encoded with a test, are reduced the same way, with the precondition
holding of the identity on `p` (`RGFamily.triple_of_le_wp`). The constructs are recognised by
the head of the program:

* `bind`, `pure`, `let`, `if`, `if h :`, `Sum.elim` and `match`. For a `match` the precondition
  is the same case analysis (by the type's `casesOn`): the goal is split on the discriminant,
  generalised to a variable first if it is not one, both sides reduced, and each case continued.
  So `return` from inside a loop, which the loop's result is matched on after, is handled;
* `Comp.pstep`, `Comp.idle`, `Comp.read`, `Comp.atomic`, `Comp.atomicRel`,
  `Comp.atomicRelAssert`;
* the statements of contracts and nondeterminism (`RGAlgebra.Contracts`): `Comp.assertion`, which
  must hold, `Comp.assume`, `Comp.choice` and `Comp.nondet`, every branch; `Comp.pick`,
  `Comp.method` and `Comp.contract` by rewriting to those (`rg_unfold`);
* specification leaves `Comp.spec fun b => rgt r' g' (t b)`, or of the goal's family
  (`rgp r' g' (t b)`);
* `Comp.par`, by the rely-guarantee rule, each thread by its registered specification, total or
  of the goal's family; if a thread's specification steps, so does the composition;
* `for` loops over lists (`forIn`), and over arrays and ranges of naturals (`[a:b]`, `a...<b`,
  `a...=b`) rewritten to lists by `rg_unfold`, with a specification family indexed by what is
  left of the list, given to the tactic in order: `rg_vcgen [S₁, S₂]`, with `Sᵢ suf b c` the
  specification of the rest of the loop from accumulator `b`, returning `c`. Each iteration
  followed by the rest of the loop is normalised and reduced, at every split of the list, and so
  is finishing. No variant is needed: lists are finite;
* Lean's `while` and `repeat` (`forIn` over `Lean.Loop`), with a specification family and a
  variant on the accumulator given to the tactic as a pair, `rg_vcgen [(S, v)]`, `S b c` the
  specification of the rest of the loop from `b`, returning `c`. The variant is checked, and each
  iteration followed by the rest of the loop is normalised and reduced, and the loop meets the
  specification (`Comp.loopForIn_le_spec`). When termination rests on the shared state, the
  variant is given on the state instead, `rg_vcgen [(S, ⟨v⟩)]`: each iteration from where `v` is
  below `k + 1`, followed by the rest of the loop asserted to start below `k`, meets `S`
  (`Comp.loopForIn_le_spec_of_stateVariant`). So the rely must not increase `v`. When the bound
  is not a function of the state, it is kept as ghost state, `rg_vcgen [(S, ⟨J⟩)]` with `J k b`
  the states at bound `k` (`Comp.GhostBound`): each iteration from a state at bound `k`, followed
  by the rest of the loop from a state at a smaller bound, meets `S`, and the loop is entered
  from a state at some bound (`Comp.loopForIn_le_spec_of_bound`). A loop that
  need not exit is given its partial specification alone, `rg_vcgen [S]` with
  `S b c = rgp r g (R b c)`: each iteration either exits related by `R b c`, or continues,
  taking a step, related so that the rest of the loop then relates by `R b c`
  (`RGFamily.le_wp_while_partial`). Under `StateT`, `ReaderT`, `ExceptT` and `OptionT` over
  `Comp`, stacked or not, the loop is the greatest (`GreatestLoop`), and its `run`s are the loop of
  programs carrying what the transformers add, so the annotation is over that: the local state
  beside the loop's value, the value or the exit (`Except ε γ`, `Option γ`), each a case of the
  iteration. In code written for any monad the loop is Lean's own, only some solution of its
  unfolding; it is below the greatest (`GreatestLoop.leanLoop_le_gloop`), which the tactic proves
  in its place, with the same annotations;
* loops annotated with their specification and variant (`Comp.loopInv`): the variant is checked,
  and each iteration followed by the rest of the loop is reduced in turn. The iteration is first
  split on the loop value if the body matches on it, and normalised (the body unfolded, and
  `bind_assoc`, `pure_bind`, `ite_bind` and the cases of `Sum.elim`), so that each way it
  continues meets the loop's specification at its own value, not at every value;
* programs in a monad over `Comp` (`StateT`, `ExceptT`, `ReaderT`, `OptionT`), taken down to
  `Comp` by rewriting with the transformers' `run` lemmas (the simp set `rg_unfold`, which may be
  extended) after unfolding the user's definitions under the `run`. These monads are wrappers
  over `Comp`: local state becomes an argument and a component of the result, and an exception a
  result, matched on by the bind. A monad's own operations (`bind`, `pure`, …) are kept as they
  are, for the `run` lemmas to match. The program is given as it is: unfolding it by hand inlines
  the transformer's own `bind`, which a `run` lemma may then not match, and the tactic says so;
* computations in a monad interpreted into programs (`RGInterp`), by pushing `interp` through
  `pure` and `bind`;
* a program specified by a hypothesis `h : ∀ …, m ≤ Comp.spec …`, by that, its parameters fixed
  by the program: so a program with unknown parts, a variable or a deeply embedded program's
  meaning `denote c`, say, is proved from specifications of those parts, as rules for every
  program of a language are (`RGAlgebraTest/DeepEmbedding.lean`). Premises of the hypothesis
  that the program does not settle (`c ∈ K`, for a code `c` read from the state) are asserted
  before its specification, and so become part of the precondition
  (`Comp.le_wp_of_imp_le_spec`). A hypothesis is used wherever it matches, inside a branch of a
  `match` too, so that a program fetched from the state is taken by its specification and never
  run; In `Comp.par`, a thread is
  likewise taken by its hypothesis first;
* any other named program with a registered specification (`@[rg_spec]`), by that; otherwise a
  rewrite by `rg_unfold` (an interface's instance at programs, as for `MonadWorld`), and
  otherwise a definition of the user's is unfolded.

Each step first weakens the precondition to a fresh one, so that a rule always matches, and the
inclusion between them is closed when trivial or left as a verification condition. Side
conditions (a step is guaranteed, a leaf's rely and guarantee fit the context) are likewise
closed when trivial (`s ⊆ s`, `s ⊆ univ`), or by `rg_side`, which libraries extend, and
otherwise left. A step that cannot be shown to keep to the guarantee from every state is asked
to keep to it only from the states it can be taken in, those the precondition allows after rely
steps (Jones's rule, `RGFamily.le_wp_pstep_guarded`, and for checked steps
`RGFamily.le_wp_atomicRelAssert_guarded`): the condition joins the precondition, and so the
verification condition, and no `guar` goal is left for it. A contract, or another leaf asserting
its precondition, whose rely and guarantee cannot be shown to fit the context's is likewise asked
to fit only where its precondition is asserted (`RGFamily.le_wp_assert_spec_rgt_rg_guarded`), so
that the fit may rest on values the program computed, the part of the state a callee is given;
its run is then known by the context's rely and its own guarantee. A guarantee may then depend
on the state, as a lock's does: a thread writes the data only while it holds the lock. Likewise
a call whose specification's rely and guarantee cannot be shown to fit the context's from every
state is made from a *phase*: a hypothesis `Stable S T`, or a lemma registered `@[rg_phase]`,
whose steps `T` are the callee's rely and guarantee (`RGFamily.le_wp_spec_rgp_phase`,
`le_wp_spec_rgt_rgp_phase`, `le_wp_spec_rgt_phase`). The state must be in `S` before the call,
which joins the verification condition; the call ends in `S`; and the `rely` and `guar` goals ask
the fit only on steps from `S`. A critical section proved with no interference, say, called where
the thread holds the lock: concurrent separation logic's rule for it, applied by the tactic. A
program the tactic does not recognise is an error, naming it; `rg_wp`
reduces a goal `pre ≤ Comp.wp prog post` as far as it can and leaves the rest. The verification
conditions are simplified: residuals through compositions and the identity are split and
unfolded, conditional sets split, and trivial conditions closed. Variants are tried by
`rg_variant`, which proves that each iteration continues only with a smaller value. The rest are
closed by a tactic given as `rg_vcgen with tac`, where it closes them.

The goals left are named, for `case`: `vc` (the precondition holds initially), `step` (an
iteration of a loop), `done` (finishing a `for` loop), `variant`, `guar` (a step or a leaf keeps
to the guarantee), `rely` (a thread's or a callee's rely admits the others), `pre` (an
inclusion between preconditions), and `progress` (an iteration that continues takes a step).
-/

namespace RGAlgebra

open Lean Meta Elab Tactic

/-- A lift into `ExceptT` is the lifted program, its result a success. -/
theorem exceptT_run_monadLift {E α : Type _} {m n : Type _ → Type _} [Monad m]
    [MonadLiftT n m] (x : n α) :
    (monadLift x : ExceptT E m α).run = Except.ok <$> (monadLift x : m α) :=
  rfl

/-- A lift into `OptionT` is the lifted program, its result present. -/
theorem optionT_run_monadLift {α : Type _} {m n : Type _ → Type _} [Monad m] [MonadLiftT n m]
    (x : n α) : (monadLift x : OptionT m α).run = (monadLift x : m α) >>= fun a => pure (some a) :=
  rfl

/-- An exception under `StateT` is the exception of the monad below, the state kept. -/
theorem stateT_run_throw.{u, v} {E σ α : Type u} {m : Type u → Type v} [Monad m] [MonadExceptOf E m]
    (e : E) (s : σ) :
    (throw e : StateT σ m α).run s = (throw e : m α) >>= fun a => pure (a, s) :=
  rfl

/-- `StateT`'s own operations, as a transformer stacked above reaches them. -/
theorem stateT_run_get' {σ : Type _} {m : Type _ → Type _} [Monad m] (s : σ) :
    (StateT.get : StateT σ m σ).run s = pure (s, s) := rfl

theorem stateT_run_set' {σ : Type _} {m : Type _ → Type _} [Monad m] (v s : σ) :
    (StateT.set v : StateT σ m PUnit).run s = pure (⟨⟩, v) := rfl

theorem stateT_run_modifyGet' {σ α : Type _} {m : Type _ → Type _} [Monad m] (f : σ → α × σ)
    (s : σ) : (StateT.modifyGet f : StateT σ m α).run s = pure (f s) := rfl

/-- An exception under `ReaderT` is the exception of the monad below. -/
theorem readerT_run_throw {E ρ α : Type _} {m : Type _ → Type _} [Monad m] [MonadExceptOf E m]
    (e : E) (r : ρ) : (throw e : ReaderT ρ m α).run r = (throw e : m α) :=
  rfl

/-- Reading the environment of `ReaderT`, through its class. -/
theorem readerT_run_read' {ρ : Type _} {m : Type _ → Type _} [Monad m] (r : ρ) :
    (read : ReaderT ρ m ρ).run r = pure r :=
  rfl

section RunIte

variable {m : Type _ → Type _} {α σ : Type _} {c : Prop} [Decidable c]

/-! The `run` of a transformer goes through a conditional. -/

theorem stateT_run_ite (x y : StateT σ m α) (s : σ) :
    (if c then x else y).run s = if c then x.run s else y.run s := by
  split <;> rfl

theorem stateT_run_dite (x : c → StateT σ m α) (y : ¬c → StateT σ m α) (s : σ) :
    (if h : c then x h else y h).run s = if h : c then (x h).run s else (y h).run s := by
  split <;> rfl

theorem exceptT_run_ite {E : Type _} (x y : ExceptT E m α) :
    (if c then x else y).run = if c then x.run else y.run := by
  split <;> rfl

theorem exceptT_run_dite {E : Type _} (x : c → ExceptT E m α) (y : ¬c → ExceptT E m α) :
    (if h : c then x h else y h).run = if h : c then (x h).run else (y h).run := by
  split <;> rfl

theorem readerT_run_ite (x y : ReaderT σ m α) (s : σ) :
    (if c then x else y).run s = if c then x.run s else y.run s := by
  split <;> rfl

theorem readerT_run_dite (x : c → ReaderT σ m α) (y : ¬c → ReaderT σ m α) (s : σ) :
    (if h : c then x h else y h).run s = if h : c then (x h).run s else (y h).run s := by
  split <;> rfl

theorem optionT_run_ite (x y : OptionT m α) :
    (if c then x else y).run = if c then x.run else y.run := by
  split <;> rfl

theorem optionT_run_dite (x : c → OptionT m α) (y : ¬c → OptionT m α) :
    (if h : c then x h else y h).run = if h : c then (x h).run else (y h).run := by
  split <;> rfl

end RunIte

section ForInList

variable {m : Type → Type _} [Monad m] [LawfulMonad m] {β : Type} {b : β}

/-! A `for` loop over a range of naturals or an array is one over a list. -/

theorem forIn_rco_eq_toList {lo hi : ℕ} {f : ℕ → β → m (ForInStep β)} :
    forIn (lo...<hi) b f = forIn (lo...<hi).toList b f := by
  rw [← forIn'_eq_forIn (lo...<hi) b (fun a _ => f a), Std.Rco.forIn'_eq_forIn'_toList,
    forIn'_eq_forIn]
  all_goals intros; rfl

theorem forIn_rcc_eq_toList {lo hi : ℕ} {f : ℕ → β → m (ForInStep β)} :
    forIn (lo...=hi) b f = forIn (lo...=hi).toList b f := by
  rw [← forIn'_eq_forIn (lo...=hi) b (fun a _ => f a), Std.Rcc.forIn'_eq_forIn'_toList,
    forIn'_eq_forIn]
  all_goals intros; rfl

omit [LawfulMonad m] in
theorem forIn_array_eq_toList {α : Type _} {xs : Array α} {f : α → β → m (ForInStep β)} :
    forIn xs b f = forIn xs.toList b f :=
  Array.forIn_toList.symm

end ForInList

attribute [rg_unfold] optionT_run_monadLift readerT_run_read' stateT_run_throw readerT_run_throw
  stateT_run_get' stateT_run_set' stateT_run_modifyGet'

attribute [rg_unfold] GreatestLoop.stateTBody GreatestLoop.withState_done
  GreatestLoop.withState_yield GreatestLoop.readerTBody GreatestLoop.exceptTBody.eq_def
  GreatestLoop.exceptStep_error GreatestLoop.exceptStep_done GreatestLoop.exceptStep_yield
  GreatestLoop.optionTBody.eq_def GreatestLoop.optionStep_none GreatestLoop.optionStep_done
  GreatestLoop.optionStep_yield GreatestLoop.forIn_stateT GreatestLoop.forIn_readerT
  GreatestLoop.forIn_exceptT GreatestLoop.forIn_optionT GreatestLoop.stateT_run_gloop
  GreatestLoop.readerT_run_gloop GreatestLoop.exceptT_run_gloop GreatestLoop.optionT_run_gloop
  Comp.gloop_eq

attribute [rg_unfold] forIn_rco_eq_toList forIn_rcc_eq_toList forIn_array_eq_toList
  Std.Legacy.Range.forIn_eq_forIn_range'

attribute [rg_unfold] stateT_run_ite stateT_run_dite exceptT_run_ite exceptT_run_dite
  readerT_run_ite readerT_run_dite optionT_run_ite optionT_run_dite liftM

attribute [rg_unfold] StateT.run_bind StateT.run_pure StateT.run_get StateT.run_set
  StateT.run_modify StateT.run_modifyGet StateT.run_lift StateT.run_monadLift StateT.run_map
  StateT.run_seqRight ExceptT.run_bind ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift
  ExceptT.run_map ExceptT.run_mk exceptT_run_monadLift ReaderT.run_bind ReaderT.run_pure
  ReaderT.run_read ReaderT.run_monadLift ReaderT.run_map OptionT.run_bind OptionT.run_pure
  OptionT.run_lift OptionT.run_throw OptionT.run_failure OptionT.run_map monadLift_self
  map_eq_pure_bind

/-- Close a side condition of `rg_vcgen`: a rely to admit or a guarantee to keep. Fails here;
libraries extend it with `macro_rules` (the ownership layer, `SepRG.LensRG`, with `rg_guar`),
and `rg_vcgen` tries it on every such condition. -/
syntax "rg_side" : tactic

macro_rules
  | `(tactic| rg_side) => `(tactic| fail "rg_side: no rule closes this side condition")

/-- A reflexive guarantee allows every stuttering step. -/
macro_rules
  | `(tactic| rg_side) => `(tactic| exact RGAlgebra.diagonal_subset _)

/-- Membership in a conditional set: a case for each branch. -/
theorem mem_ite_iff {σ : Type _} {p : Prop} [Decidable p] {s t : Set σ} {x : σ} :
    x ∈ (if p then s else t) ↔ (p → x ∈ s) ∧ (¬p → x ∈ t) := by
  split <;> simp_all

/-- Membership in a dependent conditional set: a case for each branch. -/
theorem mem_dite_iff {σ : Type _} {p : Prop} [Decidable p] {s : p → Set σ} {t : ¬p → Set σ}
    {x : σ} : x ∈ (if h : p then s h else t h) ↔ (∀ h : p, x ∈ s h) ∧ (∀ h : ¬p, x ∈ t h) := by
  split <;> simp_all

/-- Every result of `ExceptT`: every exception and every value. -/
theorem forall_except_iff {E α : Type _} {P : Except E α → Prop} :
    (∀ e, P e) ↔ (∀ x, P (.error x)) ∧ (∀ a, P (.ok a)) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h e => by cases e <;> simp_all⟩

namespace RGVCGen

/-- Monads over `Comp` whose programs are taken down to `Comp` by rewriting (`rg_unfold`), not by
unfolding their definitions. -/
def transformerRuns : List Name :=
  [``StateT.run, ``ExceptT.run, ``ReaderT.run, ``OptionT.run, ``RGInterp.interp]

/-- What the tactic was given: the loop specifications, used in order. -/
structure Ctx where
  invariants : IO.Ref (List Term)

/-- The next loop specification, if any is left. -/
def Ctx.next (ctx : Ctx) : TacticM (Option Term) := do
  match ← ctx.invariants.get with
  | t :: ts =>
    ctx.invariants.set ts
    return some t
  | [] => return none

/-- Name the goals, for `case`. -/
def tagAll (gs : List MVarId) (n : Name) : MetaM (List MVarId) := do
  for g in gs do g.setTag n
  return gs

/-- Apply a lemma, keeping only the goals for its non-dependent premises, or fail cleanly. -/
def tryApply (g : MVarId) (c : Name) : MetaM (Option (List MVarId)) :=
  observing? do
    g.apply (← mkConstWithFreshMVarLevels c) { newGoals := .nonDependentOnly }

/-- Unfold `let`s at the head of a program. -/
partial def zetaHead (e : Expr) : Expr :=
  match e.headBeta with
  | .letE _ _ v b _ => zetaHead (b.instantiate1 v)
  | e => e

/-- The program in a goal `pre ≤ Comp.wp prog post`, with its head beta-reduced and `let`s
unfolded. -/
def program? (g : MVarId) : MetaM (Option Expr) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t ← whnfR t
  match t.getAppFnArgs with
  | (``LE.le, #[_, _, _, rhs]) =>
    match rhs.getAppFnArgs with
    | (``Comp.wp, #[_, _, _, prog, _]) =>
      let prog := zetaHead (← instantiateMVars prog)
      -- Unfold a program that is a local definition, as a `let` in a proof makes.
      let f := prog.getAppFn
      if f.isFVar then
        if let some v ← f.fvarId!.getValue? then
          return some (zetaHead (mkAppN v prog.getAppArgs))
      return some prog
    | _ => return none
  | _ => return none

/-- The precondition in a goal `F.spec s r g p ≤ Comp.wp prog post`. -/
def precondition? (g : MVarId) : MetaM (Option Expr) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  let (``LE.le, #[_, _, lhs, _]) := t.getAppFnArgs | return none
  return some (← instantiateMVars lhs.appArg!)

/-- The flag of the precondition in a goal `F.spec s r g p ≤ Comp.wp prog post`. -/
def flag? (g : MVarId) : MetaM (Option Expr) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  let (``LE.le, #[_, _, lhs, _]) := t.getAppFnArgs | return none
  unless lhs.isAppOfArity ``RGFamily.spec 10 do return none
  return some (← instantiateMVars lhs.getAppArgs[6]!)

/-- Replace the program in a goal `pre ≤ Comp.wp prog post` by a definitionally equal one. -/
def setProgram (g : MVarId) (prog : Expr) : MetaM MVarId := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  match t.getAppFnArgs with
  | (``LE.le, #[A, inst, lhs, rhs]) =>
    match rhs.getAppFnArgs with
    | (``Comp.wp, #[a₀, a₁, a₂, _, post]) =>
      let rhs' := mkAppN rhs.getAppFn #[a₀, a₁, a₂, prog, post]
      g.replaceTargetDefEq (mkAppN t.getAppFn #[A, inst, lhs, rhs'])
    | _ => return g
  | _ => return g

/-- Unfold a definition of the user's at the head of a program, reducing a `match` on a
constructor. Definitions of the library itself are its primitives, and are left. -/
def unfoldProgram? (prog : Expr) : MetaM (Option Expr) := do
  let some c := prog.getAppFn.constName? | return none
  -- The library's definitions stay, except an iteration of a loop under a transformer, which
  -- may match on the value it carries.
  let loopBody := [``GreatestLoop.stateTBody, ``GreatestLoop.readerTBody,
    ``GreatestLoop.exceptTBody, ``GreatestLoop.optionTBody].contains c
  if (`RGAlgebra).isPrefixOf c && !loopBody then return none
  if (← isMatcher c) then return none
  if transformerRuns.contains c || c == ``MonadLift.monadLift || c == ``Functor.map then
    return none
  let some p ← unfoldDefinition? prog | return none
  return some (← whnfCore p)

/-- Take a program in a monad over `Comp` down to `Comp`, in a goal `pre ≤ Comp.wp prog post`:
unfold the user's definitions under a transformer's `run`, then rewrite by `rg_unfold`. The goal
left, if the program changed. -/
def unfoldRun? (g : MVarId) (prog : Expr) : TacticM (Option MVarId) := g.withContext do
  -- The user's definitions under the `run`, for the rewriting to see the program's binds.
  let mut lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
    #[← `(Lean.Parser.Tactic.simpLemma| rg_unfold)]
  if prog.getAppFn.constName?.any transformerRuns.contains then
    -- Under each `run`, through the `run`s of transformers stacked below it.
    let mut todo := prog.getAppArgs.toList
    while !todo.isEmpty do
      let a := todo.head!
      todo := todo.tail!
      let some c := a.getAppFn.constName? | continue
      if transformerRuns.contains c then
        todo := todo ++ a.getAppArgs.toList
        continue
      if (`RGAlgebra).isPrefixOf c then continue
      -- A monad's own operations, and branching, stay: the `run` lemmas match them.
      if [``Bind.bind, ``Pure.pure, ``Functor.map, ``Seq.seq, ``SeqLeft.seqLeft,
        ``SeqRight.seqRight, ``ite, ``dite].contains c then continue
      if ← isMatcher c then continue
      if (← getEnv).find? c |>.any (·.isDefinition) then
        lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent c):ident))
  let saved ← saveState
  setGoals [g]
  let ok ← try
      evalTactic (← `(tactic| simp only [$lemmas,*]))
      pure true
    catch _ => pure false
  -- Unless the program changed, leave the goal as it was.
  let some g' ← (do
      unless ok do return none
      let [g'] ← getGoals | return none
      let some prog' ← program? g' | return none
      if prog' == prog then return none
      return some g') | saved.restore; return none
  return some g'

/-- `ExceptT.run` and `OptionT.run` are the identity, so `simp` sees through them, and a
conditional below one whose type is written unfolded, `m (Except ε α)`, as a transformer stacked
above may leave it, is not rewritten by their `run` lemmas. Push the `run` into the branches
directly: the program is definitionally the same. -/
def pushRunIntoBranches? (g : MVarId) (prog : Expr) : MetaM (Option MVarId) := g.withContext do
  unless prog.isAppOf ``ExceptT.run || prog.isAppOf ``OptionT.run do return none
  let some x := prog.getAppArgs.back? | return none
  let run (e : Expr) : Expr := mkAppN prog.getAppFn (prog.getAppArgs.pop.push e)
  let x := x.headBeta
  if x.isAppOfArity ``ite 5 then
    let args := x.getAppArgs
    let prog' ← mkAppOptM ``ite #[none, args[1]!, args[2]!, run args[3]!, run args[4]!]
    return some (← setProgram g prog')
  if x.isAppOfArity ``dite 5 then
    let args := x.getAppArgs
    let branch (b : Expr) : MetaM Expr := do
      lambdaTelescope b fun hs body => do mkLambdaFVars hs (run body)
    let prog' ← mkAppOptM ``dite
      #[none, args[1]!, args[2]!, ← branch args[3]!, ← branch args[4]!]
    return some (← setProgram g prog')
  return none

/-- Lean's own loop, from code written for any monad, under any stack of `StateT`, `ReaderT`,
`ExceptT` and `OptionT` over `Comp`: replace it by the greatest loop, which is above it
(`GreatestLoop.leanLoop_le_gloop`), the order of the stack being pointwise in its states, then
take the `run`s down (`rg_unfold`). The goal left, if the program is such a loop. -/
def leanLoopToGreatest? (g : MVarId) (prog : Expr) : TacticM (Option MVarId) := g.withContext do
  -- Peel the `run`s, keeping the states and environments they are given, outermost first.
  let mut cur := prog
  let mut args : Array Expr := #[]
  repeat
    let as := cur.getAppArgs
    match cur.getAppFn.constName? with
    | some ``StateT.run | some ``ReaderT.run =>
      if as.size != 5 then break
      args := args.push as[4]!
      cur := as[3]!
    | some ``ExceptT.run =>
      if as.size != 4 then break
      cur := as[3]!
    | some ``OptionT.run =>
      if as.size != 3 then break
      cur := as[2]!
    | _ => break
  unless cur.isAppOfArity ``ForIn.forIn 8 do return none
  let fa := cur.getAppArgs
  unless fa[3]!.isAppOf ``Lean.instForInLoopUnitOfMonad do return none
  let some r ← observing? do
      let h ← mkAppM ``GreatestLoop.leanLoop_le_gloop #[fa[5]!, fa[6]!, fa[7]!]
      let G ← mkAppM ``GreatestLoop.gloop #[fa[6]!, fa[7]!]
      let prog' := prog.replace fun e => if e == cur then some G else none
      let ty ← mkAppM ``LE.le #[prog, prog']
      let hP := mkAppN h args.reverse
      unless ← isDefEq (← inferType hP) ty do failure
      let [g'] ← g.apply (← mkAppM ``Comp.le_wp_of_prog_le #[← mkExpectedTypeHint hP ty])
        | failure
      return g'
    | return none
  let saved ← saveState
  setGoals [r]
  try
    evalTactic (← `(tactic| simp only [rg_unfold]))
    let [g'] ← getGoals | saved.restore; return none
    return some g'
  catch _ =>
    saved.restore
    return none

/-- Split on a loop value that the body matches on: in a goal `f b >>= k ≤ spec P` where `f b`
unfolds to a `match` on the variable `b`. -/
def splitOnValue (g : MVarId) (b : FVarId) : MetaM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  let (``LE.le, #[_, _, lhs, _]) := t.getAppFnArgs | return [g]
  let (``Bind.bind, #[_, _, _, _, m, _]) := lhs.getAppFnArgs | return [g]
  let some m' ← unfoldProgram? m.headBeta | return [g]
  let some app ← matchMatcherApp? m' | return [g]
  unless app.discrs.any (·.isFVarOf b) do return [g]
  let subgoals ← g.cases b
  return subgoals.toList.map (·.mvarId)

/-- The case analysis of a precondition on `x`, with a fresh precondition for each case:
`T.casesOn x ?p₁ … ?pₙ`, for an inductive type `T` without indices. -/
def casesPre (x setTy : Expr) : MetaM (Option Expr) := do
  let xTy ← whnf (← inferType x)
  let .const ind us := xTy.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? ind | return none
  unless iv.numIndices == 0 do return none
  let params := xTy.getAppArgs.extract 0 iv.numParams
  let lvl ← getLevel setTy
  let motive ← withLocalDeclD `x xTy fun y => mkLambdaFVars #[y] setTy
  let casesOn := mkAppN (mkConst (mkCasesOnName ind) (lvl :: us)) (params ++ #[motive, x])
  -- The preconditions of the cases must not depend on `x`, which the split replaces.
  let lctx ← getLCtx
  let lctx := if x.isFVar then lctx.erase x.fvarId! else lctx
  let insts ← getLocalInstances
  -- One case for each constructor: the type of the result may itself be a function type.
  let mut e := casesOn
  let mut ty ← whnf (← inferType casesOn)
  for _ in [0:iv.numCtors] do
    let .forallE _ d b _ := ty | return none
    let m ← mkFreshExprMVarAt lctx insts d
    e := mkApp e m
    ty ← whnf (b.instantiate1 m)
  return some e

/-- Close a side condition that is a trivial inclusion (`s ⊆ s`, `s ⊆ univ`, `∅ ⊆ s`), or
leave it. -/
def closeRfl (g : MVarId) : MetaM (List MVarId) := do
  -- Under the binders of a family of inclusions, one for each result, say.
  let closed ← observing? do
    let (_, g') ← g.intros
    for c in [``Set.Subset.rfl, ``Set.subset_univ, ``Set.empty_subset,
        ``diagonal_union_subset_self] do
      -- Only if nothing is left: an `apply` that leaves the goal again has closed nothing.
      let ok ← observing? do
        unless (← g'.apply (← mkConstWithFreshMVarLevels c)).isEmpty do failure
      if ok.isSome then return
    g'.refl
  return if closed.isSome then [] else [g]

/-- The registered specifications whose program has head `c`: only these are tried, since
unifying programs with different heads can unfold both a long way. -/
def specsFor (c? : Option Name) : MetaM (List Name) := do
  (← labelled `rg_spec).toList.filterM fun spec => do
    let some info := (← getEnv).find? spec | return false
    forallTelescope info.type fun _ t => do
      let (``LE.le, #[_, _, lhs, _]) := t.getAppFnArgs | return true
      return lhs.getAppFn.constName? == c?

/-- The hypotheses specifying programs, `h : ∀ …, m ≤ _` with `m` a program: the specifications
of a program's unknown parts, say. -/
def localSpecs (g : MVarId) : MetaM (List Expr) := g.withContext do
  let mut hs := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let isSpec ← forallTelescopeReducing d.type fun _ t => do
      let (``LE.le, #[ty, _, _, _]) := (← whnfR t).getAppFnArgs | return false
      return (← whnfR ty).isAppOf ``Comp
    if isSpec then hs := hs ++ [d.toExpr]
  return hs

/-- Apply a specification given as a term, a hypothesis say, as `applySpec?`. -/
def applySpecExpr? (g : MVarId) (thm : Expr) : MetaM (Option (List MVarId)) := do
  let ok ← withoutModifyingState do
    let (_, _, t) ← forallMetaTelescopeReducing (← inferType thm)
    let (``LE.le, #[_, _, lhs, _]) := t.getAppFnArgs | return false
    let gt ← whnfR (← instantiateMVars (← g.getType))
    let (``LE.le, #[_, _, glhs, _]) := gt.getAppFnArgs | return false
    withTransparency .instances (isDefEq lhs glhs)
  unless ok do return none
  observing? (g.apply thm)

/-- Apply a registered specification `m' ≤ Comp.spec P` to a goal `m ≤ _`, after checking that
the programs match unfolding instances only: unfolding programs would go a long way into their
definitions before failing. The specifications may need their definitions unfolded. -/
def applySpec? (g : MVarId) (spec : Name) : MetaM (Option (List MVarId)) := do
  applySpecExpr? g (← mkConstWithFreshMVarLevels spec)

/-- A bridge from specifications of other shapes: on a goal `rgt r g pre ≤ Comp.wp m Q`,
apply a registered specification of `m` of a shape a library knows, solving `pre`, and leave
its rely and guarantee conditions as goals tagged `hr` and `hg`. Fails here; libraries extend
it (the separation-logic layer, `SepRG.SLVCGen`, for families of triples over frames). -/
syntax "rg_spec_bridge" : tactic

macro_rules
  | `(tactic| rg_spec_bridge) => `(tactic| fail "rg_spec_bridge: no bridge applies")

/-- Try the bridge from specifications of other shapes. -/
def trySpecBridge (g : MVarId) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| rg_spec_bridge))
    return some (← getGoals)
  catch _ =>
    saved.restore
    return none

/-- Close `m ≤ Comp.spec P` by a hypothesis, or a registered specification (`@[rg_spec]`). -/
def closeBySpec (g : MVarId) : MetaM Bool := do
  let some prog ← g.withContext do
      let t ← whnfR (← instantiateMVars (← g.getType))
      let (``LE.le, #[_, _, lhs, _]) := t.getAppFnArgs | return none
      return some lhs.headBeta
    | return false
  -- A hypothesis first: the specification the user gave for this program.
  for h in ← localSpecs g do
    if let some gs ← applySpecExpr? g h then
      if gs.isEmpty then return true
  for c in ← specsFor prog.getAppFn.constName? do
    if let some gs ← applySpec? g c then
      if gs.isEmpty then return true
  -- A program already rewritten (an interface's method at programs, say): every specification.
  for c in ← labelled `rg_spec do
    if let some gs ← applySpec? g c then
      if gs.isEmpty then return true
  return false

/-- Normalise one iteration of a loop: unfold the given definition, and push what follows into
the iteration, so that each way it continues meets the loop's specification for its own value. -/
def normalizeIteration (g : MVarId) (name : Option Name) : TacticM (List MVarId) := do
  setGoals [g]
  match name with
  | some c =>
    evalTactic (← `(tactic| try simp only [$(mkIdent c):ident, bind_assoc, pure_bind,
      Sum.elim_inl, Sum.elim_inr, RGAlgebra.ite_bind]))
  | none =>
    evalTactic (← `(tactic| try simp only [bind_assoc, pure_bind, Sum.elim_inl, Sum.elim_inr,
      RGAlgebra.ite_bind]))
  getGoals

/-- The definition at the head of the body in a goal `f b >>= k ≤ spec P`. -/
def bodyName? (g : MVarId) : MetaM (Option Name) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  let (``LE.le, #[_, _, lhs, _]) := t.getAppFnArgs | return none
  let (``Bind.bind, #[_, _, _, _, m, _]) := lhs.getAppFnArgs | return none
  return m.headBeta.getAppFn.constName?

/-- Reduce both sides of a goal after a case split. -/
def reduceCases (g : MVarId) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic (← `(tactic| try dsimp only))
  getGoals

/-- The specifications the tactic knows, as members of a family (`RGFamily`): the constant, the
family, and the flag. -/
def familyHeads : List (Name × Name × Bool) :=
  [(``rgt, ``rgtFamily, false), (``rgp, ``rgpFamily, false), (``rgps, ``rgpFamily, true)]

/-- The family member `F.spec s r g q` for a specification `c r g q` the tactic knows. -/
def familyMember₀? (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  let some (_, fam, flag) := familyHeads.find? (·.1 == c) | return none
  let args := e.getAppArgs
  unless args.size ≥ 3 do return none
  let r := args[args.size - 3]!
  let g := args[args.size - 2]!
  let q := args[args.size - 1]!
  let C ← inferType e
  -- `Set (α × α)`, so `α` is the first component.
  let rTy ← whnfR (← instantiateMVars (← inferType r))
  unless rTy.isAppOfArity ``Set 1 do return none
  let pTy ← whnfR rTy.appArg!
  unless pTy.isAppOfArity ``Prod 2 do return none
  let α := pTy.appFn!.appArg!
  let F ← mkAppOptM fam #[some α, some C, none, none, none]
  return some (← mkAppM ``RGFamily.spec #[F, toExpr flag, r, g, q])

/-- The family member for a specification the tactic knows, after unfolding definitions at
the head (`Incs n`, say, an abbreviation for `rgt`). -/
def familyMember? (e : Expr) : MetaM (Option Expr) := do
  let mut e := e
  for _ in [0:8] do
    if let some m ← familyMember₀? e then return some m
    unless e.getAppFn.isConst do return none
    let some e' ← unfoldDefinition? e | return none
    e := e'.headBeta
  return none

/-- Write the specifications the tactic knows as members of their families, in a goal's
specification side: definitionally equal, and what the rules match. -/
def famify (e : Expr) : MetaM Expr :=
  Meta.transform e
    -- A specification family given by name, `Comp.spec (Spec j)`, taken at each result.
    (pre := fun e => do
      unless e.isAppOfArity ``Comp.spec 4 do return .continue
      let Q := e.appArg!
      if Q.isLambda then return .continue
      return .visit (mkApp e.appFn! (← etaExpand Q)))
    (post := fun e => do
      match ← familyMember? e with
      | some e' => return .done e'
      | none => return .continue)

/-- The first family member `F.spec s r g q` in `e`: its family, rely and guarantee. -/
def familyOf? (e : Expr) : Option (Expr × Expr × Expr) :=
  (e.find? (·.isAppOfArity ``RGFamily.spec 10)).map fun m =>
    let a := m.getAppArgs
    (a[5]!, a[7]!, a[8]!)

/-- A lemma about a family, with the family, rely and guarantee given: its arguments start with
the type of states and the algebra, their instances, the family, then a type and the rely and
guarantee. -/
def familyLemma (n : Name) (F r g : Expr) : MetaM Expr := do
  let FTy ← whnf (← inferType F)
  let a := FTy.getAppArgs
  let lem ← mkConstWithFreshMVarLevels n
  let (args, _, _) ← forallMetaTelescopeReducing (← inferType lem) (some 9)
  for (i, v) in [(0, a[1]!), (1, a[0]!), (2, a[2]!), (3, a[3]!), (4, a[4]!), (5, F), (7, r),
      (8, g)] do
    unless ← isDefEq args[i]! v do throwError "rg_vcgen: {n} does not fit the family"
  instantiateMVars (mkAppN lem args)

/-- Close a goal by cases on one of the variables it mentions, each case by `simp`. -/
def closeByCases (g : MVarId) : TacticM (Option (List MVarId)) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  for fv in (collectFVars {} t).fvarIds do
    let ty ← whnfD (← fv.getType)
    let .const n _ := ty.getAppFn | continue
    unless ← isInductive n do continue
    let saved ← saveState
    try
      let subs ← g.cases fv
      let mut ok := true
      for sg in subs do
        setGoals [sg.mvarId]
        evalTactic (← `(tactic| try (simp; done)))
        unless (← getGoals).isEmpty do ok := false
      if ok then return some []
      saved.restore
    catch _ => saved.restore
  return none

/-- Close a condition on flags, `s' = true → s = true`: by assigning one to the other, or by
simplifying. What is left says an iteration that continues may not take a step. -/
def closeFlag (g : MVarId) : TacticM (List MVarId) := do
  let closed ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    let .forallE n a b bi := t | return false
    if b.hasLooseBVars then return false
    unless ← isDefEq a b do return false
    g.assign (.lam n a (.bvar 0) bi)
    return true
  if closed then return []
  setGoals [g]
  evalTactic (← `(tactic| try simp))
  let gs ← getGoals
  -- A flag by cases on a value matched on, `Option.rec false (fun _ => false) v = false` say:
  -- the same cases.
  if let [g'] := gs then
    if let some [] ← closeByCases g' then return []
  return gs


/-- Try `rg_side` on each side condition, returning those left. -/
def trySides (gs : List MVarId) : TacticM (List MVarId) := do
  let goals ← getGoals
  let mut left := []
  for h in gs do
    setGoals [h]
    evalTactic (← `(tactic| try rg_side))
    left := left ++ (← getGoals)
  setGoals goals
  return left

/-- The phases a call may be made from: hypotheses `Stable S T`, and registered lemmas
(`@[rg_phase]`). -/
def phases (g : MVarId) : MetaM (List Expr) := g.withContext do
  let mut cs := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← forallTelescope d.type fun _ t => return (← instantiateMVars t).isAppOf ``Stable then
      cs := cs ++ [d.toExpr]
  for c in ← labelled `rg_phase do
    cs := cs ++ [← mkConstWithFreshMVarLevels c]
  return cs

/-- Close a premise `Stable S T` by a phase whose steps are `T`, every parameter of the phase
fixed by them. -/
def closeByPhase (h : MVarId) : MetaM Bool := h.withContext do
  let ty ← instantiateMVars (← h.getType)
  unless ty.isAppOf ``Stable do return false
  for c in ← phases h do
    let ok ← observing? do
      let (args, _, pty) ← forallMetaTelescope (← inferType c)
      -- The set may be a goal of its own, named by the rule's caller.
      unless ← withAssignableSyntheticOpaque (isDefEq ty pty) do failure
      for a in args do
        unless ← a.mvarId!.isAssigned do failure
      h.assign (mkAppN c args)
    if ok.isSome then return true
  return false

/-- Apply a rule for a call from a phase: one of `rules`, its premise `Stable S T` by a phase
(`closeByPhase`). Returns the rule's other premises. -/
def applyPhase? (g : MVarId) (rules : List Expr) : MetaM (Option (List MVarId)) :=
    g.withContext do
  for rule in rules do
    let r ← observing? do
      let gs ← g.apply rule { newGoals := .nonDependentOnly }
      let mut rest := []
      let mut found := false
      for h in gs do
        if !found && (← closeByPhase h) then found := true else rest := rest ++ [h]
      unless found do failure
      return rest
    if r.isSome then return r
  return none

mutual

/-- Reduce `prog ≤ Comp.spec post` by computing a relational weakest precondition, leaving side
conditions, then the condition that it hold of the identity. -/
partial def vcgenGoal (ctx : Ctx) (g : MVarId) (vcTag : Name := `vc) :
    TacticM (List MVarId) := do
  -- Triples, unfolded to their encoding with a test.
  let mut g := g
  for _ in [0:4] do
    let t ← instantiateMVars (← g.getType)
    unless t.isAppOf ``Comp.RGTriple || t.isAppOf ``Comp.RGPTriple || t.isAppOf ``Comp.STriple ||
        t.isAppOf ``Comp.FTriple || t.isAppOf ``Comp.FTripleS do
      break
    let some t' ← unfoldDefinition? t | break
    g ← g.replaceTargetDefEq t'
  -- The specification side written in the families' terms.
  let t ← instantiateMVars (← g.getType)
  let (``LE.le, #[A, inst, lhs, rhs]) := t.getAppFnArgs | return [g]
  -- A contract is the specification it states, asserting its precondition.
  let rhs ← g.withContext do
    let rhs' ← whnfR rhs
    if rhs'.isAppOf ``Comp.contract then
      return (← unfoldDefinition? rhs').getD rhs
    return rhs
  let rhs ← g.withContext (famify rhs)
  g ← g.replaceTargetDefEq (mkAppN t.getAppFn #[A, inst, lhs, rhs])
  let some (F, r, rel) := familyOf? rhs | return [g]
  -- The rule by the goal's shape, as written: trying one that does not fit would unify the
  -- program with `seqL`, unfolding both a long way.
  let rules :=
    if lhs.isAppOf ``Comp.seqL then [``RGFamily.triple_of_le_wp]
    else if rhs.isAppOf ``Comp.seqL then [``RGFamily.le_assert_spec_of_le_wp]
    else [``RGFamily.le_spec_of_le_wp', ``RGFamily.le_spec_of_le_wp]
  for rule in rules do
    let some gs ← observing? (do
        let lem ← g.withContext (familyLemma rule F r rel)
        g.apply lem { newGoals := .nonDependentOnly }) | continue
    let [hwp, hvc] := gs | return gs
    hvc.setTag vcTag
    return (← wpCore ctx hwp) ++ [hvc]
  return [g]

/-- Compute a relational weakest precondition backwards through the program in `g`, returning
what is left. Each step first weakens the precondition to a fresh one, so that rules always
match, and then closes the inclusion if it is trivial, or leaves it. -/
partial def wpCore (ctx : Ctx) (g : MVarId) : TacticM (List MVarId) := do
  let some prog ← program? g | return [g]
  match ← tryApply g ``RGFamily.le_wp_of_subset with
  | some [hs, hp, h] =>
    let rest ← ruleCore ctx h prog
    return rest ++ (← tagAll (← closeFlag hs) `progress) ++ (← tagAll (← closeRfl hp) `pre)
  | _ => ruleCore ctx g prog

/-- One rule, for the head of the program. -/
partial def ruleCore (ctx : Ctx) (g : MVarId) (prog : Expr) : TacticM (List MVarId) := do
  let head := prog.getAppFn.constName?
  let sides (gs : List MVarId) : TacticM (List MVarId) := do
    let gs := (← gs.mapM fun g => (closeRfl g : MetaM _)).flatten
    -- Name what is left: a rely to admit, or a guarantee to keep.
    for g in gs do
      let t ← g.getTag
      let last := match t.eraseMacroScopes with | .str _ s => s | _ => ""
      g.setTag (if last.startsWith "hr" then `rely else `guar)
    return gs
  -- A step: kept to the guarantee from every state if that is shown here, otherwise from the
  -- states the precondition allows, the condition joining the precondition (Jones's rule).
  let step (rule guarded : Name) : TacticM (List MVarId) := do
    let saved ← saveState
    let some gs ← tryApply g rule | return [g]
    let gs ← sides gs
    let goals ← getGoals
    let mut left := []
    for h in gs do
      setGoals [h]
      evalTactic (← `(tactic| try rg_side))
      left := left ++ (← getGoals)
    setGoals goals
    if left.isEmpty then return []
    let unconditional ← saveState
    saved.restore
    match ← tryApply g guarded with
    | some gs => sides gs
    | none =>
      unconditional.restore
      return left
  -- A command that is a padded step or idling is that primitive.
  let head ← match head, prog.getAppArgs.back? with
    | some ``Comp.cmd, some c =>
      match c.getAppFn.constName? with
      | some ``RGAlgebra.pstep => pure (some ``Comp.pstep)
      | some ``RGAlgebra.idle => pure (some ``Comp.idle)
      | _ => pure head
    | _, _ => pure head
  -- A program a hypothesis specifies, an unknown part of the program say: use the hypothesis.
  for h in ← localSpecs g do
    -- In the goal's context: a variable a `match` introduced may be the program's argument.
    let r ← g.withContext <| observing? do
      let some [h', hP] ← tryApply g ``Comp.le_wp_of_le_spec | failure
      let some gs ← applySpecExpr? h' h | failure
      for g' in gs do
        if (← g'.isAssigned) then continue
        if ← isProp (← g'.getType) then failure
      return hP
    if let some hP := r then return ← wpCore ctx hP
    -- With premises of its own left (`c ∈ K`, say): they are asserted before its specification.
    let r ← g.withContext <| observing? do
      let some [hi, hP] ← tryApply g ``Comp.le_wp_of_imp_le_spec | failure
      let (hφ, hi) ← hi.intro1
      hi.withContext do
        let some gs ← applySpecExpr? hi h | failure
        let props ← gs.filterM fun g' => do
          return !(← g'.isAssigned) && (← isProp (← g'.getType))
        if props.isEmpty then failure
        let tys ← props.mapM fun p => do instantiateMVars (← p.getType)
        if tys.any (·.hasExprMVar) then failure
        -- The premises as one conjunction, each its projection.
        let φ ← tys.dropLast.foldrM (fun t acc => mkAppM ``And #[t, acc]) tys.getLast!
        unless ← isDefEq (← hφ.getType) φ do failure
        let mut cur := mkFVar hφ
        for (p, i) in props.zipIdx do
          if i + 1 == props.length then p.assign cur
          else
            p.assign (← mkAppM ``And.left #[cur])
            cur ← mkAppM ``And.right #[cur]
        return hP
    if let some hP := r then return ← wpCore ctx hP
  -- A `match`: the precondition is the same case analysis; split and continue. A discriminant
  -- that is not a variable is generalised to one, after the precondition is fixed.
  if let some app ← g.withContext (matchMatcherApp? prog) then
    let x? := (app.discrs.find? (·.isFVar)).orElse fun _ =>
      if app.discrs.size == 1 then app.discrs[0]? else none
    if let some x := x? then
      if let some p ← precondition? g then
        if p.isMVar then
          let ok ← g.withContext do
            let some pre ← casesPre x (← inferType p) | return false
            unless ← isDefEq p pre do return false
            -- The flag likewise.
            if let some s ← flag? g then
              if s.isMVar then
                let some sPre ← casesPre x (mkConst ``Bool) | return false
                return ← isDefEq s sPre
            return true
          if ok then
            let (xv, g) ← if x.isFVar then pure (x.fvarId!, g) else do
              let g ← setProgram g prog
              let (fvs, g) ← g.generalize #[{ expr := x, xName? := `x }]
              pure (fvs[0]!, g)
            let subgoals ← g.cases xv
            let mut out := []
            for sg in subgoals do
              for g' in ← reduceCases sg.mvarId do
                out := out ++ (← wpCore ctx g')
            return out
    return [g]
  match head with
  | some ``Sum.elim =>
    match ← tryApply g ``RGFamily.le_wp_sumElim with
    | some [h₁, h₂] =>
      let (_, h₁) ← h₁.intro1
      let (_, h₂) ← h₂.intro1
      return (← wpCore ctx h₁) ++ (← wpCore ctx h₂)
    | some gs => return gs
    | none => return [g]
  | some ``Bind.bind =>
    match ← tryApply g ``Comp.le_wp_bind with
    | some [hk, hm] =>
      let (_, hk) ← hk.intro1
      let r₁ ← wpCore ctx hk
      let r₂ ← wpCore ctx hm
      return r₁ ++ r₂
    | some gs => return gs
    | none => return [g]
  | some ``ite =>
    match ← tryApply g ``RGFamily.le_wp_ite with
    | some [h₁, h₂] => return (← wpCore ctx h₁) ++ (← wpCore ctx h₂)
    | some gs => return gs
    | none => return [g]
  | some ``dite =>
    match ← tryApply g ``RGFamily.le_wp_dite with
    | some [h₁, h₂] =>
      let (_, h₁) ← h₁.intro1P
      let (_, h₂) ← h₂.intro1P
      return (← wpCore ctx h₁) ++ (← wpCore ctx h₂)
    | some gs => return gs
    | none => return [g]
  -- Statements of contracts, and nondeterministic choice (`RGAlgebra.Contracts`).
  | some ``Comp.assertion =>
    return (← tryApply g ``RGFamily.le_wp_assertion).getD [g]
  | some ``Comp.assume =>
    return (← tryApply g ``RGFamily.le_wp_assume).getD [g]
  | some ``Comp.choice =>
    match ← tryApply g ``RGFamily.le_wp_choice with
    | some [h₁, h₂] => return (← wpCore ctx h₁) ++ (← wpCore ctx h₂)
    | some gs => return gs
    | none => return [g]
  | some ``Comp.nondet =>
    match ← tryApply g ``RGFamily.le_wp_nondet with
    | some [h] =>
      let (_, h) ← h.intro1P
      return ← wpCore ctx h
    | some gs => return gs
    | none => return [g]
  | some ``Pure.pure =>
    -- The postcondition at the result.
    match ← tryApply g ``Comp.le_wp_pure with
    | some [h] =>
      if (← observing? (h.apply (← mkConstWithFreshMVarLevels ``le_refl))).isSome then
        return []
      return [h]
    | some gs => return gs
    | none => return [g]
  | some ``Comp.pstep => step ``RGFamily.le_wp_pstep ``RGFamily.le_wp_pstep_guarded
  | some ``Comp.idle =>
    match ← tryApply g ``RGFamily.le_wp_idle with
    | some gs => sides gs
    | none => return [g]
  | some ``Comp.atomic => step ``RGFamily.le_wp_atomic ``RGFamily.le_wp_atomic_guarded
  | some ``Comp.atomicRel => step ``RGFamily.le_wp_atomicRel ``RGFamily.le_wp_atomicRel_guarded
  | some ``Comp.atomicRelAssert =>
    step ``RGFamily.le_wp_atomicRelAssert ``RGFamily.le_wp_atomicRelAssert_guarded
  | some ``Comp.read =>
    return (← tryApply g ``RGFamily.le_wp_read).getD [g]
  | some ``Comp.spec =>
    -- A leaf `rgt r' g'`, or of the context's family. Where its rely and guarantee are not
    -- shown to fit the context's from every state, from a phase they keep.
    for rule in [``RGFamily.le_wp_spec_rgt_rg, ``RGFamily.le_wp_spec_rg] do
      let saved ← saveState
      let some gs ← tryApply g rule | continue
      let left ← trySides (← sides gs)
      if left.isEmpty then return []
      let unconditional ← saveState
      saved.restore
      let rules ← [``RGFamily.le_wp_spec_rgp_phase, ``RGFamily.le_wp_spec_rgt_rgp_phase,
        ``RGFamily.le_wp_spec_rgt_phase].mapM (mkConstWithFreshMVarLevels ·)
      if let some gs ← applyPhase? g rules then return ← trySides (← sides gs)
      unconditional.restore
      return left
    return [g]
  | some ``Comp.seqL =>
    -- A specification leaf asserting a predicate first, as a loop with a state variant has, or
    -- a contract. Where its rely and guarantee cannot be shown to fit the context's, the fit
    -- joins the asserted predicate (`le_wp_assert_spec_rgt_rg_guarded`).
    let saved ← saveState
    if let some gs ← tryApply g ``RGFamily.le_wp_assert_spec_rgt_rg then
      let left ← trySides (← sides gs)
      if left.isEmpty then return []
      let unconditional ← saveState
      saved.restore
      if let some gs ← tryApply g ``RGFamily.le_wp_assert_spec_rgt_rg_guarded then
        return ← sides gs
      unconditional.restore
      return left
    if let some gs ← tryApply g ``RGFamily.le_wp_assert_spec_rg then return ← sides gs
    return [g]
  | some ``Comp.par =>
    -- The threads by their registered specifications, total or of the context's family; then
    -- the rely and guarantee conditions.
    for rule in [``RGFamily.le_wp_par, ``RGFamily.le_wp_par_fam] do
      let saved ← saveState
      if let some (h₁ :: h₂ :: rest) ← tryApply g rule then
        if (← closeBySpec h₁) && (← closeBySpec h₂) then return ← sides rest
      saved.restore
    -- A thread whose specification steps: so does the composition, and the flag is cleared.
    for (b₁, b₂) in [(true, false), (false, true), (true, true)] do
      let saved ← saveState
      if let some (hst :: h₁ :: h₂ :: rest) ← tryApply g ``RGFamily.le_wp_par_step then
        let ok ← hst.withContext do
          let t ← instantiateMVars (← hst.getType)
          let some (_, lhs, _) := t.eq? | return false
          let lhs ← whnfR lhs
          unless lhs.getAppNumArgs == 2 do return false
          return (← isDefEq (lhs.getArg! 0) (toExpr b₁)) && (← isDefEq (lhs.getArg! 1) (toExpr b₂))
        if ok then
          hst.assign (← mkEqRefl (mkConst ``Bool.true))
          if (← closeBySpec h₁) && (← closeBySpec h₂) then return ← sides rest
      saved.restore
    match ← tryApply g ``RGFamily.le_wp_par with
    | some (h₁ :: h₂ :: rest) =>
      let t₁ ← if ← closeBySpec h₁ then pure [] else pure [h₁]
      let t₂ ← if ← closeBySpec h₂ then pure [] else pure [h₂]
      return t₁ ++ t₂ ++ (← sides rest)
    | some gs => return gs
    | none => return [g]
  | some ``ForIn.forIn =>
    -- A `for` loop over another collection: over a list, by rewriting (`rg_unfold`).
    let collTy ← g.withContext do
      let some coll := prog.getAppArgs[1]? | return none
      return some (← whnfR coll)
    if collTy.any (·.isConstOf ``Lean.Loop) then
      -- Lean's own loop, from code written for any monad: by the loop of programs.
      if let some g' ← leanLoopToGreatest? g prog then
        if let some prog' ← program? g' then return ← ruleCore ctx g' prog'
      return ← loopForInRule ctx g
    unless collTy.any (·.isAppOfArity ``List 1) do
      if let some g' ← unfoldRun? g prog then
        if let some prog' ← program? g' then return ← ruleCore ctx g' prog'
      return [g]
    -- A `for` loop over a list, with the next specification given to the tactic.
    let some inv ← ctx.next | return [g]
    let some gs ← observing? (g.apply (← mkConstWithFreshMVarLevels ``Comp.le_wp_forIn)
      { newGoals := .all }) | return [g]
    let mut spec? := none
    let mut rest := []
    for g' in gs do
      if (← g'.getTag).getString! == "S" then spec? := some g' else rest := rest ++ [g']
    let some specVar := spec? | return gs
    let value ← specVar.withContext do
      let v ← Term.elabTermEnsuringType inv (← specVar.getType)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    specVar.assign value
    let left ← rest.filterM fun g' => return !(← g'.isAssigned)
    let [hstep, hnil, h] := left | return left
    -- Each iteration, at every split of the list, followed by the rest of the loop.
    -- Named apart from the user's variables.
    let names ← hstep.withContext do
      let lctx ← getLCtx
      return [`pre, `a, `suf, `b, `hsplit].map lctx.getUnusedName
    let (_, hstep) ← hstep.introN 5 names
    let steps ← normalizeIteration hstep none
    let r₁ := (← steps.mapM (vcgenGoal ctx · `step)).flatten
    -- Finishing.
    let (_, hnil) ← hnil.intro1P
    let r₂ ← vcgenGoal ctx hnil `done
    return r₁ ++ r₂ ++ (← wpCore ctx h)
  | some ``Comp.loopInv =>
    -- The variant is left; each iteration followed by the rest of the loop meets the loop's
    -- specification, split on the loop value if the body matches on it; and the specification
    -- is a leaf.
    match ← tryApply g ``Comp.le_wp_loopInv with
    | some [hdec, hbody, h] =>
      let (b, hbody) ← hbody.intro1P
      let name ← bodyName? hbody
      let bodies ← splitOnValue hbody b
      let bodies ← match name with
        | some c => pure (← bodies.mapM (normalizeIteration · (some c))).flatten
        | none => pure bodies
      let rs ← bodies.mapM (vcgenGoal ctx · `step)
      hdec.setTag `variant
      return [hdec] ++ rs.flatten ++ (← wpCore ctx h)
    | some gs => return gs
    | none => return [g]
  | some c =>
    -- A program in a monad over `Comp`: take it down to `Comp`.
    let lifted := transformerRuns.contains c || c == ``MonadLift.monadLift || c == ``Functor.map
    -- Lean's own loop under transformers: by the greatest loop, carrying what they add.
    if let some g' ← leanLoopToGreatest? g prog then
      if let some prog' ← program? g' then return ← ruleCore ctx g' prog'
    if lifted then
      if let some g' ← pushRunIntoBranches? g prog then
        if let some prog' ← program? g' then return ← ruleCore ctx g' prog'
      if let some g' ← unfoldRun? g prog then
        if let some prog' ← program? g' then return ← ruleCore ctx g' prog'
    -- A named program with a registered specification: use the specification.
    for spec in ← specsFor (some c) do
      let r ← observing? do
        let some [h, hP] ← tryApply g ``Comp.le_wp_of_le_spec | failure
        let some gs ← applySpec? h spec | failure
        -- Parameters the program does not fix, a rely say, are fixed by the leaf's rule.
        for g' in gs do
          if (← g'.isAssigned) then continue
          if ← isProp (← g'.getType) then failure
        return hP
      if let some hP := r then return ← wpCore ctx hP
    -- A specification of another shape, by a bridge a library gives (`rg_spec_bridge`).
    if let some gs ← trySpecBridge g then return ← sides gs
    -- A rewrite by `rg_unfold`: an interface's instance at programs, say.
    unless lifted do
      if let some g' ← unfoldRun? g prog then
        if let some prog' ← program? g' then return ← ruleCore ctx g' prog'
    -- Otherwise a definition of the user's: unfold it.
    if let some prog' ← g.withContext (unfoldProgram? prog) then
      if prog'.getAppFn.constName? != some c then
        return ← wpCore ctx (← setProgram g prog')
    return [g]
  | none => return [g]

/-- A `while` or `repeat` loop, with its specification and variant given to the tactic as a pair
`(S, v)`: the variant is left, and each iteration followed by the rest of the loop is
normalised and reduced. -/
partial def loopForInRule (ctx : Ctx) (g : MVarId) : TacticM (List MVarId) := do
  let some inv ← ctx.next | return [g]
  if let some r ← loopForInWith ctx g inv false then return r
  if let some r ← loopForInWith ctx g inv true then return r
  if let some r ← loopForInGhost ctx g inv then return r
  if let some r ← loopForInPartial ctx g inv then return r
  return [g]

/-- The `while` rule with a bound kept as ghost state, given as `(S, ⟨J⟩)` (`Comp.GhostBound`):
each iteration from a state at bound `k`, followed by the rest of the loop from a state at a
smaller bound, is reduced, and the loop is entered from a state at some bound. `none` if the
given pair does not fit. -/
partial def loopForInGhost (ctx : Ctx) (g : MVarId) (inv : Term) :
    TacticM (Option (List MVarId)) := do
  let saved ← saveState
  let some gs ← observing? (g.apply (← mkConstWithFreshMVarLevels ``Comp.le_wp_loopForIn_bound)
    { newGoals := .all }) | return none
  let mut sVar? := none
  let mut jVar? := none
  let mut rest := []
  for g' in gs do
    match (← g'.getTag).getString! with
    | "S" => sVar? := some g'
    | "J" => jVar? := some g'
    | _ => rest := rest ++ [g']
  let (some sVar, some jVar) := (sVar?, jVar?) | saved.restore; return none
  let .forallE _ _ (.forallE _ γ (.app (.const ``Set _) α) _) _ ← instantiateMVars (← jVar.getType)
    | saved.restore; return none
  let ty ← mkAppM ``Prod #[← sVar.getType, ← mkAppM ``Comp.GhostBound #[γ, α]]
  let value? ← observing? <| sVar.withContext <| Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType inv ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let some value := value? | saved.restore; return none
  let (sVal, jVal) ← if value.isAppOfArity ``Prod.mk 4 then
      pure (value.appFn!.appArg!, value.appArg!)
    else pure (← mkAppM ``Prod.fst #[value], ← mkAppM ``Prod.snd #[value])
  sVar.assign sVal
  jVar.assign <| ← if jVal.isAppOfArity ``Comp.GhostBound.mk 3 then pure jVal.appArg!
    else mkAppM ``Comp.GhostBound.inv #[jVal]
  let left ← rest.filterM fun g' => return !(← g'.isAssigned)
  -- Each iteration, at bound `k`, followed by the rest of the loop at a smaller bound.
  let [hstep, h] := left | return some left
  let names ← hstep.withContext do
    let lctx ← getLCtx
    return [`k, `b].map lctx.getUnusedName
  let (_, hstep) ← hstep.introN 2 names
  let steps ← normalizeIteration hstep none
  let r ← steps.mapM (vcgenGoal ctx · `step)
  return some (r.flatten ++ (← wpCore ctx h))

/-- The `while` rule for a loop that need not exit, with a family of partial specifications of
the rest of the loop given alone, without a variant: each iteration is reduced with the flag
asked for where it continues. `none` if the specification does not fit. -/
partial def loopForInPartial (ctx : Ctx) (g : MVarId) (inv : Term) :
    TacticM (Option (List MVarId)) := do
  let saved ← saveState
  let some gs ← observing? (g.apply
    (← mkConstWithFreshMVarLevels ``RGFamily.le_wp_while_partial) { newGoals := .all })
    | return none
  let mut sVar? := none
  let mut hS? := none
  let mut rest := []
  for g' in gs do
    match (← g'.getTag).getString! with
    | "S" => sVar? := some g'
    | "hS" => hS? := some g'
    | _ => rest := rest ++ [g']
  let (some sVar, some hS) := (sVar?, hS?) | saved.restore; return none
  let value? ← observing? <| sVar.withContext <| Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType inv (← sVar.getType)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let some value := value? | saved.restore; return none
  sVar.assign value
  -- The relations, read off the specification.
  if (← observing? hS.refl).isNone then saved.restore; return none
  let left ← rest.filterM fun g' => return !(← g'.isAssigned)
  let [hstep, h] := left | return some left
  let name ← hstep.withContext do return (← getLCtx).getUnusedName `b
  let (_, hstep) ← hstep.intro name
  let steps ← normalizeIteration hstep none
  let r ← steps.mapM (vcgenGoal ctx · `step)
  return some (r.flatten ++ (← wpCore ctx h))

/-- The `while` rule with the variant on the accumulator, or (`state`) on the shared state, given
as `⟨v⟩`. `none` if the given pair does not fit. -/
partial def loopForInWith (ctx : Ctx) (g : MVarId) (inv : Term) (state : Bool) :
    TacticM (Option (List MVarId)) := do
  let saved ← saveState
  let rule := if state then ``Comp.le_wp_loopForIn_state else ``Comp.le_wp_loopForIn
  let some gs ← observing? (g.apply (← mkConstWithFreshMVarLevels rule)
    { newGoals := .all }) | return none
  let mut sVar? := none
  let mut vVar? := none
  let mut rest := []
  for g' in gs do
    match (← g'.getTag).getString! with
    | "S" => sVar? := some g'
    | "v" => vVar? := some g'
    | _ => rest := rest ++ [g']
  let (some sVar, some vVar) := (sVar?, vVar?) | saved.restore; return none
  let vTy ← instantiateMVars (← vVar.getType)
  let vTy' ← if state then do
      let .forallE _ σ _ _ := vTy | throwError "rg_vcgen: unexpected variant type{indentExpr vTy}"
      mkAppM ``Comp.StateVariant #[σ]
    else pure vTy
  let ty ← mkAppM ``Prod #[← sVar.getType, vTy']
  let value? ← observing? <| sVar.withContext <| Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType inv ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let some value := value? | saved.restore; return none
  -- A pair written out is taken apart; otherwise by projections.
  let (sVal, vVal) ← if value.isAppOfArity ``Prod.mk 4 then
      pure (value.appFn!.appArg!, value.appArg!)
    else pure (← mkAppM ``Prod.fst #[value], ← mkAppM ``Prod.snd #[value])
  sVar.assign sVal
  if state then
    vVar.assign <| ← if vVal.isAppOfArity ``Comp.StateVariant.mk 2 then pure vVal.appArg!
      else mkAppM ``Comp.StateVariant.v #[vVal]
  else vVar.assign vVal
  let left ← rest.filterM fun g' => return !(← g'.isAssigned)
  if state then
    -- Each iteration, from below `k + 1`, followed by the rest of the loop from below `k`.
    let [hstep, h] := left | return some left
    let names ← hstep.withContext do
      let lctx ← getLCtx
      return [`k, `b].map lctx.getUnusedName
    let (_, hstep) ← hstep.introN 2 names
    let steps ← normalizeIteration hstep none
    let r ← steps.mapM (vcgenGoal ctx · `step)
    return some (r.flatten ++ (← wpCore ctx h))
  let [hdec, hstep, h] := left | return some left
  hdec.setTag `variant
  let name ← hstep.withContext do return (← getLCtx).getUnusedName `b
  let (b, hstep) ← hstep.intro name
  -- A loop under `ExceptT` or `OptionT` carries the value or the exit: a case for each.
  let carries ← hstep.withContext do
    return ((← instantiateMVars (← hstep.getType)).find? fun e =>
      e.isAppOf ``GreatestLoop.exceptTBody || e.isAppOf ``GreatestLoop.optionTBody).isSome
  let hsteps ← if carries then
      pure ((← hstep.cases b).toList.map (·.mvarId))
    else pure [hstep]
  let steps := (← hsteps.mapM (normalizeIteration · none)).flatten
  let r ← steps.mapM (vcgenGoal ctx · `step)
  return some ([hdec] ++ r.flatten ++ (← wpCore ctx h))

end

end RGVCGen

/-- Compute a relational weakest precondition backwards through the program in a goal
`rgt r g pre ≤ Comp.wp prog post` (or of another family, `rgp`), leaving side conditions and
anything unrecognised. -/
elab "rg_wp" : tactic => do
  let ctx : RGVCGen.Ctx := ⟨← IO.mkRef []⟩
  let g ← getMainGoal
  -- The precondition and postcondition written in the families' terms.
  let g ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    let (``LE.le, #[A, inst, lhs, rhs]) := t.getAppFnArgs | return g
    let (``Comp.wp, #[a₀, a₁, a₂, prog, post]) := rhs.getAppFnArgs | return g
    let rhs' := mkAppN rhs.getAppFn #[a₀, a₁, a₂, prog, ← RGVCGen.famify post]
    g.replaceTargetDefEq (mkAppN t.getAppFn #[A, inst, ← RGVCGen.famify lhs, rhs'])
  let gs ← RGVCGen.wpCore ctx g
  replaceMainGoal gs

/-- Close a variant condition of a loop, `∀ b b', ¬ v b' < v b → (f b).ret (k b') = (f b).div`:
each iteration continues only with a smaller value. Goes through binds, splits conditionals and
matches, and at each `pure` shows the value differs, by injectivity of the constructors and
arithmetic. -/
macro "rg_variant" : tactic => do
  -- The simp set by its own name, not a hygienic one.
  let unfold := Lean.mkIdent `rg_unfold
  `(tactic| (
  intro _ _ hv
  repeat (first
    -- A program in a monad over `Comp`, as under `StateT`: take it down, keeping what is read.
    | simp only [$unfold:ident, pure_bind, bind_assoc, RGAlgebra.ite_bind,
          Option.elimM, Option.elim,
        getThe, modifyThe, modifyGetThe, MonadStateOf.get, MonadStateOf.set, MonadStateOf.modifyGet]
    | (apply RGAlgebra.Comp.bind_ret_eq_div; intro _)
    | split
    | (apply RGAlgebra.Comp.pure_ret_of_ne; intro e; cases e <;>
       first
        | omega
        | (simp only [measure, InvImage, Nat.lt_wfRel, WellFoundedRelation.rel] at hv; omega)
        | simp_all)
    | dsimp only)))

/-- Close a condition `rg_vcgen` leaves about relations: unfold membership of compositions, unions,
the diagonal, inclusions and pairs, with the given definitions (the user's relies and
guarantees, say), then search (`aesop`), updates of functions evaluated. For
`rg_vcgen with rg_auto [defs]`. -/
syntax "rg_auto" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| rg_auto) => `(tactic| rg_auto [])
  | `(tactic| rg_auto [$ts,*]) => do
    let base : Array (TSyntax `term) := #[← `(Set.subset_def), ← `(Set.mem_union),
      ← `(Set.mem_inter_iff), ← `(Set.mem_diagonal_iff), ← `(SetRel.mem_comp),
      ← `(Set.mem_ofPred_eq), ← `(Prod.mk.injEq), ← `(Prod.forall)]
    let ls ← (base ++ ts.getElems).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    `(tactic| (
      try simp only [$ls,*] at *
      aesop (add norm simp Function.update_apply)))

/-- Reduce `prog ≤ Comp.spec fun b => rgt r g (q b)`, or a triple `RGTriple r g p prog q`, or
their partial versions with `rgp` and `RGPTriple`, to inclusions of relations: compute a
relational weakest precondition, and ask that it hold of the identity (on `p`, for a triple).
The specifications of loops are given in order, `rg_vcgen [S₁, S₂]`. The verification
conditions are left with the relational residuals unfolded; `rg_vcgen with tac` then closes
those `tac` closes. -/
syntax (name := rgVcgen) "rg_vcgen" (" [" term,* "]")? (" with " tacticSeq)? : tactic

@[tactic rgVcgen] def evalRgVcgen : Tactic := fun stx => do
  let opt := stx[1]
  let invs : List Term :=
    if opt.getNumArgs == 3 then (opt[1].getSepArgs.map (⟨·⟩)).toList else []
  let ctx : RGVCGen.Ctx := ⟨← IO.mkRef invs⟩
  let rest := (← getGoals).drop 1
  -- Without the metadata a `have` before it leaves on the goal.
  let g ← getMainGoal
  let g ← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).consumeMData
  let t ← instantiateMVars (← g.getType)
  let gs ← RGVCGen.vcgenGoal ctx g
  -- No rule applied: say so, rather than leave the goal as it was.
  if gs == [g] && !(← g.isAssigned) && (← instantiateMVars (← g.getType)) == t then
    throwError "rg_vcgen: no rule applies to{indentExpr t}\nIt reduces `prog ≤ Comp.spec …` \
      and triples `Comp.RGTriple r g p prog q`, and their partial versions."
  -- A program left unreduced has an unknown precondition, which the conditions mention.
  for g in gs do
    if ← g.isAssigned then continue
    if let some prog ← RGVCGen.program? g then
      -- Under a transformer's `run`, a program unfolded past its operations (by `unfold`, say)
      -- has the transformer's own `bind` inlined, which no `run` lemma matches.
      let hint := if prog.getAppFn.constName?.any RGVCGen.transformerRuns.contains then
          m!"\nThe program under the `run` has its monad's operations unfolded, so no `run` \
            lemma applies: do not `unfold` it, `rg_vcgen` unfolds your definitions itself."
        else m!""
      throwError "rg_vcgen: no rule reduces{indentExpr prog}{hint}\nGive it a specification \
        (`@[rg_spec]`), or reduce the goal by hand: `refine Comp.le_spec_of_le_wp_rgt ?_ ?_`, \
        then `rg_wp`."
  let mut out := #[]
  for g in gs do
    if ← g.isAssigned then continue
    setGoals [g]
    let tag ← g.getTag
    if tag == `guar || tag == `rely then
      evalTactic (← `(tactic| try rg_side))
    else if tag == `variant then
      evalTactic (← `(tactic| try (rg_variant; done)))
    else
      evalTactic (← `(tactic| try simp only [relResid_comp, relResid_diagonal, mem_relResid,
        Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, implies_true, forall_const, true_and,
        and_true, Set.mem_univ, Bool.false_eq_true, false_implies, Set.ofPred_true,
        Set.mem_ite_univ_left, Set.mem_ite_univ_right, Set.mem_ite_empty_left,
        Set.mem_ite_empty_right, mem_ite_iff, mem_dite_iff, forall_except_iff,
        imp_self, Set.union_univ, Set.univ_union,
        relRTC_univ, Set.univ_inter,
        Set.inter_univ, Set.mem_inter_iff, Set.mem_iInter, rg_vc]))
    out := out ++ (← getGoals)
  -- The closing tactic, on each condition left.
  if stx[2].getNumArgs == 2 then
    let tac : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨stx[2][1]⟩
    let mut closed := #[]
    for g in out do
      setGoals [g]
      evalTactic (← `(tactic| try (($tac); done)))
      closed := closed ++ (← getGoals)
    out := closed
  -- Values nothing constrained, such as the flag of a branch that owes no step: any will do.
  for m in ← getMVars (← instantiateMVars (mkMVar g)) do
    if out.contains m || (← m.isAssigned) then continue
    unless (← m.getKind).isNatural do continue
    let ty ← instantiateMVars (← m.getType)
    if ← isProp ty then continue
    if let some inst ← synthInstance? (← mkAppM ``Inhabited #[ty]) then
      m.assign (← mkAppOptM ``Inhabited.default #[ty, inst])
  setGoals (out.toList ++ rest)

end RGAlgebra
