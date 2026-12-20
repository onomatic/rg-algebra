import RGAlgebra

/-!
# `rg_vcgen` on a small program

Two padded increments under a rely that allows only stuttering, against a relational
specification. The guarantees are trivial, so the tactic leaves one verification condition.
Then a `match` on a value read: the precondition is a case analysis on it. Then a one-state
triple (`Comp.RGTriple`), whose precondition is a test, programs in `StateT`, `ExceptT` and
`OptionT` over `Comp`, loops over ranges and arrays, Lean's `while` with variants on the accumulator
and on the shared state, and with a bound kept as ghost state, `break` and early `return`, and
`while` under `StateT`, `ReaderT`, `ExceptT` and `OptionT`, with the conditions closed by
`rg_vcgen with`. Larger uses are the loops of `Sieve.remAll_le` and `FindP.search_le`, and the
parallel compositions of `Sieve.sieve_impl` and `FindP.findP_le`.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra
open scoped SetRel

section Counter

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

def inc : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

example : (do Comp.pstep inc; Comp.pstep inc : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + 2} := by
  rg_vcgen with grind [inc]

/-- Read whether the counter is set, then match on what was read. -/
example : (do
      let o ← Comp.read (fun s : ℕ => if s = 0 then none else some s)
      match o with
      | none => Comp.pstep inc
      | some _ => pure () : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | 1 ≤ x.2} := by
  rg_vcgen
  intro s
  split
  · -- Unset: the increment sets it.
    rename_i h
    simp only [mem_relResid]
    intro y hy
    rel_grind [inc]
  · -- Already set.
    rename_i h
    change 1 ≤ s
    omega

/-- A one-state triple, its precondition a test: from 3, two increments reach 5. -/
example : Comp.RGTriple (C := C) (Set.diagonal ℕ) Set.univ {s | s = 3}
    (do Comp.pstep inc; Comp.pstep inc) fun _ => {s | s = 5} := by
  rg_vcgen
  intro s hs y hy z hz
  simp only [inc, Set.mem_ofPred_eq] at hy hz
  omega

/-- A local counter in `StateT`, bumped around a shared step. -/
def bumped : StateT ℕ (Comp C) Unit := do
  modify (· + 1)
  (Comp.pstep inc : Comp C Unit)
  modify (· + 1)

/-- The local state is an argument and a component of the result: it is computed, and only the
shared step is left. -/
example : (bumped.run 0 : Comp C (Unit × ℕ)) ≤
    Comp.spec fun r => atspec {x | x.2 = x.1 + 1 ∧ r.2 = 2} := by
  rg_vcgen
  intro s y h
  exact h

/-- An early exit in `ExceptT`. -/
def guarded (b : Bool) : ExceptT String (Comp C) Unit := do
  if b then throw "stop"
  (Comp.pstep inc : Comp C Unit)

/-- An exception is a result, matched on by each bind: the step is only taken without one. -/
example (b : Bool) : ((guarded b).run : Comp C (Except String Unit)) ≤
    Comp.spec fun e => atspec {x | e matches .ok _ → x.2 = x.1 + 1} := by
  rg_vcgen
  intro s _ y h
  exact h

/-- A failure in `OptionT`: it short-circuits, returning `none`, rather than aborting. -/
def decOrFail : OptionT (Comp C) ℕ := do
  let n ← (Comp.read id : Comp C ℕ)
  if n = 0 then failure
  (Comp.pstep {x : ℕ × ℕ | x.2 = x.1 - 1} : Comp C Unit)
  pure (n - 1)

/-- Failing leaves the counter at zero; succeeding returns the decremented counter. The program
is given to `rg_vcgen` as it is: it unfolds the definition under the `run` itself. -/
example : (decOrFail.run : Comp C (Option ℕ)) ≤
    Comp.spec fun r => atspec
      {x | (r = none → x.1 = 0 ∧ x.2 = 0) ∧ (∀ k, r = some k → x.1 = k + 1 ∧ x.2 = k)} := by
  rg_vcgen with grind

/-- Unfolding it by hand first inlines `OptionT`'s `bind`, leaving a program of `Comp` that
binds on the option: the tactic takes that too, the lifts by their `run` lemma. -/
example : (decOrFail.run : Comp C (Option ℕ)) ≤
    Comp.spec fun r => atspec
      {x | (r = none → x.1 = 0 ∧ x.2 = 0) ∧ (∀ k, r = some k → x.1 = k + 1 ∧ x.2 = k)} := by
  unfold decOrFail
  rg_vcgen with grind

/-- `k` increments, under no interference. -/
noncomputable abbrev Incs (k : ℕ) : C := atspec {x | x.2 = x.1 + k}

/-! Loops over ranges and arrays are loops over lists; the conditions closed by `grind`. -/

example (n : ℕ) : (do for _ in [0:n] do Comp.pstep inc : Comp C Unit) ≤
    Comp.spec fun _ => Incs n := by
  rg_vcgen [fun suf _ _ => Incs suf.length] with grind [inc]

example (n : ℕ) : (do for _ in 0...<n do Comp.pstep inc : Comp C Unit) ≤
    Comp.spec fun _ => Incs n := by
  rg_vcgen [fun suf _ _ => Incs suf.length] with grind [inc, Nat.length_toList_rco]

example (a : Array ℕ) : (do for _ in a do Comp.pstep inc : Comp C Unit) ≤
    Comp.spec fun _ => Incs a.size := by
  rg_vcgen [fun suf _ _ => Incs suf.length] with grind [inc]

/-! Lean's own `while`, with `break`, and an early `return` from a `for` loop. A `while` loop
takes its specification and a variant on its accumulator; the variant is proved by `rg_variant`. -/

/-- Count down, a shared increment each time. -/
def countdown (n : ℕ) : Comp C Unit := do
  let mut i := n
  while 0 < i do
    Comp.pstep inc
    i := i - 1

example (n : ℕ) : (countdown n : Comp C Unit) ≤ Comp.spec fun _ => Incs n := by
  rg_vcgen [((fun i _ => Incs i), fun i => i)] with grind [inc]

/-- Count up to `n`, but stop at 5. -/
def upTo (n : ℕ) : Comp C ℕ := do
  let mut i := 0
  while i < n do
    if i = 5 then break
    Comp.pstep inc
    i := i + 1
  return i

example (n : ℕ) : (upTo n : Comp C ℕ) ≤
    Comp.spec fun r => atspec {x | r ≤ max n 0 ∧ x.2 = x.1 + r} := by
  rg_vcgen [((fun i c => atspec
      {x | i ≤ c ∧ c ≤ max i n ∧ x.2 + i = x.1 + c}), fun i => n - i)] with grind [inc]

/-- The first element from 10, after a shared step for each element looked at. -/
def firstBig (L : List ℕ) : Comp C ℕ := do
  for x in L do
    Comp.pstep inc
    if 10 ≤ x then return x
  return 0

example (L : List ℕ) : (firstBig L : Comp C ℕ) ≤
    Comp.spec fun r => atspec {_x | r = 0 ∨ 10 ≤ r} := by
  rg_vcgen [fun _ b c => atspec
      {_x | (∀ r, b.1 = some r → 10 ≤ r) → ∀ r, c.1 = some r → 10 ≤ r}] with grind
  -- What the loop returned, by cases.
  intro s b y h
  cases hb : b.1 <;> simp_all

/-! A loop whose termination rests on the shared state: the variant is on the state, `⟨v⟩`. The
environment may only lower the counter, so it does not undo the loop's progress. -/

/-- Decrement the counter. -/
def dec : Set (ℕ × ℕ) := {x | x.2 = x.1 - 1}

/-- The environment only lowers the counter. -/
def down : Set (ℕ × ℕ) := {x | x.2 ≤ x.1}

instance : SetRel.IsRefl down := ⟨fun a => show a ≤ a from le_refl a⟩
instance : SetRel.IsTrans down :=
  ⟨fun a b c (h : b ≤ a) (h' : c ≤ b) => show c ≤ a from h'.trans h⟩

/-- Drain the shared counter, reading it each time round. -/
def drain : Comp C Unit := do
  while 0 < (← Comp.read id) do
    Comp.pstep dec

example : (drain : Comp C Unit) ≤ Comp.spec fun _ => rgt down Set.univ {x | x.2 = 0} := by
  rg_vcgen [((fun _ _ => rgt down Set.univ {x | x.2 = 0}), ⟨id⟩)] with grind [down, dec]

/-- The same loop with its bound kept as ghost state, `⟨J⟩` (`Comp.GhostBound`): the states at
bound `k` are those where the variable is `k`. The bound need not be a function of the state. -/
example : (drain : Comp C Unit) ≤ Comp.spec fun _ => rgt down Set.univ {x | x.2 = 0} := by
  rg_vcgen [((fun _ _ => rgt down Set.univ {x | x.2 = 0}), ⟨fun k _ => {s | s = k}⟩)]
  case vc => exact fun s => Set.mem_iUnion.mpr ⟨s, rfl⟩
  case step =>
    rintro s rfl
    refine ⟨fun h y hy y₁ hy₁ y₂ hy₂ => Set.mem_iUnion₂.mpr ⟨y₂, ?_, rfl⟩,
      fun h => by simpa using h⟩
    simp only [down, dec, Set.mem_ofPred_eq, id] at *
    omega

opaque mystery : Comp C Unit

/--
error: rg_vcgen: no rule reduces
  mystery
Give it a specification (`@[rg_spec]`), or reduce the goal by hand: `refine Comp.le_spec_of_le_wp_rgt ?_ ?_`, then `rg_wp`.
-/
#guard_msgs in
/-- A program with no rule and no specification is an error. -/
example : (do mystery; Comp.pstep inc : Comp C Unit) ≤
    Comp.spec fun _ => atspec Set.univ := by
  rg_vcgen

/--
error: rg_vcgen: no rule applies to
  1 + 1 = 2
It reduces `prog ≤ Comp.spec …` and triples `Comp.RGTriple r g p prog q`, and their partial versions.
-/
#guard_msgs in
/-- A goal that is not a specification or a triple is an error, not left as it was. -/
example : 1 + 1 = 2 := by
  rg_vcgen

end Counter

/-! `while` under transformers over `Comp`: under `StateT`, `ReaderT`, `ExceptT` and `OptionT`
it is the greatest loop (`GreatestLoop`), which is the loop of programs carrying what they add:
the local state beside the loop's value, the value or the exit. In code written for any monad it
is Lean's own loop, below the greatest (`GreatestLoop.leanLoop_le_gloop`), which `rg_vcgen`
proves in its place. Stacked transformers carry all of it. -/

section Transformers

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-- Count a local counter down, a shared step each time. -/
def stepsLocal : StateT ℕ (Comp C) Unit := do
  while (← get) > 0 do
    modify (· - 1)
    (Comp.pstep inc : Comp C Unit)

/-- The loop's value is the local state beside the loop's own (`Unit` here). -/
example (n : ℕ) : (stepsLocal.run n : Comp C (Unit × ℕ)) ≤
    Comp.spec fun r => atspec {x | x.2 = x.1 + n ∧ r.2 = 0} := by
  rg_vcgen [((fun p r => atspec {x | x.2 = x.1 + p.2 ∧ r.2 = 0}), fun p => p.2)] with grind [inc]

/-- The same loop written once for any monad with a counter, given a step. -/
def countDownWith {m : Type → Type} [Monad m] [MonadStateOf ℕ m] (step : m Unit) : m Unit := do
  while (← get) > 0 do
    modify (· - 1)
    step

example (n : ℕ) :
    ((countDownWith (m := StateT ℕ (Comp C)) (liftM (Comp.pstep inc : Comp C Unit))).run n :
      Comp C (Unit × ℕ)) ≤
      Comp.spec fun r => atspec {x | x.2 = x.1 + n ∧ r.2 = 0} := by
  rg_vcgen [((fun p r => atspec {x | x.2 = x.1 + p.2 ∧ r.2 = 0}), fun p => p.2)] with grind [inc]

/-- As many shared steps as the environment says. -/
def stepsRead : ReaderT ℕ (Comp C) Unit := do
  let mut i := 0
  while i < (← read) do
    (Comp.pstep inc : Comp C Unit)
    i := i + 1

example (n : ℕ) : (stepsRead.run n : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + n} := by
  rg_vcgen [((fun i _ => atspec {x | x.2 = x.1 + (n - i)}), fun i => n - i)] with grind [inc]

/-- Shared steps up to `k`, but an exception at the third. -/
def stepsOrThrow (k : ℕ) : ExceptT String (Comp C) Unit := do
  let mut i := 0
  while i < k do
    if i = 3 then throw "three"
    (Comp.pstep inc : Comp C Unit)
    i := i + 1

/-- The loop's value is the count or the exception, which exits. -/
example (k : ℕ) : ((stepsOrThrow k).run : Comp C (Except String Unit)) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + min k 3} := by
  rg_vcgen [((fun acc _ => atspec {x | ∀ i, acc = .ok i → i ≤ 3 → x.2 = x.1 + (min k 3 - i)}),
    fun acc => match acc with | .ok i => k - i | .error _ => 0)] with grind [inc]

/-- Shared steps up to `k`, failing at the third. -/
def stepsOrFail (k : ℕ) : OptionT (Comp C) Unit := do
  let mut i := 0
  while i < k do
    if i = 3 then failure
    (Comp.pstep inc : Comp C Unit)
    i := i + 1

example (k : ℕ) : ((stepsOrFail k).run : Comp C (Option Unit)) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + min k 3} := by
  rg_vcgen [((fun acc _ => atspec {x | ∀ i, acc = some i → i ≤ 3 → x.2 = x.1 + (min k 3 - i)}),
    fun acc => match acc with | some i => k - i | none => 0)] with
    -- What the loop returns, present or not: a case for each.
    try simp only [Option.forall]
    grind [inc]

/-- Transformers stacked: local state over exceptions, over `Comp`. -/
def onceStateExcept : StateT ℕ (ExceptT String (Comp C)) Unit := do
  if (← get) = 3 then throw "three"
  modify (· - 1)
  (Comp.pstep inc : Comp C Unit)

/-- Each `run` in turn, the definition unfolded under both. -/
example (n : ℕ) : ((onceStateExcept.run n).run : Comp C (Except String (Unit × ℕ))) ≤
    Comp.spec fun _ => atspec {x | x.1 ≤ x.2} := by
  rg_vcgen with grind [inc]

/-- A loop under stacked transformers: a local count down over exceptions, over `Comp`. -/
def stepsStateExcept : StateT ℕ (ExceptT String (Comp C)) Unit := do
  while (← get) > 0 do
    if (← get) = 3 then throw "three"
    modify (· - 1)
    (Comp.pstep inc : Comp C Unit)

/-- The loop's value is the local count beside the loop's own, or the exception. -/
example (n : ℕ) : ((stepsStateExcept.run n).run : Comp C (Except String (Unit × ℕ))) ≤
    Comp.spec fun _ => atspec {x | x.1 ≤ x.2} := by
  rg_vcgen [((fun _ _ => atspec {x | x.1 ≤ x.2}),
    fun acc => match acc with | .ok p => p.2 | .error _ => 0)] with grind [inc]

/-- The same, written once for any monad with a counter and exceptions: Lean's own loop. -/
def stepsWith {m : Type → Type} [Monad m] [MonadStateOf ℕ m] [MonadExcept String m]
    (step : m Unit) : m Unit := do
  while (← get) > 0 do
    if (← get) = 3 then throw "three"
    modify (· - 1)
    step

example (n : ℕ) : (((stepsWith (m := StateT ℕ (ExceptT String (Comp C)))
      (liftM (Comp.pstep inc : Comp C Unit))).run n).run : Comp C (Except String (Unit × ℕ))) ≤
    Comp.spec fun _ => atspec {x | x.1 ≤ x.2} := by
  rg_vcgen [((fun _ _ => atspec {x | x.1 ≤ x.2}),
    fun acc => match acc with | .ok p => p.2 | .error _ => 0)] with grind [inc]

/-- An environment over local state: as many shared steps as the environment says. -/
def stepsReadState : ReaderT ℕ (StateT ℕ (Comp C)) Unit := do
  while (← getThe ℕ) < (← read) do
    (Comp.pstep inc : Comp C Unit)
    modifyThe ℕ (· + 1)

example (n : ℕ) : (((stepsReadState.run n).run 0) : Comp C (Unit × ℕ)) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + n} := by
  rg_vcgen [((fun p _ => atspec {x | x.2 = x.1 + (n - p.2)}), fun p => n - p.2)] with grind [inc]

end Transformers
