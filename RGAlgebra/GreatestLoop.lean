import RGAlgebra.CompLoop

/-!
# The greatest loop, under transformers

Lean's `while` and `repeat`, for any monad, are only some solution of the loop's unfolding,
chosen without saying which (`Lean.Loop.forIn`). Over programs the loop is the greatest
(`Comp.forInLoop`). A monad with a greatest loop (`GreatestLoop`) has one that unfolds
(`gloop_unfold`) and is above anything that unfolds into itself (`le_gloop`), in the monad's own
order (`Lean.Order.MonadTail`), refinement over programs. Then Lean's own loop is below it
(`leanLoop_le_gloop`): it is some solution of the unfolding, and that is a family that unfolds
into itself. So code whose loops are Lean's own, code written for any monad say, meets whatever
the greatest loop meets.

Programs have the greatest loop (`Comp.instGreatestLoop`), and so does each of `StateT`,
`ReaderT`, `ExceptT` and `OptionT` over a monad that has one: the loop of the monad below,
carrying what the transformer adds, the local state beside the value (`stateTBody`), the
environment fixed (`readerTBody`), or the value or the exit (`exceptTBody`, `optionTBody`). So
every stack of them over programs has one, and its `run`s are the loop of programs carrying all
of it (`stateT_run_gloop` and the like). Over such a monad `while` and `repeat` are the
greatest loop (`instForInStateT` and the like), as over programs.

## Main definitions

* `GreatestLoop m` : a greatest solution of the loop's unfolding.
* `GreatestLoop.stateTBody`, `readerTBody`, `exceptTBody`, `optionTBody` : an iteration under a
  transformer, as one of the monad below.

## Main results

* `GreatestLoop.leanLoop_le_gloop` : Lean's own loop is below the greatest.
* `GreatestLoop.instStateT`, `instReaderT`, `instExceptT`, `instOptionT`, `Comp.instGreatestLoop`.
-/

namespace RGAlgebra

local infix:50 " ⊑ " => Lean.Order.PartialOrder.rel

set_option linter.unusedSectionVars false

/-- Exit with the result, or continue by `k`. -/
def stepThen {m : Type → Type*} [Monad m] {γ : Type} (k : γ → m γ) : ForInStep γ → m γ
  | .done c => pure c
  | .yield b => k b

/-- **A greatest loop**: a solution of the loop's unfolding above every family that unfolds into
itself, in the monad's own order. -/
class GreatestLoop (m : Type → Type*) [Monad m] [Lean.Order.MonadTail m] where
  /-- The loop from `b`. -/
  gloop {γ : Type} (b : γ) (f : Unit → γ → m (ForInStep γ)) : m γ
  /-- It runs its body, then exits or loops again. -/
  gloop_unfold {γ : Type} (b : γ) (f : Unit → γ → m (ForInStep γ)) :
    gloop b f = f () b >>= stepThen fun b' => gloop b' f
  /-- Coinduction: a family that unfolds into itself is below it. -/
  le_gloop {γ : Type} [Nonempty γ] (f : Unit → γ → m (ForInStep γ)) (S : γ → m γ)
    (hS : ∀ b, S b ⊑ f () b >>= stepThen S) (b : γ) : S b ⊑ gloop b f

namespace GreatestLoop

variable {m : Type → Type*} [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m] {γ : Type}

/-- **Lean's own loop is below the greatest**: it is some solution of the unfolding. -/
theorem leanLoop_le_gloop [GreatestLoop m] (l : Lean.Loop) (b : γ)
    (f : Unit → γ → m (ForInStep γ)) :
    haveI : Nonempty γ := ⟨b⟩
    Lean.Loop.forIn l b f ⊑ gloop b f := by
  have : Nonempty γ := ⟨b⟩
  refine le_gloop f (fun b => Lean.Loop.forIn l b f) (fun b => ?_) b
  have h : Lean.Loop.forIn l b f = f () b >>= stepThen fun b => Lean.Loop.forIn l b f := by
    rw [Lean.Loop.forIn_eq_of_monadTail]
    exact bind_congr fun s => by cases s <;> rfl
  rw [← h]
  exact Lean.Order.PartialOrder.rel_refl

/-! ### Iterations under transformers -/

/-- A step of a loop, paired with the state it ends in. -/
@[reducible] def withState {σ : Type} : ForInStep γ → σ → ForInStep (γ × σ)
  | .done c, s => .done (c, s)
  | .yield b, s => .yield (b, s)

@[simp] theorem withState_done {σ : Type} (c : γ) (s : σ) :
    withState (.done c) s = .done (c, s) := rfl

@[simp] theorem withState_yield {σ : Type} (b : γ) (s : σ) :
    withState (.yield b) s = .yield (b, s) := rfl

/-- An iteration under `StateT`: run the body from the local state, and continue or exit with
the value and the state it ends in. -/
abbrev stateTBody {σ : Type} (f : Unit → γ → StateT σ m (ForInStep γ)) (u : Unit) (p : γ × σ) :
    m (ForInStep (γ × σ)) :=
  (f u p.1).run p.2 >>= fun rs => pure (withState rs.1 rs.2)

/-- An iteration under `ReaderT`: run the body in the environment. -/
abbrev readerTBody {ρ : Type} (f : Unit → γ → ReaderT ρ m (ForInStep γ)) (r : ρ) (u : Unit)
    (b : γ) : m (ForInStep γ) :=
  (f u b).run r

/-- A step of a loop under `ExceptT`: an exception exits with it. -/
@[reducible] def exceptStep {ε : Type} : Except ε (ForInStep γ) → ForInStep (Except ε γ)
  | .error e => .done (.error e)
  | .ok (.done c) => .done (.ok c)
  | .ok (.yield b) => .yield (.ok b)

@[simp] theorem exceptStep_error {ε : Type} (e : ε) :
    exceptStep (γ := γ) (.error e) = .done (.error e) := rfl

@[simp] theorem exceptStep_done {ε : Type} (c : γ) :
    exceptStep (ε := ε) (.ok (.done c)) = .done (.ok c) := rfl

@[simp] theorem exceptStep_yield {ε : Type} (b : γ) :
    exceptStep (ε := ε) (.ok (.yield b)) = .yield (.ok b) := rfl

/-- An iteration under `ExceptT`, carrying the value or the exception: from a value, run the
body; an exception has already exited. -/
abbrev exceptTBody {ε : Type} (f : Unit → γ → ExceptT ε m (ForInStep γ)) (u : Unit) :
    Except ε γ → m (ForInStep (Except ε γ))
  | .ok b => (f u b).run >>= fun e => pure (exceptStep e)
  | .error e => pure (.done (.error e))

/-- A step of a loop under `OptionT`: a failure exits with it. -/
@[reducible] def optionStep : Option (ForInStep γ) → ForInStep (Option γ)
  | none => .done none
  | some (.done c) => .done (some c)
  | some (.yield b) => .yield (some b)

@[simp] theorem optionStep_none : optionStep (γ := γ) none = .done none := rfl

@[simp] theorem optionStep_done (c : γ) : optionStep (some (.done c)) = .done (some c) := rfl

@[simp] theorem optionStep_yield (b : γ) : optionStep (some (.yield b)) = .yield (some b) := rfl

/-- An iteration under `OptionT`, carrying the value or the failure. -/
abbrev optionTBody (f : Unit → γ → OptionT m (ForInStep γ)) (u : Unit) :
    Option γ → m (ForInStep (Option γ))
  | some b => (f u b).run >>= fun o => pure (optionStep o)
  | none => pure (.done none)

/-! ### Transformers keep a greatest loop -/

variable [GreatestLoop m]

/-- Under `StateT`: the loop below, carrying the local state with the value. -/
instance instStateT {σ : Type} : GreatestLoop (StateT σ m) where
  gloop b f := StateT.mk fun s => gloop (b, s) (stateTBody f)
  gloop_unfold b f := StateT.ext fun s => by
    change gloop (b, s) (stateTBody f) = _
    rw [gloop_unfold, StateT.run_bind, stateTBody, bind_assoc]
    exact bind_congr fun rs => by obtain ⟨r, s'⟩ := rs; cases r <;> simp [stepThen]
  le_gloop f S hS b := fun s => by
    have : Nonempty σ := ⟨s⟩
    refine le_gloop (stateTBody f) (fun p => (S p.1).run p.2) (fun p => ?_) (b, s)
    have h := hS p.1 p.2
    have e : (f () p.1 >>= stepThen S) p.2 =
        stateTBody f () p >>= stepThen fun p => (S p.1).run p.2 := by
      change (f () p.1 >>= stepThen S).run p.2 = _
      rw [StateT.run_bind, stateTBody, bind_assoc]
      exact bind_congr fun rs => by obtain ⟨r, s'⟩ := rs; cases r <;> simp [stepThen]
    rw [e] at h
    exact h

/-- Under `ReaderT`: the loop below, the environment fixed. -/
instance instReaderT {ρ : Type} : GreatestLoop (ReaderT ρ m) where
  gloop b f := ReaderT.mk fun r => gloop b (readerTBody f r)
  gloop_unfold b f := ReaderT.ext fun r => by
    change gloop b (readerTBody f r) = _
    rw [gloop_unfold, ReaderT.run_bind]
    exact bind_congr fun st => by cases st <;> rfl
  le_gloop f S hS b := fun r => by
    have : Nonempty ρ := ⟨r⟩
    refine le_gloop (readerTBody f r) (fun b => (S b).run r) (fun b => ?_) b
    have h := hS b r
    have e : (f () b >>= stepThen S) r
        = readerTBody f r () b >>= stepThen fun b => (S b).run r := by
      change (f () b >>= stepThen S).run r = _
      rw [ReaderT.run_bind]
      exact bind_congr fun st => by cases st <;> rfl
    rw [e] at h
    exact h

/-- Under `ExceptT`: the loop below, carrying the value or the exception. -/
instance instExceptT {ε : Type} : GreatestLoop (ExceptT ε m) where
  gloop b f := ExceptT.mk (gloop (.ok b) (exceptTBody f))
  gloop_unfold b f := by
    apply ExceptT.ext
    change gloop (.ok b) (exceptTBody f) = _
    rw [gloop_unfold, ExceptT.run_bind, exceptTBody, bind_assoc]
    exact bind_congr fun e => by rcases e with e | (c | b') <;> simp [stepThen]
  le_gloop f S hS b := by
    refine le_gloop (m := m) (exceptTBody f)
      (fun acc => match acc with
        | .ok b => (S b).run
        | .error e => pure (.error e)) (fun acc => ?_) (.ok b)
    cases acc with
    | error e =>
      simp only [exceptTBody, pure_bind, stepThen]
      exact Lean.Order.PartialOrder.rel_refl
    | ok b =>
      have h := hS b
      have e : (f () b >>= stepThen S).run = exceptTBody f () (.ok b) >>= stepThen fun acc =>
          match acc with
          | .ok b => (S b).run
          | .error e => pure (.error e) := by
        rw [ExceptT.run_bind, exceptTBody, bind_assoc]
        exact bind_congr fun e => by rcases e with e | (c | b') <;> simp [stepThen]
      change (S b).run ⊑ _
      rw [← e]
      exact h

/-- Under `OptionT`: the loop below, carrying the value or the failure. -/
instance instOptionT : GreatestLoop (OptionT m) where
  gloop b f := OptionT.mk (gloop (some b) (optionTBody f))
  gloop_unfold b f := by
    apply OptionT.ext
    change gloop (some b) (optionTBody f) = _
    rw [gloop_unfold, OptionT.run_bind, Option.elimM, optionTBody, bind_assoc]
    exact bind_congr fun o => by rcases o with _ | (c | b') <;> simp [stepThen]
  le_gloop f S hS b := by
    refine le_gloop (m := m) (optionTBody f)
      (fun acc => match acc with
        | some b => (S b).run
        | none => pure none) (fun acc => ?_) (some b)
    cases acc with
    | none =>
      simp only [optionTBody, pure_bind, stepThen]
      exact Lean.Order.PartialOrder.rel_refl
    | some b =>
      have h := hS b
      have e : (f () b >>= stepThen S).run = optionTBody f () (some b) >>= stepThen fun acc =>
          match acc with
          | some b => (S b).run
          | none => pure none := by
        rw [OptionT.run_bind, Option.elimM, optionTBody, bind_assoc]
        exact bind_congr fun o => by rcases o with _ | (c | b') <;> simp [stepThen]
      change (S b).run ⊑ _
      rw [← e]
      exact h

/-! ### `while` is the greatest loop under these transformers -/

/-- `while` and `repeat` under `StateT` are the greatest loop. -/
instance (priority := high) instForInStateT {σ : Type} : ForIn (StateT σ m) Lean.Loop Unit where
  forIn _ b f := gloop b f

/-- `while` and `repeat` under `ReaderT` are the greatest loop. -/
instance (priority := high) instForInReaderT {ρ : Type} : ForIn (ReaderT ρ m) Lean.Loop Unit where
  forIn _ b f := gloop b f

/-- `while` and `repeat` under `ExceptT` are the greatest loop. -/
instance (priority := high) instForInExceptT {ε : Type} : ForIn (ExceptT ε m) Lean.Loop Unit where
  forIn _ b f := gloop b f

/-- `while` and `repeat` under `OptionT` are the greatest loop. -/
instance (priority := high) instForInOptionT : ForIn (OptionT m) Lean.Loop Unit where
  forIn _ b f := gloop b f

theorem forIn_stateT {σ : Type} (l : Lean.Loop) (b : γ) (f : Unit → γ → StateT σ m (ForInStep γ)) :
    forIn l b f = gloop b f := rfl

theorem forIn_readerT {ρ : Type} (l : Lean.Loop) (b : γ)
    (f : Unit → γ → ReaderT ρ m (ForInStep γ)) : forIn l b f = gloop b f := rfl

theorem forIn_exceptT {ε : Type} (l : Lean.Loop) (b : γ)
    (f : Unit → γ → ExceptT ε m (ForInStep γ)) : forIn l b f = gloop b f := rfl

theorem forIn_optionT (l : Lean.Loop) (b : γ) (f : Unit → γ → OptionT m (ForInStep γ)) :
    forIn l b f = gloop b f := rfl

/-- The `run` of the greatest loop under `StateT` is the loop below, carrying the state. -/
theorem stateT_run_gloop {σ : Type} (b : γ) (f : Unit → γ → StateT σ m (ForInStep γ)) (s : σ) :
    (gloop b f : StateT σ m γ).run s = gloop (b, s) (stateTBody f) := rfl

theorem readerT_run_gloop {ρ : Type} (b : γ) (f : Unit → γ → ReaderT ρ m (ForInStep γ)) (r : ρ) :
    (gloop b f : ReaderT ρ m γ).run r = gloop b (readerTBody f r) := rfl

theorem exceptT_run_gloop {ε : Type} (b : γ) (f : Unit → γ → ExceptT ε m (ForInStep γ)) :
    (gloop b f : ExceptT ε m γ).run = gloop (.ok b) (exceptTBody f) := rfl

theorem optionT_run_gloop (b : γ) (f : Unit → γ → OptionT m (ForInStep γ)) :
    (gloop b f : OptionT m γ).run = gloop (some b) (optionTBody f) := rfl

end GreatestLoop

/-! ### Programs -/

namespace Comp

variable {C : Type*} [SeqAlgebra C] [AbortSeq C] {γ : Type}

/-- **Programs have the greatest loop**: their own (`Comp.forInLoop`). -/
instance instGreatestLoop : GreatestLoop (Comp C) where
  gloop b f := forIn Lean.Loop.mk b f
  gloop_unfold b f := by
    rw [forIn_loop_unfold]
    exact bind_congr fun s => by cases s <;> rfl
  le_gloop f S hS b := by
    change S b ≤ forIn Lean.Loop.mk b f
    rw [forIn_loop_eq]
    refine le_loop (loopBody f) (fun b => (hS b).trans (le_of_eq ?_)) b
    rw [loopBody, bind_assoc]
    exact bind_congr fun s => by cases s <;> (rw [pure_bind]; rfl)

theorem gloop_eq (b : γ) (f : Unit → γ → Comp C (ForInStep γ)) :
    (GreatestLoop.gloop b f : Comp C γ) = forIn Lean.Loop.mk b f := rfl

/-- In the order of programs, `⊑` is refinement. -/
theorem le_of_rel {β : Type} [Nonempty β] {x y : Comp C β} (h : x ⊑ y) : x ≤ y := h

end Comp

end RGAlgebra
