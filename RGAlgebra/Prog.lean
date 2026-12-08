import RGAlgebra.Steps

/-!
# Programs as continuations

A shallowly embedded imperative language, by the continuation monad with answer type the
algebra of commands `C`:

    Prog C β = (β → C) → C

A program returning `β` takes the rest of the computation, a command for each result, and
produces a command. Sequencing is monadic bind, so programs can be written in `do`-notation, and
a complete program is run by supplying the empty continuation `nil` (`Prog.run`).

Primitives:

* `Prog.cmd c` runs a command;
* `Prog.test p` and `Prog.step r` run a test or an atomic step;
* `Prog.choice m m'` chooses nondeterministically;
* `Prog.read f` returns the value `f s` of the current state `s`, by branching over the
  possible values with tests: `⨆ b, τ {s | f s = b} ⨾ k b`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests Steps

/-- Programs returning `β`, as continuations into commands. -/
def Prog (C : Type*) (β : Type) : Type _ := (β → C) → C

namespace Prog

variable {C : Type*} {α : Type*} {β γ : Type}

instance : Monad (Prog C) where
  pure b := fun k => k b
  bind m f := fun k => m fun b => f b k

instance : LawfulMonad (Prog C) := LawfulMonad.mk'
  (id_map := fun _ => rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun _ _ _ => rfl)

theorem pure_apply (b : β) (k : β → C) : (pure b : Prog C β) k = k b := rfl

theorem bind_apply (m : Prog C β) (f : β → Prog C γ) (k : γ → C) :
    (m >>= f) k = m fun b => f b k := rfl

/-- Run a command. -/
def cmd [SeqAlgebra C] (c : C) : Prog C Unit := fun k => c ⨾ k ()

/-- Run a test. -/
def test [SeqAlgebra C] {P : Type*} [CompleteBooleanAlgebra P] [SeqTests C P] (p : P) :
    Prog C Unit :=
  cmd (τ p)

/-- Run an atomic step. -/
def step [SeqAlgebra C] [SeqTests C (Set α)] [Steps C α] (r : Set (α × α)) : Prog C Unit :=
  cmd (π r)

/-- Nondeterministic choice. -/
def choice [SeqAlgebra C] (m m' : Prog C β) : Prog C β := fun k => m k ⊔ m' k

/-- Read a value from the current state, by branching on its possible values with tests. -/
def read [SeqAlgebra C] [SeqTests C (Set α)] (f : α → β) : Prog C β :=
  fun k => ⨆ b, τ {s | f s = b} ⨾ k b

/-- Run a complete program: supply the empty continuation. -/
def run [SeqAlgebra C] (m : Prog C Unit) : C := m fun _ => nil

theorem run_ofCmd [SeqAlgebra C] (c : C) : run (cmd c) = c := seq_nil c

theorem run_ofCmd_bind [SeqAlgebra C] (c : C) (f : Unit → Prog C Unit) :
    run (cmd c >>= f) = c ⨾ run (f ()) := rfl

end Prog

end RGAlgebra
