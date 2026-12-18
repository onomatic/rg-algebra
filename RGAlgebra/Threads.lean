import Mathlib.Data.Fintype.Basic

/-!
# Thread labels

Steps are labelled by who takes them. For one thread, the program or its environment
(`Thread`); for two, either thread or the environment of both (`Thread2`); for three, likewise
(`Thread3`). Maps between them are the views of each thread, the merge forgetting which thread
acted, and the two ways of reading three threads as two: what parallel composition is a span
over (`RGAlgebra.Labelled.par`), and what the runs model relabels along (`Obs.Indexed`).
-/

namespace RGAlgebra

/-! ### Thread labels -/

/-- Who takes a step of one thread: the program or its environment. -/
inductive Thread
  | prog
  | env
  deriving DecidableEq

instance : Fintype Thread := ⟨{.prog, .env}, by intro x; cases x <;> simp⟩

/-- Who takes a step of a pair of threads: the left thread, the right one, or the environment
of both. -/
inductive Thread2
  | left
  | right
  | env
  deriving DecidableEq

instance : Fintype Thread2 := ⟨{.left, .right, .env}, by intro x; cases x <;> simp⟩

/-- Who takes a step of three threads. -/
inductive Thread3
  | first
  | second
  | third
  | env
  deriving DecidableEq

instance : Fintype Thread3 := ⟨{.first, .second, .third, .env}, by intro x; cases x <;> simp⟩

namespace Thread2

/-- The left thread's view: its own steps are the program's. -/
def fst : Thread2 → Thread
  | left => .prog
  | right => .env
  | env => .env

/-- The right thread's view. -/
def snd : Thread2 → Thread
  | left => .env
  | right => .prog
  | env => .env

/-- The merged view: either thread's step is the program's. -/
def merge : Thread2 → Thread
  | left => .prog
  | right => .prog
  | env => .env

/-- Swap the threads. -/
def swap : Thread2 → Thread2
  | left => right
  | right => left
  | env => env

end Thread2

namespace Thread3

/-- The pair of the first two threads. -/
def init : Thread3 → Thread2
  | first => .left
  | second => .right
  | third => .env
  | env => .env

/-- The first two threads merged, and the third. -/
def initRest : Thread3 → Thread2
  | first => .left
  | second => .left
  | third => .right
  | env => .env

/-- The pair of the last two threads. -/
def tail : Thread3 → Thread2
  | first => .env
  | second => .left
  | third => .right
  | env => .env

/-- The first thread, and the last two merged. -/
def headTail : Thread3 → Thread2
  | first => .left
  | second => .right
  | third => .right
  | env => .env

end Thread3

end RGAlgebra
