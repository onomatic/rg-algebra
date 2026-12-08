import RGAlgebra

/-!
# A monad interpreted into programs

Computations as data, a freer monad over counter operations, interpreted into programs by
handling each operation as an atomic step (`RGAlgebra.RGInterp`). `rg_vcgen` pushes the
interpretation through the binds and reduces the handled operations.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

namespace InterpExample

/-- Computations as data: done, or an operation and what follows from its result. -/
inductive Freer (F : Type → Type) (α : Type) : Type 1 where
  | pure : α → Freer F α
  | op {β : Type} : F β → (β → Freer F α) → Freer F α

variable {F : Type → Type}

def Freer.bind {α β : Type} : Freer F α → (α → Freer F β) → Freer F β
  | .pure a, k => k a
  | .op o c, k => .op o fun b => (c b).bind k

instance : Monad (Freer F) where
  pure := .pure
  bind := Freer.bind

/-- Perform one operation. -/
def Freer.lift {α : Type} (o : F α) : Freer F α := .op o .pure

/-- Operations on a counter. -/
inductive Op : Type → Type where
  | incr : Op Unit
  | get : Op ℕ

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-- Each operation is an atomic step on the counter. -/
noncomputable def handle {β : Type} : Op β → Comp C β
  | .incr => Comp.atomic fun n => ((), n + 1)
  | .get => Comp.atomic fun n => (n, n)

/-- The program a computation means. -/
noncomputable def Freer.interp {α : Type} : Freer Op α → Comp C α
  | .pure a => (Pure.pure a : Comp C α)
  | .op o c => handle o >>= fun b => (c b).interp

theorem Freer.interp_bind {α β : Type} (x : Freer Op α) (f : α → Freer Op β) :
    (x >>= f).interp (C := C) = x.interp >>= fun a => (f a).interp := by
  induction x with
  | pure a => exact (pure_bind (f := fun a => (f a).interp (C := C)) a).symm
  | op o c ih =>
    change (handle o >>= fun b => ((c b).bind f).interp (C := C)) =
      (handle o >>= fun b => (c b).interp) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext ih)

noncomputable instance : RGInterp (Freer Op) C where
  interp := Freer.interp
  interp_pure _ := rfl
  interp_bind := Freer.interp_bind

@[rg_unfold] theorem interp_incr :
    RGInterp.interp (C := C) (Freer.lift Op.incr) = Comp.atomic fun n => ((), n + 1) :=
  bind_pure (handle (C := C) Op.incr)

@[rg_unfold] theorem interp_get :
    RGInterp.interp (C := C) (Freer.lift Op.get) = Comp.atomic fun n => (n, n) :=
  bind_pure (handle (C := C) Op.get)

/-- Increment twice, then read. -/
def prog : Freer Op ℕ := do
  Freer.lift .incr
  Freer.lift .incr
  Freer.lift .get

/-- Alone, it reads what it left: two more than it started with. -/
example : RGInterp.interp (C := C) prog ≤
    Comp.spec fun r => atspec {x | r = x.1 + 2 ∧ x.2 = r} := by
  rg_vcgen with grind

/-- Increment once more if the count is even, branching on a value read. -/
def evenUp : Freer Op ℕ := do
  let n ← Freer.lift .get
  if n % 2 = 0 then Freer.lift .incr
  Freer.lift .get

/-- `interp` goes through the branch. -/
example : RGInterp.interp (C := C) evenUp ≤
    Comp.spec fun r => atspec {x | r % 2 = 1 ∨ r = x.1} := by
  rg_vcgen with grind

end InterpExample
