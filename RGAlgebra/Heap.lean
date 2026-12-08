import RGAlgebra.World

/-!
# Reference cells, and parallel composition, as interfaces

Code that uses `IO.Ref` directly is generalised over `MonadHeap α`: a method for each operation
on a cell, and over `MonadAlloc α` for allocation. In `IO` each method is the operation it
stands for, so that `rg_generalize` can rewrite the operations into the methods (`@[rg_prim]`)
and still check the result by `rfl`. Their models at programs, on worlds reaching each type's
cells through lenses, are in `SepRG.Cells`.

Threads in `IO` are run by `ioPar`, the parallel composition of `MonadPar`, which is
`Comp.par` at programs.
-/

namespace RGAlgebra

/-- Operations on reference cells holding `α`. -/
class MonadHeap (α : Type) (m : Type → Type u) [Monad m] where
  /-- Read a cell. -/
  get : IO.Ref α → m α
  /-- Write a cell. -/
  set : IO.Ref α → α → m Unit
  /-- Change a cell, atomically. -/
  modify : IO.Ref α → (α → α) → m Unit
  /-- Change a cell and return a value, atomically. -/
  modifyGet {β : Type} : IO.Ref α → (α → β × α) → m β

/-- Allocating reference cells holding `α`. -/
class MonadAlloc (α : Type) (m : Type → Type u) [Monad m] where
  /-- A fresh cell, holding `a`. -/
  alloc : α → m (IO.Ref α)

/-- Parallel composition. -/
class MonadPar (m : Type → Type u) [Monad m] where
  /-- Run both, in parallel. -/
  par {α β : Type} : m α → m β → m (α × β)

/-! ### In `IO`, the operations themselves -/

instance IO.instMonadHeap {α : Type} : MonadHeap α IO where
  get r := r.get
  set r a := r.set a
  modify r f := r.modify f
  modifyGet r f := r.modifyGet f

instance IO.instMonadAlloc {α : Type} : MonadAlloc α IO where
  alloc a := IO.mkRef a

instance IO.instMonadPar : MonadPar IO where
  par x y := do
    let t ← IO.asTask x
    let b ← y
    let a ← IO.ofExcept (← IO.wait t)
    pure (a, b)

/-- Run two `IO` computations in parallel: the first as a task, waited for after the second. -/
def ioPar {α β : Type} (x : IO α) (y : IO β) : IO (α × β) := MonadPar.par x y

section Prim

variable {α β : Type}

@[rg_prim] theorem ioRef_get (r : IO.Ref α) : (r.get : IO α) = MonadHeap.get r := rfl

@[rg_prim] theorem ioRef_set (r : IO.Ref α) (a : α) : (r.set a : IO Unit) = MonadHeap.set r a :=
  rfl

@[rg_prim] theorem ioRef_modify (r : IO.Ref α) (f : α → α) :
    (r.modify f : IO Unit) = MonadHeap.modify r f := rfl

@[rg_prim] theorem ioRef_modifyGet (r : IO.Ref α) (f : α → β × α) :
    (r.modifyGet f : IO β) = MonadHeap.modifyGet r f := rfl

@[rg_prim] theorem ioMkRef (a : α) : (IO.mkRef a : IO (IO.Ref α)) = MonadAlloc.alloc a := rfl

@[rg_prim] theorem ioPar_eq (x : IO α) (y : IO β) : ioPar x y = MonadPar.par x y := rfl

end Prim

section Par

variable {C : Type*} [RelyGuaranteeAlgebra C]

noncomputable instance Comp.instMonadPar : MonadPar (Comp C) where
  par := Comp.par

@[rg_unfold] theorem Comp.monadPar_par {α β : Type} (x : Comp C α) (y : Comp C β) :
    (MonadPar.par x y : Comp C (α × β)) = Comp.par x y := rfl

end Par

end RGAlgebra
