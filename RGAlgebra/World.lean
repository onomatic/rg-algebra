import RGAlgebra.RGVCGen

/-!
# Programs over a world, run in `IO`

`IO` has no meaning inside Lean that a program could be interpreted by: its primitives are
opaque. So a program meant to run is written once against an interface of effects on a world
`W` (`MonadWorld`), proved at programs (`Comp`), and run at `IO` (`WorldIO`). What is proved and
what runs are the same term. The trust is in the instances, outside the logic: that each `IO`
primitive behaves as its program does.

The effects are an atomic step on the world, changing it and returning a value read in the same
step (`Comp.atomic`), and running two computations in parallel (`Comp.par`). In `IO` the world
lives in one reference cell. A step is `IO.Ref.modifyGet`, which the runtime implements by
taking the cell and putting it back, so it is atomic across threads; its definition in the logic
reads and then writes, which is not, and is not what runs (`implemented_by`). Parallel
composition spawns the first computation as a task and waits for it after the second.
-/

namespace RGAlgebra

/-- Effects on a world `W`: an atomic step changing it and returning a value read in the same
step, and parallel composition. -/
class MonadWorld (W : outParam Type) (m : Type → Type u) [Monad m] where
  /-- One atomic step. -/
  atomic {α : Type} : (W → α × W) → m α
  /-- Run both, in parallel. -/
  par {α β : Type} : m α → m β → m (α × β)

/-- Reading the world: an atomic step that changes nothing. -/
def MonadWorld.get {W : Type} {m : Type → Type u} [Monad m] [MonadWorld W m] : m W :=
  MonadWorld.atomic fun s => (s, s)

section Comp

variable {C : Type*} [RelyGuaranteeAlgebra C] {W : Type} [Tests C (Set W)] [SyncSteps C W]

/-- Programs over the world as the shared state. -/
noncomputable instance Comp.instMonadWorld : MonadWorld W (Comp C) where
  atomic := Comp.atomic
  par := Comp.par

@[rg_unfold] theorem Comp.monadWorld_atomic {α : Type} (f : W → α × W) :
    (MonadWorld.atomic f : Comp C α) = Comp.atomic f := rfl

@[rg_unfold] theorem Comp.monadWorld_par {α β : Type} (x : Comp C α) (y : Comp C β) :
    (MonadWorld.par (W := W) x y : Comp C (α × β)) = Comp.par x y := rfl

end Comp

/-- Running against a world kept in one reference cell. -/
abbrev WorldIO (W : Type) := ReaderT (IO.Ref W) IO

instance WorldIO.instMonadWorld {W : Type} : MonadWorld W (WorldIO W) where
  atomic f := fun ref => ref.modifyGet f
  par x y := fun ref => do
    let t ← IO.asTask (x ref)
    let b ← y ref
    let a ← IO.ofExcept (← IO.wait t)
    pure (a, b)

/-- Run from an initial world, returning the result and the final world. -/
def WorldIO.run {W α : Type} (x : WorldIO W α) (init : W) : IO (α × W) := do
  let ref ← IO.mkRef init
  let a ← x ref
  pure (a, ← ref.get)

end RGAlgebra
