import RGAlgebra.Comp
import RGAlgebra.RGSpecAttr

/-!
# Interpreting monads into programs

A monad whose meaning can be given inside Lean is verified through a monad morphism into
programs (`RGInterp`), as `Std.Do` interprets monads into predicate transformers (its
`WPMonad`). Programs play the part of predicate transformers here: they are their own
specifications, and their weakest preconditions are residuals. `rg_vcgen` pushes `interp`
through `pure`, `bind` and conditionals (`rg_unfold`), and takes the primitives' specifications from
lemmas `interp op ≤ Comp.spec …` marked `@[rg_spec]`, or from rewrites of `interp op` marked
`@[rg_unfold]`.

`IO` has no such morphism: its primitives are opaque. Programs meant to run in `IO` are instead
written against an interface of effects and instantiated at programs (`RGAlgebra.MonadWorld`).
-/

namespace RGAlgebra

/-- A monad morphism from `m` into programs over `C`. -/
class RGInterp (m : Type → Type u) (C : Type*) [Monad m] [SeqAlgebra C] where
  /-- The program a computation in `m` means. -/
  interp {α : Type} : m α → Comp C α
  interp_pure {α : Type} (a : α) : interp (pure a : m α) = pure a
  interp_bind {α β : Type} (x : m α) (f : α → m β) :
    interp (x >>= f) = interp x >>= fun a => interp (f a)

namespace RGInterp

variable {m : Type → Type u} {C : Type*} [Monad m] [SeqAlgebra C] [RGInterp m C]

theorem interp_map [LawfulMonad m] {α β : Type} (f : α → β) (x : m α) :
    interp (C := C) (f <$> x) = f <$> interp x := by
  rw [← bind_pure_comp, interp_bind, ← bind_pure_comp]
  simp only [interp_pure]

attribute [rg_unfold] interp_pure interp_bind interp_map

/-- `interp` goes through a conditional. -/
@[rg_unfold] theorem interp_ite {c : Prop} [Decidable c] {α : Type} (x y : m α) :
    interp (C := C) (if c then x else y) = if c then interp x else interp y := by
  split <;> rfl

@[rg_unfold] theorem interp_dite {c : Prop} [Decidable c] {α : Type} (x : c → m α)
    (y : ¬c → m α) :
    interp (C := C) (if h : c then x h else y h)
      = if h : c then interp (x h) else interp (y h) := by
  split <;> rfl

/-- Programs mean themselves. -/
instance instComp : RGInterp (Comp C) C where
  interp x := x
  interp_pure _ := rfl
  interp_bind _ _ := rfl

@[rg_unfold] theorem interp_comp {α : Type} (x : Comp C α) : interp (C := C) x = x := rfl

end RGInterp

end RGAlgebra
