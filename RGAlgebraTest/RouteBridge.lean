import RGAlgebraTest.LocalVar
import RGAlgebra.Presheaf.RouteBridge

/-!
# The two routes meet, over runs

Three cells as in `RGAlgebraTest.LocalVar`. Clients see cells 0 and 1, and the concrete
representation `y`, cell 2, is what they do not see (`hides_yc`). A route-A block hiding `y` is
then the pullback of the route-B block observed through the first two cells, and the two refine
alike.
-/

namespace RouteBridgeTest

open RGAlgebra Obs LocalVarTest

/-- Commands over runs, at every state type. -/
abbrev KF (σ : Type) := Cmd (Flagged.fails (Runs σ Agent))

/-- A statement about each of the three cells. -/
theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i :=
  match i with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- What clients see: the first two cells. -/
def obs01 : LawfulLens St (ℕ × ℕ) where
  get s := (s 0, s 1)
  set s u := Function.update (Function.update s 0 u.1) 1 u.2
  get_set s u := by simp
  set_get s := funext (fin3_cases (by simp) (by simp) (by simp))
  set_set s u w := funext (fin3_cases (by simp) (by simp) (by simp))

/-- The third cell is what the first two hide. -/
theorem hides_yc : Presheaf.Hides obs01 yc where
  vary_iff s t := by
    change Function.update s 2 (t 2) = t ↔ (t 0, t 1) = (s 0, s 1)
    constructor
    · intro h
      rw [← h]
      simp
    · intro h
      obtain ⟨h0, h1⟩ := Prod.mk.inj h
      exact funext (fin3_cases (by simp [h0]) (by simp [h1]) (by simp))
  get_set s u := by
    change Function.update (Function.update s 0 u.1) 1 u.2 2 = s 2
    simp

/-- **A route-A block over the cells is the pullback of the route-B block.** -/
example (init : Set St) (c : K) :
    hideV K yc init c = Presheaf.pull obs01.get (block (K := KF) obs01 init c) :=
  Presheaf.hideV_eq_pull_block hides_yc Cmd.cylLaws init c

/-- So blocks over the cells refine alike in either route. -/
example {ic ia : Set St} {c a : K} :
    Implements (K := KF) obs01 ic c obs01 ia a ↔ hideV K yc ic c ≤ hideV K yc ia a :=
  Presheaf.implements_iff_hideV hides_yc Cmd.cylLaws

end RouteBridgeTest
