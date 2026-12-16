import Obs.LibRuns
import RGAlgebra.LocalRefine

/-!
# Local variables over runs

A state of three cells, each a variable: the observable `z` (cell 0), an abstract
representation `x` (cell 1) and a concrete one `y` (cell 2). Commands over runs of it have
liberation with the junction law (`Obs.Cmd.instLiberation`), so the local variable laws and the
hiding theorem apply to them as stated in the algebra.
-/

namespace LocalVarTest

open RGAlgebra RGAlgebra.RelyGuaranteeAlgebra Obs

/-- Three cells of natural numbers. -/
abbrev St := Fin 3 → ℕ

/-- The lens onto one cell. -/
def cell (i : Fin 3) : LawfulLens St ℕ where
  get s := s i
  set s v := Function.update s i v
  get_set s v := Function.update_self i v s
  set_get s := Function.update_eq_self i s
  set_set s a b := Function.update_idem a b s

instance : Vars St (Fin 3) where
  Val _ := ℕ
  lens := cell
  set_comm {i j} h s a b := by
    change Function.update (Function.update s j b) i a =
      Function.update (Function.update s i a) j b
    exact (Function.update_comm h a b s).symm

/-- The abstract representation. -/
abbrev xa : Fin 3 := 1

/-- The concrete representation. -/
abbrev yc : Fin 3 := 2

/-- Commands over runs of the three cells. -/
abbrev K := Cmd (Flagged.fails (Runs St Agent))

/-- Liberating a cell in the demand that it is unchanged gives `chaos`. -/
example : Liberation.lib (C := K) xa (demand (idv xa)) = chaos := lib_demand_idv xa

/-- A local block around a body already free of the cell is the body under the guarantee. -/
example (c : K) : localV K yc (Liberation.lib yc c) = Liberation.lib yc c ⋒ guar (idv yc) :=
  localV_lib yc c

/-- Liberation of the cell is the convolution over its havoc span. -/
example (c : K) : Liberation.lib xa c =
    Cmd.push (havocSet Runs Agent (cell 1)) (Cmd.pull (havocSt Runs Agent) c) :=
  Cmd.lib_eq_havoc xa c

/-- The hiding theorem applies to the concrete cell `y` refining the abstract cell `x`. -/
example {I ic ia : Set St} {mc ma : K} {gD : Set (St × St)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv xa → (s, t) ∈ idv yc → t ∈ I)
    (hinit : ic ⊆ libS xa (I ∩ ic ∩ ia))
    (hshape : τ ic ⨾ (mc ⋒ demand (idv yc)) ≤ iter (atom gD (idv yc)))
    (hgDf : libR xa gD = gD)
    (hgD : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary xa)
    (hint : coupledV xa yc I (I ∩ ic ∩ ia) gD ⋒
        Liberation.lib xa (τ ic ⨾ (mc ⋒ demand (idv yc))) ≤ τ ia ⨾ (ma ⋒ demand (idv xa)))
    (hfree : Liberation.Free yc (hideV K xa ia ma)) :
    hideV K yc ic mc ≤ hideV K xa ia ma :=
  hideV_le_of_coupling (by decide) hI hinit hshape hgDf hgD hint hfree

end LocalVarTest
