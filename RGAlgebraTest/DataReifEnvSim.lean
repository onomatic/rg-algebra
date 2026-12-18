import RGAlgebra
import Obs

/-!
# Data refinement beside a device, by simulation

A hidden counter that a device advances on its own: concretely by two at a time, abstractly by
one, the concrete counter the abstract one doubled. The environments are explicit
(`ImplementsE`): the device's steps, on each side.

* Threads bumping the counter, with a capacity check, under the device: `dr_vcgen sim` walks the
  programs in step and leaves the start, the simulation, and the match of the two devices (`hE`)
  (`ImplementsE.of_coupledRefS_guar`).
* Waiting for the device, as a rely-guarantee specification with an observable cell beside the
  counter: the concrete wait implements the abstract one (`ImplementsE.of_rgt`).

Over runs.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SyncSteps Presheaf Optics

namespace RGAlgebraTest.DataReifEnvSim

/-- Commands over runs, at every state type. -/
abbrev K (σ : Type) := Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))

/-! ### Threads beside a device -/

/-- The concrete counter is the abstract one doubled. -/
def R : Set (ℕ × ℕ) := {x | x.1 = 2 * x.2}

def incY : Set (ℕ × ℕ) := {x | x.2 = x.1 + 2}
def incX : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

/-- The devices: the concrete one adds two, or nothing; the abstract one adds one. -/
def devC : Set (ℕ × ℕ) := {x | x.2 = x.1 ∨ x.2 = x.1 + 2}
def devA : Set (ℕ × ℕ) := {x | x.2 = x.1 ∨ x.2 = x.1 + 1}

noncomputable def bumpC (cap : ℕ) : K ℕ := iter (assert {c | c < 2 * cap} ⨾ atom incY Set.univ)
noncomputable def bumpA (cap : ℕ) : K ℕ := iter (assert {a | a < cap} ⨾ atom incX Set.univ)

/-- Two threads bumping the counter beside the device implement two abstract threads beside the
abstract device, the checks included. -/
example (cap : ℕ) :
    ImplementsE (hiddenLens ℕ) devC {c | c = 0} (bumpC cap ∥ bumpC cap : K ℕ)
      (hiddenLens ℕ) devA {a | a = 0} (bumpA cap ∥ bumpA cap) := by
  dr_vcgen sim R using Set.univ, incY with
    simp only [R, incY, incX, devC, devA, Set.mem_ofPred_eq] at *; omega
  -- The devices match: two concrete ticks are one abstract tick.
  case hE =>
    intro c a c' (h : c = 2 * a) (h' : c' = c ∨ c' = c + 2)
    rcases h' with rfl | rfl
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨a + 1, Or.inr rfl, show c + 2 = 2 * (a + 1) by omega⟩
  case hinit => exact fun c hc => ⟨0, rfl, show c = 2 * 0 by omega⟩
  case hsim =>
    intro c a c' (h : c = 2 * a) (h' : c' = c + 2)
    exact ⟨a + 1, show c' = 2 * (a + 1) by omega⟩

/-! ### Waiting for the device -/

/-- An observable cell, first, beside the hidden counter. -/
def cellL : LawfulLens (ℕ × ℕ) ℕ where
  get s := s.1
  set s v := (v, s.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The coupling: the concrete counter is the abstract one doubled. -/
def Dbl : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.1.2 = 2 * x.2.2}

/-- The devices, leaving the cell alone. -/
def devC2 : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1 ∧ (x.2.2 = x.1.2 ∨ x.2.2 = x.1.2 + 2)}
def devA2 : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1 ∧ (x.2.2 = x.1.2 ∨ x.2.2 = x.1.2 + 1)}

/-- The rely: the counter does not go down. The guarantee: the program leaves it alone. The
postcondition: the device has ticked. -/
def upR : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.1.2 ≤ x.2.2}
def keepG : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.2 = x.1.2}
def ticked : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.1.2 < x.2.2}

/-- Waiting for the device concretely implements waiting for it abstractly. -/
example :
    ImplementsE cellL devC2 {s | s.2 = 0} (rgt upR keepG ticked : K (ℕ × ℕ))
      cellL devA2 {s | s.2 = 0} (rgt upR keepG ticked) := by
  refine ImplementsE.of_rgt cellL cellL Dbl ?hE ?hinit le_rfl ?hr ?hgD ?hg ?hq
  -- The devices match.
  case hE =>
    intro c a c' (h : c.2 = 2 * a.2) (ho : c.1 = a.1) ⟨(h₁ : c'.1 = c.1),
      (h₂ : c'.2 = c.2 ∨ c'.2 = c.2 + 2)⟩
    rcases h₂ with h₂ | h₂
    · exact ⟨a, ⟨rfl, Or.inl rfl⟩, show c'.2 = 2 * a.2 by omega, show c'.1 = a.1 by omega⟩
    · exact ⟨(a.1, a.2 + 1), ⟨rfl, Or.inr rfl⟩, show c'.2 = 2 * (a.2 + 1) by omega,
        show c'.1 = a.1 by omega⟩
  case hinit =>
    rintro ⟨o, c⟩ (hc : c = 0)
    exact ⟨(o, 0), rfl, show c = 2 * 0 by omega, rfl⟩
  -- Where the abstract counter does not go down, nor does the concrete one.
  case hr =>
    rintro ⟨-, c⟩ ⟨-, a⟩ ⟨-, c'⟩ ⟨-, a'⟩ (h : c = 2 * a) - (h' : c' = 2 * a') - - - (ha : a ≤ a')
    change c ≤ c'
    omega
  -- The program's steps leave the counter, so the coupling.
  case hgD =>
    rintro ⟨o, c⟩ ⟨o', c'⟩ (hc : c' = c) ⟨⟨o'', a⟩, (h : c = 2 * a), -⟩
    exact ⟨(o', a), show c' = 2 * a by omega, rfl⟩
  case hg =>
    rintro ⟨-, c⟩ ⟨-, a⟩ ⟨-, c'⟩ ⟨-, a'⟩ (h : c = 2 * a) (h' : c' = 2 * a') - - (hc : c' = c)
    change a' = a
    omega
  case hq =>
    rintro ⟨-, c⟩ ⟨-, a⟩ ⟨-, c'⟩ ⟨-, a'⟩ (h : c = 2 * a) (h' : c' = 2 * a') - - (hc : c < c')
    change a < a'
    omega

end RGAlgebraTest.DataReifEnvSim
