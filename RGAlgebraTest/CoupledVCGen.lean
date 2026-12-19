import RGAlgebra
import Obs

/-!
# Generating the conditions of coupled refinements

A doubled counter with a capacity: concretely the counter goes up by two below twice the
capacity, abstractly by one below the capacity. `coupled_vcgen` walks the two programs in step,
the loops, the checks and the steps, `∥` included, leaving facts about numbers; `guar_vcgen`
proves the concrete program's guarantee; `dr_vcgen sim` puts them together for the blocks, the
start and the simulation's choice of abstract state left to the user.

Over runs, where parallel composition is a span over two threads.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SyncSteps Presheaf

namespace RGAlgebraTest.CoupledVCGen

/-- Commands over runs, at every state type. -/
abbrev K (σ : Type) := Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))

/-- The concrete counter is the abstract one doubled. -/
def R : Set (ℕ × ℕ) := {x | x.1 = 2 * x.2}

def incY : Set (ℕ × ℕ) := {x | x.2 = x.1 + 2}
def incX : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

/-- Concrete: below twice the capacity, add two. -/
noncomputable def bumpC (cap : ℕ) : K ℕ := iter (assert {c | c < 2 * cap} ⨾ atom incY Set.univ)

/-- Abstract: below the capacity, add one. -/
noncomputable def bumpA (cap : ℕ) : K ℕ := iter (assert {a | a < cap} ⨾ atom incX Set.univ)

/-- Plain coupled refinement, step by step. -/
example : CoupledRef R (iter (atom incY Set.univ) : K ℕ) (iter (atom incX Set.univ)) := by
  coupled_vcgen with simp only [R, incY, incX, Set.mem_ofPred_eq] at *; omega

/-- Along a simulation, definitions unfolded, the checks failing together. -/
theorem bump_coupled (cap : ℕ) (G E : Set ((ℕ × ℕ) × (ℕ × ℕ))) :
    CoupledRefS R G E (bumpC cap) (bumpA cap) := by
  coupled_vcgen with simp only [R, incY, incX, Set.mem_ofPred_eq] at *; omega

/-- Threads in parallel: the span over two threads is found from the instances. -/
example (cap : ℕ) (G E : Set ((ℕ × ℕ) × (ℕ × ℕ))) :
    CoupledRefS R G E (bumpC cap ∥ bumpC cap) (bumpA cap ∥ bumpA cap) := by
  coupled_vcgen with simp only [R, incY, incX, Set.mem_ofPred_eq] at *; omega

/-- Programs of different shapes are left, for the user. -/
example (h : CoupledRef R (atom incY Set.univ ⨾ atom incY Set.univ : K ℕ) (atom incX Set.univ)) :
    CoupledRef R (iter (atom incY Set.univ ⨾ atom incY Set.univ) : K ℕ)
      (iter (atom incX Set.univ)) := by
  coupled_vcgen
  case coupled => exact h

/-- The guarantee of a loop with a check, through its split, and of threads in parallel. -/
example (cap : ℕ) : Guarantees incY (bumpC cap ∥ bumpC cap) := by
  guar_vcgen

/-- Threads stepping differently, under the union of their steps. -/
example :
    Guarantees (incY ∪ incX) (iter (atom incY Set.univ) ∥ iter (atom incX Set.univ) : K ℕ) := by
  guar_vcgen

/-- A loop whose body may not step first is not bounded: the condition is left. -/
example (h : (iter (atom incY Set.univ) : K ℕ) ≤ atom incY Set.univ ⨾ guar incY) :
    Guarantees incY (iter (iter (atom incY Set.univ)) : K ℕ) := by
  guar_vcgen
  all_goals exact h

/-! ### The blocks -/

/-- The blocks, nothing observable: the counter from zero, threads in parallel. -/
example (cap : ℕ) :
    Implements (hiddenLens ℕ) {c | c = 0} (bumpC cap ∥ bumpC cap : K ℕ)
      (hiddenLens ℕ) {a | a = 0} (bumpA cap ∥ bumpA cap) := by
  dr_vcgen sim R using Set.univ, incY with simp only [R, incY, incX, Set.mem_ofPred_eq] at *; omega
  -- The start: an abstract counter at zero.
  case hinit => exact fun c hc => ⟨0, rfl, show c = 2 * 0 by omega⟩
  -- The simulation: the abstract counter goes up by one.
  case hsim =>
    intro c a c' (h : c = 2 * a) (h' : c' = c + 2)
    exact ⟨a + 1, show c' = 2 * (a + 1) by omega⟩

/-! ### Programs -/

/-- The concrete counter as a program, with Lean's `repeat`. -/
noncomputable def bumpCP (cap : ℕ) : Comp (K ℕ) Unit := do
  repeat
    Comp.cmd (assert {c | c < 2 * cap})
    Comp.cmd (atom incY Set.univ)

noncomputable def bumpAP (cap : ℕ) : Comp (K ℕ) Unit := do
  repeat
    Comp.cmd (assert {a | a < cap})
    Comp.cmd (atom incX Set.univ)

/-- A loop that never exits, as a command: iterations, then one that never finishes. -/
example (c d : K ℕ) :
    (do repeat
          Comp.cmd c
          Comp.cmd d : Comp (K ℕ) Unit).run = iter (c ⨾ d) ⨾ (c ⨾ (d ⨾ ⊥)) := by
  simp only [Comp.run_bind_pure, Comp.run_forIn_unit, bind_assoc, pure_bind, Comp.yields_yield,
    Comp.dones_yield, Comp.run_cmd_bind, Comp.cmd_run, Comp.run_bot]

/-- Programs are reduced to their runs, then walked in step. -/
example (cap : ℕ) (G E : Set ((ℕ × ℕ) × (ℕ × ℕ))) :
    CoupledRefS R G E (bumpCP cap).run (bumpAP cap).run := by
  coupled_vcgen with simp only [R, incY, incX, Set.mem_ofPred_eq] at *; omega

/-- The blocks of programs returning nothing, as of their runs. -/
example (cap : ℕ) :
    ImplementsC (hiddenLens ℕ) {c | c = 0} (bumpCP cap)
      (hiddenLens ℕ) {a | a = 0} (bumpAP cap) := by
  dr_vcgen sim R using Set.univ, incY with simp only [R, incY, incX, Set.mem_ofPred_eq] at *; omega
  case hinit => exact fun c hc => ⟨0, rfl, show c = 2 * 0 by omega⟩
  case hsim =>
    intro c a c' (h : c = 2 * a) (h' : c' = c + 2)
    exact ⟨a + 1, show c' = 2 * (a + 1) by omega⟩

end RGAlgebraTest.CoupledVCGen
