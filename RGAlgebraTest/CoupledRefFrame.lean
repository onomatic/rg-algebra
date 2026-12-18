import RGAlgebra
import Obs

/-!
# Refining threads piece by piece

Two threads each keep a counter of their own, doubled: each adds two to its concrete counter
where the abstract one adds one. Each thread is refined on its own counter, under its own
coupling (`CoupledRef.atom`); the frame rule carries each to the pair of counters, and the
parallel rule combines them (`CoupledRefS.par_pieces`), under the coupling of both counters. The
simulation of the whole asks only that an abstract counter move with its concrete one.

Over runs, with the span over two threads giving the split of the simulation between them.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SyncSteps Presheaf

namespace RGAlgebraTest.CoupledRefFrame

/-- Commands over runs, at every state type. -/
abbrev K (σ : Type) := Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))

/-- The concrete counter is the abstract one doubled. -/
def R : Set (ℕ × ℕ) := {x | x.1 = 2 * x.2}

/-- Add two, and add one. -/
def incY : Set (ℕ × ℕ) := {x | x.2 = x.1 + 2}
def incX : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

/-- One thread on its own counter. -/
theorem piece :
    CoupledRefS R Set.univ Set.univ (atom incY Set.univ : K ℕ) (atom incX Set.univ) := by
  refine .of_coupledRef (CoupledRef.atom ?_ fun _ _ => trivial)
  rintro ⟨⟨c, a⟩, ⟨c', a'⟩⟩ ⟨h, hca, hca'⟩
  change c' = c + 2 at h
  change c = 2 * a at hca
  change c' = 2 * a' at hca'
  change a' = a + 1
  omega

/-- The simulation of the whole: an abstract counter moves only with its concrete one. -/
def G : Set (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  {x | (x.1.1.1 = x.2.1.1 → x.1.2.1 = x.2.2.1) ∧ (x.1.1.2 = x.2.1.2 → x.1.2.2 = x.2.2.2)}

/-- **The two threads, refined piece by piece.** -/
example : CoupledRefS (K := K) (pieceCpl R R) G Set.univ
    (keep Prod.fst keepsSnd (atom incY Set.univ) ∥ keep Prod.snd keepsFst (atom incY Set.univ))
    (keep Prod.fst keepsSnd (atom incX Set.univ) ∥ keep Prod.snd keepsFst (atom incX Set.univ)) :=
  CoupledRefS.par_pieces (D := Obs.Cmd (Obs.Flagged.fails (Obs.Runs ((ℕ × ℕ) × (ℕ × ℕ))
      Obs.Agent2))) piece piece
    (fun _ hx => ⟨trivial, hx.1.2 hx.2⟩) (fun _ hx => ⟨trivial, hx.1.1 hx.2⟩)
    (fun _ _ => trivial) (fun _ _ => trivial)

end RGAlgebraTest.CoupledRefFrame

/-- Runs satisfy the law that immediate aborts have no boundary, so the bridges taking
guarantees apply to them. -/
example : ImmediateAborts (Obs.Cmd (Obs.Flagged.fails (Obs.Runs ℕ Obs.Agent))) := inferInstance
