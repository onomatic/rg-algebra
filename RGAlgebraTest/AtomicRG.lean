import RGAlgebra.AtomicRG

/-!
# Atomic updates, step by step

Threads bumping a shared counter under a rely that only increases it: each ends with the counter
at least one, and three of them in parallel (`Comp.parN`) do too.
-/

open RGAlgebra Comp

namespace RGAlgebraTest.AtomicRG

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-- The counter only increases. -/
def Up : Set (ℕ × ℕ) := {p | p.1 ≤ p.2}

theorem bump_rg :
    RGPTriple (relRTC Up) Up (Set.univ ∩ Set.univ) (Comp.update (· + 1) : Comp C Unit)
      fun _ => {s | 1 ≤ s} ∩ Set.univ :=
  RGPTriple.update (fun x (h : x.1 = x.2) => le_of_eq h) (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun x (hx : x.1 ≤ x.2) ⟨(h : 1 ≤ x.1), _⟩ => ⟨(le_trans h hx : 1 ≤ x.2), trivial⟩)
    (fun _ _ => trivial)
    (fun s _ => Nat.le_add_left 1 s) fun s _ => Nat.le_succ s

/-- Three threads bumping the counter, from anywhere, with nothing else running. -/
example : RGPTriple (parNRely 3 (fun _ => Up) 3) (parNGuar (fun _ => Up) 3)
    {s | ∀ j < 3, s ∈ Set.univ ∩ Set.univ}
    (Comp.parN (fun _ => (Comp.update (· + 1) : Comp C Unit)) 3)
    fun _ => {s | ∀ j < 3, s ∈ {s | 1 ≤ s} ∩ Set.univ} :=
  RGPTriple.parN (R := fun _ => relRTC Up) (fun _ _ => bump_rg)
    (fun _ _ x (h : x.1 = x.2) => subset_relRTC _ (le_of_eq h))
    (fun _ _ _ _ _ => subset_relRTC _) 3 le_rfl

end RGAlgebraTest.AtomicRG
