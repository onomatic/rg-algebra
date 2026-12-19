import RGAlgebra
import Obs

/-!
# Notation

Each notation parses to its definition and prints back as written.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SyncSteps Presheaf

namespace RGAlgebraTest.Notation

abbrev K (σ : Type) := Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))

variable (c d : K ℕ) (p q : Set ℕ) (r g : Set (ℕ × ℕ)) (m : Comp (K ℕ) Unit)

/-- info: τ p ⨾ c ^ω ⨾ d ^* ⨾ c ^∞ : K ℕ -/
#guard_msgs in
#check (τ p ⨾ c ^ω ⨾ d ^* ⨾ c ^∞ : K ℕ)
/-- info: atom g r ^ω ⨾ c : K ℕ -/
#guard_msgs in
#check atom g r ^ω ⨾ c
/-- info: ⦃p⦄ τ p ⨾ c ⦃q⦄ : Prop -/
#guard_msgs in
#check ⦃p⦄ τ p ⨾ c ⦃q⦄
/-- info: ⦃p⦄ c ⦃q⦄ : Prop -/
#guard_msgs in
#check HTriple p c q
/-- info: ⦃p⦄ m ⦃b, q ∩ {s | s = 0 ∨ b = ()}⦄ : Prop -/
#guard_msgs in
#check ⦃p⦄ m ⦃b, q ∩ {s | s = 0 ∨ b = ()}⦄
example : (rgt r g r : K ℕ) = guar g ⋒ rely r ⋒ ⟦r⟧ := rfl
/-- info: rely r ⋒ guar g ⋒ ⟦{x | x.2 = x.1 + 1}⟧ : K ℕ -/
#guard_msgs in
#check (rely r ⋒ guar g ⋒ ⟦{x | x.2 = x.1 + 1}⟧ : K ℕ)
/-- info: ⟦{x | x.2 = x.1}⟧ : K ℕ -/
#guard_msgs in
#check (⟦{x | x.2 = x.1}⟧ : K ℕ)
/-- info: ⟦m⟧ : K ℕ -/
#guard_msgs in
#check ⟦m⟧
/-- info: ⟦m⟧ : K ℕ -/
#guard_msgs in
#check m.run
/-- info: c ⊩ guar (g ∪ r) : Prop -/
#guard_msgs in
#check c ⊩ guar (g ∪ r)
/-- info: c ≤[Set.univ] d : Prop -/
#guard_msgs in
#check c ≤[(Set.univ : Set (ℕ × ℕ))] d
/-- info: c ≤[Set.univ; Set.univ, Set.univ] d : Prop -/
#guard_msgs in
#check c ≤[(Set.univ : Set (ℕ × ℕ)); Set.univ, Set.univ] d
/-- info: c ≤ᵥ[p] d : Prop -/
#guard_msgs in
#check c ≤ᵥ[p] d
/-- info: ⟪p ▸ c⟫ (hiddenLens ℕ) : K Unit -/
#guard_msgs in
#check ⟪p ▸ c⟫ (hiddenLens ℕ)
/-- info: ⟪p ▸ c ∥ d⟫ (hiddenLens ℕ) ≤ ⟪q ▸ d⟫ (hiddenLens ℕ) : Prop -/
#guard_msgs in
#check ⟪p ▸ c ∥ d⟫ (hiddenLens ℕ) ≤ ⟪q ▸ d⟫ (hiddenLens ℕ)
/-- info: ⟪p ▸ c⟫ (hiddenLens ℕ) ≤ ⟪q ▸ d⟫ (hiddenLens ℕ) : Prop -/
#guard_msgs in
#check (block (hiddenLens ℕ) p c ≤ block (hiddenLens ℕ) q d)
/-- info: ⟪p ▸ m⟫ (hiddenLens ℕ) ≤ ⟪q ▸ m⟫ (hiddenLens ℕ) : Prop -/
#guard_msgs in
#check ⟪p ▸ m⟫ (hiddenLens ℕ) ≤ ⟪q ▸ m⟫ (hiddenLens ℕ)

open Comp in
/-- info: ⟦m ∥ m⟧ : K ℕ -/
#guard_msgs in
#check ⟦m ∥ m⟧

section Lib
variable {C α V : Type} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α] [Vars α V]
  [LiberationJunction C α V] (x y : V) (c : C) (i : Set α)
/-- info: 𝔼 x c : C -/
#guard_msgs in
#check 𝔼 x c
/-- info: local x, c : C -/
#guard_msgs in
#check local x, c
/-- info: var x, c : C -/
#guard_msgs in
#check var x, c
/-- info: hide y ∈ i, c ≤ 𝔼 y (hide x ∈ i, c) : Prop -/
#guard_msgs in
#check hide y ∈ i, c ≤ 𝔼 y (hide x ∈ i, c)
end Lib

end RGAlgebraTest.Notation
