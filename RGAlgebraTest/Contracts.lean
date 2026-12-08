import RGAlgebra

/-!
# Contracts and nondeterminism inside programs

`rg_vcgen` on the statements of `RGAlgebra.Contracts`, on a counter: an assertion between steps,
an assumption, a method with its contract, code refining a contract and a program using it, a
binary choice and a choice of a value.
-/

namespace ContractsTest

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-- Add `k` to the counter, atomically. -/
noncomputable def add (k : ℕ) : Comp C Unit := Comp.atomic fun n => ((), n + k)

/-- Subtract `k`. -/
noncomputable def sub (k : ℕ) : Comp C Unit := Comp.atomic fun n => ((), n - k)

example : (do add 1; Comp.assertion {s : ℕ | 0 < s}; add 1 : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + 2} := by
  simp only [add]
  rg_vcgen with grind

example : (do Comp.assume {s : ℕ | 10 ≤ s}; sub 10 : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 + 10 = x.1} := by
  simp only [sub]
  rg_vcgen with grind

example (k : ℕ) : Comp.RGTriple (Set.diagonal ℕ) Set.univ {s | k ≤ s}
    (Comp.method {s | k ≤ s} (fun _ => {x | x.2 + k = x.1}) (sub k) : Comp C Unit)
    fun _ => Set.univ := by
  simp only [sub]
  rg_vcgen with grind

/-- The contract of `sub k`. -/
noncomputable abbrev subContract (k : ℕ) : Comp C Unit :=
  Comp.contract (Set.diagonal ℕ) Set.univ {s | k ≤ s} fun _ => {x | x.2 + k = x.1}

theorem sub_le (k : ℕ) : (sub k : Comp C Unit) ≤ subContract k := by
  simp only [sub]
  rg_vcgen with grind

theorem twice_contract (k : ℕ) : (do subContract k; subContract k : Comp C Unit) ≤
    Comp.contract (Set.diagonal ℕ) Set.univ {s | 2 * k ≤ s} fun _ => {x | x.2 + 2 * k = x.1} := by
  rg_vcgen with grind

example (k : ℕ) : (do sub k; sub k : Comp C Unit) ≤
    Comp.contract (Set.diagonal ℕ) Set.univ {s | 2 * k ≤ s} fun _ => {x | x.2 + 2 * k = x.1} :=
  (Comp.bind_mono (sub_le k) fun _ => sub_le k).trans (twice_contract k)

example : (Comp.choice (add 1) (add 2) : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.1 < x.2 ∧ x.2 ≤ x.1 + 2} := by
  simp only [add]
  rg_vcgen with grind

example : (do
      let k ← Comp.pick fun (s k : ℕ) => k ≤ s ∧ k % 2 = 0
      Comp.atomic fun _ => ((), k) : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 ≤ x.1 ∧ x.2 % 2 = 0} := by
  rg_vcgen with grind
  exact fun s => ⟨⟨0, Nat.zero_le s, rfl⟩, by grind⟩

end ContractsTest
