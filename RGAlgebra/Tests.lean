import RGAlgebra.Basic

/-!
# Tests

Tests embed a complete Boolean algebra of predicates `P` into commands, below `nil`. A test
`τ p` terminates immediately if `p` holds, and is infeasible otherwise.

Tests preserve choice (`test_sSup`), conjunction of predicates is sequential composition of
tests (`test_seq`), and a test before a parallel composition or a weak conjunction can be
pushed into both sides, since tests take no time.
-/

namespace RGAlgebra

open SeqAlgebra RelyGuaranteeAlgebra

/-- Tests from predicates `P`, for a sequential algebra. -/
class SeqTests (C : Type*) [SeqAlgebra C] (P : outParam Type*)
    [CompleteBooleanAlgebra P] where
  /-- The test for a predicate. -/
  test : P → C
  test_sSup (S : Set P) : test (sSup S) = ⨆ p ∈ S, test p
  test_top : test ⊤ = SeqAlgebra.nil
  test_seq (p q : P) : SeqAlgebra.seq (test p) (test q) = test (p ⊓ q)

/-- Tests in a rely-guarantee algebra: a test before a parallel composition or weak
conjunction distributes into both sides. -/
class Tests (C : Type*) [RelyGuaranteeAlgebra C] (P : outParam Type*)
    [CompleteBooleanAlgebra P] extends SeqTests C P where
  test_seq_par (p : P) (c d : C) : test p ⨾ (c ∥ d) = (test p ⨾ c) ∥ (test p ⨾ d)
  test_seq_conj (p : P) (c d : C) : test p ⨾ (c ⋒ d) = (test p ⨾ c) ⋒ (test p ⨾ d)

open SeqTests

@[inherit_doc] scoped notation "τ" => SeqTests.test

variable {C P : Type*} [SeqAlgebra C] [CompleteBooleanAlgebra P] [SeqTests C P]

/-- The false test is magic. -/
@[simp] theorem test_bot : (τ (⊥ : P) : C) = ⊥ := by
  rw [← sSup_empty, test_sSup]
  simp

theorem test_sup (p q : P) : (τ (p ⊔ q) : C) = τ p ⊔ τ q := by
  rw [← sSup_pair, test_sSup, iSup_pair]

@[gcongr] theorem test_mono {p q : P} (h : p ≤ q) : (τ p : C) ≤ τ q := by
  rw [← sup_of_le_right h, test_sup]
  exact le_sup_left

/-- Tests lie below `nil`. -/
theorem test_le_nil (p : P) : (τ p : C) ≤ nil := by
  rw [← test_top (C := C)]
  exact test_mono le_top

/-- Tests are idempotent. -/
theorem test_idem (p : P) : (τ p : C) ⨾ τ p = τ p := by rw [test_seq, inf_idem]

/-- Tests commute. -/
theorem test_comm (p q : P) : (τ p : C) ⨾ τ q = τ q ⨾ τ p := by
  rw [test_seq, test_seq, inf_comm]

/-- A test refines `nil`, so it can only remove behaviours. -/
theorem test_seq_le (p : P) (c : C) : (τ p : C) ⨾ c ≤ c := by
  calc (τ p : C) ⨾ c ≤ nil ⨾ c := seq_mono_left (test_le_nil p) c
    _ = c := nil_seq c

end RGAlgebra
