import RGAlgebra.IterSync

/-!
# Assertions and tests under synchronisation

Following `AbstractTests/Assertions.thy` and `AbstractTests/Test_Commands.thy` of the Isabelle
rg-algebra development.

An assertion `assert p` continues if `p` holds and aborts otherwise. It is the right adjoint of
the test: `d ≤ assert p ⨾ c ↔ τ p ⨾ d ≤ c` (`le_assert_seq_iff`).

Under `∥` and `⋒`, tests meet (`test_par_test`, `test_conj_test`), a test in front of one side
moves to the front when the other side is strict for magic (`par_test_seq`, `conj_test_seq`),
and a test at the end of one side moves to the end (`par_seq_test`, `conj_seq_test`). The last
needs no strictness: both sides end together, so a final test of one is a final test of both.
It is derived from abort-strictness through `nil ∥ assert p = assert p`. Rely-guarantee
specifications are strict for magic, so tests pass through them (`rgSpec_conj_test_seq`).

## Main results

* `le_assert_seq_iff` : assertions are right adjoint to tests.
* `test_par_test`, `test_conj_test` : tests synchronise by meeting.
* `par_seq_test`, `conj_seq_test` : a final test of one side is a final test of both.
* `rgSpec_par_test_seq`, `rgSpec_conj_test_seq` : tests pass into specifications.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-! ### Tests -/

theorem test_seq_compl (p : Set α) : (τ p : C) ⨾ τ pᶜ = ⊥ := by
  rw [test_seq, inf_compl_eq_bot, test_bot]

theorem test_sup_compl (p : Set α) : (τ p : C) ⊔ τ pᶜ = nil := by
  rw [← test_sup, sup_compl_eq_top, test_top]

theorem test_seq_bot (p : Set α) : (τ p : C) ⨾ ⊥ = ⊥ :=
  le_bot_iff.mp (test_seq_le p ⊥)

theorem test_le_chaos (p : Set α) : (τ p : C) ≤ chaos := by
  rw [chaos_eq_iter (α := α)]
  exact (test_le_nil p).trans (nil_le_iter _)

/-! ### Assertions -/

theorem assert_seq_test (p : Set α) : (assert p : C) ⨾ τ p = assert p := by
  rw [assert_seq, test_idem, assert]

theorem test_seq_assert (p : Set α) : (τ p : C) ⨾ assert p = τ p := by
  rw [assert, seq_sup_right, test_idem, ← SeqAlgebra.seq_assoc, test_seq_compl, magic_seq,
    sup_bot_eq]

theorem nil_le_assert (p : Set α) : (nil : C) ≤ assert p := by
  rw [← test_sup_compl p, assert]
  exact sup_le_sup_left ((seq_nil _).symm.le.trans (seq_mono_right _ le_top)) _

theorem le_assert_seq (p : Set α) (c : C) : c ≤ assert p ⨾ c :=
  (nil_seq c).symm.le.trans (seq_mono_left (nil_le_assert p) c)

theorem le_seq_assert (p : Set α) (c : C) : c ≤ c ⨾ assert p :=
  (seq_nil c).symm.le.trans (seq_mono_right c (nil_le_assert p))

@[simp] theorem assert_univ : (assert Set.univ : C) = nil := by
  rw [assert, Set.compl_univ, ← Set.bot_eq_empty, test_bot, magic_seq, sup_bot_eq,
    ← Set.top_eq_univ, test_top]

@[simp] theorem assert_empty : (assert ∅ : C) = ⊤ := by
  rw [assert, Set.compl_empty, ← Set.top_eq_univ, test_top, nil_seq, sup_top_eq]

theorem assert_seq_assert (p q : Set α) : (assert p : C) ⨾ assert q = assert (p ∩ q) := by
  have hc : (τ (p ∩ qᶜ) : C) ⨾ ⊤ ⊔ τ pᶜ ⨾ ⊤ = τ (p ∩ q)ᶜ ⨾ ⊤ := by
    rw [← seq_sup_left, ← test_sup]
    congr 2
    ext x
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [assert_seq, assert, seq_sup_right, test_seq, ← SeqAlgebra.seq_assoc, test_seq, sup_assoc,
    show p ⊓ q = p ∩ q from rfl, show p ⊓ qᶜ = p ∩ qᶜ from rfl, hc, assert]

/-- Assertions are right adjoint to tests. -/
theorem le_assert_seq_iff {p : Set α} {c d : C} : d ≤ assert p ⨾ c ↔ τ p ⨾ d ≤ c := by
  constructor
  · intro h
    calc τ p ⨾ d ≤ τ p ⨾ (assert p ⨾ c) := seq_mono_right _ h
      _ = τ p ⨾ c := by rw [← SeqAlgebra.seq_assoc, test_seq_assert]
      _ ≤ c := test_seq_le p c
  · intro h
    rw [assert_seq]
    refine (le_test_seq_sup p d).trans (sup_le_sup_right ?_ _)
    calc τ p ⨾ d = τ p ⨾ (τ p ⨾ d) := by rw [← SeqAlgebra.seq_assoc, test_idem]
      _ ≤ τ p ⨾ c := seq_mono_right _ h

/-! ### Tests through `⋒` -/

theorem conj_bot_of_le_chaos {c : C} (h : c ≤ chaos) : c ⋒ ⊥ = ⊥ :=
  le_bot_iff.mp ((conj_mono h le_rfl).trans (chaos_conj ⊥).le)

/-- A test after `c ⋒` moves to the front when `c` is strict for magic. -/
theorem conj_test_seq {c : C} (h : c ⋒ ⊥ = ⊥) (p : Set α) (d : C) :
    c ⋒ (τ p ⨾ d) = τ p ⨾ (c ⋒ d) := by
  have hsplit : c ⋒ (τ p ⨾ d) = τ p ⨾ (c ⋒ (τ p ⨾ d)) ⊔ τ pᶜ ⨾ (c ⋒ (τ p ⨾ d)) := by
    rw [← seq_sup_left, test_sup_compl, nil_seq]
  have hp : τ p ⨾ (c ⋒ (τ p ⨾ d)) = τ p ⨾ (c ⋒ d) := by
    rw [Tests.test_seq_conj, ← SeqAlgebra.seq_assoc, test_seq, inf_idem, ← Tests.test_seq_conj]
  have hq : τ pᶜ ⨾ (c ⋒ (τ p ⨾ d)) = ⊥ := by
    rw [Tests.test_seq_conj, ← SeqAlgebra.seq_assoc, test_seq, compl_inf_self, test_bot,
      magic_seq]
    exact le_bot_iff.mp ((conj_mono (test_seq_le _ c) le_rfl).trans h.le)
  rw [hsplit, hp, hq, sup_bot_eq]

theorem nil_conj_bot (α : Type*) [Tests C (Set α)] [SyncSteps C α] : (nil : C) ⋒ ⊥ = ⊥ :=
  conj_bot_of_le_chaos (by rw [← test_top (C := C)]; exact test_le_chaos (α := α) _)

/-! ### Tests meet -/

theorem nil_par_test (p : Set α) : (nil : C) ∥ τ p = τ p := by
  have hn : (nil : C) ≤ skip := by rw [← test_top (C := C)]; exact test_le_skip _
  rw [← seq_nil (τ p : C), par_test_seq_of_le_skip hn, par_nil_nil]

theorem nil_conj_test (p : Set α) : (nil : C) ⋒ τ p = τ p := by
  rw [← seq_nil (τ p : C), conj_test_seq (nil_conj_bot α), conj_nil_nil]

theorem test_par_test (p q : Set α) : (τ p : C) ∥ τ q = τ (p ∩ q) := by
  rw [← seq_nil (τ q : C), par_test_seq_of_le_skip (test_le_skip p), par_comm, nil_par_test,
    test_seq]
  exact congrArg _ (Set.inter_comm q p)

theorem test_conj_test (p q : Set α) : (τ p : C) ⋒ τ q = τ (p ∩ q) := by
  rw [← seq_nil (τ q : C), conj_test_seq (conj_bot_of_le_chaos (test_le_chaos p)), conj_comm,
    nil_conj_test, test_seq]
  exact congrArg _ (Set.inter_comm q p)

/-- An initial test distributes into both sides of a weak conjunction, laxly. -/
theorem test_seq_conj_le (p : Set α) (c d : C) : τ p ⨾ (c ⋒ d) ≤ (τ p ⨾ c) ⋒ (τ p ⨾ d) := by
  conv_lhs => rw [← Set.inter_self p, ← test_conj_test]
  exact conj_seq_le _ _ _ _

/-! ### Assertions under synchronisation -/

theorem nil_par_assert (p : Set α) : (nil : C) ∥ assert p = assert p := by
  rw [assert, par_sup, nil_par_test]
  have hn : (nil : C) ≤ skip := by rw [← test_top (C := C)]; exact test_le_skip _
  rw [par_test_seq_of_le_skip hn, par_comm, abort_par]

theorem nil_conj_assert (p : Set α) : (nil : C) ⋒ assert p = assert p := by
  rw [assert, conj_sup, nil_conj_test, conj_test_seq (nil_conj_bot α), conj_abort]

/-! ### Final tests -/

/-- A final test of one side of `∥` is a final test of both: they end together. -/
theorem par_seq_test (c d : C) (p : Set α) : c ∥ (d ⨾ τ p) = (c ∥ d) ⨾ τ p := by
  have hX : (c ∥ (d ⨾ τ p)) ⨾ assert p ≤ c ∥ (d ⨾ τ p) :=
    calc (c ∥ (d ⨾ τ p)) ⨾ assert p = (c ∥ (d ⨾ τ p)) ⨾ (nil ∥ assert p) := by
          rw [nil_par_assert]
      _ ≤ (c ⨾ nil) ∥ (d ⨾ τ p ⨾ assert p) := seq_par_exchange _ _ _ _
      _ = c ∥ (d ⨾ τ p) := by rw [seq_nil, SeqAlgebra.seq_assoc d, test_seq_assert]
  have h₁ : c ∥ (d ⨾ τ p) = (c ∥ (d ⨾ τ p)) ⨾ assert p := le_antisymm (le_seq_assert p _) hX
  have hXp : c ∥ (d ⨾ τ p) = (c ∥ (d ⨾ τ p)) ⨾ τ p := by
    conv_lhs => rw [h₁, ← assert_seq_test, ← SeqAlgebra.seq_assoc, ← h₁]
  have hd : d ⨾ τ p ≤ d := (seq_mono_right d (test_le_nil p)).trans (seq_nil d).le
  refine le_antisymm (hXp.le.trans (seq_mono_left (par_mono_right c hd) _)) ?_
  calc (c ∥ d) ⨾ τ p = (c ∥ d) ⨾ (nil ∥ τ p) := by rw [nil_par_test]
    _ ≤ (c ⨾ nil) ∥ (d ⨾ τ p) := seq_par_exchange _ _ _ _
    _ = c ∥ (d ⨾ τ p) := by rw [seq_nil]

/-- A final test of one side of `⋒` is a final test of both. -/
theorem conj_seq_test (c d : C) (p : Set α) : c ⋒ (d ⨾ τ p) = (c ⋒ d) ⨾ τ p := by
  have hX : (c ⋒ (d ⨾ τ p)) ⨾ assert p ≤ c ⋒ (d ⨾ τ p) :=
    calc (c ⋒ (d ⨾ τ p)) ⨾ assert p = (c ⋒ (d ⨾ τ p)) ⨾ (nil ⋒ assert p) := by
          rw [nil_conj_assert]
      _ ≤ (c ⨾ nil) ⋒ (d ⨾ τ p ⨾ assert p) := seq_conj_exchange _ _ _ _
      _ = c ⋒ (d ⨾ τ p) := by rw [seq_nil, SeqAlgebra.seq_assoc d, test_seq_assert]
  have h₁ : c ⋒ (d ⨾ τ p) = (c ⋒ (d ⨾ τ p)) ⨾ assert p := le_antisymm (le_seq_assert p _) hX
  have hXp : c ⋒ (d ⨾ τ p) = (c ⋒ (d ⨾ τ p)) ⨾ τ p := by
    conv_lhs => rw [h₁, ← assert_seq_test, ← SeqAlgebra.seq_assoc, ← h₁]
  have hd : d ⨾ τ p ≤ d := (seq_mono_right d (test_le_nil p)).trans (seq_nil d).le
  refine le_antisymm (hXp.le.trans (seq_mono_left (conj_mono_right c hd) _)) ?_
  calc (c ⋒ d) ⨾ τ p = (c ⋒ d) ⨾ (nil ⋒ τ p) := by rw [nil_conj_test]
    _ ≤ (c ⨾ nil) ⋒ (d ⨾ τ p) := seq_conj_exchange _ _ _ _
    _ = c ⋒ (d ⨾ τ p) := by rw [seq_nil]

theorem seq_test_par_seq_test (c d : C) (p q : Set α) :
    (c ⨾ τ p) ∥ (d ⨾ τ q) = (c ∥ d) ⨾ τ (p ∩ q) := by
  rw [par_seq_test, par_comm, par_seq_test, SeqAlgebra.seq_assoc, test_seq, par_comm]
  rfl

theorem seq_test_conj_seq_test (c d : C) (p q : Set α) :
    (c ⨾ τ p) ⋒ (d ⨾ τ q) = (c ⋒ d) ⨾ τ (p ∩ q) := by
  rw [conj_seq_test, conj_comm, conj_seq_test, SeqAlgebra.seq_assoc, test_seq, conj_comm]
  rfl

/-! ### Tests pass into specifications -/

theorem atom_seq_conj_bot (g r : Set (α × α)) (c : C) : (atom g r ⨾ c) ⋒ ⊥ = ⊥ :=
  le_bot_iff.mp ((conj_mono_right _ (bot_le : (⊥ : C) ≤ nil)).trans
    (by rw [conj_comm, nil_conj_atom]))

/-- A specification is strict for magic under `∥`: it never aborts before a step. -/
theorem rgSpec_par_bot (r g : Set (α × α)) : (rgSpec r g : C) ∥ ⊥ = ⊥ := by
  have hn : (nil : C) ≤ skip := by rw [← test_top (C := C)]; exact test_le_skip _
  rw [rgSpec_unfold, par_sup_left, par_sup_left, par_bot_of_le_skip hn, atom_seq_par_bot,
    ← atom_empty, atom_seq_par_bot, sup_bot_eq, sup_bot_eq]

theorem rgSpec_conj_bot (r g : Set (α × α)) : (rgSpec r g : C) ⋒ ⊥ = ⊥ := by
  rw [rgSpec_unfold, conj_sup_left, conj_sup_left, nil_conj_bot α, atom_seq_conj_bot,
    ← atom_empty, atom_seq_conj_bot, sup_bot_eq, sup_bot_eq]

theorem rgSpec_par_test_seq (r g : Set (α × α)) (p : Set α) (d : C) :
    rgSpec r g ∥ (τ p ⨾ d) = τ p ⨾ (rgSpec r g ∥ d) :=
  par_test_seq (rgSpec_par_bot r g) p d

/-- A precondition passes into a rely (Isabelle's `test_pre_rely`). -/
theorem rgSpec_conj_test_seq (r g : Set (α × α)) (p : Set α) (d : C) :
    rgSpec r g ⋒ (τ p ⨾ d) = τ p ⨾ (rgSpec r g ⋒ d) :=
  conj_test_seq (rgSpec_conj_bot r g) p d

end RGAlgebra
