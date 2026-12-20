import RGAlgebra.Presheaf.Subsystems

/-!
# Splitting off where a command aborts

A command aborts after some of its runs: an assertion that fails, a rely the environment
breaks. `AbortSplit c n a` splits `c` into `n`, what it does without aborting, and `a`, the runs
after which it aborts: `c` is within `n ⊔ a ⨾ ⊤`, and both `n` and `a ⨾ ⊤` are behaviours of
`c`. Unlike a bound on where `c` may abort, a split says exactly where it does, so a refinement
can ask the abstract program to abort there and nowhere else
(`RGAlgebra.Implements.of_split`).

Splits follow the structure of programs: an assertion splits into its test and the test's
complement (`AbortSplit.assert`), anything splits into itself and nothing (`AbortSplit.self`),
and splits compose by `⨾`, `⊔` and iteration.

## Main results

* `AbortSplit.self`, `AbortSplit.assert`.
* `AbortSplit.seq`, `AbortSplit.sup`, `AbortSplit.iter`, `AbortSplit.test_seq`.
* `AbortSplit.conj_iter_atom` : conjoining an environment constraint keeps a split, when it
  distributes over `⨾` (`Subsystems`).
-/

namespace RGAlgebra

universe v

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- `c` splits into `n`, what it does without aborting, and `a`, the runs after which it
aborts. -/
structure AbortSplit (c n a : C) : Prop where
  le : c ≤ n ⊔ a ⨾ ⊤
  run_le : n ≤ c
  abort_le : a ⨾ ⊤ ≤ c

/-- Anything splits into itself, aborting nowhere further. -/
theorem AbortSplit.self (c : C) : AbortSplit c c ⊥ :=
  ⟨le_sup_left, le_rfl, by rw [magic_seq]; exact bot_le⟩

omit [SyncSteps C α] in
variable (α) in
/-- An assertion continues where it holds, and aborts where it does not. -/
theorem AbortSplit.assert (p : Set α) : AbortSplit (assert p : C) (τ p) (τ pᶜ) :=
  ⟨le_rfl, le_sup_left, le_sup_right⟩

theorem AbortSplit.seq {c₁ c₂ n₁ n₂ a₁ a₂ : C} (h₁ : AbortSplit c₁ n₁ a₁)
    (h₂ : AbortSplit c₂ n₂ a₂) : AbortSplit (c₁ ⨾ c₂) (n₁ ⨾ n₂) (a₁ ⊔ n₁ ⨾ a₂) := by
  refine ⟨?_, seq_mono h₁.run_le h₂.run_le, ?_⟩
  · calc c₁ ⨾ c₂ ≤ (n₁ ⊔ a₁ ⨾ ⊤) ⨾ (n₂ ⊔ a₂ ⨾ ⊤) := seq_mono h₁.le h₂.le
      _ = n₁ ⨾ n₂ ⊔ n₁ ⨾ a₂ ⨾ ⊤ ⊔ a₁ ⨾ ⊤ := by
          rw [seq_sup_left, seq_sup_right, SeqAlgebra.seq_assoc a₁ ⊤, abort_seq,
            ← SeqAlgebra.seq_assoc n₁ a₂ ⊤]
      _ = n₁ ⨾ n₂ ⊔ (a₁ ⊔ n₁ ⨾ a₂) ⨾ ⊤ := by
          rw [seq_sup_left, sup_assoc, sup_comm (n₁ ⨾ a₂ ⨾ ⊤)]
  · rw [seq_sup_left]
    refine sup_le ?_ ?_
    · calc a₁ ⨾ ⊤ = a₁ ⨾ ⊤ ⨾ c₂ := by rw [SeqAlgebra.seq_assoc, abort_seq]
        _ ≤ c₁ ⨾ c₂ := seq_mono_left h₁.abort_le _
    · rw [SeqAlgebra.seq_assoc]
      exact seq_mono h₁.run_le h₂.abort_le

theorem AbortSplit.sup {c d n n' a a' : C} (h : AbortSplit c n a) (h' : AbortSplit d n' a') :
    AbortSplit (c ⊔ d) (n ⊔ n') (a ⊔ a') := by
  refine ⟨sup_le (h.le.trans (sup_le_sup le_sup_left (seq_mono_left le_sup_left _)))
    (h'.le.trans (sup_le_sup le_sup_right (seq_mono_left le_sup_right _))),
    sup_le_sup h.run_le h'.run_le, ?_⟩
  rw [seq_sup_left]
  exact sup_le_sup h.abort_le h'.abort_le

/-- An iteration does without aborting what its body does, any number of times; it aborts
after some of those, then an abort of the body. -/
theorem AbortSplit.iter {c n a : C} (h : AbortSplit c n a) :
    AbortSplit (iter c) (iter n) (iter n ⨾ a) := by
  refine ⟨?_, RGAlgebra.iter_mono h.run_le, ?_⟩
  · calc RGAlgebra.iter c ≤ RGAlgebra.iter (n ⊔ a ⨾ ⊤) := RGAlgebra.iter_mono h.le
      _ ≤ RGAlgebra.iter n ⨾ (nil ⊔ a ⨾ ⊤) := iter_sup_seq_abort_le n a
      _ = RGAlgebra.iter n ⊔ RGAlgebra.iter n ⨾ a ⨾ ⊤ := by
          rw [seq_sup_right, seq_nil, ← SeqAlgebra.seq_assoc]
  · calc RGAlgebra.iter n ⨾ a ⨾ ⊤ = RGAlgebra.iter n ⨾ (a ⨾ ⊤) := SeqAlgebra.seq_assoc _ _ _
      _ ≤ RGAlgebra.iter c ⨾ c := seq_mono (RGAlgebra.iter_mono h.run_le) h.abort_le
      _ ≤ RGAlgebra.iter c ⨾ RGAlgebra.iter c := seq_mono_right _ (le_iter_self c)
      _ = RGAlgebra.iter c := iter_seq_iter c

omit [SyncSteps C α] in
theorem AbortSplit.test_seq {c n a : C} (h : AbortSplit c n a) (p : Set α) :
    AbortSplit (τ p ⨾ c) (τ p ⨾ n) (τ p ⨾ a) := by
  have := (AbortSplit.self (τ p : C)).seq h
  rwa [bot_sup_eq] at this

/-- Conjoining an environment constraint, or any iterated atom, keeps a split: it distributes
over `⨾`, and is strict for abort. -/
theorem AbortSplit.conj_iter_atom [Subsystems.{v} C α] {c n a : C} (h : AbortSplit c n a)
    (g r : Set (α × α)) :
    AbortSplit (c ⋒ RGAlgebra.iter (atom g r)) (n ⋒ RGAlgebra.iter (atom g r))
      (a ⋒ RGAlgebra.iter (atom g r)) := by
  have key : (a ⨾ ⊤) ⋒ RGAlgebra.iter (atom g r) = (a ⋒ RGAlgebra.iter (atom g r)) ⨾ ⊤ := by
    rw [conj_comm, Subsystems.iter_atom_conj_seq, conj_abort, conj_comm]
  refine ⟨?_, conj_mono h.run_le le_rfl, ?_⟩
  · calc c ⋒ RGAlgebra.iter (atom g r)
        ≤ (n ⊔ a ⨾ ⊤) ⋒ RGAlgebra.iter (atom g r) := conj_mono h.le le_rfl
      _ = n ⋒ RGAlgebra.iter (atom g r) ⊔ (a ⋒ RGAlgebra.iter (atom g r)) ⨾ ⊤
        := by rw [conj_sup_left, key]
  · rw [← key]
    exact conj_mono h.abort_le le_rfl

end RGAlgebra
