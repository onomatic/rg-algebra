import RGAlgebra

/-!
# Refining a program whose assertions fail

A bounded counter: the abstract loop checks that the count is below `N`, then adds one. The
concrete loop keeps the count doubled, checks that it is below `2N`, then adds two. Once the
count reaches `N` both assertions fail, so both programs abort there, and nowhere else.

The refinement is proved program against program, by coupled refinement (`CoupledRef`), which
is a congruence: the assertion by the abstract one failing where the concrete one does
(`CoupledRef.assert_le`), the step by the abstract step, and the loop by the loop. With the
concrete program split into what it does without aborting and the runs after which it aborts
(`AbortSplit`), coupled refinement gives data refinement of the blocks
(`Implements.of_coupledRef`): the abstract block need abort only where the concrete one does.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Optics

namespace DataReifAssertExample

variable (N : ℕ)

/-- The coupling: the concrete count is the abstract one doubled. -/
def R : Set (ℕ × ℕ) := {x | x.1 = 2 * x.2}

/-- Add two, and add one. -/
def incY : Set (ℕ × ℕ) := {x | x.2 = x.1 + 2}
def incX : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, InfiniteSync (K σ) σ]
  [∀ σ, Subsystems (K σ) σ]

/-- Concrete: check the doubled count is below `2N`, then add two; any number of times, the
environment doing as it likes. -/
noncomputable def loopC : K ℕ := iter (assert {y | y < 2 * N} ⨾ atom incY Set.univ)

/-- Abstract: check the count is below `N`, then add one. -/
noncomputable def loopA : K ℕ := iter (assert {x | x < N} ⨾ atom incX Set.univ)

omit [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
/-- The loops, program against program: the assertions fail together, and each step adding two
is a step adding one. -/
theorem loop_coupledRef :
    CoupledRef (cplObs (hiddenLens ℕ) (hiddenLens ℕ) R) (loopC N : K ℕ) (loopA N) := by
  refine ((CoupledRef.assert_le ?_).seq
      (CoupledRef.atom (rc := Set.univ) (ra := Set.univ) ?_ fun _ _ => trivial)).iter
  · rintro ⟨c, a⟩ ⟨(hca : c = 2 * a), -⟩ (h : a < N)
    change c < 2 * N
    omega
  · rintro ⟨⟨c, a⟩, ⟨c', a'⟩⟩ ⟨(h : c' = c + 2), ⟨⟨hca, -⟩, ⟨hca', -⟩⟩⟩
    change c = 2 * a at hca
    change c' = 2 * a' at hca'
    change a' = a + 1
    omega

/-- **The doubled counter implements the counter**, assertions included: the concrete block
aborts exactly where the abstract one does. -/
theorem loop_implements :
    Implements (hiddenLens ℕ) {0} (loopC N : K ℕ) (hiddenLens ℕ) {0} (loopA N) := by
  refine Implements.of_coupledRef (hiddenLens ℕ) (hiddenLens ℕ) R (gD := incY)
    (fun _ _ _ h _ => h) ?_ ((AbortSplit.assert ℕ _).seq (AbortSplit.self _)).iter ?_ ?_ ?_
    (loop_coupledRef N)
  -- The concrete start is coupled to the abstract one.
  · rintro c rfl
    exact ⟨0, rfl, rfl, rfl⟩
  -- What the loop does without aborting takes steps adding two.
  · rw [guar_eq_iter]
    exact iter_mono (test_seq_le _ _)
  -- So do the runs after which it aborts.
  · rw [guar_eq_iter]
    calc _ ≤ iter (atom incY Set.univ) ⨾ (nil : K ℕ) := by
          refine seq_mono (iter_mono (test_seq_le _ _)) (sup_le (test_le_nil _) ?_)
          exact (seq_mono_right _ bot_le).trans ((seq_nil _).le.trans (test_le_nil _))
      _ = _ := seq_nil _
  -- Adding two keeps the count even.
  · rintro c c' (h : c' = c + 2) ⟨a, (hca : c = 2 * a), -⟩
    refine ⟨a + 1, ?_, rfl⟩
    change c' = 2 * (a + 1)
    omega

end DataReifAssertExample
