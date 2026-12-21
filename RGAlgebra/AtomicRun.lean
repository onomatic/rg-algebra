import RGAlgebra.AtomicRG
import RGAlgebra.CompRun

/-!
# The runs of programs of atomic updates and tests

A program's runs are a command (`Comp.run`). For the programs of `RGAlgebra.AtomicRG` they are
padded steps: an update runs the step of its graph (`Comp.run_update`), a test with each outcome
the stuttering step where the condition has it (`Comp.check_eq`), and a spin loop runs failing
tests, then a passing one (`Comp.run_spinUntil_le`). So a refinement proved of these commands is
one of the programs themselves.

## Main definitions

* `Comp.updateRel f` : the steps of an update by `f`.
* `Comp.checkRel c b` : the steps of a test of `c` with outcome `b`.

## Main results

* `Comp.update_eq_cmd`, `Comp.run_update` : an update is the padded step of its graph.
* `Comp.check_eq` : a test is the padded step of its outcome.
* `Comp.run_spinUntil_eq`, `Comp.run_spinUntil_le` : a spin loop runs failing tests, then a
  passing one.
* `Comp.run_parN` : threads in parallel run in parallel.
-/

namespace RGAlgebra

open SeqAlgebra RelyGuaranteeAlgebra

namespace Comp

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- The steps of an update by `f`: its graph. -/
def updateRel (f : σ → σ) : Set (σ × σ) := {x | x.2 = f x.1}

/-- The steps of a test of `c` with outcome `b`: stuttering where `c` is `b`. -/
def checkRel (c : σ → Bool) (b : Bool) : Set (σ × σ) := {x | x.2 = x.1 ∧ c x.1 = b}

/-- An update is the padded step of its graph. -/
theorem update_eq_cmd (f : σ → σ) :
    (update f : Comp C Unit) = cmd (RGAlgebra.pstep (updateRel f)) := by
  unfold update atomic
  rw [spec_unit]
  congr 2
  ext x
  simp [updateRel, eq_comm]

theorem run_update (f : σ → σ) : (update f : Comp C Unit).run = RGAlgebra.pstep (updateRel f) := by
  rw [update_eq_cmd, cmd_run]

/-- A test is, for each outcome, the padded step where the condition has it. -/
theorem check_eq (c : σ → Bool) :
    (check c : Comp C Bool) = spec fun b => RGAlgebra.pstep (checkRel c b) := by
  unfold check atomic
  congr 2
  funext b
  congr 1
  ext x
  simp only [checkRel, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂.symm, h₁⟩, fun ⟨h₁, h₂⟩ => ⟨h₂, h₁.symm⟩⟩

/-- A spin loop runs tests that fail, then one that passes. -/
theorem run_spinUntil_eq (c : σ → Bool) :
    (spinUntil c : Comp C Unit).run = iter ((check c).ret false) ⨾ (check c).ret true := by
  unfold spinUntil loopUntil
  rw [run_bind_pure, run_forIn_unit_ret]
  simp only [bind_ret, iSup_bool_eq, ↓reduceIte, Bool.false_eq_true, pure_ret, pure_div,
    unit_self, seq_nil, bot_sup_eq, iSup_const]
  rw [unit_of_ne (by simp), unit_of_ne (by simp), ret_seq_bot, nil_seq, ret_seq_bot,
    ← sup_assoc, sup_idem, sup_eq_right.mpr (div_le_ret _ false), sup_comm (ret _ true),
    ← sup_assoc, sup_idem, sup_eq_right.mpr (div_le_ret _ true)]

/-- **A spin loop's runs** are failing tests' steps, then a passing test's: the runs a test
leaves unfinished are among them. -/
theorem run_spinUntil_le (c : σ → Bool) :
    (spinUntil c : Comp C Unit).run ≤
      iter (RGAlgebra.pstep (checkRel c false)) ⨾ RGAlgebra.pstep (checkRel c true) := by
  rw [run_spinUntil_eq, check_eq, spec_ret, spec_ret]
  set a : C := RGAlgebra.pstep (checkRel c false)
  set d : C := RGAlgebra.pstep (checkRel c true)
  set D : C := ⨆ b, RGAlgebra.pstep (checkRel c b) ⨾ ⊥
  set x : C := iter (a ⊔ D) ⨾ (d ⊔ D)
  have hDx : D ⨾ x = D := by simp only [D, seq_iSup_left, SeqAlgebra.seq_assoc, magic_seq]
  have hD : D ≤ d ⊔ a ⨾ x := iSup_le fun b => by
    cases b
    · exact le_sup_of_le_right (seq_mono_right _ bot_le)
    · exact le_sup_of_le_left (seq_bot_le _)
  refine iter_induct ?_
  calc x = (d ⊔ D) ⊔ (a ⊔ D) ⨾ x := by
        change iter (a ⊔ D) ⨾ (d ⊔ D) = _
        conv_lhs => rw [iter_unfold]
        rw [seq_sup_left, nil_seq, SeqAlgebra.seq_assoc]
    _ ≤ d ⊔ a ⨾ x := by
        rw [seq_sup_left, hDx]
        exact sup_le (sup_le le_sup_left hD) (sup_le le_sup_right hD)

/-- Threads in parallel run in parallel. -/
theorem run_parN (m : ℕ → Comp C Unit) (n : ℕ) :
    (parN m (n + 1)).run = (m n).run ∥ (parN m n).run := by
  rw [parN, run_bind_pure, run_par]

end Comp

end RGAlgebra
