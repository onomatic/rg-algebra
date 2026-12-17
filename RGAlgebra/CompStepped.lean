import RGAlgebra.Stepped
import RGAlgebra.RGWp

/-!
# Programs that take a step before they return

Data refinement composes function by function when each concrete function's summary records that
it takes a program step before it returns (`RGAlgebra.ImplementsC.of_transport_stepped_hidden`).
For a specification that is part of its definition; for a program it is a fact about the
program, and this file proves it from the program's structure.

A program is *stepped* (`Comp.Stepped`) when every one of its runs, returning or not, is a stepped
run; it does not abort (`Comp.NoAbort`) when every one of its runs is one of `chaos`. Programs
built from atomic steps abort only where a specification would, so both are properties of the
program text:

* an atomic step is stepped and does not abort (`stepped_atomic`, `noAbort_atomic`);
* returning at once does not abort (`noAbort_pure`);
* a stepped program followed by one that does not abort is stepped, and so is one that does not
  abort followed by a stepped one (`Stepped.bind_left`, `Stepped.bind_right`); programs that do
  not abort compose (`NoAbort.bind`).

Then a triple and stepping give the stepped summary, by idempotence of weak conjunction: each run
returning `b` is within the specification and is stepped, so within both
(`RGAlgebra.Comp.Stepped.ret_le_rgt_conj`, with the presheaf layer's data refinement).

## Main results

* `stepped_atomic`, `noAbort_atomic`, `noAbort_pure`.
* `Stepped.bind_left`, `Stepped.bind_right`, `NoAbort.bind`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

namespace Comp

variable {β γ : Type}

variable (α) in
/-- Every run of the program, returning or not, is a stepped run. -/
def Stepped (m : Comp C β) : Prop := m.div ≤ stepped C α ∧ ∀ b, m.ret b ≤ stepped C α

/-- Every run of the program is one of `chaos`: it does not abort. -/
def NoAbort (m : Comp C β) : Prop := m.div ≤ chaos ∧ ∀ b, m.ret b ≤ chaos

theorem Stepped.noAbort {m : Comp C β} (h : Stepped α m) : NoAbort m :=
  ⟨h.1.trans stepped_le_chaos, fun b => (h.2 b).trans stepped_le_chaos⟩

/-- An atomic step is stepped. -/
theorem stepped_atomic (f : α → γ × α) : Stepped α (Comp.atomic f : Comp C γ) := by
  unfold Comp.atomic
  refine ⟨iSup_le fun a => stepped_seq_le bot_le |>.trans' (seq_mono_left
    (pstep_le_stepped _) _), fun b => sup_le (pstep_le_stepped _) (iSup_le fun a => ?_)⟩
  exact (seq_mono_left (pstep_le_stepped _) _).trans (stepped_seq_le bot_le)

theorem noAbort_atomic (f : α → γ × α) : NoAbort (Comp.atomic f : Comp C γ) :=
  (stepped_atomic f).noAbort

variable (α) in
include α in
/-- Returning at once does not abort. -/
theorem noAbort_pure (b : β) : NoAbort (pure b : Comp C β) := by
  refine ⟨bot_le, fun b' => ?_⟩
  rw [pure_ret]
  exact iSup_le fun _ => nil_le_chaos α

/-- A stepped program followed by one that does not abort is stepped. -/
theorem Stepped.bind_left {m : Comp C β} {k : β → Comp C γ} (hm : Stepped α m)
    (hk : ∀ b, NoAbort (k b)) : Stepped α (m >>= k) := by
  refine ⟨?_, fun c => ?_⟩
  · rw [bind_div]
    exact sup_le hm.1 (iSup_le fun b => (seq_mono (hm.2 b) (hk b).1).trans
      (stepped_seq_le le_rfl))
  · rw [bind_ret]
    exact sup_le hm.1 (iSup_le fun b => (seq_mono (hm.2 b) ((hk b).2 c)).trans
      (stepped_seq_le le_rfl))

/-- A program that does not abort followed by a stepped one is stepped. -/
theorem Stepped.bind_right {m : Comp C β} {k : β → Comp C γ} (hm : NoAbort m)
    (hk : ∀ b, Stepped α (k b)) : Stepped α (m >>= k) := by
  have hdiv : m.div ≤ stepped C α := by
    rw [← div_seq m ⊥]
    exact (seq_mono_left hm.1 _).trans chaos_seq_bot_le_stepped
  refine ⟨?_, fun c => ?_⟩
  · rw [bind_div]
    exact sup_le hdiv (iSup_le fun b => (seq_mono (hm.2 b) (hk b).1).trans chaos_seq_stepped_le)
  · rw [bind_ret]
    exact sup_le hdiv (iSup_le fun b => (seq_mono (hm.2 b) ((hk b).2 c)).trans
      chaos_seq_stepped_le)

variable (α) in
include α in
/-- Programs that do not abort compose. -/
theorem NoAbort.bind {m : Comp C β} {k : β → Comp C γ} (hm : NoAbort m)
    (hk : ∀ b, NoAbort (k b)) : NoAbort (m >>= k) := by
  refine ⟨?_, fun c => ?_⟩
  · rw [bind_div]
    exact sup_le hm.1 (iSup_le fun b => (seq_mono (hm.2 b) (hk b).1).trans
      (chaos_seq_chaos α).le)
  · rw [bind_ret]
    exact sup_le hm.1 (iSup_le fun b => (seq_mono (hm.2 b) ((hk b).2 c)).trans
      (chaos_seq_chaos α).le)

end Comp

end RGAlgebra
