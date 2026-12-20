import RGAlgebra.Hoare
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Atomic steps

Atomic program steps `π r`, one for each relation `r` on states, linked to tests by:

* `π` preserves choice (`step_sSup`);
* a test before a step restricts its initial states (`test_step`);
* a test after a step that already establishes it changes nothing (`step_test`).

The last is Hayes's equation 5 (`pgm_test_post`). It is deliberately weak: a test that a step
can fail is *not* absorbed into the step, so `π r ⨾ τ q` need not be `π (r ▷ q)`, and a step
followed by magic need not be magic.

From these alone, every step satisfies the triples its relation justifies
(`htriple_step`), so programs built from steps can be verified purely algebraically. Functions
give steps through their graphs (`fnRel`).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests

/-- Atomic program steps over states `α`. -/
class Steps (C : Type*) (α : outParam Type*) [SeqAlgebra C] [SeqTests C (Set α)] where
  /-- The atomic step for a relation between initial and final states. -/
  step : Set (α × α) → C
  step_sSup (S : Set (Set (α × α))) : step (sSup S) = ⨆ r ∈ S, step r
  test_step (p : Set α) (r : Set (α × α)) : τ p ⨾ step r = step {x | x ∈ r ∧ x.1 ∈ p}
  step_test (r : Set (α × α)) (q : Set α) :
    step {x | x ∈ r ∧ x.2 ∈ q} ⨾ τ q = step {x | x ∈ r ∧ x.2 ∈ q}

@[inherit_doc] scoped notation "π" => Steps.step

open Steps

/-- The relation of a function: its graph. -/
def fnRel {α : Type*} (f : α → α) : Set (α × α) := {x | x.2 = f x.1}

variable {C α : Type*} [SeqAlgebra C] [SeqTests C (Set α)] [Steps C α]

theorem step_union (r s : Set (α × α)) : (π (r ∪ s) : C) = π r ⊔ π s := by
  have := step_sSup (C := C) {r, s}
  rwa [Set.sSup_eq_sUnion, Set.sUnion_pair, iSup_pair] at this

@[gcongr] theorem step_mono {r s : Set (α × α)} (h : r ⊆ s) : (π r : C) ≤ π s := by
  rw [← Set.union_eq_right.mpr h, step_union]
  exact le_sup_left

/-- A test that a step establishes changes nothing. -/
theorem step_test_of {r : Set (α × α)} {q : Set α} (h : ∀ x ∈ r, x.2 ∈ q) :
    (π r : C) ⨾ τ q = π r := by
  have hr : {x | x ∈ r ∧ x.2 ∈ q} = r := Set.ext fun x => ⟨fun h' => h'.1, fun h' => ⟨h', h x h'⟩⟩
  rw [← hr, step_test]

/-- A test after a step splits it: the part that passes the test, and the part that is
stuck after its step. So a guard the step cannot pass leaves `π r ⨾ ⊥`, not `⊥`. -/
theorem step_seq_test (r : Set (α × α)) (p : Set α) :
    (π r : C) ⨾ τ p = π {x | x ∈ r ∧ x.2 ∈ p} ⊔ π {x | x ∈ r ∧ x.2 ∈ pᶜ} ⨾ ⊥ := by
  have hr : r = {x | x ∈ r ∧ x.2 ∈ p} ∪ {x | x ∈ r ∧ x.2 ∈ pᶜ} := by
    ext x
    by_cases h : x.2 ∈ p <;> simp [h]
  have hstuck : (π {x | x ∈ r ∧ x.2 ∈ pᶜ} : C) ⨾ τ p = π {x | x ∈ r ∧ x.2 ∈ pᶜ} ⨾ ⊥ :=
    calc (π {x | x ∈ r ∧ x.2 ∈ pᶜ} : C) ⨾ τ p
        = (π {x | x ∈ r ∧ x.2 ∈ pᶜ} ⨾ τ pᶜ) ⨾ τ p := by rw [step_test]
      _ = π {x | x ∈ r ∧ x.2 ∈ pᶜ} ⨾ ⊥
        := by rw [SeqAlgebra.seq_assoc, test_seq, compl_inf_self, test_bot]
  conv_lhs => rw [hr, step_union, seq_sup_left, step_test, hstuck]

/-- A step satisfies every triple its relation justifies. -/
theorem htriple_step {p q : Set α} {r : Set (α × α)} (h : ∀ x ∈ r, x.1 ∈ p → x.2 ∈ q) :
    HTriple p (π r : C) q := by
  unfold HTriple
  rw [test_step]
  have hq : ∀ x ∈ {x : α × α | x ∈ r ∧ x.1 ∈ p}, x.2 ∈ q := fun x hx => h x hx.1 hx.2
  rw [← step_test_of hq]
  exact seq_mono_left (step_mono (Set.sep_subset r _)) _

/-- A function step satisfies `{p} f {q}` when it maps `p`-states to `q`-states. -/
theorem htriple_fn {p q : Set α} {f : α → α} (h : ∀ s ∈ p, f s ∈ q) :
    HTriple p (π (fnRel f) : C) q :=
  htriple_step fun x hx hp => (show x.2 = f x.1 from hx) ▸ h _ hp

end RGAlgebra
