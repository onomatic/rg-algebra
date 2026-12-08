import RGAlgebra.Sync

/-!
# Atomic steps as a Boolean algebra, and meets

`SyncSteps` has atomic steps synchronise under parallel composition and weak conjunction, but
says nothing of the lattice meet, and nothing that recovers a relation from its step: `π` could
send every relation to `⊥`. Hayes's base algebra (the Isabelle locales `abstract_atomic_commands`
and `inf_atomic` of the rg-algebra development) has both:

* the atomic steps form a Boolean algebra, onto which `π` and `ε` are embeddings
  (`atom_inf`, `atom_le_atom`);
* the meet synchronises step by step, like `∥` and `⋒` (`inf_sync`), and `nil` meets no step
  (`nil_inf_atom`).

These are axioms about steps, not about liberation. They are a mixin (`AtomicSteps`), so that
results using them are marked.

## Main results

* `step_le_step_iff`, `env_le_env_iff`, `step_eq_bot_iff` : steps reflect inclusion, and only
  the empty relation is infeasible.
* `step_inf`, `env_inf`, `step_inf_env` : meets of steps.
* `atom_seq_of_le`, `atom_seq_of_le_iSup` : *pulling apart*. If a step-headed command refines a
  join of step-headed commands, it is the join of its overlaps with each, step by step:
  `atom g r ⨾ c = ⨆ i, atom (g ∩ G i) (r ∩ R i) ⨾ (c ⊓ d i)`.
* `step_seq_eq_bot_of_le_iSup` : so a step that no branch can take has no continuation. This
  is reflection *up to feasibility*: an inequality between commands constrains a step only
  where what follows it can go on.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

/-- Hayes's atomic-step axioms: the atomic steps form a Boolean algebra that `π` and `ε` embed
into, and the meet synchronises step by step. -/
class AtomicSteps (C α : Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] : Prop where
  /-- Meets of atomic steps (`atomic_inf`). -/
  atom_inf (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (atom g₁ r₁ : C) ⊓ atom g₂ r₂ = atom (g₁ ∩ g₂) (r₁ ∩ r₂)
  /-- Atomic steps reflect inclusion (`atomic_iso`). -/
  atom_le_atom {g₁ r₁ g₂ r₂ : Set (α × α)} :
    (atom g₁ r₁ : C) ≤ atom g₂ r₂ → g₁ ⊆ g₂ ∧ r₁ ⊆ r₂
  /-- The meet synchronises step by step (`atomic_pre_sync_atomic_pre` for `⊓`). -/
  inf_sync (g₁ r₁ g₂ r₂ : Set (α × α)) (c d : C) :
    (atom g₁ r₁ ⨾ c) ⊓ (atom g₂ r₂ ⨾ d) = (atom g₁ r₁ ⊓ atom g₂ r₂) ⨾ (c ⊓ d)
  /-- `nil` meets no step (`nil_sync_atomic_pre` for `⊓`). -/
  nil_inf_atom (g r : Set (α × α)) (c : C) : (nil : C) ⊓ (atom g r ⨾ c) = ⊥

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

theorem atom_step (g : Set (α × α)) : (atom g ∅ : C) = π g := by
  rw [atom, env_empty, sup_bot_eq]

theorem atom_empty_empty : (atom ∅ ∅ : C) = ⊥ := by
  rw [atom_empty, env_empty]

variable [AtomicSteps C α]

/-! ### Steps as a Boolean algebra -/

theorem step_le_step_iff {r s : Set (α × α)} : (π r : C) ≤ π s ↔ r ⊆ s := by
  refine ⟨fun h => ?_, step_mono⟩
  rw [← atom_step, ← atom_step] at h
  exact (AtomicSteps.atom_le_atom h).1

theorem env_le_env_iff {r s : Set (α × α)} : (ε r : C) ≤ ε s ↔ r ⊆ s := by
  refine ⟨fun h => ?_, env_mono⟩
  rw [← atom_empty, ← atom_empty] at h
  exact (AtomicSteps.atom_le_atom h).2

theorem step_eq_bot_iff {r : Set (α × α)} : (π r : C) = ⊥ ↔ r = ∅ := by
  refine ⟨fun h => ?_, fun h => h ▸ step_empty⟩
  rw [← step_empty (C := C)] at h
  exact Set.subset_empty_iff.mp (step_le_step_iff.mp h.le)

theorem step_inf (r s : Set (α × α)) : (π r : C) ⊓ π s = π (r ∩ s) := by
  rw [← atom_step, ← atom_step, AtomicSteps.atom_inf, Set.empty_inter, atom_step]

theorem env_inf (r s : Set (α × α)) : (ε r : C) ⊓ ε s = ε (r ∩ s) := by
  rw [← atom_empty, ← atom_empty, AtomicSteps.atom_inf, Set.empty_inter, atom_empty]

theorem step_inf_env (r s : Set (α × α)) : (π r : C) ⊓ ε s = ⊥ := by
  rw [← atom_step, ← atom_empty, AtomicSteps.atom_inf, Set.inter_empty, Set.empty_inter,
    atom_empty_empty]

/-! ### Pulling apart -/

/-- A step-headed command below another is their overlap, step by step. -/
theorem atom_seq_of_le {g₁ r₁ g₂ r₂ : Set (α × α)} {c d : C}
    (h : atom g₁ r₁ ⨾ c ≤ atom g₂ r₂ ⨾ d) :
    (atom g₁ r₁ : C) ⨾ c = atom (g₁ ∩ g₂) (r₁ ∩ r₂) ⨾ (c ⊓ d) := by
  rw [← inf_eq_left.mpr h, AtomicSteps.inf_sync, AtomicSteps.atom_inf]

/-- A step-headed command below a join of step-headed commands is the join of its overlaps
with each. -/
theorem atom_seq_of_le_iSup {ι : Sort*} {g r : Set (α × α)} {c : C}
    {G R : ι → Set (α × α)} {d : ι → C} (h : atom g r ⨾ c ≤ ⨆ i, atom (G i) (R i) ⨾ d i) :
    (atom g r : C) ⨾ c = ⨆ i, atom (g ∩ G i) (r ∩ R i) ⨾ (c ⊓ d i) := by
  rw [← inf_eq_left.mpr h, inf_iSup_eq]
  exact iSup_congr fun i => by rw [AtomicSteps.inf_sync, AtomicSteps.atom_inf]

theorem step_seq_of_le_iSup {ι : Sort*} {r : Set (α × α)} {c : C} {S : ι → Set (α × α)}
    {d : ι → C} (h : π r ⨾ c ≤ ⨆ i, π (S i) ⨾ d i) :
    (π r : C) ⨾ c = ⨆ i, π (r ∩ S i) ⨾ (c ⊓ d i) := by
  simp_rw [← atom_step (C := C)] at h ⊢
  rw [atom_seq_of_le_iSup h]
  simp only [Set.empty_inter]

/-- Reflection up to feasibility: a step that no branch can take has no continuation. -/
theorem step_seq_eq_bot_of_le_iSup {ι : Sort*} {r : Set (α × α)} {c : C}
    {S : ι → Set (α × α)} {d : ι → C} (hr : ∀ i, r ∩ S i = ∅)
    (h : π r ⨾ c ≤ ⨆ i, π (S i) ⨾ d i) : (π r : C) ⨾ c = ⊥ := by
  rw [step_seq_of_le_iSup h]
  simp [hr, step_empty]

end RGAlgebra
