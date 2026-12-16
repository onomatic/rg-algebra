import RGAlgebra.Sync
import RGAlgebra.AtomicSteps

/-!
# Guarantees, and running one alongside

A guarantee `guar H` never aborts: it stops, or takes an `H`-step and continues
(`guar_unfold`). It is closed under sequencing (`guar_seq_guar`), and contains environment
steps of any kind and program steps within `H`, so a step padded with environment steps
(`piece_le_guar`).

Running it alongside, `guar H ∥ ·` is computed in the algebra itself, step by step, from
`par_sync`:

* `guar H ∥ (atom g r ⨾ c) = atom (g ∪ (H ∩ r)) r ⨾ (guar H ∥ c)`: an environment step in `H`
  may become a program step of the whole (`guar_par_atom`); nothing else changes;
* tests pass through untouched (`guar_par_test`), and `guar H ∥ nil = nil`.

So `guar H ∥ ·` never blurs a test, nor turns a program step into an environment one: it is not
a liberation (`RGAlgebraArchive.GuarParLib`).

## Main results

* `guar_unfold`, `guar_seq_guar`, `iter_env_le_guar`, `step_le_guar`, `piece_le_guar`.
* `guar_par_nil`, `guar_par_atom`, `guar_par_test`, `guar_par_bot`, `guar_par_env`,
  `guar_par_step` : `guar H ∥ ·` step by step.
* `guar_par_guar` : `guar H ∥ guar H = guar H`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-! ### `P ∥ ·` step by step -/

/-- A guarantee never aborts: it stops, or takes a step and continues. -/
theorem guar_unfold (H : Set (α × α)) : (guar H : C) = nil ⊔ atom H Set.univ ⨾ guar H := by
  have := rgSpec_unfold (C := C) Set.univ H
  rwa [Set.compl_univ, env_empty, magic_seq, sup_bot_eq] at this

theorem guar_par_nil (H : Set (α × α)) : (guar H : C) ∥ nil = nil := by
  rw [guar_unfold, par_sup_left, par_nil_nil, par_comm (atom H Set.univ ⨾ guar H),
    nil_par_atom, sup_bot_eq]

/-- An environment step in `H` may be `P`'s. -/
theorem guar_par_atom (H g r : Set (α × α)) (c : C) :
    guar H ∥ (atom g r ⨾ c) = atom (g ∪ (H ∩ r)) r ⨾ (guar H ∥ c) := by
  conv_lhs => rw [guar_unfold]
  rw [par_sup_left, nil_par_atom, bot_sup_eq, atom_par_sync, atom_par_atom, Set.inter_univ,
    Set.univ_inter, Set.union_comm]

theorem guar_par_bot (H : Set (α × α)) : (guar H : C) ∥ ⊥ = ⊥ := by
  have h : (⊥ : C) = atom ∅ ∅ ⨾ ⊥ := by rw [atom_empty_empty, magic_seq]
  conv_lhs => rw [h, guar_par_atom]
  simp [atom_empty_empty]

/-- Tests pass through `P ∥ ·`: `P` is strict for magic. -/
theorem guar_par_test (H : Set (α × α)) (p : Set α) (c : C) :
    guar H ∥ (τ p ⨾ c) = τ p ⨾ (guar H ∥ c) :=
  par_test_seq (guar_par_bot H) p c

theorem guar_par_guar (H : Set (α × α)) : (guar H : C) ∥ guar H = guar H := by
  refine le_antisymm (le_rgSpec ?_) ?_
  · conv_lhs => rw [guar_unfold]
    rw [par_sup_left, par_sup, par_sup, par_nil_nil, nil_par_atom,
      par_comm (atom H Set.univ ⨾ guar H) nil, nil_par_atom, atom_par_sync, atom_par_atom]
    simp only [Set.inter_univ, Set.union_self, bot_sup_eq, sup_bot_eq]
    exact le_sup_of_le_left le_rfl
  · calc (guar H : C) = guar H ∥ skip := (par_skip _).symm
      _ ≤ guar H ∥ guar H := par_mono_right _ (skip_le_rgSpec _ _)

/-- An environment step in `H` alongside `P` may be either. -/
theorem guar_par_env {H H' : Set (α × α)} (hH : H' ⊆ H) : (guar H ∥ ε H' : C) = atom H' H' := by
  rw [← seq_nil (ε H'), ← atom_empty, guar_par_atom, guar_par_nil, seq_nil,
    Set.empty_union, Set.inter_eq_right.mpr hH]

/-- A program step stays a program step. -/
theorem guar_par_step (H H' : Set (α × α)) : (guar H ∥ π H' : C) = π H' := by
  conv_lhs => rw [← seq_nil (π H'), ← atom_step, guar_par_atom, guar_par_nil, seq_nil,
    Set.inter_empty, Set.union_empty, atom_step]

/-! ### Padded pieces lie within the havoc thread -/

section Guar

open Steps SyncSteps

variable {H a e : Set (α × α)}

/-- The havoc thread is closed under sequencing. -/
theorem guar_seq_guar (H : Set (α × α)) : (guar H : C) ⨾ guar H ≤ guar H := rgSpec_seq _ _

/-- Environment steps of any kind are within a guarantee. -/
theorem iter_env_le_guar (e H : Set (α × α)) : (iter (ε e) : C) ≤ guar H := by
  refine le_rgSpec ?_
  conv_lhs => rw [iter_unfold]
  refine sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_left (le_sup_of_le_right ?_))
  exact seq_mono_left ((env_mono (Set.subset_univ e)).trans le_sup_right) _

/-- A program step within `H` is within `guar H`. -/
theorem step_le_guar (h : a ⊆ H) : (π a : C) ≤ guar H := by
  calc (π a : C) = π a ⨾ nil := (seq_nil _).symm
    _ ≤ atom H Set.univ ⨾ guar H :=
        seq_mono (le_sup_of_le_left (step_mono h)) (nil_le_rgSpec _ _)
    _ ≤ guar H := by
        conv_rhs => rw [guar, rgSpec_unfold]
        exact le_sup_of_le_left le_sup_right

/-- A piece padded with environment steps is within `guar H` when its step is. -/
theorem piece_le_guar (e : Set (α × α)) (h : a ⊆ H) :
    (iter (ε e) ⨾ π a ⨾ iter (ε e) : C) ≤ guar H :=
  (seq_mono (seq_mono (iter_env_le_guar e H) (step_le_guar h)) (iter_env_le_guar e H)).trans
    ((seq_mono_left (guar_seq_guar H) _).trans (guar_seq_guar H))

end Guar


end RGAlgebra
