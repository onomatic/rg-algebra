import RGAlgebra.Liberation
import RGAlgebra.LibSpec
import RGAlgebra.AtomicSteps

/-!
# Running a havoc thread alongside: probes

`RGAlgebra.Liberation` computes liberation as `P ∥ L c`, with `L` left adjoint to `P ∥ ·`
relative to a class of remainders. Here `P = guar H` (say, `H` the steps that change only `x`),
and `P ∥ ·` is computed in the algebra itself, step by step, from `par_sync`:

* `P ∥ (atom g r ⨾ c) = atom (g ∪ (H ∩ r)) r ⨾ (P ∥ c)`: an environment step in `H` may become
  `P`'s, so a program step of the whole (`guar_par_atom`); nothing else changes;
* tests pass through untouched (`guar_par_test`), and `P ∥ nil = nil`.

So `P ∥ ·` never blurs a test on `x`, nor turns a program step into an environment one. All the
blurring a liberation needs must come from the choice of remainders, not from `∥`.

The least choice is the commands `P` already absorbs, `P ∥ a = a`. On these `P ∥ ·` is the
identity, so it preserves every meet, and the adjunction exists with no hypotheses
(`relAdj_absorb`): `L = P ∥ ·`. But the result is not a liberation. It adds interference by
`P` and nothing else, and it fails the cylindric law (20) (`not_isLiberation_guar_par`). The
witness is the algebraic form of `SepRG.ParLiberation.par_not_inf`: an environment step in `H`
and a program step in `H` have no meet, yet alongside `P` both contain the program step
(`guar_par_inf`).

## Main results

* `guar_unfold`, `guar_par_nil`, `guar_par_atom`, `guar_par_test`, `guar_par_bot` : `P ∥ ·`
  step by step.
* `guar_par_guar` : `P ∥ P = P`.
* `relAdj_absorb` : for any `P` with `skip ≤ P` and `P ∥ P ≤ P`, `P ∥ ·` is its own relative
  left adjoint on the commands it absorbs.
* `guar_par_inf` : `P ∥ ·` does not preserve the meet of `ε H'` and `π H'`.
* `not_isLiberation_guar_par` : so `guar H ∥ ·` fails law (20), when `H` is nonempty.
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

/-! ### The commands `P` absorbs -/

/-- On the commands it absorbs, `P ∥ ·` is the identity, so it is its own relative left
adjoint there. -/
theorem relAdj_absorb {P : C} (hskip : skip ≤ P) (hPP : P ∥ P ≤ P) :
    RelAdj P (fun a => P ∥ a = a) (P ∥ ·) := by
  have hle : ∀ c : C, c ≤ P ∥ c := fun c =>
    calc c = skip ∥ c := (skip_par c).symm
      _ ≤ P ∥ c := par_mono hskip le_rfl
  refine ⟨fun c => ?_, fun c a ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← par_assoc]
    exact le_antisymm (par_mono hPP le_rfl) (par_mono (hle P) le_rfl)
  · exact (hle c).trans (h.trans (hle a))
  · rw [ha] at h
    exact (par_mono_right P h).trans ha.le

/-! ### Not a liberation -/

/-- An environment step in `H` alongside `P` may be either. -/
theorem guar_par_env {H H' : Set (α × α)} (hH : H' ⊆ H) : (guar H ∥ ε H' : C) = atom H' H' := by
  rw [← seq_nil (ε H'), ← atom_empty, guar_par_atom, guar_par_nil, seq_nil,
    Set.empty_union, Set.inter_eq_right.mpr hH]

/-- A program step stays a program step. -/
theorem guar_par_step (H H' : Set (α × α)) : (guar H ∥ π H' : C) = π H' := by
  conv_lhs => rw [← seq_nil (π H'), ← atom_step, guar_par_atom, guar_par_nil, seq_nil,
    Set.inter_empty, Set.union_empty, atom_step]

section Atomic

variable [AtomicSteps C α] {H H' : Set (α × α)}

/-- `P ∥ ·` does not preserve meets: an environment and a program step in `H` have no meet,
yet alongside `P` both contain the program step. -/
theorem guar_par_inf (hH : H' ⊆ H) :
    (guar H ∥ ε H' : C) ⊓ guar H ∥ π H' = π H' ∧ (guar H ∥ (ε H' ⊓ π H') : C) = ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [guar_par_env hH, guar_par_step, ← atom_step, AtomicSteps.atom_inf, Set.inter_self,
      Set.inter_empty]
  · rw [inf_comm, step_inf_env, guar_par_bot]

/-- So running `guar H` alongside is not a liberation: it fails the cylindric law (20). -/
theorem not_isLiberation_guar_par (hne : H.Nonempty) :
    ¬ IsLiberation (fun c : C => guar H ∥ c) := by
  intro hE
  have h := hE.lib_inf (ε H) (π H)
  rw [guar_par_step, (guar_par_inf le_rfl).2, guar_par_env le_rfl, ← atom_step,
    AtomicSteps.atom_inf, Set.inter_self, Set.inter_empty, atom_step] at h
  exact hne.ne_empty (step_eq_bot_iff.mp h.symm)

end Atomic

end RGAlgebra
