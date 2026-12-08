import RGAlgebra.GuarPar
import RGAlgebra.AtomicSteps

/-!
# Iterated atomic steps

`chaos` is any number of steps of either kind (`SyncSteps.chaos_eq`), so every guarantee is
below it, and below every rely: a guarantee may be introduced and a rely removed
(`guar_conj_le`, `le_rely_conj`). Nothing below chaos aborts, so it is strict for magic under
`∥` (`par_bot_of_le_chaos`).

Iterations of atomic steps synchronise step by step: `iter a ∥ iter b = iter (a ∥ b)`, and the
same for `⋒` and `⊓`. One direction is coinduction. The other splits `iter (a ∥ b)` into its
finite and infinite parts (`iter_isolation`); the finite part is induction, and the infinite
part needs the infinite runs of `a ∥ b` to be pairs of infinite runs of `a` and of `b`. That
cannot be proved by coinduction, since the greatest fixpoint is on the wrong side, so it is a
mixin (`InfiniteSync`, Hayes's `atomic_infiter_sync_refsto`). In a model with a unique fixpoint
for each step-headed unfolding it is immediate (`infiter_par_le_of`).

## Main results

* `chaos_par_bot`, `par_bot_of_le_chaos` : chaos is strict for magic under `∥`.
* `guar_conj_le`, `le_rely_conj` : introducing a guarantee, removing a rely.
* `iter_atom_par_iter`, `iter_atom_conj_iter`, `iter_atom_inf_iter` : iterated atoms
  synchronise.
* `guar_par_guar_union`, `guar_conj_guar` : guarantees combine.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

/-- The infinite runs of two synchronised atomic steps are synchronised infinite runs of each
(Hayes's `atomic_infiter_sync_refsto`), for `∥`, `⋒` and `⊓`. -/
class InfiniteSync (C α : Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] : Prop where
  infiter_par (g₁ r₁ g₂ r₂ : Set (α × α)) :
    infiter ((atom g₁ r₁ : C) ∥ atom g₂ r₂) ≤ infiter (atom g₁ r₁) ∥ infiter (atom g₂ r₂)
  infiter_conj (g₁ r₁ g₂ r₂ : Set (α × α)) :
    infiter ((atom g₁ r₁ : C) ⋒ atom g₂ r₂) ≤ infiter (atom g₁ r₁) ⋒ infiter (atom g₂ r₂)
  infiter_inf (g₁ r₁ g₂ r₂ : Set (α × α)) :
    infiter ((atom g₁ r₁ : C) ⊓ atom g₂ r₂) ≤ infiter (atom g₁ r₁) ⊓ infiter (atom g₂ r₂)

set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-! ### Chaos -/

theorem chaos_eq_iter : (chaos : C) = iter (atom Set.univ Set.univ) := chaos_eq

/-- Chaos is strict for magic under `∥`: it never aborts. -/
theorem chaos_par_bot (α : Type*) [Tests C (Set α)] [SyncSteps C α] : (chaos : C) ∥ ⊥ = ⊥ := by
  have hpow : ∀ n, seqPow (atom Set.univ Set.univ : C) n ∥ ⊥ = ⊥ := by
    intro n
    cases n with
    | zero => exact par_bot_of_le_skip (by rw [skip_eq (α := α)]; exact nil_le_iter _)
    | succ n => exact atom_seq_par_bot _ _ _
  refine le_bot_iff.mp ?_
  rw [chaos_eq_iter (α := α), iter_isolation, par_sup_left]
  refine sup_le ?_ ?_
  · rw [fiter_eq_iSup, par_comm, iSup, par_sSup _ (Set.range_nonempty _), iSup_range]
    exact iSup_le fun n => by rw [par_comm, hpow]
  · rw [infiter_unfold, atom_seq_par_bot]

theorem par_bot_of_le_chaos (α : Type*) [Tests C (Set α)] [SyncSteps C α] {c : C}
    (h : c ≤ chaos) : c ∥ ⊥ = ⊥ :=
  le_bot_iff.mp ((par_mono h le_rfl).trans (chaos_par_bot α).le)

theorem guar_eq_iter (g : Set (α × α)) : (guar g : C) = iter (atom g Set.univ) :=
  le_antisymm (le_iter (guar_unfold g).le) (le_rgSpec ((iter_unfold _).le.trans le_sup_left))

theorem guar_le_chaos (g : Set (α × α)) : (guar g : C) ≤ chaos := by
  rw [guar_eq_iter, chaos_eq_iter]
  exact iter_mono (atom_mono (Set.subset_univ _) subset_rfl)

/-- Introducing a guarantee refines. -/
theorem guar_conj_le (g : Set (α × α)) (c : C) : guar g ⋒ c ≤ c :=
  (conj_mono (guar_le_chaos g) le_rfl).trans (chaos_conj c).le

theorem chaos_le_rely (r : Set (α × α)) : (chaos : C) ≤ rely r := by
  refine le_rgSpec ?_
  calc (chaos : C) = nil ⊔ atom Set.univ Set.univ ⨾ chaos := by
        rw [chaos_eq_iter]
        exact iter_unfold _
    _ ≤ nil ⊔ atom Set.univ r ⨾ chaos ⊔ ε rᶜ ⨾ ⊤ :=
        sup_le (le_sup_of_le_left le_sup_left) (atom_seq_le (Set.subset_univ _) _)

/-- Removing a rely refines. -/
theorem le_rely_conj (r : Set (α × α)) (c : C) : c ≤ rely r ⋒ c :=
  (chaos_conj c).symm.le.trans (conj_mono (chaos_le_rely r) le_rfl)

/-! ### Infinite synchronisation from unique fixpoints -/

/-- If infinite iteration of `a ∥ b` is below everything it unfolds into (as when step-headed
unfoldings have unique fixpoints), the infinite-synchronisation axiom holds for `∥`. -/
theorem infiter_par_le_of {g₁ r₁ g₂ r₂ : Set (α × α)}
    (h : ∀ y : C, (atom g₁ r₁ ∥ atom g₂ r₂) ⨾ y ≤ y → infiter (atom g₁ r₁ ∥ atom g₂ r₂) ≤ y) :
    infiter (atom g₁ r₁ ∥ atom g₂ r₂ : C) ≤ infiter (atom g₁ r₁) ∥ infiter (atom g₂ r₂) :=
  h _ (by rw [← atom_par_sync, ← infiter_unfold, ← infiter_unfold])

theorem infiter_conj_le_of {g₁ r₁ g₂ r₂ : Set (α × α)}
    (h : ∀ y : C, (atom g₁ r₁ ⋒ atom g₂ r₂) ⨾ y ≤ y → infiter (atom g₁ r₁ ⋒ atom g₂ r₂) ≤ y) :
    infiter (atom g₁ r₁ ⋒ atom g₂ r₂ : C) ≤ infiter (atom g₁ r₁) ⋒ infiter (atom g₂ r₂) :=
  h _ (by rw [← atom_conj_sync, ← infiter_unfold, ← infiter_unfold])

theorem infiter_inf_le_of [AtomicSteps C α] {g₁ r₁ g₂ r₂ : Set (α × α)}
    (h : ∀ y : C, (atom g₁ r₁ ⊓ atom g₂ r₂) ⨾ y ≤ y → infiter (atom g₁ r₁ ⊓ atom g₂ r₂) ≤ y) :
    infiter (atom g₁ r₁ ⊓ atom g₂ r₂ : C) ≤ infiter (atom g₁ r₁) ⊓ infiter (atom g₂ r₂) :=
  h _ (by rw [← AtomicSteps.inf_sync, ← infiter_unfold, ← infiter_unfold])

/-! ### Iterated atoms synchronise -/

theorem atom_seq_iter_le (g r : Set (α × α)) : (atom g r : C) ⨾ iter (atom g r) ≤ iter (atom g r) :=
  le_sup_right.trans (iter_unfold _).ge

/-- One direction needs only coinduction. -/
theorem iter_atom_par_iter_le (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (iter (atom g₁ r₁) : C) ∥ iter (atom g₂ r₂) ≤ iter (atom g₁ r₁ ∥ atom g₂ r₂) := by
  refine le_iter (le_of_eq ?_)
  conv_lhs => rw [iter_unfold (atom g₁ r₁), iter_unfold (atom g₂ r₂)]
  rw [par_sup_left, par_sup, par_sup, par_nil_nil, nil_par_atom,
    par_comm (atom g₁ r₁ ⨾ _) nil, nil_par_atom, atom_par_sync]
  simp only [bot_sup_eq, sup_bot_eq]

/-- Chaos interleaves to itself. -/
theorem chaos_par_chaos (α : Type*) [Tests C (Set α)] [SyncSteps C α] :
    (chaos : C) ∥ chaos = chaos := by
  rw [chaos_eq_iter (α := α)]
  refine le_antisymm ((iter_atom_par_iter_le _ _ _ _).trans_eq ?_) ?_
  · rw [atom_par_atom]
    simp only [Set.inter_univ, Set.union_self]
  · calc iter (atom Set.univ Set.univ : C) = iter (atom Set.univ Set.univ) ∥ skip :=
          (par_skip _).symm
      _ ≤ _ := par_mono_right _ (by
          rw [skip_eq (α := α)]
          exact iter_mono (le_sup_right : (ε Set.univ : C) ≤ _ ⊔ _))

section InfiniteSync

variable [InfiniteSync C α]

theorem iter_atom_par_iter (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (iter (atom g₁ r₁) : C) ∥ iter (atom g₂ r₂) = iter (atom g₁ r₁ ∥ atom g₂ r₂) := by
  refine le_antisymm (iter_atom_par_iter_le _ _ _ _) ?_
  rw [iter_isolation (atom g₁ r₁ ∥ atom g₂ r₂)]
  refine sup_le (fiter_le (sup_le ?_ ?_)) ((InfiniteSync.infiter_par g₁ r₁ g₂ r₂).trans
    (par_mono (infiter_le_iter _) (infiter_le_iter _)))
  · exact par_nil_nil.symm.le.trans (par_mono (nil_le_iter _) (nil_le_iter _))
  · rw [← atom_par_sync]
    exact par_mono (atom_seq_iter_le g₁ r₁) (atom_seq_iter_le g₂ r₂)

theorem iter_atom_conj_iter (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (iter (atom g₁ r₁) : C) ⋒ iter (atom g₂ r₂) = iter (atom g₁ r₁ ⋒ atom g₂ r₂) := by
  refine le_antisymm (le_iter (le_of_eq ?_)) ?_
  · conv_lhs => rw [iter_unfold (atom g₁ r₁), iter_unfold (atom g₂ r₂)]
    rw [conj_sup_left, conj_sup, conj_sup, conj_nil_nil, nil_conj_atom,
      conj_comm (atom g₁ r₁ ⨾ _) nil, nil_conj_atom, atom_conj_sync]
    simp only [bot_sup_eq, sup_bot_eq]
  rw [iter_isolation (atom g₁ r₁ ⋒ atom g₂ r₂)]
  refine sup_le (fiter_le (sup_le ?_ ?_)) ((InfiniteSync.infiter_conj g₁ r₁ g₂ r₂).trans
    (conj_mono (infiter_le_iter _) (infiter_le_iter _)))
  · exact conj_nil_nil.symm.le.trans (conj_mono (nil_le_iter _) (nil_le_iter _))
  · rw [← atom_conj_sync]
    exact conj_mono (atom_seq_iter_le g₁ r₁) (atom_seq_iter_le g₂ r₂)

theorem iter_atom_inf_iter [AtomicSteps C α] (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (iter (atom g₁ r₁) : C) ⊓ iter (atom g₂ r₂) = iter (atom g₁ r₁ ⊓ atom g₂ r₂) := by
  refine le_antisymm (le_iter (le_of_eq ?_)) ?_
  · conv_lhs => rw [iter_unfold (atom g₁ r₁), iter_unfold (atom g₂ r₂)]
    rw [inf_sup_right, inf_sup_left, inf_sup_left, inf_idem, AtomicSteps.nil_inf_atom,
      inf_comm (atom g₁ r₁ ⨾ _) nil, AtomicSteps.nil_inf_atom, AtomicSteps.inf_sync]
    simp only [bot_sup_eq, sup_bot_eq]
  rw [iter_isolation (atom g₁ r₁ ⊓ atom g₂ r₂)]
  refine sup_le (fiter_le (sup_le ?_ ?_)) ((InfiniteSync.infiter_inf g₁ r₁ g₂ r₂).trans
    (inf_le_inf (infiter_le_iter _) (infiter_le_iter _)))
  · exact le_inf (nil_le_iter _) (nil_le_iter _)
  · rw [← AtomicSteps.inf_sync]
    exact inf_le_inf (atom_seq_iter_le g₁ r₁) (atom_seq_iter_le g₂ r₂)

/-- Guarantees interleave into their union. -/
theorem guar_par_guar_union (g₁ g₂ : Set (α × α)) :
    (guar g₁ : C) ∥ guar g₂ = guar (g₁ ∪ g₂) := by
  rw [guar_eq_iter, guar_eq_iter, guar_eq_iter, iter_atom_par_iter, atom_par_atom]
  simp only [Set.inter_univ]

/-- Guarantees conjoin into their intersection. -/
theorem guar_conj_guar (g₁ g₂ : Set (α × α)) :
    (guar g₁ : C) ⋒ guar g₂ = guar (g₁ ∩ g₂) := by
  rw [guar_eq_iter, guar_eq_iter, guar_eq_iter, iter_atom_conj_iter, atom_conj_atom,
    Set.inter_self]

end InfiniteSync

end RGAlgebra
