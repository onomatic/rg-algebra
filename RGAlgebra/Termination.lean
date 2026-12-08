import RGAlgebra.Assert

/-!
# Termination

`terminate` (Isabelle's `term`, `AbstractAtomicTest/Termination.thy`) takes finitely many
steps of either kind and then any number of environment steps: the program stops after
finitely many steps, though its environment may go on. Equivalently it is finitely many rounds
of "environment steps, then a program step", then environment steps (`terminate_eq`).

It never aborts (`terminate_le_chaos`), sequences to itself (`terminate_seq_terminate`), and
interleaves to itself (`terminate_par_terminate`): two threads that each take finitely many
program steps together take finitely many. Isabelle derives the last from the synchronisation
of iterated atoms; here it is by induction on the two counts of program steps, interleaving one
program step at a time (`skip_step_par_skip_step`). Both hold for program steps in any `g`
(`fiter_skip_step_seq`, `fiter_skip_step_par`), Isabelle's `term_par_term_generic`, which gives
the same for idling (`RGAlgebra.Idle`).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Termination: finitely many steps, then only environment steps. -/
def terminate : C := fiter (atom Set.univ Set.univ : C) ⨾ skip

/-- Finitely many rounds of environment steps and a program step, then environment steps. -/
theorem terminate_eq : (terminate : C) = fiter (skip ⨾ π Set.univ) ⨾ skip := by
  rw [terminate, atom, sup_comm, skip_eq (α := α), fiter_sup_seq_iter, fiter_leapfrog]

theorem skip_le_terminate : (skip : C) ≤ terminate :=
  (nil_seq skip).symm.le.trans (seq_mono_left (nil_le_fiter _) _)

theorem nil_le_terminate : (nil : C) ≤ terminate :=
  (by rw [← test_top (C := C)]; exact test_le_skip _ : (nil : C) ≤ skip).trans skip_le_terminate

theorem terminate_le_chaos : (terminate : C) ≤ chaos := by
  rw [chaos_eq_iter (α := α), terminate, skip_eq (α := α)]
  calc fiter (atom Set.univ Set.univ) ⨾ iter (ε Set.univ) ≤
        iter (atom Set.univ Set.univ) ⨾ iter (atom Set.univ Set.univ : C) :=
        seq_mono (fiter_le_iter _) (iter_mono (le_sup_right : (ε Set.univ : C) ≤ _ ⊔ _))
    _ = iter (atom Set.univ Set.univ) := iter_seq_iter _

theorem skip_seq_skip (α : Type*) [Tests C (Set α)] [SyncSteps C α] :
    (skip : C) ⨾ skip = skip := by
  rw [skip_eq (α := α)]
  exact iter_seq_iter _

/-- Finitely many rounds of environment steps and a program step in `g`, then environment steps,
twice over, is once over. -/
theorem fiter_skip_step_seq (g : Set (α × α)) :
    (fiter (skip ⨾ π g) ⨾ skip : C) ⨾ (fiter (skip ⨾ π g) ⨾ skip) = fiter (skip ⨾ π g) ⨾ skip := by
  have hss : (skip : C) ⨾ skip = skip := skip_seq_skip α
  have hsk : (skip : C) ⨾ (fiter (skip ⨾ π g) ⨾ skip) = fiter (skip ⨾ π g) ⨾ skip := by
    calc (skip : C) ⨾ (fiter (skip ⨾ π g) ⨾ skip) =
          skip ⨾ (skip ⊔ (skip ⨾ π g) ⨾ (fiter (skip ⨾ π g) ⨾ skip)) := by
          rw [← fiter_seq_unfold]
      _ = skip ⊔ (skip ⨾ π g) ⨾ (fiter (skip ⨾ π g) ⨾ skip) := by
          rw [seq_sup_right, hss, ← SeqAlgebra.seq_assoc skip (skip ⨾ π g),
            ← SeqAlgebra.seq_assoc skip skip, hss]
      _ = fiter (skip ⨾ π g) ⨾ skip := (fiter_seq_unfold _ _).symm
  rw [SeqAlgebra.seq_assoc (fiter (skip ⨾ π g)) skip, hsk, ← SeqAlgebra.seq_assoc, fiter_seq_fiter]

theorem terminate_seq_terminate : (terminate : C) ⨾ terminate = terminate := by
  rw [terminate_eq]
  exact fiter_skip_step_seq _

/-- Two threads each running environment steps and then a program step in `g`: the first program
step is one of theirs, and the other thread has not yet taken its step. -/
theorem skip_step_par_skip_step (g : Set (α × α)) (x y : C) :
    (skip ⨾ (π g ⨾ x)) ∥ (skip ⨾ (π g ⨾ y)) ≤
      skip ⨾ (π g ⨾ (x ∥ (skip ⨾ (π g ⨾ y))) ⊔ π g ⨾ ((skip ⨾ (π g ⨾ x)) ∥ y)) := by
  have hsync : ∀ (g₁ r₁ g₂ r₂ : Set (α × α)) (a b : C),
      (atom g₁ r₁ ⨾ a) ∥ (atom g₂ r₂ ⨾ b) =
        atom ((g₁ ∩ r₂) ∪ (g₂ ∩ r₁)) (r₁ ∩ r₂) ⨾ (a ∥ b) := fun _ _ _ _ _ _ => by
    rw [atom_par_sync, atom_par_atom]
  have hpp : ∀ a b : C, (π g ⨾ a) ∥ (π g ⨾ b) = ⊥ := fun a b => by
    rw [← atom_step (C := C) g, hsync]
    simp [atom_empty_empty]
  have hpe : ∀ a b : C, (π g ⨾ a) ∥ (ε Set.univ ⨾ b) = π g ⨾ (a ∥ b) :=
    fun a b => by
      rw [← atom_step (C := C) g, ← atom_empty (C := C) Set.univ, hsync]
      simp [atom_step]
  have hep : ∀ a b : C, (ε Set.univ ⨾ a) ∥ (π g ⨾ b) = π g ⨾ (a ∥ b) :=
    fun a b => by
      rw [← atom_step (C := C) g, ← atom_empty (C := C) Set.univ, hsync]
      simp [atom_step]
  have hee : ∀ a b : C, (ε Set.univ ⨾ a) ∥ (ε Set.univ ⨾ b) = ε Set.univ ⨾ (a ∥ b) :=
    fun a b => by
      rw [← atom_empty (C := C) Set.univ, hsync]
      simp
  rw [skip_eq (α := α)]
  refine iter_induct (le_of_eq ?_)
  conv_lhs => rw [iter_seq_unfold (ε Set.univ) (π g ⨾ x),
    iter_seq_unfold (ε Set.univ) (π g ⨾ y), par_sup_left, par_sup, par_sup, hpp, hpe,
    hep, hee, bot_sup_eq]
  rw [sup_assoc]

/-- Two threads each taking finitely many program steps in `g` together take finitely many. -/
theorem fiter_skip_step_par (g : Set (α × α)) :
    (fiter (skip ⨾ π g) ⨾ skip : C) ∥ (fiter (skip ⨾ π g) ⨾ skip) = fiter (skip ⨾ π g) ⨾ skip := by
  let T : ℕ → C := fun n => seqPow (skip ⨾ π g) n ⨾ skip
  have hT : ∀ n, T (n + 1) = skip ⨾ (π g ⨾ T n) := fun n => by
    simp only [T, seqPow_succ, SeqAlgebra.seq_assoc]
  have key : ∀ k m n, m + n = k → T m ∥ T n ≤ T (m + n) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro m n hk
      cases m with
      | zero => rw [Nat.zero_add]; simp only [T, seqPow_zero, nil_seq, skip_par, le_refl]
      | succ m =>
        cases n with
        | zero => simp only [T, seqPow_zero, nil_seq, par_skip, le_refl]
        | succ n =>
          have h₁ : T m ∥ T (n + 1) ≤ T (m + n + 1) := ih _ (by omega) m (n + 1) rfl
          have h₂ : T (m + 1) ∥ T n ≤ T (m + n + 1) :=
            (ih _ (by omega) (m + 1) n rfl).trans_eq (by rw [Nat.add_right_comm])
          rw [hT m, hT n]
          refine (skip_step_par_skip_step g _ _).trans ?_
          rw [← hT m, ← hT n, show m + 1 + (n + 1) = m + n + 1 + 1 by omega, hT (m + n + 1),
            ← seq_sup_right]
          exact seq_mono_right _ (seq_mono_right _ (sup_le h₁ h₂))
  have hterm : (fiter (skip ⨾ π g) ⨾ skip : C) = ⨆ n, T n := by
    rw [fiter_eq_iSup, seq_iSup_left]
  refine le_antisymm ?_ ((par_skip _).symm.le.trans (par_mono_right _
    ((nil_seq skip).symm.le.trans (seq_mono_left (nil_le_fiter _) _))))
  rw [hterm, iSup_par]
  refine iSup_le fun m => ?_
  rw [par_iSup]
  exact iSup_le fun n => (key _ m n rfl).trans (le_iSup T (m + n))

theorem terminate_par_terminate : (terminate : C) ∥ terminate = terminate := by
  rw [terminate_eq]
  exact fiter_skip_step_par _

theorem terminate_par_seq_le (c d : C) :
    (terminate ∥ c) ⨾ (terminate ∥ d) ≤ terminate ∥ (c ⨾ d) :=
  (seq_par_exchange _ _ _ _).trans_eq (by rw [terminate_seq_terminate])

theorem terminate_conj_seq_le (c d : C) :
    (terminate ⋒ c) ⨾ (terminate ⋒ d) ≤ terminate ⋒ (c ⨾ d) :=
  (seq_conj_exchange _ _ _ _).trans_eq (by rw [terminate_seq_terminate])

end RGAlgebra
