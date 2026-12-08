import Obs.Sync
import RGAlgebra.AtomicSteps
import RGAlgebra.IterSync

/-!
# Atomic steps as a Boolean algebra

The meet of commands is the intersection of their lower sets, so step-headed commands meet step
by step like they do under `⋒`, without the abort clause (`Cmd.stepsCmd_seq_inf`): anything
below two step-headed observations has their common first step. A terminated single step lies in
a step command exactly when it is one of its steps (`Cmd.step_mem_stepsCmd_iff`), so step
commands reflect inclusion. Together these are Hayes's atomic-step axioms
(`Cmd.instAtomicSteps`).

The infinite iteration of synchronised atomic steps is below the synchronised infinite iterations
of each (`Cmd.instInfiniteSync`). Under `⋒` and `⊓` the steps are common to both sides, so this
is monotonicity. Under `∥` an infinite run of the composition is the merge of an infinite run of
a pair of threads, the limit of a chain chosen one step at a time (`Cmd.le_push_of_guarded`).

## Main results

* `Cmd.stepsCmd_seq_inf` : step-headed commands meet step by step.
* `Cmd.stepsCmd_le_stepsCmd_iff` : step commands reflect inclusion.
* `Cmd.instAtomicSteps` : the atomic-step axioms of `RGAlgebra.AtomicSteps`.
* `Cmd.instInfiniteSync` : infinite synchronisation, `RGAlgebra.InfiniteSync`.
-/

namespace Obs

open Set SeqObs Flagged IndexedObs StepObs

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  {S L : Type}

namespace Cmd

/-- Step-headed commands meet step by step. -/
theorem stepsCmd_seq_inf (T₁ T₂ : Set (S × L × S)) (c d : Cmd (Flagged.fails (P S L))) :
    (stepsCmd T₁ ⨾ c) ⊓ (stepsCmd T₂ ⨾ d) = stepsCmd (T₁ ∩ T₂) ⨾ (c ⊓ d) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨h₁, h₂⟩ := hx
    rcases mem_stepsCmd_seq.mp h₁ with h | ⟨s, l, t, q, st, hT, hq, hc, hx₁⟩
    · exact mem_of_mem_bot _ h
    rcases le_cat_step_cases hq hx₁ with h | ⟨q₀, hq₀, hxe, hle⟩
    · exact mem_of_mem_bot _ h
    rcases mem_stepsCmd_seq.mp h₂ with h | ⟨s', l', t', q', st', hT', hq', hd, hx₂⟩
    · exact mem_of_mem_bot _ h
    rw [hxe] at hx₂ ⊢
    obtain ⟨rfl, rfl, rfl, hle'⟩ := (cat_step_le_iff hq₀ hq').mp hx₂
    exact mem_stepsCmd_seq_of ⟨hT, hT'⟩ hq₀ ⟨c.carrier.lower hle hc, d.carrier.lower hle' hd⟩
  · rcases mem_stepsCmd_seq.mp hx with h | ⟨s, l, t, q, st, ⟨hT, hT'⟩, hq, ⟨hc, hd⟩, hx⟩
    · exact mem_of_mem_bot _ h
    exact ⟨(stepsCmd T₁ ⨾ c).carrier.lower hx (mem_stepsCmd_seq_of hT hq hc),
      (stepsCmd T₂ ⨾ d).carrier.lower hx (mem_stepsCmd_seq_of hT' hq hd)⟩

theorem stepsCmd_inf (T₁ T₂ : Set (S × L × S)) :
    stepsCmd (P := P) T₁ ⊓ stepsCmd T₂ = stepsCmd (T₁ ∩ T₂) := by
  have := stepsCmd_seq_inf (P := P) T₁ T₂ nil nil
  rwa [seq_nil, seq_nil, inf_idem, seq_nil] at this

/-- `nil` meets no step. -/
theorem nil_inf_stepsCmd_seq (T : Set (S × L × S)) (c : Cmd (Flagged.fails (P S L))) :
    nil ⊓ (stepsCmd T ⨾ c) = ⊥ :=
  le_bot_iff.mp ((inf_le_conj _ _).trans (nil_conj_stepsCmd_seq T c).le)

theorem step_eq_cat_unit (s : S) (l : L) (t : S) :
    (step s l t : P S L) = cat (step s l t) (unit t) :=
  (cat_unit (tgt_step s l t)).symm

/-- A terminated single step lies in a step command exactly when it is one of its steps. -/
theorem step_mem_stepsCmd_iff {T : Set (S × L × S)} {s : S} {l : L} {t : S} :
    (⟨step s l t, .done⟩ : Flagged (P S L)) ∈ (stepsCmd T).carrier ↔ (s, l, t) ∈ T := by
  refine ⟨fun h => ?_, fun h => subset_lowerClosure (Or.inl ⟨(s, l, t), h, rfl⟩)⟩
  obtain ⟨y, hy | hy, hle⟩ := mem_lowerClosure.mp h
  · obtain ⟨⟨s', l', t'⟩, hT, rfl⟩ := hy
    have he := congrArg Flagged.obs (eq_of_le_done rfl hle rfl)
    change step s l t = step s' l' t' at he
    rw [step_eq_cat_unit s, step_eq_cat_unit s'] at he
    obtain ⟨rfl, rfl, rfl, -⟩ := cat_step_inj (src_unit t) (src_unit t') he
    exact hT
  · refine absurd (mem_lowerClosure.mpr ⟨y, hy, hle⟩) ?_
    rw [step_eq_cat_unit s l t]
    exact cat_step_not_mem_bot (src_unit t) _

/-- Step commands reflect inclusion. -/
theorem stepsCmd_le_stepsCmd_iff {T₁ T₂ : Set (S × L × S)} :
    stepsCmd (P := P) T₁ ≤ stepsCmd T₂ ↔ T₁ ⊆ T₂ := by
  refine ⟨fun h ⟨s, l, t⟩ hT => step_mem_stepsCmd_iff.mp (h (step_mem_stepsCmd_iff.mpr hT)),
    fun h => ?_⟩
  rw [← union_eq_right.mpr h, stepsCmd_union]
  exact le_sup_left

/-- The steps of an atom. -/
def atomSteps (g r : Set (S × S)) : Set (S × Agent × S) :=
  labelled Agent.prog g ∪ labelled Agent.env r

theorem atomSteps_inter (g₁ r₁ g₂ r₂ : Set (S × S)) :
    atomSteps g₁ r₁ ∩ atomSteps g₂ r₂ = atomSteps (g₁ ∩ g₂) (r₁ ∩ r₂) := by
  ext ⟨a, l, b⟩
  cases l <;> simp [atomSteps, labelled]

theorem atomSteps_subset {g₁ r₁ g₂ r₂ : Set (S × S)} (h : atomSteps g₁ r₁ ⊆ atomSteps g₂ r₂) :
    g₁ ⊆ g₂ ∧ r₁ ⊆ r₂ := by
  refine ⟨fun ⟨a, b⟩ hg => ?_, fun ⟨a, b⟩ hr => ?_⟩
  · have := h (a := (a, Agent.prog, b)) (Or.inl ⟨rfl, hg⟩)
    simpa [atomSteps, labelled] using this
  · have := h (a := (a, Agent.env, b)) (Or.inr ⟨rfl, hr⟩)
    simpa [atomSteps, labelled] using this

/-- Commands over observations built from single steps have Hayes's atomic-step axioms.
Completeness is needed only for the synchronisation axioms underneath. -/
instance instAtomicSteps [CompleteSteps P] :
    RGAlgebra.AtomicSteps (Cmd (Flagged.fails (P S Agent))) S where
  atom_inf g₁ r₁ g₂ r₂ := by
    change (stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁) ⊓
        (stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂) =
      stepCmd Agent.prog (g₁ ∩ g₂) ⊔ stepCmd Agent.env (r₁ ∩ r₂)
    rw [atom_eq, atom_eq, atom_eq, stepsCmd_inf]
    exact congrArg stepsCmd (atomSteps_inter g₁ r₁ g₂ r₂)
  atom_le_atom {g₁ r₁ g₂ r₂} h := by
    change stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁ ≤
      stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂ at h
    rw [atom_eq, atom_eq] at h
    exact atomSteps_subset (stepsCmd_le_stepsCmd_iff.mp h)
  inf_sync g₁ r₁ g₂ r₂ c d := by
    change ((stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁) ⨾ c) ⊓
        ((stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂) ⨾ d) =
      ((stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁) ⊓
        (stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂)) ⨾ (c ⊓ d)
    rw [atom_eq, atom_eq, stepsCmd_seq_inf, stepsCmd_inf]
  nil_inf_atom g r c := by
    change nil ⊓ ((stepCmd Agent.prog g ⊔ stepCmd Agent.env r) ⨾ c) = ⊥
    rw [atom_eq, nil_inf_stepsCmd_seq]

/-! ### Infinite synchronisation -/

open Indexed

theorem stepsCmd_mono {T T' : Set (S × Agent × S)} (h : T ⊆ T') :
    stepsCmd (P := P) T ≤ stepsCmd T' :=
  lowerClosure_mono (Set.union_subset_union_left _ (Set.image_mono h))

/-- An infinite iteration of steps is in the pullback of one of the steps they relabel into: push
it forward, and it unfolds into those steps. -/
theorem infiter_le_pull {L' : Type} (g : Agent2 → L') {U : Set (S × Agent2 × S)}
    {T : Set (S × L' × S)} (hU : relSteps g U ⊆ T) :
    RGAlgebra.infiter (stepsCmd (P := P) U) ≤
      pull (rel (P := P S) g) (RGAlgebra.infiter (stepsCmd T)) := by
  refine (gc_push_pull _).le_iff_le.mp (RGAlgebra.le_infiter ?_)
  calc push (rel (P := P S) g) (RGAlgebra.infiter (stepsCmd U))
      = push (rel (P := P S) g) (stepsCmd U ⨾ RGAlgebra.infiter (stepsCmd U)) :=
        congrArg _ (RGAlgebra.infiter_unfold _)
    _ = stepsCmd (relSteps g U) ⨾ push (rel (P := P S) g) (RGAlgebra.infiter (stepsCmd U)) :=
        (push_seq (Indexed.obj_surjective (P := P S) g) (Indexed.obj_injective g) _ _).trans
          (congrArg (· ⨾ _) (push_stepsCmd _ _))
    _ ≤ stepsCmd T ⨾ push (rel (P := P S) g) (RGAlgebra.infiter (stepsCmd U)) :=
        seq_mono (lowerClosure_mono (Set.union_subset_union_left _ (Set.image_mono hU))) le_rfl

theorem atom_eq_stepsCmd [CompleteSteps P] (g r : Set (S × S)) :
    (RGAlgebra.atom g r : Cmd (Flagged.fails (P S Agent))) = stepsCmd (atomSteps g r) := by
  change stepCmd Agent.prog g ⊔ stepCmd Agent.env r = _
  rw [atom_eq]
  rfl

/-- Infinite runs of synchronised atomic steps are synchronised infinite runs of each. For `⋒`
and `⊓` the steps are common to both sides, so this is monotonicity. For `∥` an infinite run of
the parallel composition is the merge of an infinite run of a pair of threads, chosen one step
at a time (`le_push_of_guarded`). -/
instance instInfiniteSync [CompleteSteps P] :
    RGAlgebra.InfiniteSync (Cmd (Flagged.fails (P S Agent))) S where
  infiter_par g₁ r₁ g₂ r₂ := by
    have hT : RGAlgebra.RelyGuaranteeAlgebra.par
        (RGAlgebra.atom g₁ r₁ : Cmd (Flagged.fails (P S Agent))) (RGAlgebra.atom g₂ r₂) =
          stepsCmd (relSteps Agent2.merge (preSteps Agent2.fst (atomSteps g₁ r₁) ∩
            preSteps Agent2.snd (atomSteps g₂ r₂))) := by
      change par (Indexed.span (P S)) (stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁)
        (stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂) = _
      rw [atom_eq, atom_eq, stepsCmd_par]
      rfl
    rw [hT, atom_eq_stepsCmd, atom_eq_stepsCmd]
    change _ ≤ push (rel (P := P S) Agent2.merge)
      (pull (rel (P := P S) Agent2.fst) (RGAlgebra.infiter (stepsCmd (atomSteps g₁ r₁))) ⋒
        pull (rel (P := P S) Agent2.snd) (RGAlgebra.infiter (stepsCmd (atomSteps g₂ r₂))))
    refine (le_push_of_guarded Agent2.merge (b' := ⊥) (fun x hx => tgt_ne_none_of_mem_bot hx)
      ((RGAlgebra.infiter_unfold _).le.trans le_sup_right) bot_le
      (RGAlgebra.infiter_unfold _).ge (fun Z hZ => RGAlgebra.le_infiter hZ)).trans
      ((gc_push_pull _).monotone_l ((le_inf ?_ ?_).trans (inf_le_conj _ _)))
    · exact infiter_le_pull _
        ((Set.image_mono Set.inter_subset_left).trans (Set.image_preimage_subset _ _))
    · exact infiter_le_pull _
        ((Set.image_mono Set.inter_subset_right).trans (Set.image_preimage_subset _ _))
  infiter_conj g₁ r₁ g₂ r₂ := by
    rw [atom_eq_stepsCmd, atom_eq_stepsCmd]
    exact (RGAlgebra.infiter_mono (stepsCmd_conj (P := P) _ _).le).trans
      ((le_inf (RGAlgebra.infiter_mono (stepsCmd_mono Set.inter_subset_left))
        (RGAlgebra.infiter_mono (stepsCmd_mono Set.inter_subset_right))).trans (inf_le_conj _ _))
  infiter_inf g₁ r₁ g₂ r₂ := by
    rw [atom_eq_stepsCmd, atom_eq_stepsCmd, stepsCmd_inf]
    exact le_inf (RGAlgebra.infiter_mono (stepsCmd_mono Set.inter_subset_left))
      (RGAlgebra.infiter_mono (stepsCmd_mono Set.inter_subset_right))

end Cmd

end Obs
