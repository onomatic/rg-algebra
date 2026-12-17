import RGAlgebra.Within
import RGAlgebra.Idle

/-!
# Runs that take a program step

A specification's relation says nothing of how many steps a run takes: where it is reflexive, a
run may end at once. `stepped` is the runs that take a program step: some environment steps, a
program step, then anything. Weakly conjoined with a specification, `rgt r g q ⋒ stepped`, it
says that every run that ends has taken a program step, while the aborts of the specification
pass through and its runs that never end are excluded by the specification itself. Data
refinement uses this to tell a program that takes steps from a summary that need not
(`RGAlgebra.Implements.of_rgt_stepped`).

## Main results

* `stepped_seq_le` : a stepped run followed by anything that does not abort is stepped, so
  stepped specifications compose.
* `stepped_conj_iter_le` : beside runs of steps of `D` and `E`, a stepped run is some steps of
  `E`, a step of `D`, then the rest: `stepped ⋒ iter (atom D E) = iter (ε E) ⨾ (π D ⨾ ...)`
  up to `≤`.
* `iter_atom_le_pspec`, `stepped_conj_iter_le_pspec` : so its end is related to its start by
  steps of `E`, a step of `D`, and steps of either.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

variable (C α) in
/-- The runs that take a program step: some environment steps, a program step, then anything. -/
def stepped : C := iter (ε (Set.univ : Set (α × α))) ⨾ π (Set.univ : Set (α × α)) ⨾ chaos

theorem stepped_le_chaos : (stepped C α : C) ≤ chaos := by
  rw [stepped, chaos_eq_iter]
  calc (iter (ε Set.univ) ⨾ π Set.univ ⨾ iter (atom Set.univ Set.univ) : C)
      ≤ iter (atom Set.univ Set.univ) ⨾ iter (atom Set.univ Set.univ) ⨾
          iter (atom Set.univ Set.univ) := by
        refine seq_mono (seq_mono ?_ ?_) le_rfl
        · exact iter_mono (le_sup_right : (ε Set.univ : C) ≤ atom Set.univ Set.univ)
        · exact (le_sup_left : (π Set.univ : C) ≤ atom Set.univ Set.univ).trans (le_iter_self _)
    _ ≤ iter (atom Set.univ Set.univ) := by
        rw [← chaos_eq_iter, chaos_seq_chaos, chaos_seq_chaos]

/-- A stepped run followed by anything that does not abort is stepped. -/
theorem stepped_seq_le {c : C} (hc : c ≤ chaos) : stepped C α ⨾ c ≤ stepped C α := by
  rw [stepped, SeqAlgebra.seq_assoc]
  exact seq_mono_right _ ((seq_mono_right _ hc).trans (chaos_seq_chaos α).le)

theorem step_univ_le_chaos : (π (Set.univ : Set (α × α)) : C) ≤ chaos := by
  rw [chaos_eq_iter]
  exact (le_sup_left : (π Set.univ : C) ≤ atom Set.univ Set.univ).trans (le_iter_self _)

theorem chaos_step_chaos_le_chaos : (chaos ⨾ π (Set.univ : Set (α × α)) ⨾ chaos : C) ≤ chaos :=
  calc (chaos ⨾ π Set.univ ⨾ chaos : C) ≤ chaos ⨾ chaos ⨾ chaos :=
        seq_mono (seq_mono le_rfl step_univ_le_chaos) le_rfl
    _ = chaos := by rw [chaos_seq_chaos α, chaos_seq_chaos α]

theorem chaos_unfold : (chaos : C) =
    nil ⊔ (π (Set.univ : Set (α × α)) ⊔ ε (Set.univ : Set (α × α))) ⨾ chaos := by
  rw [chaos_eq_iter]
  exact iter_unfold _

/-- Any steps, a program step, then any steps: a stepped run. -/
theorem chaos_step_chaos_le_stepped :
    (chaos ⨾ π (Set.univ : Set (α × α)) ⨾ chaos : C) ≤ stepped C α := by
  set d : C := π (Set.univ : Set (α × α)) ⨾ chaos
  have hd : (chaos ⨾ d : C) ≤ chaos := by
    rw [← SeqAlgebra.seq_assoc]
    exact chaos_step_chaos_le_chaos
  have hx : (chaos ⨾ d : C) ≤ d ⊔ ε Set.univ ⨾ (chaos ⨾ d) :=
    calc (chaos ⨾ d : C) = (nil ⊔ (π Set.univ ⊔ ε Set.univ) ⨾ chaos) ⨾ d := by
          rw [← chaos_unfold]
      _ = d ⊔ (π Set.univ ⨾ (chaos ⨾ d) ⊔ ε Set.univ ⨾ (chaos ⨾ d)) := by
          rw [seq_sup_left, nil_seq, SeqAlgebra.seq_assoc, seq_sup_left]
      _ ≤ d ⊔ ε Set.univ ⨾ (chaos ⨾ d) :=
          sup_le le_sup_left (sup_le (le_sup_of_le_left (seq_mono_right _ hd)) le_sup_right)
  calc (chaos ⨾ π Set.univ ⨾ chaos : C) = chaos ⨾ d := SeqAlgebra.seq_assoc _ _ _
    _ ≤ iter (ε Set.univ) ⨾ d := iter_induct hx
    _ = stepped C α := by rw [stepped, SeqAlgebra.seq_assoc]

/-- Steps that never end are a stepped run: an infinite run takes a program step, or is all the
environment's. -/
theorem chaos_seq_bot_le_stepped : (chaos ⨾ ⊥ : C) ≤ stepped C α := by
  set d : C := π (Set.univ : Set (α × α)) ⨾ chaos
  have hb : (chaos ⨾ ⊥ : C) ≤ chaos := (seq_mono_right _ bot_le).trans
    (by rw [chaos_seq_chaos α])
  have hx : (chaos ⨾ ⊥ : C) ≤ d ⊔ ε Set.univ ⨾ (chaos ⨾ ⊥) :=
    calc (chaos ⨾ ⊥ : C) = (nil ⊔ (π Set.univ ⊔ ε Set.univ) ⨾ chaos) ⨾ ⊥ := by
          rw [← chaos_unfold]
      _ = ⊥ ⊔ (π Set.univ ⨾ (chaos ⨾ ⊥) ⊔ ε Set.univ ⨾ (chaos ⨾ ⊥)) := by
          rw [seq_sup_left, nil_seq, SeqAlgebra.seq_assoc, seq_sup_left]
      _ ≤ d ⊔ ε Set.univ ⨾ (chaos ⨾ ⊥) :=
          sup_le bot_le (sup_le (le_sup_of_le_left (seq_mono_right _ hb)) le_sup_right)
  calc (chaos ⨾ ⊥ : C) ≤ iter (ε Set.univ) ⨾ d := iter_induct hx
    _ = stepped C α := by rw [stepped, SeqAlgebra.seq_assoc]

/-- Steps before a stepped run keep it stepped. -/
theorem chaos_seq_stepped_le : (chaos ⨾ stepped C α : C) ≤ stepped C α := by
  calc (chaos ⨾ stepped C α : C) ≤ chaos ⨾ (chaos ⨾ π Set.univ ⨾ chaos) := by
        refine seq_mono_right _ ?_
        rw [stepped]
        refine seq_mono (seq_mono ?_ le_rfl) le_rfl
        rw [chaos_eq_iter]
        exact iter_mono (le_sup_right : (ε Set.univ : C) ≤ atom Set.univ Set.univ)
    _ = chaos ⨾ π Set.univ ⨾ chaos := by
        rw [← SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc, chaos_seq_chaos α]
    _ ≤ stepped C α := chaos_step_chaos_le_stepped

/-- A padded step is a stepped run. -/
theorem pstep_le_stepped (w : Set (α × α)) : (pstep w : C) ≤ stepped C α :=
  (seq_mono (seq_mono (idle_le_chaos (α := α)) (step_mono (Set.subset_univ w)))
    (idle_le_chaos (α := α))).trans chaos_step_chaos_le_stepped

theorem stepped_conj_bot : (stepped C α : C) ⋒ ⊥ = ⊥ :=
  le_bot_iff.mp ((conj_mono stepped_le_chaos le_rfl).trans (chaos_conj ⊥).le)

/-- Beside runs of steps of `D` and `E`, a stepped run is some steps of `E`, a step of `D`,
then the rest. -/
theorem stepped_conj_iter_le (D E : Set (α × α)) :
    (stepped C α : C) ⋒ iter (atom D E) ≤ iter (ε E) ⨾ (π D ⨾ iter (atom D E)) := by
  set I : C := iter (atom D E)
  refine iter_induct (le_of_eq ?_)
  have hs : (stepped C α : C) =
      atom Set.univ ∅ ⨾ chaos ⊔ atom ∅ Set.univ ⨾ stepped C α := by
    rw [atom_step, atom_empty]
    simp only [stepped]
    conv_lhs => rw [iter_unfold]
    simp only [seq_sup_left, nil_seq, SeqAlgebra.seq_assoc]
  conv_lhs => rw [hs, show I = nil ⊔ atom D E ⨾ I from iter_unfold _]
  rw [conj_sup_left, conj_sup, conj_sup, conj_comm _ nil, nil_conj_atom, conj_comm _ nil,
    nil_conj_atom, atom_conj_sync, atom_conj_sync, atom_conj_atom, atom_conj_atom, chaos_conj,
    Set.univ_inter, Set.empty_inter, Set.empty_inter, Set.univ_inter, atom_step, atom_empty,
    bot_sup_eq, bot_sup_eq]

/-- Runs of steps of `G` and `E` end related to where they started by such steps. -/
theorem iter_atom_le_pspec (G E : Set (α × α)) :
    (iter (atom G E) : C) ≤ pspec (relRTC (E ∪ G)) := by
  have hc : (iter (atom G E) : C) ≤ chaos := by
    rw [chaos_eq_iter]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  rw [pspec]
  refine le_relSpec hc fun s => ?_
  exact (HTriple.iter (htriple_atom (stable_relImage_relRTC (E ∪ G) s))).conseq
    (Set.singleton_subset_iff.mpr Relation.ReflTransGen.refl) le_rfl

/-- So a stepped run beside them ends related to where it started by steps of `E`, a step of
`D`, and steps of either. -/
theorem stepped_conj_iter_le_pspec (D E : Set (α × α)) :
    (stepped C α : C) ⋒ iter (atom D E) ≤ pspec (relRTC E ○ D ○ relRTC (E ∪ D)) := by
  refine (stepped_conj_iter_le D E).trans ?_
  have hE : (iter (ε E) : C) ≤ pspec (relRTC E) := by
    rw [← atom_empty]
    exact (iter_atom_le_pspec ∅ E).trans (pspec_mono (by rw [Set.union_empty]))
  calc (iter (ε E) ⨾ (π D ⨾ iter (atom D E)) : C)
      ≤ pspec (relRTC E) ⨾ (pspec D ⨾ pspec (relRTC (E ∪ D))) :=
        seq_mono hE (seq_mono (step_le_pspec D) (iter_atom_le_pspec D E))
    _ ≤ pspec (relRTC E ○ D ○ relRTC (E ∪ D)) :=
        (seq_mono_right _ (pspec_seq _ _)).trans ((pspec_seq _ _).trans
          (pspec_mono fun x ⟨m, h₁, m', h₂, h₃⟩ => ⟨m', ⟨m, h₁, h₂⟩, h₃⟩))

end RGAlgebra
