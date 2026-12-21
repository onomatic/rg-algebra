import RGAlgebra.Presheaf.CoupledRef
import RGAlgebra.Idle
import RGAlgebra.Forward

/-!
# Coupled refinement of padded steps and idling

Coupled refinement pairs each concrete step with one abstract step (`RGAlgebra.CoupledRef`), so
a concrete program taking more steps than the abstract one refines it only where the abstract
program idles. Padded steps (`pstep r = idle ⨾ π r ⨾ idle`) idle around their step, so under a
coupling that is a function of the concrete state, a run of concrete padded steps refines one
abstract padded step when one of them moves the abstraction as the abstract step does and the
others leave it alone.

## Main results

* `CoupledRef.iSup`, `CoupledRef.fiter` : a congruence for joins and finite iteration.
* `CoupledRef.skip`, `CoupledRef.idle` : `skip` refines `skip`, and, under a functional
  coupling, `idle` refines `idle`.
* `CoupledRef.step`, `CoupledRef.pstep` : a step refines a step, and a padded step a padded step,
  when coupled transitions of the one are transitions of the other.
* `CoupledRef.pstep_idle` : a padded step that leaves the abstraction alone refines `idle`.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf

set_option linter.unusedSectionVars false

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] {γ α : Type} {R : Set (γ × α)}

theorem CoupledRef.iSup {ι : Sort*} [Nonempty ι] {c : ι → K γ} {a : ι → K α}
    (h : ∀ i, CoupledRef R (c i) (a i)) : CoupledRef R (⨆ i, c i) (⨆ i, a i) := by
  unfold CoupledRef at *
  rw [(pull _).map_iSup, seq_iSup_right, conj_comm, conj_iSup]
  exact iSup_le fun i =>
    (conj_comm _ _).le.trans ((h i).trans ((pull _).map_mono (le_iSup a i)))

theorem CoupledRef.nil : CoupledRef R (nil : K γ) (nil : K α) := by
  unfold CoupledRef
  rw [(pull _).map_nil, (pull _).map_nil, SeqAlgebra.seq_nil]
  exact (conj_within_le _ _).trans (test_le_nil _)

theorem CoupledRef.seqPow {c : K γ} {a : K α} (h : CoupledRef R c a) :
    ∀ n, CoupledRef R (seqPow c n) (seqPow a n)
  | 0 => CoupledRef.nil
  | n + 1 => h.seq (CoupledRef.seqPow h n)

/-- Coupled refinement is a congruence for finite iteration. -/
theorem CoupledRef.fiter {c : K γ} {a : K α} (h : CoupledRef R c a) :
    CoupledRef R (fiter c) (fiter a) := by
  rw [fiter_eq_iSup, fiter_eq_iSup]
  exact CoupledRef.iSup fun n => h.seqPow n

theorem CoupledRef.skip : CoupledRef R (skip : K γ) (skip : K α) := by
  unfold CoupledRef
  rw [pull_skip, pull_skip]
  exact (conj_within_le _ _).trans (test_seq_le _ _)

/-- Under a functional coupling, idling refines idling: a concrete step that changes nothing
leaves the abstract state alone. -/
theorem CoupledRef.idle (hR : ∀ c a a', (c, a) ∈ R → (c, a') ∈ R → a = a') :
    CoupledRef R (RGAlgebra.idle : K γ) (RGAlgebra.idle : K α) := by
  unfold RGAlgebra.idle
  refine (CoupledRef.fiter (CoupledRef.atom ?_ ?_)).seq CoupledRef.skip
  · rintro ⟨⟨c, a⟩, ⟨c', a'⟩⟩ ⟨hc, ha, ha'⟩
    change c = c' at hc
    subst hc
    exact hR c a a' ha ha'
  · exact fun _ _ => trivial

theorem step_eq_atom {σ : Type} (w : Set (σ × σ)) : (π w : K σ) = atom w ∅ := by
  rw [atom, env_empty, sup_bot_eq]

/-- A step refines a step when its coupled transitions are the other's. -/
theorem CoupledRef.step {w : Set (γ × γ)} {w' : Set (α × α)}
    (hw : ∀ c c' a a', (c, c') ∈ w → (c, a) ∈ R → (c', a') ∈ R → (a, a') ∈ w') :
    CoupledRef R (π w : K γ) (π w' : K α) := by
  rw [step_eq_atom, step_eq_atom]
  exact CoupledRef.atom (fun ⟨⟨c, a⟩, ⟨c', a'⟩⟩ ⟨h, ha, ha'⟩ => hw c c' a a' h ha ha')
    fun _ ⟨h, _⟩ => h.elim

/-- Under a functional coupling, a padded step refines a padded step when its coupled
transitions are the other's. -/
theorem CoupledRef.pstep (hR : ∀ c a a', (c, a) ∈ R → (c, a') ∈ R → a = a')
    {w : Set (γ × γ)} {w' : Set (α × α)}
    (hw : ∀ c c' a a', (c, c') ∈ w → (c, a) ∈ R → (c', a') ∈ R → (a, a') ∈ w') :
    CoupledRef R (RGAlgebra.pstep w : K γ) (RGAlgebra.pstep w' : K α) :=
  ((CoupledRef.idle hR).seq (CoupledRef.step hw)).seq (CoupledRef.idle hR)

theorem step_diagonal_le_idle {σ : Type} : (π (Set.diagonal σ) : K σ) ≤ RGAlgebra.idle := by
  unfold RGAlgebra.idle
  calc (π (Set.diagonal σ) : K σ) ≤ atom (Set.diagonal σ) Set.univ := le_sup_left
    _ ≤ fiter (atom (Set.diagonal σ) Set.univ) := le_fiter_self _
    _ = fiter (atom (Set.diagonal σ) Set.univ) ⨾ nil := (SeqAlgebra.seq_nil _).symm
    _ ≤ fiter (atom (Set.diagonal σ) Set.univ) ⨾ skip :=
      seq_mono_right _ (nil_le_skip σ)

/-- Under a functional coupling, a padded step that leaves the abstraction alone refines
idling. -/
theorem CoupledRef.pstep_idle (hR : ∀ c a a', (c, a) ∈ R → (c, a') ∈ R → a = a')
    {w : Set (γ × γ)} (hw : ∀ c c' a a', (c, c') ∈ w → (c, a) ∈ R → (c', a') ∈ R → a = a') :
    CoupledRef R (RGAlgebra.pstep w : K γ) (RGAlgebra.idle : K α) := by
  refine (CoupledRef.pstep (w' := Set.diagonal α) hR hw).mono le_rfl ?_
  unfold RGAlgebra.pstep
  calc (RGAlgebra.idle ⨾ π (Set.diagonal α) ⨾ RGAlgebra.idle : K α)
      ≤ RGAlgebra.idle ⨾ RGAlgebra.idle ⨾ RGAlgebra.idle :=
        seq_mono_left (seq_mono_right _ step_diagonal_le_idle) _
    _ = RGAlgebra.idle := by rw [idle_seq_idle, idle_seq_idle]

end RGAlgebra
