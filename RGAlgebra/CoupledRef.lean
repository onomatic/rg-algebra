import RGAlgebra.Invariant

/-!
# Coupled refinement, thread by thread

A concrete program `mc` over `γ` refines an abstract one `ma` over `α` under a coupling
`R ⊆ γ × α` (`CoupledRef`) when, on the coupled state `γ × α`, every run of `mc` that starts
coupled and stays coupled is a run of `ma`:

  `(τ R ⨾ fst* mc) ⋒ within R ≤ snd* ma`.

This is the relation that distributes over the program structure, so that a parallel program is
refined thread by thread. It is a congruence for `⨾` and `∥` (`CoupledRef.seq`,
`CoupledRef.par`) from two laws: pulling back commutes with both (`SeqHom`,
`StateMaps.pull_par`), and conjoining a state invariant splits over both
(`SubsetMaps.test_seq_seq_conj_within_le`, `SubsetMaps.test_seq_par_conj_within_le`). Neither
law is specific to refinement.

The abstract trajectory is any one coupled to the concrete run, not one chosen for it: this
suits couplings where the abstract state is determined by the concrete one, such as retrieve
functions, or is part of it, as with ghost state. For a relational coupling it is too strong,
and refinement is shown for the whole block instead (`RGAlgebra.DataReif`).

## Main results

* `CoupledRef.mono`, `CoupledRef.sup` : monotone, and closed under choice.
* `CoupledRef.seq`, `CoupledRef.par` : a congruence for `⨾` and `∥`.
* `CoupledRef.of_rgt` : rely-guarantee specifications, from conditions on their relations
  between coupled states.
* `CoupledRef.atom`, `CoupledRef.test`, `CoupledRef.iter` : programs against programs, step by
  step, with no specification between them.
* `CoupledRef.assert` : an assertion the coupling guarantees is discharged, refining `nil`.

Runs on the coupled state pair each concrete step with one abstract step of the same kind,
program or environment, since the model's traces are not closed under stuttering or mumbling.
So a concrete step that leaves the abstract state alone is matched when the abstract program
allows a step that changes nothing there (a reflexive guarantee, `idle`, `pstep`), and one
concrete step matches several abstract ones when the abstract program offers their composition
as one step (`step r ⨾ step s ⊔ step (r ∘ s)`).
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps StateMaps SubsetMaps

set_option linter.unusedSectionVars false

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K] [SubsetMaps K] {γ α : Type} [Nonempty γ] [Nonempty α]

/-- Coupled refinement under `R`: from a coupled pair of states, every run of `mc`, with
abstract states keeping the coupling throughout, is a run of `ma`. -/
def CoupledRef (R : Set (γ × α)) (mc : K γ) (ma : K α) : Prop :=
  (τ R ⨾ pull Prod.fst Prod.fst_surjective mc) ⋒ within R ≤ pull Prod.snd Prod.snd_surjective ma

variable {R : Set (γ × α)} {mc mc' c₁ c₂ : K γ} {ma ma' a₁ a₂ : K α}

@[gcongr] theorem CoupledRef.mono (h : CoupledRef R mc ma) (hc : mc' ≤ mc) (ha : ma ≤ ma') :
    CoupledRef R mc' ma' :=
  (conj_mono (seq_mono_right _ ((pull _ _).map_mono hc)) le_rfl).trans
    (h.trans ((pull _ _).map_mono ha))

theorem CoupledRef.sup (h₁ : CoupledRef R c₁ a₁) (h₂ : CoupledRef R c₂ a₂) :
    CoupledRef R (c₁ ⊔ c₂) (a₁ ⊔ a₂) := by
  unfold CoupledRef at *
  rw [(pull _ _).map_sup, seq_sup_right, conj_sup_left]
  exact sup_le (h₁.trans ((pull _ _).map_mono le_sup_left))
    (h₂.trans ((pull _ _).map_mono le_sup_right))

/-- Coupled refinement is a congruence for `⨾`. -/
theorem CoupledRef.seq (h₁ : CoupledRef R c₁ a₁) (h₂ : CoupledRef R c₂ a₂) :
    CoupledRef R (c₁ ⨾ c₂) (a₁ ⨾ a₂) := by
  unfold CoupledRef at *
  rw [(pull _ _).map_seq, (pull _ _).map_seq]
  exact (test_seq_seq_conj_within_le R _ _).trans (seq_mono h₁ h₂)

/-- Coupled refinement is a congruence for `∥`: a parallel program is refined thread by
thread. -/
theorem CoupledRef.par (h₁ : CoupledRef R c₁ a₁) (h₂ : CoupledRef R c₂ a₂) :
    CoupledRef R (c₁ ∥ c₂) (a₁ ∥ a₂) := by
  unfold CoupledRef at *
  rw [pull_par, pull_par]
  exact (test_seq_par_conj_within_le R _ _).trans (par_mono h₁ h₂)

/-- A rely-guarantee specification refines another when, between coupled states, the abstract
rely gives the concrete one, and the concrete guarantee and postcondition give the abstract
ones. -/
theorem CoupledRef.of_rgt {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hr : relPre Prod.snd ra ∩ relOn R ⊆ relPre Prod.fst rc)
    (hg : relPre Prod.fst gc ∩ relOn R ⊆ relPre Prod.snd ga)
    (hq : relPre Prod.fst qc ∩ relOn R ⊆ relPre Prod.snd qa) :
    CoupledRef R (rgt rc gc qc : K γ) (rgt ra ga qa) := by
  unfold CoupledRef
  rw [pull_rgt, pull_rgt]
  exact (conj_mono (test_seq_le _ _) le_rfl).trans (rgt_conj_within_le hr hg hq)

/-! ### Programs against programs -/

omit [StateMaps K] [SubsetMaps K] in
/-- Conjoining with runs staying in `R` only removes runs. -/
theorem conj_within_le {σ : Type} (R : Set σ) (c : K σ) : c ⋒ within R ≤ c := by
  refine (conj_mono_right c ((within_le_iter R).trans ?_)).trans
    (conj_comm (chaos : K σ) c ▸ (chaos_conj c).le)
  rw [chaos_eq_iter (α := σ)]
  exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))

omit [StateMaps K] [SubsetMaps K] in
/-- One step beside iterated steps is one step of both. -/
theorem atom_conj_iter_le {σ : Type} (g r G E : Set (σ × σ)) :
    (atom g r : K σ) ⋒ iter (atom G E) ≤ atom (g ∩ G) (r ∩ E) := by
  have hnil : (nil : K σ) ⋒ iter (atom G E) ≤ nil := by
    rw [iter_unfold, conj_sup, conj_nil_nil, nil_conj_atom, sup_bot_eq]
  conv_lhs => rw [← seq_nil (atom g r), iter_unfold (atom G E)]
  rw [conj_sup, conj_comm _ nil, nil_conj_atom, bot_sup_eq, atom_conj_sync, atom_conj_atom]
  exact (seq_mono_right _ hnil).trans (seq_nil _).le

/-- It is enough that every coupled run of `mc` from the coupling is a run of `ma`. -/
theorem CoupledRef.of_le (h : τ R ⨾ pull Prod.fst Prod.fst_surjective mc ≤
    pull Prod.snd Prod.snd_surjective ma) : CoupledRef R mc ma :=
  (conj_within_le _ _).trans h

/-- A test refines one that holds of every coupled state where it does. -/
theorem CoupledRef.test {p : Set γ} {q : Set α} (h : ∀ x ∈ R, x.1 ∈ p → x.2 ∈ q) :
    CoupledRef R (τ p : K γ) (τ q) :=
  CoupledRef.of_le (by
    rw [pull_test, pull_test, test_seq]
    exact test_mono fun x hx => h x hx.1 hx.2)

/-- An assertion that holds wherever the coupling does refines doing nothing: from coupled
states it never fails. -/
theorem CoupledRef.assert {p : Set γ} (h : ∀ x ∈ R, x.1 ∈ p) :
    CoupledRef R (assert p : K γ) nil :=
  CoupledRef.of_le (by
    rw [pull_assert, (pull _ _).map_nil]
    have hR : (τ R : K (γ × α)) = τ R ⨾ τ (Prod.fst ⁻¹' p) := by
      rw [test_seq, inf_eq_left.mpr fun x hx => h x hx]
    rw [hR, SeqAlgebra.seq_assoc, test_seq_assert, test_seq]
    exact test_le_nil _)

/-- A step refines one that, from coupled states, allows every coupled transition it makes,
for program and environment steps alike. -/
theorem CoupledRef.atom {gc rc : Set (γ × γ)} {ga ra : Set (α × α)}
    (hg : relPre Prod.fst gc ∩ relOn R ⊆ relPre Prod.snd ga)
    (hr : relPre Prod.fst rc ∩ relOn R ⊆ relPre Prod.snd ra) :
    CoupledRef R (atom gc rc : K γ) (atom ga ra) := by
  unfold CoupledRef
  rw [pull_atom, pull_atom]
  exact (conj_mono (test_seq_le _ _) (within_le_iter R)).trans
    ((atom_conj_iter_le _ _ _ _).trans (atom_mono hg hr))

/-- Coupled refinement is a congruence for iteration: by coinduction, one iteration at a time. -/
theorem CoupledRef.iter (h : CoupledRef R c₁ a₁) : CoupledRef R (iter c₁) (iter a₁) := by
  unfold CoupledRef at *
  rw [pull_iter, pull_iter]
  refine le_iter ?_
  set pc := pull (Prod.fst : γ × α → γ) Prod.fst_surjective c₁
  conv_lhs => rw [iter_unfold pc, seq_sup_right, seq_nil, conj_sup_left]
  exact sup_le_sup ((conj_within_le _ _).trans (test_le_nil _))
    ((test_seq_seq_conj_within_le R _ _).trans (seq_mono h le_rfl))

end RGAlgebra
