import RGAlgebra.Presheaf.CoupledRefSim
import RGAlgebra.Presheaf.LabelSync

/-!
# Coupled refinement of threads, rely-guarantee style

`CoupledRefS.par` gives two threads one simulation `G` and puts it in both threads'
environments, so each thread's environment includes steps of its own shape. With threads whose
steps are known only rely-guarantee style, each keeping to its guarantee while its environment
keeps to its rely, each thread can be given its own part of the simulation and the other's as its
environment (`CoupledRefS.par_rg`): in the merged runs nobody breaks a rely, by synchronising the
two threads' views step by step (`TwoThreadSync.rg_conj₂_le`).

## Main results

* `CoupledRefS.par_rg` : coupled refinement of two threads, each with its rely and guarantee.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf TwoThreadAlgebra ParSpan

set_option linter.unusedSectionVars false

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] {γ α : Type}

section Views

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]
  {D : Type*} [TwoThreadAlgebra D σ] [ParSpan C σ D] [ParSpanLaws C σ D]

theorem left_atom' (g r : Set (σ × σ)) :
    left (atom g r : C) = (stepL g ⊔ stepR r ⊔ stepE r : D) := by
  rw [atom, left.map_sup, ParSpanLaws.left_step, ParSpanLaws.left_env, sup_assoc]

theorem right_atom' (g r : Set (σ × σ)) :
    right (atom g r : C) = (stepL r ⊔ stepR g ⊔ stepE r : D) := by
  rw [atom, right.map_sup, ParSpanLaws.right_step, ParSpanLaws.right_env, ← sup_assoc,
    sup_comm (stepR g)]

theorem mergeView_atom' (g r : Set (σ × σ)) :
    mergeView (atom g r : C) = (stepL g ⊔ stepR g ⊔ stepE r : D) := by
  rw [atom, mergeView.map_sup, ParSpanLaws.mergeView_step, ParSpanLaws.mergeView_env]

/-- The left thread's view of a rely-guarantee specification. -/
theorem left_rgSpec_le (r g : Set (σ × σ)) :
    left (rgSpec r g : C) ≤
      (iter (stepL g ⊔ stepR r ⊔ stepE r ⊔ (stepL ∅ ⊔ stepR rᶜ ⊔ stepE rᶜ) ⨾ ⊤) : D) := by
  rw [rgSpec_eq_iter_abort, ParSpanLaws.left_iter, left.map_sup, left.map_seq, left_atom',
    ParSpanLaws.left_env]
  exact iter_mono (sup_le_sup le_rfl (seq_mono (sup_le (le_sup_of_le_left le_sup_right)
    le_sup_right) le_top))

/-- The right thread's view of a rely-guarantee specification. -/
theorem right_rgSpec_le (r g : Set (σ × σ)) :
    right (rgSpec r g : C) ≤
      (iter (stepL r ⊔ stepR g ⊔ stepE r ⊔ (stepL rᶜ ⊔ stepR ∅ ⊔ stepE rᶜ) ⨾ ⊤) : D) := by
  rw [rgSpec_eq_iter_abort, ParSpanLaws.right_iter, right.map_sup, right.map_seq, right_atom',
    ParSpanLaws.right_env]
  exact iter_mono (sup_le_sup le_rfl (seq_mono (sup_le (le_sup_of_le_left le_sup_left)
    le_sup_right) le_top))

end Views

/-- A smaller simulation and environment: fewer runs to refine. -/
theorem CoupledRefS.mono_sim {R : Set (γ × α)} {G G' E E' : Set ((γ × α) × (γ × α))}
    {mc : K γ} {ma : K α} (h : CoupledRefS R G E mc ma) (hG : G' ⊆ G) (hE : E' ⊆ E) :
    CoupledRefS R G' E' mc ma :=
  (conj_mono le_rfl (RGAlgebra.iter_mono (RGAlgebra.atom_mono hG hE))).trans h

/-- **Two threads, rely-guarantee style.** Each concrete thread keeps to its guarantee while its
environment keeps to its rely; the simulation's steps of each, and the outside environment, are
within the other's rely. Then each thread refined with its part of the simulation, and the
other's part as its environment, gives the two in parallel refined with the whole. -/
theorem CoupledRefS.par_rg {D : Type*} [TwoThreadAlgebra D (γ × α)]
    [ParSpan (K (γ × α)) (γ × α) D] [ParSpanLaws (K (γ × α)) (γ × α) D] [TwoThreadSync D (γ × α)]
    {R : Set (γ × α)} {G E : Set ((γ × α) × (γ × α))} {r₁ g₁ r₂ g₂ : Set (γ × γ)}
    {c₁ c₂ : K γ} {a₁ a₂ : K α} (hc₁ : c₁ ≤ rgSpec r₁ g₁) (hc₂ : c₂ ≤ rgSpec r₂ g₂)
    (hg₁ : G ∩ relPre Prod.fst g₁ ⊆ relPre Prod.fst r₂)
    (hg₂ : G ∩ relPre Prod.fst g₂ ⊆ relPre Prod.fst r₁)
    (hE₁ : E ⊆ relPre Prod.fst r₁) (hE₂ : E ⊆ relPre Prod.fst r₂)
    (h₁ : CoupledRefS R (G ∩ relPre Prod.fst g₁) (E ∪ (G ∩ relPre Prod.fst g₂)) c₁ a₁)
    (h₂ : CoupledRefS R (G ∩ relPre Prod.fst g₂) (E ∪ (G ∩ relPre Prod.fst g₁)) c₂ a₂) :
    CoupledRefS R G E (c₁ ∥ c₂) (a₁ ∥ a₂) := by
  set G₁ := relPre Prod.fst g₁
  set G₂ := relPre Prod.fst g₂
  set S₁ : K (γ × α) := rgSpec (relPre Prod.fst r₁) G₁
  set S₂ : K (γ × α) := rgSpec (relPre Prod.fst r₂) G₂
  set I : K (γ × α) := RGAlgebra.iter (RGAlgebra.atom G E)
  set I₁ : K (γ × α) := RGAlgebra.iter (RGAlgebra.atom (G ∩ G₁) (E ∪ (G ∩ G₂)))
  set I₂ : K (γ × α) := RGAlgebra.iter (RGAlgebra.atom (G ∩ G₂) (E ∪ (G ∩ G₁)))
  unfold CoupledRefS at *
  rw [pull_par, pull_par]
  refine (conj_mono (test_seq_par_conj_within_le R _ _) le_rfl).trans ?_
  set x₁ := (τ R ⨾ pull Prod.fst c₁) ⋒ within R
  set x₂ := (τ R ⨾ pull Prod.fst c₂) ⋒ within R
  -- Each thread's runs keep to its rely-guarantee specification.
  have hx : ∀ (c : K γ) (S : K (γ × α)), pull Prod.fst c ≤ S →
      (τ R ⨾ pull Prod.fst c) ⋒ within R ≤ S ⋒ ((τ R ⨾ pull Prod.fst c) ⋒ within R) := by
    intro c S hS
    have hy : τ R ⨾ pull Prod.fst c ≤ S ⋒ (τ R ⨾ pull Prod.fst c) :=
      (conj_idem _).symm.le.trans (conj_mono ((test_seq_le _ _).trans hS) le_rfl)
    exact (conj_mono hy le_rfl).trans (conj_assoc _ _ _).le
  have hx₁ : x₁ ≤ S₁ ⋒ x₁ := hx c₁ S₁ (by
    have h := (pull (Prod.fst : γ × α → γ)).map_mono hc₁
    rw [pull_rgSpec] at h
    exact h)
  have hx₂ : x₂ ≤ S₂ ⋒ x₂ := hx c₂ S₂ (by
    have h := (pull (Prod.fst : γ × α → γ)).map_mono hc₂
    rw [pull_rgSpec] at h
    exact h)
  -- In the merged runs nobody breaks a rely.
  have hZ : (left S₁ ⋒₂ right S₂ ⋒₂ mergeView I : D) ≤ left I₁ ⋒₂ right I₂ := by
    have hJ : (left S₁ ⋒₂ right S₂ ⋒₂ mergeView I : D) ≤
        RGAlgebra.iter (stepL (G ∩ G₁) ⊔ stepR (G ∩ G₂) ⊔ stepE E) :=
      (conj₂_mono (conj₂_mono (left_rgSpec_le _ _) (right_rgSpec_le _ _))
        ((mergeView.map_iter_le _).trans_eq (by rw [mergeView_atom']))).trans
        (TwoThreadSync.rg_conj₂_le _ _ _ _ _ _ hg₁ hg₂ hE₁ hE₂)
    have hL : (RGAlgebra.iter (stepL (G ∩ G₁) ⊔ stepR (G ∩ G₂) ⊔ stepE E) : D) ≤ left I₁ := by
      rw [ParSpanLaws.left_iter, left_atom']
      exact RGAlgebra.iter_mono (TwoThreadSync.steps_mono subset_rfl Set.subset_union_right
        Set.subset_union_left)
    have hR : (RGAlgebra.iter (stepL (G ∩ G₁) ⊔ stepR (G ∩ G₂) ⊔ stepE E) : D) ≤ right I₂ := by
      rw [ParSpanLaws.right_iter, right_atom']
      exact RGAlgebra.iter_mono (TwoThreadSync.steps_mono Set.subset_union_right subset_rfl
        Set.subset_union_left)
    exact (conj₂_idem _).symm.le.trans (conj₂_mono (hJ.trans hL) (hJ.trans hR))
  have : Std.Associative (conj₂ : D → D → D) := ⟨conj₂_assoc⟩
  have : Std.Commutative (conj₂ : D → D → D) := ⟨conj₂_comm⟩
  calc (x₁ ∥ x₂) ⋒ I
      ≤ ((S₁ ⋒ x₁) ∥ (S₂ ⋒ x₂)) ⋒ I := conj_mono (par_mono hx₁ hx₂) le_rfl
    _ = merge ((left x₁ ⋒₂ right x₂) ⋒₂ (left S₁ ⋒₂ right S₂ ⋒₂ mergeView I)) := by
        rw [conj_comm, conj_par, ParSpanLaws.left_conj (D := D) S₁ x₁,
          ParSpanLaws.right_conj (D := D) S₂ x₂]
        congr 1
        ac_rfl
    _ ≤ merge ((left x₁ ⋒₂ right x₂) ⋒₂ (left I₁ ⋒₂ right I₂)) :=
        merge_mono (conj₂_mono le_rfl hZ)
    _ = (I₁ ⋒ x₁) ∥ (I₂ ⋒ x₂) := by
        rw [par_span, ParSpanLaws.left_conj (D := D) I₁ x₁,
          ParSpanLaws.right_conj (D := D) I₂ x₂]
        congr 1
        ac_rfl
    _ ≤ _ := par_mono ((conj_comm _ _).le.trans h₁) ((conj_comm _ _).le.trans h₂)

end RGAlgebra
