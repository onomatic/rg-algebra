import RGAlgebra.Presheaf.CoupledRefSim
import RGAlgebra.Assert
import RGAlgebra.Feasible
import RGAlgebra.Stepped

/-!
# Coupled refinement within a phase

A refinement may need a fact about the concrete state that holds only during part of a program:
a thread spinning on its predecessor knows it is queued, which the environment keeps but does not
start with. Coupled refinement along an environment (`CoupledRefS R G E`) can use such a fact:
if the program's own steps (its guarantee) and the environment's (in `E`) keep it between coupled
states,
a refinement proved under the coupling strengthened by it holds under the coupling itself, for
the program started where the fact holds (`CoupledRefS.phase`).

## Main results

* `test_seq_iter_atom_le` : from a state of `p`, iterated steps that keep `p` stay in `p`.
* `CoupledRefS.phase` : refinement under a coupling strengthened by a fact that the program's own
  steps and the environment's keep holds under the coupling, from a state of the fact.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf

set_option linter.unusedSectionVars false

section Invariant

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- From a state of `p`, iterated steps that keep `p` stay in `p`: each step, the program's or
the environment's, is between states of `p`. -/
theorem test_seq_iter_atom_le {p : Set σ} {g r : Set (σ × σ)}
    (hg : ∀ x ∈ g, x.1 ∈ p → x.2 ∈ p) (hr : ∀ x ∈ r, x.1 ∈ p → x.2 ∈ p) :
    (τ p ⨾ iter (atom g r) : C) ≤ iter (atom (g ∩ relOn p) (r ∩ relOn p)) := by
  refine le_iter ?_
  conv_lhs => rw [iter_unfold]
  rw [seq_sup_right, SeqAlgebra.seq_nil]
  refine sup_le_sup (test_le_nil _) ?_
  rw [← SeqAlgebra.seq_assoc, atom, seq_sup_right, Steps.test_step, SyncSteps.test_env,
    ← step_test_of (q := p) fun x (hx : x ∈ g ∧ x.1 ∈ p) => hg x hx.1 hx.2,
    ← env_test_of (q := p) fun x (hx : x ∈ r ∧ x.1 ∈ p) => hr x hx.1 hx.2,
    ← seq_sup_left, SeqAlgebra.seq_assoc]
  refine seq_mono_left (sup_le_sup (step_mono ?_) (env_mono ?_)) _
  · exact fun x hx => ⟨hx.1, hx.2, hg x hx.1 hx.2⟩
  · exact fun x hx => ⟨hx.1, hx.2, hr x hx.1 hx.2⟩

/-- A command that takes a step first, within a guarantee, takes a guaranteed step first. -/
theorem guar_conj_stepped_le (g : Set (σ × σ)) :
    (guar g : C) ⋒ stepped C σ ≤ atom g Set.univ ⨾ guar g := by
  have hs : (stepped C σ : C) =
      (π Set.univ ⊔ ε ∅) ⨾ chaos ⊔ (π ∅ ⊔ ε Set.univ) ⨾ stepped C σ := by
    rw [stepped]
    conv_lhs => rw [iter_unfold]
    simp only [seq_sup_left, nil_seq, env_empty, step_empty, sup_bot_eq, bot_sup_eq,
      SeqAlgebra.seq_assoc]
  have hg : (guar g : C) = nil ⊔ (π g ⊔ ε Set.univ) ⨾ guar g := by
    conv_lhs => rw [guar_eq_iter, iter_unfold, ← guar_eq_iter]
    rfl
  rw [hs, conj_sup, hg, conj_sup_left, conj_sup_left, SyncSteps.conj_nil_atom,
    SyncSteps.conj_nil_atom, bot_sup_eq, bot_sup_eq, SyncSteps.conj_sync, SyncSteps.conj_sync]
  refine sup_le (seq_mono ?_ ?_) (seq_mono ?_ ?_)
  · rw [← atom, ← atom, atom_conj_atom]
    exact atom_mono Set.inter_subset_left (Set.subset_univ _)
  · rw [← hg, conj_chaos]
  · rw [← atom, ← atom, atom_conj_atom]
    exact atom_mono Set.inter_subset_left (Set.subset_univ _)
  · rw [← hg]
    exact (conj_mono le_rfl stepped_le_chaos).trans (conj_chaos _).le

/-- Iterated padded steps within a guarantee are within it. -/
theorem iter_pstep_le_guar {r g : Set (σ × σ)} (h : Set.diagonal σ ∪ r ⊆ g) :
    (iter (pstep r) : C) ≤ guar g := by
  have hb : (pstep r : C) ≤ atom g Set.univ ⨾ guar g := by
    have hpg : (pstep r : C) ≤ guar g := (pstep_le_guar r).trans (guar_mono h)
    calc (pstep r : C) = pstep r ⋒ pstep r := (conj_idem _).symm
      _ ≤ guar g ⋒ stepped C σ := conj_mono hpg (pstep_le_stepped r)
      _ ≤ atom g Set.univ ⨾ guar g := guar_conj_stepped_le g
  rw [guar_eq_iter] at *
  exact (iter_mono hb).trans (iter_seq_iter_iter _).le

end Invariant

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] {γ α : Type}

/-- **A phase.** A refinement proved under the coupling strengthened by a fact `p` of the concrete
state holds under the coupling itself, for the program started where `p` holds, when the
program's own steps (its guarantee `w`) and the environment's keep `p` between coupled
states. -/
theorem CoupledRefS.phase [∀ σ, InfiniteSync (K σ) σ] {R : Set (γ × α)}
    {G E : Set ((γ × α) × (γ × α))} {p : Set γ} {w : Set (γ × γ)} {mc : K γ} {ma : K α}
    (hmc : mc ≤ guar w) (hw : ∀ x ∈ w, x.1 ∈ p → x.2 ∈ p)
    (hE : ∀ x ∈ E, x.1 ∈ R → x.2 ∈ R → x.1.1 ∈ p → x.2.1 ∈ p)
    (h : CoupledRefS {x | x ∈ R ∧ x.1 ∈ p} G E mc ma) :
    CoupledRefS R G E (τ p ⨾ mc) ma := by
  set q : Set (γ × α) := {x | x ∈ R ∧ x.1 ∈ p}
  set M : K (γ × α) := pull Prod.fst mc
  set I : K (γ × α) := RGAlgebra.iter (RGAlgebra.atom G E)
  set W : Set ((γ × α) × (γ × α)) := relPre Prod.fst w
  unfold CoupledRefS at *
  refine le_trans ?_ h
  have hqR : (τ q : K (γ × α)) ⨾ τ R = τ q := by
    rw [test_seq]; congr 1; exact inf_eq_left.mpr fun x hx => hx.1
  have hqq : (τ q : K (γ × α)) ⨾ τ q = τ q := by rw [test_seq, inf_idem]
  have hM : M ≤ guar W ⋒ M := by
    rw [← pull_guar]
    exact (conj_idem M).symm.le.trans (conj_mono ((pull _).map_mono hmc) le_rfl)
  have hIc : I ⋒ ⊥ = ⊥ := conj_bot_of_le_chaos (iter_atom_le_chaos G E)
  -- Runs coupled by `S` with steps in `G` and `E`.
  have hw' : ∀ S : Set (γ × α), (within S : K (γ × α)) ⋒ I =
      τ S ⨾ RGAlgebra.iter (RGAlgebra.atom (relOn S ∩ G) (relOn S ∩ E)) := by
    intro S
    rw [within, conj_comm, conj_test_seq hIc, conj_comm, iter_atom_conj_iter, atom_conj_atom]
  have hX : ∀ S : Set (γ × α), (within S ⋒ I : K (γ × α)) ⋒ ⊥ = ⊥ := fun S => by
    rw [conj_assoc, hIc,
      conj_bot_of_le_chaos ((within_le_iter S).trans (iter_atom_le_chaos _ _))]
  have hXg : ((within R ⋒ I : K (γ × α)) ⋒ guar W) ⋒ ⊥ = ⊥ := by
    rw [conj_assoc, guar_conj_bot, hX]
  -- From `q`, those runs whose program steps keep to `w` stay in `q`.
  have key : (τ q ⨾ ((within R ⋒ I) ⋒ guar W) : K (γ × α)) ≤ τ q ⨾ (within q ⋒ I) := by
    rw [hw' R, hw' q, conj_comm, conj_test_seq (guar_conj_bot W), ← SeqAlgebra.seq_assoc, hqR,
      ← SeqAlgebra.seq_assoc, hqq, guar_eq_iter, iter_atom_conj_iter, atom_conj_atom]
    calc (τ q ⨾ RGAlgebra.iter (RGAlgebra.atom (W ∩ (relOn R ∩ G))
          (Set.univ ∩ (relOn R ∩ E))) : K (γ × α))
        = τ q ⨾ (τ q ⨾ RGAlgebra.iter (RGAlgebra.atom (W ∩ (relOn R ∩ G))
          (Set.univ ∩ (relOn R ∩ E)))) := by rw [← SeqAlgebra.seq_assoc, hqq]
      _ ≤ τ q ⨾ RGAlgebra.iter (RGAlgebra.atom ((W ∩ (relOn R ∩ G)) ∩ relOn q)
          ((Set.univ ∩ (relOn R ∩ E)) ∩ relOn q)) :=
          seq_mono_right _ (test_seq_iter_atom_le
            (fun x ⟨hxw, ⟨_, hx₂⟩, _⟩ hx₁ => ⟨hx₂, hw _ hxw hx₁.2⟩)
            (fun x ⟨_, ⟨_, hx₂⟩, hxE⟩ hx₁ => ⟨hx₂, hE x hxE hx₁.1 hx₂ hx₁.2⟩))
      _ ≤ τ q ⨾ RGAlgebra.iter (RGAlgebra.atom (relOn q ∩ G) (relOn q ∩ E)) :=
          seq_mono_right _ (iter_mono (atom_mono (fun x ⟨⟨_, _, hG'⟩, hq⟩ => ⟨hq, hG'⟩)
            fun x ⟨⟨_, _, hE'⟩, hq⟩ => ⟨hq, hE'⟩))
  calc ((τ R ⨾ pull Prod.fst (τ p ⨾ mc)) ⋒ within R) ⋒ I
      = (within R ⋒ I) ⋒ (τ q ⨾ M) := by
        rw [(pull _).map_seq, pull_test, ← SeqAlgebra.seq_assoc, test_seq, conj_assoc,
          conj_comm]
        rfl
    _ ≤ (within R ⋒ I) ⋒ (τ q ⨾ (guar W ⋒ M)) := conj_mono le_rfl (seq_mono_right _ hM)
    _ = ((within R ⋒ I) ⋒ guar W) ⋒ (τ q ⨾ M) := by
        rw [← conj_test_seq (guar_conj_bot W)]
        simp only [conj_assoc]
    _ = τ q ⨾ (((within R ⋒ I) ⋒ guar W) ⋒ M) := conj_test_seq hXg q M
    _ = (τ q ⨾ ((within R ⋒ I) ⋒ guar W)) ⋒ (τ q ⨾ M) := Tests.test_seq_conj _ _ _
    _ ≤ (τ q ⨾ (within q ⋒ I)) ⋒ (τ q ⨾ M) := conj_mono key le_rfl
    _ = τ q ⨾ ((within q ⋒ I) ⋒ M) := (Tests.test_seq_conj _ _ _).symm
    _ = (within q ⋒ I) ⋒ (τ q ⨾ M) := (conj_test_seq (hX q) q M).symm
    _ = ((τ q ⨾ M) ⋒ within q) ⋒ I := by rw [conj_comm, conj_assoc]

end RGAlgebra
