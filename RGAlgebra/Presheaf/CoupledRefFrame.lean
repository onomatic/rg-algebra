import RGAlgebra.Presheaf.CoupledRefSim
import RGAlgebra.Presheaf.Keep

/-!
# The frame rule for coupled refinement

A piece of a program refined on its own states carries over to the whole state: the frame rule
for data refinement. The piece runs on states `γ₁`, refined by one on `α₁` under the coupling
`R₁` and the simulation `G₁` (`CoupledRefS`). On the whole states `γ` and `α`, mapping onto the
pieces by `fc` and `fa`, each side runs with its steps kept within `Ec` and `Ea` (`keep`), which
for a lens is: change the piece alone. Then the refinement holds under any coupling `R` of whole
states whose pieces are coupled by `R₁`, whatever it says of the rest (`CoupledRefS.keep`), when

* the simulation's steps of whole pairs, where the concrete side keeps its rest, are steps of
  `G₁` on the pieces that keep the abstract rest: the abstract side does not move what the piece
  does not own;
* the environment's steps are steps of `E₁` on the pieces.

The frame is any coupling of the rest. Nothing is asked of it here: which coupled runs exist,
and so whether the rest stays coupled, is the business of the bridge to data refinement
(`Implements.of_coupledRefS`), where the steps' keeping the rest is what keeps its coupling.

With `CoupledRefS.par`, threads on separate pieces are refined one piece at a time, each under
its own piece of the coupling (`CoupledRefS.par_pieces`).

## Main results

* `pull_within` : pulling back a state invariant.
* `CoupledRefS.pull` : coupled refinement pulled back to larger states.
* `CoupledRefS.keep` : the frame rule.
* `CoupledRefS.par_pieces` : threads on separate pieces, refined piece by piece.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf

universe u

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- Pulling back a state invariant: the runs staying where the map lands in it. -/
theorem pull_within {σ ρ : Type} (h : σ → ρ) (R : Set ρ) :
    pull h (within R : K ρ) = within (h ⁻¹' R) := by
  rw [within, (pull h).map_seq, pull_test, pull_iter, pull_atom, within]
  rfl

section Frame

variable {γ α γ₁ α₁ : Type} {R : Set (γ × α)} {G E : Set ((γ × α) × (γ × α))}
  {R₁ : Set (γ₁ × α₁)} {G₁ E₁ : Set ((γ₁ × α₁) × (γ₁ × α₁))} {c₁ : K γ₁} {a₁ : K α₁}
  (fc : γ → γ₁) (fa : α → α₁)

/-- Coupled refinement on the pieces is coupled refinement of the whole programs pulled back,
under a coupling and a simulation whose pieces are those of the pieces. -/
theorem CoupledRefS.pull (hfc : Function.Surjective fc) (hfa : Function.Surjective fa)
    (h : CoupledRefS R₁ G₁ E₁ c₁ a₁) (hR : R ⊆ Prod.map fc fa ⁻¹' R₁)
    (hG : G ⊆ relPre (Prod.map fc fa) G₁) (hE : E ⊆ relPre (Prod.map fc fa) E₁) :
    CoupledRefS R G E (Presheaf.pull fc c₁) (Presheaf.pull fa a₁) := by
  unfold CoupledRefS at *
  have hp : Function.Surjective (Prod.map fc fa) := hfc.prodMap hfa
  have h' := (Presheaf.pull (Prod.map fc fa)).map_mono h
  rw [pull_conj _ hp, pull_conj _ hp, (Presheaf.pull _).map_seq, pull_test, pull_within,
    pull_iter, pull_atom, ← pull_comp, ← pull_comp] at h'
  rw [← pull_comp, ← pull_comp]
  refine le_trans ?_ h'
  have hrel : relOn R ⊆ relOn (Prod.map fc fa ⁻¹' R₁) := fun _ hx => ⟨hR hx.1, hR hx.2⟩
  exact conj_mono (conj_mono (seq_mono_left (test_mono hR) _)
    (seq_mono (test_mono hR) (iter_mono (atom_mono hrel hrel)))) (iter_mono (atom_mono hG hE))

variable [∀ σ, GuarSeq (K σ) σ] [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]

/-- **The frame rule for coupled refinement.** A piece refined on its own states, each side run
on whole states changing only what `Ec` and `Ea` allow, is refined under any coupling of the
whole whose pieces are coupled, when the simulation's steps, where the concrete side keeps to
`Ec`, keep the abstract side to `Ea` and are the piece's simulation steps. -/
theorem CoupledRefS.keep (hfc : Function.Surjective fc) (hfa : Function.Surjective fa)
    (Ec : Set (γ × γ)) (Ea : Set (α × α)) (h : CoupledRefS R₁ G₁ E₁ c₁ a₁)
    (hR : R ⊆ Prod.map fc fa ⁻¹' R₁)
    (hG : G ∩ relPre Prod.fst Ec ⊆ relPre (Prod.map fc fa) G₁ ∩ relPre Prod.snd Ea)
    (hE : E ⊆ relPre (Prod.map fc fa) E₁) :
    CoupledRefS R G E (RGAlgebra.keep fc Ec c₁) (RGAlgebra.keep fa Ea a₁) := by
  have hp := CoupledRefS.pull fc fa hfc hfa h hR (fun _ hx => (hG hx).1) hE
  unfold CoupledRefS at *
  set G' := G ∩ relPre Prod.fst Ec
  rw [keep_apply, keep_apply, pull_conj _ Prod.fst_surjective, pull_conj _ Prod.snd_surjective,
    pull_guar, pull_guar]
  set x := Presheaf.pull Prod.fst (Presheaf.pull fc c₁)
  -- The concrete side's guarantee joins the simulation's steps.
  have hI : (guar (relPre Prod.fst Ec) : K (γ × α)) ⋒ RGAlgebra.iter (RGAlgebra.atom G E)
      = RGAlgebra.iter (RGAlgebra.atom G' E) := by
    rw [guar_eq_iter, iter_atom_conj_iter, atom_conj_atom, Set.univ_inter, Set.inter_comm]
  -- Those steps keep the abstract side to `Ea`.
  have hA : (RGAlgebra.iter (RGAlgebra.atom G' E) : K (γ × α)) =
      RGAlgebra.iter (RGAlgebra.atom G' E) ⋒ guar (relPre Prod.snd Ea) := by
    rw [guar_eq_iter, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ,
      Set.inter_eq_left.mpr fun _ hx => (hG hx).2]
  calc ((τ R ⨾ (guar (relPre Prod.fst Ec) ⋒ x)) ⋒ within R) ⋒ RGAlgebra.iter (RGAlgebra.atom G E)
      ≤ ((guar (relPre Prod.fst Ec) ⋒ (τ R ⨾ x)) ⋒ within R) ⋒ RGAlgebra.iter (RGAlgebra.atom G E)
        := by
        rw [Tests.test_seq_conj]
        exact conj_mono (conj_mono (conj_mono (test_seq_le _ _) le_rfl) le_rfl) le_rfl
    _ = ((τ R ⨾ x) ⋒ within R) ⋒ RGAlgebra.iter (RGAlgebra.atom G' E) := by
        rw [← hI]
        ac_rfl
    _ = guar (relPre Prod.snd Ea) ⋒ (((τ R ⨾ x) ⋒ within R) ⋒ RGAlgebra.iter (RGAlgebra.atom G' E))
        := by
        conv_lhs => rw [hA]
        ac_rfl
    _ ≤ _ := conj_mono le_rfl hp

end Frame

/-! ### Threads on separate pieces -/

section Pieces

variable {γ₁ γ₂ α₁ α₂ : Type}

/-- Steps keeping the first component. -/
def keepsFst {σ₁ σ₂ : Type} : Set ((σ₁ × σ₂) × (σ₁ × σ₂)) := {x | x.1.1 = x.2.1}

/-- Steps keeping the second component. -/
def keepsSnd {σ₁ σ₂ : Type} : Set ((σ₁ × σ₂) × (σ₁ × σ₂)) := {x | x.1.2 = x.2.2}

/-- The coupling of states in two pieces, each piece coupled on its own. -/
def pieceCpl (R₁ : Set (γ₁ × α₁)) (R₂ : Set (γ₂ × α₂)) : Set ((γ₁ × γ₂) × (α₁ × α₂)) :=
  Prod.map Prod.fst Prod.fst ⁻¹' R₁ ∩ Prod.map Prod.snd Prod.snd ⁻¹' R₂

variable [∀ σ, GuarSeq (K σ) σ] [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ₁] [Nonempty γ₂]
  [Nonempty α₁] [Nonempty α₂]
  {R₁ : Set (γ₁ × α₁)} {G₁ E₁ : Set ((γ₁ × α₁) × (γ₁ × α₁))} {c₁ : K γ₁} {a₁ : K α₁}
  {R₂ : Set (γ₂ × α₂)} {G₂ E₂ : Set ((γ₂ × α₂) × (γ₂ × α₂))} {c₂ : K γ₂} {a₂ : K α₂}
  {G E : Set (((γ₁ × γ₂) × (α₁ × α₂)) × ((γ₁ × γ₂) × (α₁ × α₂)))}

open TwoThreadAlgebra in
/-- **Threads on separate pieces are refined piece by piece.** Each thread changes its own
component of the state, and is refined on it under its own coupling and simulation; then the
threads in parallel are refined under the coupling of both pieces. The simulation of the whole
moves an abstract piece only with its concrete piece, and its steps on each piece are that
piece's simulation steps, or its environment's. -/
theorem CoupledRefS.par_pieces {D : Type*} [TwoThreadAlgebra D ((γ₁ × γ₂) × (α₁ × α₂))]
    [ParSpan (K ((γ₁ × γ₂) × (α₁ × α₂))) ((γ₁ × γ₂) × (α₁ × α₂)) D]
    [ParSpanLaws (K ((γ₁ × γ₂) × (α₁ × α₂))) ((γ₁ × γ₂) × (α₁ × α₂)) D]
    (h₁ : CoupledRefS R₁ G₁ E₁ c₁ a₁) (h₂ : CoupledRefS R₂ G₂ E₂ c₂ a₂)
    (hG₁ : G ∩ relPre Prod.fst keepsSnd ⊆
      relPre (Prod.map Prod.fst Prod.fst) G₁ ∩ relPre Prod.snd keepsSnd)
    (hG₂ : G ∩ relPre Prod.fst keepsFst ⊆
      relPre (Prod.map Prod.snd Prod.snd) G₂ ∩ relPre Prod.snd keepsFst)
    (hE₁ : E ∪ G ⊆ relPre (Prod.map Prod.fst Prod.fst) E₁)
    (hE₂ : E ∪ G ⊆ relPre (Prod.map Prod.snd Prod.snd) E₂) :
    CoupledRefS (pieceCpl R₁ R₂) G E
      (RGAlgebra.keep Prod.fst keepsSnd c₁ ∥ RGAlgebra.keep Prod.snd keepsFst c₂)
      (RGAlgebra.keep Prod.fst keepsSnd a₁ ∥ RGAlgebra.keep Prod.snd keepsFst a₂) :=
  (h₁.keep Prod.fst Prod.fst Prod.fst_surjective Prod.fst_surjective keepsSnd keepsSnd
      Set.inter_subset_left hG₁ hE₁).par (D := D)
    (h₂.keep Prod.snd Prod.snd Prod.snd_surjective Prod.snd_surjective keepsFst keepsFst
      Set.inter_subset_right hG₂ hE₂)

end Pieces

end RGAlgebra
