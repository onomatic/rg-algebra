import RGAlgebra.Presheaf.CoupledRefSim
import RGAlgebra.Presheaf.DataReifEnv

/-!
# Data refinement with explicit environments, by simulation

The bridges to data refinement (`Implements.of_sim`, `Implements.of_coupledRefS`,
`Implements.of_rgt_sim`) are stated for blocks, whose environment changes the observable part
alone. Here they are for blocks under explicit environments (`ImplementsE`): the concrete block
runs beside `Ec`, the abstract one beside `Ea`. Where a block's proof asks that changing the
observable part keep the coupling, these ask that each step of the concrete environment, from
coupled states, be matched by a step of the abstract environment that keeps them coupled (`hE`,
as in `ImplementsE.of_coupling`).

The coupled runs are as before, over states `U × γ × α`, but their environment steps are those
whose concrete part is a step of `Ec` and whose abstract part is one of `Ea`, between coupled
states (`envCpl`). Seen as pairs, these are the steps of `envPairE Ec Ea`, the environment of
coupled refinement in the bridges (`ImplementsE.of_coupledRefS`).

## Main definitions

* `envPairE Ec Ea` : steps of pairs, the concrete part in `Ec`, the abstract part in `Ea`.
* `coupledRunSE`, `CoupledLiftE` : coupled runs along a simulation, under both environments.

## Main results

* `ImplementsE.of_sim` : data refinement by a forward simulation.
* `ImplementsE.of_lift`, `coupledLiftE_of_guar`, `coupledLiftE_of_split`.
* `ImplementsE.of_coupledRefS`, `ImplementsE.of_coupledRefS_guar`, `ImplementsE.of_coupledRef`,
  `ImplementsE.of_coupledRef_guar` : coupled refinement of the programs gives it.
* `ImplementsE.of_rgt_sim`, `ImplementsE.of_rgt`, `ImplementsCE.of_rgt` : the rely-guarantee
  rule.

With `Ec = obsOnly vc` and `Ea = obsOnly va` the environment obligation `hE` follows from the
blocks' `hR` (`envMatch_of_obsOnly`).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf Optics

universe u v

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

section Coupled

variable {γ α U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

/-- Steps of pairs whose concrete part is a step of `Ec` and abstract part a step of `Ea`. -/
def envPairE (Ec : Set (γ × γ)) (Ea : Set (α × α)) : Set ((γ × α) × (γ × α)) :=
  {x | (x.1.1, x.2.1) ∈ Ec ∧ (x.1.2, x.2.2) ∈ Ea}

@[simp] theorem mem_envPairE {Ec : Set (γ × γ)} {Ea : Set (α × α)} {x : (γ × α) × (γ × α)} :
    x ∈ envPairE Ec Ea ↔ (x.1.1, x.2.1) ∈ Ec ∧ (x.1.2, x.2.2) ∈ Ea := Iff.rfl

/-- Coupled steps of both environments. -/
def envCpl (R : Set (γ × α)) (Ec : Set (γ × γ)) (Ea : Set (α × α)) :
    Set ((U × γ × α) × (U × γ × α)) :=
  relOn (cpl vc va R) ∩ relPre (pairOf vc va) (envPairE Ec Ea)

/-- Coupled runs from `Q` whose program steps are steps of `G2`, seen as pairs, and whose
environment steps are both environments'; after an environment step that is one of `B` on the
concrete side, anything may happen. -/
def coupledRunSE (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) (Ec : Set (γ × γ))
    (Ea : Set (α × α)) (B : Set (γ × γ)) (Q : Set (U × γ × α)) : K (U × γ × α) :=
  τ Q ⨾ iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea) ⊔
    ε (envCpl vc va R Ec Ea ∩ relPre (cOf vc) B) ⨾ ⊤)

/-- The blocks' environments match: changing the observable part alike keeps the coupling. -/
theorem envMatch_of_obsOnly (R : Set (γ × α))
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R) :
    ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ obsOnly vc →
      ∃ a', (a, a') ∈ obsOnly va ∧ (c', a') ∈ R ∧ vc.get c' = va.get a' := by
  intro c a c' hca hg (hc : vc.set c (vc.get c') = c')
  refine ⟨va.set a (vc.get c'), ?_, ?_, ?_⟩
  · change va.set a (va.get (va.set a (vc.get c'))) = va.set a (vc.get c')
    rw [va.get_set]
  · have h := hR c a (vc.get c') hca hg
    rwa [hc] at h
  · rw [va.get_set]

/-- **Lifting a block to coupled runs, under both environments.** From coupled starts, the
concrete block's program steps of `gD`, matched by a forward simulation, its environment's steps
of `Ec`, each matched by one of `Ea`, and its aborts after an environment step of `B`, lift to
coupled runs. -/
theorem le_push_coupledRunSE [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ}
    {ia : Set α} {gD B : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ Ec)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    (τ ic ⨾ iter (atom gD Ec ⊔ ε B ⨾ ⊤) : K γ) ≤
      push (cOf (α := α) vc)
        (coupledRunSE vc va R G2 Ec Ea B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia)) := by
  set Rp := cpl vc va R
  set Q0 := Rp ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia
  have hpc := cOf_surjective (α := α) vc
  -- Coupled states share their observable part.
  have hRp : ∀ p ∈ Rp, vc.get (cOf vc p) = va.get (aOf va p) := fun p _ => by
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
  -- A coupled state for a concrete and an abstract state with the same observable part.
  have hmk : ∀ c a, (c, a) ∈ R → vc.get c = va.get a →
      ((vc.get c, c, a) : U × γ × α) ∈ Rp ∧ cOf vc (vc.get c, c, a) = c ∧
        aOf va (vc.get c, c, a) = a := by
    intro c a hca hg
    have hc : cOf vc ((vc.get c, c, a) : U × γ × α) = c := vc.set_get c
    have ha : aOf va ((vc.get c, c, a) : U × γ × α) = a := by
      change va.set a (vc.get c) = a
      rw [hg, va.set_get]
    refine ⟨?_, hc, ha⟩
    change (cOf vc _, aOf va _) ∈ R
    rw [hc, ha]
    exact hca
  -- A step of the concrete environment lifts to a coupled step of both environments.
  have hlift_env : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ Rp, cOf vc p' = y ∧ (p, p') ∈ envCpl vc va R Ec Ea := by
    intro p hp y hy
    obtain ⟨a', ha', hya', hg'⟩ := hE _ _ _ hp (hRp p hp) hy
    obtain ⟨hp', hc', haa'⟩ := hmk y a' hya' hg'
    refine ⟨_, hp', hc', ⟨hp, hp'⟩, ?_, ?_⟩
    · change (cOf vc p, cOf vc _) ∈ Ec
      rw [hc']
      exact hy
    · change (aOf va p, aOf va _) ∈ Ea
      rw [haa']
      exact ha'
  -- So does one after which the concrete block aborts.
  have hlift_ab : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ B →
      ∃ p', cOf vc p' = y ∧ (p, p') ∈ envCpl vc va R Ec Ea ∩ relPre (cOf vc) B := by
    intro p hp y hy
    obtain ⟨p', -, hp'y, hpp'⟩ := hlift_env p hp y (hB hy)
    refine ⟨p', hp'y, hpp', ?_⟩
    change (cOf vc p, cOf vc p') ∈ B
    rw [hp'y]
    exact hy
  -- A program step from a coupled state lifts, the simulation choosing the abstract step.
  have hlift_prog : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ gD →
      ∃ p' ∈ Rp, cOf vc p' = y ∧ (p, p') ∈ relOn Rp ∩ relPre (pairOf vc va) G2 := by
    intro p hp y hy
    obtain ⟨a, hya, hyg, hGA⟩ := hsim _ _ _ hp (hRp p hp) hy
    obtain ⟨hp', hc', ha'⟩ := hmk y a hya hyg
    refine ⟨_, hp', hc', ⟨hp, hp'⟩, ?_⟩
    change ((cOf vc p, aOf va p), (cOf vc _, aOf va _)) ∈ G2
    rw [hc', ha']
    exact hGA
  have htQ : (τ Q0 ⨾ τ Rp : K (U × γ × α)) = τ Q0 := by
    rw [test_seq, inf_eq_left.mpr fun p hp => hp.1.1]
  have hstart : (τ ic : K γ) ≤ push (cOf (α := α) vc) (τ Q0) := by
    refine (test_mono fun c hc => ?_).trans (test_image_le _ hpc Q0)
    obtain ⟨a, ha, hca, hg⟩ := hinit c hc
    obtain ⟨hp, hc', ha'⟩ := hmk c a hca hg
    refine ⟨_, ⟨⟨hp, ?_⟩, ?_⟩, hc'⟩
    · change cOf vc _ ∈ ic
      rw [hc']
      exact hc
    · change aOf va _ ∈ ia
      rw [ha']
      exact ha
  have h := push_seq_iter_abort_le (cOf vc) hpc Rp hlift_prog hlift_env hlift_ab
    (τ Q0 : K (U × γ × α))
  rw [htQ] at h
  exact (seq_mono_left hstart _).trans h

/-- **Data refinement by a forward simulation, under explicit environments.** As
`Implements.of_sim`, with the environments' match `hE` for the coupling kept by changes to the
observable part. -/
theorem ImplementsE.of_sim [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)}
    {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α} {gD B : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ Ec)
    (hshape : τ ic ⨾ (mc ⋒ envOf K Ec) ≤ iter (atom gD Ec ⊔ ε B ⨾ ⊤))
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (hint : pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ envOf K Ec)) ⋒
        coupledRunSE vc va R G2 Ec Ea B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ envOf K Ea))) :
    ImplementsE vc Ec ic mc va Ea ia ma := by
  set X : K γ := τ ic ⨾ (mc ⋒ envOf K Ec)
  set W : K (U × γ × α) :=
    coupledRunSE vc va R G2 Ec Ea B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia)
  have hpc := cOf_surjective (α := α) vc
  have hlift : X ≤ push (cOf (α := α) vc) W :=
    calc X = τ ic ⨾ X := by rw [← SeqAlgebra.seq_assoc, test_seq, inf_idem]
      _ ≤ τ ic ⨾ iter (atom gD Ec ⊔ ε B ⨾ ⊤) := seq_mono_right _ hshape
      _ ≤ _ := le_push_coupledRunSE vc va R G2 hE hinit hB hsim
  have hfrob : X ≤ push (cOf (α := α) vc) (W ⋒ pull (cOf (α := α) vc) X) := by
    rw [push_conj_pull _ hpc]
    calc X = X ⋒ X := (conj_idem X).symm
      _ ≤ _ := conj_mono hlift le_rfl
  have hint' : push (aOf va) (W ⋒ pull (cOf (α := α) vc) X) ≤ τ ia ⨾ (ma ⋒ envOf K Ea) := by
    rw [gc, conj_comm]
    exact hint
  calc blockE vc Ec ic mc = push vc.get X := rfl
    _ ≤ push vc.get (push (cOf (α := α) vc) (W ⋒ pull (cOf (α := α) vc) X)) :=
        push_mono _ hfrob
    _ = push Prod.fst (W ⋒ pull (cOf (α := α) vc) X) := by
        rw [← push_comp, get_comp_cOf vc]
    _ = push va.get (push (aOf va) (W ⋒ pull (cOf (α := α) vc) X)) := by
        rw [← push_comp, get_comp_aOf va]
    _ ≤ blockE va Ea ia ma := push_mono _ hint'

/-! ### Lifting to coupled runs -/

omit [Presheaf K] in
/-- Coupled runs with no aborting step. -/
theorem coupledRunSE_empty (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    (Ec : Set (γ × γ)) (Ea : Set (α × α)) (Q : Set (U × γ × α)) :
    (coupledRunSE vc va R G2 Ec Ea ∅ Q : K (U × γ × α)) = τ Q ⨾ iter (atom
      (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea)) := by
  rw [coupledRunSE, show relPre (cOf vc) (∅ : Set (γ × γ)) = ∅ from
    Set.eq_empty_of_forall_notMem fun _ h => h, Set.inter_empty, iter_sup_abort_empty]

/-- The concrete block, under its environment, lifts to coupled runs along the simulation `G2`
beside the concrete block itself. -/
def CoupledLiftE (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) (Ec : Set (γ × γ))
    (Ea : Set (α × α)) (ic : Set γ) (ia : Set α) (mc : K γ) : Prop :=
  τ ic ⨾ (mc ⋒ envOf K Ec) ≤ push (cOf (α := α) vc)
    (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
      (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea)) ⋒
        pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ envOf K Ec))))

/-- **Data refinement from coupled runs, under explicit environments.** -/
theorem ImplementsE.of_lift [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} (hL : CoupledLiftE vc va R G2 Ec Ea ic ia mc)
    (hint : τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea)) ⋒
          pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ envOf K Ec))) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ envOf K Ea))) :
    ImplementsE vc Ec ic mc va Ea ia ma :=
  calc blockE vc Ec ic mc = push vc.get (τ ic ⨾ (mc ⋒ envOf K Ec)) := rfl
    _ ≤ push vc.get (push (cOf (α := α) vc) _) := push_mono _ hL
    _ = push Prod.fst _ := by rw [← push_comp, get_comp_cOf vc]
    _ = push va.get (push (aOf va) _) := by rw [← push_comp, get_comp_aOf va]
    _ ≤ blockE va Ea ia ma := push_mono _ ((gc _ _ _).mpr hint)

/-- The steps of `gD`, from coupled states, lift to coupled runs along the simulation. -/
theorem shapeE_le_push_coupled [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ}
    {ia : Set α} {gD : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    (τ ic ⨾ iter (atom gD Ec) : K γ) ≤ push (cOf (α := α) vc)
      (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea))) := by
  have h := le_push_coupledRunSE (K := K) vc va R G2 (ic := ic) (ia := ia) hE hinit
    (Set.empty_subset _) hsim
  rwa [iter_sup_abort_empty, coupledRunSE_empty] at h

/-- **A block guaranteeing its steps lifts to coupled runs**, under explicit environments. -/
theorem coupledLiftE_of_guar [Nonempty γ] [Nonempty α] [ImmediateAborts (K γ)]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ} {ia : Set α} {mc : K γ}
    {gD : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hg : Guarantees gD mc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    CoupledLiftE vc va R G2 Ec Ea ic ia mc := by
  have hK := shapeE_le_push_coupled (K := K) vc va R G2 (Ea := Ea) hE hinit hsim
  -- Every concrete start lifts to a coupled one.
  have hP : ic ⊆ cOf (α := α) vc '' (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) := by
    intro c hc
    obtain ⟨a, ha, hca, hg⟩ := hinit c hc
    have hcc : cOf (α := α) vc (vc.get c, c, a) = c := vc.set_get c
    have haa : aOf (γ := γ) va (vc.get c, c, a) = a := by
      change va.set a (vc.get c) = a
      rw [hg, va.set_get]
    refine ⟨(vc.get c, c, a), ⟨⟨?_, ?_⟩, ?_⟩, hcc⟩
    · change (cOf vc (vc.get c, c, a), aOf va (vc.get c, c, a)) ∈ R
      rw [hcc, haa]
      exact hca
    · change cOf vc (vc.get c, c, a) ∈ ic
      rw [hcc]
      exact hc
    · change aOf va (vc.get c, c, a) ∈ ia
      rw [haa]
      exact ha
  have hI : (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
      (envCpl vc va R Ec Ea)) : K (U × γ × α)) ≤ chaos := by
    rw [chaos_eq_iter]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  -- The block, beside its environment, takes steps of `gD` before it aborts.
  have hX : τ ic ⨾ (mc ⋒ envOf K Ec) ≤
      (τ ic ⨾ iter (atom gD Ec)) ⋒ (τ ic ⨾ (mc ⋒ envOf K Ec)) := by
    rw [← Tests.test_seq_conj]
    refine seq_mono_right _ ?_
    have he : (guar gD : K γ) ⋒ envOf K Ec = iter (atom gD Ec) := by
      rw [guar_eq_iter, envOf, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ,
        Set.univ_inter]
    calc mc ⋒ envOf K Ec ≤ (guar gD ⋒ mc) ⋒ envOf K Ec := conj_mono hg le_rfl
      _ = (guar gD ⋒ envOf K Ec) ⋒ (mc ⋒ envOf K Ec) := by
          rw [← conj_idem (envOf K Ec)]
          ac_rfl
      _ = _ := by rw [he]
  exact le_push_of_guar _ (cOf_surjective (α := α) vc) hP hI hX hK

/-- A concrete program split into what it does without aborting and the runs after which it
aborts, each taking program steps of `gD`, lifts to coupled runs, under explicit
environments. -/
theorem coupledLiftE_of_split [Nonempty γ] [Nonempty α] [∀ σ, Subsystems.{v} (K σ) σ]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ} {ia : Set α} {mc mn mab : K γ}
    {gD : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit mc mn mab) (hn : mn ≤ guar gD) (ha : mab ≤ guar gD)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    CoupledLiftE vc va R G2 Ec Ea ic ia mc := by
  have hK := shapeE_le_push_coupled (K := K) vc va R G2 (Ea := Ea) hE hinit hsim
  have hshape : ∀ m : K γ, m ≤ guar gD →
      τ ic ⨾ (m ⋒ envOf K Ec) ≤ τ ic ⨾ iter (atom gD Ec) := fun m hm => by
    refine seq_mono_right _ ((conj_mono hm le_rfl).trans (le_of_eq ?_))
    rw [guar_eq_iter, envOf, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ,
      Set.univ_inter]
  have hchaos : (τ ic ⨾ iter (atom gD Ec) : K γ) ≤ chaos := by
    refine (test_seq_le _ _).trans ?_
    rw [chaos_eq_iter]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  have hs := (hsplit.conj_iter_atom Set.univ Ec).test_seq ic
  exact le_push_of_split _ (cOf_surjective (α := α) vc) hs ((hshape mn hn).trans hchaos)
    ((hshape mab ha).trans hchaos) ((hshape mn hn).trans hK) ((hshape mab ha).trans hK)

end Coupled

/-! ### Coupled refinement of the programs -/

section Bridge

variable {γ α U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

/-- Coupled refinement by a simulation, under both environments seen as pairs, gives data
refinement under explicit environments, for a concrete block that lifts to coupled runs. -/
theorem ImplementsE.of_coupledRefS_lift [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} (hL : CoupledLiftE vc va R G2 Ec Ea ic ia mc)
    (h : CoupledRefS (cplObs vc va R) G2 (envPairE Ec Ea) mc ma) :
    ImplementsE vc Ec ic mc va Ea ia ma := by
  set Ro := cplObs vc va R
  refine ImplementsE.of_lift vc va R G2 hL ?_
  set X : K γ := τ ic ⨾ (mc ⋒ envOf K Ec)
  set S0 : Set (γ × α) := {x | x ∈ Ro ∧ x.1 ∈ ic ∧ x.2 ∈ ia}
  set J : K (γ × α) := iter (atom (relOn Ro ∩ G2) (relOn Ro ∩ envPairE Ec Ea))
  have hRo : ∀ p ∈ cpl vc va R, pairOf vc va p ∈ Ro := fun p hp => by
    refine ⟨hp, ?_⟩
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
  have hsnd : Function.Surjective (Prod.snd : γ × α → α) :=
    fun a => ⟨(Classical.arbitrary γ, a), rfl⟩
  have hc : cOf (α := α) vc = Prod.fst ∘ pairOf vc va := rfl
  have ha' : aOf (γ := γ) va = Prod.snd ∘ pairOf vc va := rfl
  rw [ha', pull_comp, ← gc, hc, pull_comp]
  have hpush1 : push (pairOf vc va) (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) :
      K (U × γ × α)) ≤ τ S0 := by
    refine (gc _ _ _).mpr ?_
    rw [pull_test]
    exact test_mono fun p hp => ⟨hRo p hp.1.1, hp.1.2, hp.2⟩
  have hpushI : push (pairOf vc va) (iter (atom (relOn (cpl vc va R) ∩
      relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea)) : K (U × γ × α)) ≤ J := by
    refine push_iter_le _ (push_atom_le _ ?_ ?_)
    · rintro x ⟨⟨hp, hp'⟩, hG⟩
      exact ⟨⟨hRo _ hp, hRo _ hp'⟩, hG⟩
    · rintro x ⟨⟨hp, hp'⟩, he⟩
      exact ⟨⟨hRo _ hp, hRo _ hp'⟩, he⟩
  have hrange : pull (pairOf vc va) (pull Prod.fst X) =
      pull (pairOf vc va) (τ (Set.range (pairOf vc va)) ⨾ pull Prod.fst X) := by
    rw [(pull (pairOf vc va)).map_seq (τ (Set.range (pairOf vc va))), pull_test,
      Set.preimage_range, show (τ Set.univ : K (U × γ × α)) = nil from test_top, nil_seq]
  have hPm : pull (Prod.fst : γ × α → γ) X ≤ pull Prod.fst mc :=
    (pull _).map_mono ((test_seq_le _ _).trans
      ((conj_mono le_rfl (envOf_le_chaos Ec)).trans (conj_chaos _).le))
  -- The runs of `J` are runs staying in `Ro` and runs of the simulation's steps.
  have hJ2 : J ≤ iter (atom (relOn Ro) (relOn Ro)) ⋒ iter (atom G2 (envPairE Ec Ea)) :=
    (conj_idem J).symm.le.trans (conj_mono
      (iter_mono (atom_mono Set.inter_subset_left Set.inter_subset_left))
      (iter_mono (atom_mono Set.inter_subset_right Set.inter_subset_right)))
  have hcr : τ Ro ⨾ ((iter (atom (relOn Ro) (relOn Ro)) ⋒ iter (atom G2 (envPairE Ec Ea))) ⋒
      pull Prod.fst mc) ≤ pull Prod.snd ma :=
    calc τ Ro ⨾ ((iter (atom (relOn Ro) (relOn Ro)) ⋒ iter (atom G2 (envPairE Ec Ea))) ⋒
          pull Prod.fst mc)
        = τ Ro ⨾ ((pull Prod.fst mc ⋒ iter (atom (relOn Ro) (relOn Ro))) ⋒
            iter (atom G2 (envPairE Ec Ea))) := by ac_rfl
      _ = (τ Ro ⨾ (pull Prod.fst mc ⋒ iter (atom (relOn Ro) (relOn Ro)))) ⋒
            (τ Ro ⨾ iter (atom G2 (envPairE Ec Ea))) := Tests.test_seq_conj _ _ _
      _ ≤ ((τ Ro ⨾ pull Prod.fst mc) ⋒ within Ro) ⋒ iter (atom G2 (envPairE Ec Ea)) := by
          rw [Tests.test_seq_conj]
          exact conj_mono le_rfl (test_seq_le _ _)
      _ ≤ pull Prod.snd ma := h
  have hJ : τ S0 ⨾ J ≤ pull Prod.snd (envOf K Ea) := by
    refine (test_seq_le _ _).trans ?_
    rw [envOf, pull_iter, pull_atom, relPre_univ]
    exact iter_mono (atom_mono (Set.subset_univ _) fun x hx => hx.2.2)
  have hM : τ S0 ⨾ (J ⋒ pull Prod.fst X) ≤ pull Prod.snd ma :=
    (seq_mono (test_mono fun x hx => hx.1) (conj_mono hJ2 hPm)).trans hcr
  calc push (pairOf vc va) (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
          (envCpl vc va R Ec Ea)) ⋒ pull (pairOf vc va) (pull Prod.fst X)))
      ≤ τ S0 ⨾ (J ⋒ pull Prod.fst X) := by
        refine (push_seq_le _ _ _).trans (seq_mono hpush1 ?_)
        rw [hrange, push_conj_pull_test]
        exact conj_mono hpushI (test_seq_le _ _)
    _ = τ (Prod.snd ⁻¹' ia) ⨾ ((τ S0 ⨾ J) ⋒ (τ S0 ⨾ (J ⋒ pull Prod.fst X))) := by
        rw [← Tests.test_seq_conj, ← conj_assoc, conj_idem, ← SeqAlgebra.seq_assoc, test_seq,
          inf_eq_right.mpr fun x hx => hx.2.2]
    _ ≤ τ (Prod.snd ⁻¹' ia) ⨾ (pull Prod.snd (envOf K Ea) ⋒ pull Prod.snd ma) :=
        seq_mono_right _ (conj_mono hJ hM)
    _ = pull Prod.snd (τ ia ⨾ (ma ⋒ envOf K Ea)) := by
        rw [(pull _).map_seq, pull_test, pull_conj _ hsnd, conj_comm]

/-- **Coupled refinement by a simulation gives data refinement under explicit environments.**
As `Implements.of_coupledRefS`: each concrete environment step from coupled states is matched by
an abstract one (`hE`), each concrete program step by a step of pairs in `G2` (`hsim`), and the
programs are refined along those steps, the environments' steps seen as pairs
(`envPairE Ec Ea`). -/
theorem ImplementsE.of_coupledRefS [Nonempty γ] [Nonempty α] [∀ σ, Subsystems.{v} (K σ) σ]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ} {ia : Set α} {mc mn mab : K γ}
    {ma : K α} {gD : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit mc mn mab) (hn : mn ≤ guar gD) (ha : mab ≤ guar gD)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (h : CoupledRefS (cplObs vc va R) G2 (envPairE Ec Ea) mc ma) :
    ImplementsE vc Ec ic mc va Ea ia ma :=
  ImplementsE.of_coupledRefS_lift vc va R G2
    (coupledLiftE_of_split vc va R G2 hE hinit hsplit hn ha hsim) h

/-- **The same, for a concrete program guaranteeing its steps**, as threads with assertions in
parallel do. -/
theorem ImplementsE.of_coupledRefS_guar [Nonempty γ] [Nonempty α] [ImmediateAborts (K γ)]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α}
    {gD : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hg : Guarantees gD mc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (h : CoupledRefS (cplObs vc va R) G2 (envPairE Ec Ea) mc ma) :
    ImplementsE vc Ec ic mc va Ea ia ma :=
  ImplementsE.of_coupledRefS_lift vc va R G2
    (coupledLiftE_of_guar vc va R G2 hE hinit hg hsim) h

/-- **Coupled refinement of the programs gives data refinement under explicit environments**,
for program steps keeping a concrete state coupled. -/
theorem ImplementsE.of_coupledRef [Nonempty γ] [Nonempty α] [∀ σ, Subsystems.{v} (K σ) σ]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) {Ec : Set (γ × γ)} {Ea : Set (α × α)}
    {ic : Set γ} {ia : Set α} {mc mn mab : K γ} {ma : K α} {gD : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit mc mn mab) (hn : mn ≤ guar gD) (ha : mab ≤ guar gD)
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R)
    (h : CoupledRef (cplObs vc va R) mc ma) :
    ImplementsE vc Ec ic mc va Ea ia ma :=
  ImplementsE.of_coupledRefS vc va R Set.univ hE hinit hsplit hn ha
    (sim_univ_of_keeps vc va R hgD) (.of_coupledRef h)

/-- **The same, for a concrete program guaranteeing its steps.** -/
theorem ImplementsE.of_coupledRef_guar [Nonempty γ] [Nonempty α] [ImmediateAborts (K γ)]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) {Ec : Set (γ × γ)} {Ea : Set (α × α)}
    {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α} {gD : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hg : Guarantees gD mc)
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R)
    (h : CoupledRef (cplObs vc va R) mc ma) :
    ImplementsE vc Ec ic mc va Ea ia ma :=
  ImplementsE.of_coupledRefS_guar vc va R Set.univ hE hinit hg
    (sim_univ_of_keeps vc va R hgD) (.of_coupledRef h)

end Bridge

/-! ### The rely-guarantee rule -/

section RGT

variable {γ α U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

/-- **Data refinement of a rely-guarantee specification under explicit environments, by a
forward simulation.** As `Implements.of_rgt_sim`, each side under its environment:

* `hE` : each concrete environment step from coupled states is matched by an abstract one;
* `hr` : between coupled states, a step of both environments that the abstract rely allows, the
  concrete rely allows;
* `hsim` : each step of the concrete guarantee is matched by one of the abstract guarantee;
* `hq` : the concrete postcondition gives the abstract one, between coupled states the abstract
  side reached by steps of its environment and guarantee. -/
theorem ImplementsE.of_rgt_sim [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ}
    {ia : Set α} {mc : K γ} {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgt rc gc qc)
    (hr : ∀ c a c' a', (c, a) ∈ R → vc.get c = va.get a → (c', a') ∈ R → vc.get c' = va.get a' →
      (c, c') ∈ Ec → (a, a') ∈ Ea → (a, a') ∈ ra → (c, c') ∈ rc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gc →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ (a, a') ∈ ga)
    (hq : ∀ c a c' a', c ∈ ic → a ∈ ia → (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ qc → (a, a') ∈ relRTC (Ea ∪ ga) →
      (a, a') ∈ qa) :
    ImplementsE vc Ec ic mc va Ea ia (rgt ra ga qa) := by
  set Rp := cpl vc va R
  set Q0 := Rp ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia
  set O := Ec
  set B : Set (γ × γ) := O ∩ rcᶜ
  set E : Set ((U × γ × α) × (U × γ × α)) := envCpl vc va R Ec Ea
  set D : Set ((U × γ × α) × (U × γ × α)) := relOn Rp ∩ relPre (aOf va) ga
  set B' := E ∩ relPre (cOf vc) B
  set Ea' := relPre (aOf va) Ea
  set I' : K (U × γ × α) := iter (atom D E ⊔ ε B' ⨾ ⊤)
  set Hc : K γ := envOf K Ec
  have hpc := cOf_surjective (α := α) vc
  have hpa := aOf_surjective (γ := γ) va
  have hRp : ∀ p ∈ Rp, vc.get (cOf vc p) = va.get (aOf va p) := fun p _ => by
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
  -- The concrete block takes steps of its guarantee, and aborts only after the environment
  -- changes the observable part in a way its rely does not allow.
  have hrgt : (rgt rc gc qc : K γ) ≤ rgSpec rc gc := by
    calc (rgt rc gc qc : K γ) ≤ guar gc ⋒ rely rc ⋒ chaos :=
          conj_mono le_rfl ((tspec_le_pspec _).trans (pspec_le_chaos _))
      _ = rgSpec rc gc := by rw [conj_chaos, conj_comm, rely_conj_guar_eq]
  have hshape : τ ic ⨾ (mc ⋒ Hc) ≤ iter (atom gc O ⊔ ε B ⨾ ⊤) := by
    calc τ ic ⨾ (mc ⋒ Hc) ≤ mc ⋒ Hc := test_seq_le _ _
      _ ≤ rgSpec rc gc ⋒ iter (atom Set.univ O ⊔ ε ∅ ⨾ ⊤) := by
          rw [iter_sup_abort_empty]
          exact conj_mono (hmc.trans hrgt) le_rfl
      _ ≤ iter (atom gc O ⊔ ε B ⨾ ⊤) :=
          rgSpec_conj_iter_abort_le Set.inter_subset_left (fun _ hx => Or.inl hx.2)
            (fun _ hx => ⟨hx.2, hx.1⟩) (Set.empty_subset _)
  refine ImplementsE.of_sim vc va R (liftA ga) hE hinit Set.inter_subset_left hshape hsim ?_
  -- The pulled-up concrete block, kept coupled, is the pulled-up specification.
  set X : K γ := τ ic ⨾ (mc ⋒ Hc)
  have hXr : pull (cOf (α := α) vc) X ≤ rgt (relPre (cOf vc) rc) (relPre (cOf vc) gc)
      (relPre (cOf vc) qc) := by
    rw [← pull_rgt _ hpc]
    refine (pull (cOf (α := α) vc)).map_mono ?_
    have hHc : Hc ≤ chaos := envOf_le_chaos Ec
    calc X ≤ mc ⋒ Hc := test_seq_le _ _
      _ ≤ mc ⋒ chaos := conj_mono le_rfl hHc
      _ ≤ rgt rc gc qc := by rw [conj_chaos]; exact hmc
  set Sc : K (U × γ × α) := rgSpec (relPre (cOf vc) rc) (relPre (cOf vc) gc)
  set Sa : K (U × γ × α) := rgSpec (relPre (aOf va) ra) (relPre (aOf va) ga)
  set Tc : K (U × γ × α) := tspec (relPre (cOf vc) qc)
  set Ta : K (U × γ × α) := tspec (relPre (aOf va) qa)
  set Ha : K (U × γ × α) := iter (atom Set.univ Ea')
  set Ab : K (U × γ × α) := iter (atom Set.univ Set.univ ⊔ ε B' ⨾ ⊤)
  have hrgtS : ∀ (r g q : Set ((U × γ × α) × (U × γ × α))),
      (rgt r g q : K (U × γ × α)) = rgSpec r g ⋒ tspec q := fun r g q => by
    rw [rgt, conj_comm (guar g), rely_conj_guar_eq]
  have hXb : pull (cOf (α := α) vc) X ⋒ ⊥ = ⊥ := by
    refine le_bot_iff.mp ((conj_mono (hXr.trans (?_ : _ ≤ Sc)) le_rfl).trans
      (rgSpec_conj_bot (relPre (cOf vc) rc) (relPre (cOf vc) gc)).le)
    rw [hrgtS]
    exact (conj_mono le_rfl ((tspec_le_pspec _).trans (pspec_le_chaos _))).trans
      (conj_chaos _).le
  have hpullA : pull (aOf va) (τ ia ⨾ (rgt ra ga qa ⋒ envOf K Ea)) =
      τ (aOf va ⁻¹' ia) ⨾ ((Sa ⋒ Ta) ⋒ Ha) := by
    rw [(pull (aOf va)).map_seq, pull_test, pull_conj _ hpa, pull_rgt _ hpa, envOf,
      pull_iter, pull_atom, relPre_univ, hrgtS]
  -- Coupled steps of the environment change only the observable part, on either side; where
  -- the abstract rely allows one, so does the concrete.
  have hEa : E ⊆ Ea' := fun _ hx => hx.2.2
  have hErc : ∀ x ∈ E, x ∈ relPre (aOf va) ra → x ∈ relPre (cOf vc) rc := fun x hx hra =>
    hr _ _ _ _ hx.1.1 (hRp _ hx.1.1) hx.1.2 (hRp _ hx.1.2) hx.2.1 hx.2.2 hra
  have hB'a : B' ⊆ (relPre (aOf va) ra)ᶜ ∩ Ea' := fun x hx =>
    ⟨fun hra => hx.2.2 (hErc x hx.1 hra), hEa hx.1⟩
  -- Chains of coupled steps are, on the abstract side, chains of abstract guarantee steps and
  -- changes to the observable part.
  have hreach : relRTC (E ∪ D) ⊆ relPre (aOf va) (relRTC (Ea ∪ ga)) := by
    refine (relRTC_mono ?_).trans (relRTC_relPre_subset (aOf va) (Ea ∪ ga))
    rintro x (hx | hx)
    · exact Or.inl (hEa hx)
    · exact Or.inr hx.2
  -- Coupled runs, that may abort, are runs that do not abort beside chaos that may.
  have hW : τ Q0 ⨾ I' ≤ (τ Q0 ⨾ iter (atom D E)) ⋒ Ab :=
    calc τ Q0 ⨾ I' ≤ τ Q0 ⨾ (iter (atom D E) ⋒ Ab) :=
          seq_mono_right _ (iter_abort_le_conj Set.inter_subset_left)
      _ ≤ (τ Q0 ⨾ iter (atom D E)) ⋒ (τ Q0 ⨾ Ab) := test_seq_conj_le _ _ _
      _ ≤ _ := conj_mono le_rfl (test_seq_le _ _)
  have hWI : τ Q0 ⨾ I' ≤ I' := test_seq_le _ _
  -- The rely-guarantee part: aborting where the abstract rely does.
  have hS : Sc ⋒ (τ Q0 ⨾ I') ≤ Sa ⋒ Ha := by
    calc Sc ⋒ (τ Q0 ⨾ I') ≤ Sc ⋒ I' := conj_mono le_rfl hWI
      _ ≤ iter (atom (relPre (aOf va) ga ∩ Set.univ) (relPre (aOf va) ra ∩ Ea') ⊔
            ε ((relPre (aOf va) ra)ᶜ ∩ Ea') ⨾ ⊤) := by
          rw [Set.inter_univ]
          refine rgSpec_conj_iter_abort_le (fun _ hx => hx.2.2) ?_ ?_ hB'a
          · rintro x ⟨-, hx⟩
            by_cases hxa : x ∈ relPre (aOf va) ra
            · exact Or.inl ⟨hxa, hEa hx⟩
            · exact Or.inr ⟨hxa, hEa hx⟩
          · rintro x ⟨hxc, hx⟩
            exact ⟨fun hxa => hxc (hErc x hx hxa), hEa hx⟩
      _ ≤ Sa ⋒ Ha := iter_abort_le_rgSpec_conj_iter _ _ _ _
  -- The postcondition: on the runs that do not abort.
  have hT : Tc ⋒ (τ Q0 ⨾ I') ≤ Ta ⋒ Ab := by
    calc Tc ⋒ (τ Q0 ⨾ I') ≤ Tc ⋒ ((τ Q0 ⨾ iter (atom D E)) ⋒ Ab) := conj_mono le_rfl hW
      _ = (Tc ⋒ (τ Q0 ⨾ iter (atom D E))) ⋒ Ab := (conj_assoc _ _ _).symm
      _ ≤ Ta ⋒ Ab := by
          refine conj_mono (tspec_conj_run_le
            (seq_mono (test_mono fun p hp => hp.1.1)
              (iter_mono (atom_mono Set.inter_subset_left Set.inter_subset_left)))
            ((seq_mono_right _ (iter_atom_le_pspec D E)).trans (test_seq_pspec_le _ _)) ?_)
            le_rfl
          rintro ⟨p, p'⟩ ⟨⟨hqc, hp, hp'⟩, hpp', ⟨-, hpc⟩, hpa⟩
          exact hq _ _ _ _ hpc hpa hp hp' (hRp p hp) (hRp p' hp') hqc (hreach hpp')
  -- The abstract rely already aborts where the coupled runs may.
  have hAb : Sa ⋒ Ab ≤ Sa :=
    rgSpec_conj_iter_abort_le_rgSpec Set.inter_subset_left Set.inter_subset_left
      fun x hx => (hB'a hx).1
  have htQ : (τ Q0 ⨾ τ Q0 : K (U × γ × α)) = τ Q0 := by
    rw [test_seq, inf_idem]
  rw [hpullA]
  calc pull (cOf (α := α) vc) X ⋒ coupledRunSE vc va R (liftA ga) Ec Ea B Q0
      = τ Q0 ⨾ (pull (cOf (α := α) vc) X ⋒ I') := conj_test_seq hXb _ _
    _ ≤ τ Q0 ⨾ ((Sc ⋒ Tc) ⋒ I') := by rw [← hrgtS]; exact seq_mono_right _ (conj_mono hXr le_rfl)
    _ = τ Q0 ⨾ ((Sc ⋒ Tc) ⋒ (τ Q0 ⨾ I')) := by
        rw [Tests.test_seq_conj Q0 (Sc ⋒ Tc) I', Tests.test_seq_conj Q0 (Sc ⋒ Tc) (τ Q0 ⨾ I'),
          ← SeqAlgebra.seq_assoc, htQ]
    _ ≤ τ Q0 ⨾ ((Sa ⋒ Ta) ⋒ Ha) := by
        refine seq_mono_right _ ?_
        calc (Sc ⋒ Tc) ⋒ (τ Q0 ⨾ I') = (Sc ⋒ (τ Q0 ⨾ I')) ⋒ (Tc ⋒ (τ Q0 ⨾ I')) :=
              conj_conj_distrib _ _ _
          _ ≤ (Sa ⋒ Ha) ⋒ (Ta ⋒ Ab) := conj_mono hS hT
          _ = ((Sa ⋒ Ab) ⋒ Ta) ⋒ Ha := by ac_rfl
          _ ≤ (Sa ⋒ Ta) ⋒ Ha := conj_mono (conj_mono hAb le_rfl) le_rfl
    _ ≤ _ := seq_mono_left (test_mono fun p hp => hp.2) _

/-- **Data refinement of a rely-guarantee specification under explicit environments.** As
`Implements.of_rgt`, for a coupling kept by the concrete guarantee's steps (`hgD`), every pair
of coupled states asked to meet the abstract guarantee and postcondition (`hg`, `hq`). -/
theorem ImplementsE.of_rgt [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ}
    {ia : Set α} {mc : K γ} {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgt rc gc qc)
    (hr : ∀ c a c' a', (c, a) ∈ R → vc.get c = va.get a → (c', a') ∈ R → vc.get c' = va.get a' →
      (c, c') ∈ Ec → (a, a') ∈ Ea → (a, a') ∈ ra → (c, c') ∈ rc)
    (hgD : ∀ c c', (c, c') ∈ gc → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hg : ∀ c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ gc → (a, a') ∈ ga)
    (hq : ∀ c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ qc → (a, a') ∈ qa) :
    ImplementsE vc Ec ic mc va Ea ia (rgt ra ga qa) := by
  refine ImplementsE.of_rgt_sim vc va R hE hinit hmc hr (fun c a c' hca hca' hc => ?_)
    fun c a c' a' _ _ h₁ h₂ h₃ h₄ hqc _ => hq c a c' a' h₁ h₂ h₃ h₄ hqc
  obtain ⟨a', ha', hg'⟩ := hgD c c' hc ⟨a, hca, hca'⟩
  exact ⟨a', ha', hg', hg c a c' a' hca ha' hca' hg' hc⟩

/-- `ImplementsE.of_rgt` for programs returning values. -/
theorem ImplementsCE.of_rgt [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α] {β : Type}
    (R : Set (γ × α)) {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ} {ia : Set α}
    {mc : Comp (K γ) β} {rc gc : Set (γ × γ)} {qc : β → Set (γ × γ)} {ra ga : Set (α × α)}
    {qa : β → Set (α × α)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ Comp.spec fun b => rgt rc gc (qc b))
    (hr : ∀ c a c' a', (c, a) ∈ R → vc.get c = va.get a → (c', a') ∈ R → vc.get c' = va.get a' →
      (c, c') ∈ Ec → (a, a') ∈ Ea → (a, a') ∈ ra → (c, c') ∈ rc)
    (hgD : ∀ c c', (c, c') ∈ gc → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hg : ∀ c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ gc → (a, a') ∈ ga)
    (hq : ∀ b c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ qc b → (a, a') ∈ qa b) :
    ImplementsCE vc Ec ic mc va Ea ia (Comp.spec fun b => rgt ra ga (qa b)) := by
  refine ImplementsCE.of_ret fun b => ?_
  rw [spec_rgt_ret]
  refine ImplementsE.of_rgt vc va R hE hinit ?_ hr hgD hg (hq b)
  exact ((Comp.le_def.mp hmc).2 b).trans (spec_rgt_ret rc gc qc b).le

end RGT

end RGAlgebra
