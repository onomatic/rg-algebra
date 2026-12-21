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

* `ImplementsE.of_sim`, `ImplementsE.of_coupling` : data refinement by a forward simulation, or
  by a coupling kept by both programs and both environments.
* `ImplementsE.of_lift`, `coupledLiftE_of_guar`, `coupledLiftE_of_split`.
* `ImplementsE.of_coupledRefS`, `ImplementsE.of_coupledRefS_guar`, `ImplementsE.of_coupledRef`,
  `ImplementsE.of_coupledRef_guar` : coupled refinement of the programs gives it.
* `ImplementsE.of_coupledRefS_rg` : the same, for a program known by its rely and guarantee,
  beside an environment within the rely.
* `ImplementsE.of_rgt_sim`, `ImplementsE.of_rgt`, `ImplementsCE.of_rgt` : the rely-guarantee
  rule.

Each is a case of a core in the lower files (`of_simG`, `of_rgt_simG`, `of_liftG`,
`of_coupledRefS_liftG`), with the coupled steps of both environments (`lift_envCpl`). With
`Ec = obsOnly vc` and `Ea = obsOnly va` the environment obligation `hE` follows from the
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
  coupledRunG vc va R G2 (envCpl vc va R Ec Ea) B Q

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

/-- Under explicit environments: a step of the concrete environment lifts to a coupled step of
both, when the abstract environment matches it. -/
theorem lift_envCpl (R : Set (γ × α)) {Ec : Set (γ × γ)} {Ea : Set (α × α)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a') :
    ∀ p ∈ cpl vc va R, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ cpl vc va R, cOf vc p' = y ∧ (p, p') ∈ envCpl vc va R Ec Ea := by
  set Rp := cpl vc va R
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
        (coupledRunSE vc va R G2 Ec Ea B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia)) :=
  le_push_coupledRunG vc va R G2 (lift_envCpl vc va R hE) hinit hB hsim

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
    ImplementsE vc Ec ic mc va Ea ia ma :=
  of_simG vc va R G2 (lift_envCpl vc va R hE) hinit hB hshape hsim hint

/-- **Data refinement by a coupling, each side under its environment.** Suppose:

* `hE` : from coupled states with the same observable part, a step of the concrete environment
  is matched by a step of the abstract environment that keeps them coupled;
* `hinit` : each concrete start is coupled to an abstract one;
* `hshape` : the concrete block takes program steps of `gD`, which keep the concrete state
  coupled (`hgD`), and aborts only after an environment step of `B`, a step of the concrete
  environment (`hB`);
* `hint` : pulled up to coupled states and kept coupled at every step, the environment's steps
  allowed by the abstract environment, the concrete block is the abstract block pulled up.

Then the concrete data structure implements the abstract one. With `Ec = obsOnly vc` and
`Ea = obsOnly va`, `hE` is `Implements.of_coupling`'s `hR`. -/
theorem ImplementsE.of_coupling [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α}
    {gD B : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ Ec)
    (hshape : τ ic ⨾ (mc ⋒ envOf K Ec) ≤ iter (atom gD Ec ⊔ ε B ⨾ ⊤))
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hint : pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ envOf K Ec)) ⋒
        coupledRunE vc va R Ea B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ envOf K Ea))) :
    ImplementsE vc Ec ic mc va Ea ia ma := by
  refine ImplementsE.of_sim vc va R Set.univ hE hinit hB hshape (sim_univ_of_keeps vc va R hgD)
    ((conj_mono le_rfl ?_).trans hint)
  -- Coupled steps of both environments are coupled steps the abstract environment allows.
  refine seq_mono_right _ (iter_mono (sup_le_sup (atom_mono Set.inter_subset_left ?_)
    (seq_mono_left (RGAlgebra.env_mono ?_) _)))
  · exact fun x hx => ⟨hx.1, hx.2.2⟩
  · exact fun x hx => ⟨⟨hx.1.1, hx.1.2.2⟩, hx.2⟩

/-! ### Lifting to coupled runs -/

omit [Presheaf K] in
/-- Coupled runs with no aborting step. -/
theorem coupledRunSE_empty (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    (Ec : Set (γ × γ)) (Ea : Set (α × α)) (Q : Set (U × γ × α)) :
    (coupledRunSE vc va R G2 Ec Ea ∅ Q : K (U × γ × α)) = τ Q ⨾ iter (atom
      (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea)) := by
  rw [coupledRunSE, coupledRunG, show relPre (cOf vc) (∅ : Set (γ × γ)) = ∅ from
    Set.eq_empty_of_forall_notMem fun _ h => h, Set.inter_empty, iter_sup_abort_empty]

/-- The concrete block, under its environment, lifts to coupled runs along the simulation `G2`
beside the concrete block itself. -/
def CoupledLiftE (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) (Ec : Set (γ × γ))
    (Ea : Set (α × α)) (ic : Set γ) (ia : Set α) (mc : K γ) : Prop :=
  CoupledLiftG vc va R G2 Ec (envCpl vc va R Ec Ea) ic ia mc

/-- **Data refinement from coupled runs, under explicit environments.** -/
theorem ImplementsE.of_lift [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} (hL : CoupledLiftE vc va R G2 Ec Ea ic ia mc)
    (hint : τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea)) ⋒
          pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ envOf K Ec))) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ envOf K Ea))) :
    ImplementsE vc Ec ic mc va Ea ia ma :=
  of_liftG vc va R G2 hL hint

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
        iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (envCpl vc va R Ec Ea))) :=
  shapeG_le_push_coupled vc va R G2 (lift_envCpl vc va R hE) hinit hsim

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
    CoupledLiftE vc va R G2 Ec Ea ic ia mc :=
  coupledLiftG_of_guar vc va R G2 (lift_envCpl vc va R hE) hinit hg hsim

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
    CoupledLiftE vc va R G2 Ec Ea ic ia mc :=
  coupledLiftG_of_split vc va R G2 (lift_envCpl vc va R hE) hinit hsplit hn ha hsim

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
    ImplementsE vc Ec ic mc va Ea ia ma :=
  of_coupledRefS_liftG vc va R G2 hL Set.inter_subset_left
    (fun x (hx : x ∈ envCpl vc va R Ec Ea) => hx.2)
    (fun x (hx : x ∈ relOn (cplObs vc va R) ∩ envPairE Ec Ea) => hx.2.2) h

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

/-- **Coupled refinement of a program known by its rely and guarantee gives data refinement
under explicit environments**, when the concrete environment keeps to the rely: inside the block
nobody breaks the rely, so the program's steps are those of its guarantee `g`, and those are what
the simulation must match (`hsim`). No abort split or guarantee of the program alone is asked. -/
theorem ImplementsE.of_coupledRefS_rg [Nonempty γ] [Nonempty α] [∀ σ, Subsystems.{v} (K σ) σ]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α}
    {r g : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgSpec r g) (hEr : Ec ⊆ r)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ g →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (h : CoupledRefS (cplObs vc va R) G2 (envPairE Ec Ea) mc ma) :
    ImplementsE vc Ec ic mc va Ea ia ma := by
  -- Inside the block, the program is the program beside its environment.
  have he : blockE vc Ec ic mc = blockE vc Ec ic (mc ⋒ envOf K Ec) := by
    rw [blockE, blockE, conj_assoc, conj_idem]
  have hle : mc ⋒ envOf K Ec ≤ mc :=
    (conj_mono le_rfl (envOf_le_chaos Ec)).trans (conj_chaos _).le
  have hg : mc ⋒ envOf K Ec ≤ guar g :=
    (conj_mono hmc le_rfl).trans (rgSpec_conj_iter_le (fun _ hx => hx.1) fun _ hx => hEr hx.2)
  change blockE vc Ec ic mc ≤ blockE va Ea ia ma
  rw [he]
  exact ImplementsE.of_coupledRefS vc va R G2 hE hinit (AbortSplit.self _) hg bot_le hsim
    (h.mono hle le_rfl)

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
  have hRp : ∀ p ∈ cpl vc va R, vc.get (cOf vc p) = va.get (aOf va p) := fun p _ => by
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
  exact of_rgt_simG vc va R (lift_envCpl vc va R hE) Set.inter_subset_left (fun _ hx => hx.2.2)
    (fun x hx hra => hr _ _ _ _ hx.1.1 (hRp _ hx.1.1) hx.1.2 (hRp _ hx.1.2) hx.2.1 hx.2.2 hra)
    hinit hmc hsim hq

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
