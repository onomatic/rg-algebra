import RGAlgebra.Presheaf.DataReifSplit
import RGAlgebra.ParSpan

/-!
# Coupled refinement by a forward simulation

Coupled refinement (`CoupledRef`) asks every run of the concrete program from a coupled pair,
with abstract states keeping the coupling, to be a run of the abstract program: every coupled
abstract trajectory, not one chosen for it. That suits a coupling where the abstract state is
determined by the concrete one, and is too strong for a relation, where a concrete step may be
matched by an abstract step to one coupled state but not to another.

`CoupledRefS R G E mc ma`, written `mc ≤[R; G, E] ma`, asks it only of the coupled runs whose
program steps, seen as steps of pairs, are in `G`, and whose environment steps are in `E`: those
a forward simulation chooses.
It is a congruence for `⨾` and iteration, since conjoining an iterated atom distributes over `⨾`
(`Subsystems`), and compares steps with steps and assertions with assertions. With `E` the
environment of a block, changing the observable part alike on both sides (`envPair`), it gives
data refinement of the blocks (`Implements.of_coupledRefS`), the simulation chosen by `hsim` as
in `Implements.of_sim`.

For parallel composition the simulation's steps are split between the threads, each thread's
environment including the other's program steps (`CoupledRefS.par`). That split is not a law of
the algebra but of parallel composition as a span over two threads (`ParSpan`), where it follows
from Frobenius for forgetting which thread acted (`ParSpan.iter_atom_conj_par_le`).

## Main results

* `CoupledRefS.of_coupledRef`, `CoupledRefS.mono`.
* `CoupledRefS.seq`, `CoupledRefS.iter`, `CoupledRefS.atom`, `CoupledRefS.assert_le`.
* `CoupledRefS.par` : with a span over two threads at the coupled states.
* `of_coupledRefS_liftG` : the core, for any environments; `Implements.of_coupledRefS_lift` is
  its case for blocks.
* `Implements.of_coupledRefS` : coupled refinement by a simulation gives data refinement.
* `Implements.of_coupledRef`, `Implements.of_coupledRef_guar` : so does coupled refinement,
  through the simulation of every coupled step.
* `Implements.of_coupledRefS_guar` : the same for a program guaranteeing its steps, as threads
  with assertions in parallel do.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf Optics

universe u v

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

section CoupledRefS

variable {γ α : Type} {R : Set (γ × α)} {G E : Set ((γ × α) × (γ × α))}
  {mc c₁ c₂ : K γ} {ma a₁ a₂ : K α}

/-- Coupled refinement by a forward simulation: from a coupled pair, every run of `mc` with
abstract states keeping the coupling, program steps of pairs in `G` and environment steps in
`E`, is a run of `ma`. -/
def CoupledRefS (R : Set (γ × α)) (G E : Set ((γ × α) × (γ × α))) (mc : K γ) (ma : K α) :
    Prop :=
  ((τ R ⨾ pull Prod.fst mc) ⋒ within R) ⋒ iter (atom G E) ≤ pull Prod.snd ma

@[inherit_doc] scoped notation:50 mc:51 " ≤[" R "; " G ", " E "] " ma:51 => CoupledRefS R G E mc ma

omit [Presheaf K] in
private theorem conj_iter_atom_le {σ : Type} (c : K σ) (G E : Set (σ × σ)) :
    c ⋒ iter (atom G E) ≤ c := by
  refine (conj_mono le_rfl ?_).trans (conj_chaos c).le
  rw [chaos_eq_iter]
  exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))

/-- Coupled refinement gives it for any simulation. -/
theorem CoupledRefS.of_coupledRef (h : CoupledRef R mc ma) : CoupledRefS R G E mc ma :=
  (conj_iter_atom_le _ _ _).trans h

theorem CoupledRefS.mono (h : CoupledRefS R G E mc ma) {mc' : K γ} {ma' : K α}
    (hc : mc' ≤ mc) (ha : ma ≤ ma') : CoupledRefS R G E mc' ma' :=
  (conj_mono (conj_mono (seq_mono_right _ ((pull _).map_mono hc)) le_rfl) le_rfl).trans
    (h.trans ((pull _).map_mono ha))

/-- A step refines one that, from coupled states, allows every coupled transition of the
simulation it makes. -/
theorem CoupledRefS.atom {gc rc : Set (γ × γ)} {ga ra : Set (α × α)}
    (hg : relPre Prod.fst gc ∩ relOn R ∩ G ⊆ relPre Prod.snd ga)
    (hr : relPre Prod.fst rc ∩ relOn R ∩ E ⊆ relPre Prod.snd ra) :
    CoupledRefS R G E (atom gc rc : K γ) (atom ga ra) := by
  unfold CoupledRefS
  rw [pull_atom, pull_atom]
  exact (conj_mono ((conj_mono (test_seq_le _ _) (within_le_iter R)).trans
    (atom_conj_iter_le _ _ _ _)) le_rfl).trans
    ((atom_conj_iter_le _ _ _ _).trans (atom_mono hg hr))

/-- An assertion refines one that fails where it does. -/
theorem CoupledRefS.assert_le {p : Set γ} {q : Set α} (h : ∀ x ∈ R, x.2 ∈ q → x.1 ∈ p) :
    CoupledRefS R G E (RGAlgebra.assert p : K γ) (RGAlgebra.assert q) :=
  .of_coupledRef (CoupledRef.assert_le h)

open TwoThreadAlgebra in
/-- Coupled refinement by a simulation is a congruence for `∥`, each thread's environment
including the other's simulation steps. -/
theorem CoupledRefS.par {D : Type*} [TwoThreadAlgebra D (γ × α)]
    [ParSpan (K (γ × α)) (γ × α) D] [ParSpanLaws (K (γ × α)) (γ × α) D]
    (h₁ : CoupledRefS R G (E ∪ G) c₁ a₁) (h₂ : CoupledRefS R G (E ∪ G) c₂ a₂) :
    CoupledRefS R G E (c₁ ∥ c₂) (a₁ ∥ a₂) := by
  unfold CoupledRefS at *
  rw [pull_par, pull_par]
  refine (conj_mono (test_seq_par_conj_within_le R _ _) le_rfl).trans ?_
  rw [conj_comm]
  refine (ParSpan.iter_atom_conj_par_le (D := D) G E _ _).trans (par_mono ?_ ?_)
  · rw [conj_comm]; exact h₁
  · rw [conj_comm]; exact h₂

variable [∀ σ, Subsystems.{v} (K σ) σ]

/-- Conjoining the coupling and the simulation's steps splits over `⨾`. -/
theorem test_seq_seq_conj_sim_le (c d : K (γ × α)) :
    ((τ R ⨾ (c ⨾ d)) ⋒ within R) ⋒ iter (atom G E) ≤
      (((τ R ⨾ c) ⋒ within R) ⋒ iter (atom G E)) ⨾
        (((τ R ⨾ d) ⋒ within R) ⋒ iter (atom G E)) :=
  calc ((τ R ⨾ (c ⨾ d)) ⋒ within R) ⋒ iter (atom G E)
      ≤ (((τ R ⨾ c) ⋒ within R) ⨾ ((τ R ⨾ d) ⋒ within R)) ⋒ iter (atom G E) :=
        conj_mono (test_seq_seq_conj_within_le R _ _) le_rfl
    _ = _ := by
        rw [conj_comm, Subsystems.iter_atom_conj_seq, conj_comm (iter (atom G E)),
          conj_comm (iter (atom G E))]

/-- Coupled refinement by a simulation is a congruence for `⨾`. -/
theorem CoupledRefS.seq (h₁ : CoupledRefS R G E c₁ a₁) (h₂ : CoupledRefS R G E c₂ a₂) :
    CoupledRefS R G E (c₁ ⨾ c₂) (a₁ ⨾ a₂) := by
  unfold CoupledRefS at *
  rw [(pull _).map_seq, (pull _).map_seq]
  exact (test_seq_seq_conj_sim_le _ _).trans (seq_mono h₁ h₂)

/-- And for iteration, by coinduction. -/
theorem CoupledRefS.iter (h : CoupledRefS R G E c₁ a₁) :
    CoupledRefS R G E (RGAlgebra.iter c₁) (RGAlgebra.iter a₁) := by
  unfold CoupledRefS at *
  rw [pull_iter, pull_iter]
  refine le_iter ?_
  set pc := pull (Prod.fst : γ × α → γ) c₁
  conv_lhs => rw [iter_unfold pc, seq_sup_right, seq_nil, conj_sup_left, conj_sup_left]
  exact sup_le_sup (((conj_iter_atom_le _ _ _).trans (conj_within_le _ _)).trans
    (test_le_nil _)) ((test_seq_seq_conj_sim_le _ _).trans (seq_mono h le_rfl))

end CoupledRefS

section Bridge

variable {γ α U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

/-- **Coupled refinement by a simulation gives data refinement**, for a concrete block that lifts
to coupled runs with environment steps `Ecpl`, which seen as pairs are steps of `E2`, the
environment of the coupled refinement, whose abstract parts are steps of `Ea`. Its special cases
are `Implements.of_coupledRefS_lift`, for blocks, and `ImplementsE.of_coupledRefS_lift`, for
explicit environments. -/
theorem of_coupledRefS_liftG [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)}
    {Ecpl : Set ((U × γ × α) × (U × γ × α))} {E2 : Set ((γ × α) × (γ × α))} {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} (hL : CoupledLiftG vc va R G2 Ec Ecpl ic ia mc)
    (hER : Ecpl ⊆ relOn (cpl vc va R))
    (hpair : ∀ x ∈ Ecpl, (pairOf vc va x.1, pairOf vc va x.2) ∈ E2)
    (hE2 : ∀ x ∈ relOn (cplObs vc va R) ∩ E2, (x.1.2, x.2.2) ∈ Ea)
    (h : CoupledRefS (cplObs vc va R) G2 E2 mc ma) :
    push vc.get (τ ic ⨾ (mc ⋒ envOf K Ec)) ≤ push va.get (τ ia ⨾ (ma ⋒ envOf K Ea)) := by
  set Ro := cplObs vc va R
  refine of_liftG vc va R G2 hL ?_
  set X : K γ := τ ic ⨾ (mc ⋒ envOf K Ec)
  set S0 : Set (γ × α) := {x | x ∈ Ro ∧ x.1 ∈ ic ∧ x.2 ∈ ia}
  set J : K (γ × α) := iter (atom (relOn Ro ∩ G2) (relOn Ro ∩ E2))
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
      relPre (pairOf vc va) G2) Ecpl) : K (U × γ × α)) ≤ J := by
    refine push_iter_le _ (push_atom_le _ ?_ ?_)
    · rintro x ⟨⟨hp, hp'⟩, hG⟩
      exact ⟨⟨hRo _ hp, hRo _ hp'⟩, hG⟩
    · intro x hx
      exact ⟨⟨hRo _ (hER hx).1, hRo _ (hER hx).2⟩, hpair x hx⟩
  have hrange : pull (pairOf vc va) (pull Prod.fst X) =
      pull (pairOf vc va) (τ (Set.range (pairOf vc va)) ⨾ pull Prod.fst X) := by
    rw [(pull (pairOf vc va)).map_seq (τ (Set.range (pairOf vc va))), pull_test,
      Set.preimage_range, show (τ Set.univ : K (U × γ × α)) = nil from test_top, nil_seq]
  have hPm : pull (Prod.fst : γ × α → γ) X ≤ pull Prod.fst mc :=
    (pull _).map_mono ((test_seq_le _ _).trans
      ((conj_mono le_rfl (envOf_le_chaos Ec)).trans (conj_chaos _).le))
  -- The runs of `J` are runs staying in `Ro` and runs of the simulation's steps.
  have hJ2 : J ≤ iter (atom (relOn Ro) (relOn Ro)) ⋒ iter (atom G2 (E2)) :=
    (conj_idem J).symm.le.trans (conj_mono
      (iter_mono (atom_mono Set.inter_subset_left Set.inter_subset_left))
      (iter_mono (atom_mono Set.inter_subset_right Set.inter_subset_right)))
  have hcr : τ Ro ⨾ ((iter (atom (relOn Ro) (relOn Ro)) ⋒ iter (atom G2 (E2))) ⋒
      pull Prod.fst mc) ≤ pull Prod.snd ma :=
    calc τ Ro ⨾ ((iter (atom (relOn Ro) (relOn Ro)) ⋒ iter (atom G2 (E2))) ⋒
          pull Prod.fst mc)
        = τ Ro ⨾ ((pull Prod.fst mc ⋒ iter (atom (relOn Ro) (relOn Ro))) ⋒
            iter (atom G2 (E2))) := by ac_rfl
      _ = (τ Ro ⨾ (pull Prod.fst mc ⋒ iter (atom (relOn Ro) (relOn Ro)))) ⋒
            (τ Ro ⨾ iter (atom G2 (E2))) := Tests.test_seq_conj _ _ _
      _ ≤ ((τ Ro ⨾ pull Prod.fst mc) ⋒ within Ro) ⋒ iter (atom G2 (E2)) := by
          rw [Tests.test_seq_conj]
          exact conj_mono le_rfl (test_seq_le _ _)
      _ ≤ pull Prod.snd ma := h
  have hJ : τ S0 ⨾ J ≤ pull Prod.snd (envOf K Ea) := by
    refine (test_seq_le _ _).trans ?_
    rw [envOf, pull_iter, pull_atom, relPre_univ]
    exact iter_mono (atom_mono (Set.subset_univ _) fun x hx => hE2 x hx)
  have hM : τ S0 ⨾ (J ⋒ pull Prod.fst X) ≤ pull Prod.snd ma :=
    (seq_mono (test_mono fun x hx => hx.1) (conj_mono hJ2 hPm)).trans hcr
  calc push (pairOf vc va) (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
          Ecpl) ⋒ pull (pairOf vc va) (pull Prod.fst X)))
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

/-- Coupled refinement by a simulation gives data refinement of the blocks, for a concrete block
that lifts to coupled runs along the simulation (`CoupledLift`). -/
theorem Implements.of_coupledRefS_lift [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α}
    (hL : CoupledLift vc va R G2 ic ia mc)
    (h : CoupledRefS (cplObs vc va R) G2 (envPair vc va) mc ma) :
    Implements vc ic mc va ia ma := by
  refine of_coupledRefS_liftG vc va R G2 hL Set.inter_subset_left ?_ ?_ h
  -- Coupled steps fixing the hidden parts change the observable part alike on both sides.
  · rintro ⟨⟨u, c, a⟩, ⟨u', c', a'⟩⟩ ⟨-, he⟩
    refine ⟨u', ?_⟩
    change (c, a) = (c', a') at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    change (vc.set c u', va.set a u') = (vc.set (vc.set c u) u', va.set (va.set a u) u')
    rw [vc.set_set, va.set_set]
  -- So the abstract side changes only the observable part.
  · rintro ⟨⟨c, a⟩, ⟨c', a'⟩⟩ ⟨-, u, he⟩
    change (c', a') = (vc.set c u, va.set a u) at he
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    change va.set a (va.get (va.set a u)) = va.set a u
    rw [va.get_set]

/-- Coupled refinement of the bodies gives data refinement of the blocks, for a concrete block
that lifts to coupled runs (`CoupledLift`). -/
theorem Implements.of_coupledRef_lift [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α}
    (hL : CoupledLift vc va R Set.univ ic ia mc)
    (h : CoupledRef (cplObs vc va R) mc ma) :
    Implements vc ic mc va ia ma :=
  Implements.of_coupledRefS_lift vc va R Set.univ hL (.of_coupledRef h)

omit [Presheaf K] in
/-- A step of `gD` from a coupled state is matched by the step of pairs keeping the coupling. -/
theorem sim_univ_of_keeps (R : Set (γ × α)) {gD : Set (γ × γ)}
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R) :
    ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ (Set.univ : Set _) :=
  fun c a c' hca hg hc =>
    let ⟨a', ha', hg'⟩ := hgD c c' hc ⟨a, hca, hg⟩
    ⟨a', ha', hg', Set.mem_univ _⟩

/-- **Coupled refinement of the bodies gives data refinement of the blocks.** Suppose:

* `hR`, `hinit` : changing the observable part keeps the coupling, and each concrete start is
  coupled to an abstract one;
* `hsplit`, `hn`, `ha` : the concrete program splits into what it does without aborting and the
  runs after which it aborts, both taking program steps of `gD` (assertions split by
  `AbortSplit.assert`);
* `hgD` : those steps keep a concrete state coupled;
* `h` : coupled refinement of the programs, between states with the same observable part.

Then the concrete data structure implements the abstract one. The abstract program need abort
only where the concrete one does, so assertions are refined by assertions. -/
theorem Implements.of_coupledRef [Nonempty γ] [Nonempty α] [∀ σ, Subsystems.{v} (K σ) σ]
    [∀ σ, InfiniteSync (K σ) σ]
    (R : Set (γ × α)) {ic : Set γ} {ia : Set α} {mc mn mab : K γ} {ma : K α}
    {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit mc mn mab) (hn : mn ≤ guar gD) (ha : mab ≤ guar gD)
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R)
    (h : CoupledRef (cplObs vc va R) mc ma) :
    Implements vc ic mc va ia ma :=
  Implements.of_coupledRef_lift vc va R
    (coupledLift_of_split vc va R Set.univ hR hinit hsplit hn ha (sim_univ_of_keeps vc va R hgD)) h

/-- **The same, for a concrete program guaranteeing its steps.** Instead of a split, every step
the concrete program takes before it aborts is in `gD` (`Guarantees`), which `∥` keeps
(`Guarantees.par`); immediate aborts are complemented (`ImmediateAborts`). -/
theorem Implements.of_coupledRef_guar [Nonempty γ] [Nonempty α] [ImmediateAborts (K γ)]
    [∀ σ, InfiniteSync (K σ) σ]
    (R : Set (γ × α)) {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α} {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hg : Guarantees gD mc)
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R)
    (h : CoupledRef (cplObs vc va R) mc ma) :
    Implements vc ic mc va ia ma :=
  Implements.of_coupledRef_lift vc va R
    (coupledLift_of_guar vc va R Set.univ hR hinit hg (sim_univ_of_keeps vc va R hgD)) h

/-- **Coupled refinement by a simulation gives data refinement of the blocks.** As
`Implements.of_coupledRef`, for a coupling that may relate a concrete state to many abstract
ones: each concrete step from coupled states is matched by a step of pairs in `G2` to a coupled
state (`hsim`), and coupled refinement is asked only of the runs so chosen, with the block's
environment changing the observable part alike on both sides (`envPair`). -/
theorem Implements.of_coupledRefS [Nonempty γ] [Nonempty α] [∀ σ, Subsystems.{v} (K σ) σ]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {ic : Set γ} {ia : Set α} {mc mn mab : K γ} {ma : K α} {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit mc mn mab) (hn : mn ≤ guar gD) (ha : mab ≤ guar gD)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (h : CoupledRefS (cplObs vc va R) G2 (envPair vc va) mc ma) :
    Implements vc ic mc va ia ma :=
  Implements.of_coupledRefS_lift vc va R G2
    (coupledLift_of_split vc va R G2 hR hinit hsplit hn ha hsim) h

/-- **The same, for a concrete program guaranteeing its steps.** Every step the concrete
program takes before it aborts is in `gD` (`Guarantees`), which `∥` keeps (`Guarantees.par`), so
threads with assertions are covered; immediate aborts are complemented (`ImmediateAborts`). -/
theorem Implements.of_coupledRefS_guar [Nonempty γ] [Nonempty α] [ImmediateAborts (K γ)]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α} {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hg : Guarantees gD mc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (h : CoupledRefS (cplObs vc va R) G2 (envPair vc va) mc ma) :
    Implements vc ic mc va ia ma :=
  Implements.of_coupledRefS_lift vc va R G2 (coupledLift_of_guar vc va R G2 hR hinit hg hsim) h

end Bridge

end RGAlgebra
