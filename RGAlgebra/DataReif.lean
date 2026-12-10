import RGAlgebra.StateMaps
import Optics.Lens

/-!
# Data refinement of encapsulated data structures

A data structure is a representation `σ` of which only a part `U` is observable, through a lens.
Its *block* (`block`) is what can be observed of it: started in `init`, running `c`, with an
environment that can change only the observable part, and the rest hidden by pushing forward
onto `U`. A concrete data structure *implements* an abstract one (`Implements`) when every
observable behaviour of its block is one of the abstract block. This is the statement a reader
checks: it involves only the two programs, over their own state types, and unfolds to `≤`
between two commands over `U`.

The statement is Meinicke, Hayes and Jones's (*Data reification in a concurrent rely-guarantee
algebra*, 2024): both representations local, guarded by a demand on the environment, not a
rely. Their proof method is the theorem `Implements.of_coupling`: a coupling of the two
representations, kept at every step, gives the refinement. The coupling lives on the smallest
state holding both, `U × γ × α`, with the observable part shared: each program is pulled up to
it along its projection (`cOf`, `aOf`), and the result pushed back down to `U` along either,
by the junction law (`StateMaps.push_seq_iter`).

## Main definitions

* `obsOnly v` : steps changing only the observable part.
* `hideEnv v` : an environment changing only the observable part.
* `block v init c` : what can be observed of a data structure.
* `Implements` : every observable behaviour of the concrete block is one of the abstract.
* `blockC`, `ImplementsC` : the same for programs returning values.

## Main results

* `block_id`, `implements_id_iff` : with nothing hidden, implementing is refining.
* `Implements.trans`, `Implements.of_le`, `Implements.le` : refinement on either side.
* `Implements.of_coupling` : a coupling kept at every step gives the refinement.
* `Implements.of_rgt` : the same for rely-guarantee specifications, with obligations over the
  user's own state types only. The concrete block may abort where the environment breaks its
  rely, as long as the abstract one does too.
* `ImplementsC`, `ImplementsC.of_rgt` : the same for programs returning values, value by value.
* `Implements.of_retrieve` : with the coupling a retrieve function, the obligations are about
  the function alone; `Implements.of_retrieve_relPre` takes the concrete specification to be
  the abstract one seen through it, leaving only the concrete program to verify.
* `Implements.of_tspec` : without concurrency. The concrete program relies only on what the
  block ensures, and the abstract specification is relational: sequential data refinement.
  With the whole state hidden (`hiddenLens`) the concrete program runs alone.

The tactic `dr_vcgen` (`RGAlgebra.DataReifVCGen`) applies these and hands the concrete program
to `rg_vcgen`. Here the lens also fixes the environment: it changes the observable part alone.
`RGAlgebra.DataReifEnv` gives the environment as a relation of its own, for a block running
beside devices or under a caller that leaves observed state alone.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps StateMaps Optics

universe u

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K]

/-! ### Blocks -/

section Block

variable {σ U : Type}

/-- Steps changing only the observable part. -/
def obsOnly (v : LawfulLens σ U) : Set (σ × σ) := {x | v.set x.1 (v.get x.2) = x.2}

/-- A step changes only the observable part when it sets it. -/
theorem mem_obsOnly {v : LawfulLens σ U} {x : σ × σ} : x ∈ obsOnly v ↔ ∃ u, x.2 = v.set x.1 u :=
  ⟨fun h => ⟨v.get x.2, h.symm⟩, fun ⟨u, h⟩ => by
    change v.set x.1 (v.get x.2) = x.2
    rw [h, v.get_set]⟩

instance (v : LawfulLens σ U) : SetRel.IsRefl (obsOnly v) := ⟨fun s => v.set_get s⟩

instance (v : LawfulLens σ U) : SetRel.IsTrans (obsOnly v) :=
  ⟨fun a b c (h₁ : v.set a (v.get b) = b) (h₂ : v.set b (v.get c) = c) => by
    change v.set a (v.get c) = c
    rw [← h₂, v.get_set, ← h₁, v.set_set]⟩

theorem get_surjective [Nonempty σ] (v : LawfulLens σ U) : Function.Surjective v.get :=
  fun u => ⟨v.set (Classical.arbitrary σ) u, v.get_set _ u⟩

variable (K) in
/-- The hidden part is the block's own: its environment changes only the observable part. -/
def hideEnv (v : LawfulLens σ U) : K σ := iter (atom Set.univ (obsOnly v))

/-- What can be observed of a data structure with representation `σ`, observed through `v`,
started in `init` and running `c`: its environment changes only the observable part, and the
rest is hidden. -/
def block [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) (c : K σ) : K U :=
  push v.get (get_surjective v) (τ init ⨾ (c ⋒ hideEnv K v))

@[gcongr]
theorem block_mono [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) {c d : K σ} (h : c ≤ d) :
    block v init c ≤ block v init d :=
  push_mono _ _ (seq_mono_right _ (conj_mono h le_rfl))

/-- The lens onto all of the state: nothing hidden. -/
def wholeLens (σ : Type) : LawfulLens σ σ where
  get := id
  set := fun _ a => a
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- With nothing hidden, a block is its program. -/
theorem block_id [Nonempty σ] (c : K σ) : block (wholeLens σ) Set.univ c = c := by
  have hobs : obsOnly (wholeLens σ) = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  rw [block, hideEnv, hobs, ← chaos_eq_iter, conj_chaos, ← Set.top_eq_univ, test_top,
    nil_seq]
  exact push_id _ c

end Block

section Implements

variable {γ α β U : Type} [Nonempty γ] [Nonempty α] [Nonempty β]

/-- The concrete data structure implements the abstract one: every observable behaviour of the
concrete block is one of the abstract block. -/
def Implements (vc : LawfulLens γ U) (ic : Set γ) (mc : K γ) (va : LawfulLens α U) (ia : Set α)
    (ma : K α) : Prop :=
  block vc ic mc ≤ block va ia ma

variable {vc : LawfulLens γ U} {ic : Set γ} {mc mc' : K γ} {va : LawfulLens α U} {ia : Set α}
  {ma ma' : K α}

/-- With nothing hidden, implementing is refining. -/
theorem implements_id_iff {c a : K γ} :
    Implements (wholeLens γ) Set.univ c (wholeLens γ) Set.univ a ↔ c ≤ a := by
  rw [Implements, block_id, block_id]

theorem Implements.refl : Implements vc ic mc vc ic mc := le_rfl

theorem Implements.trans {vb : LawfulLens β U} {ib : Set β} {mb : K β}
    (h₁ : Implements vc ic mc vb ib mb) (h₂ : Implements vb ib mb va ia ma) :
    Implements vc ic mc va ia ma :=
  le_trans h₁ h₂

theorem Implements.of_le (hc : mc' ≤ mc) (h : Implements vc ic mc va ia ma) :
    Implements vc ic mc' va ia ma :=
  (block_mono vc ic hc).trans h

theorem Implements.le (h : Implements vc ic mc va ia ma) (ha : ma ≤ ma') :
    Implements vc ic mc va ia ma' :=
  h.trans (block_mono va ia ha)

end Implements

/-! ### Coupling the two representations -/

section Coupled

variable {γ α U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

/-- The concrete state of a coupled state: the observable part shared, the rest its own. -/
def cOf (p : U × γ × α) : γ := vc.set p.2.1 p.1

/-- The abstract state of a coupled state. -/
def aOf (p : U × γ × α) : α := va.set p.2.2 p.1

theorem cOf_surjective [Nonempty α] : Function.Surjective (cOf (α := α) vc) := fun c =>
  ⟨(vc.get c, c, Classical.arbitrary α), vc.set_get c⟩

theorem aOf_surjective [Nonempty γ] : Function.Surjective (aOf (γ := γ) va) := fun a =>
  ⟨(va.get a, Classical.arbitrary γ, a), va.set_get a⟩

theorem get_comp_cOf : vc.get ∘ cOf (α := α) vc = Prod.fst := funext fun _ => vc.get_set _ _

theorem get_comp_aOf : va.get ∘ aOf (γ := γ) va = Prod.fst := funext fun _ => va.get_set _ _

/-- Coupled states: the concrete and abstract states they give are related by `R`. -/
def cpl (R : Set (γ × α)) : Set (U × γ × α) := {p | (cOf vc p, aOf va p) ∈ R}

/-- Steps of coupled states changing only the observable part. -/
def hidFix : Set ((U × γ × α) × (U × γ × α)) := {x | x.1.2 = x.2.2}

/-- Concrete states coupled to an abstract state with the same observable part. -/
def domC (R : Set (γ × α)) : Set γ := {c | ∃ a, (c, a) ∈ R ∧ vc.get c = va.get a}

/-- Coupled runs from `Q`: steps between coupled states, the environment's changing only the
observable part; after an environment step that is one of `B` on the concrete side, anything
may happen. -/
def coupledRun (R : Set (γ × α)) (B : Set (γ × γ)) (Q : Set (U × γ × α)) : K (U × γ × α) :=
  τ Q ⨾ iter (atom (relOn (cpl vc va R)) (relOn (cpl vc va R) ∩ hidFix) ⊔
    ε (relOn (cpl vc va R) ∩ hidFix ∩ relPre (cOf vc) B) ⨾ ⊤)

/-- **Data refinement by a coupling.** Suppose:

* `hR` : changing the observable part keeps the coupling;
* `hinit` : each concrete start is coupled to an abstract one;
* `hshape` : the concrete block takes program steps of `gD`, which keep the concrete state
  coupled (`hgD`), and aborts only after an environment step of `B`, which changes only the
  observable part (`hB`);
* `hint` : pulled up to coupled states and kept coupled at every step, the concrete block is
  the abstract block pulled up.

Then the concrete data structure implements the abstract one. This is Meinicke, Hayes and
Jones's Theorem 1, with `hint` their (69). -/
theorem Implements.of_coupling [Nonempty γ] [Nonempty α] (R : Set (γ × α)) {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} {gD B : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ obsOnly vc)
    (hshape : τ ic ⨾ (mc ⋒ hideEnv K vc) ≤ iter (atom gD (obsOnly vc) ⊔ ε B ⨾ ⊤))
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hint : pull (cOf vc) (cOf_surjective vc) (τ ic ⨾ (mc ⋒ hideEnv K vc)) ⋒
        coupledRun vc va R B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ≤
      pull (aOf va) (aOf_surjective va) (τ ia ⨾ (ma ⋒ hideEnv K va))) :
    Implements vc ic mc va ia ma := by
  set Rp := cpl vc va R
  set Q0 := Rp ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia
  set X : K γ := τ ic ⨾ (mc ⋒ hideEnv K vc)
  have hpc := cOf_surjective (α := α) vc
  have hpa := aOf_surjective (γ := γ) va
  -- Coupled states share their observable part.
  have hRp : ∀ p ∈ Rp, vc.get (cOf vc p) = va.get (aOf va p) := fun p _ => by
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
  -- An environment step changing only the observable part lifts, keeping the rest.
  have hlift_env : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ obsOnly vc →
      ∃ p' ∈ Rp, cOf vc p' = y ∧ (p, p') ∈ relOn Rp ∩ hidFix := by
    rintro ⟨u, c, a⟩ hp y hy
    have hp' : ((vc.get y, c, a) : U × γ × α) ∈ Rp := by
      have h := hR _ _ (vc.get y) hp (hRp _ hp)
      change (vc.set (vc.set c u) (vc.get y), va.set (va.set a u) (vc.get y)) ∈ R at h
      rw [vc.set_set, va.set_set] at h
      exact h
    refine ⟨(vc.get y, c, a), hp', ?_, ⟨hp, hp'⟩, rfl⟩
    have hy' : vc.set (vc.set c u) (vc.get y) = y := hy
    rw [vc.set_set] at hy'
    exact hy'
  -- So does one after which the concrete block aborts.
  have hlift_ab : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ B →
      ∃ p', cOf vc p' = y ∧ (p, p') ∈ relOn Rp ∩ hidFix ∩ relPre (cOf vc) B := by
    intro p hp y hy
    obtain ⟨p', -, hp'y, hpp'⟩ := hlift_env p hp y (hB hy)
    refine ⟨p', hp'y, hpp', ?_⟩
    change (cOf vc p, cOf vc p') ∈ B
    rw [hp'y]
    exact hy
  -- A program step from a coupled state to a coupled concrete state lifts.
  have hlift_prog : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ gD →
      ∃ p' ∈ Rp, cOf vc p' = y ∧ (p, p') ∈ relOn Rp := by
    intro p hp y hy
    obtain ⟨a, hya, hyg⟩ := hgD _ _ hy ⟨aOf va p, hp, hRp p hp⟩
    have hp' : ((vc.get y, y, a) : U × γ × α) ∈ Rp := by
      change (vc.set y (vc.get y), va.set a (vc.get y)) ∈ R
      rw [vc.set_get, hyg, va.set_get]
      exact hya
    exact ⟨(vc.get y, y, a), hp', vc.set_get y, hp, hp'⟩
  have htQ : (τ Q0 ⨾ τ Rp : K (U × γ × α)) = τ Q0 := by
    rw [test_seq, inf_eq_left.mpr fun p hp => hp.1.1]
  -- 1. The concrete block lifts to coupled runs.
  have hstart : (τ ic : K γ) ≤ push (cOf vc) hpc (τ Q0) := by
    refine (test_mono fun c hc => ?_).trans (test_image_le _ hpc Q0)
    obtain ⟨a, ha, hca, hg⟩ := hinit c hc
    have hc' : cOf vc ((vc.get c, c, a) : U × γ × α) = c := vc.set_get c
    have ha' : aOf va ((vc.get c, c, a) : U × γ × α) = a := by
      change va.set a (vc.get c) = a
      rw [hg, va.set_get]
    refine ⟨(vc.get c, c, a), ⟨⟨?_, ?_⟩, ?_⟩, hc'⟩
    · change (cOf vc _, aOf va _) ∈ R
      rw [hc', ha']
      exact hca
    · change cOf vc _ ∈ ic
      rw [hc']
      exact hc
    · change aOf va _ ∈ ia
      rw [ha']
      exact ha
  have hlift : X ≤ push (cOf vc) hpc (coupledRun vc va R B Q0) := by
    have h := push_seq_iter_abort_le (cOf vc) hpc Rp hlift_prog hlift_env hlift_ab
      (τ Q0 : K (U × γ × α))
    rw [htQ] at h
    calc X = τ ic ⨾ X := by rw [← SeqAlgebra.seq_assoc, test_seq, inf_idem]
      _ ≤ push (cOf vc) hpc (τ Q0) ⨾ iter (atom gD (obsOnly vc) ⊔ ε B ⨾ ⊤) :=
          seq_mono hstart hshape
      _ ≤ push (cOf vc) hpc (coupledRun vc va R B Q0) := h
  -- 2. The coupled runs of the concrete block are the abstract block's.
  have hfrob : X ≤ push (cOf vc) hpc (coupledRun vc va R B Q0 ⋒ pull (cOf vc) hpc X) := by
    rw [push_conj_pull]
    calc X = X ⋒ X := (conj_idem X).symm
      _ ≤ _ := conj_mono hlift le_rfl
  have hint' : push (aOf va) hpa (coupledRun vc va R B Q0 ⋒ pull (cOf vc) hpc X) ≤
      τ ia ⨾ (ma ⋒ hideEnv K va) := by
    rw [gc, conj_comm]
    exact hint
  -- 3. Pushed down to the observable part along either projection.
  calc block vc ic mc = push vc.get (get_surjective vc) X := rfl
    _ ≤ push vc.get (get_surjective vc)
          (push (cOf vc) hpc (coupledRun vc va R B Q0 ⋒ pull (cOf vc) hpc X)) :=
        push_mono _ _ hfrob
    _ = push Prod.fst Prod.fst_surjective (coupledRun vc va R B Q0 ⋒ pull (cOf vc) hpc X) := by
        rw [← push_comp, push_congr (get_comp_cOf vc)]
    _ = push va.get (get_surjective va)
          (push (aOf va) hpa (coupledRun vc va R B Q0 ⋒ pull (cOf vc) hpc X)) := by
        rw [← push_comp, push_congr (get_comp_aOf va)]
    _ ≤ block va ia ma := push_mono _ _ hint'

/-- A termination specification beside runs staying in `G` only meets its relation between
states of `G`. -/
theorem tspec_conj_within_le {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] {q q' : Set (α' × α')} {G : Set α'} {W : C} (hW : W ≤ within G)
    (hq : q ∩ relOn G ⊆ q') : (tspec q : C) ⋒ W ≤ tspec q' := by
  have hpspec : (pspec q : C) ⋒ W ≤ pspec q' :=
    (conj_mono_right _ (hW.trans (within_le_pspec G))).trans
      ((conj_pspec_pspec _ _).le.trans (pspec_mono hq))
  rw [tspec, tspec, conj_assoc, conj_comm terminate, ← conj_assoc]
  exact conj_mono hpspec le_rfl

/-- **Data refinement of a rely-guarantee specification.** A concrete data structure meeting
`rgt rc gc qc` implements the abstract specification `rgt ra ga qa` when, besides the coupling
being kept by changes to the observable part (`hR`) and holding initially (`hinit`):

* `hr` : a change to the observable part that the abstract rely allows, the concrete rely
  allows;
* `hgD` : concrete steps of the guarantee keep the concrete state coupled;
* `hg`, `hq` : between coupled states with the same observable part, the concrete guarantee
  and postcondition give the abstract ones.

All of these are about the user's own state types. Where the environment changes the
observable part in a way the concrete rely does not allow, the concrete block aborts, and by
`hr` so does the abstract one. This is Meinicke, Hayes and Jones's Lemma 4 combined with their
Theorem 1. -/
theorem Implements.of_rgt [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) {ic : Set γ}
    {ia : Set α} {mc : K γ} {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgt rc gc qc)
    (hr : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (a, va.set a u) ∈ ra →
      (c, vc.set c u) ∈ rc)
    (hgD : ∀ c c', (c, c') ∈ gc → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hg : ∀ c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ gc → (a, a') ∈ ga)
    (hq : ∀ c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ qc → (a, a') ∈ qa) :
    Implements vc ic mc va ia (rgt ra ga qa) := by
  set Rp := cpl vc va R
  set Q0 := Rp ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia
  set O := obsOnly vc
  set B : Set (γ × γ) := O ∩ rcᶜ
  set E : Set ((U × γ × α) × (U × γ × α)) := relOn Rp ∩ hidFix
  set B' := E ∩ relPre (cOf vc) B
  set Ea := relPre (aOf va) (obsOnly va)
  set I' : K (U × γ × α) := iter (atom (relOn Rp) E ⊔ ε B' ⨾ ⊤)
  set Hc : K γ := hideEnv K vc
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
  refine Implements.of_coupling vc va R hR hinit Set.inter_subset_left hshape hgD ?_
  -- The pulled-up concrete block, kept coupled, is the pulled-up specification.
  set X : K γ := τ ic ⨾ (mc ⋒ Hc)
  have hXr : pull (cOf vc) hpc X ≤ rgt (relPre (cOf vc) rc) (relPre (cOf vc) gc)
      (relPre (cOf vc) qc) := by
    rw [← pull_rgt]
    refine (pull (cOf vc) hpc).map_mono ?_
    have hHc : Hc ≤ chaos := by
      rw [chaos_eq_iter]
      exact iter_mono (atom_mono le_rfl (Set.subset_univ _))
    calc X ≤ mc ⋒ Hc := test_seq_le _ _
      _ ≤ mc ⋒ chaos := conj_mono le_rfl hHc
      _ ≤ rgt rc gc qc := by rw [conj_chaos]; exact hmc
  set Sc : K (U × γ × α) := rgSpec (relPre (cOf vc) rc) (relPre (cOf vc) gc)
  set Sa : K (U × γ × α) := rgSpec (relPre (aOf va) ra) (relPre (aOf va) ga)
  set Tc : K (U × γ × α) := tspec (relPre (cOf vc) qc)
  set Ta : K (U × γ × α) := tspec (relPre (aOf va) qa)
  set Ha : K (U × γ × α) := iter (atom Set.univ Ea)
  set Ab : K (U × γ × α) := iter (atom Set.univ Set.univ ⊔ ε B' ⨾ ⊤)
  have hrgtS : ∀ (r g q : Set ((U × γ × α) × (U × γ × α))),
      (rgt r g q : K (U × γ × α)) = rgSpec r g ⋒ tspec q := fun r g q => by
    rw [rgt, conj_comm (guar g), rely_conj_guar_eq]
  have hXb : pull (cOf vc) hpc X ⋒ ⊥ = ⊥ := by
    refine le_bot_iff.mp ((conj_mono (hXr.trans (?_ : _ ≤ Sc)) le_rfl).trans
      (rgSpec_conj_bot (relPre (cOf vc) rc) (relPre (cOf vc) gc)).le)
    rw [hrgtS]
    exact (conj_mono le_rfl ((tspec_le_pspec _).trans (pspec_le_chaos _))).trans
      (conj_chaos _).le
  have hpullA : pull (aOf va) hpa (τ ia ⨾ (rgt ra ga qa ⋒ hideEnv K va)) =
      τ (aOf va ⁻¹' ia) ⨾ ((Sa ⋒ Ta) ⋒ Ha) := by
    rw [(pull (aOf va) hpa).map_seq, pull_test, pull_conj, pull_rgt, hideEnv, pull_iter,
      pull_atom, relPre_univ, hrgtS]
  -- Coupled steps of the environment change only the observable part, on either side; where
  -- the abstract rely allows one, so does the concrete.
  have hEa : E ⊆ Ea := by
    rintro ⟨⟨u, c, a⟩, ⟨u', c', a'⟩⟩ ⟨-, he⟩
    change (c, a) = (c', a') at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    change va.set (va.set a u) (va.get (va.set a u')) = va.set a u'
    rw [va.get_set, va.set_set]
  have hErc : ∀ x ∈ E, x ∈ relPre (aOf va) ra → x ∈ relPre (cOf vc) rc := by
    rintro ⟨⟨u, c, a⟩, ⟨u', c', a'⟩⟩ ⟨⟨hp, -⟩, he⟩ hra
    change (c, a) = (c', a') at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have h := hr (vc.set c u) (va.set a u) u' hp (hRp _ hp)
    change (vc.set c u, vc.set c u') ∈ rc
    change (va.set a u, va.set a u') ∈ ra at hra
    rw [va.set_set, vc.set_set] at h
    exact h hra
  have hB'a : B' ⊆ (relPre (aOf va) ra)ᶜ ∩ Ea := fun x hx =>
    ⟨fun hra => hx.2.2 (hErc x hx.1 hra), hEa hx.1⟩
  have hcoupled : ∀ (t : Set (γ × γ)) (t' : Set (α × α)),
      (∀ c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
        vc.get c' = va.get a' → (c, c') ∈ t → (a, a') ∈ t') →
      relPre (cOf vc) t ∩ relOn Rp ⊆ relPre (aOf va) t' := by
    rintro t t' h ⟨p, p'⟩ ⟨ht, hp, hp'⟩
    exact h _ _ _ _ hp hp' (hRp p hp) (hRp p' hp') ht
  -- Coupled runs, that may abort, are runs that do not abort beside chaos that may.
  have hW : τ Rp ⨾ I' ≤ (τ Rp ⨾ iter (atom (relOn Rp) E)) ⋒ Ab :=
    calc τ Rp ⨾ I' ≤ τ Rp ⨾ (iter (atom (relOn Rp) E) ⋒ Ab) :=
          seq_mono_right _ (iter_abort_le_conj Set.inter_subset_left)
      _ ≤ (τ Rp ⨾ iter (atom (relOn Rp) E)) ⋒ (τ Rp ⨾ Ab) := test_seq_conj_le _ _ _
      _ ≤ _ := conj_mono le_rfl (test_seq_le _ _)
  have hWI : τ Rp ⨾ I' ≤ I' := test_seq_le _ _
  -- The rely-guarantee part: aborting where the abstract rely does.
  have hS : Sc ⋒ (τ Rp ⨾ I') ≤ Sa ⋒ Ha := by
    calc Sc ⋒ (τ Rp ⨾ I') ≤ Sc ⋒ I' := conj_mono le_rfl hWI
      _ ≤ iter (atom (relPre (aOf va) ga ∩ Set.univ) (relPre (aOf va) ra ∩ Ea) ⊔
            ε ((relPre (aOf va) ra)ᶜ ∩ Ea) ⨾ ⊤) := by
          rw [Set.inter_univ]
          refine rgSpec_conj_iter_abort_le (hcoupled gc ga hg) ?_ ?_ hB'a
          · rintro x ⟨-, hx⟩
            by_cases hxa : x ∈ relPre (aOf va) ra
            · exact Or.inl ⟨hxa, hEa hx⟩
            · exact Or.inr ⟨hxa, hEa hx⟩
          · rintro x ⟨hxc, hx⟩
            exact ⟨fun hxa => hxc (hErc x hx hxa), hEa hx⟩
      _ ≤ Sa ⋒ Ha := iter_abort_le_rgSpec_conj_iter _ _ _ _
  -- The postcondition: on the runs that do not abort.
  have hT : Tc ⋒ (τ Rp ⨾ I') ≤ Ta ⋒ Ab := by
    calc Tc ⋒ (τ Rp ⨾ I') ≤ Tc ⋒ ((τ Rp ⨾ iter (atom (relOn Rp) E)) ⋒ Ab) := conj_mono le_rfl hW
      _ = (Tc ⋒ (τ Rp ⨾ iter (atom (relOn Rp) E))) ⋒ Ab := (conj_assoc _ _ _).symm
      _ ≤ Ta ⋒ Ab := by
          refine conj_mono (tspec_conj_within_le ?_ (hcoupled qc qa hq)) le_rfl
          exact seq_mono_right _ (iter_mono (atom_mono le_rfl Set.inter_subset_left))
  -- The abstract rely already aborts where the coupled runs may.
  have hAb : Sa ⋒ Ab ≤ Sa :=
    rgSpec_conj_iter_abort_le_rgSpec Set.inter_subset_left Set.inter_subset_left
      fun x hx => (hB'a hx).1
  have htQ : (τ Q0 ⨾ τ Rp : K (U × γ × α)) = τ Q0 := by
    rw [test_seq, inf_eq_left.mpr fun p hp => hp.1.1]
  rw [hpullA]
  calc pull (cOf vc) hpc X ⋒ coupledRun vc va R B Q0
      = τ Q0 ⨾ (pull (cOf vc) hpc X ⋒ I') := conj_test_seq hXb _ _
    _ ≤ τ Q0 ⨾ ((Sc ⋒ Tc) ⋒ I') := by rw [← hrgtS]; exact seq_mono_right _ (conj_mono hXr le_rfl)
    _ = τ Q0 ⨾ ((Sc ⋒ Tc) ⋒ (τ Rp ⨾ I')) := by
        rw [Tests.test_seq_conj Q0 (Sc ⋒ Tc) I', Tests.test_seq_conj Q0 (Sc ⋒ Tc) (τ Rp ⨾ I'),
          ← SeqAlgebra.seq_assoc, htQ]
    _ ≤ τ Q0 ⨾ ((Sa ⋒ Ta) ⋒ Ha) := by
        refine seq_mono_right _ ?_
        calc (Sc ⋒ Tc) ⋒ (τ Rp ⨾ I') = (Sc ⋒ (τ Rp ⨾ I')) ⋒ (Tc ⋒ (τ Rp ⨾ I')) :=
              conj_conj_distrib _ _ _
          _ ≤ (Sa ⋒ Ha) ⋒ (Ta ⋒ Ab) := conj_mono hS hT
          _ = ((Sa ⋒ Ab) ⋒ Ta) ⋒ Ha := by ac_rfl
          _ ≤ (Sa ⋒ Ta) ⋒ Ha := conj_mono (conj_mono hAb le_rfl) le_rfl
    _ ≤ _ := seq_mono_left (test_mono fun p hp => hp.2) _

end Coupled

/-! ### Return values -/

section Ret

variable {σ γ α β U : Type}

/-- A program is the specification of its runs returning each value. -/
theorem Comp.spec_ret_self {C : Type*} [SeqAlgebra C] [Nonempty β] (m : Comp C β) :
    Comp.spec m.ret = m := by
  refine Comp.ext ?_ fun b => ?_
  · rw [Comp.spec_div]
    simp only [m.ret_seq_bot, iSup_const]
  · rw [Comp.spec_ret]
    simp only [m.ret_seq_bot, iSup_const]
    exact sup_eq_left.mpr (m.div_le_ret b)

/-- The runs of a rely-guarantee specification that never end are those of any other
postcondition: they abort, or never stop. -/
theorem rgt_seq_bot_le {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] (r g q q' : Set (α' × α')) : (rgt r g q : C) ⨾ ⊥ ≤ rgt r g q' := by
  have hconj : ∀ a b : C, (a ⋒ b) ⨾ ⊥ ≤ (a ⨾ ⊥) ⋒ (b ⨾ ⊥) := fun a b => by
    have h := conj_seq_le a ⊥ b ⊥
    rwa [conj_idem] at h
  have htspec : (tspec q : C) ⨾ ⊥ ≤ tspec q' := by
    rw [tspec, tspec]
    exact (hconj _ _).trans (conj_mono (seq_bot_le_pspec _ q' (pspec_le_chaos q))
      (seq_bot_le _))
  rw [rgt, rgt]
  exact (hconj _ _).trans (conj_mono (seq_bot_le _) htspec)

/-- For a family of rely-guarantee specifications, the runs returning `b` are the `b`th. -/
theorem spec_rgt_ret {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] (r g : Set (α' × α')) (q : β → Set (α' × α')) (b : β) :
    (Comp.spec fun b => (rgt r g (q b) : C)).ret b = rgt r g (q b) := by
  rw [Comp.spec_ret]
  exact sup_eq_left.mpr (iSup_le fun b' => rgt_seq_bot_le r g (q b') (q b))

/-- What can be observed of a data structure whose operation returns a value: for each value,
the block of the runs returning it. -/
def blockC [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) (m : Comp (K σ) β) : Comp (K U) β :=
  Comp.spec fun b => block v init (m.ret b)

@[gcongr] theorem blockC_mono [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) {m m' : Comp (K σ) β}
    (h : m ≤ m') : blockC v init m ≤ blockC v init m' :=
  Comp.spec_mono fun b => block_mono v init ((Comp.le_def.mp h).2 b)

/-- With nothing hidden, a block is its program. -/
theorem blockC_id [Nonempty σ] [Nonempty β] (m : Comp (K σ) β) :
    blockC (wholeLens σ) Set.univ m = m := by
  simp only [blockC, block_id]
  exact Comp.spec_ret_self m

variable [Nonempty γ] [Nonempty α]

/-- The concrete data structure implements the abstract one, returning values: every observable
behaviour of the concrete block returning a value is one of the abstract block returning it. -/
def ImplementsC (vc : LawfulLens γ U) (ic : Set γ) (mc : Comp (K γ) β) (va : LawfulLens α U)
    (ia : Set α) (ma : Comp (K α) β) : Prop :=
  blockC vc ic mc ≤ blockC va ia ma

variable {vc : LawfulLens γ U} {ic : Set γ} {mc mc' : Comp (K γ) β} {va : LawfulLens α U}
  {ia : Set α} {ma ma' : Comp (K α) β}

/-- With nothing hidden, implementing is refining. -/
theorem implementsC_id_iff [Nonempty β] {m m' : Comp (K γ) β} :
    ImplementsC (wholeLens γ) Set.univ m (wholeLens γ) Set.univ m' ↔ m ≤ m' := by
  rw [ImplementsC, blockC_id, blockC_id]

/-- Implementing for each returned value. -/
theorem ImplementsC.of_ret (h : ∀ b, Implements vc ic (mc.ret b) va ia (ma.ret b)) :
    ImplementsC vc ic mc va ia ma :=
  Comp.spec_mono h

theorem ImplementsC.trans {σ' : Type} [Nonempty σ'] {vb : LawfulLens σ' U} {ib : Set σ'}
    {mb : Comp (K σ') β} (h₁ : ImplementsC vc ic mc vb ib mb)
    (h₂ : ImplementsC vb ib mb va ia ma) : ImplementsC vc ic mc va ia ma :=
  le_trans h₁ h₂

theorem ImplementsC.of_le (hc : mc' ≤ mc) (h : ImplementsC vc ic mc va ia ma) :
    ImplementsC vc ic mc' va ia ma :=
  (blockC_mono vc ic hc).trans h

theorem ImplementsC.le (h : ImplementsC vc ic mc va ia ma) (ha : ma ≤ ma') :
    ImplementsC vc ic mc va ia ma' :=
  h.trans (blockC_mono va ia ha)

/-- **Data refinement of a rely-guarantee specification returning values.** As
`Implements.of_rgt`, with a postcondition for each returned value. -/
theorem ImplementsC.of_rgt [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α))
    {rc gc : Set (γ × γ)} {qc : β → Set (γ × γ)} {ra ga : Set (α × α)} {qa : β → Set (α × α)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ Comp.spec fun b => rgt rc gc (qc b))
    (hr : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (a, va.set a u) ∈ ra →
      (c, vc.set c u) ∈ rc)
    (hgD : ∀ c c', (c, c') ∈ gc → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hg : ∀ c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ gc → (a, a') ∈ ga)
    (hq : ∀ b c a c' a', (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ qc b → (a, a') ∈ qa b) :
    ImplementsC vc ic mc va ia (Comp.spec fun b => rgt ra ga (qa b)) := by
  refine ImplementsC.of_ret fun b => ?_
  rw [spec_rgt_ret]
  refine Implements.of_rgt vc va R hR hinit ?_ hr hgD hg (hq b)
  exact ((Comp.le_def.mp hmc).2 b).trans (spec_rgt_ret rc gc qc b).le

end Ret

/-! ### Retrieve functions, and blocks without concurrency -/

section Retrieve

/-- The lens that observes nothing: the whole state is hidden. -/
def hiddenLens (σ : Type) : LawfulLens σ Unit where
  get := fun _ => ()
  set := fun s _ => s
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- With the whole state hidden, the environment does nothing. -/
@[simp] theorem obsOnly_hiddenLens (σ : Type) : obsOnly (hiddenLens σ) = Set.diagonal σ := by
  ext ⟨s, t⟩
  exact Iff.rfl

variable {γ α β U : Type} [Nonempty γ] [Nonempty α] {vc : LawfulLens γ U} {va : LawfulLens α U}

/-- The coupling of a retrieve function: the abstract state that a concrete one represents. -/
def graphOf (f : γ → α) : Set (γ × α) := {p | p.2 = f p.1}

/-- A retrieve function that commutes with changing the observable part agrees on it. -/
theorem get_retrieve {f : γ → α} (hf : ∀ c u, f (vc.set c u) = va.set (f c) u) (c : γ) :
    va.get (f c) = vc.get c := by
  have h := congrArg va.get (hf c (vc.get c))
  rwa [vc.set_get, va.get_set] at h

/-- The rely-guarantee specification that relies and guarantees nothing is the relational
one. -/
theorem rgt_univ_univ {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] (q : Set (α' × α')) : (rgt Set.univ Set.univ q : C) = tspec q := by
  have h : (guar Set.univ : C) = chaos := by rw [guar_eq_iter, chaos_eq_iter]
  change guar Set.univ ⋒ guar Set.univ ⋒ tspec q = _
  rw [h, chaos_conj, chaos_conj]

/-- The environment of a block always changes only the observable part. -/
theorem set_mem_obsOnly (c : γ) (u : U) : (c, vc.set c u) ∈ obsOnly vc := by
  change vc.set c (vc.get (vc.set c u)) = vc.set c u
  rw [vc.get_set]

variable [∀ σ, InfiniteSync (K σ) σ]

/-- **Data refinement by a retrieve function.** `Implements.of_rgt` with the coupling the graph
of `f`, which must commute with changing the observable part (`hf`). The obligations are then
about `f` alone: it maps initial states to initial states, a client change that the abstract
rely allows the concrete rely allows, and the guarantee and postcondition map across. -/
theorem Implements.of_retrieve (f : γ → α) {ic : Set γ} {ia : Set α} {mc : K γ}
    {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hf : ∀ c u, f (vc.set c u) = va.set (f c) u) (hinit : ∀ c ∈ ic, f c ∈ ia)
    (hmc : mc ≤ rgt rc gc qc)
    (hr : ∀ c u, (f c, f (vc.set c u)) ∈ ra → (c, vc.set c u) ∈ rc)
    (hg : ∀ c c', (c, c') ∈ gc → (f c, f c') ∈ ga)
    (hq : ∀ c c', (c, c') ∈ qc → (f c, f c') ∈ qa) :
    Implements vc ic mc va ia (rgt ra ga qa) := by
  refine Implements.of_rgt vc va (graphOf f) ?_ ?_ hmc ?_ ?_ ?_ ?_
  · rintro c a u (rfl : a = f c) -
    exact (hf c u).symm
  · exact fun c hc => ⟨f c, hinit c hc, rfl, (get_retrieve hf c).symm⟩
  · rintro c a u (rfl : a = f c) - h
    rw [← hf] at h
    exact hr c u h
  · exact fun _ c' _ _ => ⟨f c', rfl, (get_retrieve hf c').symm⟩
  · rintro c a c' a' (rfl : a = f c) (rfl : a' = f c') - - h
    exact hg c c' h
  · rintro c a c' a' (rfl : a = f c) (rfl : a' = f c') - - h
    exact hq c c' h

/-- **Data refinement without concurrency.** The concrete program relies only on what the block
already ensures, that clients change only the observable part, and guarantees nothing; the
abstract specification is relational. Then the obligations are those of sequential data
refinement: the retrieve function commutes with changing the observable part, maps initial
states to initial states, and maps the concrete postcondition into the abstract one. -/
theorem Implements.of_tspec (f : γ → α) {ic : Set γ} {ia : Set α} {mc : K γ}
    {qc : Set (γ × γ)} {qa : Set (α × α)}
    (hf : ∀ c u, f (vc.set c u) = va.set (f c) u) (hinit : ∀ c ∈ ic, f c ∈ ia)
    (hmc : mc ≤ rgt (obsOnly vc) Set.univ qc)
    (hq : ∀ c c', (c, c') ∈ qc → (f c, f c') ∈ qa) :
    Implements vc ic mc va ia (tspec qa) := by
  rw [← rgt_univ_univ]
  exact Implements.of_retrieve f hf hinit hmc (fun c u _ => set_mem_obsOnly c u)
    (fun _ _ _ => trivial) hq

/-- `Implements.of_retrieve` for programs returning values. -/
theorem ImplementsC.of_retrieve (f : γ → α) {ic : Set γ} {ia : Set α} {mc : Comp (K γ) β}
    {rc gc : Set (γ × γ)} {qc : β → Set (γ × γ)} {ra ga : Set (α × α)} {qa : β → Set (α × α)}
    (hf : ∀ c u, f (vc.set c u) = va.set (f c) u) (hinit : ∀ c ∈ ic, f c ∈ ia)
    (hmc : mc ≤ Comp.spec fun b => rgt rc gc (qc b))
    (hr : ∀ c u, (f c, f (vc.set c u)) ∈ ra → (c, vc.set c u) ∈ rc)
    (hg : ∀ c c', (c, c') ∈ gc → (f c, f c') ∈ ga)
    (hq : ∀ b c c', (c, c') ∈ qc b → (f c, f c') ∈ qa b) :
    ImplementsC vc ic mc va ia (Comp.spec fun b => rgt ra ga (qa b)) := by
  refine ImplementsC.of_ret fun b => ?_
  rw [spec_rgt_ret]
  exact Implements.of_retrieve f hf hinit (((Comp.le_def.mp hmc).2 b).trans
    (spec_rgt_ret rc gc qc b).le) hr hg (hq b)

/-- `Implements.of_tspec` for programs returning values. -/
theorem ImplementsC.of_tspec (f : γ → α) {ic : Set γ} {ia : Set α} {mc : Comp (K γ) β}
    {qc : β → Set (γ × γ)} {qa : β → Set (α × α)}
    (hf : ∀ c u, f (vc.set c u) = va.set (f c) u) (hinit : ∀ c ∈ ic, f c ∈ ia)
    (hmc : mc ≤ Comp.spec fun b => rgt (obsOnly vc) Set.univ (qc b))
    (hq : ∀ b c c', (c, c') ∈ qc b → (f c, f c') ∈ qa b) :
    ImplementsC vc ic mc va ia (Comp.spec fun b => tspec (qa b)) := by
  have e : (fun b => (tspec (qa b) : K α)) = fun b => rgt Set.univ Set.univ (qa b) :=
    funext fun b => (rgt_univ_univ _).symm
  rw [e]
  exact ImplementsC.of_retrieve f hf hinit hmc (fun c u _ => set_mem_obsOnly c u)
    (fun _ _ _ => trivial) hq

/-! The concrete specification can be the abstract one seen through the retrieve function:
the concrete program then meets the abstract postcondition and guarantee of the states it
represents, relying only on client changes that the abstract rely allows. What remains is about
the program alone, for `rg_vcgen`. -/

theorem Implements.of_retrieve_relPre (f : γ → α) {ic : Set γ} {ia : Set α} {mc : K γ}
    {ra ga qa : Set (α × α)} (hf : ∀ c u, f (vc.set c u) = va.set (f c) u)
    (hinit : ∀ c ∈ ic, f c ∈ ia)
    (hmc : mc ≤ rgt (relPre f ra ∩ obsOnly vc) (relPre f ga) (relPre f qa)) :
    Implements vc ic mc va ia (rgt ra ga qa) :=
  Implements.of_retrieve f hf hinit hmc (fun c u h => ⟨h, set_mem_obsOnly c u⟩)
    (fun _ _ h => h) fun _ _ h => h

theorem Implements.of_tspec_relPre (f : γ → α) {ic : Set γ} {ia : Set α} {mc : K γ}
    {qa : Set (α × α)} (hf : ∀ c u, f (vc.set c u) = va.set (f c) u)
    (hinit : ∀ c ∈ ic, f c ∈ ia) (hmc : mc ≤ rgt (obsOnly vc) Set.univ (relPre f qa)) :
    Implements vc ic mc va ia (tspec qa) :=
  Implements.of_tspec f hf hinit hmc fun _ _ h => h

theorem ImplementsC.of_retrieve_relPre (f : γ → α) {ic : Set γ} {ia : Set α}
    {mc : Comp (K γ) β} {ra ga : Set (α × α)} {qa : β → Set (α × α)}
    (hf : ∀ c u, f (vc.set c u) = va.set (f c) u) (hinit : ∀ c ∈ ic, f c ∈ ia)
    (hmc : mc ≤ Comp.spec fun b => rgt (relPre f ra ∩ obsOnly vc) (relPre f ga) (relPre f (qa b))) :
    ImplementsC vc ic mc va ia (Comp.spec fun b => rgt ra ga (qa b)) :=
  ImplementsC.of_retrieve f hf hinit hmc (fun c u h => ⟨h, set_mem_obsOnly c u⟩)
    (fun _ _ h => h) fun _ _ _ h => h

theorem ImplementsC.of_tspec_relPre (f : γ → α) {ic : Set γ} {ia : Set α}
    {mc : Comp (K γ) β} {qa : β → Set (α × α)} (hf : ∀ c u, f (vc.set c u) = va.set (f c) u)
    (hinit : ∀ c ∈ ic, f c ∈ ia)
    (hmc : mc ≤ Comp.spec fun b => rgt (obsOnly vc) Set.univ (relPre f (qa b))) :
    ImplementsC vc ic mc va ia (Comp.spec fun b => tspec (qa b)) :=
  ImplementsC.of_tspec f hf hinit hmc fun _ _ _ h => h

end Retrieve

end RGAlgebra
