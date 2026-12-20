import RGAlgebra.Presheaf.Basic
import RGAlgebra.CompStepped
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
by the junction law (`Presheaf.push_seq_iter`).

## Main definitions

* `obsOnly v` : steps changing only the observable part.
* `hideEnv v` : an environment changing only the observable part.
* `block v init c`, written `⟪init ▸ c⟫ v` : what can be observed of a data structure.
* `Implements`, written `⟪ic ▸ mc⟫ vc ≤ ⟪ia ▸ ma⟫ va` : every observable behaviour of the
  concrete block is one of the abstract.
* `blockC`, `ImplementsC` : the same for programs returning values.

## Main results

* `block_id`, `implements_id_iff` : with nothing hidden, implementing is refining.
* `Implements.trans`, `Implements.of_le`, `Implements.le` : refinement on either side.
* `Implements.of_coupling` : a coupling kept at every step gives the refinement.
* `of_simG`, `of_rgt_simG` : the cores, for any environments, the concrete one's steps lifting
  to coupled steps (`le_push_coupledRunG`). `Implements.of_sim` and `Implements.of_rgt_sim` are
  their cases for blocks (`lift_obsOnly`), and `ImplementsE.of_sim`, `ImplementsE.of_rgt_sim`
  those for explicit environments (`RGAlgebra.DataReifEnvSim`).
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

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf Optics
open scoped SetRel

universe u

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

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

variable (K) in
/-- An environment whose steps are in `E`. -/
def envOf (E : Set (σ × σ)) : K σ := iter (atom Set.univ E)

omit [Presheaf K] in
/-- An environment never aborts. -/
theorem envOf_le_chaos (E : Set (σ × σ)) : (envOf K E : K σ) ≤ chaos := by
  rw [envOf, chaos_eq_iter]
  exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))


/-- What can be observed of a data structure with representation `σ`, observed through `v`,
started in `init` and running `c`: its environment changes only the observable part, and the
rest is hidden. -/
def block [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) (c : K σ) : K U :=
  push v.get (τ init ⨾ (c ⋒ hideEnv K v))

@[inherit_doc] scoped notation:max "⟪" init:max " ▸ " c "⟫ " v:max => block v init c

@[gcongr]
theorem block_mono [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) {c d : K σ} (h : c ≤ d) :
    block v init c ≤ block v init d :=
  push_mono _ (seq_mono_right _ (conj_mono h le_rfl))

/-- A block from more initial states can do more. -/
theorem block_init_mono [Nonempty σ] (v : LawfulLens σ U) {init init' : Set σ}
    (h : init ⊆ init') (c : K σ) : block v init c ≤ block v init' c :=
  push_mono _ (seq_mono_left (test_mono h) _)

/-- A block is the join of the blocks from each of its initial states. -/
theorem block_le_of_points [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) (c : K σ) {d : K U}
    (h : ∀ s ∈ init, block v {s} c ≤ d) : block v init c ≤ d := by
  rw [block, gc, ← iSup_test_singleton_seq (τ init ⨾ (c ⋒ hideEnv K v))]
  refine iSup_le fun s => ?_
  rw [← SeqAlgebra.seq_assoc, test_seq]
  by_cases hs : s ∈ init
  · rw [show ({s} : Set σ) ⊓ init = {s} from
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hs)]
    exact (gc _ _ _).mp (h s hs)
  · rw [show ({s} : Set σ) ⊓ init = ⊥ from (Set.disjoint_singleton_left.mpr hs).eq_bot, test_bot,
      magic_seq]
    exact bot_le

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
  exact push_id c

end Block

section Implements

variable {γ α β U : Type} [Nonempty γ] [Nonempty α] [Nonempty β]

/-- The concrete data structure implements the abstract one: every observable behaviour of the
concrete block is one of the abstract block. -/
def Implements (vc : LawfulLens γ U) (ic : Set γ) (mc : K γ) (va : LawfulLens α U) (ia : Set α)
    (ma : K α) : Prop :=
  block vc ic mc ≤ block va ia ma

/-- `⟪ic ▸ mc⟫ vc ≤ ⟪ia ▸ ma⟫ va` is `Implements`, the refinement of blocks it unfolds to. -/
scoped notation:50 (priority := high) "⟪" ic:max " ▸ " mc "⟫ " vc:max " ≤ " "⟪" ia:max " ▸ " ma
  "⟫ " va:max => Implements vc ic mc va ia ma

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

/-- A coupled state seen as a pair of a concrete and an abstract state. -/
def pairOf (p : U × γ × α) : γ × α := (cOf vc p, aOf va p)

/-- Steps of pairs whose abstract part is a step of `ga`. -/
def liftA (ga : Set (α × α)) : Set ((γ × α) × (γ × α)) := {x | (x.1.2, x.2.2) ∈ ga}

/-- Coupled runs from `Q` whose program steps are steps of `G2`, seen as pairs: those a forward
simulation chooses, one step at a time. -/
def coupledRunS (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) (B : Set (γ × γ))
    (Q : Set (U × γ × α)) : K (U × γ × α) :=
  τ Q ⨾ iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
    (relOn (cpl vc va R) ∩ hidFix) ⊔ ε (relOn (cpl vc va R) ∩ hidFix ∩ relPre (cOf vc) B) ⨾ ⊤)

omit [Presheaf K] in
theorem coupledRun_eq (R : Set (γ × α)) (B : Set (γ × γ)) (Q : Set (U × γ × α)) :
    (coupledRun vc va R B Q : K (U × γ × α)) = coupledRunS vc va R Set.univ B Q := by
  rw [coupledRunS, relPre_univ, Set.inter_univ]
  rfl

/-- Coupled runs from `Q` whose program steps are steps of `G2`, seen as pairs, and whose
environment steps are those of `Ecpl`; after an environment step that is one of `B` on the
concrete side, anything may happen. For blocks, `Ecpl` is the coupled steps fixing the hidden
parts (`coupledRunS`); under explicit environments, the coupled steps of both
(`coupledRunSE`). -/
def coupledRunG (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    (Ecpl : Set ((U × γ × α) × (U × γ × α))) (B : Set (γ × γ)) (Q : Set (U × γ × α)) :
    K (U × γ × α) :=
  τ Q ⨾ iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) Ecpl ⊔
    ε (Ecpl ∩ relPre (cOf vc) B) ⨾ ⊤)

omit [Presheaf K] in
theorem coupledRunS_eq (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) (B : Set (γ × γ))
    (Q : Set (U × γ × α)) :
    (coupledRunS vc va R G2 B Q : K (U × γ × α)) =
      coupledRunG vc va R G2 (relOn (cpl vc va R) ∩ hidFix) B Q := rfl

/-- For blocks: a step of the environment changing the observable part lifts to a coupled step
fixing the hidden parts, when changing the observable part keeps the coupling. -/
theorem lift_obsOnly (R : Set (γ × α))
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R) :
    ∀ p ∈ cpl vc va R, ∀ y, (cOf vc p, y) ∈ obsOnly vc →
      ∃ p' ∈ cpl vc va R, cOf vc p' = y ∧ (p, p') ∈ relOn (cpl vc va R) ∩ hidFix := by
  set Rp := cpl vc va R
  have hRp : ∀ p ∈ Rp, vc.get (cOf vc p) = va.get (aOf va p) := fun p _ => by
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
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

/-- **Lifting a block to coupled runs.** From coupled starts, the concrete block's program steps
of `gD`, matched by a forward simulation, its environment's steps of `Ec`, each lifting to a
coupled step of `Ecpl` (`hlift`), and its aborts after an environment step of `B`, lift to
coupled runs. -/
theorem le_push_coupledRunG [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)}
    {Ecpl : Set ((U × γ × α) × (U × γ × α))} {ic : Set γ} {ia : Set α} {gD B : Set (γ × γ)}
    (hlift : ∀ p ∈ cpl vc va R, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ cpl vc va R, cOf vc p' = y ∧ (p, p') ∈ Ecpl)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ Ec)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    (τ ic ⨾ iter (atom gD Ec ⊔ ε B ⨾ ⊤) : K γ) ≤
      push (cOf (α := α) vc)
        (coupledRunG vc va R G2 Ecpl B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia)) := by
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
  have hlift_env := hlift
  -- So does one after which the concrete block aborts.
  have hlift_ab : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ B →
      ∃ p', cOf vc p' = y ∧ (p, p') ∈ Ecpl ∩ relPre (cOf vc) B := by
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

/-- **Data refinement by a forward simulation**, for any environments, the concrete one's steps
lifting to coupled steps of `Ecpl`. Its special cases are `Implements.of_sim`, for blocks, and
`ImplementsE.of_sim`, for explicit environments. -/
theorem of_simG [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)}
    {Ecpl : Set ((U × γ × α) × (U × γ × α))}
    {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α} {gD B : Set (γ × γ)}
    (hlift : ∀ p ∈ cpl vc va R, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ cpl vc va R, cOf vc p' = y ∧ (p, p') ∈ Ecpl)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ Ec)
    (hshape : τ ic ⨾ (mc ⋒ envOf K Ec) ≤ iter (atom gD Ec ⊔ ε B ⨾ ⊤))
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (hint : pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ envOf K Ec)) ⋒
        coupledRunG vc va R G2 Ecpl B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ envOf K Ea))) :
    push vc.get (τ ic ⨾ (mc ⋒ envOf K Ec)) ≤ push va.get (τ ia ⨾ (ma ⋒ envOf K Ea)) := by
  set X : K γ := τ ic ⨾ (mc ⋒ envOf K Ec)
  set W : K (U × γ × α) :=
    coupledRunG vc va R G2 Ecpl B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia)
  have hpc := cOf_surjective (α := α) vc
  have hlift : X ≤ push (cOf (α := α) vc) W :=
    calc X = τ ic ⨾ X := by rw [← SeqAlgebra.seq_assoc, test_seq, inf_idem]
      _ ≤ τ ic ⨾ iter (atom gD Ec ⊔ ε B ⨾ ⊤) := seq_mono_right _ hshape
      _ ≤ _ := le_push_coupledRunG vc va R G2 hlift hinit hB hsim
  have hfrob : X ≤ push (cOf (α := α) vc) (W ⋒ pull (cOf (α := α) vc) X) := by
    rw [push_conj_pull _ hpc]
    calc X = X ⋒ X := (conj_idem X).symm
      _ ≤ _ := conj_mono hlift le_rfl
  have hint' : push (aOf va) (W ⋒ pull (cOf (α := α) vc) X) ≤ τ ia ⨾ (ma ⋒ envOf K Ea) := by
    rw [gc, conj_comm]
    exact hint
  calc push vc.get (τ ic ⨾ (mc ⋒ envOf K Ec)) = push vc.get X := rfl
    _ ≤ push vc.get (push (cOf (α := α) vc) (W ⋒ pull (cOf (α := α) vc) X)) :=
        push_mono _ hfrob
    _ = push Prod.fst (W ⋒ pull (cOf (α := α) vc) X) := by
        rw [← push_comp, get_comp_cOf vc]
    _ = push va.get (push (aOf va) (W ⋒ pull (cOf (α := α) vc) X)) := by
        rw [← push_comp, get_comp_aOf va]
    _ ≤ push va.get (τ ia ⨾ (ma ⋒ envOf K Ea)) := push_mono _ hint'


/-- **Lifting a block to coupled runs.** From coupled starts, the concrete block's program steps
of `gD`, matched by a forward simulation, its environment's steps changing the observable part,
and its aborts after an environment step of `B`, lift to coupled runs. -/
theorem le_push_coupledRunS [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {ic : Set γ} {ia : Set α} {gD B : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ obsOnly vc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    (τ ic ⨾ iter (atom gD (obsOnly vc) ⊔ ε B ⨾ ⊤) : K γ) ≤
      push (cOf (α := α) vc)
        (coupledRunS vc va R G2 B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia)) :=
  le_push_coupledRunG vc va R G2 (lift_obsOnly vc va R hR) hinit hB hsim

/-- **Data refinement by a forward simulation.** Suppose:

* `hR` : changing the observable part keeps the coupling;
* `hinit` : each concrete start is coupled to an abstract one;
* `hshape` : the concrete block takes program steps of `gD`, and aborts only after an
  environment step of `B`, which changes only the observable part (`hB`);
* `hsim` : from coupled states, each program step of `gD` is matched by an abstract step of `GA`
  to a state coupled to the new concrete one;
* `hint` : pulled up to coupled runs whose abstract program steps are those of `GA`, the concrete
  block is the abstract block pulled up.

Then the concrete data structure implements the abstract one. The abstract witness is chosen a
step at a time, so a coupling may relate a concrete state to many abstract ones: only the runs
the simulation chooses need be abstract runs. -/
theorem Implements.of_sim [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α)))
    {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α} {gD B : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ obsOnly vc)
    (hshape : τ ic ⨾ (mc ⋒ hideEnv K vc) ≤ iter (atom gD (obsOnly vc) ⊔ ε B ⨾ ⊤))
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (hint : pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ hideEnv K vc)) ⋒
        coupledRunS vc va R G2 B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ hideEnv K va))) :
    Implements vc ic mc va ia ma :=
  of_simG vc va R G2 (lift_obsOnly vc va R hR) hinit hB hshape hsim hint

/-- **Data refinement by a coupling.** Suppose:

* `hR` : changing the observable part keeps the coupling;
* `hinit` : each concrete start is coupled to an abstract one;
* `hshape` : the concrete block takes program steps of `gD`, which keep the concrete state
  coupled (`hgD`), and aborts only after an environment step of `B`, which changes only the
  observable part (`hB`);
* `hint` : pulled up to coupled states and kept coupled at every step, the concrete block is
  the abstract block pulled up.

Then the concrete data structure implements the abstract one. This is Meinicke, Hayes and
Jones's Theorem 1, with `hint` their (69). Every coupled run must be an abstract run, which suits
a coupling that is a function; for a relation, `Implements.of_sim` asks this only of the runs a
simulation chooses. -/
theorem Implements.of_coupling [Nonempty γ] [Nonempty α] (R : Set (γ × α)) {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} {gD B : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ obsOnly vc)
    (hshape : τ ic ⨾ (mc ⋒ hideEnv K vc) ≤ iter (atom gD (obsOnly vc) ⊔ ε B ⨾ ⊤))
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hint : pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ hideEnv K vc)) ⋒
        coupledRun vc va R B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ hideEnv K va))) :
    Implements vc ic mc va ia ma := by
  refine Implements.of_sim vc va R Set.univ hR hinit hB hshape (fun c a c' hca hg hc => ?_)
    (by rwa [← coupledRun_eq])
  obtain ⟨a', ha', hg'⟩ := hgD c c' hc ⟨a, hca, hg⟩
  exact ⟨a', ha', hg', Set.mem_univ _⟩

/-- Chains of steps seen through a map are chains of the steps they are seen as. -/
theorem relRTC_relPre_subset {σ ρ : Type} (f : σ → ρ) (r : Set (ρ × ρ)) :
    relRTC (relPre f r) ⊆ relPre f (relRTC r) := by
  rintro ⟨a, b⟩ h
  change Relation.ReflTransGen _ a b at h
  change Relation.ReflTransGen _ (f a) (f b)
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail hbc

/-- **The rely-guarantee rule for data refinement, by a forward simulation**, for any
environments, the concrete one's steps lifting to coupled steps of `Ecpl` that are steps of the
abstract environment (`hEa`) and that the concrete rely allows where the abstract rely does
(`hErc`). Its special cases are `Implements.of_rgt_sim`, for blocks, and
`ImplementsE.of_rgt_sim`, for explicit environments. -/
theorem of_rgt_simG [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) {Ec : Set (γ × γ)} {Ea : Set (α × α)}
    {Ecpl : Set ((U × γ × α) × (U × γ × α))} {ic : Set γ}
    {ia : Set α} {mc : K γ} {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hlift : ∀ p ∈ cpl vc va R, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ cpl vc va R, cOf vc p' = y ∧ (p, p') ∈ Ecpl)
    (hER : Ecpl ⊆ relOn (cpl vc va R)) (hEa : Ecpl ⊆ relPre (aOf va) Ea)
    (hErc : ∀ x ∈ Ecpl, x ∈ relPre (aOf va) ra → x ∈ relPre (cOf vc) rc)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgt rc gc qc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gc →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ (a, a') ∈ ga)
    (hq : ∀ c a c' a', c ∈ ic → a ∈ ia → (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ qc → (a, a') ∈ relRTC (Ea ∪ ga) →
      (a, a') ∈ qa) :
    push vc.get (τ ic ⨾ (mc ⋒ envOf K Ec)) ≤
      push va.get (τ ia ⨾ (rgt ra ga qa ⋒ envOf K Ea)) := by
  set Rp := cpl vc va R
  set Q0 := Rp ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia
  set O := Ec
  set B : Set (γ × γ) := O ∩ rcᶜ
  set E : Set ((U × γ × α) × (U × γ × α)) := Ecpl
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
  refine of_simG vc va R (liftA ga) hlift hinit Set.inter_subset_left hshape hsim ?_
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
              (iter_mono (atom_mono Set.inter_subset_left hER)))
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
  calc pull (cOf (α := α) vc) X ⋒ coupledRunG vc va R (liftA ga) E B Q0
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


/-- **Data refinement of a rely-guarantee specification, by a forward simulation.** As
`Implements.of_rgt`, but for a coupling that may relate a concrete state to many abstract ones:

* `hsim` : from coupled states, each step of the concrete guarantee is matched by a step of the
  abstract guarantee to a state coupled to the new concrete one;
* `hq` : from a coupled start to a coupled state with the same observable part, related by the
  concrete postcondition, and reached by abstract guarantee steps and changes to the observable
  part, the abstract postcondition holds.

Only the abstract runs the simulation chooses are asked to meet the abstract specification, so
the abstract guarantee need not relate every pair of coupled states, and the postcondition is
asked only of states the chosen steps can reach. -/
theorem Implements.of_rgt_sim [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) {ic : Set γ}
    {ia : Set α} {mc : K γ} {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgt rc gc qc)
    (hr : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (a, va.set a u) ∈ ra →
      (c, vc.set c u) ∈ rc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gc →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ (a, a') ∈ ga)
    (hq : ∀ c a c' a', c ∈ ic → a ∈ ia → (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ qc → (a, a') ∈ relRTC (obsOnly va ∪ ga) →
      (a, a') ∈ qa) :
    Implements vc ic mc va ia (rgt ra ga qa) := by
  set Rp := cpl vc va R
  set E : Set ((U × γ × α) × (U × γ × α)) := relOn Rp ∩ hidFix
  set Ea := relPre (aOf va) (obsOnly va)
  have hRp : ∀ p ∈ Rp, vc.get (cOf vc p) = va.get (aOf va p) := fun p _ => by
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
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
  exact of_rgt_simG vc va R (lift_obsOnly vc va R hR) Set.inter_subset_left hEa hErc hinit
    hmc hsim hq

/-- Steps of pairs that change only the observable part, on both sides alike. -/
def envPair : Set ((γ × α) × (γ × α)) :=
  {x | ∃ u, x.2 = (vc.set x.1.1 u, va.set x.1.2 u)}

omit vc va in
/-- Pulling back keeps runs that take a program step. -/
theorem pull_stepped {σ ρ : Type} (h : σ → ρ) :
    pull h (stepped (K ρ) ρ) = stepped (K σ) σ := by
  rw [stepped, stepped, (pull h).map_seq, (pull h).map_seq, pull_iter, pull_env, pull_step,
    pull_chaos, relPre_univ]

/-- **Data refinement of a rely-guarantee specification that takes a step.** As
`Implements.of_rgt_sim`, for a concrete program every run of which that ends has taken a program
step (`hmc`, with `stepped`), and a simulation whose steps are steps of pairs (`G2`), their
abstract parts abstract guarantee steps (`hG2`). The postcondition is asked only of ends reached
through a simulation step (`hq`): a run that ends without a step is not among the concrete
program's, so nothing need match it. -/
theorem Implements.of_rgt_stepped [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) {ic : Set γ}
    {ia : Set α} {mc : K γ} {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgt rc gc qc ⋒ stepped (K γ) γ)
    (hr : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (a, va.set a u) ∈ ra →
      (c, vc.set c u) ∈ rc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gc →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (hG2 : ∀ x ∈ G2, (x.1.2, x.2.2) ∈ ga)
    (hq : ∀ c a c' a', c ∈ ic → a ∈ ia → (c, a) ∈ R → (c', a') ∈ R → vc.get c = va.get a →
      vc.get c' = va.get a' → (c, c') ∈ qc →
      ((c, a), (c', a')) ∈ relRTC (envPair vc va) ○ G2 ○ relRTC (envPair vc va ∪ G2) →
      (a, a') ∈ qa) :
    Implements vc ic mc va ia (rgt ra ga qa) := by
  set Rp := cpl vc va R
  set Q0 := Rp ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia
  set O := obsOnly vc
  set B : Set (γ × γ) := O ∩ rcᶜ
  set E : Set ((U × γ × α) × (U × γ × α)) := relOn Rp ∩ hidFix
  set D : Set ((U × γ × α) × (U × γ × α)) := relOn Rp ∩ relPre (pairOf vc va) G2
  set B' := E ∩ relPre (cOf vc) B
  set Ea := relPre (aOf va) (obsOnly va)
  set I' : K (U × γ × α) := iter (atom D E ⊔ ε B' ⨾ ⊤)
  set Hc : K γ := hideEnv K vc
  have hmc' : mc ≤ rgt rc gc qc :=
    hmc.trans ((conj_mono le_rfl stepped_le_chaos).trans (conj_chaos _).le)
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
          exact conj_mono (hmc'.trans hrgt) le_rfl
      _ ≤ iter (atom gc O ⊔ ε B ⨾ ⊤) :=
          rgSpec_conj_iter_abort_le Set.inter_subset_left (fun _ hx => Or.inl hx.2)
            (fun _ hx => ⟨hx.2, hx.1⟩) (Set.empty_subset _)
  refine Implements.of_sim vc va R G2 hR hinit Set.inter_subset_left hshape hsim ?_
  -- The pulled-up concrete block, kept coupled, is the pulled-up specification.
  set X : K γ := τ ic ⨾ (mc ⋒ Hc)
  have hXr : pull (cOf (α := α) vc) X ≤ rgt (relPre (cOf vc) rc) (relPre (cOf vc) gc)
      (relPre (cOf vc) qc) := by
    rw [← pull_rgt _ hpc]
    refine (pull (cOf (α := α) vc)).map_mono ?_
    have hHc : Hc ≤ chaos := by
      rw [chaos_eq_iter]
      exact iter_mono (atom_mono le_rfl (Set.subset_univ _))
    calc X ≤ mc ⋒ Hc := test_seq_le _ _
      _ ≤ mc ⋒ chaos := conj_mono le_rfl hHc
      _ ≤ rgt rc gc qc := by rw [conj_chaos]; exact hmc'
  set Sc : K (U × γ × α) := rgSpec (relPre (cOf vc) rc) (relPre (cOf vc) gc)
  set Sa : K (U × γ × α) := rgSpec (relPre (aOf va) ra) (relPre (aOf va) ga)
  set Tc : K (U × γ × α) := tspec (relPre (cOf vc) qc)
  set Ta : K (U × γ × α) := tspec (relPre (aOf va) qa)
  set Ha : K (U × γ × α) := iter (atom Set.univ Ea)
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
  -- It also takes a program step before it ends.
  set St : K (U × γ × α) := stepped (K (U × γ × α)) (U × γ × α)
  have hXrs : pull (cOf (α := α) vc) X ≤ (Sc ⋒ Tc) ⋒ St := by
    rw [← hrgtS, ← pull_rgt _ hpc,
      show St = pull (cOf (α := α) vc) (stepped (K γ) γ) from (pull_stepped _).symm,
      ← pull_conj _ hpc]
    refine (pull (cOf (α := α) vc)).map_mono ?_
    have hHc : Hc ≤ chaos := by
      rw [chaos_eq_iter]
      exact iter_mono (atom_mono le_rfl (Set.subset_univ _))
    calc X ≤ mc ⋒ Hc := test_seq_le _ _
      _ ≤ mc ⋒ chaos := conj_mono le_rfl hHc
      _ ≤ rgt rc gc qc ⋒ stepped (K γ) γ := by rw [conj_chaos]; exact hmc
  have hpullA : pull (aOf va) (τ ia ⨾ (rgt ra ga qa ⋒ hideEnv K va)) =
      τ (aOf va ⁻¹' ia) ⨾ ((Sa ⋒ Ta) ⋒ Ha) := by
    rw [(pull (aOf va)).map_seq, pull_test, pull_conj _ hpa, pull_rgt _ hpa, hideEnv,
      pull_iter, pull_atom, relPre_univ, hrgtS]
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
  -- Coupled steps of the environment are, as pairs, changes to the observable part; so chains
  -- through a simulation step are, as pairs, such chains.
  have hEp : E ⊆ relPre (pairOf vc va) (envPair vc va) := by
    rintro ⟨⟨u, c, a⟩, ⟨u', c', a'⟩⟩ ⟨-, he⟩
    change (c, a) = (c', a') at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨u', ?_⟩
    change (vc.set c u', va.set a u') = (vc.set (vc.set c u) u', va.set (va.set a u) u')
    rw [vc.set_set, va.set_set]
  have hreach : relRTC E ○ D ○ relRTC (E ∪ D) ⊆
      relPre (pairOf vc va) (relRTC (envPair vc va) ○ G2 ○ relRTC (envPair vc va ∪ G2)) := by
    rintro ⟨p, p'⟩ ⟨m', ⟨m, h₁, h₂⟩, h₃⟩
    refine ⟨pairOf vc va m', ⟨pairOf vc va m, ?_, h₂.2⟩, ?_⟩
    · exact relRTC_relPre_subset _ _ (relRTC_mono hEp h₁)
    · refine relRTC_relPre_subset (pairOf vc va) (envPair vc va ∪ G2) (relRTC_mono ?_ h₃)
      rintro x (hx | hx)
      · exact Or.inl (hEp hx)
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
      _ ≤ iter (atom (relPre (aOf va) ga ∩ Set.univ) (relPre (aOf va) ra ∩ Ea) ⊔
            ε ((relPre (aOf va) ra)ᶜ ∩ Ea) ⨾ ⊤) := by
          rw [Set.inter_univ]
          refine rgSpec_conj_iter_abort_le (fun _ hx => hG2 _ hx.2.2) ?_ ?_ hB'a
          · rintro x ⟨-, hx⟩
            by_cases hxa : x ∈ relPre (aOf va) ra
            · exact Or.inl ⟨hxa, hEa hx⟩
            · exact Or.inr ⟨hxa, hEa hx⟩
          · rintro x ⟨hxc, hx⟩
            exact ⟨fun hxa => hxc (hErc x hx hxa), hEa hx⟩
      _ ≤ Sa ⋒ Ha := iter_abort_le_rgSpec_conj_iter _ _ _ _
  -- The postcondition: on the runs that do not abort, which have taken a program step.
  have hT : (Tc ⋒ St) ⋒ (τ Q0 ⨾ I') ≤ Ta ⋒ Ab := by
    calc (Tc ⋒ St) ⋒ (τ Q0 ⨾ I') ≤ (Tc ⋒ St) ⋒ ((τ Q0 ⨾ iter (atom D E)) ⋒ Ab) :=
          conj_mono le_rfl hW
      _ = (Tc ⋒ (St ⋒ (τ Q0 ⨾ iter (atom D E)))) ⋒ Ab := by ac_rfl
      _ ≤ Ta ⋒ Ab := by
          refine conj_mono (tspec_conj_run_le
            ((conj_mono stepped_le_chaos le_rfl).trans ((chaos_conj _).le.trans
              (seq_mono (test_mono fun p hp => hp.1.1)
                (iter_mono (atom_mono Set.inter_subset_left Set.inter_subset_left)))))
            (by
              rw [conj_test_seq stepped_conj_bot]
              exact (seq_mono_right _ (stepped_conj_iter_le_pspec D E)).trans
                (test_seq_pspec_le _ _)) ?_) le_rfl
          rintro ⟨p, p'⟩ ⟨⟨hqc, hp, hp'⟩, hpp', ⟨-, hpc⟩, hpa⟩
          exact hq _ _ _ _ hpc hpa hp hp' (hRp p hp) (hRp p' hp') hqc (hreach hpp')
  -- The abstract rely already aborts where the coupled runs may.
  have hAb : Sa ⋒ Ab ≤ Sa :=
    rgSpec_conj_iter_abort_le_rgSpec Set.inter_subset_left Set.inter_subset_left
      fun x hx => (hB'a hx).1
  have htQ : (τ Q0 ⨾ τ Q0 : K (U × γ × α)) = τ Q0 := by
    rw [test_seq, inf_idem]
  rw [hpullA]
  calc pull (cOf (α := α) vc) X ⋒ coupledRunS vc va R G2 B Q0
      = τ Q0 ⨾ (pull (cOf (α := α) vc) X ⋒ I') := conj_test_seq hXb _ _
    _ ≤ τ Q0 ⨾ (((Sc ⋒ Tc) ⋒ St) ⋒ I') := seq_mono_right _ (conj_mono hXrs le_rfl)
    _ = τ Q0 ⨾ (((Sc ⋒ Tc) ⋒ St) ⋒ (τ Q0 ⨾ I')) := by
        rw [Tests.test_seq_conj Q0 ((Sc ⋒ Tc) ⋒ St) I',
          Tests.test_seq_conj Q0 ((Sc ⋒ Tc) ⋒ St) (τ Q0 ⨾ I'), ← SeqAlgebra.seq_assoc, htQ]
    _ ≤ τ Q0 ⨾ ((Sa ⋒ Ta) ⋒ Ha) := by
        refine seq_mono_right _ ?_
        calc ((Sc ⋒ Tc) ⋒ St) ⋒ (τ Q0 ⨾ I') =
            (Sc ⋒ (τ Q0 ⨾ I')) ⋒ ((Tc ⋒ St) ⋒ (τ Q0 ⨾ I')) := by
              rw [conj_assoc Sc, conj_conj_distrib]
          _ ≤ (Sa ⋒ Ha) ⋒ (Ta ⋒ Ab) := conj_mono hS hT
          _ = ((Sa ⋒ Ab) ⋒ Ta) ⋒ Ha := by ac_rfl
          _ ≤ (Sa ⋒ Ta) ⋒ Ha := conj_mono (conj_mono hAb le_rfl) le_rfl
    _ ≤ _ := seq_mono_left (test_mono fun p hp => hp.2) _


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
Theorem 1. Every pair of coupled states is asked to meet the abstract guarantee and
postcondition, which suits a coupling that is a function; for a relation, use
`Implements.of_rgt_sim`. -/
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
  refine Implements.of_rgt_sim vc va R hR hinit hmc hr (fun c a c' hca hca' hc => ?_)
    fun c a c' a' _ _ h₁ h₂ h₃ h₄ hqc _ => hq c a c' a' h₁ h₂ h₃ h₄ hqc
  obtain ⟨a', ha', hg'⟩ := hgD c c' hc ⟨a, hca, hca'⟩
  exact ⟨a', ha', hg', hg c a c' a' hca ha' hca' hg' hc⟩

/-- **Data refinement of a rely-guarantee specification, by a forward simulation keeping an
invariant.** As `Implements.of_rgt_sim`, with an invariant `J c₀ a₀ c a` relating the coupled
pair where the run started to the coupled pair it is at. The simulation keeps it (`hsim`), as do
changes to the observable part (`hJenv`); it holds at the start (`hJ0`); and at the end, with the
concrete postcondition, it gives the abstract one (`hq`). So the abstract witness can be steered
by where the run began, which reachability alone cannot do.

The invariant is a coupling for each start: the block is split over its initial states, and from
each the coupling is `R` with `J` for that start (`Implements.of_rgt_sim`). Fixing the start is a
history variable that never changes, so nothing of it appears in the statement. -/
theorem Implements.of_rgt_inv [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) (J : γ → α → γ → α → Prop) {ic : Set γ} {ia : Set α} {mc : K γ}
    {rc gc qc : Set (γ × γ)} {ra ga qa : Set (α × α)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgt rc gc qc)
    (hr : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (a, va.set a u) ∈ ra →
      (c, vc.set c u) ∈ rc)
    (hJ0 : ∀ c a, c ∈ ic → a ∈ ia → (c, a) ∈ R → vc.get c = va.get a → J c a c a)
    (hJenv : ∀ c₀ a₀ c a u, J c₀ a₀ c a → (c, a) ∈ R → vc.get c = va.get a →
      J c₀ a₀ (vc.set c u) (va.set a u))
    (hsim : ∀ c₀ a₀ c a c', J c₀ a₀ c a → (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gc →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ (a, a') ∈ ga ∧ J c₀ a₀ c' a')
    (hq : ∀ c₀ a₀ c a, c₀ ∈ ic → a₀ ∈ ia → J c₀ a₀ c a → (c, a) ∈ R →
      vc.get c = va.get a → (c₀, c) ∈ qc → (a₀, a) ∈ qa) :
    Implements vc ic mc va ia (rgt ra ga qa) := by
  refine block_le_of_points vc ic mc fun c₀ hc₀ => ?_
  obtain ⟨a₀, ha₀, hca₀, hg₀⟩ := hinit c₀ hc₀
  refine (Implements.of_rgt_sim vc va {x | x ∈ R ∧ J c₀ a₀ x.1 x.2} (ic := {c₀}) (ia := {a₀})
    ?_ ?_ hmc ?_ ?_ ?_).trans (block_init_mono va (Set.singleton_subset_iff.mpr ha₀) _)
  · rintro c a u ⟨h, hJ⟩ hg
    exact ⟨hR c a u h hg, hJenv _ _ c a u hJ h hg⟩
  · rintro c (rfl : c = c₀)
    exact ⟨a₀, rfl, ⟨hca₀, hJ0 _ _ hc₀ ha₀ hca₀ hg₀⟩, hg₀⟩
  · rintro c a u ⟨h, -⟩ hg hra
    exact hr c a u h hg hra
  · rintro c a c' ⟨h, hJ⟩ hg hc
    obtain ⟨a', h', hg', hga, hJ'⟩ := hsim _ _ c a c' hJ h hg hc
    exact ⟨a', ⟨h', hJ'⟩, hg', hga⟩
  · rintro c a c' a' (rfl : c = c₀) (rfl : a = a₀) - ⟨h', hJ'⟩ - hg' hqc -
    exact hq _ _ c' a' hc₀ ha₀ hJ' h' hg' hqc

/-! ### Composing data refinements

`corres`-style reasoning, function by function, with a coupling that may be a relation. An
abstract relation is carried to the concrete state through the coupling (`transport`): from any
abstract state coupled to where the concrete one starts, an abstract step of the relation reaches
a state coupled to where it ends. Carrying relations composes (`transport_comp`), so a concrete
program assembled from functions, each within the carried relation of its abstract counterpart,
is within the carried composite. A concrete specification within a carried relation implements
the abstract specification (`Implements.of_transport`), by a simulation that keeps its witness at
an abstract state the run could end in. -/

/-- An abstract relation carried to the concrete state through a coupling. -/
def transport (R : Set (γ × α)) (qa : Set (α × α)) : Set (γ × γ) :=
  {x | ∀ a, (x.1, a) ∈ R → vc.get x.1 = va.get a →
    ∃ a', (x.2, a') ∈ R ∧ vc.get x.2 = va.get a' ∧ (a, a') ∈ qa}

theorem transport_mono {R : Set (γ × α)} {q q' : Set (α × α)} (h : q ⊆ q') :
    transport vc va R q ⊆ transport vc va R q' :=
  fun _ hx a ha hg => let ⟨a', h₁, h₂, h₃⟩ := hx a ha hg; ⟨a', h₁, h₂, h h₃⟩

/-- Carrying relations composes. -/
theorem transport_comp (R : Set (γ × α)) (q₁ q₂ : Set (α × α)) :
    transport vc va R q₁ ○ transport vc va R q₂ ⊆ transport vc va R (q₁ ○ q₂) := by
  rintro ⟨c, c''⟩ ⟨c', h₁, h₂⟩ a ha hg
  obtain ⟨a', ha', hg', hq₁⟩ := h₁ a ha hg
  obtain ⟨a'', ha'', hg'', hq₂⟩ := h₂ a' ha' hg'
  exact ⟨a'', ha'', hg'', a', hq₁, hq₂⟩

open Classical in
/-- **A concrete specification within a carried relation implements the abstract one.** The
abstract specification says nothing of its steps, so a simulation may keep its witness, at every
concrete step, at an abstract state the run could end in, if there is one (the invariant of
`Implements.of_rgt_inv`). Besides the coupling being kept by changes to the observable part
(`hR`) and holding initially (`hinit`), and the relies (`hr`):

* `hgD` : the concrete guarantee keeps the concrete state coupled to some abstract state;
* `hrefl` : a run that ends where it started, within the carried relation, is within the
  abstract one;
* `hobs` : changes to the observable part keep a witness at an end.

With the whole state hidden, `hobs` holds trivially (`ImplementsC.of_transport_hidden`). -/
theorem Implements.of_transport [∀ σ, InfiniteSync (K σ) σ] [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) {ic : Set γ} {ia : Set α} {mc : K γ} {rc gc qc : Set (γ × γ)}
    {ra qa : Set (α × α)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ rgt rc gc qc)
    (hr : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (a, va.set a u) ∈ ra →
      (c, vc.set c u) ∈ rc)
    (hgD : ∀ c c', (c, c') ∈ gc → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hqc : qc ⊆ transport vc va R qa)
    (hrefl : ∀ c a, (c, a) ∈ R → vc.get c = va.get a → (c, c) ∈ transport vc va R qa →
      (a, a) ∈ qa)
    (hobs : ∀ c₀ a₀ c a u, (c₀, a₀) ∈ R → vc.get c₀ = va.get a₀ → (c, a) ∈ R →
      vc.get c = va.get a → ((c₀, c) ∈ transport vc va R qa → (a₀, a) ∈ qa) →
      (c₀, vc.set c u) ∈ transport vc va R qa → (a₀, va.set a u) ∈ qa) :
    Implements vc ic mc va ia (rgt ra Set.univ qa) := by
  refine Implements.of_rgt_inv vc va R
    (fun c₀ a₀ c a => (c₀, a₀) ∈ R ∧ vc.get c₀ = va.get a₀ ∧
      ((c₀, c) ∈ transport vc va R qa → (a₀, a) ∈ qa))
    hR hinit hmc hr (fun c a _ _ h hg => ⟨h, hg, hrefl c a h hg⟩)
    (fun c₀ a₀ c a u ⟨h₀, hg₀, hJ⟩ h hg => ⟨h₀, hg₀, hobs c₀ a₀ c a u h₀ hg₀ h hg hJ⟩) ?_ ?_
  · rintro c₀ a₀ c a c' ⟨h₀, hg₀, -⟩ h hg hc
    by_cases hend : (c₀, c') ∈ transport vc va R qa
    · obtain ⟨a', ha', hg', hq⟩ := hend a₀ h₀ hg₀
      exact ⟨a', ha', hg', Set.mem_univ _, h₀, hg₀, fun _ => hq⟩
    · obtain ⟨a', ha', hg'⟩ := hgD c c' hc ⟨a, h, hg⟩
      exact ⟨a', ha', hg', Set.mem_univ _, h₀, hg₀, fun h => absurd h hend⟩
  · rintro c₀ a₀ c a - - ⟨-, -, hJ⟩ - - hqc'
    exact hJ (hqc hqc')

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

@[inherit_doc] scoped notation:max "⟪" init:max " ▸ " m "⟫ " v:max => blockC v init m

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

/-- `⟪ic ▸ mc⟫ vc ≤ ⟪ia ▸ ma⟫ va` is `ImplementsC`, for programs. -/
scoped notation:50 (priority := high) "⟪" ic:max " ▸ " mc "⟫ " vc:max " ≤ " "⟪" ia:max " ▸ " ma
  "⟫ " va:max => ImplementsC vc ic mc va ia ma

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

/-- For programs returning nothing, implementing is implementing as commands, their runs. -/
theorem ImplementsC.of_run {mc : Comp (K γ) Unit} {ma : Comp (K α) Unit}
    (h : Implements vc ic mc.run va ia ma.run) : ImplementsC vc ic mc va ia ma :=
  .of_ret fun _ => by rwa [← Comp.run_unit, ← Comp.run_unit]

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

/-- `Implements.of_transport` for programs returning values. -/
theorem ImplementsC.of_transport [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α))
    {rc gc : Set (γ × γ)} {qc : β → Set (γ × γ)} {ra : Set (α × α)} {qa : β → Set (α × α)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hmc : mc ≤ Comp.spec fun b => rgt rc gc (qc b))
    (hr : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (a, va.set a u) ∈ ra →
      (c, vc.set c u) ∈ rc)
    (hgD : ∀ c c', (c, c') ∈ gc → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hqc : ∀ b, qc b ⊆ transport vc va R (qa b))
    (hrefl : ∀ b c a, (c, a) ∈ R → vc.get c = va.get a → (c, c) ∈ transport vc va R (qa b) →
      (a, a) ∈ qa b)
    (hobs : ∀ b c₀ a₀ c a u, (c₀, a₀) ∈ R → vc.get c₀ = va.get a₀ → (c, a) ∈ R →
      vc.get c = va.get a → ((c₀, c) ∈ transport vc va R (qa b) → (a₀, a) ∈ qa b) →
      (c₀, vc.set c u) ∈ transport vc va R (qa b) → (a₀, va.set a u) ∈ qa b) :
    ImplementsC vc ic mc va ia (Comp.spec fun b => rgt ra Set.univ (qa b)) := by
  refine ImplementsC.of_ret fun b => ?_
  rw [spec_rgt_ret]
  refine Implements.of_transport vc va R hR hinit ?_ hr hgD (hqc b) (hrefl b) (hobs b)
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

/-- **Composable data refinement of an encapsulated data structure.** With the whole state
hidden, a program returning values implements an abstract specification that says nothing of
its steps when, besides a coupled start (`hinit`), the concrete guarantee keeps the state coupled
(`hgD`), what it returns is within the carried abstract relation (`hqc`), and a run ending where
it started is abstract (`hrefl`). Carried relations compose (`transport_comp`), so `hqc` for a
program built from functions follows from `hqc` for each. -/
theorem ImplementsC.of_transport_hidden [∀ σ, InfiniteSync (K σ) σ] {β : Type} [Nonempty γ]
    [Nonempty α] (R : Set (γ × α)) {ic : Set γ} {ia : Set α} {mc : Comp (K γ) β}
    {rc gc : Set (γ × γ)} {qc : β → Set (γ × γ)} {ra : Set (α × α)} {qa : β → Set (α × α)}
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R)
    (hmc : mc ≤ Comp.spec fun b => rgt rc gc (qc b))
    (hr : ∀ c a, (c, a) ∈ R → (a, a) ∈ ra → (c, c) ∈ rc)
    (hgD : ∀ c c' a, (c, c') ∈ gc → (c, a) ∈ R → ∃ a', (c', a') ∈ R)
    (hqc : ∀ b, qc b ⊆ transport (hiddenLens γ) (hiddenLens α) R (qa b))
    (hrefl : ∀ b c a, (c, a) ∈ R → (c, c) ∈ transport (hiddenLens γ) (hiddenLens α) R (qa b) →
      (a, a) ∈ qa b) :
    ImplementsC (hiddenLens γ) ic mc (hiddenLens α) ia
      (Comp.spec fun b => rgt ra Set.univ (qa b)) :=
  ImplementsC.of_transport (vc := hiddenLens γ) (va := hiddenLens α) R (fun _ _ _ h _ => h)
    (fun c hc => let ⟨a, ha, h⟩ := hinit c hc; ⟨a, ha, h, rfl⟩) hmc
    (fun c a _ h _ hra => hr c a h hra)
    (fun c c' hc ⟨a, h, _⟩ => let ⟨a', h'⟩ := hgD c c' a hc h; ⟨a', h', rfl⟩) hqc
    (fun b c a h _ => hrefl b c a h) (fun _ _ _ _ _ _ _ _ _ _ hJ => hJ)

variable {γ α β U : Type} [Nonempty γ] [Nonempty α] {vc : LawfulLens γ U} {va : LawfulLens α U}

/-- The coupling of a retrieve function: the abstract state that a concrete one represents. -/
def graphOf (f : γ → α) : Set (γ × α) := {p | p.2 = f p.1}

omit [Nonempty γ] [Nonempty α] in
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

omit [Nonempty γ] in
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

/-- A specification that takes a step, returning values: the runs returning `b` are within its
`b`th member, as for `spec_rgt_ret`. -/
theorem spec_rgt_stepped_ret {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] (r g : Set (α' × α')) (q : β → Set (α' × α')) (b : β) :
    (Comp.spec fun b => (rgt r g (q b) ⋒ stepped C α' : C)).ret b ≤
      rgt r g (q b) ⋒ stepped C α' := by
  rw [Comp.spec_ret]
  refine sup_le le_rfl (iSup_le fun b' => ?_)
  have h := conj_seq_le (rgt r g (q b') : C) ⊥ (stepped C α') ⊥
  rw [conj_idem] at h
  exact h.trans (conj_mono (rgt_seq_bot_le r g (q b') (q b)) (stepped_seq_le bot_le))

/-- **A triple and stepping give the stepped summary.** Each run of a stepped program returning
`b` is within the specification and is stepped, so within both, by idempotence of weak
conjunction. -/
theorem Comp.Stepped.ret_le_rgt_conj {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] {m : Comp C β} {r g : Set (α' × α')} {q : β → Set (α' × α')}
    (h : m ≤ Comp.spec fun b => rgt r g (q b)) (hs : Comp.Stepped α' m) (b : β) :
    m.ret b ≤ rgt r g (q b) ⋒ stepped C α' :=
  calc m.ret b = m.ret b ⋒ m.ret b := (conj_idem _).symm
    _ ≤ rgt r g (q b) ⋒ stepped C α' :=
        conj_mono (((Comp.le_def.mp h).2 b).trans (spec_rgt_ret r g q b).le) (hs.2 b)

/-- Specifications that take a step compose. -/
theorem rgt_stepped_seq {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] (r g a b : Set (α' × α')) :
    (rgt r g a ⋒ stepped C α' : C) ⨾ (rgt r g b ⋒ stepped C α') ≤
      rgt r g (a ○ b) ⋒ stepped C α' :=
  (conj_seq_le _ _ _ _).trans (conj_mono (rgt_seq r g a b) (stepped_seq_le stepped_le_chaos))

open Classical in
/-- **Composable data refinement of an encapsulated data structure, by programs that take a
step.** As `ImplementsC.of_transport_hidden`, for a concrete program every run of which that
returns has taken a program step (`hmc`; for a specification by `spec_rgt_stepped_ret`, for a
program by `Comp.Stepped.ret_le_rgt_conj`): then nothing is asked of runs that end where they
started.
Each concrete step is matched by an abstract step to where the run could end, if it can end
there (`Implements.of_rgt_stepped`, from each start). Stepped specifications compose
(`rgt_stepped_seq`), as carried relations do (`transport_comp`). -/
theorem ImplementsC.of_transport_stepped_hidden {β : Type} (R : Set (γ × α))
    {ic : Set γ} {ia : Set α} {mc : Comp (K γ) β}
    {rc gc : Set (γ × γ)} {qc : β → Set (γ × γ)} {ra : Set (α × α)} {qa : β → Set (α × α)}
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R)
    (hmc : ∀ b, mc.ret b ≤ rgt rc gc (qc b) ⋒ stepped (K γ) γ)
    (hr : ∀ c a, (c, a) ∈ R → (a, a) ∈ ra → (c, c) ∈ rc)
    (hgD : ∀ c c' a, (c, c') ∈ gc → (c, a) ∈ R → ∃ a', (c', a') ∈ R)
    (hqc : ∀ b, qc b ⊆ transport (hiddenLens γ) (hiddenLens α) R (qa b)) :
    ImplementsC (hiddenLens γ) ic mc (hiddenLens α) ia
      (Comp.spec fun b => rgt ra Set.univ (qa b)) := by
  refine ImplementsC.of_ret fun b => ?_
  rw [spec_rgt_ret]
  refine block_le_of_points _ ic _ fun c₀ hc₀ => ?_
  obtain ⟨a₀, ha₀, h₀⟩ := hinit c₀ hc₀
  set T := transport (hiddenLens γ) (hiddenLens α) R (qa b)
  -- At the end of a simulation step, the witness is at an end the run could have, if any.
  set J : γ × α → Prop := fun x => (c₀, x.1) ∈ T → (a₀, x.2) ∈ qa b
  refine (Implements.of_rgt_stepped (hiddenLens γ) (hiddenLens α) R
    {x | (x.1.2, x.2.2) ∈ (Set.univ : Set (α × α)) ∧ J x.2} (ic := {c₀}) (ia := {a₀})
    (fun _ _ _ h _ => h) (fun c (hc : c = c₀) => ⟨a₀, rfl, hc ▸ h₀, rfl⟩)
    (hmc b)
    (fun c a _ h _ hra => hr c a h hra) (fun c a c' h _ hc => ?_) (fun _ hx => hx.1)
    ?_).trans (block_init_mono _ (Set.singleton_subset_iff.mpr ha₀) _)
  · by_cases hend : (c₀, c') ∈ T
    · obtain ⟨a', ha', -, hq⟩ := hend a₀ h₀ rfl
      exact ⟨a', ha', rfl, Set.mem_univ _, fun _ => hq⟩
    · obtain ⟨a', ha'⟩ := hgD c c' a hc h
      exact ⟨a', ha', rfl, Set.mem_univ _, fun h => absurd h hend⟩
  · rintro c a c' a' (rfl : c = c₀) (rfl : a = a₀) - - - - hqc' ⟨m', ⟨m, -, hm⟩, hend⟩
    -- From the simulation step on, the witness stays at an end the run could have.
    have key : ∀ y, (m', y) ∈ relRTC (envPair (hiddenLens γ) (hiddenLens α) ∪
        {x : (γ × α) × (γ × α) | (x.1.2, x.2.2) ∈ (Set.univ : Set (α × α)) ∧ J x.2}) → J y := by
      intro y hy
      change Relation.ReflTransGen _ m' y at hy
      induction hy with
      | refl => exact hm.2
      | tail _ hst ih =>
        rcases hst with ⟨u, hu⟩ | ⟨-, hJ⟩
        · have hu' := hu
          simp only at hu'
          rw [hu']
          exact ih
        · exact hJ
    exact key _ hend (hqc b hqc')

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
