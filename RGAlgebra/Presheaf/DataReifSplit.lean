import RGAlgebra.Presheaf.DataReif
import RGAlgebra.Presheaf.CoupledRef
import RGAlgebra.AbortSplit
import RGAlgebra.ImmAbort

/-!
# Data refinement of blocks that abort where they say

The rules of `RGAlgebra.DataReif` let the concrete block abort only after an environment step
its rely does not allow, and their coupled runs abort there whatever the concrete program does,
so the abstract block must abort there too. That suits a rely, which is the same everywhere. It
does not suit an assertion, which fails at one point of the program: the abstract program should
abort where the concrete one does, and nowhere else.

Here the concrete block is split (`RGAlgebra.AbortSplit`) into what it does without aborting
and the runs after which it aborts. Both lift to coupled runs that never abort on their own
(`le_push_of_split`), and the abort after the second is carried along by weak conjunction,
which is strict for abort: `(c ⋒ d) ⨾ ⊤ ≤ c ⋒ (d ⨾ ⊤)`. So the refinement asks of the abstract
block only what the concrete block does, aborts included (`Implements.of_split`).

**Coupled refinement and blocks.** Coupled refinement (`CoupledRef`) compares two programs over
coupled pairs of states, and is a congruence, so a parallel program is refined thread by thread.
`Implements.of_coupledRef` turns it into a refinement of blocks: a concrete program that splits
into steps of `gD` that keep the coupling, and coupled refinement under the coupling restricted
to states with the same observable part, give `Implements`. Assertions are refined by assertions
that fail where they do (`CoupledRef.assert_le`).

**Guarantees instead of splits.** Where a parallel composition aborts does not split thread by
thread, but a guarantee does: every step before an abort is in `gD` (`Guarantees`), kept by `∥`.
Beside coupled runs, weak conjunction carries the concrete aborts along; those at once happen at
a set of states (`ImmediateAborts`), so they move to the coupled state over each
(`le_push_test_seq_pull_of_isCompl`), and the block lifts (`le_push_of_guar`). Either way the
block lifts to coupled runs beside itself (`CoupledLift`), which is what the bridges use
(`Implements.of_lift`).

## Main results

* `le_push_of_split` : a split command lifts, with its aborts, along a map of states onto.
* `le_push_test_seq_pull_of_isCompl`, `le_push_of_guar` : a command guaranteeing its steps lifts.
* `CoupledLift`, `Implements.of_lift`, `coupledLift_of_split`, `coupledLift_of_guar`.
* `Implements.of_split` : data refinement of a split block, by a forward simulation.
* `CoupledRef.anti`, `CoupledRef.assert_le`.
* `Implements.of_coupledRef`, `Implements.of_coupledRef_guar` : coupled refinement of the bodies
  gives data refinement of the blocks.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf Optics

universe u v

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- **A split command lifts, with its aborts.** If what `X` does without aborting, and the runs
after which it aborts, each lift to runs of `I` from `Q`, then `X` lifts to runs of `I` from `Q`
beside `X` itself: the abort after the second is `X`'s, carried along by weak conjunction. -/
theorem le_push_of_split {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h)
    {X Xn Xa : K ρ} {Q : Set σ} {I : K σ} (hs : AbortSplit X Xn Xa) (hnc : Xn ≤ chaos)
    (hac : Xa ≤ chaos) (hln : Xn ≤ push h (τ Q ⨾ I)) (hla : Xa ≤ push h (τ Q ⨾ I)) :
    X ≤ push h (τ Q ⨾ (I ⋒ pull h X)) := by
  have key : ∀ Z : K ρ, Z ≤ chaos → Z ≤ push h (τ Q ⨾ I) →
      Z ≤ push h (τ Q ⨾ (I ⋒ pull h Z)) := by
    intro Z hZc hZ
    have hb : pull h Z ⋒ ⊥ = ⊥ :=
      conj_bot_of_le_chaos (((pull h).map_mono hZc).trans (pull_chaos h).le)
    calc Z ≤ push h (τ Q ⨾ I) ⋒ Z := le_conj hZ le_rfl
      _ = push h ((τ Q ⨾ I) ⋒ pull h Z) := (push_conj_pull h hh _ _).symm
      _ = push h (τ Q ⨾ (I ⋒ pull h Z)) := by
          rw [conj_comm, conj_test_seq hb, conj_comm]
  refine hs.le.trans (sup_le ((key _ hnc hln).trans (push_mono h (seq_mono_right _
    (conj_mono le_rfl ((pull h).map_mono hs.run_le))))) ?_)
  calc Xa ⨾ ⊤ ≤ push h (τ Q ⨾ (I ⋒ pull h Xa)) ⨾ ⊤ := seq_mono_left (key _ hac hla) _
    _ ≤ push h (τ Q ⨾ (I ⋒ pull h Xa) ⨾ ⊤) := push_seq_top h hh _
    _ ≤ push h (τ Q ⨾ (I ⋒ pull h (Xa ⨾ ⊤))) := by
        refine push_mono h ?_
        rw [SeqAlgebra.seq_assoc, (pull h).map_seq, pull_top]
        refine seq_mono_right _ ?_
        calc (I ⋒ pull h Xa) ⨾ ⊤ = (I ⋒ pull h Xa) ⨾ (nil ⋒ ⊤) := by rw [conj_abort]
          _ ≤ (I ⨾ nil) ⋒ (pull h Xa ⨾ ⊤) := conj_seq_le _ _ _ _
          _ = I ⋒ (pull h Xa ⨾ ⊤) := by rw [seq_nil]
    _ ≤ push h (τ Q ⨾ (I ⋒ pull h X)) :=
        push_mono h (seq_mono_right _ (conj_mono le_rfl ((pull h).map_mono hs.abort_le)))

/-- **A complemented command lifts from any states over where it happens.** Abort from the
states of `P` is the case of interest: an abort with no steps before it is moved to any state
over the one it happens at. -/
theorem le_push_test_seq_pull_of_isCompl {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h)
    {Z Z' : K ρ} (hZ : IsCompl Z Z') {P : Set ρ} {Q : Set σ} (hP : P ⊆ h '' Q)
    (hZP : Z ≤ τ P ⨾ ⊤) : Z ≤ push h (τ Q ⨾ pull h Z) := by
  have hT : (τ P ⨾ ⊤ : K ρ) ≤ push h (τ Q ⨾ pull h Z) ⊔ push h (τ Q ⨾ pull h Z') :=
    calc (τ P ⨾ ⊤ : K ρ) ≤ push h (τ Q) ⨾ ⊤ :=
          seq_mono_left ((test_mono hP).trans (test_image_le h hh Q)) _
      _ ≤ push h (τ Q ⨾ ⊤) := push_seq_top h hh _
      _ = push h (τ Q ⨾ pull h Z) ⊔ push h (τ Q ⨾ pull h Z') := by
          rw [← (gc' h).l_sup, ← seq_sup_right, ← (pull h).map_sup, hZ.sup_eq_top, pull_top]
  have hZ' : push h (τ Q ⨾ pull h Z') ≤ Z' :=
    (push_mono h (test_seq_le _ _)).trans ((gc h _ _).mpr le_rfl)
  calc Z ≤ Z ⊓ (push h (τ Q ⨾ pull h Z) ⊔ push h (τ Q ⨾ pull h Z')) :=
        le_inf le_rfl (hZP.trans hT)
    _ = Z ⊓ push h (τ Q ⨾ pull h Z) ⊔ Z ⊓ push h (τ Q ⨾ pull h Z') := inf_sup_left _ _ _
    _ ≤ push h (τ Q ⨾ pull h Z) ⊔ Z ⊓ Z' := sup_le_sup inf_le_right (inf_le_inf_left _ hZ')
    _ = push h (τ Q ⨾ pull h Z) := by rw [hZ.inf_eq_bot, sup_bot_eq]

/-- **A command lifts, with its aborts, beside runs it guarantees.** If `X`, from `P`, takes only
steps of `S` before it aborts, and `S` lifts to runs of `I` from `Q` over `P`, then `X` lifts to
runs of `I` from `Q` beside `X` itself. Weak conjunction carries the aborts along; those at once
are complemented (`ImmediateAborts`), so they lift from `Q` too. -/
theorem le_push_of_guar {σ ρ : Type} [ImmediateAborts (K ρ)] (h : σ → ρ)
    (hh : Function.Surjective h) {P : Set ρ} {Q : Set σ} {Y S : K ρ} {I : K σ}
    (hP : P ⊆ h '' Q) (hI : I ≤ chaos) (hX : τ P ⨾ Y ≤ S ⋒ (τ P ⨾ Y))
    (hS : S ≤ push h (τ Q ⨾ I)) : τ P ⨾ Y ≤ push h (τ Q ⨾ (I ⋒ pull h (τ P ⨾ Y))) := by
  set X := τ P ⨾ Y
  set W := pull h X
  have hbb : (⊥ : K ρ) ⋒ ⊥ = ⊥ := conj_bot_of_le_chaos bot_le
  -- The immediate aborts, from `P`, lift from `Q`.
  have hZP : X ⋒ ⊥ ≤ τ P ⨾ ⊤ := by
    rw [conj_comm, conj_test_seq hbb]
    exact seq_mono_right _ le_top
  obtain ⟨Z', hZ'⟩ := isComplemented_conj_bot X
  have hW : W ⋒ ⊥ ≤ I ⋒ W :=
    calc W ⋒ ⊥ = W ⋒ (I ⋒ ⊥) := by rw [conj_bot_of_le_chaos hI]
      _ = I ⋒ (W ⋒ ⊥) := by ac_rfl
      _ ≤ I ⋒ W := conj_mono le_rfl ((conj_mono le_rfl bot_le).trans (conj_chaos W).le)
  have hA : X ⋒ ⊥ ≤ push h (τ Q ⨾ (I ⋒ W)) := by
    refine (le_push_test_seq_pull_of_isCompl h hh hZ' hP hZP).trans (push_mono h
      (seq_mono_right _ ?_))
    rw [pull_conj h hh, (pull h).map_bot]
    exact hW
  -- Beside the lifted runs, `X` from outside `Q` keeps only its immediate aborts.
  have hsplit : (τ Q ⨾ I) ⋒ W ≤ τ Q ⨾ (I ⋒ W) ⊔ τ Qᶜ ⨾ ((τ Q ⨾ I) ⋒ W) := by
    conv_lhs => rw [← nil_seq ((τ Q ⨾ I) ⋒ W), ← test_top (C := K σ), ← sup_compl_eq_top (x := Q),
      test_sup, seq_sup_left]
    refine sup_le_sup (le_of_eq ?_) le_rfl
    rw [Tests.test_seq_conj, ← SeqAlgebra.seq_assoc, test_seq, inf_idem, ← Tests.test_seq_conj]
  have hout : τ Qᶜ ⨾ ((τ Q ⨾ I) ⋒ W) ≤ pull h (X ⋒ ⊥) := by
    rw [Tests.test_seq_conj, ← SeqAlgebra.seq_assoc, test_seq, compl_inf_eq_bot, test_bot,
      magic_seq, pull_conj h hh, (pull h).map_bot, conj_comm]
    exact conj_mono (test_seq_le _ _) le_rfl
  calc X ≤ S ⋒ X := hX
    _ ≤ push h (τ Q ⨾ I) ⋒ X := conj_mono hS le_rfl
    _ = push h ((τ Q ⨾ I) ⋒ W) := (push_conj_pull h hh _ _).symm
    _ ≤ push h (τ Q ⨾ (I ⋒ W)) ⊔ push h (pull h (X ⋒ ⊥)) := by
        rw [← (gc' h).l_sup]
        exact push_mono h (hsplit.trans (sup_le_sup le_rfl hout))
    _ ≤ push h (τ Q ⨾ (I ⋒ W)) :=
        sup_le le_rfl (((gc h _ _).mpr le_rfl).trans hA)

section Coupled

variable {γ α U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

omit [Presheaf K] in
/-- Coupled runs with no aborting step. -/
theorem coupledRunS_empty (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    (Q : Set (U × γ × α)) :
    (coupledRunS vc va R G2 ∅ Q : K (U × γ × α)) = τ Q ⨾ iter (atom
      (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) (relOn (cpl vc va R) ∩ hidFix)) := by
  rw [coupledRunS, show relPre (cOf vc) (∅ : Set (γ × γ)) = ∅ from
    Set.eq_empty_of_forall_notMem fun _ h => h, Set.inter_empty, iter_sup_abort_empty]

/-- The concrete block lifts to coupled runs along the simulation `G2`, from coupled states,
beside the concrete block itself: what the bridges to data refinement need of the concrete
program. It holds of a block split where it aborts (`coupledLift_of_blockSplit`), and of one
guaranteeing its steps (`coupledLift_of_guar`). -/
def CoupledLift (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) (ic : Set γ) (ia : Set α)
    (mc : K γ) : Prop :=
  τ ic ⨾ (mc ⋒ hideEnv K vc) ≤ push (cOf (α := α) vc)
    (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
      (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
        (relOn (cpl vc va R) ∩ hidFix)) ⋒ pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ hideEnv K vc))))

/-- **Data refinement from coupled runs.** If the concrete block lifts to coupled runs beside it
(`CoupledLift`), and those runs are runs of the abstract block (`hint`), the concrete block
implements the abstract one. -/
theorem Implements.of_lift [Nonempty γ] [Nonempty α] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} (hL : CoupledLift vc va R G2 ic ia mc)
    (hint : τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
          (relOn (cpl vc va R) ∩ hidFix)) ⋒ pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ hideEnv K vc))) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ hideEnv K va))) :
    Implements vc ic mc va ia ma :=
  calc block vc ic mc = push vc.get (τ ic ⨾ (mc ⋒ hideEnv K vc)) := rfl
    _ ≤ push vc.get (push (cOf (α := α) vc) _) := push_mono _ hL
    _ = push Prod.fst _ := by rw [← push_comp, get_comp_cOf vc]
    _ = push va.get (push (aOf va) _) := by rw [← push_comp, get_comp_aOf va]
    _ ≤ block va ia ma := push_mono _ ((gc _ _ _).mpr hint)

/-- The steps of `gD`, from coupled states, lift to coupled runs along the simulation. -/
theorem shape_le_push_coupled [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {ic : Set γ} {ia : Set α} {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    (τ ic ⨾ iter (atom gD (obsOnly vc)) : K γ) ≤ push (cOf (α := α) vc)
      (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
          (relOn (cpl vc va R) ∩ hidFix))) := by
  have h := le_push_coupledRunS (K := K) vc va R G2 (ic := ic) (ia := ia) hR hinit
    (Set.empty_subset _) hsim
  rwa [iter_sup_abort_empty, coupledRunS_empty] at h

/-- A block split into what it does without aborting and the runs after which it aborts, each
taking steps of `gD`, lifts to coupled runs. -/
theorem coupledLift_of_blockSplit [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {ic : Set γ} {ia : Set α} {mc : K γ}
    {Xn Xa : K γ} {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit (τ ic ⨾ (mc ⋒ hideEnv K vc)) Xn Xa)
    (hn : Xn ≤ τ ic ⨾ iter (atom gD (obsOnly vc)))
    (ha : Xa ≤ τ ic ⨾ iter (atom gD (obsOnly vc)))
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    CoupledLift vc va R G2 ic ia mc := by
  have hK := shape_le_push_coupled (K := K) vc va R G2 hR hinit hsim
  have hchaos : (τ ic ⨾ iter (atom gD (obsOnly vc)) : K γ) ≤ chaos := by
    refine (test_seq_le _ _).trans ?_
    rw [chaos_eq_iter]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  exact le_push_of_split _ (cOf_surjective (α := α) vc) hsplit (hn.trans hchaos)
    (ha.trans hchaos) (hn.trans hK) (ha.trans hK)

/-- **A block guaranteeing its steps lifts to coupled runs.** Every step the concrete program
takes before it aborts is in `gD` (`Guarantees`); its aborts are carried along beside the
coupled runs, those at once by `ImmediateAborts`. -/
theorem coupledLift_of_guar [Nonempty γ] [Nonempty α] [ImmediateAborts (K γ)]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {ic : Set γ} {ia : Set α} {mc : K γ} {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hg : Guarantees gD mc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    CoupledLift vc va R G2 ic ia mc := by
  have hK := shape_le_push_coupled (K := K) vc va R G2 hR hinit hsim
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
      (relOn (cpl vc va R) ∩ hidFix)) : K (U × γ × α)) ≤ chaos := by
    rw [chaos_eq_iter]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  -- The block, beside its environment, takes steps of `gD` before it aborts.
  have hX : τ ic ⨾ (mc ⋒ hideEnv K vc) ≤
      (τ ic ⨾ iter (atom gD (obsOnly vc))) ⋒ (τ ic ⨾ (mc ⋒ hideEnv K vc)) := by
    rw [← Tests.test_seq_conj]
    refine seq_mono_right _ ?_
    have he : (guar gD : K γ) ⋒ hideEnv K vc = iter (atom gD (obsOnly vc)) := by
      rw [guar_eq_iter, hideEnv, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ,
        Set.univ_inter]
    calc mc ⋒ hideEnv K vc ≤ (guar gD ⋒ mc) ⋒ hideEnv K vc := conj_mono hg le_rfl
      _ = (guar gD ⋒ hideEnv K vc) ⋒ (mc ⋒ hideEnv K vc) := by
          rw [← conj_idem (hideEnv K vc)]
          ac_rfl
      _ = _ := by rw [he]
  exact le_push_of_guar _ (cOf_surjective (α := α) vc) hP hI hX hK

/-- A concrete program split into what it does without aborting and the runs after which it
aborts, each taking program steps of `gD`, lifts to coupled runs. -/
theorem coupledLift_of_split [Nonempty γ] [Nonempty α] [∀ σ, Subsystems.{v} (K σ) σ]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {ic : Set γ} {ia : Set α} {mc mn mab : K γ} {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit mc mn mab) (hn : mn ≤ guar gD) (ha : mab ≤ guar gD)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    CoupledLift vc va R G2 ic ia mc := by
  have hshape : ∀ m : K γ, m ≤ guar gD →
      τ ic ⨾ (m ⋒ hideEnv K vc) ≤ τ ic ⨾ iter (atom gD (obsOnly vc)) := fun m hm => by
    refine seq_mono_right _ ((conj_mono hm le_rfl).trans (le_of_eq ?_))
    rw [guar_eq_iter, hideEnv, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ,
      Set.univ_inter]
  exact coupledLift_of_blockSplit vc va R G2 hR hinit
    ((hsplit.conj_iter_atom Set.univ (obsOnly vc)).test_seq ic) (hshape mn hn) (hshape mab ha) hsim

/-- **Data refinement of a block that aborts where it says.** As `Implements.of_sim`, for a
concrete block split into what it does without aborting and the runs after which it aborts
(`hsplit`), each taking program steps of `gD` and environment steps changing the observable part
(`hn`, `ha`). The coupled runs then never abort on their own: beside them, the concrete block
aborts where it does, and the abstract block need abort only there (`hint`). -/
theorem Implements.of_split [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α}
    {Xn Xa : K γ} {gD : Set (γ × γ)}
    (hR : ∀ c a u, (c, a) ∈ R → vc.get c = va.get a → (vc.set c u, va.set a u) ∈ R)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit (τ ic ⨾ (mc ⋒ hideEnv K vc)) Xn Xa)
    (hn : Xn ≤ τ ic ⨾ iter (atom gD (obsOnly vc)))
    (ha : Xa ≤ τ ic ⨾ iter (atom gD (obsOnly vc)))
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2)
    (hint : τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
          (relOn (cpl vc va R) ∩ hidFix)) ⋒ pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ hideEnv K vc))) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ hideEnv K va))) :
    Implements vc ic mc va ia ma :=
  Implements.of_lift vc va R G2
    (coupledLift_of_blockSplit vc va R G2 hR hinit hsplit hn ha hsim) hint

/-- Coupled states with the same observable part. -/
def cplObs (R : Set (γ × α)) : Set (γ × α) := {x | x ∈ R ∧ vc.get x.1 = va.get x.2}

end Coupled

section CoupledRef

variable {γ α : Type} {R R' : Set (γ × α)} {mc : K γ} {ma : K α}

/-- Coupled refinement under a coupling holds under any smaller one. -/
theorem CoupledRef.anti (h : CoupledRef R mc ma) (hR : R' ⊆ R) : CoupledRef R' mc ma := by
  have hrel : relOn R' ⊆ relOn R := fun _ hx => ⟨hR hx.1, hR hx.2⟩
  exact (conj_mono (seq_mono_left (test_mono hR) _)
    (seq_mono (test_mono hR) (iter_mono (atom_mono hrel hrel)))).trans h

/-- An assertion refines one that, from coupled states, holds only where it does: where the
concrete assertion fails, so does the abstract one. -/
theorem CoupledRef.assert_le {p : Set γ} {q : Set α} (h : ∀ x ∈ R, x.2 ∈ q → x.1 ∈ p) :
    CoupledRef R (RGAlgebra.assert p : K γ) (RGAlgebra.assert q) := by
  refine CoupledRef.of_le ?_
  rw [pull_assert, pull_assert, RGAlgebra.assert, RGAlgebra.assert, seq_sup_right, ← SeqAlgebra.seq_assoc,
    test_seq, test_seq]
  refine sup_le ?_ (le_sup_of_le_right (seq_mono_left
    (test_mono fun x hx hq => hx.2 (h x hx.1 hq)) _))
  calc (τ (R ⊓ Prod.fst ⁻¹' p) : K (γ × α)) ≤ τ (Prod.snd ⁻¹' q ⊔ (Prod.snd ⁻¹' q)ᶜ) :=
        test_mono fun x _ => by
          by_cases hx : x ∈ Prod.snd ⁻¹' q
          exacts [Or.inl hx, Or.inr hx]
    _ = τ (Prod.snd ⁻¹' q) ⊔ τ (Prod.snd ⁻¹' q)ᶜ := test_sup _ _
    _ ≤ τ (Prod.snd ⁻¹' q) ⊔ τ (Prod.snd ⁻¹' q)ᶜ ⨾ ⊤ :=
        sup_le_sup le_rfl ((seq_nil _).symm.le.trans (seq_mono_right _ le_top))

end CoupledRef

section Bridge

variable {γ α U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

/-- Coupled refinement of the bodies gives data refinement of the blocks, for a concrete block
that lifts to coupled runs (`CoupledLift`). -/
theorem Implements.of_coupledRef_lift [Nonempty γ] [Nonempty α]
    (R : Set (γ × α)) {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α}
    (hL : CoupledLift vc va R Set.univ ic ia mc)
    (h : CoupledRef (cplObs vc va R) mc ma) :
    Implements vc ic mc va ia ma := by
  set Ro := cplObs vc va R
  refine Implements.of_lift vc va R Set.univ hL ?_
  -- The coupled runs, seen as pairs, are runs between states of `Ro`, and the concrete block
  -- beside them is the concrete program's; so coupled refinement gives the abstract block.
  set X : K γ := τ ic ⨾ (mc ⋒ hideEnv K vc)
  set S0 : Set (γ × α) := {x | x ∈ Ro ∧ x.1 ∈ ic ∧ x.2 ∈ ia}
  set J : K (γ × α) := iter (atom (relOn Ro) (relOn Ro ∩ relPre Prod.snd (obsOnly va)))
  have hRo : ∀ p ∈ cpl vc va R, pairOf vc va p ∈ Ro := fun p hp => by
    refine ⟨hp, ?_⟩
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
  have hsnd : Function.Surjective (Prod.snd : γ × α → α) :=
    fun a => ⟨(Classical.arbitrary γ, a), rfl⟩
  have hc : cOf (α := α) vc = Prod.fst ∘ pairOf vc va := rfl
  have ha' : aOf (γ := γ) va = Prod.snd ∘ pairOf vc va := rfl
  rw [ha', pull_comp, ← gc, hc, pull_comp]
  -- Pushed to pairs: from a state of `S0`, runs of `J` beside the concrete block.
  have hpush1 : push (pairOf vc va) (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) :
      K (U × γ × α)) ≤ τ S0 := by
    refine (gc _ _ _).mpr ?_
    rw [pull_test]
    exact test_mono fun p hp => ⟨hRo p hp.1.1, hp.1.2, hp.2⟩
  have hpushI : push (pairOf vc va) (iter (atom (relOn (cpl vc va R) ∩
      relPre (pairOf vc va) Set.univ) (relOn (cpl vc va R) ∩ hidFix)) : K (U × γ × α)) ≤ J := by
    refine push_iter_le _ (push_atom_le _ ?_ ?_)
    · rintro x ⟨⟨hp, hp'⟩, -⟩
      exact ⟨hRo _ hp, hRo _ hp'⟩
    · rintro ⟨⟨u, c, a⟩, ⟨u', c', a'⟩⟩ ⟨⟨hp, hp'⟩, he⟩
      refine ⟨⟨hRo _ hp, hRo _ hp'⟩, ?_⟩
      change (c, a) = (c', a') at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      change va.set (va.set a u) (va.get (va.set a u')) = va.set a u'
      rw [va.get_set, va.set_set]
  have hrange : pull (pairOf vc va) (pull Prod.fst X) =
      pull (pairOf vc va) (τ (Set.range (pairOf vc va)) ⨾ pull Prod.fst X) := by
    rw [(pull (pairOf vc va)).map_seq (τ (Set.range (pairOf vc va))), pull_test,
      Set.preimage_range, show (τ Set.univ : K (U × γ × α)) = nil from test_top, nil_seq]
  -- The concrete block beside coupled runs is the concrete program's.
  have hHc : (hideEnv K vc : K γ) ≤ chaos := by
    rw [hideEnv, chaos_eq_iter]
    exact iter_mono (atom_mono le_rfl (Set.subset_univ _))
  have hPm : pull (Prod.fst : γ × α → γ) X ≤ pull Prod.fst mc :=
    (pull _).map_mono ((test_seq_le _ _).trans ((conj_mono le_rfl hHc).trans (conj_chaos _).le))
  have hcr : τ Ro ⨾ (iter (atom (relOn Ro) (relOn Ro)) ⋒ pull Prod.fst mc) ≤
      pull Prod.snd ma :=
    calc τ Ro ⨾ (iter (atom (relOn Ro) (relOn Ro)) ⋒ pull Prod.fst mc)
        = τ Ro ⨾ (pull Prod.fst mc ⋒ iter (atom (relOn Ro) (relOn Ro))) := by rw [conj_comm]
      _ = (τ Ro ⨾ pull Prod.fst mc) ⋒ within Ro := Tests.test_seq_conj _ _ _
      _ ≤ pull Prod.snd ma := h
  have hJ : τ S0 ⨾ J ≤ pull Prod.snd (hideEnv K va) := by
    refine (test_seq_le _ _).trans ?_
    rw [hideEnv, pull_iter, pull_atom, relPre_univ]
    exact iter_mono (atom_mono (Set.subset_univ _) Set.inter_subset_right)
  have hM : τ S0 ⨾ (J ⋒ pull Prod.fst X) ≤ pull Prod.snd ma :=
    (seq_mono (test_mono fun x hx => hx.1)
      (conj_mono (iter_mono (atom_mono le_rfl Set.inter_subset_left)) hPm)).trans hcr
  calc push (pairOf vc va) (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) Set.univ)
          (relOn (cpl vc va R) ∩ hidFix)) ⋒ pull (pairOf vc va) (pull Prod.fst X)))
      ≤ τ S0 ⨾ (J ⋒ pull Prod.fst X) := by
        refine (push_seq_le _ _ _).trans (seq_mono hpush1 ?_)
        rw [hrange, push_conj_pull_test]
        exact conj_mono hpushI (test_seq_le _ _)
    _ = τ (Prod.snd ⁻¹' ia) ⨾ ((τ S0 ⨾ J) ⋒ (τ S0 ⨾ (J ⋒ pull Prod.fst X))) := by
        rw [← Tests.test_seq_conj, ← conj_assoc, conj_idem, ← SeqAlgebra.seq_assoc, test_seq,
          inf_eq_right.mpr fun x hx => hx.2.2]
    _ ≤ τ (Prod.snd ⁻¹' ia) ⨾ (pull Prod.snd (hideEnv K va) ⋒ pull Prod.snd ma) :=
        seq_mono_right _ (conj_mono hJ hM)
    _ = pull Prod.snd (τ ia ⨾ (ma ⋒ hideEnv K va)) := by
        rw [(pull _).map_seq, pull_test, pull_conj _ hsnd, conj_comm]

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

end Bridge

end RGAlgebra
