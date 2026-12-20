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
* `CoupledLiftG`, `of_liftG`, `coupledLiftG_of_split`, `coupledLiftG_of_guar` : lifting to
  coupled runs, for any environments; `CoupledLift`, `Implements.of_lift`, `coupledLift_of_split`,
  `coupledLift_of_guar` are their cases for blocks.
* `Implements.of_split` : data refinement of a split block, by a forward simulation.
* `CoupledRef.anti`, `CoupledRef.assert_le`.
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

/-- The concrete block, under its environment `Ec`, lifts to coupled runs along the simulation
`G2`, with environment steps `Ecpl`, beside the concrete block itself: what the bridges to data
refinement need of the concrete program. -/
def CoupledLiftG (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) (Ec : Set (γ × γ))
    (Ecpl : Set ((U × γ × α) × (U × γ × α))) (ic : Set γ) (ia : Set α) (mc : K γ) : Prop :=
  τ ic ⨾ (mc ⋒ envOf K Ec) ≤ push (cOf (α := α) vc)
    (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
      (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) Ecpl) ⋒
        pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ envOf K Ec))))

/-- **Data refinement from coupled runs.** If the concrete block lifts to coupled runs beside
it, and those runs are runs of the abstract block, the concrete block implements the abstract
one. -/
theorem of_liftG [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)} {Ea : Set (α × α)}
    {Ecpl : Set ((U × γ × α) × (U × γ × α))} {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} (hL : CoupledLiftG vc va R G2 Ec Ecpl ic ia mc)
    (hint : τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) Ecpl) ⋒
          pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ envOf K Ec))) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ envOf K Ea))) :
    push vc.get (τ ic ⨾ (mc ⋒ envOf K Ec)) ≤ push va.get (τ ia ⨾ (ma ⋒ envOf K Ea)) :=
  calc push vc.get (τ ic ⨾ (mc ⋒ envOf K Ec)) = push vc.get (τ ic ⨾ (mc ⋒ envOf K Ec)) := rfl
    _ ≤ push vc.get (push (cOf (α := α) vc) _) := push_mono _ hL
    _ = push Prod.fst _ := by rw [← push_comp, get_comp_cOf vc]
    _ = push va.get (push (aOf va) _) := by rw [← push_comp, get_comp_aOf va]
    _ ≤ push va.get (τ ia ⨾ (ma ⋒ envOf K Ea)) := push_mono _ ((gc _ _ _).mpr hint)

/-- The steps of `gD`, from coupled states, lift to coupled runs along the simulation. -/
theorem shapeG_le_push_coupled [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {Ec : Set (γ × γ)}
    {Ecpl : Set ((U × γ × α) × (U × γ × α))} {ic : Set γ} {ia : Set α} {gD : Set (γ × γ)}
    (hlift : ∀ p ∈ cpl vc va R, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ cpl vc va R, cOf vc p' = y ∧ (p, p') ∈ Ecpl)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    (τ ic ⨾ iter (atom gD Ec) : K γ) ≤ push (cOf (α := α) vc)
      (τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2) Ecpl)) := by
  have h := le_push_coupledRunG (K := K) vc va R G2 (ic := ic) (ia := ia) hlift hinit
    (Set.empty_subset _) hsim
  rwa [iter_sup_abort_empty, coupledRunG, show relPre (cOf vc) (∅ : Set (γ × γ)) = ∅ from
    Set.eq_empty_of_forall_notMem fun _ h => h, Set.inter_empty, iter_sup_abort_empty] at h

/-- **A block guaranteeing its steps lifts to coupled runs.** Every step the concrete program
takes before it aborts is in `gD` (`Guarantees`); its aborts are carried along beside the
coupled runs, those at once by `ImmediateAborts`. -/
theorem coupledLiftG_of_guar [Nonempty γ] [Nonempty α] [ImmediateAborts (K γ)]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {Ec : Set (γ × γ)} {Ecpl : Set ((U × γ × α) × (U × γ × α))} {ic : Set γ} {ia : Set α}
    {mc : K γ} {gD : Set (γ × γ)}
    (hlift : ∀ p ∈ cpl vc va R, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ cpl vc va R, cOf vc p' = y ∧ (p, p') ∈ Ecpl)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hg : Guarantees gD mc)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    CoupledLiftG vc va R G2 Ec Ecpl ic ia mc := by
  have hK := shapeG_le_push_coupled (K := K) vc va R G2 hlift hinit hsim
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
      Ecpl) : K (U × γ × α)) ≤ chaos := by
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
aborts, each taking program steps of `gD`, lifts to coupled runs. -/
theorem coupledLiftG_of_split [Nonempty γ] [Nonempty α] [∀ σ, Subsystems.{v} (K σ) σ]
    [∀ σ, InfiniteSync (K σ) σ] (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α)))
    {Ec : Set (γ × γ)} {Ecpl : Set ((U × γ × α) × (U × γ × α))} {ic : Set γ} {ia : Set α}
    {mc mn mab : K γ} {gD : Set (γ × γ)}
    (hlift : ∀ p ∈ cpl vc va R, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ cpl vc va R, cOf vc p' = y ∧ (p, p') ∈ Ecpl)
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a)
    (hsplit : AbortSplit mc mn mab) (hn : mn ≤ guar gD) (ha : mab ≤ guar gD)
    (hsim : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ gD →
      ∃ a', (c', a') ∈ R ∧ vc.get c' = va.get a' ∧ ((c, a), (c', a')) ∈ G2) :
    CoupledLiftG vc va R G2 Ec Ecpl ic ia mc := by
  have hK := shapeG_le_push_coupled (K := K) vc va R G2 hlift hinit hsim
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


/-- The concrete block lifts to coupled runs along the simulation `G2`, from coupled states,
beside the concrete block itself: what the bridges to data refinement need of the concrete
program. It holds of a block split where it aborts (`coupledLift_of_blockSplit`), and of one
guaranteeing its steps (`coupledLift_of_guar`). -/
def CoupledLift (R : Set (γ × α)) (G2 : Set ((γ × α) × (γ × α))) (ic : Set γ) (ia : Set α)
    (mc : K γ) : Prop :=
  CoupledLiftG vc va R G2 (obsOnly vc) (relOn (cpl vc va R) ∩ hidFix) ic ia mc

/-- **Data refinement from coupled runs.** If the concrete block lifts to coupled runs beside it
(`CoupledLift`), and those runs are runs of the abstract block (`hint`), the concrete block
implements the abstract one. -/
theorem Implements.of_lift [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    (G2 : Set ((γ × α) × (γ × α))) {ic : Set γ}
    {ia : Set α} {mc : K γ} {ma : K α} (hL : CoupledLift vc va R G2 ic ia mc)
    (hint : τ (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ⨾
        (iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
          (relOn (cpl vc va R) ∩ hidFix)) ⋒ pull (cOf (α := α) vc) (τ ic ⨾ (mc ⋒ hideEnv K vc))) ≤
      pull (aOf va) (τ ia ⨾ (ma ⋒ hideEnv K va))) :
    Implements vc ic mc va ia ma :=
  of_liftG vc va R G2 hL hint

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
          (relOn (cpl vc va R) ∩ hidFix))) :=
  shapeG_le_push_coupled vc va R G2 (lift_obsOnly vc va R hR) hinit hsim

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
    CoupledLift vc va R G2 ic ia mc :=
  coupledLiftG_of_guar vc va R G2 (lift_obsOnly vc va R hR) hinit hg hsim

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
    CoupledLift vc va R G2 ic ia mc :=
  coupledLiftG_of_split vc va R G2 (lift_obsOnly vc va R hR) hinit hsplit hn ha hsim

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
  rw [pull_assert, pull_assert, RGAlgebra.assert, RGAlgebra.assert,
      seq_sup_right, ← SeqAlgebra.seq_assoc,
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


end RGAlgebra
