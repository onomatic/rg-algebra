import RGAlgebra.Presheaf.DataReif
import RGAlgebra.Presheaf.CoupledRef
import RGAlgebra.Presheaf.Subsystems
import RGAlgebra.AbortSplit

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

## Main results

* `AbortSplit.conj_iter_atom` : conjoining an environment constraint keeps a split.
* `le_push_of_split` : a split command lifts, with its aborts, along a map of states onto.
* `Implements.of_split` : data refinement of a split block, by a forward simulation.
* `CoupledRef.anti`, `CoupledRef.assert_le`.
* `Implements.of_coupledRef` : coupled refinement of the bodies gives data refinement of the
  blocks.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf Optics

universe u v

/-- Conjoining an environment constraint, or any iterated atom, keeps a split: it distributes
over `⨾`, and is strict for abort. -/
theorem AbortSplit.conj_iter_atom {α C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] [Subsystems.{v} C α] {c n a : C} (h : AbortSplit c n a)
    (g r : Set (α × α)) :
    AbortSplit (c ⋒ RGAlgebra.iter (atom g r)) (n ⋒ RGAlgebra.iter (atom g r)) (a ⋒ RGAlgebra.iter (atom g r)) := by
  have key : (a ⨾ ⊤) ⋒ RGAlgebra.iter (atom g r) = (a ⋒ RGAlgebra.iter (atom g r)) ⨾ ⊤ := by
    rw [conj_comm, Subsystems.iter_atom_conj_seq, conj_abort, conj_comm]
  refine ⟨?_, conj_mono h.run_le le_rfl, ?_⟩
  · calc c ⋒ RGAlgebra.iter (atom g r) ≤ (n ⊔ a ⨾ ⊤) ⋒ RGAlgebra.iter (atom g r) := conj_mono h.le le_rfl
      _ = n ⋒ RGAlgebra.iter (atom g r) ⊔ (a ⋒ RGAlgebra.iter (atom g r)) ⨾ ⊤ := by rw [conj_sup_left, key]
  · rw [← key]
    exact conj_mono h.abort_le le_rfl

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
    Implements vc ic mc va ia ma := by
  set X : K γ := τ ic ⨾ (mc ⋒ hideEnv K vc)
  set Q0 := cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia
  set I : K (U × γ × α) := iter (atom (relOn (cpl vc va R) ∩ relPre (pairOf vc va) G2)
    (relOn (cpl vc va R) ∩ hidFix))
  have hpc := cOf_surjective (α := α) vc
  -- What the block does without aborting lifts to coupled runs that never abort.
  have hK : (τ ic ⨾ iter (atom gD (obsOnly vc)) : K γ) ≤ push (cOf (α := α) vc) (τ Q0 ⨾ I) := by
    have h := le_push_coupledRunS (K := K) vc va R G2 (ic := ic) (ia := ia) hR hinit
      (Set.empty_subset _) hsim
    rwa [iter_sup_abort_empty, coupledRunS_empty] at h
  have hchaos : (τ ic ⨾ iter (atom gD (obsOnly vc)) : K γ) ≤ chaos := by
    refine (test_seq_le _ _).trans ?_
    rw [chaos_eq_iter]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  -- So the block lifts, its aborts carried along beside it.
  have hlift : X ≤ push (cOf (α := α) vc) (τ Q0 ⨾ (I ⋒ pull (cOf (α := α) vc) X)) :=
    le_push_of_split _ hpc hsplit (hn.trans hchaos) (ha.trans hchaos) (hn.trans hK)
      (ha.trans hK)
  -- Pushed down to the observable part along either projection.
  calc block vc ic mc = push vc.get X := rfl
    _ ≤ push vc.get (push (cOf (α := α) vc) (τ Q0 ⨾ (I ⋒ pull (cOf (α := α) vc) X))) :=
        push_mono _ hlift
    _ = push Prod.fst (τ Q0 ⨾ (I ⋒ pull (cOf (α := α) vc) X)) := by
        rw [← push_comp, get_comp_cOf vc]
    _ = push va.get (push (aOf va) (τ Q0 ⨾ (I ⋒ pull (cOf (α := α) vc) X))) := by
        rw [← push_comp, get_comp_aOf va]
    _ ≤ block va ia ma := push_mono _ ((gc _ _ _).mpr hint)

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
    Implements vc ic mc va ia ma := by
  set O := obsOnly vc
  set Ro := cplObs vc va R
  have hshape : ∀ m : K γ, m ≤ guar gD →
      τ ic ⨾ (m ⋒ hideEnv K vc) ≤ τ ic ⨾ iter (atom gD O) := fun m hm => by
    refine seq_mono_right _ ((conj_mono hm le_rfl).trans (le_of_eq ?_))
    rw [guar_eq_iter, hideEnv, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ,
      Set.univ_inter]
  have hsplit' : AbortSplit (τ ic ⨾ (mc ⋒ hideEnv K vc)) (τ ic ⨾ (mn ⋒ hideEnv K vc))
      (τ ic ⨾ (mab ⋒ hideEnv K vc)) :=
    (hsplit.conj_iter_atom Set.univ O).test_seq ic
  refine Implements.of_split vc va R Set.univ hR hinit hsplit' (hshape mn hn) (hshape mab ha)
    (fun c a c' hca hg hc => ?_) ?_
  · obtain ⟨a', ha', hg'⟩ := hgD c c' hc ⟨a, hca, hg⟩
    exact ⟨a', ha', hg', Set.mem_univ _⟩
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

end Bridge

end RGAlgebra
