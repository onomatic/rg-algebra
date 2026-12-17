import RGAlgebra.LocalRefine
import RGAlgebra.AbortSplit

/-!
# Local blocks that abort where they say

Route A's counterpart of `RGAlgebra.Presheaf.DataReifSplit`. A concrete block split into what it
does without aborting and the runs after which it aborts (`RGAlgebra.AbortSplit`) lifts, by the
junction law, to coupled runs that never abort on their own, its aborts carried along by weak
conjunction (`le_lib_of_split`). So the hiding theorem asks the abstract block to abort only
where the concrete one does (`hideV_of_split`), and assertions are refined by assertions.

**Coupled refinement over one state.** With both representations variables of one state, a
concrete program refines an abstract one under a coupling invariant `I` when every run of the
concrete program from `I` that stays in `I` is a run of the abstract one (`CoupledRefV`). It is
a congruence for `⨾` and iteration, since conjoining a state invariant splits over `⨾`
(`Subsystems`), and it compares steps with steps and assertions with assertions. For a concrete
program that does not mention `x`, it gives the hiding theorem (`hideV_of_coupledRefV`).

## Main results

* `le_lib_of_split` : a split command lifts, with its aborts.
* `hideV_of_split` : the hiding theorem for a split block, by a forward simulation.
* `CoupledRefV` : coupled refinement over one state, with `seq`, `iter`, `atom`, `assert_le`.
* `hideV_of_coupledRefV` : coupled refinement of the programs gives the hiding theorem.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Liberation

universe u v w

variable {C : Type*} {α : Type u} {V : Type v} [RelyGuaranteeAlgebra C] [Tests C (Set α)]
  [SyncSteps C α]

/-! ### Coupled refinement over one state -/

section CoupledRefV

/-- Coupled refinement under the invariant `I`: from a state of `I`, every run of `mc` staying in
`I` is a run of `ma`. -/
def CoupledRefV (I : Set α) (mc ma : C) : Prop := (τ I ⨾ mc) ⋒ within I ≤ ma

variable {I : Set α} {mc ma c₁ c₂ a₁ a₂ : C}

private theorem conj_within_le_self (R : Set α) (c : C) : c ⋒ within R ≤ c := by
  refine (conj_mono_right c ((within_le_iter R).trans ?_)).trans
    (conj_comm (chaos : C) c ▸ (chaos_conj c).le)
  rw [chaos_eq_iter (α := α)]
  exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))

private theorem atom_conj_iter_le' (g r G E : Set (α × α)) :
    (atom g r : C) ⋒ iter (atom G E) ≤ atom (g ∩ G) (r ∩ E) := by
  have hnil : (nil : C) ⋒ iter (atom G E) ≤ nil := by
    rw [iter_unfold, conj_sup, conj_nil_nil, nil_conj_atom, sup_bot_eq]
  conv_lhs => rw [← seq_nil (atom g r), iter_unfold (atom G E)]
  rw [conj_sup, conj_comm _ nil, nil_conj_atom, bot_sup_eq, atom_conj_sync, atom_conj_atom]
  exact (seq_mono_right _ hnil).trans (seq_nil _).le

theorem CoupledRefV.of_le (h : τ I ⨾ mc ≤ ma) : CoupledRefV I mc ma :=
  (conj_within_le_self _ _).trans h

@[gcongr] theorem CoupledRefV.mono (h : CoupledRefV I mc ma) {mc' ma' : C} (hc : mc' ≤ mc)
    (ha : ma ≤ ma') : CoupledRefV I mc' ma' :=
  (conj_mono (seq_mono_right _ hc) le_rfl).trans (h.trans ha)

/-- A step refines one that allows every transition it makes between states of `I`. -/
theorem CoupledRefV.atom {gc rc ga ra : Set (α × α)} (hg : gc ∩ relOn I ⊆ ga)
    (hr : rc ∩ relOn I ⊆ ra) : CoupledRefV I (atom gc rc : C) (atom ga ra) :=
  (conj_mono (test_seq_le _ _) (within_le_iter I)).trans
    ((atom_conj_iter_le' _ _ _ _).trans (atom_mono hg hr))

/-- An assertion refines one that, in `I`, holds only where it does: where the concrete
assertion fails, so does the abstract one. -/
theorem CoupledRefV.assert_le {p q : Set α} (h : ∀ s ∈ I, s ∈ q → s ∈ p) :
    CoupledRefV I (RGAlgebra.assert p : C) (RGAlgebra.assert q) := by
  refine CoupledRefV.of_le ?_
  rw [RGAlgebra.assert, RGAlgebra.assert, seq_sup_right, ← SeqAlgebra.seq_assoc, test_seq,
    test_seq]
  refine sup_le ?_ (le_sup_of_le_right (seq_mono_left
    (test_mono fun s hs hq => hs.2 (h s hs.1 hq)) _))
  calc (τ (I ⊓ p) : C) ≤ τ (q ⊔ qᶜ) := test_mono fun s _ => by
        by_cases hs : s ∈ q
        exacts [Or.inl hs, Or.inr hs]
    _ = τ q ⊔ τ qᶜ := test_sup _ _
    _ ≤ τ q ⊔ τ qᶜ ⨾ ⊤ := sup_le_sup le_rfl ((seq_nil _).symm.le.trans (seq_mono_right _ le_top))

variable [Subsystems.{w} C α]

/-- Coupled refinement is a congruence for `⨾`. -/
theorem CoupledRefV.seq (h₁ : CoupledRefV I c₁ a₁) (h₂ : CoupledRefV I c₂ a₂) :
    CoupledRefV I (c₁ ⨾ c₂) (a₁ ⨾ a₂) :=
  (Subsystems.test_seq_seq_conj_within_le I c₁ c₂).trans (seq_mono h₁ h₂)

/-- And for iteration, by coinduction. -/
theorem CoupledRefV.iter (h : CoupledRefV I c₁ a₁) :
    CoupledRefV I (RGAlgebra.iter c₁) (RGAlgebra.iter a₁) := by
  unfold CoupledRefV at *
  refine le_iter ?_
  conv_lhs => rw [iter_unfold c₁, seq_sup_right, seq_nil, conj_sup_left]
  exact sup_le_sup ((conj_within_le_self _ _).trans (test_le_nil _))
    ((Subsystems.test_seq_seq_conj_within_le I _ _).trans (seq_mono h le_rfl))

end CoupledRefV

/-! ### The hiding theorem for split blocks -/

variable [Vars α V] [LiberationJunction C α V]

/-- **A split command lifts, with its aborts.** If what `X` does without aborting, and the runs
after which it aborts, each lie within runs of `L` from `Q` with `x` liberated, then so does
`X`, beside `X` liberated: the abort after the second is `X`'s, carried along by weak
conjunction. -/
theorem le_lib_of_split (x : V) {X Xn Xa : C} {Q : Set α} {L : C} (hs : AbortSplit X Xn Xa)
    (hnc : Xn ≤ chaos) (hac : Xa ≤ chaos) (hln : Xn ≤ lib x (τ Q ⨾ L))
    (hla : Xa ≤ lib x (τ Q ⨾ L)) :
    X ≤ lib x (τ Q ⨾ (L ⋒ lib x X)) := by
  have key : ∀ Z : C, Z ≤ chaos → Z ≤ lib x (τ Q ⨾ L) →
      Z ≤ lib x (τ Q ⨾ (L ⋒ lib x Z)) := by
    intro Z hZc hZ
    have hb : lib x Z ⋒ ⊥ = ⊥ :=
      conj_bot_of_le_chaos ((lib_mono x hZc).trans (free_chaos (x := x)).le)
    calc Z ≤ lib x (τ Q ⨾ L) ⋒ lib x Z := le_conj hZ (le_lib x Z)
      _ = lib x ((τ Q ⨾ L) ⋒ lib x Z) := (lib_conj x _ _).symm
      _ = lib x (τ Q ⨾ (L ⋒ lib x Z)) := by rw [conj_comm, conj_test_seq hb, conj_comm]
  refine hs.le.trans (sup_le ((key _ hnc hln).trans (lib_mono x (seq_mono_right _
    (conj_mono le_rfl (lib_mono x hs.run_le))))) ?_)
  calc Xa ⨾ ⊤ ≤ lib x (τ Q ⨾ (L ⋒ lib x Xa)) ⨾ ⊤ := seq_mono_left (key _ hac hla) _
    _ ≤ lib x (τ Q ⨾ (L ⋒ lib x Xa) ⨾ ⊤) := LiberationJunction.lib_seq_top x _
    _ ≤ lib x (τ Q ⨾ (L ⋒ lib x (Xa ⨾ ⊤))) := by
        refine lib_mono x ?_
        rw [SeqAlgebra.seq_assoc]
        refine seq_mono_right _ ?_
        calc (L ⋒ lib x Xa) ⨾ ⊤ = (L ⋒ lib x Xa) ⨾ (nil ⋒ ⊤) := by rw [conj_abort]
          _ ≤ (L ⨾ nil) ⋒ (lib x Xa ⨾ ⊤) := conj_seq_le _ _ _ _
          _ ≤ L ⋒ lib x (Xa ⨾ ⊤) := by
              rw [seq_nil]
              exact conj_mono le_rfl (LiberationJunction.lib_seq_top x _)
    _ ≤ lib x (τ Q ⨾ (L ⋒ lib x X)) :=
        lib_mono x (seq_mono_right _ (conj_mono le_rfl (lib_mono x hs.abort_le)))

/-- **The hiding theorem for a block that aborts where it says.** As `hideV_of_sim`, for a
concrete block split into what it does without aborting and the runs after which it aborts
(`hsplit`), each taking program steps of `gD` and environment steps leaving `y` alone (`hn`,
`ha`). The coupled runs then never abort on their own: beside them, the concrete block aborts
where it does, and the abstract block need abort only there (`hint`). -/
theorem hideV_of_split {x y : V} (hxy : x ≠ y) {I ic ia : Set α} {mc ma Xn Xa : C}
    {gD G : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia))
    (hsplit : AbortSplit (τ ic ⨾ (mc ⋒ demand (idv y))) Xn Xa)
    (hn : Xn ≤ τ ic ⨾ iter (atom gD (idv y))) (ha : Xa ≤ τ ic ⨾ iter (atom gD (idv y)))
    (hgDf : libR x gD = gD)
    (hsim : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary x ∧ (s, t) ∈ G)
    (hint : τ (I ∩ ic ∩ ia) ⨾ (iter (atom (relOn I ∩ gD ∩ G) (relOn I ∩ idv x ∩ idv y)) ⋒
        lib x (τ ic ⨾ (mc ⋒ demand (idv y)))) ≤ τ ia ⨾ (ma ⋒ demand (idv x))) :
    hideV C y ic mc ≤ lib y (hideV C x ia ma) := by
  set X : C := τ ic ⨾ (mc ⋒ demand (idv y))
  set Q0 := I ∩ ic ∩ ia
  set L : C := iter (atom (relOn I ∩ gD ∩ G) (relOn I ∩ idv x ∩ idv y))
  -- What the block does without aborting lifts to coupled runs that never abort.
  have hK : (τ ic ⨾ iter (atom gD (idv y)) : C) ≤ lib x (τ Q0 ⨾ L) := by
    have h := le_lib_coupledVS (C := C) hxy hI hinit (ia := ia) (G := G) hgDf (libR_empty x)
      (Set.empty_subset _) hsim
    rwa [iter_sup_abort_empty, coupledVS, Set.inter_empty, iter_sup_abort_empty] at h
  have hchaos : (τ ic ⨾ iter (atom gD (idv y)) : C) ≤ chaos := by
    refine (test_seq_le _ _).trans ?_
    rw [chaos_eq_iter]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  have hlift : X ≤ lib x (τ Q0 ⨾ (L ⋒ lib x X)) :=
    le_lib_of_split x hsplit (hn.trans hchaos) (ha.trans hchaos) (hn.trans hK) (ha.trans hK)
  calc hideV C y ic mc = lib y X := rfl
    _ ≤ lib y (lib x (τ Q0 ⨾ (L ⋒ lib x X))) := lib_mono y hlift
    _ ≤ lib y (lib x (τ ia ⨾ (ma ⋒ demand (idv x)))) := lib_mono y (lib_mono x hint)
    _ = lib y (hideV C x ia ma) := rfl

/-- **Coupled refinement of the programs gives the hiding theorem.** For a concrete program that
does not mention `x` (`hfree`, `hic`), split into steps of `gD` (`hsplit`, `hn`, `ha`) after
which `x` can again be chosen to couple (`hgD`), coupled refinement under `I` gives the
refinement of the blocks. The abstract program need abort only where the concrete one does. -/
theorem hideV_of_coupledRefV [Subsystems.{w} C α] [InfiniteSync C α] {x y : V} (hxy : x ≠ y)
    {I ic ia : Set α} {mc mn mab ma : C} {gD : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia)) (hic : libS x ic = ic)
    (hsplit : AbortSplit mc mn mab) (hn : mn ≤ guar gD) (ha : mab ≤ guar gD)
    (hfree : Free x mc) (hgDf : libR x gD = gD)
    (hgD : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary x)
    (h : CoupledRefV I mc ma) :
    hideV C y ic mc ≤ lib y (hideV C x ia ma) := by
  have hshape : ∀ m : C, m ≤ guar gD →
      τ ic ⨾ (m ⋒ demand (idv y)) ≤ τ ic ⨾ iter (atom gD (idv y)) := fun m hm => by
    refine seq_mono_right _ ((conj_mono hm le_rfl).trans (le_of_eq ?_))
    rw [guar_eq_iter, demand, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ,
      Set.univ_inter]
  have hsplit' : AbortSplit (τ ic ⨾ (mc ⋒ demand (idv y))) (τ ic ⨾ (mn ⋒ demand (idv y)))
      (τ ic ⨾ (mab ⋒ demand (idv y))) :=
    (hsplit.conj_iter_atom Set.univ (idv y)).test_seq ic
  refine hideV_of_split hxy hI hinit hsplit' (hshape mn hn) (hshape mab ha) hgDf (G := Set.univ)
    (fun s hs t' ht' => let ⟨t, htI, hv⟩ := hgD s hs t' ht'; ⟨t, htI, hv, trivial⟩) ?_
  -- The concrete block does not mention `x`, so liberating it leaves it as it is.
  set X : C := τ ic ⨾ (mc ⋒ demand (idv y))
  have hX : lib x X = X :=
    (free_test hic).seq (hfree.conj (free_iter (free_atom (libR_univ x) (libR_idv_of_ne hxy))))
  rw [hX]
  set Q0 := I ∩ ic ∩ ia
  set L : C := iter (atom (relOn I ∩ gD ∩ Set.univ) (relOn I ∩ idv x ∩ idv y))
  have hdem : (demand (idv y) : C) ≤ chaos := by
    rw [demand, chaos_eq_iter]
    exact iter_mono (atom_mono le_rfl (Set.subset_univ _))
  have hXmc : X ≤ mc :=
    (test_seq_le _ _).trans ((conj_mono le_rfl hdem).trans (conj_chaos _).le)
  have hL1 : τ Q0 ⨾ L ≤ demand (idv x) :=
    (test_seq_le _ _).trans (iter_mono (atom_mono (Set.subset_univ _) fun _ he => he.1.2))
  have hL2 : τ Q0 ⨾ (L ⋒ X) ≤ ma :=
    calc τ Q0 ⨾ (L ⋒ X) ≤ τ I ⨾ (iter (atom (relOn I) (relOn I)) ⋒ mc) :=
          seq_mono (test_mono fun s hs => hs.1.1)
            (conj_mono (iter_mono (atom_mono (fun _ he => he.1.1) (fun _ he => he.1.1))) hXmc)
      _ = (τ I ⨾ mc) ⋒ within I := by rw [within, ← Tests.test_seq_conj, conj_comm]
      _ ≤ ma := h
  calc τ Q0 ⨾ (L ⋒ X) = τ ia ⨾ ((τ Q0 ⨾ L) ⋒ (τ Q0 ⨾ (L ⋒ X))) := by
        rw [← Tests.test_seq_conj, ← conj_assoc, conj_idem, ← SeqAlgebra.seq_assoc, test_seq,
          inf_eq_right.mpr fun s hs => hs.2]
    _ ≤ τ ia ⨾ (demand (idv x) ⋒ ma) := seq_mono_right _ (conj_mono hL1 hL2)
    _ = τ ia ⨾ (ma ⋒ demand (idv x)) := by rw [conj_comm]

end RGAlgebra
