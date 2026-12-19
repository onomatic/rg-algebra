import RGAlgebra.LocalRefine
import RGAlgebra.ImmAbort
import RGAlgebra.ParSpan

/-!
# Local blocks that abort where they say

Route A's counterpart of `RGAlgebra.Presheaf.DataReifSplit`. A concrete block split into what it
does without aborting and the runs after which it aborts (`RGAlgebra.AbortSplit`) lifts, by the
junction law, to coupled runs that never abort on their own, its aborts carried along by weak
conjunction (`le_lib_of_split`). So the hiding theorem asks the abstract block to abort only
where the concrete one does (`hideV_of_split`), and assertions are refined by assertions.

**Coupled refinement over one state.** With both representations variables of one state, a
concrete program refines an abstract one under a coupling invariant `I` when every run of the
concrete program from `I` that stays in `I` is a run of the abstract one (`CoupledRefV`,
written `mc ≤ᵥ[I] ma`). It is
a congruence for `⨾` and iteration, since conjoining a state invariant splits over `⨾`
(`Subsystems`); for `∥` where `∥` is a span over two threads (`ParSpanLaws`), since the steps
staying in `I` split between the threads, each thread's environment being the outside one or
the other thread; and for `⊔`. It compares steps with steps and assertions with assertions. For
a concrete program that does not mention `x`, it gives the hiding theorem
(`hideV_of_coupledRefV`).

**Guarantees instead of splits.** Where a parallel composition aborts does not split thread by
thread, but a guarantee does (`Guarantees`, kept by `∥`). Beside coupled runs, weak conjunction
carries the concrete block's aborts along. Those at once are complemented (`ImmediateAborts`)
and, for a block that does not mention `x`, free of it with their complement disjoint from it
liberated (Frobenius for `⊓`, `lib_inf`), so they lift from coupled states (`le_lib_of_guar`).
So threads with assertions inside a local block are refined thread by thread
(`hideV_of_coupledRefV_guar`), as in the presheaf layer (`Implements.of_coupledRefS_guar`).

## Main results

* `le_lib_of_split` : a split command lifts, with its aborts.
* `hideV_of_split` : the hiding theorem for a split block, by a forward simulation.
* `CoupledRefV` : coupled refinement over one state, with `seq`, `iter`, `par`, `sup`, `atom`,
  `assert_le`, `test`, `assert`, `bot`.
* `hideV_of_coupledRefV` : coupled refinement of the programs gives the hiding theorem.
* `le_lib_of_guar`, `hideV_of_coupledRefV_guar` : the same for a block guaranteeing its steps.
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

@[inherit_doc] scoped notation:50 mc:51 " ≤ᵥ[" I "] " ma:51 => CoupledRefV I mc ma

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

theorem CoupledRefV.sup (h₁ : CoupledRefV I c₁ a₁) (h₂ : CoupledRefV I c₂ a₂) :
    CoupledRefV I (c₁ ⊔ c₂) (a₁ ⊔ a₂) := by
  unfold CoupledRefV at *
  rw [seq_sup_right, conj_sup_left]
  exact sup_le_sup h₁ h₂

/-- A test refines one that holds of every state of `I` where it does. -/
theorem CoupledRefV.test {p q : Set α} (h : ∀ s ∈ I, s ∈ p → s ∈ q) :
    CoupledRefV I (τ p : C) (τ q) :=
  .of_le (by
    rw [test_seq]
    exact test_mono fun s hs => h s hs.1 hs.2)

/-- An assertion holding throughout `I` refines doing nothing. -/
theorem CoupledRefV.assert {p : Set α} (h : ∀ s ∈ I, s ∈ p) :
    CoupledRefV I (RGAlgebra.assert p : C) nil :=
  .of_le (by
    have hI : (τ I : C) = τ I ⨾ τ p := by rw [test_seq, inf_eq_left.mpr fun s hs => h s hs]
    rw [hI, SeqAlgebra.seq_assoc, test_seq_assert, test_seq]
    exact test_le_nil _)

/-- Nothing refines nothing: what follows a loop that never exits. -/
theorem CoupledRefV.bot : CoupledRefV I (⊥ : C) ⊥ := by
  unfold CoupledRefV
  rw [test_seq_bot, conj_comm]
  refine (conj_bot_of_le_chaos ((within_le_iter I).trans ?_)).le
  rw [chaos_eq_iter (α := α)]
  exact iter_mono (RGAlgebra.atom_mono (Set.subset_univ _) (Set.subset_univ _))

/-- Coupled refinement is a congruence for `∥`, where `∥` is a span over two threads: the steps
staying in `I` split between the threads, each thread's environment being the outside one or
the other thread, whose steps stay in `I` too. -/
theorem CoupledRefV.par {D : Type*} [TwoThreadAlgebra D α] [ParSpan C α D] [ParSpanLaws C α D]
    (h₁ : CoupledRefV I c₁ a₁) (h₂ : CoupledRefV I c₂ a₂) :
    CoupledRefV I (c₁ ∥ c₂) (a₁ ∥ a₂) := by
  unfold CoupledRefV at *
  have hw : ∀ c : C, (τ I ⨾ c) ⋒ within I =
      τ I ⨾ (RGAlgebra.iter (RGAlgebra.atom (relOn I) (relOn I)) ⋒ c) := fun c => by
    rw [within, ← Tests.test_seq_conj, conj_comm]
  rw [hw] at h₁ h₂ ⊢
  have hs := ParSpan.iter_atom_conj_par_le (D := D) (relOn I) (relOn I) c₁ c₂
  rw [Set.union_self] at hs
  exact (seq_mono_right _ hs).trans ((Tests.test_seq_par _ _ _).le.trans (par_mono h₁ h₂))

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

omit [LiberationJunction C α V] in
/-- Coupled runs, from coupled starts and beside a concrete block, are runs of the abstract block
when the programs are related by coupled refinement. -/
theorem hint_of_coupledRefV {x y : V} {I ic ia : Set α} {mc ma : C} {gD : Set (α × α)}
    (h : CoupledRefV I mc ma) :
    τ (I ∩ ic ∩ ia) ⨾ (iter (atom (relOn I ∩ gD ∩ Set.univ) (relOn I ∩ idv x ∩ idv y)) ⋒
      (τ ic ⨾ (mc ⋒ demand (idv y)))) ≤ τ ia ⨾ (ma ⋒ demand (idv x)) := by
  set X : C := τ ic ⨾ (mc ⋒ demand (idv y))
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
  have hX : lib x (τ ic ⨾ (mc ⋒ demand (idv y)) : C) = τ ic ⨾ (mc ⋒ demand (idv y)) :=
    (free_test hic).seq (hfree.conj (free_iter (free_atom (libR_univ x) (libR_idv_of_ne hxy))))
  rw [hX]
  exact hint_of_coupledRefV h

/-- A refinement into a block liberated by `y` is one into the block, when it does not mention
`y`. -/
theorem le_of_le_lib_of_free {y : V} {a b : C} (h : a ≤ lib y b) (hb : Free y b) : a ≤ b :=
  h.trans hb.le

/-! ### Guarantees instead of splits -/

/-- **A command lifts, with its aborts, beside runs it guarantees.** Route A's `le_push_of_guar`:
if `X`, from `P` and free of `x`, takes only steps of `S` before it aborts, and `S` lifts to runs
of `L` from `Q` with `x` liberated, then `X` lifts to runs of `L` from `Q` beside `X` itself.
Weak conjunction carries the aborts along. Those at once are complemented (`ImmediateAborts`)
and free of `x` with `X`, so their complement, liberated, stays disjoint from them (`lib_inf`):
they lift from `Q` too. -/
theorem le_lib_of_guar [ImmediateAborts C] (x : V) {P Q : Set α} {Y S L : C}
    (hP : P ⊆ libS x Q) (hL : L ≤ chaos) (hfree : lib x (τ P ⨾ Y) = τ P ⨾ Y)
    (hX : τ P ⨾ Y ≤ S ⋒ (τ P ⨾ Y)) (hS : S ≤ lib x (τ Q ⨾ L)) :
    τ P ⨾ Y ≤ lib x (τ Q ⨾ (L ⋒ (τ P ⨾ Y))) := by
  have hbb : (⊥ : C) ⋒ ⊥ = ⊥ := conj_bot_of_le_chaos bot_le
  -- The immediate aborts, from `P`, and free of `x`.
  have hZP : (τ P ⨾ Y) ⋒ ⊥ ≤ τ P ⨾ ⊤ := by
    rw [conj_comm, conj_test_seq hbb]
    exact seq_mono_right _ le_top
  have hZf : lib x ((τ P ⨾ Y) ⋒ ⊥) = (τ P ⨾ Y) ⋒ ⊥ :=
    calc lib x ((τ P ⨾ Y) ⋒ ⊥) = lib x (⊥ ⋒ lib x (τ P ⨾ Y)) := by rw [hfree, conj_comm]
      _ = lib x ⊥ ⋒ lib x (τ P ⨾ Y) := lib_conj x _ _
      _ = (τ P ⨾ Y) ⋒ ⊥ := by rw [lib_bot, hfree, conj_comm]
  obtain ⟨Z', hZ'⟩ := isComplemented_conj_bot (τ P ⨾ Y)
  -- So they lift from `Q`.
  have hZQ : (τ P ⨾ Y) ⋒ ⊥ ≤ lib x (τ Q ⨾ ((τ P ⨾ Y) ⋒ ⊥)) := by
    have hT : (τ P ⨾ ⊤ : C) ≤ lib x (τ Q ⨾ ((τ P ⨾ Y) ⋒ ⊥)) ⊔ lib x (τ Q ⨾ Z') :=
      calc (τ P ⨾ ⊤ : C) ≤ lib x (τ Q) ⨾ ⊤ := seq_mono_left (by rw [lib_test]; exact test_mono hP) _
        _ ≤ lib x (τ Q ⨾ ⊤) := LiberationJunction.lib_seq_top x _
        _ = _ := by rw [← hZ'.sup_eq_top, seq_sup_right, lib_sup]
    have hdis : (τ P ⨾ Y) ⋒ ⊥ ⊓ lib x (τ Q ⨾ Z') = ⊥ := by
      refine le_bot_iff.mp ((inf_le_inf_left _ (lib_mono x (test_seq_le _ _))).trans (le_of_eq ?_))
      calc (τ P ⨾ Y) ⋒ ⊥ ⊓ lib x Z' = lib x Z' ⊓ lib x ((τ P ⨾ Y) ⋒ ⊥) := by rw [hZf, inf_comm]
        _ = lib x (Z' ⊓ lib x ((τ P ⨾ Y) ⋒ ⊥)) := (lib_inf x _ _).symm
        _ = ⊥ := by rw [hZf, inf_comm, hZ'.inf_eq_bot, lib_bot]
    calc (τ P ⨾ Y) ⋒ ⊥
        ≤ (τ P ⨾ Y) ⋒ ⊥ ⊓ (lib x (τ Q ⨾ ((τ P ⨾ Y) ⋒ ⊥)) ⊔ lib x (τ Q ⨾ Z')) :=
          le_inf le_rfl (hZP.trans hT)
      _ = (τ P ⨾ Y) ⋒ ⊥ ⊓ lib x (τ Q ⨾ ((τ P ⨾ Y) ⋒ ⊥)) ⊔
          (τ P ⨾ Y) ⋒ ⊥ ⊓ lib x (τ Q ⨾ Z') := inf_sup_left _ _ _
      _ ≤ lib x (τ Q ⨾ ((τ P ⨾ Y) ⋒ ⊥)) := by
          rw [hdis, sup_bot_eq]
          exact inf_le_right
  -- They are beside the lifted runs.
  have hZL : (τ P ⨾ Y) ⋒ ⊥ ≤ L ⋒ (τ P ⨾ Y) :=
    calc (τ P ⨾ Y) ⋒ ⊥ = (τ P ⨾ Y) ⋒ (L ⋒ ⊥) := by rw [conj_bot_of_le_chaos hL]
      _ = L ⋒ ((τ P ⨾ Y) ⋒ ⊥) := by ac_rfl
      _ ≤ L ⋒ (τ P ⨾ Y) :=
          conj_mono le_rfl ((conj_mono le_rfl bot_le).trans (conj_chaos _).le)
  -- Beside the lifted runs, `X` from outside `Q` keeps only its immediate aborts.
  have hsplit : (τ Q ⨾ L) ⋒ (τ P ⨾ Y) ≤
      τ Q ⨾ (L ⋒ (τ P ⨾ Y)) ⊔ τ Qᶜ ⨾ ((τ Q ⨾ L) ⋒ (τ P ⨾ Y)) := by
    conv_lhs => rw [← nil_seq ((τ Q ⨾ L) ⋒ (τ P ⨾ Y)), ← test_top (C := C),
      ← sup_compl_eq_top (x := Q), test_sup, seq_sup_left]
    refine sup_le_sup (le_of_eq ?_) le_rfl
    rw [Tests.test_seq_conj, ← SeqAlgebra.seq_assoc, test_seq, inf_idem, ← Tests.test_seq_conj]
  have hout : τ Qᶜ ⨾ ((τ Q ⨾ L) ⋒ (τ P ⨾ Y)) ≤ (τ P ⨾ Y) ⋒ ⊥ := by
    rw [Tests.test_seq_conj, ← SeqAlgebra.seq_assoc, test_seq, compl_inf_eq_bot, test_bot,
      magic_seq, conj_comm]
    exact conj_mono (test_seq_le _ _) le_rfl
  calc τ P ⨾ Y ≤ S ⋒ (τ P ⨾ Y) := hX
    _ ≤ lib x (τ Q ⨾ L) ⋒ lib x (τ P ⨾ Y) := conj_mono hS hfree.ge
    _ = lib x ((τ Q ⨾ L) ⋒ lib x (τ P ⨾ Y)) := (lib_conj x _ _).symm
    _ = lib x ((τ Q ⨾ L) ⋒ (τ P ⨾ Y)) := by rw [hfree]
    _ ≤ lib x (τ Q ⨾ (L ⋒ (τ P ⨾ Y))) ⊔ lib x ((τ P ⨾ Y) ⋒ ⊥) := by
        rw [← lib_sup]
        exact lib_mono x (hsplit.trans (sup_le_sup le_rfl hout))
    _ ≤ lib x (τ Q ⨾ (L ⋒ (τ P ⨾ Y))) :=
        sup_le le_rfl (by
          rw [hZf]
          exact hZQ.trans (lib_mono x (seq_mono_right _ hZL)))

/-- **Coupled refinement of programs guaranteeing their steps gives the hiding theorem.** As
`hideV_of_coupledRefV`, for a concrete program whose steps before it aborts are in `gD`
(`Guarantees`), which `∥` keeps, so threads with assertions inside the block are covered;
immediate aborts are complemented (`ImmediateAborts`). -/
theorem hideV_of_coupledRefV_guar [ImmediateAborts C] [InfiniteSync C α] {x y : V} (hxy : x ≠ y)
    {I ic ia : Set α} {mc ma : C} {gD : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia)) (hic : libS x ic = ic)
    (hg : Guarantees gD mc) (hfree : Free x mc) (hgDf : libR x gD = gD)
    (hgD : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary x)
    (h : CoupledRefV I mc ma) :
    hideV C y ic mc ≤ lib y (hideV C x ia ma) := by
  have hX : lib x (τ ic ⨾ (mc ⋒ demand (idv y))) = τ ic ⨾ (mc ⋒ demand (idv y)) :=
    (free_test hic).seq (hfree.conj (free_iter (free_atom (libR_univ x) (libR_idv_of_ne hxy))))
  -- The block takes steps of `gD` before it aborts.
  have hXS : τ ic ⨾ (mc ⋒ demand (idv y)) ≤
      (τ ic ⨾ iter (atom gD (idv y))) ⋒ (τ ic ⨾ (mc ⋒ demand (idv y))) := by
    rw [← Tests.test_seq_conj]
    refine seq_mono_right _ ?_
    have he : (guar gD : C) ⋒ demand (idv y) = iter (atom gD (idv y)) := by
      rw [guar_eq_iter, demand, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ,
        Set.univ_inter]
    calc mc ⋒ demand (idv y) ≤ (guar gD ⋒ mc) ⋒ demand (idv y) := conj_mono hg le_rfl
      _ = (guar gD ⋒ demand (idv y)) ⋒ (mc ⋒ demand (idv y)) := by
          rw [← conj_idem (demand (idv y) : C)]
          ac_rfl
      _ = _ := by rw [he]
  -- Its steps lift to coupled runs, by the junction law.
  have hK : (τ ic ⨾ iter (atom gD (idv y)) : C) ≤ lib x (τ (I ∩ ic ∩ ia) ⨾
      iter (atom (relOn I ∩ gD ∩ Set.univ) (relOn I ∩ idv x ∩ idv y))) := by
    have h := le_lib_coupledVS (C := C) hxy hI hinit (ia := ia) (G := Set.univ) hgDf
      (libR_empty x) (Set.empty_subset _)
      (fun s hs t' ht' => let ⟨t, htI, hv⟩ := hgD s hs t' ht'; ⟨t, htI, hv, trivial⟩)
    rwa [iter_sup_abort_empty, coupledVS, Set.inter_empty, iter_sup_abort_empty] at h
  have hL : (iter (atom (relOn I ∩ gD ∩ Set.univ) (relOn I ∩ idv x ∩ idv y)) : C) ≤ chaos := by
    rw [chaos_eq_iter (α := α)]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  calc hideV C y ic mc = lib y (τ ic ⨾ (mc ⋒ demand (idv y))) := rfl
    _ ≤ lib y (lib x (τ (I ∩ ic ∩ ia) ⨾
        (iter (atom (relOn I ∩ gD ∩ Set.univ) (relOn I ∩ idv x ∩ idv y)) ⋒
          (τ ic ⨾ (mc ⋒ demand (idv y)))))) :=
        lib_mono y (le_lib_of_guar x hinit hL hX hXS hK)
    _ ≤ lib y (lib x (τ ia ⨾ (ma ⋒ demand (idv x)))) :=
        lib_mono y (lib_mono x (hint_of_coupledRefV h))
    _ = lib y (hideV C x ia ma) := rfl

end RGAlgebra
