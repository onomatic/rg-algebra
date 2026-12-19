import RGAlgebra.LibFree
import RGAlgebra.Stepped

/-!
# Data refinement with local variables

Meinicke, Hayes and Jones's data reification (*Data reification in a concurrent rely-guarantee
algebra*, Theorem 1; `CouplingInvariants.dataref` in the Isabelle development, where it is
`sorry`), over one state and proved from the laws of liberation with the junction law.

The abstract representation is a variable `x` of the state, the concrete one a variable `y`.
A data structure started in `init` and running `c`, with `y` hidden, is

    hide y ∈ init, c = 𝔼 y (τ init ⨾ (c ⋒ demand id(y)))

inside it the environment leaves `y` alone, and outside `y` is liberated (`hideV`). It is a
local variable block without its guarantee (`localV_eq_hideV`).

**The hiding theorem** (`hideV_of_coupling`). Suppose a coupling invariant `I` that depends only
on `x` and `y` (`hI`), reachable from each concrete start by choosing `x` (`hinit`); the concrete
block takes program steps of `gD`, free of `x`, after which `x` can again be chosen to couple
(`hshape`, `hgD`); and, run alongside coupled runs, the concrete block with `x` liberated is
the abstract block (`hint`, their (69)). Then the concrete block, `y` hidden, refines the
abstract block with both `x` and `y` hidden. If the abstract block does not mention `y`, that
is the abstract block itself (`hideV_le_of_coupling`).

The proof is the presheaf layer's (`RGAlgebra.Implements.of_coupling`) with liberation in place
of pushing forward:

1. the concrete block lifts to coupled runs, by the junction law;
2. it is within the coupled runs beside itself, by modularity of `⋒` (65);
3. hiding `y` after `x` is hiding both, by commutation (21).

**Local variable blocks.** With frames saying that the concrete block keeps `x` and the abstract
block keeps `y`, the concrete local block refines the abstract one (`localV_of_coupling`):

    (local y . c) ⋒ guar id(x) ≤ (local x . a) ⋒ guar id(y)

**Aborting blocks, simulation and rely-guarantee.** Blocks that abort after an environment step
lift by the junction law for such runs (`lib_seq_iter_abort_le`), so the hiding theorem holds
for them, asking only of the coupled runs a forward simulation chooses (`hideV_of_sim`). For a
concrete block meeting a rely-guarantee specification that does not mention `x`, liberating `x`
leaves the specification as it is (`RGAlgebra.free_rgt`), and every obligation is a fact about
relations (`hideV_of_rgt`, `hideV_le_of_rgt`).

## Main results

* `hideV_of_coupling`, `hideV_le_of_coupling` : the hiding theorem.
* `lib_seq_iter_abort_le` : the junction law for runs that may abort.
* `hideV_of_sim` : the hiding theorem by a forward simulation, for blocks that may abort.
* `hideV_of_rgt`, `hideV_le_of_rgt` : the rely-guarantee rule.
* `localV_of_coupling` : the same for local variable blocks, with frames.
-/

universe u v

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Liberation

variable {C : Type*} {α : Type u} {V : Type v} [RelyGuaranteeAlgebra C] [Tests C (Set α)]
  [SyncSteps C α] [Vars α V]

section Independent

variable {x y : V}

/-- Setting one variable leaves an independent one as it was. -/
theorem get_set_of_ne (hxy : x ≠ y) (s : α) (v : Vars.Val (α := α) x) :
    (Vars.lens y).get ((Vars.lens x).set s v) = (Vars.lens y).get s := by
  conv_lhs => rw [← (Vars.lens y).set_get s, Vars.set_comm hxy]
  exact (Vars.lens y).get_set _ _

theorem get_of_vary (hxy : x ≠ y) {s t : α} (h : (s, t) ∈ vary x) :
    (Vars.lens y).get t = (Vars.lens y).get s := by
  obtain ⟨a, rfl⟩ := mem_vary.mp h
  exact get_set_of_ne hxy s a

/-- Leaving `y` unchanged is free of an independent `x`. -/
theorem libR_idv_of_ne (hxy : x ≠ y) : libR x (idv y : Set (α × α)) = idv y := by
  refine Set.Subset.antisymm ?_ (subset_libR x _)
  rintro e ⟨a, b, hea, hab, hbe⟩
  change (Vars.lens y).get e.2 = (Vars.lens y).get e.1
  rw [get_of_vary hxy hbe, show (Vars.lens y).get b = (Vars.lens y).get a from hab,
    get_of_vary hxy hea]

end Independent

variable [LiberationJunction C α V]

variable (C) in
/-- A data structure started in `init` and running `c`, with `y` hidden: inside, the environment
leaves `y` alone; outside, `y` is liberated. -/
def hideV (y : V) (init : Set α) (c : C) : C := lib y (τ init ⨾ (c ⋒ demand (idv y)))

@[inherit_doc hideV] scoped syntax:51 "hide " term:max " ∈ " term:max ", " term:51 : term

macro_rules | `(hide $y ∈ $init, $c) => `(hideV _ $y $init $c)

@[scoped app_unexpander hideV] meta def unexpandHideV : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $y $init $c) => `(hide $y ∈ $init, $c)
  | _ => throw ()

@[gcongr] theorem hideV_mono (y : V) (init : Set α) {c d : C} (h : c ≤ d) :
    hideV C y init c ≤ hideV C y init d :=
  lib_mono y (seq_mono_right _ (conj_mono h le_rfl))

/-- A local variable block is a data structure started anywhere, under the block's guarantee. -/
theorem localV_eq_hideV (y : V) (c : C) :
    localV C y c = hideV C y Set.univ c ⋒ guar (idv y) := by
  rw [localV, hideV, show (τ Set.univ : C) = nil from test_top, nil_seq, conj_comm c]

/-- **The junction law for runs that may abort after an environment step**, from the junction
laws for steps: the steps lift from `Q` into `Q` as before, and the aborting step lifts from `Q`
to anywhere. -/
theorem lib_seq_iter_abort_le (x : V) (c : C) (Q : Set α) {g r b g' r' b' : Set (α × α)}
    (hgf : libR x g = g) (hrf : libR x r = r) (hbf : libR x b = b) (hg' : g' ⊆ g)
    (hr' : r' ⊆ r)
    (hg : ∀ s ∈ Q, ∀ t', (s, t') ∈ g → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (s, t') ∈ r → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ r')
    (hb : ∀ s ∈ Q, ∀ t', (s, t') ∈ b → ∃ t, (t', t) ∈ vary x ∧ (s, t) ∈ b') :
    lib x (c ⨾ τ Q) ⨾ iter (atom g r ⊔ ε b ⨾ ⊤) ≤
      lib x (c ⨾ τ Q ⨾ iter (atom g' r' ⊔ ε b' ⨾ ⊤)) := by
  -- The lifted steps that land in `Q`.
  set gQ : Set (α × α) := {e | e ∈ g' ∧ e.2 ∈ Q}
  set rQ : Set (α × α) := {e | e ∈ r' ∧ e.2 ∈ Q}
  set D : C := c ⨾ τ Q
  set T : C := iter (atom g' r' ⊔ ε b' ⨾ ⊤)
  set J : C := D ⨾ iter (atom gQ rQ)
  have hQ : ∀ u u' : Set (α × α),
      (∀ s ∈ Q, ∀ t', (s, t') ∈ u → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ u') →
      ∀ s ∈ Q, ∀ t', (s, t') ∈ u → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ {e | e ∈ u' ∧ e.2 ∈ Q} :=
    fun _ _ hu s hs t' ht => by
      obtain ⟨t, htQ, hv, ht'⟩ := hu s hs t' ht
      exact ⟨t, htQ, hv, ht', htQ⟩
  have hlift : lib x D ⨾ iter (atom g r) ≤ lib x J :=
    (LiberationJunction.lib_seq_iter x c Q (g' := gQ) (r' := rQ) hgf hrf (fun _ he => hg' he.1)
      (fun _ he => hr' he.1)
      (hQ g g' hg) (hQ r r' hr)).ge
  -- The lift of the steps ends in `Q`.
  have hJ : J ≤ J ⨾ τ Q := by
    have ht : HTriple Q (iter (atom gQ rQ) : C) Q :=
      HTriple.iter (htriple_atom fun e he _ => by rcases he with he | he <;> exact he.2)
    have hD : D = D ⨾ τ Q := by
      change c ⨾ τ Q = c ⨾ τ Q ⨾ τ Q
      rw [SeqAlgebra.seq_assoc, test_seq, inf_idem]
    calc J = D ⨾ τ Q ⨾ iter (atom gQ rQ) := by rw [← hD]
      _ = D ⨾ (τ Q ⨾ iter (atom gQ rQ)) := SeqAlgebra.seq_assoc _ _ _
      _ ≤ D ⨾ (iter (atom gQ rQ) ⨾ τ Q) := seq_mono_right _ ht
      _ = J ⨾ τ Q := (SeqAlgebra.seq_assoc _ _ _).symm
  -- The aborting step lifts by the junction law for one step.
  have hstep : lib x J ⨾ ε b ≤ lib x (J ⨾ τ Q ⨾ ε b') := by
    have e := LiberationJunction.lib_seq_atom_le (C := C) x J Q (g := ∅) (g' := ∅)
      (libR_empty x) hbf (fun _ _ _ h => absurd h (Set.notMem_empty _)) hb
    rw [atom_empty, atom_empty] at e
    exact (seq_mono_left (lib_mono x hJ) _).trans e
  have hT₁ : J ≤ D ⨾ T :=
    seq_mono_right _ (iter_mono (le_sup_of_le_left (atom_mono (fun _ he => he.1)
      (fun _ he => he.1))))
  have hT₂ : J ⨾ τ Q ⨾ ε b' ⨾ ⊤ ≤ D ⨾ T := by
    have hab : (ε b' ⨾ ⊤ : C) ≤ T :=
      (le_sup_right : _ ≤ atom g' r' ⊔ ε b' ⨾ ⊤).trans (le_iter_self _)
    calc J ⨾ τ Q ⨾ ε b' ⨾ ⊤ = D ⨾ (iter (atom gQ rQ) ⨾ (τ Q ⨾ (ε b' ⨾ ⊤))) := by
          simp only [J, SeqAlgebra.seq_assoc]
      _ ≤ D ⨾ (T ⨾ T) := by
          refine seq_mono_right _ (seq_mono ?_ ((test_seq_le _ _).trans hab))
          exact iter_mono (le_sup_of_le_left (atom_mono (fun _ he => he.1) (fun _ he => he.1)))
      _ = D ⨾ T := by rw [iter_seq_iter]
  calc lib x D ⨾ iter (atom g r ⊔ ε b ⨾ ⊤)
      ≤ lib x D ⨾ (iter (atom g r) ⨾ (nil ⊔ ε b ⨾ ⊤)) :=
        seq_mono_right _ (iter_sup_abort_le _ _)
    _ = lib x D ⨾ iter (atom g r) ⊔ lib x D ⨾ iter (atom g r) ⨾ ε b ⨾ ⊤ := by
        rw [← SeqAlgebra.seq_assoc, seq_sup_right, seq_nil, ← SeqAlgebra.seq_assoc]
    _ ≤ lib x (D ⨾ T) := by
        refine sup_le (hlift.trans (lib_mono x hT₁)) ?_
        calc lib x D ⨾ iter (atom g r) ⨾ ε b ⨾ ⊤ ≤ lib x J ⨾ ε b ⨾ ⊤ :=
              seq_mono_left (seq_mono_left hlift _) _
          _ ≤ lib x (J ⨾ τ Q ⨾ ε b') ⨾ ⊤ := seq_mono_left hstep _
          _ ≤ lib x (J ⨾ τ Q ⨾ ε b' ⨾ ⊤) := LiberationJunction.lib_seq_top x _
          _ ≤ lib x (D ⨾ T) := lib_mono x hT₂

/-- Coupled runs chosen by a simulation, which may abort: from `Q0`, staying in `I`, program
steps of `gD` that are steps of `G`, environment steps leaving both representations alone, and
after such a step that is one of `B`, anything. -/
def coupledVS (x y : V) (I Q0 : Set α) (gD G B : Set (α × α)) : C :=
  τ Q0 ⨾ iter (atom (relOn I ∩ gD ∩ G) (relOn I ∩ idv x ∩ idv y) ⊔
    ε (relOn I ∩ idv x ∩ idv y ∩ B) ⨾ ⊤)

/-- **Lifting a block to coupled runs**, by the junction law: from coupled starts, the concrete
block's program steps of `gD`, matched by choosing `x`, its environment steps leaving `y` alone,
and its aborts after such a step of `B`. -/
theorem le_lib_coupledVS {x y : V} (hxy : x ≠ y) {I ic ia : Set α} {gD G B : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia))
    (hgDf : libR x gD = gD) (hBf : libR x B = B) (hB : B ⊆ idv y)
    (hsim : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary x ∧ (s, t) ∈ G) :
    (τ ic ⨾ iter (atom gD (idv y) ⊔ ε B ⨾ ⊤) : C) ≤
      lib x (coupledVS x y I (I ∩ ic ∩ ia) gD G B) := by
  set Q0 := I ∩ ic ∩ ia
  -- An environment step from a coupled state that leaves `y` alone lifts, keeping `x`.
  have henv : ∀ s ∈ I, ∀ t', (s, t') ∈ idv y → ∃ t ∈ I, (t', t) ∈ vary x ∧
      (s, t) ∈ relOn I ∩ idv x ∩ idv y := fun s hs t' ht' => by
    set t := (Vars.lens x).set t' ((Vars.lens x).get s)
    have htx : (s, t) ∈ idv x := set_get_mem_idv x s t'
    have hty : (s, t) ∈ idv y := by
      change (Vars.lens y).get t = (Vars.lens y).get s
      rw [get_set_of_ne hxy]
      exact ht'
    exact ⟨t, hI s hs t htx hty, vary_set_get x s t', ⟨⟨hs, hI s hs t htx hty⟩, htx⟩, hty⟩
  have hj := lib_seq_iter_abort_le (C := C) x (τ Q0) I (g := gD) (r := idv y) (b := B)
    (g' := relOn I ∩ gD ∩ G) (r' := relOn I ∩ idv x ∩ idv y)
    (b' := relOn I ∩ idv x ∩ idv y ∩ B) hgDf (libR_idv_of_ne hxy) hBf
    (fun _ he => he.1.2) (fun _ he => he.2)
    (fun s hs t' ht' => by
      obtain ⟨t, htI, hvt, hG⟩ := hsim s hs t' ht'
      refine ⟨t, htI, hvt, ⟨⟨hs, htI⟩, ?_⟩, hG⟩
      rw [← hgDf]
      exact ⟨s, t', vary_refl x s, ht', hvt⟩)
    henv
    (fun s hs t' ht' => by
      obtain ⟨t, -, hvt, hst⟩ := henv s hs t' (hB ht')
      refine ⟨t, hvt, hst, ?_⟩
      rw [← hBf]
      exact ⟨s, t', vary_refl x s, ht', hvt⟩)
  have hQ : (τ Q0 ⨾ τ I : C) = τ Q0 := by
    rw [test_seq, inf_eq_left.mpr fun s hs => hs.1.1]
  rw [hQ, lib_test] at hj
  exact (seq_mono_left (test_mono hinit) _).trans hj

/-- **The hiding theorem, by a forward simulation, for blocks that may abort.** As
`hideV_of_coupling`, but the concrete block may abort after an environment step of `B`, which
leaves `y` alone and does not depend on `x` (`hB`, `hBf`); and each concrete program step from a
coupled state is matched, by choosing `x`, by a step of `G` to a coupled state (`hsim`), so only
the coupled runs the simulation chooses need be abstract runs (`hint`). -/
theorem hideV_of_sim {x y : V} (hxy : x ≠ y) {I ic ia : Set α} {mc ma : C}
    {gD G B : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia))
    (hshape : τ ic ⨾ (mc ⋒ demand (idv y)) ≤ iter (atom gD (idv y) ⊔ ε B ⨾ ⊤))
    (hgDf : libR x gD = gD) (hBf : libR x B = B) (hB : B ⊆ idv y)
    (hsim : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary x ∧ (s, t) ∈ G)
    (hint : coupledVS x y I (I ∩ ic ∩ ia) gD G B ⋒ lib x (τ ic ⨾ (mc ⋒ demand (idv y))) ≤
      τ ia ⨾ (ma ⋒ demand (idv x))) :
    hideV C y ic mc ≤ lib y (hideV C x ia ma) := by
  set X : C := τ ic ⨾ (mc ⋒ demand (idv y))
  set Q0 := I ∩ ic ∩ ia
  set K : C := coupledVS x y I Q0 gD G B
  -- 1. The concrete block lifts to coupled runs, by the junction law.
  have hlift : X ≤ lib x K :=
    calc X = τ ic ⨾ X := by rw [← SeqAlgebra.seq_assoc, test_seq, inf_idem]
      _ ≤ τ ic ⨾ iter (atom gD (idv y) ⊔ ε B ⨾ ⊤) := seq_mono_right _ hshape
      _ ≤ lib x K := le_lib_coupledVS hxy hI hinit hgDf hBf hB hsim
  -- 2. Beside itself, it is within the coupled runs: modularity of `⋒`.
  have hfrob : X ≤ lib x (K ⋒ lib x X) := by
    rw [lib_conj]
    calc X = X ⋒ X := (conj_idem X).symm
      _ ≤ lib x K ⋒ lib x X := conj_mono hlift (le_lib x X)
  -- 3. Hiding `y` after `x` is hiding both.
  calc hideV C y ic mc = lib y X := rfl
    _ ≤ lib y (lib x (K ⋒ lib x X)) := lib_mono y hfrob
    _ ≤ lib y (lib x (τ ia ⨾ (ma ⋒ demand (idv x)))) := lib_mono y (lib_mono x hint)
    _ = lib y (hideV C x ia ma) := rfl

/-- Coupled runs: from `Q0`, staying in `I`, program steps of `gD`, environment steps leaving
both representations alone. -/
def coupledV (x y : V) (I Q0 : Set α) (gD : Set (α × α)) : C :=
  τ Q0 ⨾ iter (atom (relOn I ∩ gD) (relOn I ∩ idv x ∩ idv y))

omit [LiberationJunction C α V] in
theorem coupledVS_univ_empty (x y : V) (I Q0 : Set α) (gD : Set (α × α)) :
    (coupledVS x y I Q0 gD Set.univ ∅ : C) = coupledV x y I Q0 gD := by
  rw [coupledVS, coupledV, Set.inter_univ, Set.inter_empty, iter_sup_abort_empty]

/-- **The hiding theorem**, Meinicke, Hayes and Jones's Theorem 1, with `hint` their (69):
the concrete block, `y` hidden, refines the abstract block with both representations hidden. -/
theorem hideV_of_coupling {x y : V} (hxy : x ≠ y) {I ic ia : Set α} {mc ma : C}
    {gD : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia))
    (hshape : τ ic ⨾ (mc ⋒ demand (idv y)) ≤ iter (atom gD (idv y)))
    (hgDf : libR x gD = gD)
    (hgD : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary x)
    (hint : coupledV x y I (I ∩ ic ∩ ia) gD ⋒ lib x (τ ic ⨾ (mc ⋒ demand (idv y))) ≤
      τ ia ⨾ (ma ⋒ demand (idv x))) :
    hideV C y ic mc ≤ lib y (hideV C x ia ma) :=
  hideV_of_sim hxy hI hinit (by rwa [iter_sup_abort_empty]) hgDf (libR_empty x)
    (Set.empty_subset _)
    (fun s hs t' ht' => let ⟨t, htI, hvt⟩ := hgD s hs t' ht'; ⟨t, htI, hvt, Set.mem_univ _⟩)
    (by rwa [coupledVS_univ_empty])

/-- The hiding theorem, when the abstract block does not mention the concrete representation. -/
theorem hideV_le_of_coupling {x y : V} (hxy : x ≠ y) {I ic ia : Set α} {mc ma : C}
    {gD : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia))
    (hshape : τ ic ⨾ (mc ⋒ demand (idv y)) ≤ iter (atom gD (idv y)))
    (hgDf : libR x gD = gD)
    (hgD : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary x)
    (hint : coupledV x y I (I ∩ ic ∩ ia) gD ⋒ lib x (τ ic ⨾ (mc ⋒ demand (idv y))) ≤
      τ ia ⨾ (ma ⋒ demand (idv x)))
    (hfree : Free y (hideV C x ia ma)) :
    hideV C y ic mc ≤ hideV C x ia ma :=
  (hideV_of_coupling hxy hI hinit hshape hgDf hgD hint).trans hfree.le

/-- **Data refinement of a rely-guarantee specification, with local variables.** The concrete
block, `y` hidden, meets a specification that does not mention `x` (`hmc`, `hrc`, `hgc`,
`hqc`). Suppose a coupling invariant `I` that depends only on `x` and `y` (`hI`), reachable
from each concrete start by choosing `x` (`hinit`), and:

* `hr` : where the abstract rely allows an environment step leaving both representations alone
  from a coupled state, so does the concrete rely;
* `hsim` : from a coupled state, each step of the concrete guarantee is matched, by choosing
  `x`, by a step of the abstract guarantee to a coupled state;
* `hq` : from a coupled start to a coupled state, related by the concrete postcondition and
  reached by steps leaving both representations alone and abstract guarantee steps, the
  abstract postcondition holds.

Then the concrete block refines the abstract specification's block, `x` and `y` hidden. Every
obligation is a fact about relations. -/
theorem hideV_of_rgt [InfiniteSync C α] {x y : V} (hxy : x ≠ y) {I ic ia : Set α} {mc : C}
    {rc gc qc ra ga qa : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia))
    (hmc : mc ≤ rgt rc gc qc) (hrc : libR x rc = rc) (hgc : libR x gc = gc)
    (hqc : libR x qc = qc)
    (hr : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → (s, t) ∈ ra → (s, t) ∈ rc)
    (hsim : ∀ s ∈ I, ∀ t', (s, t') ∈ gc → ∃ t ∈ I, (t', t) ∈ vary x ∧ (s, t) ∈ ga)
    (hq : ∀ s t, s ∈ I → s ∈ ic → s ∈ ia → t ∈ I → (s, t) ∈ qc →
      (s, t) ∈ relRTC (idv x ∩ idv y ∪ ga) → (s, t) ∈ qa) :
    hideV C y ic mc ≤ lib y (hideV C x ia (rgt ra ga qa)) := by
  set Q0 := I ∩ ic ∩ ia
  set E : Set (α × α) := relOn I ∩ idv x ∩ idv y
  set D : Set (α × α) := relOn I ∩ gc ∩ ga
  set B : Set (α × α) := idv y ∩ rcᶜ
  set B' : Set (α × α) := E ∩ B
  set I' : C := iter (atom D E ⊔ ε B' ⨾ ⊤)
  set X : C := τ ic ⨾ (mc ⋒ demand (idv y))
  have hrgtS : ∀ r g q : Set (α × α), (rgt r g q : C) = rgSpec r g ⋒ tspec q := fun r g q => by
    rw [rgt, conj_comm (guar g), rely_conj_guar_eq]
  have hrgt : ∀ r g q : Set (α × α), (rgt r g q : C) ≤ rgSpec r g := fun r g q => by
    rw [hrgtS]
    exact (conj_mono le_rfl ((tspec_le_pspec _).trans (pspec_le_chaos _))).trans
      (conj_chaos _).le
  have hdem : (demand (idv y) : C) ≤ chaos := by
    rw [demand, chaos_eq_iter]
    exact iter_mono (atom_mono le_rfl (Set.subset_univ _))
  have hXr : X ≤ rgt rc gc qc :=
    calc X ≤ mc ⋒ demand (idv y) := test_seq_le _ _
      _ ≤ mc ⋒ chaos := conj_mono le_rfl hdem
      _ ≤ rgt rc gc qc := by rw [conj_chaos]; exact hmc
  -- The concrete block takes steps of its guarantee, and aborts only after an environment step
  -- leaving `y` alone that its rely does not allow.
  have hshape : X ≤ iter (atom gc (idv y) ⊔ ε B ⨾ ⊤) :=
    calc X ≤ mc ⋒ demand (idv y) := test_seq_le _ _
      _ ≤ rgSpec rc gc ⋒ iter (atom Set.univ (idv y) ⊔ ε ∅ ⨾ ⊤) := by
          rw [iter_sup_abort_empty]
          exact conj_mono (hmc.trans (hrgt _ _ _)) le_rfl
      _ ≤ iter (atom gc (idv y) ⊔ ε B ⨾ ⊤) :=
          rgSpec_conj_iter_abort_le Set.inter_subset_left (fun _ he => Or.inl he.2)
            (fun _ he => ⟨he.2, he.1⟩) (Set.empty_subset _)
  refine hideV_of_sim hxy hI hinit hshape hgc (libR_inter (libR_idv_of_ne hxy) (libR_compl hrc))
    Set.inter_subset_left hsim ?_
  -- The concrete specification does not mention `x`, so liberating `x` leaves it as it is.
  have hlibX : lib x X ≤ rgt rc gc qc := (lib_mono x hXr).trans (free_rgt hrc hgc hqc).le
  set Sc : C := rgSpec rc gc
  set Tc : C := tspec qc
  set Sa : C := rgSpec ra ga
  set Ta : C := tspec qa
  set Ha : C := iter (atom Set.univ (idv x))
  set Ab : C := iter (atom Set.univ Set.univ ⊔ ε B' ⨾ ⊤)
  have hXb : lib x X ⋒ ⊥ = ⊥ :=
    le_bot_iff.mp ((conj_mono (hlibX.trans (hrgt _ _ _)) le_rfl).trans
      (rgSpec_conj_bot rc gc).le)
  -- Coupled environment steps leave `x` alone; where the abstract rely allows one, so does the
  -- concrete.
  have hEa : E ⊆ idv x := fun _ he => he.1.2
  have hErc : ∀ e ∈ E, e ∈ ra → e ∈ rc := fun e he hra => hr e.1 he.1.1.1 e.2 he.1.2 he.2 hra
  have hB'a : B' ⊆ raᶜ ∩ idv x := fun e he => ⟨fun hra => he.2.2 (hErc e he.1 hra), hEa he.1⟩
  have hreach : relRTC (E ∪ D) ⊆ relRTC (idv x ∩ idv y ∪ ga) :=
    relRTC_mono fun e he => he.elim (fun he => Or.inl ⟨he.1.2, he.2⟩) (fun he => Or.inr he.2)
  -- Coupled runs, that may abort, are runs that do not abort beside chaos that may.
  have hW : τ Q0 ⨾ I' ≤ (τ Q0 ⨾ iter (atom D E)) ⋒ Ab :=
    calc τ Q0 ⨾ I' ≤ τ Q0 ⨾ (iter (atom D E) ⋒ Ab) :=
          seq_mono_right _ (iter_abort_le_conj Set.inter_subset_left)
      _ ≤ (τ Q0 ⨾ iter (atom D E)) ⋒ (τ Q0 ⨾ Ab) := test_seq_conj_le _ _ _
      _ ≤ _ := conj_mono le_rfl (test_seq_le _ _)
  -- The rely-guarantee part: aborting where the abstract rely does.
  have hS : Sc ⋒ (τ Q0 ⨾ I') ≤ Sa ⋒ Ha := by
    calc Sc ⋒ (τ Q0 ⨾ I') ≤ Sc ⋒ I' := conj_mono le_rfl (test_seq_le _ _)
      _ ≤ iter (atom (ga ∩ Set.univ) (ra ∩ idv x) ⊔ ε (raᶜ ∩ idv x) ⨾ ⊤) := by
          rw [Set.inter_univ]
          refine rgSpec_conj_iter_abort_le (fun _ he => he.2.2) ?_ ?_ hB'a
          · rintro e ⟨-, he⟩
            by_cases hea : e ∈ ra
            · exact Or.inl ⟨hea, hEa he⟩
            · exact Or.inr ⟨hea, hEa he⟩
          · rintro e ⟨hec, he⟩
            exact ⟨fun hea => hec (hErc e he hea), hEa he⟩
      _ ≤ Sa ⋒ Ha := iter_abort_le_rgSpec_conj_iter _ _ _ _
  -- The postcondition: on the runs that do not abort.
  have hT : Tc ⋒ (τ Q0 ⨾ I') ≤ Ta ⋒ Ab := by
    calc Tc ⋒ (τ Q0 ⨾ I') ≤ Tc ⋒ ((τ Q0 ⨾ iter (atom D E)) ⋒ Ab) := conj_mono le_rfl hW
      _ = (Tc ⋒ (τ Q0 ⨾ iter (atom D E))) ⋒ Ab := (conj_assoc _ _ _).symm
      _ ≤ Ta ⋒ Ab := by
          refine conj_mono (tspec_conj_run_le
            (seq_mono (test_mono fun s hs => hs.1.1)
              (iter_mono (atom_mono (fun _ he => he.1.1) (fun _ he => he.1.1))))
            ((seq_mono_right _ (iter_atom_le_pspec D E)).trans (test_seq_pspec_le _ _)) ?_)
            le_rfl
          rintro ⟨s, t⟩ ⟨⟨hqc', -, ht⟩, hst, ⟨hsI, hsc⟩, hsa⟩
          exact hq s t hsI hsc hsa ht hqc' (hreach hst)
  -- The abstract rely already aborts where the coupled runs may.
  have hAb : Sa ⋒ Ab ≤ Sa :=
    rgSpec_conj_iter_abort_le_rgSpec Set.inter_subset_left Set.inter_subset_left
      fun e he => (hB'a he).1
  have htQ : (τ Q0 ⨾ τ Q0 : C) = τ Q0 := by rw [test_seq, inf_idem]
  rw [conj_comm, hrgtS]
  change lib x X ⋒ (τ Q0 ⨾ I') ≤ τ ia ⨾ ((Sa ⋒ Ta) ⋒ Ha)
  calc lib x X ⋒ (τ Q0 ⨾ I') = τ Q0 ⨾ (lib x X ⋒ I') := conj_test_seq hXb _ _
    _ ≤ τ Q0 ⨾ ((Sc ⋒ Tc) ⋒ I') := by
        rw [← hrgtS]
        exact seq_mono_right _ (conj_mono hlibX le_rfl)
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
    _ ≤ _ := seq_mono_left (test_mono fun s hs => hs.2) _

/-- The abstract specification's block, when the specification does not mention the concrete
representation, is free of it. -/
theorem free_hideV_rgt {x y : V} (hxy : x ≠ y) {ia : Set α} {ra ga qa : Set (α × α)}
    (hia : libS y ia = ia) (hra : libR y ra = ra) (hga : libR y ga = ga)
    (hqa : libR y qa = qa) : Free y (hideV C x ia (rgt ra ga qa)) :=
  Free.lib x ((free_test hia).seq ((free_rgt hra hga hqa).conj
    (free_iter (free_atom (libR_univ y) (libR_idv_of_ne hxy.symm)))))

/-- **The rule, as one refinement between blocks**: when the abstract specification does not
mention the concrete representation, the concrete block refines the abstract one. -/
theorem hideV_le_of_rgt [InfiniteSync C α] {x y : V} (hxy : x ≠ y) {I ic ia : Set α} {mc : C}
    {rc gc qc ra ga qa : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : ic ⊆ libS x (I ∩ ic ∩ ia))
    (hmc : mc ≤ rgt rc gc qc) (hrc : libR x rc = rc) (hgc : libR x gc = gc)
    (hqc : libR x qc = qc)
    (hr : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → (s, t) ∈ ra → (s, t) ∈ rc)
    (hsim : ∀ s ∈ I, ∀ t', (s, t') ∈ gc → ∃ t ∈ I, (t', t) ∈ vary x ∧ (s, t) ∈ ga)
    (hq : ∀ s t, s ∈ I → s ∈ ic → s ∈ ia → t ∈ I → (s, t) ∈ qc →
      (s, t) ∈ relRTC (idv x ∩ idv y ∪ ga) → (s, t) ∈ qa)
    (hia : libS y ia = ia) (hra : libR y ra = ra) (hga : libR y ga = ga)
    (hqa : libR y qa = qa) :
    hideV C y ic mc ≤ hideV C x ia (rgt ra ga qa) :=
  (hideV_of_rgt hxy hI hinit hmc hrc hgc hqc hr hsim hq).trans
    (free_hideV_rgt hxy hia hra hga hqa).le

/-- **Local variable blocks.** With frames, the concrete block keeping `x` and the abstract block
keeping `y`, the concrete local block refines the abstract one. -/
theorem localV_of_coupling {x y : V} (hxy : x ≠ y) {I : Set α} {mc ma : C}
    {gD : Set (α × α)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv x → (s, t) ∈ idv y → t ∈ I)
    (hinit : libS x I = Set.univ)
    (hshape : mc ⋒ demand (idv y) ≤ iter (atom gD (idv y)))
    (hgDf : libR x gD = gD)
    (hgD : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary x)
    (hint : coupledV x y I I gD ⋒ lib x (mc ⋒ demand (idv y)) ≤ ma ⋒ demand (idv x))
    (hfree : Free y (hideV C x Set.univ ma)) :
    localV C y mc ⋒ guar (idv x) ≤ localV C x ma ⋒ guar (idv y) := by
  have hnil : (τ Set.univ : C) = nil := test_top
  have h := hideV_le_of_coupling (C := C) hxy hI
    (by rw [Set.inter_univ, Set.inter_univ, hinit]) (by rwa [hnil, nil_seq])
    hgDf hgD (by rwa [hnil, nil_seq, nil_seq, Set.inter_univ, Set.inter_univ]) hfree
  rw [localV_eq_hideV, localV_eq_hideV, conj_assoc, conj_assoc, conj_comm (guar (idv y))]
  exact conj_mono h le_rfl

end RGAlgebra
