import RGAlgebra.LocalVar
import RGAlgebra.Within

/-!
# Data refinement with local variables

Meinicke, Hayes and Jones's data reification (*Data reification in a concurrent rely-guarantee
algebra*, Theorem 1; `CouplingInvariants.dataref` in the Isabelle development, where it is
`sorry`), over one state and proved from the laws of liberation with the junction law.

The abstract representation is a variable `x` of the state, the concrete one a variable `y`.
A data structure started in `init` and running `c`, with `y` hidden, is

    hideV y init c = E y (τ init ⨾ (c ⋒ demand id(y)))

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

## Main results

* `hideV_of_coupling`, `hideV_le_of_coupling` : the hiding theorem.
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

@[gcongr] theorem hideV_mono (y : V) (init : Set α) {c d : C} (h : c ≤ d) :
    hideV C y init c ≤ hideV C y init d :=
  lib_mono y (seq_mono_right _ (conj_mono h le_rfl))

/-- A local variable block is a data structure started anywhere, under the block's guarantee. -/
theorem localV_eq_hideV (y : V) (c : C) :
    localV C y c = hideV C y Set.univ c ⋒ guar (idv y) := by
  rw [localV, hideV, show (τ Set.univ : C) = nil from test_top, nil_seq, conj_comm c]

/-- Coupled runs: from `Q0`, staying in `I`, program steps of `gD`, environment steps leaving
both representations alone. -/
def coupledV (x y : V) (I Q0 : Set α) (gD : Set (α × α)) : C :=
  τ Q0 ⨾ iter (atom (relOn I ∩ gD) (relOn I ∩ idv x ∩ idv y))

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
    hideV C y ic mc ≤ lib y (hideV C x ia ma) := by
  set X : C := τ ic ⨾ (mc ⋒ demand (idv y))
  set Q0 := I ∩ ic ∩ ia
  set K : C := coupledV x y I Q0 gD
  -- 1. The concrete block lifts to coupled runs, by the junction law.
  have hlift : X ≤ lib x K := by
    have hj := LiberationJunction.lib_seq_iter (C := C) x (τ Q0) I (g := gD) (r := idv y)
      (g' := relOn I ∩ gD) (r' := relOn I ∩ idv x ∩ idv y) hgDf (libR_idv_of_ne hxy)
      Set.inter_subset_right (fun e he => he.2)
      (fun s hs t' ht' => by
        obtain ⟨t, htI, hvt⟩ := hgD s hs t' ht'
        refine ⟨t, htI, hvt, ⟨hs, htI⟩, ?_⟩
        rw [← hgDf]
        exact ⟨s, t', vary_refl x s, ht', hvt⟩)
      (fun s hs t' ht' => by
        set t := (Vars.lens x).set t' ((Vars.lens x).get s)
        have htx : (s, t) ∈ idv x := set_get_mem_idv x s t'
        have hty : (s, t) ∈ idv y := by
          change (Vars.lens y).get t = (Vars.lens y).get s
          rw [get_set_of_ne hxy]
          exact ht'
        exact ⟨t, hI s hs t htx hty, vary_set_get x s t', ⟨⟨hs, hI s hs t htx hty⟩, htx⟩, hty⟩)
    have hQ : (τ Q0 ⨾ τ I : C) = τ Q0 := by
      rw [test_seq, inf_eq_left.mpr fun s hs => hs.1.1]
    rw [hQ, lib_test] at hj
    calc X = τ ic ⨾ X := by rw [← SeqAlgebra.seq_assoc, test_seq, inf_idem]
      _ ≤ τ (libS x Q0) ⨾ iter (atom gD (idv y)) := seq_mono (test_mono hinit) hshape
      _ = lib x K := hj.symm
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
