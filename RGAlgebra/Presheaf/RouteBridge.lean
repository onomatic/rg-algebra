import RGAlgebra.Presheaf.Liberation
import RGAlgebra.Presheaf.DataReif
import RGAlgebra.LocalRefine

/-!
# The two routes to data refinement meet

Route A hides the concrete representation `y` of one state by liberating it (`RGAlgebra.hideV`):

    hideV y init c = E y (τ init ⨾ (c ⋒ demand id(y))).

Route B pushes a block forward onto what clients observe through a lens `v`
(`RGAlgebra.block`):

    block v init c = v.get_! (τ init ⨾ (c ⋒ hideEnv v)).

In the presheaf layer, liberating `y` is pulling back after pushing forward along the projection
to the rest of `y` (`Presheaf.cyl`). When `y` is exactly what `v` hides (`Hides`), states
observed alike differ only in `y`, so the rest of `y` and what `v` observes differ by a bijection;
and setting what is observed leaves `y` alone, so the environment leaving `y` alone is the one
changing only what is observed. Pushing forward and pulling back along the bijection cancel, and

    hideV y init c = v.get* (block v init c)          (`hideV_eq_pull_block`):

**a route-A block is the pullback of the route-B block** onto the one state. What is observed
being every value of the observation, pulling back along it reflects refinement, so the routes
refine blocks alike (`hideV_le_hideV_iff`, `implements_iff_hideV`).

## Main results

* `Hides` : a variable is what a lens hides.
* `push_pull_of_surjective` : along a map onto, pushing forward after pulling back is nothing.
* `cyl_hide_eq_pull_block`, `hideV_eq_pull_block` : a route-A block is the pullback of the
  route-B block.
* `hideV_le_hideV_iff`, `implements_iff_hideV` : and they refine alike.
-/

universe u v

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Optics

namespace Presheaf

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- **Along a map onto, pushing forward after pulling back is nothing**: every run lifts. -/
theorem push_pull_of_surjective {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h)
    (d : K ρ) : push h (pull h d) = d := by
  refine le_antisymm ((gc h _ _).mpr le_rfl) ?_
  have hc : (chaos : K ρ) ≤ push h chaos := by
    refine (chaos_le_push_within h Set.univ fun t => ?_).trans (push_mono h ?_)
    · obtain ⟨s, hs⟩ := hh t
      exact ⟨s, Set.mem_univ s, hs⟩
    · refine (within_le_iter _).trans ?_
      rw [chaos_eq_iter (α := σ)]
      exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  calc d = chaos ⋒ d := (chaos_conj d).symm
    _ ≤ push h chaos ⋒ d := conj_mono hc le_rfl
    _ = push h (chaos ⋒ pull h d) := (push_conj_pull h hh _ _).symm
    _ = push h (pull h d) := by rw [chaos_conj]

/-- So pulling back along a map onto reflects refinement. -/
theorem pull_le_pull_iff {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) {c d : K ρ} :
    pull h c ≤ pull h d ↔ c ≤ d :=
  ⟨fun hcd => by
    rw [← push_pull_of_surjective h hh c, gc]
    exact hcd, fun hcd => (pull h).map_mono hcd⟩

/-- Along a bijection, pulling back after pushing forward is nothing. -/
theorem pull_push_of_bijective {σ ρ : Type} (e : σ → ρ) (he : Function.Bijective e) (c : K σ) :
    pull e (push e c) = c := by
  set f := Equiv.ofBijective e he
  have hpe : push e c = pull f.symm c := by
    refine le_antisymm ((gc e _ _).mpr ?_) ?_
    · rw [← pull_comp, show (f.symm ∘ e) = id from funext f.symm_apply_apply, pull_id]
    · calc pull f.symm c ≤ pull f.symm (pull e (push e c)) :=
            (pull _).map_mono (le_pull_push e c)
        _ = push e c := by
            rw [← pull_comp, show (e ∘ f.symm) = id from funext f.apply_symm_apply, pull_id]
  rw [hpe, ← pull_comp, show (f.symm ∘ e) = id from funext f.symm_apply_apply, pull_id]

section Bridge

variable {σ U V : Type} [Vars σ V]

/-- The variable `y` is what the lens `v` hides: states observed alike differ only in `y`, and
setting what is observed leaves `y` alone. -/
structure Hides (v : LawfulLens σ U) (y : V) : Prop where
  vary_iff (s t : σ) : (s, t) ∈ vary y ↔ v.get t = v.get s
  get_set (s : σ) (u : U) : (Vars.lens y).get (v.set s u) = (Vars.lens y).get s

variable {v : LawfulLens σ U} {y : V}

/-- The environment changing only what is observed is the one leaving `y` alone. -/
theorem Hides.obsOnly_eq (hv : Hides v y) : obsOnly v = idv y := by
  ext ⟨s, t⟩
  constructor
  · intro (h : v.set s (v.get t) = t)
    change (Vars.lens y).get t = (Vars.lens y).get s
    rw [← h, hv.get_set]
  · intro (h : (Vars.lens y).get t = (Vars.lens y).get s)
    change v.set s (v.get t) = t
    -- Setting the observation of `s` to that of `t` differs from `t` only in `y`.
    have hw : (t, v.set s (v.get t)) ∈ vary y := (hv.vary_iff _ _).mpr (v.get_set _ _)
    obtain ⟨a, ha⟩ := mem_vary.mp hw
    have hy : a = (Vars.lens y).get t := by
      rw [← (Vars.lens y).get_set t a, ← ha, hv.get_set, h]
    rw [ha, hy, (Vars.lens y).set_get]

/-- What `v` observes, read off the rest of `y`. -/
def Hides.obs (hv : Hides v y) : Rest (Vars.lens (α := σ) y) → U :=
  Quotient.lift v.get fun s t (h : (Vars.lens y).set s ((Vars.lens y).get t) = t) =>
    ((hv.vary_iff s t).mp h).symm

theorem Hides.obs_comp_rest (hv : Hides v y) : hv.obs ∘ rest y = v.get := rfl

/-- The rest of `y` and what `v` observes differ by a bijection. -/
theorem Hides.obs_bijective (hv : Hides v y) [Nonempty σ] : Function.Bijective hv.obs := by
  refine ⟨fun r₁ r₂ => Quotient.inductionOn₂ r₁ r₂ fun s t (h : v.get s = v.get t) => ?_,
    fun u => ⟨rest y (v.set (Classical.arbitrary σ) u), v.get_set _ u⟩⟩
  exact rest_eq_rest.mpr ((hv.vary_iff s t).mpr h.symm)

variable [Nonempty σ] (hv : Hides v y)
include hv

/-- **A route-A block is the pullback of the route-B block**, with liberation along the rest. -/
theorem cyl_hide_eq_pull_block (init : Set σ) (c : K σ) :
    cyl y (τ init ⨾ (c ⋒ demand (idv y))) = pull v.get (block v init c) := by
  rw [block, hideEnv, hv.obsOnly_eq, cyl, ← hv.obs_comp_rest, push_comp, pull_comp,
    pull_push_of_bijective _ hv.obs_bijective]
  rfl

/-- **A route-A block is the pullback of the route-B block**, under liberation along the rests
(`Presheaf.liberationJunction`). -/
theorem hideV_eq_pull_block (hK : CylLaws K σ V) (init : Set σ) (c : K σ) :
    letI := liberationJunction hK
    hideV (K σ) y init c = pull v.get (block v init c) :=
  cyl_hide_eq_pull_block hv init c

/-- So the routes refine blocks alike. -/
theorem hideV_le_hideV_iff (hK : CylLaws K σ V) {ic ia : Set σ} {c a : K σ} :
    letI := liberationJunction hK
    hideV (K σ) y ic c ≤ hideV (K σ) y ia a ↔ block v ic c ≤ block v ia a := by
  rw [hideV_eq_pull_block hv hK, hideV_eq_pull_block hv hK,
    pull_le_pull_iff _ (get_surjective v)]

/-- **Data refinement in the presheaf layer is refinement of route-A blocks**, for one state
whose hidden part is the variable `y`. -/
theorem implements_iff_hideV (hK : CylLaws K σ V) {ic ia : Set σ} {c a : K σ} :
    letI := liberationJunction hK
    Implements v ic c v ia a ↔ hideV (K σ) y ic c ≤ hideV (K σ) y ia a :=
  (hideV_le_hideV_iff hv hK).symm

end Bridge

end Presheaf

end RGAlgebra
