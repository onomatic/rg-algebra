import Obs.LibLens
import Obs.Presheaf
import RGAlgebra.Presheaf.Liberation

/-!
# Liberation in the runs model

Commands over observations indexed by states are an instance of the algebra's liberation
(`RGAlgebra.Liberation`), for any state with named variables (`Obs.Cmd.instLiberation`). It is
the presheaf layer's liberation, pulling back after pushing forward along the projection to the
rest (`RGAlgebra.Presheaf.liberation`), whose extra laws the model satisfies
(`Obs.Cmd.cylLaws`): Frobenius for `⊓`, from the back condition of relabelling states;
Frobenius for `∥`, from the cylinder of the span of `∥` (`Obs.lensCylSpan`); pulling back
preserves joins; and liberations of independent variables commute (`Obs.Cmd.libL_comm`).

The same liberation is a spatial convolution (`Obs.Liberation`).

* It is cylindrification along the projection to the rest (`Cmd.lib_eq_libL`), which is
  septraction by the unit of `⋒` followed by its coimplication, `E_P c = P ❀∗ (P -⊛ c)`
  (`Cmd.lib_eq_sept`, from `Cmd.lib_unit`).
* It is the convolution over the havoc span `σ ← σ × a → σ` of a state with a value for `x`,
  whose legs forget the value and set `x` to it: `E x c = ∃_set (fst* c)`
  (`Cmd.lib_eq_havoc`, from `Cmd.libL_eq_havoc`).

## Main results

* `Cmd.cylLaws` : the runs model has the laws liberation along the rests needs.
* `Cmd.instLiberation` : commands over runs, with named variables, have liberation.
* `Cmd.lib_eq_libL`, `Cmd.lib_eq_sept`, `Cmd.lib_eq_havoc` : liberation as cylindrification,
  as septraction and coimplication, and as a convolution over the havoc span.
-/

namespace Obs

open Set IndexedObs Indexed
open RGAlgebra (Vars Rest rest Presheaf lensSetoid)

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  [CompleteSteps P]

namespace Cmd

/-- Frobenius for `⊓` along a relabelling with the back condition. -/
theorem push_inf_pull {α β : Type*} [Preorder α] [Preorder β] {Zα : Set α} {Zβ : Set β}
    {f : Relabel Zα Zβ} (hf : Relation.Fibration (· ≤ ·) (· ≤ ·) f) (c : Cmd Zα) (d : Cmd Zβ) :
    push f (c ⊓ pull f d) = push f c ⊓ d :=
  Cmd.ext ((frobenius_iff_back f.monotone).mpr hf.back _ _)

variable {σ : Type} {V : Type*} [Vars σ V]

/-- Pulling back after pushing forward along the rest is cylindrification along it. -/
theorem cyl_eq_libL (x : V) (c : Cmd (Flagged.fails (P σ Agent))) :
    Presheaf.cyl (K := fun σ : Type => Cmd (Flagged.fails (P σ Agent))) x c
      = libL (Vars.lens x) c := by
  change pullMap (map (rest x) id) (pushMap (map (rest x) id) c) = _
  rw [pushMap_eq_push_restate Quotient.mk_surjective]
  rfl

theorem nonempty_val [Nonempty σ] (x : V) : Nonempty (Vars.Val (α := σ) x) :=
  ⟨(Vars.lens x).get (Classical.arbitrary σ)⟩

/-- The runs model has the laws liberation along the rests needs. -/
theorem cylLaws [Nonempty σ] :
    Presheaf.CylLaws (fun σ : Type => Cmd (Flagged.fails (P σ Agent))) σ V where
  push_inf_pull x c d := by
    change pushMap (map (rest x) id) (c ⊓ pullMap (map (rest x) id) d) =
      pushMap (map (rest x) id) c ⊓ d
    rw [pushMap_eq_push_restate Quotient.mk_surjective,
      pushMap_eq_push_restate Quotient.mk_surjective]
    exact push_inf_pull (lifts_restate Quotient.mk_surjective).le c d
  push_par_pull x c d := by
    change pushMap (map (rest x) id) (par (span (P σ)) c (pullMap (map (rest x) id) d)) =
      par (span (P (Rest (Vars.lens x)))) (pushMap (map (rest x) id) c) d
    rw [pushMap_eq_push_restate Quotient.mk_surjective,
      pushMap_eq_push_restate Quotient.mk_surjective]
    exact push_par (lensCylSpan (Vars.lens x)) c d
  cyl_comm x y c := by
    rw [cyl_eq_libL, cyl_eq_libL, cyl_eq_libL, cyl_eq_libL]
    by_cases hxy : x = y
    · subst hxy
      rfl
    · have := nonempty_val (σ := σ) x
      have := nonempty_val (σ := σ) y
      exact libL_comm (fun s v w => Vars.set_comm hxy s v w) c

/-- Commands over runs, with named variables, have liberation. -/
noncomputable instance instLiberation [Nonempty σ] :
    RGAlgebra.LiberationJunction (Cmd (Flagged.fails (P σ Agent))) σ V :=
  Presheaf.liberationJunction cylLaws

theorem lib_eq_libL [Nonempty σ] (x : V) (c : Cmd (Flagged.fails (P σ Agent))) :
    RGAlgebra.Liberation.lib x c = libL (Vars.lens x) c :=
  cyl_eq_libL x c

/-- Liberation is septraction by the unit of `⋒`, out of the whole, followed by its
coimplication. -/
theorem lib_eq_sept [Nonempty σ] (x : V) (c : Cmd (Flagged.fails (P σ Agent))) :
    RGAlgebra.Liberation.lib x c =
      lib (.id _) (.id _) (restOf P Agent (Vars.lens x))
        RGAlgebra.RelyGuaranteeAlgebra.chaos c := by
  rw [lib_eq_libL, libL, lib_unit fun Y => ?_]
  exact RGAlgebra.RelyGuaranteeAlgebra.chaos_conj Y

/-- Liberation is the convolution over the havoc span: pull back to a state with a value for
`x`, forgetting the value, and push forward setting `x` to it. -/
theorem lib_eq_havoc [Nonempty σ] (x : V) (c : Cmd (Flagged.fails (P σ Agent))) :
    have := nonempty_val (σ := σ) x
    RGAlgebra.Liberation.lib x c =
      push (havocSet P Agent (Vars.lens x)) (pull (havocSt P Agent) c) := by
  have := nonempty_val (σ := σ) x
  rw [lib_eq_libL, libL_eq_havoc]

end Cmd

end Obs
