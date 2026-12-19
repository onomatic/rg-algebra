import Obs.SConj
import Obs.Labels
import RGAlgebra.Presheaf.LabelFamily

/-!
# Weak meets over runs

Commands over observations with linear, well-founded prefixes have weak meets of any set
(`Cmd.instWeakComplete`): `Cmd.sConj`, the greatest lower bound in the weak order, monotone in
the refinement order. Pulling back along a functor lifting prefixes preserves them
(`Cmd.pull_sConj`): an abort point upstairs lifts to one below the image. So commands over
runs, as a family over label types, satisfy `LabelledComplete` (`Cmd.instLabelledComplete`),
and parallel composition of any family of threads (`RGAlgebra.Labelled.bigPar`), grouping
included, holds of them.

## Main results

* `Cmd.instWeakComplete` : weak meets of every set.
* `Cmd.pull_sConj` : pulling back along a functor lifting prefixes preserves them.
* `Cmd.instLabelledComplete` : so over label types, `LabelledComplete`.
-/

namespace Obs

open Set SeqObs Flagged

namespace Cmd

section Meet

variable {O Q : Type*} [SeqObs O Q] [LinearPrefix Q] [WFPrefix Q]

theorem isWeakGLB_sConj (S : Set (Cmd (Flagged.fails Q))) :
    RGAlgebra.ConjAlgebra.IsWeakGLB S (sConj S) :=
  ⟨fun _ hc => sConj_conj_of_mem hc, fun _ hx => conj_sConj_of_forall hx⟩

/-- **Commands over observations with linear, well-founded prefixes have weak meets.** -/
instance instWeakComplete : RGAlgebra.WeakComplete (Cmd (Flagged.fails Q)) where
  exists_isWeakGLB S := ⟨sConj S, isWeakGLB_sConj S⟩
  isWeakGLB_mono h hm hn := by
    rw [hm.unique (isWeakGLB_sConj _), hn.unique (isWeakGLB_sConj _)]
    exact sConj_range_mono h

/-- The weak meet of the algebra is `sConj`. -/
theorem sConj_eq_sConj (S : Set (Cmd (Flagged.fails Q))) :
    RGAlgebra.ConjAlgebra.sConj S = sConj S :=
  RGAlgebra.ConjAlgebra.sConj_eq (isWeakGLB_sConj S)

end Meet

section Pull

variable {O O' Q Q' : Type*} [SeqObs O Q] [SeqObs O' Q'] {F : SeqHom Q Q'}

theorem map_mem_chaos {x : Flagged Q} : map F x ∈ chaos.carrier ↔ x ∈ chaos.carrier :=
  or_congr Iff.rfl F.tgt_map_none

/-- **Pulling back along a functor lifting prefixes preserves weak meets**: an abort point of the
image lifts to a prefix upstairs. -/
theorem pull_sConj [LinearPrefix Q'] (hp : F.PrefixLift) (hF : Function.Surjective F.obj)
    (S : Set (Cmd (Flagged.fails Q'))) :
    pull (relabel F hF) (sConj S) = sConj (pull (relabel F hF) '' S) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · change map F x ∈ (sConj S).carrier at hx
    rcases mem_sConj.mp hx with ⟨hch, hS⟩ | ⟨p, ⟨hP, d, hd, hab⟩, hxp⟩
    · exact Or.inl ⟨map_mem_chaos.mp hch, by rintro _ ⟨c, hc, rfl⟩; exact hS c hc⟩
    rcases le_abort_cases hxp with ⟨hxf, hxp⟩ | hpx
    · -- A failure before the abort: in every member.
      have hx' : map F x = ⟨F x.obs, .fail⟩ := Flagged.ext rfl hxf
      refine Or.inl ⟨map_mem_chaos.mp (by rw [hx']; exact Or.inl (by simp)), ?_⟩
      rintro _ ⟨c, hc, rfl⟩
      change map F x ∈ c.carrier
      rw [hx']
      exact (hP c hc).of_prefix hxp
    · obtain ⟨q, hq, rfl⟩ := hp hpx
      exact Or.inr ⟨q, ⟨by rintro _ ⟨c, hc, rfl⟩; exact hP c hc, _, ⟨d, hd, rfl⟩, hab⟩,
        le_of_abort rfl hq⟩
  · change map F x ∈ (sConj S).carrier
    rcases mem_sConj.mp hx with ⟨hch, hS⟩ | ⟨q, ⟨hP, _, ⟨d, hd, rfl⟩, hab⟩, hxq⟩
    · exact Or.inl ⟨map_mem_chaos.mpr hch, fun c hc => hS _ ⟨c, hc, rfl⟩⟩
    · exact Or.inr ⟨F q, ⟨fun c hc => hP _ ⟨c, hc, rfl⟩, d, hd, hab⟩, map_mono F hxq⟩

end Pull

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P]
  [∀ S L, WFPrefix (P S L)] (S : Type)

/-- **Over label types, pulling back along a relabelling onto preserves weak meets.** -/
instance instLabelledComplete :
    RGAlgebra.LabelledComplete (fun L => Cmd (Flagged.fails (P S L))) where
  pull_sConj g hg T := by
    rw [sConj_eq_sConj, sConj_eq_sConj]
    exact pull_sConj (IndexedObs.prefixLift id g) _ T

end Cmd

end Obs
