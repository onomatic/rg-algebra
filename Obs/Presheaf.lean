import Obs.Subset

/-!
# Commands as a presheaf over state types

Commands over observations indexed by states are an instance of `RGAlgebra.Presheaf`
(`Cmd.instPresheaf`): along any map of states, pulling back is `Cmd.pullMapHom` and pushing
forward is `Cmd.pushMap`, which adds magic at the states outside the image. The laws of every
map and of inclusions were proved along any map or inclusion (`Obs.Subset`); those of maps onto
were proved for the relabelling along them (`Obs.Restate`), whose pulling back is the same
and whose pushing forward is then the same as well (`Cmd.pushMap_eq_push_restate`).

## Main results

* `Cmd.pushMap_eq_push_restate` : along a map onto, pushing forward adds no magic.
* `Cmd.instPresheaf` : commands as a presheaf over state types.
-/

namespace Obs

open Set SeqObs Flagged IndexedObs StepObs
open RGAlgebra (relPre relOn Presheaf)

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]

namespace Cmd

variable {S S' L : Type}

omit [StepObs P] in
theorem pullMap_map_id (c : Cmd (Flagged.fails (P S L))) :
    pullMap (map (P := P) (id : S → S) (id : L → L)) c = c :=
  pull_restate_id Function.surjective_id c

omit [StepObs P] in
theorem pullMap_map_comp {S'' : Type} (f : S → S') (g : S' → S'')
    (c : Cmd (Flagged.fails (P S'' L))) :
    pullMap (map (P := P) (g ∘ f) (id : L → L)) c =
      pullMap (map f id) (pullMap (map g id) c) := by
  have e : ∀ x : Flagged (P S L),
      Flagged.map (map (P := P) g id) (Flagged.map (map f id) x) =
        Flagged.map (map (g ∘ f) id) x := fun x => by
    refine Flagged.ext ?_ rfl
    change map g id (map f id x.obs) = map (g ∘ f) id x.obs
    rw [map_map]
    rfl
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · change Flagged.map (map g id) (Flagged.map (map f id) x) ∈ c.carrier
    rw [e]
    exact hx
  · change Flagged.map (map (g ∘ f) id) x ∈ c.carrier
    rw [← e]
    exact hx

omit [StepObs P] in
/-- Along a map onto, pushing forward adds no magic: it is pushing forward along the
relabelling, the left adjoint of the same pulling back. -/
theorem pushMap_eq_push_restate {h : S → S'} (hh : Function.Surjective h)
    (c : Cmd (Flagged.fails (P S L))) : pushMap (map (P := P) h id) c = push (restate h hh L) c :=
  (gc_pushMap_pullMap _).l_unique (gc_push_pull _) fun _ => rfl

/-- Commands over observations indexed by states, along maps of states: pull back and push
forward. -/
noncomputable instance instPresheaf [CompleteSteps P] :
    Presheaf (fun σ => Cmd (Flagged.fails (P σ Agent))) where
  pull h := pullMapHom h id
  push h := pushMap (map (P := P) h id)
  gc _ c d := gc_pushMap_pullMap _ c d
  pull_id c := pullMap_map_id c
  pull_comp f g c := pullMap_map_comp f g c
  pull_step h r := pullMap_stepCmd h Agent.prog r
  pull_env h r := pullMap_stepCmd h Agent.env r
  pull_test h p := pullMap_test h p
  pull_par h c d := pullMap_par h c d
  push_conj_pull_test h c d :=
    pushMap_conj_pullMap_test_seq (prefixLift _ _) (fun _ hx => by rwa [obj_map]) c d
  within_le_push_chaos R := within_le_pushMap_chaos R
  pull_conj _ hh c d := Cmd.pull_conj _ (resp_restate hh) (wlift_restate hh) c d
  chaos_le_push_within h R hR := by
    have hh : Function.Surjective h := fun t => let ⟨s, _, e⟩ := hR t; ⟨s, e⟩
    rw [pushMap_eq_push_restate hh]
    exact chaos_le_push_within h hh R hR
  test_image_le h hh p := by
    rw [pushMap_eq_push_restate hh]
    exact test_image_le_push h hh p
  push_seq_top h hh c := by
    simp only [pushMap_eq_push_restate hh]
    exact push_restate_seq_top h hh c
  push_seq_iter_le h hh Q g r g' r' hg hr c := by
    simp only [pushMap_eq_push_restate hh]
    change push (restate h hh Agent) (c ⨾ test Q) ⨾
        RGAlgebra.iter (stepCmd Agent.prog g ⊔ stepCmd Agent.env r) ≤
      push (restate h hh Agent) (c ⨾ test Q ⨾
        RGAlgebra.iter (stepCmd Agent.prog g' ⊔ stepCmd Agent.env r'))
    rw [atom_eq, atom_eq]
    refine push_seq_iter_le h hh ?_ c
    rintro s hs l t' (⟨rfl, hst⟩ | ⟨rfl, hst⟩)
    · obtain ⟨t, htQ, rfl, ht⟩ := hg s hs t' hst
      exact ⟨t, htQ, rfl, Or.inl ⟨rfl, ht⟩⟩
    · obtain ⟨t, htQ, rfl, ht⟩ := hr s hs t' hst
      exact ⟨t, htQ, rfl, Or.inr ⟨rfl, ht⟩⟩
  push_seq_atom_le h hh Q g r g' r' hg hr c := by
    simp only [pushMap_eq_push_restate hh]
    change push (restate h hh Agent) (c ⨾ test Q) ⨾
        (stepCmd Agent.prog g ⊔ stepCmd Agent.env r) ≤
      push (restate h hh Agent) (c ⨾ test Q ⨾ (stepCmd Agent.prog g' ⊔ stepCmd Agent.env r'))
    rw [atom_eq, atom_eq]
    refine push_seq_step_le h hh ?_ c
    rintro s hs l t' (⟨rfl, hst⟩ | ⟨rfl, hst⟩)
    · obtain ⟨t, rfl, ht⟩ := hg s hs t' hst
      exact ⟨t, rfl, Or.inl ⟨rfl, ht⟩⟩
    · obtain ⟨t, rfl, ht⟩ := hr s hs t' hst
      exact ⟨t, rfl, Or.inr ⟨rfl, ht⟩⟩

end Cmd

noncomputable example : Presheaf (fun σ => Cmd (Flagged.fails (Runs σ Agent))) :=
  inferInstance

end Obs
