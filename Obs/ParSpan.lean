import Obs.PullHom
import Obs.ConjCut
import RGAlgebra.ParSpan

/-!
# Runs of two threads

Commands over runs of two threads, labelled by `Agent2`, are a two-thread algebra
(`Cmd.instTwoThreadAlgebra`), and parallel composition of commands over runs of one thread is
the span over them (`Cmd.instParSpan`): each thread's view pulls back along `Agent2.fst` or
`Agent2.snd`, and `merge` pushes forward along `Agent2.merge`. This is how `∥` is defined on
commands (`Obs.Par`), so the law relating them holds by definition.

The views and `merge` relabel steps as expected, and `merge` satisfies Frobenius with the pullback
along `Agent2.merge` (`Cmd.instParSpanLaws`, from `Cmd.push_conj_pull`), so constraints on steps
split over `∥` (`RGAlgebra.ParSpan.iter_atom_conj_par_le`); and runs of two threads
cut where the later finishes (`Cmd.instTwoThreadCut`, from `Cmd.conj_cut`), so the cut law of
`∥` holds for runs (`RGAlgebra.ParSpan.release_cut`).

## Main results

* `Cmd.chaos_eq_iter_univ` : over any labels, `chaos` is any number of steps of anyone.
* `Cmd.instTwoThreadAlgebra`, `Cmd.instParSpan`.
* `Cmd.instParSpanLaws`, `Cmd.instTwoThreadCut`.
-/

namespace Obs

open Set RGAlgebra SeqObs StepObs Flagged

namespace Cmd

section Steps

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  [CompleteSteps P] {S L : Type}

/-- Over any labels, chaos is any number of steps of anyone. -/
theorem chaos_eq_iter_univ :
    (chaos : Cmd (Flagged.fails (P S L))) =
      RGAlgebra.iter (stepsCmd (P := P) (univ : Set (S × L × S))) := by
  refine le_antisymm ?_ (iter_stepsCmd_le_chaos _)
  refine RGAlgebra.le_iter fun x hx => LowerSet.mem_sup_iff.mpr ?_
  rcases StepObs.cases x.obs with hu | ⟨l, t, q, hq, he⟩
  · exact Or.inl (mem_nil.mpr ⟨hu, st_ne_abort_of_unit hu hx⟩)
  · refine Or.inr ?_
    have hxe : x = ⟨cat (step (src x.obs) l t) q, x.st⟩ := Flagged.ext he rfl
    rw [hxe]
    exact mem_stepsCmd_seq_of trivial hq ((mem_chaos_cat_step hq).mp (hxe ▸ hx))

end Steps

variable {S : Type}

theorem labelled_agent2_univ :
    labelled Agent2.left (univ : Set (S × S)) ∪ labelled Agent2.right univ ∪
      labelled Agent2.env univ = univ := by
  ext ⟨a, l, b⟩
  cases l <;> simp [labelled]

/-- Commands over runs of two threads. -/
noncomputable instance instTwoThreadAlgebra :
    TwoThreadAlgebra (Cmd (Flagged.fails (Runs S Agent2))) S where
  toSeqAlgebra := instSeqAlgebra
  conj₂ := conj
  chaos₂ := chaos
  conj₂_assoc := conj_assoc
  conj₂_comm := conj_comm
  conj₂_idem := conj_idem
  chaos₂_conj₂ := chaos_conj
  conj₂_sSup c S hS := by rw [conj_sSup c hS, sSup_image]
  conj₂_top := conj_top
  stepL := stepCmd Agent2.left
  stepR := stepCmd Agent2.right
  stepE := stepCmd Agent2.env
  chaos₂_eq := by
    rw [chaos_eq_iter_univ, ← labelled_agent2_univ, stepsCmd_union, stepsCmd_union,
      stepCmd_eq, stepCmd_eq, stepCmd_eq]

/-- Parallel composition of commands over runs is the span over runs of two threads. -/
noncomputable instance instParSpan :
    ParSpan (Cmd (Flagged.fails (Runs S Agent))) S (Cmd (Flagged.fails (Runs S Agent2))) where
  left := IndexedObs.pullHom id Agent2.fst fun s => ⟨s, rfl⟩
  right := IndexedObs.pullHom id Agent2.snd fun s => ⟨s, rfl⟩
  merge := push (Indexed.rel (P := Runs S) Agent2.merge)
  mergeView := IndexedObs.pullHom id Agent2.merge fun s => ⟨s, rfl⟩
  merge_sSup _ := (gc_push_pull _).l_sSup
  par_span _ _ := rfl

/-! ### The laws of the views, and the cut -/

theorem pull_stepCmd {L L' : Type} (g : L → L') (l : L') (r : Set (S × S)) :
    pull (Indexed.rel (P := Runs S) g) (stepCmd l r) = stepsCmd (preSteps g (labelled l r)) := by
  have := pull_stepsCmd_seq (P := Runs) g (labelled l r) nil
  rw [seq_nil, pull_rel_nil, seq_nil] at this
  rw [stepCmd_eq]
  exact this

/-- Pulling back along a map of labels commutes with iteration. -/
theorem pull_rel_iter {L L' : Type} (g : L → L') (x : Cmd (Flagged.fails (Runs S L'))) :
    pull (Indexed.rel (P := Runs S) g) (RGAlgebra.iter x) =
      RGAlgebra.iter (pull (Indexed.rel (P := Runs S) g) x) :=
  (IndexedObs.pullHom (P := Runs) id g fun s => ⟨s, rfl⟩).map_iter
    (IndexedObs.pullHom_sInf _ _ _) x

theorem agent2_fst_surjective : Function.Surjective Agent2.fst := by
  intro l
  cases l
  · exact ⟨.left, rfl⟩
  · exact ⟨.right, rfl⟩

theorem agent2_snd_surjective : Function.Surjective Agent2.snd := by
  intro l
  cases l
  · exact ⟨.right, rfl⟩
  · exact ⟨.left, rfl⟩

theorem agent2_merge_surjective : Function.Surjective Agent2.merge := by
  intro l
  cases l
  · exact ⟨.left, rfl⟩
  · exact ⟨.env, rfl⟩

/-- Each thread sees its own steps as the program's and the other's as the environment's, and
`merge` forgets which thread acted. -/
noncomputable instance instParSpanLaws :
    ParSpanLaws (Cmd (Flagged.fails (Runs S Agent))) S (Cmd (Flagged.fails (Runs S Agent2))) where
  left_step r := by
    change pull (Indexed.rel (P := Runs S) Agent2.fst) (stepCmd Agent.prog r) =
      stepCmd Agent2.left r
    rw [pull_stepCmd, stepCmd_eq]
    congr 1
    ext ⟨a, l, b⟩
    cases l <;> simp [preSteps, labelled, RGAlgebra.Thread2.fst]
  left_env r := by
    change pull (Indexed.rel (P := Runs S) Agent2.fst) (stepCmd Agent.env r) =
      stepCmd Agent2.right r ⊔ stepCmd Agent2.env r
    rw [pull_stepCmd, stepCmd_eq, stepCmd_eq, ← stepsCmd_union]
    congr 1
    ext ⟨a, l, b⟩
    cases l <;> simp [preSteps, labelled, RGAlgebra.Thread2.fst]
  right_step r := by
    change pull (Indexed.rel (P := Runs S) Agent2.snd) (stepCmd Agent.prog r) =
      stepCmd Agent2.right r
    rw [pull_stepCmd, stepCmd_eq]
    congr 1
    ext ⟨a, l, b⟩
    cases l <;> simp [preSteps, labelled, RGAlgebra.Thread2.snd]
  right_env r := by
    change pull (Indexed.rel (P := Runs S) Agent2.snd) (stepCmd Agent.env r) =
      stepCmd Agent2.left r ⊔ stepCmd Agent2.env r
    rw [pull_stepCmd, stepCmd_eq, stepCmd_eq, ← stepsCmd_union]
    congr 1
    ext ⟨a, l, b⟩
    cases l <;> simp [preSteps, labelled, RGAlgebra.Thread2.snd]
  left_conj c d :=
    pull_conj _ (Indexed.resp_rel (P := Runs S) _) (Indexed.wlift_rel agent2_fst_surjective) c d
  right_conj c d :=
    pull_conj _ (Indexed.resp_rel (P := Runs S) _) (Indexed.wlift_rel agent2_snd_surjective) c d
  merge_seq_le x y := by
    change push (Indexed.rel (P := Runs S) Agent2.merge) (Cmd.seq x y) ≤
      Cmd.seq (push (Indexed.rel (P := Runs S) Agent2.merge) x)
        (push (Indexed.rel (P := Runs S) Agent2.merge) y)
    have g := gc_push_pull (Indexed.rel (P := Runs S) Agent2.merge)
    rw [g.le_iff_le]
    have hm := (IndexedObs.pullHom (P := Runs) id Agent2.merge fun s => ⟨s, rfl⟩).map_seq
      (push (Indexed.rel (P := Runs S) Agent2.merge) x)
      (push (Indexed.rel (P := Runs S) Agent2.merge) y)
    refine (Cmd.seq_mono (g.le_u_l x) (g.le_u_l y)).trans_eq ?_
    exact hm.symm
  merge_nil_le := by
    change push (Indexed.rel (P := Runs S) Agent2.merge) nil ≤ nil
    rw [push_rel_nil]
  merge_env_le r := by
    change push (Indexed.rel (P := Runs S) Agent2.merge) (stepCmd Agent2.env r) ≤
      stepCmd Agent.env r
    rw [stepCmd_eq, push_stepsCmd, stepCmd_eq]
    refine le_of_eq (congrArg stepsCmd ?_)
    ext ⟨a, l, b⟩
    constructor
    · rintro ⟨⟨a', l', b'⟩, ⟨hl, hr⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      change l' = Agent2.env at hl
      subst hl
      exact ⟨rfl, hr⟩
    · rintro ⟨hl, hr⟩
      change l = Agent.env at hl
      subst hl
      exact ⟨(a, Agent2.env, b), ⟨rfl, hr⟩, rfl⟩
  merge_conj_mergeView x e :=
    push_conj_pull (Indexed.lifts_rel (P := Runs S) agent2_merge_surjective) x e
  mergeView_step r := by
    change pull (Indexed.rel (P := Runs S) Agent2.merge) (stepCmd Agent.prog r) =
      stepCmd Agent2.left r ⊔ stepCmd Agent2.right r
    rw [pull_stepCmd, stepCmd_eq, stepCmd_eq, ← stepsCmd_union]
    congr 1
    ext ⟨a, l, b⟩
    cases l <;> simp [preSteps, labelled, RGAlgebra.Thread2.merge]
  mergeView_env r := by
    change pull (Indexed.rel (P := Runs S) Agent2.merge) (stepCmd Agent.env r) =
      stepCmd Agent2.env r
    rw [pull_stepCmd, stepCmd_eq]
    congr 1
    ext ⟨a, l, b⟩
    cases l <;> simp [preSteps, labelled, RGAlgebra.Thread2.merge]
  left_iter := pull_rel_iter Agent2.fst
  right_iter := pull_rel_iter Agent2.snd

/-- Over runs, `∥` is the span over runs of two threads, with its laws. -/
noncomputable instance instTwoThreads : TwoThreads (Cmd (Flagged.fails (Runs S Agent))) S where
  D := Cmd (Flagged.fails (Runs S Agent2))

/-- Runs of two threads cut where the later finishes (`Cmd.conj_cut`). -/
noncomputable instance instTwoThreadCut :
    TwoThreadCut (Cmd (Flagged.fails (Runs S Agent2))) S where
  cut A B hA hB := by
    have hU : (stepCmd Agent2.left univ ⊔ stepCmd Agent2.right univ ⊔ stepCmd Agent2.env univ :
        Cmd (Flagged.fails (Runs S Agent2))) = stepsCmd univ := by
      rw [← labelled_agent2_univ, stepsCmd_union, stepsCmd_union, stepCmd_eq, stepCmd_eq,
        stepCmd_eq]
    have cover (X : Cmd (Flagged.fails (Runs S Agent2)))
        (hX : X ⋒ RGAlgebra.fiter (stepCmd Agent2.left univ ⊔ stepCmd Agent2.right univ ⊔
          stepCmd Agent2.env univ) = X) : AbortCovered X := by
      have h := abortCovered_conj_fiter (P := Runs) X (univ : Set (S × Agent2 × S))
      rwa [← hU, hX] at h
    have hR : (stepCmd Agent2.right univ ⊔ stepCmd Agent2.env univ :
        Cmd (Flagged.fails (Runs S Agent2))) =
        stepsCmd (labelled Agent2.right univ ∪ labelled Agent2.env univ) := by
      rw [stepsCmd_union, stepCmd_eq, stepCmd_eq]
    have hL : (stepCmd Agent2.left univ ⊔ stepCmd Agent2.env univ :
        Cmd (Flagged.fails (Runs S Agent2))) =
        stepsCmd (labelled Agent2.left univ ∪ labelled Agent2.env univ) := by
      rw [stepsCmd_union, stepCmd_eq, stepCmd_eq]
    have hE : (stepCmd Agent2.env univ : Cmd (Flagged.fails (Runs S Agent2))) =
        stepsCmd ((labelled Agent2.right univ ∪ labelled Agent2.env univ) ∩
          (labelled Agent2.left univ ∪ labelled Agent2.env univ)) := by
      rw [stepCmd_eq]
      congr 1
      ext ⟨a, l, b⟩
      cases l <;> simp [labelled]
    change Cmd.seq A (RGAlgebra.iter (stepCmd Agent2.right univ ⊔ stepCmd Agent2.env univ)) ⋒
        Cmd.seq B (RGAlgebra.iter (stepCmd Agent2.left univ ⊔ stepCmd Agent2.env univ)) ≤
      Cmd.seq (Cmd.seq A (RGAlgebra.fiter (stepCmd Agent2.right univ ⊔ stepCmd Agent2.env univ)) ⋒
        Cmd.seq B (RGAlgebra.fiter (stepCmd Agent2.left univ ⊔ stepCmd Agent2.env univ)))
          (RGAlgebra.iter (stepCmd Agent2.env univ))
    rw [hR, hL, hE]
    exact conj_cut (cover A hA) (cover B hB) _ _

end Cmd

end Obs
