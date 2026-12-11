import Obs.Feasible
import RGAlgebra.Spatial

/-!
# Commands over observations are spatial

A command is a lower set of observations above the immediate failures, so it is the join of its
observations, each with what is below it (`Cmd.principal`). These are its points
(`RGAlgebra.IsPoint`): an observation other than an immediate failure, below a choice, is in one
of its branches (`Cmd.isPoint_principal`). So commands are spatial (`Cmd.instSpatial`), and a
finite run is a point (`Obs.isPoint_runCmd`).

## Main results

* `Cmd.isPoint_principal`, `Cmd.isPoint_iff` : the points are the observations other than the
  immediate failures.
* `Cmd.instSpatial` : commands are spatial.
* `runCmd_eq_principal`, `isPoint_runCmd` : a finite run is the command of its completed
  observation, so a point.
* `completed_eq_of_mem_point` : a point that never aborts has at most one terminated run.
-/

namespace Obs

open Set RGAlgebra RelyGuaranteeAlgebra SeqObs

namespace Cmd

variable {β : Type*} [Preorder β] {Z : Set β}

/-- An observation other than an immediate failure is a point. -/
theorem isPoint_principal {x : β} (hx : x ∉ lowerClosure Z) :
    IsPoint (principal x : Cmd Z) := fun S hS => by
  have hmem : x ∈ (sSup S).carrier := hS (mem_principal x)
  rw [carrier_sSup, LowerSet.mem_sup_iff, LowerSet.mem_iSup₂_iff] at hmem
  rcases hmem with h | ⟨c, hc, hxc⟩
  · exact absurd h hx
  · exact ⟨c, hc, principal_le hxc⟩

/-- Commands are spatial: a command is the join of its observations. -/
instance instSpatial : Spatial (Cmd Z) where
  le_of_points {c e} h x hx := by
    by_cases hz : x ∈ lowerClosure Z
    · exact lowerClosure_le.mpr e.fails hz
    · exact h _ (isPoint_principal hz) (principal_le hx) (mem_principal x)

/-- The points are the observations other than the immediate failures. -/
theorem isPoint_iff {d : Cmd Z} : IsPoint d ↔ ∃ x ∉ lowerClosure Z, d = principal x := by
  refine ⟨fun hd => ?_, fun ⟨x, hx, e⟩ => e ▸ isPoint_principal hx⟩
  obtain ⟨_, ⟨x, ⟨hxd, hxz⟩, rfl⟩, hdc⟩ :=
    hd ((fun x => (principal x : Cmd Z)) '' {x | x ∈ d.carrier ∧ x ∉ lowerClosure Z}) (by
      intro y hy
      rw [carrier_sSup, SetLike.mem_coe, LowerSet.mem_sup_iff, LowerSet.mem_iSup₂_iff]
      by_cases hz : y ∈ lowerClosure Z
      · exact Or.inl hz
      · exact Or.inr ⟨_, ⟨y, ⟨hy, hz⟩, rfl⟩, mem_principal y⟩)
  exact ⟨x, hxz, le_antisymm hdc (principal_le hxd)⟩

end Cmd

variable {S : Type}

/-- A finite run is the command of its completed observation. -/
theorem runCmd_eq_principal (s : S) (xs : List (Agent × S)) :
    (runCmd s xs : Cmd (Flagged.fails (Runs S Agent))) = principal (Run.completed s xs) :=
  le_antisymm (runCmd_le_principal s xs) (principal_le (completed_mem_runCmd s xs))

/-- A finite run is a point. -/
theorem isPoint_runCmd (s : S) (xs : List (Agent × S)) :
    IsPoint (runCmd s xs : Cmd (Flagged.fails (Runs S Agent))) := by
  rw [runCmd_eq_principal]
  refine Cmd.isPoint_principal fun h => ?_
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp h
  exact not_le_of_done (x := Run.completed s xs) rfl (by simp [Run.completed, Run.tgt_fin])
    (fun h => by cases h) (fun h => by cases h) hle

/-- Below a terminated finite observation, an observation that does not abort, or aborts only
by being infinite, is that observation. -/
theorem eq_completed_of_le {x : Flagged (Runs S Agent)} {s : S} {xs : List (Agent × S)}
    (hx : x ∈ (chaos : Cmd (Flagged.fails (Runs S Agent))).carrier)
    (h : Run.completed s xs ≤ x) : x = Run.completed s xs := by
  have hfin : tgt (Run.completed s xs).obs ≠ none := by simp [Run.completed, Run.tgt_fin]
  rcases Flagged.le_iff.mp h with e | ⟨e, -⟩ | ⟨e, hp⟩ | ⟨e, -⟩ | ⟨-, e⟩
  · exact e.symm
  · cases e
  · have hi : tgt x.obs = none := hx.resolve_left (not_not.mpr e)
    exact absurd ((hp.eq_of_tgt_none hi) ▸ hi) hfin
  · cases e
  · exact absurd e hfin

/-- A point that never aborts has at most one terminated run: one run, as a whole. -/
theorem completed_eq_of_mem_point {d : Cmd (Flagged.fails (Runs S Agent))} (hd : IsPoint d)
    (hc : d ≤ chaos) {s s' : S} {xs ys : List (Agent × S)} (h₁ : Run.completed s xs ∈ d.carrier)
    (h₂ : Run.completed s' ys ∈ d.carrier) : s = s' ∧ xs = ys := by
  obtain ⟨x, hxz, rfl⟩ := Cmd.isPoint_iff.mp hd
  have hxc : x ∈ (chaos : Cmd (Flagged.fails (Runs S Agent))).carrier := hc (Cmd.mem_principal x)
  have key {s : S} {xs : List (Agent × S)} (h : Run.completed s xs ∈ (Cmd.principal x :
      Cmd (Flagged.fails (Runs S Agent))).carrier) : x = Run.completed s xs := by
    obtain ⟨z, hz | hz, hle⟩ := mem_lowerClosure.mp h
    · rw [Set.mem_singleton_iff.mp hz] at hle
      exact eq_completed_of_le hxc hle
    · exact absurd (mem_lowerClosure.mpr ⟨z, hz, hle⟩) fun hb =>
        Cmd.isPoint_principal (Z := Flagged.fails (Runs S Agent)) hxz |>.ne_bot (by
          obtain ⟨_, ⟨o, rfl⟩, hle'⟩ := mem_lowerClosure.mp hb
          exact absurd hle' (not_le_of_done rfl (by simp [Run.completed, Run.tgt_fin])
            (fun h => by cases h) (fun h => by cases h)))
  have e := (key h₁).symm.trans (key h₂)
  simp only [Run.completed, Flagged.mk.injEq, Run.mk.injEq, Tail.fin.injEq] at e
  exact ⟨e.1.1, e.1.2⟩

/-- The model of runs, as a rely-guarantee algebra, is spatial. -/
example : Spatial (Cmd (Flagged.fails (Runs S Agent))) := inferInstance

/-- So a command over runs that can terminate has a point that can. -/
example (c : Cmd (Flagged.fails (Runs S Agent))) (h : Feasible c) :
    ∃ d, IsPoint d ∧ d ≤ c ∧ Feasible d ∧ ¬ d ≤ c ⨾ ⊥ :=
  Spatial.exists_point_of_feasible h

end Obs
