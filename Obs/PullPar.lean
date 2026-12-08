import Obs.Into

/-!
# Pulling back along maps of states commutes with `∥`

Parallel composition is a span convolution, `c ∥ d = ∃_m (p₁* c ⋒ p₂* d)`, over the labels.
Mapping states along `h` and mapping labels along the span commute, and the square they form
is a weak pullback (states along `h` against the identity, labels along the merge against the
identity). So it has Beck–Chevalley, and `h*` passes through `∃_m`. Then `h*` commutes with `⋒`
and with the projections, so it passes through the whole convolution (`Cmd.pull_restate_par`).

The same holds along any map of states, onto or not (`Cmd.pullMap_par`): there pulling back
commutes with `⋒` by prefix lifting alone (`Cmd.pullMap_conj`), and the square still has
Beck–Chevalley, since its other leg, the merge, is onto.

So commands over observations indexed by states form a presheaf of algebras with `⋒` and `∥`:
pulling back along every map of states preserves both.
-/

namespace Obs

open Set SeqObs Flagged IndexedObs Indexed

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] {S S' : Type}

namespace Cmd

/-- Mapping states commutes with mapping labels. -/
theorem map_rel {L L' : Type} (h : S → S') (g : L → L') (x : Flagged (P S L)) :
    rel (P := P S') g (Flagged.map (map h id) x) = Flagged.map (map h id) (rel (P := P S) g x) := by
  refine Flagged.ext ?_ rfl
  change map id g (map h id x.obs) = map h id (map id g x.obs)
  rw [map_map, map_map]
  rfl

theorem restate_rel {L L' : Type} (h : S → S') (hh : Function.Surjective h) (g : L → L')
    (x : Flagged (P S L)) :
    rel (P := P S') g (restate h hh L x) = restate h hh L' (rel (P := P S) g x) :=
  map_rel h g x

/-- Pulling back along a map of states onto commutes with `∥`. -/
theorem pull_restate_par (h : S → S') (hh : Function.Surjective h)
    (c d : Cmd (Flagged.fails (P S' Agent))) :
    pull (restate h hh Agent) (par (span (P S')) c d) =
      par (span (P S)) (pull (restate h hh Agent) c) (pull (restate h hh Agent) d) := by
  have hproj (g : Agent2 → Agent) (e : Cmd (Flagged.fails (P S' Agent))) :
      pull (restate h hh Agent2) (pull (rel (P := P S') g) e) =
        pull (rel (P := P S) g) (pull (restate h hh Agent) e) := by
    rw [← pull_comp, ← pull_comp]
    exact pull_congr (fun x => restate_rel h hh g x) e
  rw [par, par]
  dsimp only [span]
  rw [pull_push (f' := rel (P := P S) Agent2.merge) (g' := restate h hh Agent2)
      (fun x => restate_rel h hh Agent2.merge x)
      (beckChevalley_map (fun _ z e => ⟨z, e.symm, rfl⟩) (fun a _ e => ⟨a, rfl, e⟩)
        Function.surjective_id (by decide)),
    pull_conj _ (resp_restate hh) (wlift_restate hh)]
  exact congrArg _ (congrArg₂ _ (hproj _ c) (hproj _ d))

/-- Pulling back along any map of states, onto or not, commutes with `∥`. -/
theorem pullMap_par (h : S → S') (c d : Cmd (Flagged.fails (P S' Agent))) :
    pullMap (map h id) (par (span (P S')) c d) =
      par (span (P S)) (pullMap (map h id) c) (pullMap (map h id) d) := by
  have hproj (g : Agent2 → Agent) (e : Cmd (Flagged.fails (P S' Agent))) :
      pullMap (map h id) (pull (rel (P := P S') g) e) =
        pull (rel (P := P S) g) (pullMap (map h id) e) :=
    Cmd.ext (SetLike.ext fun x => by
      change rel g (Flagged.map (map h id) x) ∈ e.carrier ↔
        Flagged.map (map h id) (rel g x) ∈ e.carrier
      rw [map_rel])
  have hbc (X : Cmd (Flagged.fails (P S' Agent2))) :
      pullMap (map h id) (push (rel (P := P S') Agent2.merge) X) =
        push (rel (P := P S) Agent2.merge) (pullMap (map h id) X) :=
    Cmd.ext ((pull_push_iff (Flagged.map_mono _) (Flagged.map_mono _)
      (fun x => map_rel h Agent2.merge x)).mpr
      (beckChevalley_map (fun _ z e => ⟨z, e.symm, rfl⟩) (fun a _ e => ⟨a, rfl, e⟩)
        Function.surjective_id (by decide)) X.carrier)
  rw [par, par]
  dsimp only [span]
  rw [hbc, pullMap_conj (prefixLift h id), hproj, hproj]

end Cmd

end Obs
