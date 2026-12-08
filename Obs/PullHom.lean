import Obs.IndexedObs
import RGAlgebra.Comp

/-!
# Pulling commands back is a map of command algebras

Pulling commands back along a map of states and labels onto the places
(`IndexedObs.pullHom`) preserves all joins, magic included (`IndexedObs.pull_map_bot`), `⨾`
(`IndexedObs.pull_map_seq`) and `nil` (`IndexedObs.pull_map_nil`). So it is a map of command
algebras, and carries programs along it (`RGAlgebra.Comp.map`). The map of states need not be
injective: this is how a program over `S'` runs over a larger state, or over a coupling of two
states, mapping onto `S'`.

It preserves all meets too, as the right adjoint of pushing forward (`Cmd.gc_push_pull`).
-/

namespace Obs

namespace IndexedObs

open Set

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] {S S' L L' : Type}

/-- Pulling commands back along a map of states and labels onto the places, as a map of command
algebras. -/
noncomputable def pullHom (h : S → S') (g : L → L')
    (hh : Function.Surjective (map (P := P) h g).obj) :
    RGAlgebra.SeqHom (Cmd (Flagged.fails (P S' L'))) (Cmd (Flagged.fails (P S L))) where
  toFun := Cmd.pull (Flagged.relabel (map (P := P) h g) hh)
  map_sSup' T := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [sSup_empty, pull_map_bot]
      simp
    · rw [Cmd.pull_sSup _ hT, sSup_image]
  map_seq' := pull_map_seq h g hh
  map_nil' := pull_map_nil h g hh

theorem pullHom_apply (h : S → S') (g : L → L')
    (hh : Function.Surjective (map (P := P) h g).obj) (c : Cmd (Flagged.fails (P S' L'))) :
    pullHom h g hh c = Cmd.pull (Flagged.relabel (map (P := P) h g) hh) c :=
  rfl

/-- And it preserves all meets, as the right adjoint of pushing forward. -/
theorem pullHom_sInf (h : S → S') (g : L → L')
    (hh : Function.Surjective (map (P := P) h g).obj) (T : Set (Cmd (Flagged.fails (P S' L')))) :
    pullHom h g hh (sInf T) = ⨅ c ∈ T, pullHom h g hh c :=
  (Cmd.gc_push_pull _).u_sInf

end IndexedObs

end Obs
