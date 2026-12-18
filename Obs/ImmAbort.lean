import Obs.IndexedObs
import Obs.FlagConj
import Obs.Tests
import Obs.RGA
import RGAlgebra.ImmAbort

/-!
# Immediate aborts are a test followed by abort

Conjoined with magic, a command keeps only where it aborts at once: `c ⋒ ⊥`. For observations
indexed by states, that is abort from the states where `c` aborts on the spot, every observation
from such a state included, since an abort there is above all of them. So `c ⋒ ⊥` is
complemented, its complement being everything from the other states
(`Cmd.isComplemented_conj_bot`): in the bi-Heyting algebra of commands, its boundary
`c ⋒ ⊥ ⊓ ￢(c ⋒ ⊥)` is magic, the law `RGAlgebra.ImmediateAborts` (`Cmd.instImmediateAborts`).
-/

namespace Obs

open Set SeqObs Flagged

namespace Cmd

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] {S L : Type}

/-- Only units pass through magic. -/
theorem eq_unit_of_passes_bot {p : P S L}
    (h : (⟨p, .fail⟩ : Flagged (P S L)) ∈ lowerClosure (Flagged.fails (P S L))) :
    p = unit (src p) := by
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp h
  have hp : p = unit o := by
    rcases le_iff.mp hle with e | ⟨-, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
    · exact congrArg Flagged.obs e
    · exact IndexedObs.prefix_unit hp
    · cases e
    · cases e
    · change p = unit o at e
      rw [e] at hi
      simp [tgt_unit] at hi
  rw [hp, src_unit]

/-- Everything from the states where `c` does not abort at once. -/
def notAbortingAt (c : Cmd (Flagged.fails (P S L))) : Cmd (Flagged.fails (P S L)) where
  carrier := ⟨{x | x ∈ lowerClosure (Flagged.fails (P S L)) ∨
      (⟨unit (src x.obs), .abort⟩ : Flagged (P S L)) ∉ c.carrier}, fun a b hba ha => by
    rcases ha with ha | ha
    · exact Or.inl ((lowerClosure _).lower hba ha)
    · exact Or.inr (by rw [src_eq_of_le hba]; exact ha)⟩
  fails _ hz := Or.inl (subset_lowerClosure hz)

/-- **A command's immediate aborts are complemented.** -/
theorem isCompl_conj_bot (c : Cmd (Flagged.fails (P S L))) : IsCompl (c ⋒ ⊥) (notAbortingAt c) := by
  constructor
  · rw [disjoint_iff]
    refine le_antisymm (fun x ⟨hx, hx'⟩ => ?_) bot_le
    change x ∈ lowerClosure _
    rcases mem_conj.mp hx with ⟨-, hb⟩ | ⟨p, hk, hxp⟩
    · exact hb
    · rcases hx' with hx' | hx'
      · exact hx'
      rcases hk with ⟨ha, hb⟩ | ⟨-, hb⟩
      · have hp := eq_unit_of_passes_bot hb
        rw [src_eq_of_le hxp] at hx'
        exact absurd (by rw [← hp]; exact ha) hx'
      · exact absurd hb (not_mem_bot_of_abort rfl)
  · rw [codisjoint_iff]
    refine le_antisymm le_top fun x _ => ?_
    by_cases ha : (⟨unit (src x.obs), .abort⟩ : Flagged (P S L)) ∈ c.carrier
    · refine Or.inl (mem_conj.mpr (Or.inr ⟨unit (src x.obs), Or.inl ⟨ha, ?_⟩,
        le_of_abort rfl (unit_prefix _)⟩))
      exact subset_lowerClosure ⟨src x.obs, rfl⟩
    · exact Or.inr (Or.inr ha)

theorem isComplemented_conj_bot (c : Cmd (Flagged.fails (P S L))) : IsComplemented (c ⋒ ⊥) :=
  ⟨_, isCompl_conj_bot c⟩

/-- Runs satisfy the law: immediate aborts have no boundary. -/
instance instImmediateAborts : RGAlgebra.ImmediateAborts (Cmd (Flagged.fails (P S Agent))) :=
  ⟨fun c => (RGAlgebra.boundary_eq_bot_iff _).mpr (isComplemented_conj_bot c)⟩

end Cmd

end Obs
