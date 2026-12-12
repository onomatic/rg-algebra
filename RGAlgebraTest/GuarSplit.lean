import Obs.GuarSplit
import Obs.StateMaps

/-!
# A guarantee distributes over sequential composition, on runs

Weak conjunction does not distribute over `⨾` in general, and the rely-guarantee axioms give only
the lax direction. For a guarantee it is an equation in the runs model (`Obs.Cmd.guar_conj_seq`):
a run whose program steps keep to `g` splits, wherever the first part ends, into two such runs.
So a guarantee imposed on a sequence is imposed on each part, and runs have the mixin
`RGAlgebra.GuarSeq`.

With it, a program over a counter runs on a counter paired with a flag, its steps keeping the
flag (`RGAlgebra.keep`): an atomic increment becomes the increment that keeps the flag.
-/

namespace RGAlgebraTest.GuarSplit

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Obs

/-- Commands over runs of a counter. -/
abbrev K := Obs.Cmd (Obs.Flagged.fails (Obs.Runs ℕ Obs.Agent))

/-- Hayes and Meinicke's law, for runs. -/
example (g : Set (ℕ × ℕ)) (c d : K) : guar g ⋒ (c ⨾ d) = (guar g ⋒ c) ⨾ (guar g ⋒ d) :=
  Cmd.guar_conj_seq g c d

/-- Never decreasing the counter, imposed on three commands in sequence, is imposed on each. -/
example (c d e : K) :
    guar {x : ℕ × ℕ | x.1 ≤ x.2} ⋒ (c ⨾ d ⨾ e) =
      (guar {x : ℕ × ℕ | x.1 ≤ x.2} ⋒ c) ⨾ (guar {x : ℕ × ℕ | x.1 ≤ x.2} ⋒ d) ⨾
        (guar {x : ℕ × ℕ | x.1 ≤ x.2} ⋒ e) :=
  (Cmd.guar_conj_seq _ (c ⨾ d) e).trans (congrArg (· ⨾ _) (Cmd.guar_conj_seq _ c d))

/-- Runs have the mixin. -/
example : GuarSeq K ℕ := inferInstance

/-- Commands over runs of any state. -/
abbrev KS (σ : Type) := Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))

/-- An increment of the counter, run on the counter paired with a flag that its steps keep, is
the increment that keeps the flag. -/
example :
    Comp.map (keep (K := KS) Prod.fst Prod.fst_surjective
        {x : (ℕ × Bool) × (ℕ × Bool) | x.1.2 = x.2.2}) (Comp.atomic fun n : ℕ => ((), n + 1)) ≤
      Comp.atomic fun s : ℕ × Bool => ((), (s.1 + 1, s.2)) := by
  refine map_keep_atomic_le _ _ _ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ ⟨hb, ha⟩
    simp only [mem_relPre, Set.mem_diagonal_iff] at ha
    simp only [Set.mem_ofPred_eq] at hb
    simp [ha, hb]
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hb u h
    simp only [Set.mem_ofPred_eq] at hb
    simp only [Prod.mk.injEq] at h
    simp [h.2, hb]

end RGAlgebraTest.GuarSplit
