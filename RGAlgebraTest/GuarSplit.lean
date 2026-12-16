import Obs.GuarSplit
import Obs.Swap
import Obs.StepSub
import Obs.Presheaf
import RGAlgebra.Presheaf.Keep

/-!
# Commands that unfold step by step distribute over sequential composition, on runs

Weak conjunction does not distribute over `⨾` in general, and the rely-guarantee axioms give only
the lax direction. A guarantee does in the runs model (`Obs.Cmd.guar_conj_seq`): a run whose
program steps keep to `g` splits, wherever the first part ends, into two such runs. So a
guarantee imposed on a sequence is imposed on each part, and runs have the mixin
`RGAlgebra.GuarSeq`. Runs also have the swap of the program and the environment
(`RGAlgebra.Swap`), so a constraint on the environment's steps splits too. In runs any solution
of a step-by-step unfolding splits, such as finitely many steps (`Obs.Cmd.unfold_conj_seq_le`).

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

/-- Runs have the mixins. -/
example : GuarSeq K ℕ := inferInstance

noncomputable example : Swap K ℕ := inferInstance

noncomputable example : Subsystems K ℕ := inferInstance

/-- The environment never decreasing the counter, from the subsystems: restricting to the runs
whose environment steps never decrease it, and including back. -/
example (c d : K) :
    iter (atom Set.univ {x : ℕ × ℕ | x.1 ≤ x.2}) ⋒ (c ⨾ d) =
      (iter (atom Set.univ {x : ℕ × ℕ | x.1 ≤ x.2}) ⋒ c) ⨾
        (iter (atom Set.univ {x : ℕ × ℕ | x.1 ≤ x.2}) ⋒ d) :=
  Subsystems.iter_atom_conj_seq _ _ c d

/-- The environment never decreasing the counter, imposed on a sequence, is imposed on each
part. -/
example (c d : K) :
    iter (atom Set.univ {x : ℕ × ℕ | x.1 ≤ x.2}) ⋒ (c ⨾ d) =
      (iter (atom Set.univ {x : ℕ × ℕ | x.1 ≤ x.2}) ⋒ c) ⨾
        (iter (atom Set.univ {x : ℕ × ℕ | x.1 ≤ x.2}) ⋒ d) :=
  iter_atom_conj_seq _ _ c d

/-- Any solution of the unfolding, not only the greatest: finitely many steps, each keeping
to `g`. -/
example (g : Set (ℕ × ℕ)) (c d : K) :
    fiter (atom g Set.univ) ⋒ (c ⨾ d) ≤
      (fiter (atom g Set.univ) ⋒ c) ⨾ (fiter (atom g Set.univ) ⋒ d) :=
  Cmd.unfold_conj_seq_le (by rw [← Cmd.atom_eq_stepsCmd]; exact fiter_unfold _) c d

/-- Commands over runs of any state. -/
abbrev KS (σ : Type) := Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))

/-- An increment of the counter, run on the counter paired with a flag that its steps keep, is
the increment that keeps the flag. -/
example :
    Comp.map (keep (K := KS) Prod.fst
        {x : (ℕ × Bool) × (ℕ × Bool) | x.1.2 = x.2.2}) (Comp.atomic fun n : ℕ => ((), n + 1)) ≤
      Comp.atomic fun s : ℕ × Bool => ((), (s.1 + 1, s.2)) := by
  refine map_keep_atomic_le _ _ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ ⟨hb, ha⟩
    simp only [mem_relPre, Set.mem_diagonal_iff] at ha
    simp only [Set.mem_ofPred_eq] at hb
    simp [ha, hb]
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hb u h
    simp only [Set.mem_ofPred_eq] at hb
    simp only [Prod.mk.injEq] at h
    simp [h.2, hb]

end RGAlgebraTest.GuarSplit
