import RGAlgebra.CompLoop
import RGAlgebra.CompSpec

/-!
# Rules for Lean's own loops over programs

`while` and `repeat` elaborate to `forIn` over `Lean.Loop`. Over programs this is `Comp.loop`
(`Comp.instForInLoop`), the greatest solution of the loop's unfolding (`Comp.forIn_loop_unfold`),
including the runs that iterate forever.

With a variant, a loop meets a specification that one iteration steps to, by well-founded
induction (`Comp.loopForIn_le_spec`). At a continuation that does not decrease the variant, the
iteration only diverges, so what follows it does not matter (`Comp.bind_le_bind_of_ret`).
-/

namespace RGAlgebra

open SeqAlgebra

namespace Comp

variable {C : Type*} [SeqAlgebra C] [AbortSeq C] {β γ : Type}

omit [AbortSeq C] in
/-- A continuation matters only at the results its program returns other than by diverging. -/
theorem bind_le_bind_of_ret {m : Comp C β} {k k' : β → Comp C γ}
    (h : ∀ b, m.ret b = m.div ∨ k b ≤ k' b) : m >>= k ≤ m >>= k' := by
  refine le_def.mpr ⟨?_, fun g => ?_⟩
  · rw [bind_div, bind_div]
    refine sup_le le_sup_left (iSup_le fun b => ?_)
    rcases h b with e | hk
    · rw [e, div_seq]
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le b (seq_mono_right _ (le_def.mp hk).1))
  · rw [bind_ret, bind_ret]
    refine sup_le le_sup_left (iSup_le fun b => ?_)
    rcases h b with e | hk
    · rw [e, div_seq]
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le b (seq_mono_right _ ((le_def.mp hk).2 g)))

/-- A `while` or `repeat` loop meets a specification family that one iteration steps to: from
accumulator `b`, the rest of the loop returning `c` meets `S b c`. Every iteration that continues
decreases the variant `v`, or only diverges. -/
theorem loopForIn_le_spec {f : Unit → γ → Comp C (ForInStep γ)} {S : γ → γ → C} {v : γ → ℕ}
    (hdec : ∀ b b', ¬ v b' < v b → (f () b).ret (.yield b') = (f () b).div)
    (hstep : ∀ b, (f () b >>= fun r => match r with
        | .done b' => pure b'
        | .yield b' => spec (S b')) ≤ spec (S b))
    (b : γ) : forIn Lean.Loop.mk b f ≤ spec (S b) := by
  refine (measure v).wf.induction (C := fun b => forIn Lean.Loop.mk b f ≤ spec (S b)) b
    fun b ih => ?_
  rw [forIn_loop_unfold]
  refine (bind_le_bind_of_ret fun r => ?_).trans (hstep b)
  cases r with
  | done b' => exact Or.inr le_rfl
  | yield b' =>
    by_cases h : v b' < v b
    · exact Or.inr (ih b' h)
    · exact Or.inl (hdec b b' h)

end Comp

end RGAlgebra
