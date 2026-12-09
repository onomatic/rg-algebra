import RGAlgebra

/-!
# Rewriting at a pattern, in a monotone context

`grw_in` (`RGAlgebra.GrwIn`) on commands: the place chosen by a pattern among several
candidates, a theorem used forwards and backwards with its variables found from the place, a
replacement with the inequality it needs left or proved, a hypothesis rewritten forwards, and an
antitone position (the rely of a specification), where the inequality asked for is reversed.
-/

namespace GrwInTest

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

section Commands

variable {C : Type*} [RelyGuaranteeAlgebra C] (a b c d e X : C)

/-- `a` occurs twice; the pattern picks the one before `c`. -/
example (h : a ≤ b) (k : (a ⨾ d) ∥ (b ⨾ c) ≤ X) : (a ⨾ d) ∥ (a ⨾ c) ≤ X := by
  grw_in (_ ⨾ c) with seq_mono_left h c
  exact k

/-- A law at a chosen place, its variables found from the place. -/
example (k : e ⨾ ((c ⨾ a) ∥ (d ⨾ b)) ≤ X) : e ⨾ ((c ∥ d) ⨾ (a ∥ b)) ≤ X := by
  grw_in ((c ∥ d) ⨾ _) with seq_par_exchange
  exact k

/-- Backwards: the theorem's right side is matched, and replaced by its left side. -/
example (h : a ≤ d) (k : X ≤ c ⨾ (b ∥ a)) : X ≤ c ⨾ (d ∥ b) := by
  grw_in (d ∥ _) with ← (par_mono_right b h).trans (le_of_eq (par_comm _ _))
  exact k

/-- A replacement, with the inequality it needs left as a goal. -/
example (h : a ≤ b) (k : c ⨾ b ≤ X) : c ⨾ a ≤ X := by
  grw_in (c ⨾ _) => c ⨾ b
  · exact k
  · exact seq_mono_right c h

/-- A replacement, the inequality proved by a tactic. -/
example (h : a ≤ b) (k : c ⨾ (d ⋒ b) ≤ X) : c ⨾ (d ⋒ a) ≤ X := by
  grw_in (d ⋒ _) => d ⋒ b by exact conj_mono_right d h
  exact k

/-- In a hypothesis, forwards. -/
example (h : a ≤ b) (k : X ≤ c ⨾ a) : X ≤ c ⨾ b := by
  grw_in (c ⨾ _) => c ⨾ b at k by exact seq_mono_right c h
  exact k

/--
error: grw_in: no instance of the pattern
  c ∥ d
in
  c ≤ X
-/
#guard_msgs in
example (k : c ≤ X) : c ≤ X := by
  grw_in (c ∥ d) => d
  exact k

/-- A tag that unfolds to its argument. -/
@[reducible] def tag (_n : Nat) (x : C) : C := x

/-- The pattern's head is matched as written: `tag 2 _` does not match `tag 1 a`, though both
unfold to commands. -/
example (h : b ≤ d) (k : tag 1 a ⨾ tag 2 d ≤ X) : tag 1 a ⨾ tag 2 b ≤ X := by
  grw_in (tag 2 _) => tag 2 d
  · exact k
  · exact h

/-- The tagged occurrence is rewritten, not an earlier one equal to it by unfolding. -/
example (h : a ≤ d) (k : tag 1 a ⨾ tag 2 d ≤ X) : tag 1 a ⨾ tag 2 a ≤ X := by
  grw_in (tag 2 _) => tag 2 d
  · exact k
  · exact h

end Commands

section Specifications

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  (r r' g q : Set (α × α)) (X : C)

/-- The rely is antitone: replacing `r` by `r'` asks for `r' ⊆ r`. -/
example (h : r' ⊆ r) (k : rgt r' g q ≤ X) : (rgt r g q : C) ≤ X := by
  grw_in r => r'
  · exact k
  · exact h

end Specifications

end GrwInTest
