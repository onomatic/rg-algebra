import RGAlgebra.Basic

/-!
# Liberation laws, as a specification

Meinicke and Hayes axiomatise liberation `E_x` of a variable `x` on commands (the Isabelle
theories `General/Liberation.thy` and `AbstractAtomicTest/Sync_Liberation.thy` of the
rg-algebra development; numbers below are theirs). Here those laws are a *predicate* on a
function `E`, not axioms of the algebra: the aim is to construct a function from separation
logic, on encoded programs, and prove that it satisfies them.

* (19) `c ≤ E c`: liberation only adds behaviour.
* (20) `E (c ⊓ E d) = E c ⊓ E d`: the cylindric-algebra law, on commands.
* (22) `E` preserves arbitrary joins.
* (65) `E (c ⊗ E d) = E c ⊗ E d` for the synchronous operators `⊗ = ∥, ⋒`.

Law (21), that liberations of different variables commute, relates two functions and is left
out. Law (65) for `⊓` is (20).

## Main results

* `lib_bot`, `lib_top`, `lib_idem`, `lib_mono`, `lib_sup`, `lib_iSup` : the consequences
  derived in `Liberation.thy`.
* `lib_par_blind`, `lib_conj_blind` : a part already blind to `x` (`E d = d`) passes through
  liberation.
* `lib_pieces` : so a step encoded by its pieces, `⨆ v, X v ∥ Y v` with each `Y v` blind to
  `x`, liberates to `⨆ v, E (X v) ∥ Y v`. This is `RGAlgebra.libE_pieces` without the
  precision hypothesis: in this form, precision is part of what `E` is asked to satisfy.
-/

namespace RGAlgebra.Archive

open SeqAlgebra RelyGuaranteeAlgebra

variable {C : Type*} [RelyGuaranteeAlgebra C]

/-- `E` satisfies the Meinicke–Hayes laws of liberation. -/
structure IsLiberation (E : C → C) : Prop where
  /-- (19) Liberation only adds behaviour. -/
  le_lib (c : C) : c ≤ E c
  /-- (20) The cylindric-algebra law. -/
  lib_inf (c d : C) : E (c ⊓ E d) = E c ⊓ E d
  /-- (22) Liberation preserves joins. -/
  lib_sSup (S : Set C) : E (sSup S) = ⨆ c ∈ S, E c
  /-- (65) for parallel composition. -/
  lib_par (c d : C) : E (c ∥ E d) = E c ∥ E d
  /-- (65) for weak conjunction. -/
  lib_conj (c d : C) : E (c ⋒ E d) = E c ⋒ E d

namespace IsLiberation

variable {E : C → C} (hE : IsLiberation E)
include hE

theorem lib_bot : E ⊥ = ⊥ := by
  rw [← sSup_empty, hE.lib_sSup]
  simp

theorem lib_top : E ⊤ = ⊤ := top_le_iff.mp (hE.le_lib ⊤)

theorem lib_idem (c : C) : E (E c) = E c := by
  have := hE.lib_inf ⊤ c
  rwa [top_inf_eq, hE.lib_top, top_inf_eq] at this

theorem lib_mono {c d : C} (h : c ≤ d) : E c ≤ E d := by
  have hc : c ⊓ E d = c := inf_eq_left.mpr (h.trans (hE.le_lib d))
  have := hE.lib_inf c d
  rw [hc] at this
  rw [this]
  exact inf_le_right

theorem lib_iSup {ι : Sort*} (f : ι → C) : E (⨆ i, f i) = ⨆ i, E (f i) := by
  rw [iSup, hE.lib_sSup, iSup_range]

theorem lib_sup (c d : C) : E (c ⊔ d) = E c ⊔ E d := by
  rw [← sSup_pair, hE.lib_sSup, iSup_pair]

/-- A part blind to `x` passes through liberation. -/
theorem lib_par_blind (c : C) {d : C} (hd : E d = d) : E (c ∥ d) = E c ∥ d := by
  have := hE.lib_par c d
  rwa [hd] at this

theorem lib_conj_blind (c : C) {d : C} (hd : E d = d) : E (c ⋒ d) = E c ⋒ d := by
  have := hE.lib_conj c d
  rwa [hd] at this

/-- A step encoded by its pieces liberates piecewise: the `x`-pieces are liberated, and the
rest, blind to `x`, is kept. -/
theorem lib_pieces {ι : Sort*} (X Y : ι → C) (hY : ∀ v, E (Y v) = Y v) :
    E (⨆ v, X v ∥ Y v) = ⨆ v, E (X v) ∥ Y v := by
  rw [hE.lib_iSup]
  exact iSup_congr fun v => hE.lib_par_blind (X v) (hY v)

end IsLiberation

end RGAlgebra.Archive
