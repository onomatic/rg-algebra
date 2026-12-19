import RGAlgebra.AbortSplit
import RGAlgebra.IterSync

/-!
# Immediate aborts, and guarantees with aborts

Commands form a bi-Heyting algebra (`SeqAlgebra` is completely distributive), with co-negation
`￢c`, the least command whose join with `c` is everything, and boundary `c ⊓ ￢c`. A command
has no boundary exactly when it is complemented (`boundary_eq_bot_iff`). Abort from the states
of a test is one (`isCompl_test_seq_top`): its complement is abort from the others.

Conjoined with magic, a command keeps only where it aborts at once: `c ⋒ ⊥`. The law here is
that this has no boundary (`ImmediateAborts`): where a command aborts at once is a set of states,
and from those it aborts whatever happens, so `c ⋒ ⊥` is complemented, by abort from the other
states. In models with states it is abort from the states where `c` aborts on the spot, and
runs satisfy it (`Obs.Cmd.instImmediateAborts`). It is what lets such an abort be moved to any
state over the same one along a map of states (`RGAlgebra.Presheaf`).

## Guarantees with aborts

`Guarantees g c`, written `c ⊩ guar g`, says that every step `c` takes before it aborts is in
`g`: `c ≤ guar g ⋒ c`.
Weak conjunction keeps the aborts of `c`, so this says nothing of where `c` aborts, only of the
steps before. Guarantees hold of tests, assertions and atoms, are kept by `⊔`, `⨾` and `∥`
(`Guarantees.par`, by exchanging `∥` and `⋒`), and follow from a split into what a command does
without aborting and the runs after which it aborts, each within `guar g`
(`Guarantees.of_split`); splits follow loops.

## Main results

* `boundary_eq_bot_iff`, `isCompl_test_seq_top`.
* `ImmediateAborts`, `isComplemented_conj_bot`.
* `Guarantees` with `of_le`, `test`, `assert`, `atom`, `top`, `mono`, `sup`, `seq`, `par`,
  `of_split`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

section Boundary

variable {C : Type*} [RelyGuaranteeAlgebra C]

/-- In a bi-Heyting algebra, no boundary is being complemented. -/
theorem boundary_eq_bot_iff (c : C) : c ⊓ ￢c = ⊥ ↔ IsComplemented c :=
  ⟨fun h => ⟨￢c, disjoint_iff.mpr h, codisjoint_iff.mpr (sup_hnot_self c)⟩,
   fun ⟨_, hd⟩ => le_bot_iff.mp ((inf_le_inf_left c (hnot_le_iff_codisjoint_left.mpr
     hd.codisjoint.symm)).trans hd.disjoint.le_bot)⟩

variable {α : Type*} [Tests C (Set α)]

/-- Abort from the states of a test is complemented, by abort from the others. -/
theorem isCompl_test_seq_top (B : Set α) : IsCompl (τ B ⨾ ⊤ : C) (τ Bᶜ ⨾ ⊤) := by
  have hnil : (τ B ⊔ τ Bᶜ : C) = nil := by rw [← test_sup, sup_compl_eq_top, test_top]
  constructor
  · rw [disjoint_iff]
    set A := (τ B ⨾ ⊤ : C) ⊓ τ Bᶜ ⨾ ⊤
    have hA : A = τ B ⨾ A ⊔ τ Bᶜ ⨾ A := by rw [← seq_sup_left, hnil, nil_seq]
    have h1 : τ B ⨾ A ≤ ⊥ := (seq_mono_right _ inf_le_right).trans (by
      rw [← SeqAlgebra.seq_assoc, test_seq, inf_compl_eq_bot, test_bot, magic_seq])
    have h2 : τ Bᶜ ⨾ A ≤ ⊥ := (seq_mono_right _ inf_le_left).trans (by
      rw [← SeqAlgebra.seq_assoc, test_seq, compl_inf_eq_bot, test_bot, magic_seq])
    rw [hA]
    exact le_bot_iff.mp (sup_le h1 h2)
  · rw [codisjoint_iff, ← seq_sup_left, hnil, nil_seq]

end Boundary

/-- **Immediate aborts have no boundary.** Where a command aborts at once is a set of states,
from which it aborts whatever happens. -/
class ImmediateAborts (C : Type*) [RelyGuaranteeAlgebra C] : Prop where
  boundary_conj_bot (c : C) : (c ⋒ ⊥) ⊓ ￢(c ⋒ ⊥) = ⊥

theorem isComplemented_conj_bot {C : Type*} [RelyGuaranteeAlgebra C] [ImmediateAborts C]
    (c : C) : IsComplemented (c ⋒ ⊥) :=
  (boundary_eq_bot_iff _).mp (ImmediateAborts.boundary_conj_bot c)

/-! ### Guarantees with aborts -/

section Guarantees

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Every step `c` takes before it aborts is in `g`. -/
def Guarantees (g : Set (α × α)) (c : C) : Prop := c ≤ guar g ⋒ c

@[inherit_doc Guarantees] scoped syntax:50 term:51 " ⊩ " &"guar " term:max : term

macro_rules | `($c ⊩ guar $g) => `(Guarantees $g $c)

set_option hygiene false in
@[scoped app_unexpander Guarantees] meta def unexpandGuarantees : Lean.PrettyPrinter.Unexpander
  | `($_ $g $c) => `($c ⊩ guar $g)
  | _ => throw ()

theorem Guarantees.of_le {g : Set (α × α)} {c : C} (h : c ≤ guar g) : Guarantees g c :=
  le_conj h le_rfl

theorem Guarantees.mono {g g' : Set (α × α)} {c : C} (h : Guarantees g c) (hg : g ⊆ g') :
    Guarantees g' c :=
  h.trans (conj_mono (by rw [guar_eq_iter, guar_eq_iter]; exact iter_mono (atom_mono hg le_rfl))
    le_rfl)

theorem Guarantees.test (g : Set (α × α)) (p : Set α) : Guarantees g (τ p : C) :=
  .of_le ((test_le_nil _).trans (by rw [guar_eq_iter]; exact nil_le_iter _))

theorem Guarantees.atom {g gc rc : Set (α × α)} (h : gc ⊆ g) : Guarantees g (atom gc rc : C) :=
  .of_le (by
    rw [guar_eq_iter]
    exact (atom_mono h (Set.subset_univ _)).trans (le_iter_self _))

theorem Guarantees.top (g : Set (α × α)) : Guarantees g (⊤ : C) := by
  rw [Guarantees, conj_abort]

theorem Guarantees.sup {g : Set (α × α)} {c d : C} (hc : Guarantees g c)
    (hd : Guarantees g d) : Guarantees g (c ⊔ d) := by
  unfold Guarantees at *
  rw [conj_sup]
  exact sup_le_sup hc hd

theorem Guarantees.seq {g : Set (α × α)} {c d : C} (hc : Guarantees g c)
    (hd : Guarantees g d) : Guarantees g (c ⨾ d) :=
  (seq_mono hc hd).trans ((conj_seq_le _ _ _ _).trans
    (conj_mono (by rw [guar_eq_iter]; exact (iter_seq_iter _).le) le_rfl))

theorem Guarantees.assert (g : Set (α × α)) (p : Set α) :
    Guarantees g (RGAlgebra.assert p : C) :=
  (Guarantees.test g p).sup ((Guarantees.test g pᶜ).seq (.top g))

/-- Guarantees are kept by `∥`: each thread's steps are in `g`. -/
theorem Guarantees.par {g : Set (α × α)} {c d : C} (hc : Guarantees g c)
    (hd : Guarantees g d) : Guarantees g (c ∥ d) :=
  (par_mono hc hd).trans ((par_conj_exchange _ _ _ _).trans
    (conj_mono (guar_par_guar g).le le_rfl))

/-- A split into what a command does without aborting and the runs after which it aborts, each
within `guar g`, gives the guarantee. -/
theorem Guarantees.of_split {g : Set (α × α)} {c n a : C} (h : AbortSplit c n a)
    (hn : n ≤ guar g) (ha : a ≤ guar g) : Guarantees g c := by
  refine h.le.trans (sup_le ((le_conj hn le_rfl).trans (conj_mono le_rfl h.run_le)) ?_)
  calc a ⨾ ⊤ = (a ⋒ a) ⨾ (nil ⋒ ⊤) := by rw [conj_idem, conj_abort]
    _ ≤ (a ⨾ nil) ⋒ (a ⨾ ⊤) := conj_seq_le _ _ _ _
    _ ≤ guar g ⋒ c := conj_mono ((seq_nil a).le.trans ha) h.abort_le

end Guarantees

end RGAlgebra
