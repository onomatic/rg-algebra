import RGAlgebra.Feasible
import RGAlgebra.Model.Rel
import RGAlgebra.Model.Trivial
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Commands are sets of points

A *point* (`IsPoint`) is a command that, below a choice, is below one of its branches:
completely join-prime. In the model of runs it is one observation and what is below it (a run,
finished or not, or a prefix of one that fails or aborts); in the relational model, one pair of
states. A lattice is *spatial* (`Spatial`) if every command is the join of the points below it,
so that a refinement can be checked point by point (`Spatial.le_of_points`). This is not one of
the axioms of a rely-guarantee algebra; it is a mixin, so that results using it are marked.

It is what breaks a program into its runs: a point below a choice, a nondeterministic step or
an iteration, which are joins, is below one branch (`IsPoint.le_sup`, `IsPoint.le_iSup`), and a
command that can terminate has a point that can, and that no abort or divergence of the command
covers (`Spatial.exists_point_of_feasible`).

## What it excludes

Commands already form a completely distributive lattice. A completely distributive lattice is
spatial exactly when it is algebraic, and exactly when it is the lattice of lower sets of a
preorder, its points (Davey and Priestley, *Introduction to Lattices and Order*, on completely
distributive lattices). Every spatial lattice is algebraic here
(`Spatial.isCompactlyGenerated`), since points are compact. So the mixin excludes exactly the
models whose commands are not sets of behaviours closed downwards:

* quantitative and probabilistic models, such as commands valued in `[0,1]`, or sets of traces
  up to measure zero (what holds almost surely): these are atomless, with no points at all, as
  `[0,1]` has none;
* models in which some behaviour exists only as a limit, such as an infinite run in a model
  closed under limits of its finite prefixes. These are not excluded, but their points are the
  finite behaviours only, and an infinite run is the join of its prefixes. There, finite and
  infinite iteration coincide, and total correctness cannot be stated; the model of runs keeps
  infinite runs as points of their own for that reason.

Closing a model of behaviours under a relation (stuttering, mumbling, or any rule "if `x` is a
behaviour then so is `y`") keeps it spatial: its commands are the lower sets of a larger
preorder.

The models here are spatial: the model of runs (`Obs.Cmd.instSpatial`), the relational model
(`RelCmd.instSpatial`, as is every powerset, `Set.instSpatial`) and the trivial one.

## Main results

* `IsPoint.le_sup`, `IsPoint.le_iSup`, `IsPoint.ne_bot`, `IsPoint.isCompactElement`.
* `Spatial.le_of_points`, `Spatial.le_iff_points`, `Spatial.eq_sSup_points`.
* `Spatial.isCompactlyGenerated` : a spatial lattice is algebraic.
* `Spatial.exists_point_of_feasible` : a feasible command has a feasible point that no abort or
  divergence of it covers.
* `Spatial.exists_points_of_feasible_seq` : a terminating run of `c ⨾ e` is a run of `c`
  followed by a run of `e`.
* `IsPoint.split`, `IsPoint.le_seq`, `IsPoint.le_par`, `IsPoint.le_conj`, `IsPoint.le_fiter`,
  `IsPoint.le_iter` : a run of a composite is built from runs of its parts.
-/

namespace RGAlgebra

open SeqAlgebra RelyGuaranteeAlgebra

section Lattice

variable {C : Type*} [CompleteLattice C] {c d e : C}

/-- A point: below a choice, below one of its branches. -/
def IsPoint (d : C) : Prop := ∀ S : Set C, d ≤ sSup S → ∃ c ∈ S, d ≤ c

theorem IsPoint.ne_bot (h : IsPoint d) : d ≠ ⊥ := fun hd => by
  obtain ⟨_, hc, -⟩ := h ∅ (by rw [hd, sSup_empty])
  exact hc

theorem IsPoint.le_sup (h : IsPoint d) (hd : d ≤ c ⊔ e) : d ≤ c ∨ d ≤ e := by
  obtain ⟨x, hx, hdx⟩ := h {c, e} (by rwa [sSup_pair])
  rcases hx with rfl | rfl
  · exact Or.inl hdx
  · exact Or.inr hdx

theorem IsPoint.le_iSup {ι : Sort*} {f : ι → C} (h : IsPoint d) (hd : d ≤ ⨆ i, f i) :
    ∃ i, d ≤ f i := by
  obtain ⟨_, ⟨i, rfl⟩, hdx⟩ := h (Set.range f) hd
  exact ⟨i, hdx⟩

/-- A point is compact. -/
theorem IsPoint.isCompactElement (h : IsPoint d) : IsCompactElement d :=
  fun S _ _ _ hu hdu => h S (hdu.trans_eq (hu.unique (isLUB_sSup S)))

variable (C) in
/-- Every command is the join of the points below it. -/
class Spatial : Prop where
  /-- A refinement holds if it holds point by point. -/
  le_of_points {c e : C} : (∀ d, IsPoint d → d ≤ c → d ≤ e) → c ≤ e

namespace Spatial

variable [Spatial C]

theorem le_iff_points : c ≤ e ↔ ∀ d, IsPoint d → d ≤ c → d ≤ e :=
  ⟨fun h _ _ hd => hd.trans h, le_of_points⟩

theorem eq_sSup_points (c : C) : c = sSup {d | IsPoint d ∧ d ≤ c} :=
  le_antisymm (le_of_points fun _ hd hdc => le_sSup ⟨hd, hdc⟩) (sSup_le fun _ hd => hd.2)

/-- A spatial lattice is algebraic: every command is a join of compact ones. -/
instance (priority := 100) isCompactlyGenerated : IsCompactlyGenerated C :=
  ⟨fun c => ⟨{d | IsPoint d ∧ d ≤ c}, fun _ hd => hd.1.isCompactElement,
    by convert isLUB_sSup {d | IsPoint d ∧ d ≤ c}; exact eq_sSup_points c⟩⟩

end Spatial

end Lattice

/-- A command that can terminate has a point that can, and that no abort or divergence of the
command covers. -/
theorem Spatial.exists_point_of_feasible {C : Type*} [SeqAlgebra C] [Spatial C] {c : C}
    (h : ¬ c ≤ c ⨾ ⊥) : ∃ d, IsPoint d ∧ d ≤ c ∧ ¬ d ≤ d ⨾ ⊥ ∧ ¬ d ≤ c ⨾ ⊥ := by
  by_contra hn
  refine h (Spatial.le_of_points fun d hd hdc => ?_)
  by_cases hdd : d ≤ d ⨾ ⊥
  · exact hdd.trans (seq_mono_left hdc ⊥)
  · by_contra hdc'
    exact hn ⟨d, hd, hdc, hdd, hdc'⟩

/-! ### Splitting a point along a program

A point below a join is below one of its parts. Sequential composition, parallel composition and
weak conjunction distribute over nonempty joins in each argument, so a point below one is below
the operation applied to a point, or magic, below each argument (`IsPoint.split`): a run of
`c ⨾ e` is a run of `c` followed by a run of `e` (`IsPoint.le_seq`), and a run of `c ∥ e` comes
from a run of each thread (`IsPoint.le_par`). A run of a finite iteration is a run of finitely
many iterations (`IsPoint.le_fiter`), and a run of any iteration is that or a run of infinitely
many (`IsPoint.le_iter`). -/

section Split

variable {C : Type*} [CompleteLattice C] {c d e : C}

theorem IsPoint.le_biSup {β : Type*} {S : Set β} {f : β → C} (h : IsPoint d)
    (hd : d ≤ ⨆ x ∈ S, f x) : ∃ x ∈ S, d ≤ f x := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hdx⟩ := h (f '' S) (by rwa [sSup_image])
  exact ⟨x, hx, hdx⟩

variable [Spatial C]

/-- Every command is the join of the points below it and magic: a nonempty join. -/
theorem Spatial.sSup_points_or_bot (c : C) : sSup {p | (p = ⊥ ∨ IsPoint p) ∧ p ≤ c} = c :=
  le_antisymm (sSup_le fun _ h => h.2)
    (Spatial.le_of_points fun _ hd hdc => le_sSup ⟨Or.inr hd, hdc⟩)

/-- A point below an operation that distributes over nonempty joins in each argument is below
the operation applied to a point, or magic, below each argument. -/
theorem IsPoint.split (f : C → C → C)
    (hl : ∀ S : Set C, S.Nonempty → ∀ e, f (sSup S) e = ⨆ c ∈ S, f c e)
    (hr : ∀ c, ∀ S : Set C, S.Nonempty → f c (sSup S) = ⨆ e ∈ S, f c e)
    (hd : IsPoint d) (h : d ≤ f c e) :
    ∃ p q, (p = ⊥ ∨ IsPoint p) ∧ p ≤ c ∧ (q = ⊥ ∨ IsPoint q) ∧ q ≤ e ∧ d ≤ f p q := by
  have hne (x : C) : {p | (p = ⊥ ∨ IsPoint p) ∧ p ≤ x}.Nonempty := ⟨⊥, Or.inl rfl, bot_le⟩
  have h₁ : d ≤ ⨆ p ∈ {p | (p = ⊥ ∨ IsPoint p) ∧ p ≤ c}, f p e := by
    rw [← hl _ (hne c), Spatial.sSup_points_or_bot]
    exact h
  obtain ⟨p, hp, hdp⟩ := hd.le_biSup h₁
  have h₂ : d ≤ ⨆ q ∈ {q | (q = ⊥ ∨ IsPoint q) ∧ q ≤ e}, f p q := by
    rw [← hr p _ (hne e), Spatial.sSup_points_or_bot]
    exact hdp
  obtain ⟨q, hq, hdq⟩ := hd.le_biSup h₂
  exact ⟨p, q, hp.1, hp.2, hq.1, hq.2, hdq⟩

end Split

section SplitSeq

variable {C : Type*} [SeqAlgebra C] [Spatial C] {c d e : C}

/-- A run of `c ⨾ e` is a run of `c` followed by a run of `e`. -/
theorem IsPoint.le_seq (hd : IsPoint d) (h : d ≤ c ⨾ e) :
    ∃ p q, (p = ⊥ ∨ IsPoint p) ∧ p ≤ c ∧ (q = ⊥ ∨ IsPoint q) ∧ q ≤ e ∧ d ≤ p ⨾ q :=
  hd.split (· ⨾ ·) (fun S _ e => sSup_seq S e) (fun c _ hS => seq_sSup c hS) h

/-- A run of `c ⨾ e` that terminates, as no abort or divergence of `c ⨾ e` does, is a run of
`c` followed by a run of `e`, neither of them magic. -/
theorem Spatial.exists_points_of_feasible_seq (h : ¬ c ⨾ e ≤ c ⨾ e ⨾ ⊥) :
    ∃ d p q, IsPoint d ∧ IsPoint p ∧ IsPoint q ∧ p ≤ c ∧ q ≤ e ∧ d ≤ p ⨾ q ∧
      ¬ d ≤ d ⨾ ⊥ ∧ ¬ d ≤ c ⨾ e ⨾ ⊥ := by
  obtain ⟨d, hd, hdc, hdd, hdn⟩ := Spatial.exists_point_of_feasible h
  obtain ⟨p, q, hp, hpc, hq, hqe, hpq⟩ := hd.le_seq hdc
  rcases hp with rfl | hp
  · exact absurd (le_bot_iff.mp (hpq.trans_eq (magic_seq q))) hd.ne_bot
  rcases hq with rfl | hq
  · refine absurd (hpq.trans ?_) hdn
    calc p ⨾ ⊥ ≤ c ⨾ (e ⨾ ⊥) := seq_mono hpc bot_le
      _ = c ⨾ e ⨾ ⊥ := (SeqAlgebra.seq_assoc _ _ _).symm
  exact ⟨d, p, q, hd, hp, hq, hpc, hqe, hpq, hdd, hdn⟩

omit [Spatial C] in
/-- A run of a finite iteration is a run of finitely many iterations. -/
theorem IsPoint.le_fiter (hd : IsPoint d) (h : d ≤ fiter c) : ∃ n, d ≤ seqPow c n :=
  hd.le_iSup (h.trans_eq (fiter_eq_iSup c))

omit [Spatial C] in
/-- A run of an iteration is a run of finitely many iterations, or of infinitely many. -/
theorem IsPoint.le_iter (hd : IsPoint d) (h : d ≤ iter c) :
    (∃ n, d ≤ seqPow c n) ∨ d ≤ infiter c := by
  rw [iter_isolation] at h
  exact (hd.le_sup h).imp hd.le_fiter id

end SplitSeq

section SplitPar

variable {C : Type*} [RelyGuaranteeAlgebra C] [Spatial C] {c d e : C}

/-- A run of `c ∥ e` comes from a run of each thread. -/
theorem IsPoint.le_par (hd : IsPoint d) (h : d ≤ c ∥ e) :
    ∃ p q, (p = ⊥ ∨ IsPoint p) ∧ p ≤ c ∧ (q = ⊥ ∨ IsPoint q) ∧ q ≤ e ∧ d ≤ p ∥ q :=
  hd.split (· ∥ ·)
    (fun S hS e => by rw [par_comm, par_sSup e hS]; simp only [par_comm e])
    (fun c _ hS => par_sSup c hS) h

/-- A run of `c ⋒ e` comes from a run of each side. -/
theorem IsPoint.le_conj (hd : IsPoint d) (h : d ≤ c ⋒ e) :
    ∃ p q, (p = ⊥ ∨ IsPoint p) ∧ p ≤ c ∧ (q = ⊥ ∨ IsPoint q) ∧ q ≤ e ∧ d ≤ p ⋒ q :=
  hd.split (· ⋒ ·)
    (fun S hS e => by rw [conj_comm, conj_sSup e hS]; simp only [conj_comm e])
    (fun c _ hS => conj_sSup c hS) h

end SplitPar

/-! ### The relational and trivial models -/

/-- A powerset is spatial: its points are the singletons. -/
instance Set.instSpatial {β : Type*} : Spatial (Set β) where
  le_of_points {c e} h x hx := by
    have hpt : IsPoint ({x} : Set β) := fun S hS => by
      obtain ⟨c, hc, hxc⟩ := Set.mem_sUnion.mp (hS rfl)
      exact ⟨c, hc, Set.singleton_subset_iff.mpr hxc⟩
    exact h {x} hpt (Set.singleton_subset_iff.mpr hx) rfl

instance RelCmd.instSpatial {α : Type*} : Spatial (RelCmd α) :=
  inferInstanceAs (Spatial (Set (α × α)))

instance Unit.instSpatial : Spatial Unit := ⟨fun _ => le_rfl⟩

end RGAlgebra
