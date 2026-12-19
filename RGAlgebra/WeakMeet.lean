import RGAlgebra.Presheaf.Labels

/-!
# Weak meets of any set of commands

Weak conjunction is commutative, associative and idempotent, so it is the meet of an order: `x`
is below `c` when `x ⋒ c = x`, the weak order, in which an abort sits below what passes through
it. That order is stated with `⋒` alone, so asking it to be complete adds no operator: every set
of commands has a greatest lower bound in it (`IsWeakGLB`), the weak meet of the set. With
choice is monotone in the refinement order too (`WeakComplete`); runs have both
(`Obs.Cmd.instWeakComplete`).

The weak meet of a set (`sConj`) is unique, and the rest is lattice theory: it is `chaos` for no
commands, `⋒` folded over the set (`sConj_insert`), so `⋒` for two (`sConj_pair`), it turns
unions into `⋒` (`sConj_union`), and it aborts when a member does (`sConj_eq_top`).

## Main definitions

* `ConjAlgebra.IsWeakGLB S m` : `m` is the greatest lower bound of `S` in the weak order.
* `WeakComplete C` : every set has one, monotone in `≤`.
* `ConjAlgebra.sConj S` : the weak meet of `S`.

## Main results

* `sConj_empty`, `sConj_insert`, `sConj_singleton`, `sConj_pair`, `sConj_union`.
* `sConj_conj_of_mem`, `conj_sConj_of_forall` : the greatest lower bound.
* `sConj_range_mono`, `sConj_eq_top`, `sConj_image`.
-/

namespace RGAlgebra

open Set ConjAlgebra

namespace ConjAlgebra

variable {C : Type*} [ConjAlgebra C]

/-- `m` is the greatest lower bound of `S` in the weak order, where `x` is below `c` when
`x ⋒ c = x`. -/
def IsWeakGLB (S : Set C) (m : C) : Prop :=
  (∀ c ∈ S, m ⋒ c = m) ∧ ∀ x, (∀ c ∈ S, x ⋒ c = x) → x ⋒ m = x

end ConjAlgebra

/-- **Every set of commands has a weak meet**: a greatest lower bound in the weak order, which
is stated with `⋒` alone. Weak meets are monotone in the refinement order, member by member. -/
class WeakComplete (C : Type*) [ConjAlgebra C] : Prop where
  exists_isWeakGLB (S : Set C) : ∃ m, IsWeakGLB S m
  isWeakGLB_mono {ι : Type} {a b : ι → C} {m n : C} (h : ∀ i, a i ≤ b i) :
    IsWeakGLB (range a) m → IsWeakGLB (range b) n → m ≤ n

namespace ConjAlgebra

variable {C : Type*} [ConjAlgebra C] {S T : Set C} {m n : C}

/-- A greatest lower bound is unique. -/
theorem IsWeakGLB.unique (hm : IsWeakGLB S m) (hn : IsWeakGLB S n) : m = n := by
  have h₁ : m ⋒ n = m := hn.2 m hm.1
  have h₂ : n ⋒ m = n := hm.2 n hn.1
  rw [← h₁, conj_comm, h₂]

theorem isWeakGLB_empty : IsWeakGLB (∅ : Set C) chaos :=
  ⟨fun _ h => h.elim, fun x _ => by rw [conj_comm, chaos_conj]⟩

theorem IsWeakGLB.insert (c : C) (hm : IsWeakGLB S m) : IsWeakGLB (insert c S) (c ⋒ m) := by
  refine ⟨fun d hd => ?_, fun x hx => ?_⟩
  · rcases mem_insert_iff.mp hd with rfl | hd
    · rw [conj_assoc, conj_comm m, ← conj_assoc, conj_idem]
    · rw [conj_assoc, hm.1 d hd]
  · rw [← conj_assoc, hx c (mem_insert c S),
      hm.2 x fun d hd => hx d (mem_insert_of_mem c hd)]

theorem IsWeakGLB.union (hm : IsWeakGLB S m) (hn : IsWeakGLB T n) : IsWeakGLB (S ∪ T) (m ⋒ n) := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · rcases hc with hc | hc
    · rw [conj_assoc, conj_comm n, ← conj_assoc, hm.1 c hc]
    · rw [conj_assoc, hn.1 c hc]
  · rw [← conj_assoc, hm.2 x fun c hc => hx c (Or.inl hc), hn.2 x fun c hc => hx c (Or.inr hc)]

/-- A bijection that preserves `⋒` preserves weak meets. -/
theorem IsWeakGLB.image {D : Type*} [ConjAlgebra D] {φ : C → D} (hφ : Function.Bijective φ)
    (hc : ∀ a b, φ (a ⋒ b) = φ a ⋒ φ b) (hm : IsWeakGLB S m) : IsWeakGLB (φ '' S) (φ m) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rintro _ ⟨c, hcS, rfl⟩
    rw [← hc, hm.1 c hcS]
  · obtain ⟨y, rfl⟩ := hφ.2 x
    have hy : y ⋒ m = y := hm.2 y fun c hcS => hφ.1 (by rw [hc, hx _ ⟨c, hcS, rfl⟩])
    rw [← hc, hy]

variable [WeakComplete C]

/-- The weak meet of a set of commands: its greatest lower bound in the weak order. -/
noncomputable def sConj (S : Set C) : C := Classical.choose (WeakComplete.exists_isWeakGLB S)

theorem isWeakGLB_sConj (S : Set C) : IsWeakGLB S (sConj S) :=
  Classical.choose_spec (WeakComplete.exists_isWeakGLB S)

theorem sConj_eq (h : IsWeakGLB S m) : sConj S = m := (isWeakGLB_sConj S).unique h

/-- Below every member, in the weak order. -/
theorem sConj_conj_of_mem {c : C} (hc : c ∈ S) : sConj S ⋒ c = sConj S :=
  (isWeakGLB_sConj S).1 c hc

/-- Above everything below every member, in the weak order. -/
theorem conj_sConj_of_forall {x : C} (h : ∀ c ∈ S, x ⋒ c = x) : x ⋒ sConj S = x :=
  (isWeakGLB_sConj S).2 x h

/-- Of no commands: chaos. -/
theorem sConj_empty : sConj (∅ : Set C) = chaos := sConj_eq isWeakGLB_empty

/-- **`⋒` folded over the set.** -/
theorem sConj_insert (c : C) (S : Set C) : sConj (insert c S) = c ⋒ sConj S :=
  sConj_eq ((isWeakGLB_sConj S).insert c)

theorem sConj_singleton (c : C) : sConj {c} = c := by
  rw [← insert_empty_eq, sConj_insert, sConj_empty, conj_comm, chaos_conj]

/-- Of two commands: `⋒`. -/
theorem sConj_pair (c d : C) : sConj {c, d} = c ⋒ d := by
  rw [sConj_insert, sConj_singleton]

theorem sConj_union (S T : Set C) : sConj (S ∪ T) = sConj S ⋒ sConj T :=
  sConj_eq ((isWeakGLB_sConj S).union (isWeakGLB_sConj T))

theorem sConj_range_mono {ι : Type} {a b : ι → C} (h : ∀ i, a i ≤ b i) :
    sConj (range a) ≤ sConj (range b) :=
  WeakComplete.isWeakGLB_mono h (isWeakGLB_sConj _) (isWeakGLB_sConj _)

/-- A bijection that preserves `⋒` preserves weak meets. -/
theorem sConj_image {D : Type*} [ConjAlgebra D] [WeakComplete D] {φ : C → D}
    (hφ : Function.Bijective φ) (hc : ∀ a b, φ (a ⋒ b) = φ a ⋒ φ b) (S : Set C) :
    sConj (φ '' S) = φ (sConj S) :=
  sConj_eq ((isWeakGLB_sConj S).image hφ hc)

/-- A member aborting aborts the weak meet. -/
theorem sConj_eq_top (h : (⊤ : C) ∈ S) : sConj S = ⊤ := by
  rw [← insert_eq_of_mem h, sConj_insert, conj_comm, conj_abort]

end ConjAlgebra

end RGAlgebra
