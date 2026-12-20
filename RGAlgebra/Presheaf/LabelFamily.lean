import RGAlgebra.WeakMeet

/-!
# Parallel composition of any family of threads

Parallel composition of two threads is a span over thread labels (`Labelled.par`). With weak
meets of any set (`WeakComplete`), the same span works for any family of threads `I`, finite or
not: over the labels `Option I`, with `none` the environment of all of them, thread `i` sees its
own steps as the program's and every other step as the environment's (`ThreadI.view`), and the
merge forgets which thread acted (`ThreadI.merge`):

    ∥ i, c i = merge_! (sConj {(view i)* (c i) | i})          (`Labelled.bigPar`).

It is `∥` for two threads (`bigPar_pair`), the thread for one (`bigPar_unique`), monotone
(`bigPar_mono`), aborts when one thread does (`bigPar_top`), and renaming the threads changes
nothing (`bigPar_equiv`). Grouping the threads in two
(`bigPar_sum`) needs one more law: pulling back along a map of labels onto preserves weak meets
of any set (`LabelledComplete`), as it does `⋒` (`Labelled.pull_conj`). The proof is that of
associativity from three threads: Beck–Chevalley through the labels of one group and one
other thread, `Option (I ⊕ Unit)`, then through those of both groups, and Frobenius at each.

Replication, infinitely many copies of a thread (`Labelled.rep`), is recursive `∥` that
recursion cannot define: `X = c ∥ X` is unguarded, so its greatest fixed point is abort
(`abort_par`), and its least has no behaviours when `c` cannot abort. Over `ℕ`, grouping one
copy apart gives the fixed point wanted (`rep_unfold`).

## Main definitions

* `ThreadI.view`, `ThreadI.merge` : each thread's view of a family's labels, and the merge.
* `LabelledComplete K` : pulling back along maps onto preserves weak meets.
* `Labelled.bigPar I c` : parallel composition of the family `c`.
* `Labelled.rep c` : infinitely many copies of `c` in parallel.

## Main results

* `bigPar_pair`, `bigPar_unique`, `bigPar_mono`, `bigPar_top`, `bigPar_equiv`.
* `bigPar_sum` : `∥` over `I ⊕ J` is `∥` over `I` beside `∥` over `J`.
* `bigPar_option` : one more thread beside the family.
* `rep_unfold` : `rep c = c ∥ rep c`.
-/

universe u

namespace RGAlgebra

open Set ConjAlgebra

namespace ThreadI

variable (I : Type)

/-- Thread `i`'s view of a family's labels: its own steps are the program's, every other the
environment's. -/
def view [DecidableEq I] (i : I) : Option I → Thread
  | some j => if j = i then .prog else .env
  | none => .env

/-- The merged view: any thread's step is the program's. -/
def merge : Option I → Thread
  | some _ => .prog
  | none => .env

end ThreadI

/-- **Pulling back along a map of labels onto preserves weak meets of any set**, as it does `⋒`
(`Labelled.pull_conj`). -/
class LabelledComplete (K : Type → Type u) [∀ L, ConjAlgebra (K L)] [∀ L, WeakComplete (K L)]
    [Labelled K] : Prop where
  pull_sConj {L L' : Type} (g : L → L') (hg : Function.Surjective g) (S : Set (K L')) :
    Labelled.pull g (sConj S) = sConj ((Labelled.pull g ·) '' S)

namespace ThreadI

theorem merge_surjective (I : Type) [Nonempty I] : Function.Surjective (merge I) := by
  rintro (_ | _)
  · exact ⟨some (Classical.arbitrary I), rfl⟩
  · exact ⟨none, rfl⟩

/-- Renaming the threads does not change what each sees. -/
theorem view_map {I J : Type} [DecidableEq I] [DecidableEq J] (e : J ≃ I) (j : J)
    (x : Option J) : view I (e j) (x.map e) = view J j x := by
  rcases x with _ | k
  · rfl
  · simp [view, e.apply_eq_iff_eq]

end ThreadI

namespace Labelled

variable {K : Type → Type u} [∀ L, ConjAlgebra (K L)] [Labelled K]

/-- Along a map with an inverse, pushing forward is pulling back along the inverse. -/
theorem push_eq_pull_inv {L L' : Type} {e : L → L'} {f : L' → L} (hfe : ∀ x, f (e x) = x)
    (hef : ∀ y, e (f y) = y) (c : K L) : push e c = pull f c := by
  refine le_antisymm ((gc e _ _).mpr ?_) ?_
  · rw [← pull_comp, pull_congr (f := f ∘ e) (g := id) hfe, pull_id]
  · calc pull f c ≤ pull f (pull e (push e c)) := pull_mono f ((gc e _ _).mp le_rfl)
      _ = push e c := by rw [← pull_comp, pull_congr (f := e ∘ f) (g := id) hef, pull_id]

/-- Along a map with an inverse, pushing forward undoes pulling back. -/
theorem push_pull_inv {L L' : Type} {e : L → L'} {f : L' → L} (hfe : ∀ x, f (e x) = x)
    (hef : ∀ y, e (f y) = y) (c : K L') : push e (pull e c) = c := by
  rw [push_eq_pull_inv hfe hef, ← pull_comp, pull_congr (f := e ∘ f) (g := id) hef, pull_id]

/-- Along a map with an inverse, pulling back along the inverse undoes pulling back. -/
theorem pull_pull_inv {L L' : Type} {e : L → L'} {f : L' → L} (hef : ∀ y, e (f y) = y)
    (c : K L') : pull f (pull e c) = c := by
  rw [← pull_comp, pull_congr (f := e ∘ f) (g := id) hef, pull_id]

variable [∀ L, WeakComplete (K L)]

/-- **Parallel composition of a family of threads**: view each command as its thread, take the
weak meet of all of them, and forget which thread acted. -/
noncomputable def bigPar (I : Type) [DecidableEq I] (c : I → K Thread) : K Thread :=
  push (ThreadI.merge I) (sConj (range fun i => pull (ThreadI.view I i) (c i)))

/-- The labels of a pair of threads, as those of the family over `Bool`. -/
def toThread2 : Option Bool → Thread2
  | some true => .left
  | some false => .right
  | none => .env

def ofThread2 : Thread2 → Option Bool
  | .left => some true
  | .right => some false
  | .env => none

/-- **For two threads, the parallel composition of the pair.** -/
theorem bigPar_pair (c d : K Thread) : bigPar Bool (fun b => cond b c d) = c ∥ d := by
  have hfe : ∀ x, ofThread2 (toThread2 x) = x := by rintro (_ | _ | _) <;> rfl
  have hef : ∀ y, toThread2 (ofThread2 y) = y := by decide
  have hr : (range fun b => pull (ThreadI.view Bool b) (cond b c d)) =
      {pull toThread2 (pull Thread2.fst c), pull toThread2 (pull Thread2.snd d)} := by
    rw [← pull_comp, ← pull_comp,
      pull_congr (f := Thread2.fst ∘ toThread2) (g := ThreadI.view Bool true)
        (by rintro (_ | _ | _) <;> rfl),
      pull_congr (f := Thread2.snd ∘ toThread2) (g := ThreadI.view Bool false)
        (by rintro (_ | _ | _) <;> rfl)]
    ext x
    simp only [mem_range, Bool.exists_bool, Bool.cond_false, Bool.cond_true, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
  rw [bigPar, hr, sConj_pair, ← pull_conj toThread2 (fun y => ⟨ofThread2 y, hef y⟩),
    push_congr (f := ThreadI.merge Bool) (g := Thread2.merge ∘ toThread2)
      (by rintro (_ | _ | _) <;> rfl),
    push_comp, push_pull_inv hfe hef]
  rfl

/-- **For one thread, the thread.** -/
theorem bigPar_unique (c : Unit → K Thread) : bigPar Unit c = c () := by
  let f : Thread → Option Unit
    | .prog => some ()
    | .env => none
  have hfe : ∀ x, f (ThreadI.merge Unit x) = x := by rintro (_ | ⟨⟨⟩⟩) <;> rfl
  have hef : ∀ y, ThreadI.merge Unit (f y) = y := by rintro (_ | _) <;> rfl
  have hv : ∀ x, ThreadI.view Unit () x = ThreadI.merge Unit x := by rintro (_ | ⟨⟨⟩⟩) <;> rfl
  have hr : (range fun i => pull (ThreadI.view Unit i) (c i)) =
      {pull (ThreadI.merge Unit) (c ())} := by
    ext x
    simp only [mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟩, rfl⟩
      exact pull_congr hv _
    · rintro rfl
      exact ⟨(), pull_congr hv _⟩
  rw [bigPar, hr, sConj_singleton]
  exact push_pull_inv hfe hef _

theorem bigPar_mono {I : Type} [DecidableEq I] {c d : I → K Thread} (h : ∀ i, c i ≤ d i) :
    bigPar I c ≤ bigPar I d :=
  push_mono _ (sConj_range_mono fun i => pull_mono _ (h i))

/-- **One thread aborting aborts them all.** -/
theorem bigPar_top {I : Type} [DecidableEq I] {c : I → K Thread} {i : I} (hi : c i = ⊤) :
    bigPar I c = ⊤ := by
  have : Nonempty I := ⟨i⟩
  have hmem : (⊤ : K (Option I)) ∈ range fun i => pull (ThreadI.view I i) (c i) :=
    ⟨i, by dsimp only; rw [hi, pull_top]⟩
  rw [bigPar, sConj_eq_top hmem]
  exact push_top _ (ThreadI.merge_surjective I)

/-- **Renaming the threads changes nothing.** -/
theorem bigPar_equiv {I J : Type} [DecidableEq I] [DecidableEq J] (e : J ≃ I)
    (c : I → K Thread) : bigPar J (c ∘ e) = bigPar I c := by
  have hfe : ∀ x : Option J, (x.map e).map e.symm = x := by rintro (_ | _) <;> simp
  have hef : ∀ y : Option I, (y.map e.symm).map e = y := by rintro (_ | _) <;> simp
  have hbij : Function.Bijective (pull (K := K) (Option.map e)) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨pull (Option.map e.symm), pull_pull_inv hef, pull_pull_inv hfe⟩
  have hk : ∀ j, pull (ThreadI.view J j) (c (e j)) =
      pull (Option.map e) (pull (ThreadI.view I (e j)) (c (e j))) := fun j => by
    rw [← pull_comp]
    exact (pull_congr (ThreadI.view_map e j) _).symm
  have hr : (range fun j => pull (ThreadI.view J j) ((c ∘ e) j)) =
      pull (Option.map e) '' range fun i => pull (ThreadI.view I i) (c i) := by
    ext x
    simp only [mem_range, mem_image, exists_exists_eq_and, Function.comp_apply]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, (hk j).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by rw [hk, e.apply_symm_apply]⟩
  rw [bigPar, bigPar, hr, sConj_image hbij (pull_conj _ fun y => ⟨_, hef y⟩),
    push_congr (f := ThreadI.merge J) (g := ThreadI.merge I ∘ Option.map e)
      (by rintro (_ | _) <;> rfl),
    push_comp, push_pull_inv hfe hef]

/-! ### Grouping the threads -/

section Sum

variable {I J : Type}

/-- The labels of one group and one other thread. -/
def groupL : Option (I ⊕ Unit) → Thread2
  | some (.inl _) => .left
  | some (.inr _) => .right
  | none => .env

/-- The first group's view of them. -/
def groupI : Option (I ⊕ Unit) → Option I
  | some (.inl i) => some i
  | _ => none

/-- Forget which thread of the second group acted. -/
def groupJ : Option (I ⊕ J) → Option (I ⊕ Unit)
  | some (.inl i) => some (.inl i)
  | some (.inr _) => some (.inr ())
  | none => none

/-- The second group's view of the labels of both. -/
def viewJ : Option (I ⊕ J) → Option J
  | some (.inr j) => some j
  | _ => none

/-- The first group's view of the labels of both. -/
def viewI : Option (I ⊕ J) → Option I
  | some (.inl i) => some i
  | _ => none

variable [DecidableEq I] [DecidableEq J]

theorem view_comp_viewI (i : I) (x : Option (I ⊕ J)) :
    ThreadI.view I i (viewI x) = ThreadI.view (I ⊕ J) (.inl i) x := by
  rcases x with _ | _ | _ <;> simp [ThreadI.view, viewI]

theorem view_comp_viewJ (j : J) (x : Option (I ⊕ J)) :
    ThreadI.view J j (viewJ x) = ThreadI.view (I ⊕ J) (.inr j) x := by
  rcases x with _ | _ | _ <;> simp [ThreadI.view, viewJ]

/-- The weak meet over a group, pulled back to the labels of both groups, is the weak meet of the
group's threads viewed there. -/
theorem pull_sConj_group [LabelledComplete K] {G : Type}
    (v : Option (I ⊕ J) → Option G) (hv : Function.Surjective v) [DecidableEq G] (c : G → K Thread)
    (w : G → I ⊕ J) (hw : ∀ g x, ThreadI.view G g (v x) = ThreadI.view (I ⊕ J) (w g) x) :
    pull v (sConj (range fun g => pull (ThreadI.view G g) (c g))) =
      sConj (range fun g => pull (ThreadI.view (I ⊕ J) (w g)) (c g)) := by
  rw [LabelledComplete.pull_sConj v hv, ← range_comp]
  refine congrArg (fun f => sConj (Set.range f)) (funext fun g => ?_)
  change pull v (pull (ThreadI.view G g) (c g)) = pull (ThreadI.view (I ⊕ J) (w g)) (c g)
  rw [← pull_comp]
  exact pull_congr (hw g) _

/-- **Grouping**: the threads of `I ⊕ J` in parallel are those of `I` beside those of `J`. -/
theorem bigPar_sum [LabelledComplete K] [Nonempty I] [Nonempty J] (c : I ⊕ J → K Thread) :
    bigPar (I ⊕ J) c = bigPar I (c ∘ Sum.inl) ∥ bigPar J (c ∘ Sum.inr) := by
  have hL : Function.Surjective (groupL (I := I)) := by
    rintro (_ | _ | _)
    · exact ⟨some (.inl (Classical.arbitrary I)), rfl⟩
    · exact ⟨some (.inr ()), rfl⟩
    · exact ⟨none, rfl⟩
  have hJ : Function.Surjective (groupJ (I := I) (J := J)) := by
    rintro (_ | _ | ⟨⟨⟩⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inl ‹_›), rfl⟩
    · exact ⟨some (.inr (Classical.arbitrary J)), rfl⟩
  have hvI : Function.Surjective (viewI (I := I) (J := J)) := by
    rintro (_ | i)
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inl i), rfl⟩
  have hvJ : Function.Surjective (viewJ (I := I) (J := J)) := by
    rintro (_ | j)
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inr j), rfl⟩
  rw [bigPar, bigPar, bigPar, par]
  set X := sConj (range fun i => pull (ThreadI.view I i) ((c ∘ Sum.inl) i))
  set Y := sConj (range fun j => pull (ThreadI.view J j) ((c ∘ Sum.inr) j))
  -- The left group's span, then the right's, through the labels of one group and one thread.
  have bc₁ : pull Thread2.fst (push (ThreadI.merge I) X) = push groupL (pull groupI X) :=
    pull_push (f := ThreadI.merge I) (g := Thread2.fst) (f' := groupL) (g' := groupI)
      (by rintro (_ | _ | _) <;> rfl)
      (by
        rintro (_ | i) (_ | _ | _) h <;> try cases h
        · exact ⟨some (.inr ()), rfl, rfl⟩
        · exact ⟨none, rfl, rfl⟩
        · exact ⟨some (.inl i), rfl, rfl⟩)
      hL X
  have bc₂ : pull (Thread2.snd ∘ groupL) (push (ThreadI.merge J) Y) =
      push groupJ (pull viewJ Y) :=
    pull_push (f := ThreadI.merge J) (g := Thread2.snd ∘ groupL) (f' := groupJ) (g' := viewJ)
      (by rintro (_ | _ | _) <;> rfl)
      (by
        rintro (_ | j) (_ | _ | ⟨⟨⟩⟩) h <;> try cases h
        · exact ⟨none, rfl, rfl⟩
        · exact ⟨some (.inl ‹_›), rfl, rfl⟩
        · exact ⟨some (.inr j), rfl, rfl⟩)
      hJ Y
  have hX : pull groupJ (pull groupI X) =
      sConj (range fun i => pull (ThreadI.view (I ⊕ J) (.inl i)) (c (.inl i))) := by
    rw [← pull_comp, pull_congr (f := groupI ∘ groupJ) (g := viewI)
      (by rintro (_ | _ | _) <;> rfl)]
    exact pull_sConj_group viewI hvI (c ∘ Sum.inl) Sum.inl view_comp_viewI
  have hY : pull viewJ Y =
      sConj (range fun j => pull (ThreadI.view (I ⊕ J) (.inr j)) (c (.inr j))) :=
    pull_sConj_group viewJ hvJ (c ∘ Sum.inr) Sum.inr view_comp_viewJ
  have hrange : (range fun k => pull (ThreadI.view (I ⊕ J) k) (c k)) =
      (range fun i => pull (ThreadI.view (I ⊕ J) (.inl i)) (c (.inl i))) ∪
        range fun j => pull (ThreadI.view (I ⊕ J) (.inr j)) (c (.inr j)) := by
    ext x
    simp only [mem_range, mem_union, Sum.exists]
  -- Frobenius at each group, then the merges compose.
  rw [bc₁, ← push_conj_pull groupL hL, ← pull_comp, bc₂, ConjAlgebra.conj_comm,
    ← push_conj_pull groupJ hJ, hX, hY, ConjAlgebra.conj_comm, ← sConj_union, ← hrange,
    ← push_comp, ← push_comp]
  exact push_congr (by rintro (_ | _ | _) <;> rfl) _

/-- **One more thread**: the threads of `Option I` are the new one beside those of `I`. -/
theorem bigPar_option [LabelledComplete K] [Nonempty I] (c : Option I → K Thread) :
    bigPar (Option I) c = c none ∥ bigPar I (c ∘ some) := by
  rw [← bigPar_equiv (Equiv.optionEquivSumPUnit.{0} I).symm, bigPar_sum, par_comm]
  exact congrArg₂ (· ∥ ·) (bigPar_unique _) rfl

end Sum

/-! ### Replication -/

/-- **Replication**: infinitely many copies of `c` in parallel. -/
noncomputable def rep (c : K Thread) : K Thread := bigPar ℕ fun _ => c

theorem rep_mono {c d : K Thread} (h : c ≤ d) : rep c ≤ rep d := bigPar_mono fun _ => h

/-- A copy aborting aborts them all. -/
theorem rep_top : rep (⊤ : K Thread) = ⊤ := bigPar_top (i := 0) rfl

/-- **Replication unfolds**: one more copy beside it changes nothing. -/
theorem rep_unfold [LabelledComplete K] (c : K Thread) : rep c = c ∥ rep c := by
  conv_lhs => rw [rep, ← bigPar_equiv Equiv.natSumPUnitEquivNat]
  rw [bigPar_sum, par_comm]
  exact congrArg₂ (· ∥ ·) (bigPar_unique _) rfl

end Labelled

end RGAlgebra
