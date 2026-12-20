import RGAlgebra.Comp
import RGAlgebra.Termination

/-!
# Parallel composition as a span over two threads

In a rely-guarantee algebra `∥` is primitive. In models built from labelled observations it is
derived (`Obs.Par`): a run of `c ∥ d` is a run of two threads, labelled by which of them, or
their environment, took each step, whose left thread's view is a run of `c` and whose right
thread's view is a run of `d`, with the labels then forgotten:

`c ∥ d = merge (left c ⋒₂ right d)`.

Here the left thread's view `left c` relabels the right thread's steps as the environment's,
and `merge` forgets which thread acted. `ParSpan` adds the commands over two threads, `D`, to a
rely-guarantee algebra `C` (`TwoThreadAlgebra`), with `left`, `right` and `merge`, related to
`∥` by this one law (`ParSpan.par_span`). It is a mixin: `∥` stays primitive, the generic
theory is unchanged, and results using the labels are marked. For commands over label types
(`RGAlgebra.Labelled`) it, and `ParSpanLaws`, are theorems (`Labelled.parSpan`,
`Labelled.parSpanLaws`).

## Constrained parallel composition

Before the labels are forgotten, a constraint `X` on runs of two threads can be conjoined:

`c ∥[X] d = merge (left c ⋒₂ right d ⋒₂ X)` (`parWith`).

With no constraint it is `c ∥ d` (`parWith_chaos`), and a constraint that never aborts only
removes runs (`parWith_le_par`), so every refinement of `c ∥ d`, and so every rely-guarantee or
separation-logic result about it, holds of `c ∥[X] d` (`parWith_le_of_par_le`). What a constraint
adds is what a run must do: termination, feasibility, progress.

A constraint distinguishes the other thread from the outside environment, as neither thread can
on its own: to each thread, the other thread's steps and the outside environment's are both the
environment's. Fairness of each thread, by contrast, is a constraint on each thread alone
(`c ⋒ fair`), with no labels. The example here is a schedule, `leftFirst`: every step of the left
thread comes before every step of the right one, while the outside environment may act
throughout.

## Main definitions

* `TwoThreadAlgebra D α` : commands over two threads, with weak conjunction `⋒₂` and steps
  labelled by thread.
* `ParSpan C α D` : the views `left`, `right` and `merge`, with `∥` the span.
* `ParSpanLaws C α D` : how the views treat steps, `⋒`, `⨾` and iteration.
* `TwoThreads C α` : the three together, for statements.
* `parWith X c d`, written `c ∥[X] d` : parallel composition under the constraint `X`.
* `TwoThreadAlgebra.leftFirst` : the left thread's steps all come first.

## Main results

* `ParSpan.parWith_chaos`, `ParSpan.parWith_le_par`, `ParSpan.parWith_le_of_par_le`.
* `ParSpan.parWith_mono`, `ParSpan.parWith_sup`, `ParSpan.parWith_conj_le`.
* `TwoThreadAlgebra.leftFirst_le_chaos₂`, `ParSpan.leftFirst_le_par`.
* `ParSpan.conj_par`, `ParSpan.conj_par_le` : constraints on `∥` as constraints on two threads.
* `ParSpan.iter_atom_conj_par_le`, `ParSpan.guar_conj_par_le` : constraints on steps split.
* `ParSpan.release_cut` : two threads of finitely many steps, each then idling while the
  environment acts, cut where the later finishes:
  `((c ⨾ fiter (ε univ)) ∥ (d ⨾ fiter (ε univ))) ⨾ skip = (c ⨾ skip) ∥ (d ⨾ skip)`.

## Constraints split over `∥`

A constraint `e` on `c ∥ d` is one on the runs of the two threads: what becomes a run of `e` once
it is forgotten which thread acted (`mergeView e`, the pullback along `merge`). This is Frobenius
for `merge`, `merge (x ⋒₂ mergeView e) = merge x ⋒ e`, which gives

`e ⋒ (c ∥ d) = merge (left c ⋒₂ right d ⋒₂ mergeView e)` (`ParSpan.conj_par`).

So `e` splits into `e₁` for the left thread and `e₂` for the right whenever
`mergeView e ≤ left e₁ ⋒₂ right e₂` (`ParSpan.conj_par_le`). Program steps in `g` and environment
steps in `r` are one such constraint: to each thread, the whole's program steps are its own or
the other thread's, so each thread takes steps in `g` with environment `r ∪ g`
(`ParSpan.iter_atom_conj_par_le`). Guarantees are the case `r = univ`.

## Laws of `∥` through the span

Some laws of `∥` do not follow from the rely-guarantee axioms, which give only the lax exchange
`(c₀ ∥ d₀) ⨾ (c₁ ∥ d₁) ≤ (c₀ ⨾ c₁) ∥ (d₀ ⨾ d₁)`. Cutting a parallel composition where both threads
have finished is one: under `∥` the threads are two runs interleaved, and where they end is not
fixed. Through the span it becomes a law of `⋒₂` (`TwoThreadCut`), where both sides are views of
one run, so the cut can be read off it; with how the views and `merge` treat steps, `⋒` and `⨾`
(`ParSpanLaws`), it gives the law of `∥` (`ParSpan.release_cut`). Both mixins hold for runs
(`Obs.ParSpan`), Frobenius by `Obs.Cmd.push_conj_pull`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

/-- Commands over two threads: a sequential algebra with weak conjunction, whose steps are
labelled by the left thread, the right thread, or their outside environment. -/
class TwoThreadAlgebra (D : Type*) (α : outParam Type*) extends SeqAlgebra D where
  /-- Weak conjunction of commands over two threads. -/
  conj₂ : D → D → D
  /-- Everything over two threads that does not abort. -/
  chaos₂ : D
  conj₂_assoc (a b c : D) : conj₂ (conj₂ a b) c = conj₂ a (conj₂ b c)
  conj₂_comm (a b : D) : conj₂ a b = conj₂ b a
  conj₂_idem (a : D) : conj₂ a a = a
  chaos₂_conj₂ (a : D) : conj₂ chaos₂ a = a
  conj₂_sSup (a : D) {S : Set D} : S.Nonempty → conj₂ a (sSup S) = ⨆ b ∈ S, conj₂ a b
  conj₂_top (a : D) : conj₂ a ⊤ = ⊤
  /-- A step of the left thread. -/
  stepL : Set (α × α) → D
  /-- A step of the right thread. -/
  stepR : Set (α × α) → D
  /-- A step of the outside environment. -/
  stepE : Set (α × α) → D
  /-- Everything that does not abort is any number of steps, of anyone. -/
  chaos₂_eq : chaos₂ = iter (stepL Set.univ ⊔ stepR Set.univ ⊔ stepE Set.univ)

/-- Parallel composition on `C` built from commands over two threads, `D`. Each thread's view
(`left`, `right`) relabels the other thread's steps as the environment's, and `merge` forgets
which thread acted. -/
class ParSpan (C : Type*) (α : outParam Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] (D : outParam Type*) [TwoThreadAlgebra D α] where
  /-- The left thread's view. -/
  left : SeqHom C D
  /-- The right thread's view. -/
  right : SeqHom C D
  /-- Forget which thread acted. -/
  merge : D → C
  /-- What becomes a run of a command once it is forgotten which thread acted: the whole's
  program steps are either thread's, its environment's the outside environment's. -/
  mergeView : SeqHom C D
  merge_sSup (S : Set D) : merge (sSup S) = ⨆ x ∈ S, merge x
  /-- Parallel composition is the span. -/
  par_span (c d : C) : c ∥ d = merge (TwoThreadAlgebra.conj₂ (left c) (right d))

namespace TwoThreadAlgebra

variable {D α : Type*} [TwoThreadAlgebra D α]

@[inherit_doc] scoped infixl:74 " ⋒₂ " => TwoThreadAlgebra.conj₂

theorem conj₂_sup (a b c : D) : a ⋒₂ (b ⊔ c) = a ⋒₂ b ⊔ a ⋒₂ c := by
  rw [← sSup_pair, conj₂_sSup a (Set.insert_nonempty _ _), iSup_pair]

theorem conj₂_mono {a b c d : D} (hab : a ≤ b) (hcd : c ≤ d) : a ⋒₂ c ≤ b ⋒₂ d := by
  have right {a c d : D} (h : c ≤ d) : a ⋒₂ c ≤ a ⋒₂ d := by
    rw [← sup_of_le_right h, conj₂_sup]
    exact le_sup_left
  calc a ⋒₂ c ≤ a ⋒₂ d := right hcd
    _ = d ⋒₂ a := conj₂_comm _ _
    _ ≤ d ⋒₂ b := right hab
    _ = b ⋒₂ d := conj₂_comm _ _

theorem conj₂_chaos₂ (a : D) : a ⋒₂ chaos₂ = a := by rw [conj₂_comm, chaos₂_conj₂]

theorem chaos₂_seq_chaos₂ : (chaos₂ : D) ⨾ chaos₂ = chaos₂ := by
  rw [chaos₂_eq]
  exact iter_seq_iter _

variable (D) in
/-- A step of anyone. -/
def allSteps : D := stepL Set.univ ⊔ stepR Set.univ ⊔ stepE Set.univ

variable (D) in
/-- Steps of the left thread or of the outside environment. -/
def leftOrEnv : D := stepL Set.univ ⊔ stepE Set.univ

variable (D) in
/-- Steps of the right thread or of the outside environment. -/
def rightOrEnv : D := stepR Set.univ ⊔ stepE Set.univ

variable (D) in
/-- A schedule: every step of the left thread comes before every step of the right one, while
the outside environment may act throughout. -/
def leftFirst : D := iter (leftOrEnv D) ⨾ iter (rightOrEnv D)

/-- The schedule never aborts. -/
theorem leftFirst_le_chaos₂ : leftFirst D ≤ chaos₂ := by
  rw [← chaos₂_seq_chaos₂, leftFirst]
  refine seq_mono ?_ ?_ <;> rw [chaos₂_eq] <;> refine iter_mono ?_
  · exact sup_le (le_sup_left.trans le_sup_left) le_sup_right
  · exact sup_le (le_sup_right.trans le_sup_left) le_sup_right

end TwoThreadAlgebra

open TwoThreadAlgebra in
/-- Two commands of finitely many steps, each followed by steps of the other thread or the
outside environment, cut where the later finishes: they describe one run, so after both have
finished every step is the outside environment's. -/
class TwoThreadCut (D : Type*) (α : outParam Type*) [TwoThreadAlgebra D α] : Prop where
  cut (A B : D) : A ⋒₂ fiter (allSteps D) = A → B ⋒₂ fiter (allSteps D) = B →
    (A ⨾ iter (rightOrEnv D)) ⋒₂ (B ⨾ iter (leftOrEnv D)) ≤
      ((A ⨾ fiter (rightOrEnv D)) ⋒₂ (B ⨾ fiter (leftOrEnv D))) ⨾ iter (stepE Set.univ)

open TwoThreadAlgebra in
/-- How each thread's view and `merge` treat steps, `⋒` and `⨾`: a thread sees its own steps as
the program's and the other thread's as the environment's, and `merge` forgets which thread
acted. A constraint on the merged runs is one on the runs of two threads (`mergeView`), by
Frobenius. -/
class ParSpanLaws (C : Type*) (α : outParam Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] (D : outParam Type*) [TwoThreadAlgebra D α] [ParSpan C α D] : Prop where
  left_step (r : Set (α × α)) : ParSpan.left (π r : C) = (stepL r : D)
  left_env (r : Set (α × α)) : ParSpan.left (ε r : C) = (stepR r ⊔ stepE r : D)
  right_step (r : Set (α × α)) : ParSpan.right (π r : C) = (stepR r : D)
  right_env (r : Set (α × α)) : ParSpan.right (ε r : C) = (stepL r ⊔ stepE r : D)
  left_conj (c d : C) : ParSpan.left (c ⋒ d) = (ParSpan.left c ⋒₂ ParSpan.left d : D)
  right_conj (c d : C) : ParSpan.right (c ⋒ d) = (ParSpan.right c ⋒₂ ParSpan.right d : D)
  merge_seq_le (x y : D) : (ParSpan.merge (x ⨾ y) : C) ≤ ParSpan.merge x ⨾ ParSpan.merge y
  merge_nil_le : (ParSpan.merge (nil : D) : C) ≤ nil
  merge_env_le (r : Set (α × α)) : (ParSpan.merge (stepE r : D) : C) ≤ ε r
  /-- Frobenius for `merge`: constraining the merged runs is constraining the runs of two
  threads by what becomes a run of the constraint. -/
  merge_conj_mergeView (x : D) (e : C) :
    ParSpan.merge (x ⋒₂ ParSpan.mergeView e) = (ParSpan.merge x ⋒ e : C)
  mergeView_step (r : Set (α × α)) : ParSpan.mergeView (π r : C) = (stepL r ⊔ stepR r : D)
  mergeView_env (r : Set (α × α)) : ParSpan.mergeView (ε r : C) = (stepE r : D)
  /-- Each thread's view commutes with iteration. -/
  left_iter (c : C) : ParSpan.left (iter c) = (iter (ParSpan.left c) : D)
  right_iter (c : C) : ParSpan.right (iter c) = (iter (ParSpan.right c) : D)

/-- `∥` is a span over two threads, with its laws: the algebra of two threads, the span and the
span's laws together, so that a statement over an algebra of commands asks for one instance.
Nothing is assumed beyond the three; rules take them separately and find them here. -/
class TwoThreads (C : Type*) (α : outParam Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] where
  /-- Commands over two threads. -/
  D : Type
  [twoThreadAlgebra : TwoThreadAlgebra D α]
  [parSpan : ParSpan C α D]
  [parSpanLaws : ParSpanLaws C α D]

attribute [instance_reducible] TwoThreads.twoThreadAlgebra TwoThreads.parSpan
attribute [instance] TwoThreads.twoThreadAlgebra TwoThreads.parSpan TwoThreads.parSpanLaws


namespace ParSpan

open TwoThreadAlgebra

variable {C α D : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  [TwoThreadAlgebra D α] [ParSpan C α D]

theorem merge_mono {x y : D} (h : x ≤ y) : (merge x : C) ≤ merge y := by
  have := merge_sSup (C := C) {x, y}
  rw [sSup_pair, iSup_pair, sup_of_le_right h] at this
  rw [this]
  exact le_sup_left

theorem merge_sup (x y : D) : (merge (x ⊔ y) : C) = merge x ⊔ merge y := by
  rw [← sSup_pair, merge_sSup, iSup_pair]

/-! ### Constrained parallel composition -/

/-- Parallel composition under a constraint `X` on runs of the two threads. -/
def parWith (X : D) (c d : C) : C := merge (left c ⋒₂ right d ⋒₂ X)

@[inherit_doc] scoped notation:72 c " ∥[" X "] " d => parWith X c d

/-- With no constraint, it is parallel composition. -/
theorem parWith_chaos (c d : C) : (c ∥[(chaos₂ : D)] d) = c ∥ d := by
  rw [parWith, conj₂_chaos₂, par_span (D := D)]

@[gcongr] theorem parWith_mono {X Y : D} {c c' d d' : C} (hX : X ≤ Y) (hc : c ≤ c')
    (hd : d ≤ d') : (c ∥[X] d) ≤ c' ∥[Y] d' :=
  merge_mono (conj₂_mono (conj₂_mono (left.map_mono hc) (right.map_mono hd)) hX)

/-- A constraint that never aborts only removes runs. -/
theorem parWith_le_par {X : D} (hX : X ≤ chaos₂) (c d : C) : (c ∥[X] d) ≤ c ∥ d :=
  (parWith_mono hX le_rfl le_rfl).trans_eq (parWith_chaos c d)

/-- What holds of `c ∥ d` by refinement holds under any constraint that never aborts. -/
theorem parWith_le_of_par_le {X : D} (hX : X ≤ chaos₂) {c d e : C} (h : c ∥ d ≤ e) :
    (c ∥[X] d) ≤ e :=
  (parWith_le_par hX c d).trans h

/-- A choice of constraints is a choice of constrained compositions. -/
theorem parWith_sup (X Y : D) (c d : C) : (c ∥[X ⊔ Y] d) = (c ∥[X] d) ⊔ c ∥[Y] d := by
  rw [parWith, conj₂_sup, merge_sup]
  rfl

/-- A further constraint that never aborts only removes runs. -/
theorem parWith_conj_le {X Y : D} (hY : Y ≤ chaos₂) (c d : C) :
    (c ∥[X ⋒₂ Y] d) ≤ c ∥[X] d :=
  parWith_mono ((conj₂_mono le_rfl hY).trans_eq (conj₂_chaos₂ X)) le_rfl le_rfl

/-- So `c ∥[leftFirst] d` meets every specification `c ∥ d` meets. -/
theorem leftFirst_le_par (c d : C) : (c ∥[leftFirst D] d) ≤ c ∥ d :=
  parWith_le_par leftFirst_le_chaos₂ c d

/-! ### Cutting a parallel composition where both threads have finished -/

section Cut

variable [ParSpanLaws C α D] [TwoThreadCut D α]

theorem left_atom_univ : left (atom Set.univ Set.univ : C) = (allSteps D : D) := by
  rw [atom, left.map_sup, ParSpanLaws.left_step, ParSpanLaws.left_env, allSteps, sup_assoc]

theorem right_atom_univ : right (atom Set.univ Set.univ : C) = (allSteps D : D) := by
  rw [atom, right.map_sup, ParSpanLaws.right_step, ParSpanLaws.right_env, allSteps, ← sup_assoc,
    sup_comm (stepR _) (stepL _)]

/-- Finitely many steps are finitely many in each thread's view. -/
theorem left_fin {c : C} (h : c ⋒ fiter (atom Set.univ Set.univ) = c) :
    left c ⋒₂ fiter (allSteps D) = (left c : D) := by
  rw [← left_atom_univ (C := C), ← left.map_fiter, ← ParSpanLaws.left_conj (D := D), h]

theorem right_fin {c : C} (h : c ⋒ fiter (atom Set.univ Set.univ) = c) :
    right c ⋒₂ fiter (allSteps D) = (right c : D) := by
  rw [← right_atom_univ (C := C), ← right.map_fiter, ← ParSpanLaws.right_conj (D := D), h]

/-- To the left thread, `skip` is steps of the right thread or the outside environment. -/
theorem left_skip_le : left (skip : C) ≤ iter (rightOrEnv D) := by
  rw [skip_eq (α := α)]
  exact (left.map_iter_le _).trans_eq (by rw [ParSpanLaws.left_env]; rfl)

theorem right_skip_le : right (skip : C) ≤ iter (leftOrEnv D) := by
  rw [skip_eq (α := α)]
  exact (right.map_iter_le _).trans_eq (by rw [ParSpanLaws.right_env]; rfl)

theorem fiter_rightOrEnv_eq : fiter (rightOrEnv D) = left (fiter (ε Set.univ : C)) := by
  rw [left.map_fiter, ParSpanLaws.left_env]
  rfl

theorem fiter_leftOrEnv_eq : fiter (leftOrEnv D) = right (fiter (ε Set.univ : C)) := by
  rw [right.map_fiter, ParSpanLaws.right_env]
  rfl

theorem merge_iter_le {x : D} {y : C} (h : (merge x : C) ≤ y) : (merge (iter x) : C) ≤ iter y :=
  le_iter (calc (merge (iter x) : C) = merge (nil ⊔ x ⨾ iter x) := by rw [← iter_unfold]
    _ = merge nil ⊔ merge (x ⨾ iter x) := merge_sup _ _
    _ ≤ nil ⊔ y ⨾ merge (iter x) := sup_le_sup ParSpanLaws.merge_nil_le
        ((ParSpanLaws.merge_seq_le _ _).trans (seq_mono_left h _)))

/-- Steps of the outside environment alone, with the labels forgotten, are `skip`. -/
theorem merge_iter_env_le : (merge (iter (stepE Set.univ : D)) : C) ≤ skip := by
  rw [skip_eq (α := α)]
  exact merge_iter_le (ParSpanLaws.merge_env_le Set.univ)

include D in
/-- Two threads of finitely many steps, each then idling while the environment acts: their
parallel composition is the threads each with finitely many environment steps, then `skip`. The
cut is where the later thread finishes, which under weak conjunction both threads see, and after
which every step is the outside environment's. -/
theorem release_cut {c d : C} (hc : c ⋒ fiter (atom Set.univ Set.univ) = c)
    (hd : d ⋒ fiter (atom Set.univ Set.univ) = d) :
    ((c ⨾ fiter (ε Set.univ)) ∥ (d ⨾ fiter (ε Set.univ))) ⨾ skip = (c ⨾ skip) ∥ (d ⨾ skip) := by
  refine le_antisymm ?_ ?_
  · have hE : fiter (ε Set.univ : C) ⨾ skip ≤ skip :=
      (seq_mono_left (fiter_le_iter _) _).trans (by rw [← skip_eq (α := α)]; exact
        (skip_seq_skip α).le)
    calc ((c ⨾ fiter (ε Set.univ)) ∥ (d ⨾ fiter (ε Set.univ))) ⨾ skip =
          ((c ⨾ fiter (ε Set.univ)) ∥ (d ⨾ fiter (ε Set.univ))) ⨾ (skip ∥ skip) := by
          rw [par_skip]
      _ ≤ (c ⨾ fiter (ε Set.univ) ⨾ skip) ∥ (d ⨾ fiter (ε Set.univ) ⨾ skip) :=
          seq_par_exchange _ _ _ _
      _ ≤ (c ⨾ skip) ∥ (d ⨾ skip) := by
          rw [SeqAlgebra.seq_assoc, SeqAlgebra.seq_assoc]
          exact par_mono (seq_mono_right c hE) (seq_mono_right d hE)
  · calc (c ⨾ skip) ∥ (d ⨾ skip) = merge (left (c ⨾ skip) ⋒₂ right (d ⨾ skip)) :=
          par_span (D := D) _ _
      _ = merge ((left c ⨾ left skip) ⋒₂ (right d ⨾ right skip)) := by
          rw [left.map_seq, right.map_seq]
      _ ≤ merge ((left c ⨾ iter (rightOrEnv D)) ⋒₂ (right d ⨾ iter (leftOrEnv D))) :=
          merge_mono (conj₂_mono (seq_mono_right _ left_skip_le)
            (seq_mono_right _ right_skip_le))
      _ ≤ merge (((left c ⨾ fiter (rightOrEnv D)) ⋒₂ (right d ⨾ fiter (leftOrEnv D))) ⨾
            iter (stepE Set.univ)) :=
          merge_mono (TwoThreadCut.cut _ _ (left_fin hc) (right_fin hd))
      _ ≤ merge ((left c ⨾ fiter (rightOrEnv D)) ⋒₂ (right d ⨾ fiter (leftOrEnv D))) ⨾
            merge (iter (stepE Set.univ : D)) := ParSpanLaws.merge_seq_le _ _
      _ ≤ merge (left (c ⨾ fiter (ε Set.univ)) ⋒₂ right (d ⨾ fiter (ε Set.univ))) ⨾ skip := by
          rw [left.map_seq, right.map_seq, ← fiter_rightOrEnv_eq, ← fiter_leftOrEnv_eq]
          exact seq_mono_right _ merge_iter_env_le
      _ = ((c ⨾ fiter (ε Set.univ)) ∥ (d ⨾ fiter (ε Set.univ))) ⨾ skip := by
          rw [← par_span (D := D)]

end Cut

/-! ### Constraints split over parallel composition -/

section Split

variable [ParSpanLaws C α D]

/-- A constraint on a parallel composition is a constraint on the runs of its two threads. -/
theorem conj_par (e c d : C) : e ⋒ (c ∥ d) = merge (left c ⋒₂ right d ⋒₂ mergeView e) := by
  rw [ParSpanLaws.merge_conj_mergeView, conj_comm, par_span (D := D)]

/-- A constraint on the whole splits between the threads when what becomes a run of it, seen on
the two threads, lies within what each thread sees of its share. -/
theorem conj_par_le {e e₁ e₂ : C} (h : (mergeView e : D) ≤ left e₁ ⋒₂ right e₂) (c d : C) :
    e ⋒ (c ∥ d) ≤ (e₁ ⋒ c) ∥ (e₂ ⋒ d) := by
  rw [conj_par (D := D), par_span (D := D), ParSpanLaws.left_conj, ParSpanLaws.right_conj]
  refine merge_mono ((conj₂_mono le_rfl h).trans_eq ?_)
  rw [conj₂_assoc, ← conj₂_assoc (right d), conj₂_comm (right d), conj₂_assoc,
    ← conj₂_assoc (left c), conj₂_comm (left c), conj₂_comm (right d)]

include D in
/-- To the left thread, a step of the whole in `g` and `r` is its own step in `g` or one of its
environment in `r ∪ g`. -/
theorem mergeView_atom_le_left (g r : Set (α × α)) :
    (mergeView (atom g r : C) : D) ≤ left (atom g (r ∪ g) : C) := by
  have hε {s : Set (α × α)} (hs : s ⊆ r ∪ g) :
      (left (ε s : C) : D) ≤ left (atom g (r ∪ g) : C) :=
    left.map_mono ((env_mono hs).trans le_sup_right)
  rw [atom, mergeView.map_sup, ParSpanLaws.mergeView_step, ParSpanLaws.mergeView_env]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [← ParSpanLaws.left_step (C := C)]
    exact left.map_mono le_sup_left
  · exact (le_sup_left.trans_eq (ParSpanLaws.left_env g).symm).trans (hε Set.subset_union_right)
  · exact (le_sup_right.trans_eq (ParSpanLaws.left_env r).symm).trans (hε Set.subset_union_left)

include D in
theorem mergeView_atom_le_right (g r : Set (α × α)) :
    (mergeView (atom g r : C) : D) ≤ right (atom g (r ∪ g) : C) := by
  have hε {s : Set (α × α)} (hs : s ⊆ r ∪ g) :
      (right (ε s : C) : D) ≤ right (atom g (r ∪ g) : C) :=
    right.map_mono ((env_mono hs).trans le_sup_right)
  rw [atom, mergeView.map_sup, ParSpanLaws.mergeView_step, ParSpanLaws.mergeView_env]
  refine sup_le (sup_le ?_ ?_) ?_
  · exact (le_sup_left.trans_eq (ParSpanLaws.right_env g).symm).trans (hε Set.subset_union_right)
  · rw [← ParSpanLaws.right_step (C := C)]
    exact right.map_mono le_sup_left
  · exact (le_sup_right.trans_eq (ParSpanLaws.right_env r).symm).trans (hε Set.subset_union_left)

include D in
/-- **Constraints on steps split over parallel composition.** Runs of `c ∥ d` whose program
steps are in `g` and environment steps in `r` are runs of two threads each taking program steps
in `g` and environment steps in `r ∪ g`: a thread's environment is the outside environment or the
other thread, whose steps are the whole's program steps. -/
theorem iter_atom_conj_par_le (g r : Set (α × α)) (c d : C) :
    iter (atom g r) ⋒ (c ∥ d) ≤
      (iter (atom g (r ∪ g)) ⋒ c) ∥ (iter (atom g (r ∪ g)) ⋒ d) := by
  refine conj_par_le (D := D) ?_ c d
  rw [ParSpanLaws.left_iter, ParSpanLaws.right_iter]
  calc (mergeView (iter (atom g r) : C) : D) ≤ iter (mergeView (atom g r)) :=
        mergeView.map_iter_le _
    _ = iter (mergeView (atom g r)) ⋒₂ iter (mergeView (atom g r)) := (conj₂_idem _).symm
    _ ≤ _ := conj₂_mono (iter_mono (mergeView_atom_le_left (D := D) g r))
        (iter_mono (mergeView_atom_le_right (D := D) g r))

include D in
/-- A guarantee (`guar g = iter (atom g univ)`) splits over parallel composition: the
non-trivial half of Hayes's distributive law. -/
theorem guar_conj_par_le (g : Set (α × α)) (c d : C) :
    iter (atom g Set.univ) ⋒ (c ∥ d) ≤
      (iter (atom g Set.univ) ⋒ c) ∥ (iter (atom g Set.univ) ⋒ d) := by
  simpa only [Set.univ_union] using iter_atom_conj_par_le (D := D) g Set.univ c d

end Split

end ParSpan

end RGAlgebra
