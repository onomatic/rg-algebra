import RGAlgebra.Comp
import RGAlgebra.Threads

/-!
# Parallel composition as a span over thread labels

Commands label their steps by who takes them. Relabelling the steps along a map of labels pulls
a command back, and pushes one forward. Here commands come as a family over label types
(`Labelled`): for each label type `L` a sequential algebra with weak conjunction (`ConjAlgebra`),
with pulling back and pushing forward along maps of labels, adjoint.

Parallel composition is then not a primitive but a span. Over the labels of one thread, the
program and its environment (`Thread`), and those of two threads (`Thread2`), it is

    c ∥ d = merge_! (fst* c ⋒ snd* d)          (`Labelled.par`):

pull each command back to the pair, as the left thread and as the right one, conjoin them
weakly, and push forward forgetting which thread acted. Its laws come from the span:

* monotonicity and distribution over nonempty joins, from those of pulling, pushing and `⋒`;
* commutativity, from swapping the threads;
* abort beside anything aborts, since the merge is onto;
* the exchange laws with `⨾` and `⋒`, since relabelling does not move states, and pulling back
  along a map onto commutes with `⋒`;
* associativity, from three threads (`Thread3`), read as pairs in two ways, by Beck–Chevalley
  for the squares and Frobenius for the maps onto.

The laws of `Labelled` are about maps of labels only: functoriality, adjunction, pushing
forward commuting with `⨾`, and, along maps onto, pulling back commuting with `⋒`, Frobenius,
and Beck–Chevalley for weak pullbacks.

## Main definitions

* `ConjAlgebra` : a sequential algebra with weak conjunction.
* `Thread`, `Thread2`, `Thread3` : the labels of one, two and three threads, and their maps.
* `Labelled` : command algebras over label types, with maps of labels.
* `Labelled.par` : parallel composition as a span.

## Main results

* `Labelled.par_mono`, `Labelled.par_sSup`, `Labelled.par_comm`, `Labelled.top_par`.
* `Labelled.seq_par_exchange`, `Labelled.par_conj_exchange`.
* `Labelled.par_assoc`.
-/

universe u

namespace RGAlgebra

open SeqAlgebra

/-- A sequential algebra with weak conjunction. -/
class ConjAlgebra (C : Type*) extends SeqAlgebra C where
  /-- Weak conjunction. -/
  conj : C → C → C
  /-- Unit of weak conjunction: anything except abort. -/
  chaos : C
  abort_seq (c : C) : seq ⊤ c = ⊤
  conj_assoc (a b c : C) : conj (conj a b) c = conj a (conj b c)
  conj_comm (a b : C) : conj a b = conj b a
  conj_idem (c : C) : conj c c = c
  chaos_conj (c : C) : conj chaos c = c
  conj_sSup (c : C) {S : Set C} : S.Nonempty → conj c (sSup S) = ⨆ d ∈ S, conj c d
  conj_abort (c : C) : conj c ⊤ = ⊤
  seq_conj_exchange (c₀ c₁ d₀ d₁ : C) :
    seq (conj c₀ d₀) (conj c₁ d₁) ≤ conj (seq c₀ c₁) (seq d₀ d₁)

namespace ConjAlgebra

@[inherit_doc] scoped infixl:74 " ⋒ " => ConjAlgebra.conj

variable {C : Type*} [ConjAlgebra C]

theorem conj_sup (a b c : C) : a ⋒ (b ⊔ c) = a ⋒ b ⊔ a ⋒ c := by
  rw [← sSup_pair, conj_sSup a (Set.insert_nonempty _ _), iSup_pair]

theorem conj_mono {a a' b b' : C} (ha : a ≤ a') (hb : b ≤ b') : a ⋒ b ≤ a' ⋒ b' := by
  have h1 : a ⋒ b ≤ a ⋒ b' := by
    rw [← sup_eq_right.mpr hb, conj_sup]
    exact le_sup_left
  have h2 : a ⋒ b' ≤ a' ⋒ b' := by
    rw [conj_comm a, conj_comm a', ← sup_eq_right.mpr ha, conj_sup]
    exact le_sup_left
  exact h1.trans h2

theorem conj_conj_conj_comm (a b c d : C) : a ⋒ b ⋒ (c ⋒ d) = a ⋒ c ⋒ (b ⋒ d) := by
  rw [conj_assoc, ← conj_assoc b, conj_comm b c, conj_assoc c, ← conj_assoc]

end ConjAlgebra

/-! ### Commands over label types -/

open ConjAlgebra

/-- Command algebras over label types, related by maps of labels: pulling back along a map of
labels relabels the steps of a command, and pushing forward is its left adjoint. Relabelling
does not move states, so pushing forward commutes with `⨾`. Along maps onto, pulling back
commutes with `⋒`, Frobenius holds, and so does Beck–Chevalley for weak pullbacks. -/
class Labelled (K : Type → Type u) [∀ L, ConjAlgebra (K L)] where
  /-- Relabel the steps along a map of labels. -/
  pull {L L' : Type} (g : L → L') : SeqHom (K L') (K L)
  /-- Push forward along a map of labels: the left adjoint. -/
  push {L L' : Type} (g : L → L') : K L → K L'
  gc {L L' : Type} (g : L → L') (c : K L) (d : K L') : push g c ≤ d ↔ c ≤ pull g d
  pull_id {L : Type} (c : K L) : pull id c = c
  pull_comp {L L' L'' : Type} (f : L → L') (g : L' → L'') (c : K L'') :
    pull (g ∘ f) c = pull f (pull g c)
  /-- Relabelling does not move states, so it commutes with `⨾`. -/
  push_seq {L L' : Type} (g : L → L') (c d : K L) : push g (c ⨾ d) = push g c ⨾ push g d
  pull_conj {L L' : Type} (g : L → L') (hg : Function.Surjective g) (c d : K L') :
    pull g (c ⋒ d) = pull g c ⋒ pull g d
  /-- Frobenius. -/
  push_conj_pull {L L' : Type} (g : L → L') (hg : Function.Surjective g) (c : K L) (d : K L') :
    push g (c ⋒ pull g d) = push g c ⋒ d
  /-- Beck–Chevalley, for a weak pullback of labels with the leg `f'` onto. -/
  pull_push {A B C P : Type} {f : A → B} {g : C → B} {f' : P → C} {g' : P → A}
    (hsq : ∀ p, f (g' p) = g (f' p)) (hpb : ∀ a z, f a = g z → ∃ q, g' q = a ∧ f' q = z)
    (hf' : Function.Surjective f') (c : K A) : pull g (push f c) = push f' (pull g' c)

namespace Labelled

variable {K : Type → Type u} [∀ L, ConjAlgebra (K L)] [Labelled K]

section Maps

variable {L L' L'' : Type}

theorem gc' (g : L → L') : GaloisConnection (push (K := K) g) (pull g) :=
  fun c d => gc g c d

theorem push_mono (g : L → L') {c d : K L} (h : c ≤ d) : push g c ≤ push g d :=
  (gc' g).monotone_l h

theorem pull_mono (g : L → L') {c d : K L'} (h : c ≤ d) : pull g c ≤ pull g d :=
  (gc' g).monotone_u h

theorem push_sSup (g : L → L') (S : Set (K L)) : push g (sSup S) = ⨆ c ∈ S, push g c :=
  (gc' g).l_sSup

theorem pull_top (g : L → L') : pull g (⊤ : K L') = ⊤ :=
  (gc' g).u_top

theorem push_comp (f : L → L') (g : L' → L'') (c : K L) :
    push (g ∘ f) c = push g (push f c) :=
  le_antisymm ((gc _ _ _).mpr (by
      rw [pull_comp]
      exact (gc _ _ _).mp ((gc _ _ _).mp le_rfl)))
    ((gc _ _ _).mpr ((gc _ _ _).mpr (by rw [← pull_comp]; exact (gc _ _ _).mp le_rfl)))

theorem pull_congr {f g : L → L'} (h : ∀ x, f x = g x) (c : K L') : pull f c = pull g c := by
  rw [funext h]

theorem push_congr {f g : L → L'} (h : ∀ x, f x = g x) (c : K L) : push f c = push g c := by
  rw [funext h]

/-- Pushing forward along a map onto preserves abort. -/
theorem push_top (g : L → L') (hg : Function.Surjective g) : push g (⊤ : K L) = ⊤ := by
  have h := push_conj_pull g hg (chaos : K L) ⊤
  rwa [pull_top, ConjAlgebra.chaos_conj, ConjAlgebra.conj_abort] at h

/-- Pushing forward along a map onto is lax for `⋒`. -/
theorem push_conj_le (g : L → L') (hg : Function.Surjective g) (c d : K L) :
    push g (c ⋒ d) ≤ push g c ⋒ push g d :=
  (gc _ _ _).mpr (by
    rw [pull_conj g hg]
    exact ConjAlgebra.conj_mono ((gc _ _ _).mp le_rfl) ((gc _ _ _).mp le_rfl))

/-- Along an involution, pushing forward is pulling back. -/
theorem push_eq_pull {σ : L → L} (hσ : ∀ x, σ (σ x) = x) (c : K L) : push σ c = pull σ c := by
  have hσσ : ∀ d : K L, pull σ (pull σ d) = d := fun d => by
    rw [← pull_comp, pull_congr (f := σ ∘ σ) (g := id) hσ, pull_id]
  refine le_antisymm ((gc _ _ _).mpr (by rw [hσσ])) ?_
  calc pull σ c ≤ pull σ (pull σ (push σ c)) := pull_mono σ ((gc _ _ _).mp le_rfl)
    _ = push σ c := hσσ _

end Maps

/-! ### Parallel composition -/

/-- **Parallel composition is a span**: pull each command back to a pair of threads, as the left
thread and as the right one, conjoin them weakly, and forget which thread acted. -/
def par (c d : K Thread) : K Thread :=
  push Thread2.merge (pull Thread2.fst c ⋒ pull Thread2.snd d)

@[inherit_doc] scoped infixl:72 " ∥ " => Labelled.par

theorem fst_surjective : Function.Surjective Thread2.fst := by decide
theorem snd_surjective : Function.Surjective Thread2.snd := by decide
theorem merge_surjective : Function.Surjective Thread2.merge := by decide

theorem par_mono {c c' d d' : K Thread} (hc : c ≤ c') (hd : d ≤ d') : c ∥ d ≤ c' ∥ d' :=
  push_mono _ (ConjAlgebra.conj_mono (pull_mono _ hc) (pull_mono _ hd))

/-- `∥` distributes over nonempty joins. -/
theorem par_sSup (c : K Thread) {S : Set (K Thread)} (hS : S.Nonempty) :
    c ∥ sSup S = ⨆ d ∈ S, c ∥ d := by
  rw [par, (pull Thread2.snd).map_sSup' S, ← sSup_image, ConjAlgebra.conj_sSup _ (hS.image _),
    (gc' _).l_iSup₂, iSup_image]
  rfl

theorem swap_surjective : Function.Surjective Thread2.swap := by decide

/-- `∥` is commutative, by swapping the threads. -/
theorem par_comm (c d : K Thread) : c ∥ d = d ∥ c := by
  have hσ : ∀ x, Thread2.swap (Thread2.swap x) = x := by decide
  have hp (f g : Thread2 → Thread) (h : ∀ x, g (Thread2.swap x) = f x) (e : K Thread) :
      push Thread2.swap (pull g e) = pull f e := by
    rw [push_eq_pull hσ, ← pull_comp]
    exact pull_congr h e
  have hpc (a b : K Thread2) :
      push Thread2.swap (a ⋒ b) = push Thread2.swap a ⋒ push Thread2.swap b := by
    rw [push_eq_pull hσ, push_eq_pull hσ, push_eq_pull hσ, pull_conj _ swap_surjective]
  rw [par, par, ← hp Thread2.snd Thread2.fst (by decide) d,
    ← hp Thread2.fst Thread2.snd (by decide) c, ← hpc, ← push_comp,
    push_congr (f := Thread2.merge ∘ Thread2.swap) (g := Thread2.merge) (by decide),
    ConjAlgebra.conj_comm]

/-- Abort beside anything aborts. -/
theorem top_par (c : K Thread) : ⊤ ∥ c = ⊤ := by
  rw [par, pull_top, ConjAlgebra.conj_comm, ConjAlgebra.conj_abort, push_top _ merge_surjective]

/-- Exchange of `⨾` and `∥`: relabelling does not move states. -/
theorem seq_par_exchange (c₀ c₁ d₀ d₁ : K Thread) :
    (c₀ ∥ d₀) ⨾ (c₁ ∥ d₁) ≤ (c₀ ⨾ c₁) ∥ (d₀ ⨾ d₁) := by
  rw [par, par, par, ← push_seq, (pull _).map_seq, (pull _).map_seq]
  exact push_mono _ (ConjAlgebra.seq_conj_exchange _ _ _ _)

/-- Exchange of `∥` and `⋒`. -/
theorem par_conj_exchange (c₀ c₁ d₀ d₁ : K Thread) :
    (c₀ ⋒ d₀) ∥ (c₁ ⋒ d₁) ≤ (c₀ ∥ c₁) ⋒ (d₀ ∥ d₁) := by
  rw [par, par, par, pull_conj _ fst_surjective, pull_conj _ snd_surjective,
    ConjAlgebra.conj_conj_conj_comm]
  exact push_conj_le _ merge_surjective _ _

/-- `(c ∥ d) ∥ e` is a weak conjunction over three threads, pushed to one. -/
theorem par_par_left (c d e : K Thread) :
    (c ∥ d) ∥ e = push (Thread2.merge ∘ Thread3.initRest)
      (pull (Thread2.fst ∘ Thread3.init) c ⋒ pull (Thread2.snd ∘ Thread3.init) d ⋒
        pull (Thread2.snd ∘ Thread3.initRest) e) := by
  rw [par, par, pull_push (f := Thread2.merge) (g := Thread2.fst) (f' := Thread3.initRest)
      (g' := Thread3.init) (by decide) (by decide) (by decide),
    ← push_conj_pull Thread3.initRest (by decide), ← push_comp,
    pull_conj _ (by decide : Function.Surjective Thread3.init), pull_comp, pull_comp, pull_comp]

/-- `c ∥ (d ∥ e)` is a weak conjunction over three threads, pushed to one. -/
theorem par_par_right (c d e : K Thread) :
    c ∥ (d ∥ e) = push (Thread2.merge ∘ Thread3.headTail)
      (pull (Thread2.fst ∘ Thread3.headTail) c ⋒ (pull (Thread2.fst ∘ Thread3.tail) d ⋒
        pull (Thread2.snd ∘ Thread3.tail) e)) := by
  rw [par, par, pull_push (f := Thread2.merge) (g := Thread2.snd) (f' := Thread3.headTail)
      (g' := Thread3.tail) (by decide) (by decide) (by decide),
    ConjAlgebra.conj_comm (pull Thread2.fst c), ← push_conj_pull Thread3.headTail (by decide),
    ← push_comp,
    ConjAlgebra.conj_comm (pull Thread3.tail (pull Thread2.fst d ⋒ pull Thread2.snd e)),
    pull_conj _ (by decide : Function.Surjective Thread3.tail), pull_comp, pull_comp, pull_comp]

/-- **`∥` is associative**: both bracketings are the same three threads, merged. -/
theorem par_assoc (c d e : K Thread) : (c ∥ d) ∥ e = c ∥ (d ∥ e) := by
  rw [par_par_left, par_par_right, ConjAlgebra.conj_assoc,
    push_congr (f := Thread2.merge ∘ Thread3.initRest) (g := Thread2.merge ∘ Thread3.headTail)
      (by decide),
    pull_congr (f := Thread2.fst ∘ Thread3.init) (g := Thread2.fst ∘ Thread3.headTail) (by decide),
    pull_congr (f := Thread2.snd ∘ Thread3.init) (g := Thread2.fst ∘ Thread3.tail) (by decide),
    pull_congr (f := Thread2.snd ∘ Thread3.initRest) (g := Thread2.snd ∘ Thread3.tail)
      (by decide)]

end Labelled

end RGAlgebra
