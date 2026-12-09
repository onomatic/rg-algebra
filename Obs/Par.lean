import Obs.Cmd

/-!
# Parallel composition from a span

Parallel composition is not an operation on observations of one thread. It is built from
relabellings out of the observations `δ` of a pair of threads, two projections onto the
threads, `p₁` and `p₂`, and a merge `m` forgetting which thread did what:

  `c ∥ d = ∃_m (p₁* c ⋒ p₂* d)`.

With labels the agents, `δ` is observations over the labels `D ⊆ L × L` that keep the two
threads apart, and `p₁`, `p₂`, `m` come from the span `L ← D → L`. The same shape in the state
slot, over the separation algebra's `Σ × Σ ⊇ Δ → Σ`, is `⊛`. Over the identity span it is `⋒`
(`par_diag`).

Each law of `∥` comes from a property of the span:

* monotonicity and distribution over nonempty joins, for free, from those of `∃_m`, `p*` and `⋒`;
* commutativity, from a symmetry of `δ` swapping the projections, respecting `⊑` and fixed by
  the merge;
* a weak conjunct can be moved inside, as a weak conjunct of the pair, from Frobenius for the
  merge (`par_conj`). So reasoning about `∥` under `⋒` is reasoning about `⋒` on pairs.
* associativity, from observations `δ₃` of three threads. Each bracketing reads a triple as a
  pair in two ways, `inner` and `outer`, round a square `m ∘ inner = p ∘ outer`. With
  Beck–Chevalley for the square, Frobenius for `outer` and `inner*` commuting with `⋒`, each
  bracketing is a weak conjunction over three threads, pushed to one (`par_par_left`,
  `par_par_right`). They agree when both bracketings give the same threads and merge, and `⋒`
  is associative on triples.

## Main results

* `Cmd.par_diag` : over the identity span, `∥` is `⋒`.
* `Cmd.par_mono`, `Cmd.par_sup`, `Cmd.par_sSup` : `∥` is monotone and distributes over nonempty
  joins.
* `Cmd.par_comm` : `∥` is commutative, given a swap of the span.
* `Cmd.par_conj` : `(c ∥ d) ⋒ e = ∃_m (p₁* c ⋒ p₂* d ⋒ m* e)`.
* `Cmd.par_par_left`, `Cmd.par_par_right` : `(c ∥ d) ∥ e` and `c ∥ (d ∥ e)` as
  `∃_{m₃} (q₁* c ⋒ q₂* d ⋒ q₃* e)` over three threads.
* `Cmd.par_assoc` : `∥` is associative.
* `Cmd.par_conj_exchange` : `(c₀ ⋒ d₀) ∥ (c₁ ⋒ d₁) ≤ (c₀ ∥ c₁) ⋒ (d₀ ∥ d₁)`.
-/

namespace Obs

open Set WeakLE

variable {α δ : Type*} [Preorder α] [Preorder δ] {Z : Set α} {Zδ : Set δ}

/-- The relabellings out of the observations `δ` of a pair of threads: a projection onto each
thread, and the merge forgetting which thread did what. -/
structure Span (Z : Set α) (Zδ : Set δ) where
  /-- The first thread's observation. -/
  fst : Relabel Zδ Z
  /-- The second thread's observation. -/
  snd : Relabel Zδ Z
  /-- The merged observation. -/
  merge : Relabel Zδ Z

/-- The identity span: a pair of threads both doing all of it. -/
def Span.diag (Z : Set α) : Span Z Z :=
  ⟨.id Z, .id Z, .id Z⟩

section Assoc

variable {δ₃ : Type*} [Preorder δ₃] [WeakLE δ] [WeakLE δ₃]

/-- Observations `δ₃` of three threads, read as pairs bracketed `(12)3`. `inner` is the pair of
the first two threads, and `outer` the pair of those two merged and the third. The square
`m ∘ inner = p₁ ∘ outer` has Beck–Chevalley. `outer` has the lifting conditions for Frobenius,
and `inner` respects `⊑` with `WLift`, so `inner*` commutes with `⋒`. -/
structure Span.LeftAssoc (s : Span Z Zδ) (Zδ₃ : Set δ₃) where
  /-- The pair of the first two threads. -/
  inner : Relabel Zδ₃ Zδ
  /-- The pair of the first two threads merged, and the third. -/
  outer : Relabel Zδ₃ Zδ
  square (p : δ₃) : s.merge (inner p) = s.fst (outer p)
  bc : BeckChevalley s.merge s.fst outer inner
  lifts : outer.Lifts
  resp ⦃x y : δ₃⦄ : wle x y → wle (inner x) (inner y)
  wlift : WLift inner wle wle

/-- Observations `δ₃` of three threads, read as pairs bracketed `1(23)`. `inner` is the pair
of the last two threads, and `outer` the pair of the first and those two merged. -/
structure Span.RightAssoc (s : Span Z Zδ) (Zδ₃ : Set δ₃) where
  /-- The pair of the last two threads. -/
  inner : Relabel Zδ₃ Zδ
  /-- The first thread, and the last two merged. -/
  outer : Relabel Zδ₃ Zδ
  square (p : δ₃) : s.merge (inner p) = s.snd (outer p)
  bc : BeckChevalley s.merge s.snd outer inner
  lifts : outer.Lifts
  resp ⦃x y : δ₃⦄ : wle x y → wle (inner x) (inner y)
  wlift : WLift inner wle wle

end Assoc

namespace Cmd

variable [WeakLE δ]

/-- Parallel composition over a span: `c ∥ d = ∃_m (p₁* c ⋒ p₂* d)`. -/
def par (s : Span Z Zδ) (c d : Cmd Z) : Cmd Z :=
  push s.merge (pull s.fst c ⋒ pull s.snd d)

@[gcongr] theorem par_mono (s : Span Z Zδ) {c c' d d' : Cmd Z} (hc : c ≤ c') (hd : d ≤ d') :
    par s c d ≤ par s c' d' :=
  (gc_push_pull _).monotone_l
    (conj_mono ((gc_push_pull _).monotone_u hc) ((gc_push_pull _).monotone_u hd))

theorem par_sup (s : Span Z Zδ) (c d e : Cmd Z) : par s c (d ⊔ e) = par s c d ⊔ par s c e := by
  rw [par, pull_sup, conj_sup, (gc_push_pull _).l_sup]
  rfl

/-- `∥` distributes over nonempty joins. -/
theorem par_sSup (s : Span Z Zδ) (c : Cmd Z) {S : Set (Cmd Z)} (hS : S.Nonempty) :
    par s c (sSup S) = sSup (par s c '' S) := by
  rw [par, pull_sSup _ hS, conj_sSup _ (hS.image _), (gc_push_pull _).l_sSup, iSup_image,
    iSup_image, sSup_image]
  rfl

/-- `∥` is commutative when the span has a swap: an involution of `δ`, respecting `⊑`,
exchanging the projections and fixed by the merge. -/
theorem par_comm (s : Span Z Zδ) {σ : Relabel Zδ Zδ} (hσ : ∀ x, σ (σ x) = x)
    (hσr : ∀ ⦃x y⦄, wle x y → wle (σ x) (σ y)) (h₁ : ∀ x, s.fst (σ x) = s.snd x)
    (hm : ∀ x, s.merge (σ x) = s.merge x) (c d : Cmd Z) : par s c d = par s d c := by
  have h₂ (x : δ) : s.snd (σ x) = s.fst x := by rw [← h₁, hσ]
  have hp (f g : Relabel Zδ Z) (h : ∀ x, g (σ x) = f x) (e : Cmd Z) :
      push σ (pull g e) = pull f e := by
    rw [push_eq_pull hσ, ← pull_comp]
    exact pull_congr h e
  rw [par, par, ← hp _ _ h₂ d, ← hp _ _ h₁ c, ← push_conj hσ hσr, ← push_comp,
    push_congr (f := s.merge.comp σ) hm, conj_comm]

section Assoc

variable {δ₃ : Type*} [Preorder δ₃] [WeakLE δ₃] {Zδ₃ : Set δ₃}

/-- `(c ∥ d) ∥ e` is a weak conjunction over three threads, pushed to one. -/
theorem par_par_left (s : Span Z Zδ) (l : s.LeftAssoc Zδ₃) (c d e : Cmd Z) :
    par s (par s c d) e = push (s.merge.comp l.outer) (pull (s.fst.comp l.inner) c ⋒
      pull (s.snd.comp l.inner) d ⋒ pull (s.snd.comp l.outer) e) := by
  rw [par, par, pull_push l.square l.bc, ← push_conj_pull l.lifts, ← push_comp,
    pull_conj _ l.resp l.wlift]
  rfl

/-- `c ∥ (d ∥ e)` is a weak conjunction over three threads, pushed to one. -/
theorem par_par_right (s : Span Z Zδ) (r : s.RightAssoc Zδ₃) (c d e : Cmd Z) :
    par s c (par s d e) = push (s.merge.comp r.outer) (pull (s.fst.comp r.outer) c ⋒
      (pull (s.fst.comp r.inner) d ⋒ pull (s.snd.comp r.inner) e)) := by
  rw [par, par, pull_push r.square r.bc, conj_comm (pull s.fst c), ← push_conj_pull r.lifts,
    ← push_comp, conj_comm (pull r.inner (pull s.fst d ⋒ pull s.snd e)),
    pull_conj _ r.resp r.wlift]
  rfl

/-- `∥` is associative when both bracketings of three threads give the same threads and the
same merge. -/
theorem par_assoc [WeakAssoc δ₃] (s : Span Z Zδ) (l : s.LeftAssoc Zδ₃) (r : s.RightAssoc Zδ₃)
    (hm : ∀ p, s.merge (l.outer p) = s.merge (r.outer p))
    (h₁ : ∀ p, s.fst (l.inner p) = s.fst (r.outer p))
    (h₂ : ∀ p, s.snd (l.inner p) = s.fst (r.inner p))
    (h₃ : ∀ p, s.snd (l.outer p) = s.snd (r.inner p)) (c d e : Cmd Z) :
    par s (par s c d) e = par s c (par s d e) := by
  rw [par_par_left s l, par_par_right s r, conj_assoc,
    push_congr (f := s.merge.comp l.outer) (g := s.merge.comp r.outer) hm,
    pull_congr (f := s.fst.comp l.inner) (g := s.fst.comp r.outer) h₁,
    pull_congr (f := s.snd.comp l.inner) (g := s.fst.comp r.inner) h₂,
    pull_congr (f := s.snd.comp l.outer) (g := s.snd.comp r.inner) h₃]

end Assoc

variable [WeakLE α]

/-- Over the identity span, `∥` is `⋒`. -/
theorem par_diag (c d : Cmd Z) : par (Span.diag Z) c d = c ⋒ d := by
  simp [par, Span.diag]

/-- Exchange of `∥` and `⋒`: `(c₀ ⋒ d₀) ∥ (c₁ ⋒ d₁) ≤ (c₀ ∥ c₁) ⋒ (d₀ ∥ d₁)`, when the
projections respect `⊑` with `WLift`, the merge respects `⊑`, and `⋒` on pairs is
associative. -/
theorem par_conj_exchange [WeakAssoc δ] (s : Span Z Zδ)
    (h₁ : ∀ ⦃x y : δ⦄, wle x y → wle (s.fst x) (s.fst y)) (hl₁ : WLift s.fst wle wle)
    (h₂ : ∀ ⦃x y : δ⦄, wle x y → wle (s.snd x) (s.snd y)) (hl₂ : WLift s.snd wle wle)
    (hm : ∀ ⦃x y : δ⦄, wle x y → wle (s.merge x) (s.merge y)) (c₀ c₁ d₀ d₁ : Cmd Z) :
    par s (c₀ ⋒ d₀) (c₁ ⋒ d₁) ≤ par s c₀ c₁ ⋒ par s d₀ d₁ := by
  rw [par, par, par, pull_conj _ h₁ hl₁, pull_conj _ h₂ hl₂, conj_conj_conj_comm]
  exact push_conj_le _ hm _ _

/-- A weak conjunct of a parallel composition moves inside, as a weak conjunct of the pair.
This is Frobenius for the merge. -/
theorem par_conj (s : Span Z Zδ) (hm : s.merge.Lifts) (c d e : Cmd Z) :
    par s c d ⋒ e = push s.merge (pull s.fst c ⋒ pull s.snd d ⋒ pull s.merge e) :=
  (push_conj_pull hm _ _).symm

end Cmd

end Obs
