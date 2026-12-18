import RGAlgebra.Presheaf.LabelSteps
import RGAlgebra.ParSpan

/-!
# The span over two threads, from labels

`ParSpan` and `ParSpanLaws` assume parallel composition is a span over two threads, with the
laws that let constraints split between the threads (`ParSpan.conj_par`, used by
`CoupledRefS.par`). For a `Labelled` family with labelled steps they are theorems: the two-thread
commands are those over `Thread2` (`Labelled.twoThread`), each thread's view and the view of the
merged run are pulling back, the merge is pushing forward (`Labelled.parSpan`), and each law is a
law of relabelling (`Labelled.parSpanLaws`).

## Main results

* `Labelled.twoThread`, `Labelled.parSpan` : commands over two threads, and the span.
* `Labelled.parSpanLaws` : its laws.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests ConjAlgebra Labelled LabelledSteps

namespace Labelled

variable {K : Type → Type u} {σ : Type} [∀ L, ConjAlgebra (K L)] [∀ L, SeqTests (K L) (Set σ)]
  [Labelled K] [LabelledSteps K σ]

attribute [local instance] rga tests syncSteps

/-- A relation for each label of two threads: the left thread's, the right one's, and their
environment's. -/
def onThread2 (gl gr ge : Set (σ × σ)) : Thread2 → Set (σ × σ)
  | .left => gl
  | .right => gr
  | .env => ge

variable (K) in
/-- **Commands over two threads**: those over the labels of two threads. -/
@[reducible] noncomputable def twoThread : TwoThreadAlgebra (K Thread2) σ where
  toSeqAlgebra := inferInstance
  conj₂ := ConjAlgebra.conj
  chaos₂ := ConjAlgebra.chaos
  conj₂_assoc := ConjAlgebra.conj_assoc
  conj₂_comm := ConjAlgebra.conj_comm
  conj₂_idem := ConjAlgebra.conj_idem
  chaos₂_conj₂ := ConjAlgebra.chaos_conj
  conj₂_sSup c _ hS := ConjAlgebra.conj_sSup c hS
  conj₂_top := ConjAlgebra.conj_abort
  stepL r := latom (onThread2 r ∅ ∅)
  stepR r := latom (onThread2 ∅ r ∅)
  stepE r := latom (onThread2 ∅ ∅ r)
  chaos₂_eq := by
    rw [latom_sup, latom_sup, LabelledSteps.chaos_eq]
    congr 2
    funext l
    cases l <;> simp [onThread2]

attribute [local instance] twoThread

variable (K) in
/-- **Parallel composition is the span over two threads**: each thread's view, and the view of
the merged run, pull back; the merge pushes forward. -/
@[reducible] noncomputable def parSpan : ParSpan (K Thread) σ (K Thread2) where
  left := pull Thread2.fst
  right := pull Thread2.snd
  merge := push Thread2.merge
  mergeView := pull Thread2.merge
  merge_sSup S := push_sSup _ S
  par_span _ _ := rfl

attribute [local instance] parSpan

theorem pull_tatom (g : Thread2 → Thread) (r e : Set (σ × σ)) :
    pull g (tatom r e : K Thread) = latom (onThread r e ∘ g) :=
  pull_latom g _

variable (K) in
/-- **The laws of the span are laws of relabelling.** -/
theorem parSpanLaws : ParSpanLaws (K Thread) σ (K Thread2) where
  left_step r := by
    change pull Thread2.fst (tatom r ∅ : K Thread) = latom (onThread2 r ∅ ∅)
    rw [pull_tatom]
    congr 1
    funext l
    cases l <;> rfl
  left_env r := by
    change pull Thread2.fst (tatom ∅ r : K Thread) =
      latom (onThread2 ∅ r ∅) ⊔ latom (onThread2 ∅ ∅ r)
    rw [pull_tatom, latom_sup]
    congr 1
    funext l
    cases l <;> simp [onThread, onThread2, Thread2.fst]
  right_step r := by
    change pull Thread2.snd (tatom r ∅ : K Thread) = latom (onThread2 ∅ r ∅)
    rw [pull_tatom]
    congr 1
    funext l
    cases l <;> rfl
  right_env r := by
    change pull Thread2.snd (tatom ∅ r : K Thread) =
      latom (onThread2 r ∅ ∅) ⊔ latom (onThread2 ∅ ∅ r)
    rw [pull_tatom, latom_sup]
    congr 1
    funext l
    cases l <;> simp [onThread, onThread2, Thread2.snd]
  left_conj c d := pull_conj _ fst_surjective c d
  right_conj c d := pull_conj _ snd_surjective c d
  merge_seq_le x y := (push_seq _ x y).le
  merge_nil_le := (push_nil (σ := σ) _).le
  merge_env_le r := by
    change push Thread2.merge (latom (onThread2 ∅ ∅ r) : K Thread2) ≤ tatom ∅ r
    rw [push_latom]
    refine le_of_eq (congrArg latom (funext fun t => ?_))
    ext x
    cases t <;> simp only [Set.mem_iUnion, onThread, exists_prop] <;> constructor
    · rintro ⟨l, hl, hx⟩
      cases l <;> simp_all [onThread2, Thread2.merge]
    · exact fun h => h.elim
    · rintro ⟨l, hl, hx⟩
      cases l <;> simp_all [onThread2, Thread2.merge]
    · exact fun hx => ⟨.env, rfl, hx⟩
  merge_conj_mergeView x e := push_conj_pull _ merge_surjective x e
  mergeView_step r := by
    change pull Thread2.merge (tatom r ∅ : K Thread) =
      latom (onThread2 r ∅ ∅) ⊔ latom (onThread2 ∅ r ∅)
    rw [pull_tatom, latom_sup]
    congr 1
    funext l
    cases l <;> simp [onThread, onThread2, Thread2.merge]
  mergeView_env r := by
    change pull Thread2.merge (tatom ∅ r : K Thread) = latom (onThread2 ∅ ∅ r)
    rw [pull_tatom]
    congr 1
    funext l
    cases l <;> rfl
  left_iter c := pull_iter _ c
  right_iter c := pull_iter _ c

end Labelled

end RGAlgebra
