import RGAlgebra.Presheaf.LabelSpan

/-!
# Steps of two threads synchronise

Weak conjunction of runs of two threads agrees step by step: conjoining iterated steps, each
labelled by the left thread, the right one or their environment, gives the iterated
intersections, label by label (`TwoThreadSync`). For single-thread commands this is half of
`iter_atom_conj_iter`, which needs no more than the synchronisation laws: by coinduction, one
step at a time.

`TwoThreadSync` is a property of a two-thread algebra, not a law of the rely-guarantee algebra:
commands over the labels of two threads have it (`Labelled.twoThreadSync`), from the labelled
synchronisation laws (`LabelledSteps.latom_conj`, `conj_sync`, `conj_nil_latom`), so the runs
model has it.

## Main results

* `TwoThreadSync` : labelled steps of two threads are monotone, and their iterations
  synchronise under `⋒₂`.
* `Labelled.iter_latom_conj_le` : for any labels, iterated labelled steps synchronise.
* `Labelled.twoThreadSync` : commands over two threads' labels have `TwoThreadSync`.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests ConjAlgebra Labelled LabelledSteps TwoThreadAlgebra

/-- Labelled steps of two threads are monotone, and their iterations synchronise. -/
class TwoThreadSync (D : Type*) (α : outParam Type*) [TwoThreadAlgebra D α] : Prop where
  steps_mono {a b c a' b' c' : Set (α × α)} (ha : a ⊆ a') (hb : b ⊆ b') (hc : c ⊆ c') :
    (stepL a ⊔ stepR b ⊔ stepE c : D) ≤ stepL a' ⊔ stepR b' ⊔ stepE c'
  iter_conj₂_le (a b c a' b' c' : Set (α × α)) :
    conj₂ (iter (stepL a ⊔ stepR b ⊔ stepE c : D)) (iter (stepL a' ⊔ stepR b' ⊔ stepE c')) ≤
      iter (stepL (a ∩ a') ⊔ stepR (b ∩ b') ⊔ stepE (c ∩ c'))
  /-- The left thread's view of a rely-guarantee specification, the right one's, and steps in `G`
  with an environment in `E`: when each thread's guaranteed steps in `G`, and `E`, are within the
  other's rely, no rely is broken. -/
  rg_conj₂_le (g₁ r₁ g₂ r₂ G E : Set (α × α)) (h₁ : G ∩ g₁ ⊆ r₂) (h₂ : G ∩ g₂ ⊆ r₁)
    (hE₁ : E ⊆ r₁) (hE₂ : E ⊆ r₂) :
    conj₂ (conj₂ (iter (stepL g₁ ⊔ stepR r₁ ⊔ stepE r₁ ⊔
          (stepL ∅ ⊔ stepR r₁ᶜ ⊔ stepE r₁ᶜ) ⨾ ⊤ : D))
        (iter (stepL r₂ ⊔ stepR g₂ ⊔ stepE r₂ ⊔ (stepL r₂ᶜ ⊔ stepR ∅ ⊔ stepE r₂ᶜ) ⨾ ⊤)))
      (iter (stepL G ⊔ stepR G ⊔ stepE E)) ≤
      iter (stepL (G ∩ g₁) ⊔ stepR (G ∩ g₂) ⊔ stepE E)

namespace Labelled

variable {K : Type → Type u} {σ : Type} [∀ L, ConjAlgebra (K L)] [∀ L, SeqTests (K L) (Set σ)]
  [Labelled K] [LabelledSteps K σ]

omit [Labelled K] in
theorem conj_sup_right' {L : Type} (a b c : K L) : conj a (b ⊔ c) = conj a b ⊔ conj a c := by
  rw [← sSup_pair, ConjAlgebra.conj_sSup a (Set.insert_nonempty _ _)]
  rw [iSup_insert, iSup_singleton]

omit [Labelled K] in
theorem conj_sup_left' {L : Type} (a b c : K L) : conj (a ⊔ b) c = conj a c ⊔ conj b c := by
  rw [ConjAlgebra.conj_comm, conj_sup_right', ConjAlgebra.conj_comm c, ConjAlgebra.conj_comm c]

/-- Iterated labelled steps synchronise: by coinduction, one step at a time. -/
theorem iter_latom_conj_le {L : Type} (ρ ρ' : L → Set (σ × σ)) :
    conj (iter (latom ρ : K L)) (iter (latom ρ')) ≤ iter (latom fun l => ρ l ∩ ρ' l) := by
  refine le_iter (le_of_eq ?_)
  conv_lhs => rw [iter_unfold (latom ρ), iter_unfold (latom ρ')]
  rw [conj_sup_left', conj_sup_right', conj_sup_right', LabelledSteps.conj_nil_nil,
    LabelledSteps.conj_nil_latom, ConjAlgebra.conj_comm (latom ρ ⨾ _) nil,
    LabelledSteps.conj_nil_latom, LabelledSteps.conj_sync, LabelledSteps.latom_conj]
  simp only [sup_bot_eq, bot_sup_eq]

/-- A step headed by `latom ρ`, against `nil`, is magic. -/
theorem latom_seq_conj_nil {L : Type} (ρ : L → Set (σ × σ)) (c : K L) :
    (latom ρ ⨾ c) ⋒ nil = ⊥ := by
  rw [ConjAlgebra.conj_comm, LabelledSteps.conj_nil_latom]

/-- Two rely-guarantee views synchronise: iterated steps, each either a step in `ρ` or a step in
`α` then anything (abort), conjoin step by step. -/
theorem iter_abort_conj_eq {L : Type} (ρ₁ α₁ ρ₂ α₂ : L → Set (σ × σ)) :
    (iter (latom ρ₁ ⊔ latom α₁ ⨾ ⊤ : K L)) ⋒ iter (latom ρ₂ ⊔ latom α₂ ⨾ ⊤) =
      nil ⊔ latom (fun l => ρ₁ l ∩ ρ₂ l) ⨾
          (iter (latom ρ₁ ⊔ latom α₁ ⨾ ⊤) ⋒ iter (latom ρ₂ ⊔ latom α₂ ⨾ ⊤)) ⊔
        latom (fun l => α₁ l ∩ ρ₂ l) ⨾ ((⊤ ⨾ iter (latom ρ₁ ⊔ latom α₁ ⨾ ⊤)) ⋒
          iter (latom ρ₂ ⊔ latom α₂ ⨾ ⊤)) ⊔
        latom (fun l => ρ₁ l ∩ α₂ l) ⨾ (iter (latom ρ₁ ⊔ latom α₁ ⨾ ⊤) ⋒
          (⊤ ⨾ iter (latom ρ₂ ⊔ latom α₂ ⨾ ⊤))) ⊔
        latom (fun l => α₁ l ∩ α₂ l) ⨾ ((⊤ ⨾ iter (latom ρ₁ ⊔ latom α₁ ⨾ ⊤)) ⋒
          (⊤ ⨾ iter (latom ρ₂ ⊔ latom α₂ ⨾ ⊤))) := by
  conv_lhs => rw [iter_unfold (latom ρ₁ ⊔ latom α₁ ⨾ ⊤), iter_unfold (latom ρ₂ ⊔ latom α₂ ⨾ ⊤)]
  simp only [seq_sup_left, SeqAlgebra.seq_assoc, conj_sup_left', conj_sup_right',
    LabelledSteps.conj_nil_nil, LabelledSteps.conj_nil_latom, latom_seq_conj_nil,
    LabelledSteps.conj_sync, LabelledSteps.latom_conj, bot_sup_eq, sup_bot_eq]
  simp only [sup_assoc]

/-- **Rely-guarantee views synchronise without aborting** where neither's abort is reachable:
against a third constraint `ρ₃`, each view's abort steps meet nothing the other view and `ρ₃`
allow, so the conjunction takes only steps all three allow. -/
theorem iter_abort_conj_conj_le {L : Type} (ρ₁ α₁ ρ₂ α₂ ρ₃ : L → Set (σ × σ))
    (h₁ : ∀ l, α₁ l ∩ (ρ₂ l ∪ α₂ l) ∩ ρ₃ l = ∅) (h₂ : ∀ l, ρ₁ l ∩ α₂ l ∩ ρ₃ l = ∅) :
    (iter (latom ρ₁ ⊔ latom α₁ ⨾ ⊤ : K L) ⋒ iter (latom ρ₂ ⊔ latom α₂ ⨾ ⊤)) ⋒
        iter (latom ρ₃) ≤ iter (latom fun l => ρ₁ l ∩ ρ₂ l ∩ ρ₃ l) := by
  have hbot : ∀ (ρ : L → Set (σ × σ)), (∀ l, ρ l = ∅) → ∀ c : K L, latom ρ ⨾ c = ⊥ := by
    intro ρ hρ c
    rw [show ρ = fun _ => ∅ from funext hρ, latom_empty, magic_seq]
  refine le_iter (le_of_eq ?_)
  conv_lhs => rw [iter_abort_conj_eq, iter_unfold (latom ρ₃)]
  simp only [conj_sup_left', conj_sup_right', LabelledSteps.conj_nil_nil,
    LabelledSteps.conj_nil_latom, latom_seq_conj_nil, LabelledSteps.conj_sync,
    LabelledSteps.latom_conj, bot_sup_eq, sup_bot_eq]
  rw [hbot (fun l => ρ₁ l ∩ α₂ l ∩ ρ₃ l) h₂,
    hbot (fun l => α₁ l ∩ ρ₂ l ∩ ρ₃ l) fun l => Set.eq_empty_of_subset_empty fun x ⟨⟨ha, hb⟩, hc⟩ =>
      (h₁ l).subset ⟨⟨ha, Or.inl hb⟩, hc⟩,
    hbot (fun l => α₁ l ∩ α₂ l ∩ ρ₃ l) fun l => Set.eq_empty_of_subset_empty fun x ⟨⟨ha, hb⟩, hc⟩ =>
      (h₁ l).subset ⟨⟨ha, Or.inr hb⟩, hc⟩]
  simp only [sup_bot_eq]

attribute [local instance] twoThread

theorem steps_eq (a b c : Set (σ × σ)) :
    (stepL a ⊔ stepR b ⊔ stepE c : K Thread2) = latom (onThread2 a b c) := by
  change latom (onThread2 a ∅ ∅) ⊔ latom (onThread2 ∅ b ∅) ⊔ latom (onThread2 ∅ ∅ c) = _
  rw [latom_sup, latom_sup]
  congr 1
  funext l
  cases l <;> simp [onThread2]

theorem latom_mono {L : Type} {ρ ρ' : L → Set (σ × σ)} (h : ∀ l, ρ l ⊆ ρ' l) :
    (latom ρ : K L) ≤ latom ρ' := by
  have : (fun l => ρ l ∪ ρ' l) = ρ' := funext fun l => Set.union_eq_right.mpr (h l)
  rw [← this, ← latom_sup]
  exact le_sup_left

variable (K σ) in
/-- **Commands over two threads' labels synchronise.** -/
theorem twoThreadSync : TwoThreadSync (K Thread2) σ where
  steps_mono ha hb hc := by
    rw [steps_eq, steps_eq]
    exact latom_mono fun l => by cases l <;> assumption
  iter_conj₂_le a b c a' b' c' := by
    change conj (iter (stepL a ⊔ stepR b ⊔ stepE c : K Thread2))
      (iter (stepL a' ⊔ stepR b' ⊔ stepE c')) ≤ _
    rw [steps_eq, steps_eq, steps_eq]
    refine (iter_latom_conj_le _ _).trans (le_of_eq (congrArg _ (congrArg _ ?_)))
    funext l
    cases l <;> rfl
  rg_conj₂_le g₁ r₁ g₂ r₂ G E h₁ h₂ hE₁ hE₂ := by
    change conj (conj (iter (stepL g₁ ⊔ stepR r₁ ⊔ stepE r₁ ⊔
          (stepL ∅ ⊔ stepR r₁ᶜ ⊔ stepE r₁ᶜ) ⨾ ⊤ : K Thread2))
        (iter (stepL r₂ ⊔ stepR g₂ ⊔ stepE r₂ ⊔ (stepL r₂ᶜ ⊔ stepR ∅ ⊔ stepE r₂ᶜ) ⨾ ⊤)))
      (iter (stepL G ⊔ stepR G ⊔ stepE E)) ≤ _
    simp only [steps_eq]
    refine (iter_abort_conj_conj_le _ _ _ _ _ (fun l => ?_) (fun l => ?_)).trans
      (iter_mono (latom_mono fun l => ?_))
    · cases l <;> simp only [onThread2, Set.empty_inter, Set.union_empty, Set.union_compl_self,
        Set.inter_univ]
      · exact Set.eq_empty_of_subset_empty fun x ⟨⟨hx, hg⟩, hG⟩ => hx (h₂ ⟨hG, hg⟩)
      · exact Set.eq_empty_of_subset_empty fun x ⟨hx, hE⟩ => hx (hE₁ hE)
    · cases l <;> simp only [onThread2, Set.inter_empty, Set.empty_inter]
      · exact Set.eq_empty_of_subset_empty fun x ⟨⟨hg, hx⟩, hG⟩ => hx (h₁ ⟨hG, hg⟩)
      · exact Set.eq_empty_of_subset_empty fun x ⟨⟨_, hx⟩, hE⟩ => hx (hE₂ hE)
    · cases l
      · exact fun x ⟨⟨hg, _⟩, hG⟩ => ⟨hG, hg⟩
      · exact fun x ⟨⟨_, hg⟩, hG⟩ => ⟨hG, hg⟩
      · exact fun x ⟨_, hE⟩ => hE

end Labelled

end RGAlgebra
