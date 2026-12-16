import RGAlgebra.Presheaf.Basic

/-!
# Data refinement under a coupling

A concrete program over states `γ` refines an abstract specification over `α` under a coupling
`R ⊆ γ × α` (`DataRef`) when every concrete run has an abstract run of the specification coupled
to it at every state: the specification lifted across the coupling (`liftSpec`), by pulling it
up to pairs, keeping the pairs in `R`, and pushing down to the concrete states. When the coupling
is a function, this is meeting the abstract specification with its relations pulled back
(`DataRef.of_graph`), which `rg_vcgen` proves on the concrete program alone.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Presheaf

set_option linter.unusedSectionVars false

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- An abstract command, lifted across the coupling `R` of concrete states `γ` and abstract
states `α`: pulled up to pairs along the abstract projection, kept in `R` at every state, and
pushed down along the concrete one. A concrete run is in it when some abstract run, coupled to
it at every state, is in the abstract command. -/
def liftSpec {γ α : Type} (R : Set (γ × α)) (a : K α) : K γ :=
  push Prod.fst (pull Prod.snd a ⋒ within R)

/-- Data refinement of an abstract specification `Q` by a concrete program `mc`, under the
coupling `R`: every run of `mc` has an abstract run of `Q`, coupled to it at every state. -/
def DataRef {γ α β : Type} (R : Set (γ × α)) (mc : Comp (K γ) β)
    (Q : β → K α) : Prop :=
  mc ≤ Comp.spec fun b => liftSpec R (Q b)

/-- When the coupling is a function, the abstract rely-guarantee specification lifts to the one
on concrete states with its relations pulled back along it. -/
theorem rgt_le_liftSpec_graph {γ α : Type} [Nonempty γ] [Nonempty α] (f : γ → α)
    (r g q : Set (α × α)) :
    (rgt (relPre f r) (relPre f g) (relPre f q) : K γ) ≤
      liftSpec {p | p.2 = f p.1} (rgt r g q) := by
  set G : Set (γ × α) := {p | p.2 = f p.1}
  set x : K γ := rgt (relPre f r) (relPre f g) (relPre f q)
  set W : K (γ × α) := within G
  have hfst : Function.Surjective (Prod.fst : γ × α → γ) := Prod.fst_surjective
  -- On states of `G`, the concrete relations pulled up are the abstract ones.
  have hagree : ∀ (t : Set (α × α)) (y : (γ × α) × (γ × α)), y ∈ relOn G →
      (y ∈ relPre Prod.fst (relPre f t) ↔ y ∈ relPre Prod.snd t) := by
    rintro t ⟨⟨c₁, a₁⟩, ⟨c₂, a₂⟩⟩ ⟨(h₁ : a₁ = f c₁), (h₂ : a₂ = f c₂)⟩
    simp [h₁, h₂]
  have hle : pull Prod.fst x ⋒ W ≤ pull Prod.snd (rgt r g q) := by
    rw [pull_rgt _ hfst, pull_rgt _ Prod.snd_surjective]
    refine rgt_conj_within_le ?_ ?_ ?_ <;>
    · rintro y ⟨hy, hyG⟩
      first | exact (hagree _ y hyG).mpr hy | exact (hagree _ y hyG).mp hy
  calc x = x ⋒ chaos := (conj_chaos x).symm
    _ ≤ x ⋒ push Prod.fst W :=
        conj_mono_right _ (chaos_le_push_within _ G fun t => ⟨(t, f t), rfl, rfl⟩)
    _ = push Prod.fst (W ⋒ pull Prod.fst x) := by rw [push_conj_pull _ hfst, conj_comm]
    _ ≤ liftSpec G (rgt r g q) := by
        refine push_mono _ ?_
        calc W ⋒ pull Prod.fst x = (pull Prod.fst x ⋒ W) ⋒ W := by
              rw [conj_assoc, conj_idem, conj_comm]
          _ ≤ pull Prod.snd (rgt r g q) ⋒ W := conj_mono hle le_rfl

/-- With a function as the coupling, data refinement of an abstract rely-guarantee
specification is meeting the concrete one with its relations pulled back: provable by
`rg_vcgen` on the concrete program alone. -/
theorem DataRef.of_graph {γ α β : Type} [Nonempty γ] [Nonempty α] (f : γ → α) {mc : Comp (K γ) β}
    {r g : Set (α × α)} {q : β → Set (α × α)}
    (h : mc ≤ Comp.spec fun b => rgt (relPre f r) (relPre f g) (relPre f (q b))) :
    DataRef {p | p.2 = f p.1} mc fun b => (rgt r g (q b) : K α) :=
  h.trans (Comp.spec_mono fun b => rgt_le_liftSpec_graph f r g (q b))

end RGAlgebra
