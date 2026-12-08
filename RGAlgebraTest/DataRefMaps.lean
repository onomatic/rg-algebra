import RGAlgebra

/-!
# Data refinement across state types: a counter in two bytes

An abstract counter, `n : ℕ`, whose increment is specified by `rgt`: no interference, and the
count up by one. A concrete counter, two bytes `hi`, `lo`, written separately over its own state,
with the increment carrying from `lo` into `hi` in a second step. The coupling is a function,
`n = 256·hi + lo`, so data refinement is meeting the abstract specification pulled back along it
(`RGAlgebra.DataRef.of_graph`), which `rg_vcgen` proves on the concrete program alone.

Both programs are commands of a family of algebras over every state type, related along maps of
states (`RGAlgebra.StateMaps`), of which the `Obs` model is an instance.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

namespace DataRefMapsExample

/-- The concrete state: two bytes. -/
structure Bytes where
  hi : ℕ
  lo : Fin 256

instance : Nonempty Bytes := ⟨⟨0, 0⟩⟩

/-- The abstraction: the count the bytes hold. -/
def val (s : Bytes) : ℕ := 256 * s.hi + s.lo

/-- Each count has one representation, so the abstract rely pulled back changes no bytes. -/
theorem val_inj {s t : Bytes} (h : val s = val t) : s = t := by
  obtain ⟨hi, lo⟩ := s
  obtain ⟨hi', lo'⟩ := t
  have hlo := lo.isLt
  have hlo' := lo'.isLt
  simp only [val] at h
  have e₁ : hi = hi' := by omega
  have e₂ : lo = lo' := Fin.ext (by omega)
  subst e₁ e₂
  rfl

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K]

/-- The concrete increment, over the bytes alone. -/
noncomputable def incC : Comp (K Bytes) Unit := do
  if (← Comp.read fun s : Bytes => s.lo) = 255 then
    Comp.pstep {x : Bytes × Bytes | x.2 = { x.1 with lo := 0 }}
    Comp.pstep {x : Bytes × Bytes | x.2 = { x.1 with hi := x.1.hi + 1 }}
  else
    Comp.pstep {x : Bytes × Bytes | x.2 = { x.1 with lo := x.1.lo + 1 }}

/-- The abstract increment's specification, over the count alone. -/
def incA : Unit → K ℕ := fun _ => atspec {p | p.2 = p.1 + 1}

/-- The bytes implement the counter, under the coupling `n = 256·hi + lo`. -/
theorem inc_refines : DataRef {p : Bytes × ℕ | p.2 = val p.1} (incC : Comp (K Bytes) Unit) incA := by
  refine DataRef.of_graph val ?_
  unfold incC
  rg_vcgen
  intro s
  refine ⟨fun hs y hy y₁ hy₁ y₂ hy₂ y₃ hy₃ y₄ hy₄ y₅ hy₅ => ?_,
    fun hs y hy y₁ hy₁ y₂ hy₂ => ?_⟩ <;>
  simp only [mem_relPre, Set.mem_diagonal_iff, Set.mem_ofPred_eq] at *
  · obtain rfl := val_inj hy
    subst hy₁
    obtain rfl := val_inj hy₂
    obtain rfl := val_inj hy₃
    subst hy₄
    rw [← hy₅]
    simp only [val, hs]
    rfl
  · obtain rfl := val_inj hy
    subst hy₁
    rw [← hy₂]
    have hlt : (s.lo : ℕ) < 255 := by
      have := s.lo.isLt
      have : (s.lo : ℕ) ≠ 255 := fun e => hs (Fin.ext e)
      omega
    simp only [val, Fin.val_add_one_of_lt (show s.lo < 255 from hlt)]
    omega

end DataRefMapsExample
