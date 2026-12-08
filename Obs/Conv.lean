import Obs.Frobenius

/-!
# Convolution

The convolution of an operation `m` on observations lifts it to lower sets:

  `conv m A B = ↓{m a b | a ∈ A, b ∈ B}`.

Sequential composition is the convolution of concatenation (`Obs.Seq`). Its laws come from those
of `m`: associativity from associativity and monotonicity, distribution over joins for free, and
an annihilator from `m y z` reaching every observation for some `z` in the given set.

Relabellings keep the immediate failures inside a lower set (`subset_pull`, `subset_push`).

## Main results

* `conv_comm`, `conv_assoc` : commutativity and associativity from those of `m`.
* `conv_sup`, `conv_iSup` : convolution distributes over joins.
* `top_conv` : `⊤` annihilates every lower set containing `Z`.
* `subset_pull`, `subset_push` : relabelling keeps the immediate failures.
-/

namespace Obs

open Set

variable {α : Type*} [Preorder α] {m : α → α → α}

/-- Convolution of an operation on observations: `↓{m a b | a ∈ A, b ∈ B}`. -/
def conv (m : α → α → α) (A B : LowerSet α) : LowerSet α :=
  lowerClosure (image2 m A B)

theorem mem_conv {A B : LowerSet α} {z : α} :
    z ∈ conv m A B ↔ ∃ a ∈ A, ∃ b ∈ B, z ≤ m a b := by
  simp [conv, mem_lowerClosure]

theorem conv_comm (hc : ∀ a b, m a b = m b a) (A B : LowerSet α) : conv m A B = conv m B A := by
  have h : (fun a b => m b a) = m := funext₂ fun a b => hc b a
  rw [conv, conv, image2_swap, h]

theorem lowerClosure_image2_left (hm : ∀ ⦃a a'⦄ b, a ≤ a' → m a b ≤ m a' b) (S T : Set α) :
    lowerClosure (image2 m (lowerClosure S : Set α) T) = lowerClosure (image2 m S T) := by
  refine le_antisymm (lowerClosure_le.mpr ?_)
    (lowerClosure_mono (image2_subset subset_lowerClosure Subset.rfl))
  rintro _ ⟨x, hx, t, ht, rfl⟩
  obtain ⟨s, hs, hxs⟩ := mem_lowerClosure.mp hx
  exact mem_lowerClosure.mpr ⟨m s t, mem_image2_of_mem hs ht, hm t hxs⟩

theorem lowerClosure_image2_right (hm : ∀ a ⦃b b'⦄, b ≤ b' → m a b ≤ m a b') (S T : Set α) :
    lowerClosure (image2 m S (lowerClosure T : Set α)) = lowerClosure (image2 m S T) := by
  refine le_antisymm (lowerClosure_le.mpr ?_)
    (lowerClosure_mono (image2_subset Subset.rfl subset_lowerClosure))
  rintro _ ⟨s, hs, x, hx, rfl⟩
  obtain ⟨t, ht, hxt⟩ := mem_lowerClosure.mp hx
  exact mem_lowerClosure.mpr ⟨m s t, mem_image2_of_mem hs ht, hm s hxt⟩

theorem conv_assoc (ha : ∀ a b c, m (m a b) c = m a (m b c))
    (hml : ∀ ⦃a a'⦄ b, a ≤ a' → m a b ≤ m a' b) (hmr : ∀ a ⦃b b'⦄, b ≤ b' → m a b ≤ m a b')
    (A B C : LowerSet α) : conv m (conv m A B) C = conv m A (conv m B C) := by
  simp only [conv]
  rw [lowerClosure_image2_left hml, lowerClosure_image2_right hmr, image2_assoc ha]

theorem conv_sup (A B C : LowerSet α) : conv m A (B ⊔ C) = conv m A B ⊔ conv m A C := by
  simp only [conv, LowerSet.coe_sup, image2_union_right, lowerClosure_union]

theorem conv_iSup {ι : Sort*} (A : LowerSet α) (B : ι → LowerSet α) :
    conv m A (⨆ i, B i) = ⨆ i, conv m A (B i) := by
  simp only [conv, LowerSet.coe_iSup, image2_iUnion_right, lowerClosure_iUnion]

/-! ### Commands contain the immediate failures -/

/-- `⊤` annihilates every lower set containing `Z`, when `m y z` reaches every observation for
some `z ∈ Z`. -/
theorem top_conv {Z : Set α} (hab : ∀ x, ∃ y, ∃ z ∈ Z, x ≤ m y z) {A : LowerSet α}
    (hA : Z ⊆ A) : conv m ⊤ A = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨y, z, hz, hy⟩ := hab x
  exact mem_conv.mpr ⟨y, LowerSet.mem_top, z, hA hz, hy⟩

section Relabel

variable {β : Type*} [Preorder β] {f : α → β} {Zα : Set α} {Zβ : Set β}

/-- Relabelling sends immediate failures to immediate failures. -/
theorem subset_pull (hf : Monotone f) (hZ : MapsTo f Zα Zβ) {B : LowerSet β} (hB : Zβ ⊆ B) :
    Zα ⊆ pull f hf B :=
  fun _ hz => hB (hZ hz)

/-- Every immediate failure is the relabelling of one. -/
theorem subset_push (hZ : Zβ ⊆ f '' Zα) {A : LowerSet α} (hA : Zα ⊆ A) : Zβ ⊆ push f A :=
  fun _ hz => let ⟨z, hz', e⟩ := hZ hz; mem_push.mpr ⟨z, hA hz', e.ge⟩

end Relabel

end Obs
