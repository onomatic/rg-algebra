import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.UpperLower.Fibration

/-!
# Relabelling downsets: Frobenius and the back condition

Commands are downsets of observations. A relabelling of observations, a monotone `f : α → β`,
acts on them in two directions:

* `pull f`, `f*`: the preimage. An observation is in `f* B` when its relabelling is in `B`.
* `push f`, `∃_f`: the downward closure of the image.

`push f ⊣ pull f` always (`gc_push_pull`). Parallel composition is built from these and a
meet, `x ∥ y = ∃_m (p₁* x ⋒ p₂* y)`, so its laws need `∃_m` to commute with meets in the
Frobenius form

  `∃_f (A ⊓ f* B) = ∃_f A ⊓ B`.

This is a law about downsets. Here it is shown equivalent to a condition on observations alone,
with no meets: the *back condition* (`Back`). Anything below the relabelling of `a` is, up to
equivalence, the relabelling of something below `a`. Observations are only preordered, so the
lift is up to equivalence. In a partial order it is Mathlib's `Relation.Fibration`.

For observations under the refinement order, the back condition splits by termination label.
Below a failed prefix (`⊥`) it is factorisation lifting. Below an abort (`↯`, reverse prefix)
it is continuation lifting, which needs `f` surjective.

Weak conjunction `⋒` (`wconj`) is built from a second relation `⊑` on observations: `x ⊑ y`
when `x` is an abort that `y` passes through without failing there, or `x = y`. Then `c ⋒ d` is
`c ⊓ d` together with the aborts of one that the other passes through. With `⊑` equality, it is
`⊓` (`wconj_eq_inf`). Frobenius for `⋒` needs more of `f` than for `⊓`: it must respect `⊑`
and lift it both downwards and upwards (`push_wconj_pull`). For the abort relation, the downward
lift is factorisation lifting and the upward lift is continuation lifting, the same two
conditions as before. That these are also necessary is not shown.

`⋒` is the meet of an order on commands in which aborts sit below what passes through them,
but not of the inclusion order. It cannot be intersection of downsets for any order in which
choice is union, since absorption `c ⊔ (c ⋒ d) = c` fails: a run through `a`, weakly conjoined
with an abort at `a`, is that abort. On observations, the closest form is the meet in `⊑`, cut
back to what one side allows (`wconj_eq_under_inf`).

## Main results

* `gc_push_pull` : `∃_f ⊣ f*`.
* `push_inf_pull_le` : `∃_f (A ⊓ f* B) ≤ ∃_f A ⊓ B`, for any monotone `f`.
* `frobenius_iff_back` : Frobenius holds for all `A`, `B` exactly when `f` has the back
  condition.
* `Relation.Fibration.back`, `back_iff_fibration` : the back condition is `Fibration` up to
  equivalence.
* `coe_push` : with `Fibration`, `∃_f` is just the image.
* `push_comp` : `∃_{g ∘ f} = ∃_g ∘ ∃_f`.
* `pull_push_iff` : `g* ∃_f = ∃_f' g'*` round a commuting square exactly when the square has
  the Beck–Chevalley condition, a pullback up to the order.
* `wconj_eq_under_inf` : `A ⋒ B = ↓(⇓A ∩ ⇓B ∩ (A ∪ B))`, the `⊑`-meet cut back to what one
  side allows.
* `inf_le_wconj`, `wconj_eq_inf` : `⋒` contains `⊓`, and is `⊓` when `⊑` is equality.
* `push_wconj_pull` : `∃_f (A ⋒ f* B) = ∃_f A ⋒ B`, when `f` lifts `≤` downwards and `⊑` both
  ways.
-/

namespace Obs

open Set Relation

variable {α β : Type*} [Preorder α] [Preorder β] {f : α → β}

/-- Pull a downset back along a monotone relabelling: `f*`. -/
def pull (f : α → β) (hf : Monotone f) (B : LowerSet β) : LowerSet α :=
  ⟨f ⁻¹' B, B.lower.preimage hf⟩

/-- Push a downset forward along a relabelling: `∃_f`, the downward closure of the image. -/
def push (f : α → β) (A : LowerSet α) : LowerSet β :=
  lowerClosure (f '' A)

@[simp] theorem coe_pull (hf : Monotone f) (B : LowerSet β) :
    (pull f hf B : Set α) = f ⁻¹' B := rfl

theorem mem_push {A : LowerSet α} {z : β} : z ∈ push f A ↔ ∃ a ∈ A, z ≤ f a := by
  simp [push, mem_lowerClosure]

theorem gc_push_pull (hf : Monotone f) : GaloisConnection (push f) (pull f hf) :=
  fun _ _ => lowerClosure_le.trans image_subset_iff

/-- Half of Frobenius holds for any monotone relabelling. -/
theorem push_inf_pull_le (hf : Monotone f) (A : LowerSet α) (B : LowerSet β) :
    push f (A ⊓ pull f hf B) ≤ push f A ⊓ B :=
  le_inf ((gc_push_pull hf).monotone_l inf_le_left)
    (((gc_push_pull hf).monotone_l inf_le_right).trans ((gc_push_pull hf).l_u_le B))

/-- The back condition: anything below the relabelling of `a` is, up to equivalence, the
relabelling of something below `a`. -/
def Back (f : α → β) : Prop :=
  ∀ ⦃a : α⦄ ⦃z : β⦄, z ≤ f a → ∃ a' ≤ a, f a' ≤ z ∧ z ≤ f a'

/-- Frobenius for `∃_f` is exactly the back condition. -/
theorem frobenius_iff_back (hf : Monotone f) :
    (∀ A B, push f (A ⊓ pull f hf B) = push f A ⊓ B) ↔ Back f := by
  refine ⟨fun h a z hz => ?_, fun hb A B => (push_inf_pull_le hf A B).antisymm ?_⟩
  · have hmem : z ∈ push f (LowerSet.Iic a) ⊓ LowerSet.Iic z :=
      ⟨mem_push.mpr ⟨a, LowerSet.mem_Iic_iff.mpr le_rfl, hz⟩, LowerSet.mem_Iic_iff.mpr le_rfl⟩
    rw [← h] at hmem
    obtain ⟨a', ⟨ha', hfa'⟩, hz'⟩ := mem_push.mp hmem
    exact ⟨a', LowerSet.mem_Iic_iff.mp ha', LowerSet.mem_Iic_iff.mp hfa', hz'⟩
  · rintro z ⟨hzA, hzB⟩
    obtain ⟨a, ha, hz⟩ := mem_push.mp hzA
    obtain ⟨a', ha'a, hfa', hz'⟩ := hb hz
    exact mem_push.mpr ⟨a', ⟨A.lower ha'a ha, B.lower hfa' hzB⟩, hz'⟩

theorem _root_.Relation.Fibration.back (h : Fibration (· ≤ ·) (· ≤ ·) f) : Back f :=
  fun _ _ hz => let ⟨a', ha', e⟩ := h hz; ⟨a', ha', e.le, e.ge⟩

theorem back_iff_fibration {β : Type*} [PartialOrder β] {f : α → β} :
    Back f ↔ Fibration (· ≤ ·) (· ≤ ·) f :=
  ⟨fun h _ _ hz => let ⟨a', ha', h₁, h₂⟩ := h hz; ⟨a', ha', h₁.antisymm h₂⟩, Fibration.back⟩

/-- With `Fibration`, the image is already a downset, so `∃_f` is just the image. -/
theorem coe_push (h : Fibration (· ≤ ·) (· ≤ ·) f) (A : LowerSet α) :
    (push f A : Set β) = f '' A :=
  (A.lower.image_fibration h).lowerClosure

theorem push_lowerClosure (hf : Monotone f) (S : Set α) :
    push f (lowerClosure S) = lowerClosure (f '' S) :=
  le_antisymm ((gc_push_pull hf).l_le <| lowerClosure_le.mpr
      fun _ hx => subset_lowerClosure (mem_image_of_mem f hx))
    (lowerClosure_le.mpr ((image_mono subset_lowerClosure).trans subset_lowerClosure))

theorem push_comp {γ : Type*} [Preorder γ] {g : β → γ} (hg : Monotone g) (A : LowerSet α) :
    push (g ∘ f) A = push g (push f A) := by
  change lowerClosure _ = push g (lowerClosure (f '' A))
  rw [push_lowerClosure hg, image_comp]

/-! ### Beck–Chevalley -/

section BeckChevalley

variable {γ ρ : Type*} [Preorder γ] [Preorder ρ] {g : γ → β} {f' : ρ → γ} {g' : ρ → α}

/-- The Beck–Chevalley condition for a square `f ∘ g' = g ∘ f'`: anything whose `g`-image is
below the `f`-image of `a` is below the `f'`-image of something whose `g'`-image is below `a`.
It says the square is a pullback, up to the order. -/
def BeckChevalley (f : α → β) (g : γ → β) (f' : ρ → γ) (g' : ρ → α) : Prop :=
  ∀ ⦃z : γ⦄ ⦃a : α⦄, g z ≤ f a → ∃ p, g' p ≤ a ∧ z ≤ f' p

/-- Half of Beck–Chevalley holds for any commuting square. -/
theorem push_pull_le (hg : Monotone g) (hg' : Monotone g') (hsq : ∀ p, f (g' p) = g (f' p))
    (A : LowerSet α) : push f' (pull g' hg' A) ≤ pull g hg (push f A) :=
  lowerClosure_le.mpr <| by
    rintro _ ⟨p, hp, rfl⟩
    exact show g (f' p) ∈ push f A from mem_push.mpr ⟨g' p, hp, (hsq p).ge⟩

/-- Pulling back after pushing forward is pushing forward after pulling back, round a
commuting square, exactly when the square has the Beck–Chevalley condition. -/
theorem pull_push_iff (hg : Monotone g) (hg' : Monotone g') (hsq : ∀ p, f (g' p) = g (f' p)) :
    (∀ A, pull g hg (push f A) = push f' (pull g' hg' A)) ↔ BeckChevalley f g f' g' := by
  refine ⟨fun h z a hz => ?_, fun hbc A => le_antisymm (fun z hz => ?_) (push_pull_le hg hg' hsq A)⟩
  · have hmem : z ∈ pull g hg (push f (LowerSet.Iic a)) :=
      mem_push.mpr ⟨a, LowerSet.mem_Iic_iff.mpr le_rfl, hz⟩
    rw [h] at hmem
    obtain ⟨p, hp, hz'⟩ := mem_push.mp hmem
    exact ⟨p, LowerSet.mem_Iic_iff.mp hp, hz'⟩
  · obtain ⟨a, ha, hza⟩ := mem_push.mp hz
    obtain ⟨p, hpa, hzp⟩ := hbc hza
    exact mem_push.mpr ⟨p, A.lower hpa ha, hzp⟩

end BeckChevalley

/-! ### Weak conjunction -/

/-- The observations `⊑`-below some member of `S`. -/
def under (r : α → α → Prop) (S : Set α) : Set α :=
  {x | ∃ y ∈ S, r x y}

/-- Weak conjunction relative to `r`, read `⊑`: what both allow, together with what one allows
and is `⊑`-below something the other allows. With `⊑` relating an abort to the runs that pass
through it, these are `c ⊓ d` and the aborts of one that the other passes through. -/
def wconj (r : α → α → Prop) (A B : LowerSet α) : LowerSet α :=
  lowerClosure ((↑A ∩ under r ↑B) ∪ (under r ↑A ∩ ↑B))

omit [Preorder α] in
theorem subset_under {r : α → α → Prop} (hr : ∀ x, r x x) (S : Set α) : S ⊆ under r S :=
  fun x hx => ⟨x, hx, hr x⟩

/-- Weak conjunction is the meet in `⊑`, cut back to what one side allows. The cut removes
the aborts that neither side has, which the `⊑`-meet adds where both pass through one point. -/
theorem wconj_eq_under_inf {r : α → α → Prop} (hr : ∀ x, r x x) (A B : LowerSet α) :
    wconj r A B = lowerClosure (under r ↑A ∩ under r ↑B ∩ (↑A ∪ ↑B)) := by
  rw [wconj]
  congr 1
  ext x
  constructor
  · rintro (⟨hxA, hxB⟩ | ⟨hxA, hxB⟩)
    · exact ⟨⟨subset_under hr _ hxA, hxB⟩, Or.inl hxA⟩
    · exact ⟨⟨hxA, subset_under hr _ hxB⟩, Or.inr hxB⟩
  · rintro ⟨⟨hxA, hxB⟩, hx | hx⟩
    · exact Or.inl ⟨hx, hxB⟩
    · exact Or.inr ⟨hxA, hx⟩

/-- With `⊑` reflexive, weak conjunction contains the meet. -/
theorem inf_le_wconj {r : α → α → Prop} (hr : ∀ x, r x x) (A B : LowerSet α) :
    A ⊓ B ≤ wconj r A B :=
  fun x ⟨hA, hB⟩ => subset_lowerClosure (Or.inl ⟨hA, x, hB, hr x⟩)

/-- With `⊑` equality, weak conjunction is the meet. -/
theorem wconj_eq_inf (A B : LowerSet α) : wconj (· = ·) A B = A ⊓ B := by
  have h (S : Set α) : under (· = ·) S = S := by ext; simp [under]
  rw [wconj, h, h, union_self, ← LowerSet.coe_inf, LowerSet.lowerClosure]

theorem mem_wconj_iff {r : α → α → Prop} {A B : LowerSet α} {x : α} :
    x ∈ wconj r A B ↔ ∃ y, x ≤ y ∧ ((y ∈ A ∧ ∃ z ∈ B, r y z) ∨ ((∃ z ∈ A, r y z) ∧ y ∈ B)) := by
  rw [wconj, mem_lowerClosure]
  exact ⟨fun ⟨y, hy, hxy⟩ => ⟨y, hxy, hy⟩, fun ⟨y, hxy, hy⟩ => ⟨y, hy, hxy⟩⟩

theorem wconj_comm (r : α → α → Prop) (A B : LowerSet α) : wconj r A B = wconj r B A :=
  SetLike.ext fun x => by
    simp only [mem_wconj_iff]
    exact exists_congr fun y => and_congr_right' (or_comm.trans (or_congr and_comm and_comm))

/-- With `⊑` reflexive, weak conjunction is idempotent. -/
theorem wconj_idem {r : α → α → Prop} (hr : ∀ x, r x x) (A : LowerSet α) : wconj r A A = A := by
  refine le_antisymm (fun x hx => ?_) fun x hx =>
    mem_wconj_iff.mpr ⟨x, le_rfl, Or.inl ⟨hx, x, hx, hr x⟩⟩
  obtain ⟨y, hxy, ⟨hy, -⟩ | ⟨-, hy⟩⟩ := mem_wconj_iff.mp hx <;> exact A.lower hxy hy

@[gcongr]
theorem wconj_mono {r : α → α → Prop} {A A' B B' : LowerSet α} (hA : A ≤ A') (hB : B ≤ B') :
    wconj r A B ≤ wconj r A' B' := fun x hx => by
  obtain ⟨y, hxy, ⟨hy, z, hz, hyz⟩ | ⟨⟨z, hz, hyz⟩, hy⟩⟩ := mem_wconj_iff.mp hx
  · exact mem_wconj_iff.mpr ⟨y, hxy, Or.inl ⟨hA hy, z, hB hz, hyz⟩⟩
  · exact mem_wconj_iff.mpr ⟨y, hxy, Or.inr ⟨⟨z, hA hz, hyz⟩, hB hy⟩⟩

/-- Weak conjunction distributes over joins of lower sets, the empty one included. -/
theorem wconj_iSup {r : α → α → Prop} {ι : Sort*} (A : LowerSet α) (B : ι → LowerSet α) :
    wconj r A (⨆ i, B i) = ⨆ i, wconj r A (B i) :=
  SetLike.ext fun x => by
    simp only [LowerSet.mem_iSup_iff, mem_wconj_iff]
    constructor
    · rintro ⟨y, hxy, ⟨hy, z, ⟨i, hz⟩, hyz⟩ | ⟨hz, ⟨i, hy⟩⟩⟩
      · exact ⟨i, y, hxy, Or.inl ⟨hy, z, hz, hyz⟩⟩
      · exact ⟨i, y, hxy, Or.inr ⟨hz, hy⟩⟩
    · rintro ⟨i, y, hxy, ⟨hy, z, hz, hyz⟩ | ⟨hz, hy⟩⟩
      · exact ⟨y, hxy, Or.inl ⟨hy, z, ⟨i, hz⟩, hyz⟩⟩
      · exact ⟨y, hxy, Or.inr ⟨hz, ⟨i, hy⟩⟩⟩

theorem wconj_sup {r : α → α → Prop} (A B C : LowerSet α) :
    wconj r A (B ⊔ C) = wconj r A B ⊔ wconj r A C := by
  rw [sup_eq_iSup, sup_eq_iSup, wconj_iSup]
  exact iSup_congr fun b => by cases b <;> rfl

/-- Abort annihilates every lower set containing `Z`, when every observation is below one
`⊑`-below an immediate failure: an abort before anything happens. -/
theorem top_wconj {r : α → α → Prop} {Z : Set α} (hab : ∀ x, ∃ y, x ≤ y ∧ ∃ z ∈ Z, r y z)
    {A : LowerSet α} (hA : Z ⊆ A) : wconj r ⊤ A = ⊤ :=
  top_unique fun x _ =>
    let ⟨y, hxy, z, hz, hyz⟩ := hab x
    mem_wconj_iff.mpr ⟨y, hxy, Or.inl ⟨LowerSet.mem_top, z, hA hz, hyz⟩⟩

/-- The condition for `f*` to commute with weak conjunction: a `⊑`-step out of something above
the relabelling of `x` comes, up to `≤`, from one out of something above `x`. -/
def WLift (f : α → β) (rα : α → α → Prop) (rβ : β → β → Prop) : Prop :=
  ∀ ⦃x : α⦄ ⦃y z : β⦄, f x ≤ y → rβ y z → ∃ y' z', x ≤ y' ∧ f y' ≤ y ∧ rα y' z' ∧ f z' ≤ z

/-- `f*` commutes with weak conjunction, for `f` respecting `⊑` with `WLift`. -/
theorem pull_wconj {rα : α → α → Prop} {rβ : β → β → Prop} (hf : Monotone f)
    (hr : ∀ ⦃x y⦄, rα x y → rβ (f x) (f y)) (hl : WLift f rα rβ) (A B : LowerSet β) :
    pull f hf (wconj rβ A B) = wconj rα (pull f hf A) (pull f hf B) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨y, hxy, ⟨hy, z, hz, hyz⟩ | ⟨⟨z, hz, hyz⟩, hy⟩⟩ :=
      mem_wconj_iff.mp (show f x ∈ wconj rβ A B from hx)
    · obtain ⟨y', z', hxy', hy', hyz', hz'⟩ := hl hxy hyz
      exact mem_wconj_iff.mpr ⟨y', hxy', Or.inl ⟨A.lower hy' hy, z', B.lower hz' hz, hyz'⟩⟩
    · obtain ⟨y', z', hxy', hy', hyz', hz'⟩ := hl hxy hyz
      exact mem_wconj_iff.mpr ⟨y', hxy', Or.inr ⟨⟨z', A.lower hz' hz, hyz'⟩, B.lower hy' hy⟩⟩
  · obtain ⟨y, hxy, ⟨hy, z, hz, hyz⟩ | ⟨⟨z, hz, hyz⟩, hy⟩⟩ := mem_wconj_iff.mp hx
    · exact mem_wconj_iff.mpr ⟨f y, hf hxy, Or.inl ⟨hy, f z, hz, hr hyz⟩⟩
    · exact mem_wconj_iff.mpr ⟨f y, hf hxy, Or.inr ⟨⟨f z, hz, hr hyz⟩, hy⟩⟩

/-- An involution respecting `⊑` has `WLift`. -/
theorem wlift_of_involutive {r : α → α → Prop} {σ : α → α} (hσ : ∀ x, σ (σ x) = x)
    (hm : Monotone σ) (hr : ∀ ⦃x y⦄, r x y → r (σ x) (σ y)) : WLift σ r r :=
  fun x y z hxy hyz => ⟨σ y, σ z, (hσ x).symm.le.trans (hm hxy), (hσ y).le, hr hyz, (hσ z).le⟩

/-- Pushing forward along a map respecting `⊑` is at most a homomorphism for weak
conjunction. -/
theorem push_wconj_le {rα : α → α → Prop} {rβ : β → β → Prop} (hf : Monotone f)
    (hr : ∀ ⦃x y⦄, rα x y → rβ (f x) (f y)) (A B : LowerSet α) :
    push f (wconj rα A B) ≤ wconj rβ (push f A) (push f B) := fun x hx => by
  obtain ⟨a, ha, hxa⟩ := mem_push.mp hx
  obtain ⟨y, hay, ⟨hy, z, hz, hyz⟩ | ⟨⟨z, hz, hyz⟩, hy⟩⟩ := mem_wconj_iff.mp ha
  · exact mem_wconj_iff.mpr ⟨f y, hxa.trans (hf hay), Or.inl ⟨mem_push.mpr ⟨y, hy, le_rfl⟩,
      f z, mem_push.mpr ⟨z, hz, le_rfl⟩, hr hyz⟩⟩
  · exact mem_wconj_iff.mpr ⟨f y, hxa.trans (hf hay), Or.inr ⟨⟨f z, mem_push.mpr ⟨z, hz, le_rfl⟩,
      hr hyz⟩, mem_push.mpr ⟨y, hy, le_rfl⟩⟩⟩

/-- Frobenius for weak conjunction. Besides the back condition for `≤`, the relabelling must
respect `⊑` and lift it in both directions: something `⊑`-below the relabelling of `a`
comes from something `⊑`-below `a` (`hdown`), and likewise above (`hup`). With `⊑` relating
aborts to the runs through them, these are factorisation lifting and continuation lifting. -/
theorem push_wconj_pull {rα : α → α → Prop} {rβ : β → β → Prop} (hf : Monotone f)
    (hfib : Fibration (· ≤ ·) (· ≤ ·) f) (hr : ∀ ⦃x y⦄, rα x y → rβ (f x) (f y))
    (hdown : Fibration rα rβ f) (hup : Fibration (flip rα) (flip rβ) f)
    (A : LowerSet α) (B : LowerSet β) :
    push f (wconj rα A (pull f hf B)) = wconj rβ (push f A) B := by
  rw [wconj, push_lowerClosure hf]
  refine le_antisymm (lowerClosure_mono ?_) (lowerClosure_le.mpr ?_)
  · rintro _ ⟨x, ⟨hxA, y, hyB, hxy⟩ | ⟨⟨a, haA, hxa⟩, hxB⟩, rfl⟩
    · exact Or.inl ⟨mem_push.mpr ⟨x, hxA, le_rfl⟩, f y, hyB, hr hxy⟩
    · exact Or.inr ⟨⟨f a, mem_push.mpr ⟨a, haA, le_rfl⟩, hr hxa⟩, hxB⟩
  · rintro v (⟨hvA, b, hbB, hvb⟩ | ⟨⟨u, huA, hvu⟩, hvB⟩)
    · obtain ⟨a, haA, hva⟩ := mem_push.mp hvA
      obtain ⟨a', ha'a, rfl⟩ := hfib hva
      obtain ⟨y, hay, rfl⟩ := hup (a := a') (b := b) hvb
      exact subset_lowerClosure ⟨a', Or.inl ⟨A.lower ha'a haA, y, hbB, hay⟩, rfl⟩
    · obtain ⟨a, haA, hua⟩ := mem_push.mp huA
      obtain ⟨a', ha'a, rfl⟩ := hfib hua
      obtain ⟨a'', ha'', rfl⟩ := hdown hvu
      exact subset_lowerClosure ⟨a'', Or.inr ⟨⟨a', A.lower ha'a haA, ha''⟩, hvB⟩, rfl⟩

end Obs
