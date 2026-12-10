import RGAlgebra.Forward
import RGAlgebra.Idle
import Mathlib.Order.Closure

/-!
# Closing under a rely

`rely r ⋒ c` is `c` run in an environment kept to `r`: everything `c` does, and aborting once
the environment breaks `r`. Closing under the rely is a *nucleus* on the command algebra:
monotone, inflationary (`le_rely_conj`) and idempotent (`rely_conj_idem`), so a closure
operator (`relyClosure`), and lax for sequential composition,
`(rely r ⋒ c) ⨾ (rely r ⋒ d) ≤ rely r ⋒ (c ⨾ d)` (`rely_conj_seq_le`). So closing the pieces of
a sequence and then the whole is closing the whole (`rely_conj_seq`), and the commands it fixes
compose by closing their composition. Weak conjunction does not distribute over sequential
composition; this is what holds instead. The laws are stated on `rely r ⋒ c` itself, so they
rewrite what other laws produce.

Two commands are *equal under the rely* when their closures are equal. Rely-guarantee
specifications are closed (`rely_conj_rgt`, `rely_conj_assert_seq_rgt`), so a command may be
replaced by one equal to it under the rely wherever such a specification is concerned. For
programs (`Comp`) the closure acts on divergence and on each result's returns
(`Comp.relyClose`), and is again a nucleus, lax for bind (`Comp.relyClose_bind`); equality
under the rely (`Comp.RelyEq`) is therefore a congruence for bind (`Comp.RelyEq.bind`), and
specifications and rely-guarantee triples transfer along it (`Comp.RelyEq.le_spec`,
`Comp.RelyEq.rgTriple`). Divergence is compared as well as returns: a program's returns at
each result include its divergence, so returns alone do not determine it.

Two ways to show equality under the rely: refinements both ways up to the closure
(`rely_conj_eq_of_le`), and the same with a guard the rely keeps (`rely_conj_eq_of_sandwich`).
An instruction run with environment steps around it, `idle ⨾ c ⨾ idle` (`rawPadded`), is
within the instruction with rely-closed idling around it (`relyPadded`), which is within the
closure of the raw one (`relyPadded_collect`), so the two are equal under the rely
(`rely_conj_relyPadded`); and stable guards survive the padding (`relyIdle_invariant`), so a
padded instruction closed under the rely keeps the instruction's Hoare triple between guards the
rely keeps (`rely_conj_rawPadded_htriple`).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  {r : Set (α × α)} {c d : C}

theorem rely_conj_idem (r : Set (α × α)) (c : C) : rely r ⋒ (rely r ⋒ c) = rely r ⋒ c := by
  rw [← conj_assoc, conj_idem]

/-- Closing under the rely is a closure operator. -/
def relyClosure (r : Set (α × α)) : ClosureOperator C :=
  ClosureOperator.mk' (rely r ⋒ ·) (fun _ _ h => conj_mono_right _ h) (le_rely_conj r)
    fun c => (rely_conj_idem r c).le

/-- Lax for sequential composition: the rely introduced around each piece is collected at the
outside. -/
theorem rely_conj_seq_le (r : Set (α × α)) (c d : C) :
    (rely r ⋒ c) ⨾ (rely r ⋒ d) ≤ rely r ⋒ (c ⨾ d) :=
  (conj_seq_le _ _ _ _).trans (conj_mono (rgSpec_seq _ _) le_rfl)

/-- So closing the pieces of a sequence and then the whole is closing the whole: the closure
is a nucleus. -/
theorem rely_conj_seq (r : Set (α × α)) (c d : C) :
    rely r ⋒ ((rely r ⋒ c) ⨾ (rely r ⋒ d)) = rely r ⋒ (c ⨾ d) :=
  le_antisymm ((conj_mono_right _ (rely_conj_seq_le r c d)).trans_eq (rely_conj_idem r _))
    (conj_mono_right _ (seq_mono (le_rely_conj r c) (le_rely_conj r d)))

/-- Sequences equal under the rely piece by piece are equal under it. -/
theorem rely_conj_seq_congr {c' d' : C} (hc : rely r ⋒ c = rely r ⋒ c')
    (hd : rely r ⋒ d = rely r ⋒ d') : rely r ⋒ (c ⨾ d) = rely r ⋒ (c' ⨾ d') := by
  rw [← rely_conj_seq, hc, hd, rely_conj_seq]

theorem rely_conj_iSup {ι : Sort*} [Nonempty ι] (r : Set (α × α)) (c : ι → C) :
    rely r ⋒ (⨆ i, c i) = ⨆ i, rely r ⋒ c i := by
  rw [iSup, conj_sSup _ (Set.range_nonempty _), iSup_range]

@[simp] theorem rely_conj_bot (r : Set (α × α)) : rely r ⋒ (⊥ : C) = ⊥ :=
  rgSpec_conj_bot r Set.univ

/-- A test first passes through. -/
theorem rely_conj_test_seq (r : Set (α × α)) (p : Set α) (c : C) :
    rely r ⋒ (τ p ⨾ c) = τ p ⨾ (rely r ⋒ c) :=
  rgSpec_conj_test_seq r Set.univ p c

/-- Never returning is kept. -/
theorem rely_conj_seq_bot (r : Set (α × α)) (c : C) :
    rely r ⋒ (c ⨾ ⊥) = (rely r ⋒ c) ⨾ ⊥ := by
  simpa only [show (∅ : Set α) = ⊥ from rfl, test_bot] using conj_seq_test (rely r : C) c ∅

/-- A rely-guarantee specification is closed under its rely. -/
@[simp] theorem rely_conj_rgt (r g q : Set (α × α)) : rely r ⋒ (rgt r g q : C) = rgt r g q := by
  change rely r ⋒ (guar g ⋒ rely r ⋒ tspec q) = _
  calc (rely r : C) ⋒ (guar g ⋒ rely r ⋒ tspec q) = guar g ⋒ (rely r ⋒ rely r) ⋒ tspec q := by
        ac_rfl
    _ = rgt r g q := by rw [conj_idem]; rfl

/-- So is one with its precondition asserted. -/
@[simp] theorem rely_conj_assert_seq_rgt (r g q : Set (α × α)) (p : Set α) :
    rely r ⋒ (assert p ⨾ rgt r g q : C) = assert p ⨾ rgt r g q := by
  rw [assert_seq, conj_sup, rely_conj_test_seq, rely_conj_test_seq, rely_conj_rgt, conj_abort]

/-! ### Equal under the rely -/

/-- Refinements both ways, up to the closure: equal under the rely. -/
theorem rely_conj_eq_of_le (h₁ : c ≤ rely r ⋒ d) (h₂ : d ≤ rely r ⋒ c) :
    rely r ⋒ c = rely r ⋒ d :=
  le_antisymm ((conj_mono_right _ h₁).trans_eq (rely_conj_idem r d))
    ((conj_mono_right _ h₂).trans_eq (rely_conj_idem r c))

/-- Guarded sandwiches: `a` within `a'` within the closure of `a`, the same for `b`, and the
middle ones equal from `p`. Then `a` and `b` are equal under the rely from `p`. -/
theorem rely_conj_eq_of_sandwich (p : Set α) {a b a' b' : C}
    (ha : a ≤ a') (ha' : a' ≤ rely r ⋒ a) (hb : b ≤ b') (hb' : b' ≤ rely r ⋒ b)
    (he : (τ p : C) ⨾ a' = τ p ⨾ b') :
    rely r ⋒ (τ p ⨾ a) = rely r ⋒ (τ p ⨾ b) := by
  refine rely_conj_eq_of_le ?_ ?_ <;> rw [rely_conj_test_seq]
  · exact ((seq_mono_right _ ha).trans_eq he).trans (seq_mono_right _ hb')
  · exact ((seq_mono_right _ hb).trans_eq he.symm).trans (seq_mono_right _ ha')

/-! ### Padding by the environment -/

/-- Idling with the environment kept to `r`. -/
def relyIdle (r : Set (α × α)) : C := rely r ⋒ idle

/-- An invariant of one weak conjunct is an invariant of their conjunction. -/
theorem HTriple.conj_left {p : Set α} {c d : C} (h : HTriple p c p) : HTriple p (c ⋒ d) p := by
  unfold HTriple at h ⊢
  rw [Tests.test_seq_conj]
  calc (τ p ⨾ c) ⋒ (τ p ⨾ d) ≤ (c ⨾ τ p) ⋒ d := conj_mono h (test_seq_le p d)
    _ = (c ⋒ d) ⨾ τ p := by rw [conj_comm, conj_seq_test, conj_comm d c]

/-- Weak conjunction keeps a triple of one conjunct. -/
theorem HTriple.conj_right {p q : Set α} {c d : C} (h : HTriple p c q) :
    HTriple p (d ⋒ c) q := by
  unfold HTriple at h ⊢
  rw [Tests.test_seq_conj]
  exact (conj_mono (test_seq_le p d) h).trans_eq (conj_seq_test d c q)

/-- A guard the rely keeps survives idling under it. -/
theorem relyIdle_invariant [InfiniteSync C α] (r : Set (α × α)) (p : Set α) (hp : Stable p r) :
    HTriple p (relyIdle r : C) p := by
  have hgi : (guar (Set.diagonal α) : C) ⋒ idle = idle :=
    le_antisymm (guar_conj_le _ _)
      ((conj_idem _).symm.le.trans (conj_mono idle_le_guar le_rfl))
  have hi : (relyIdle r : C) = rgSpec r (Set.diagonal α) ⋒ idle := by
    rw [← rely_conj_guar_eq, conj_assoc, hgi]
    rfl
  rw [hi]
  refine HTriple.conj_left (rgSpec_htriple ?_)
  rintro ⟨s, t⟩ (h | h) hs
  · exact hp (s, t) h hs
  · change s = t at h
    exact h ▸ hs

/-- An instruction with rely-closed idling around it. -/
def relyPadded (r : Set (α × α)) (c : C) : C := relyIdle r ⨾ c ⨾ relyIdle r

/-- An instruction with the environment's steps around it. -/
def rawPadded (c : C) : C := idle ⨾ c ⨾ idle

theorem rawPadded_le (r : Set (α × α)) (c : C) : rawPadded c ≤ (relyPadded r c : C) :=
  seq_mono (seq_mono_left (le_rely_conj r idle) _) (le_rely_conj r idle)

/-- The rely around the padding is collected at the outside. -/
theorem relyPadded_collect (r : Set (α × α)) (c : C) :
    relyPadded r c ≤ rely r ⋒ rawPadded c :=
  (seq_mono_left ((seq_mono_right _ (le_rely_conj r c)).trans (rely_conj_seq_le r idle c))
    _).trans (rely_conj_seq_le r (idle ⨾ c) idle)

/-- So padding with rely-closed idling is equal under the rely to padding with the
environment's steps. -/
theorem rely_conj_relyPadded (r : Set (α × α)) (c : C) :
    rely r ⋒ relyPadded r c = rely r ⋒ rawPadded c :=
  rely_conj_eq_of_le (relyPadded_collect r c) ((rawPadded_le r c).trans (le_rely_conj r _))

/-- An instruction padded with the environment's steps, closed under the rely, takes a guard the
rely keeps to one it keeps, as the instruction does. -/
theorem rely_conj_rawPadded_htriple [InfiniteSync C α] {p q : Set α} (hp : Stable p r)
    (hq : Stable q r) (h : HTriple p c q) : HTriple p (rely r ⋒ rawPadded c) q := by
  rw [← rely_conj_relyPadded]
  exact HTriple.conj_right (((relyIdle_invariant r p hp).seq h).seq (relyIdle_invariant r q hq))

/-! ### Programs -/

namespace Comp

variable {β γ : Type}

/-- A program in an environment kept to `r`: its divergence and each result's returns closed
under the rely. -/
def relyClose (r : Set (α × α)) (m : Comp C β) : Comp C β where
  div := rely r ⋒ m.div
  ret b := rely r ⋒ m.ret b
  div_seq_bot := by rw [← rely_conj_seq_bot, m.div_seq_bot]
  ret_seq_bot b := by rw [← rely_conj_seq_bot, m.ret_seq_bot]

@[simp] theorem relyClose_div (r : Set (α × α)) (m : Comp C β) :
    (m.relyClose r).div = rely r ⋒ m.div := rfl

@[simp] theorem relyClose_ret (r : Set (α × α)) (m : Comp C β) (b : β) :
    (m.relyClose r).ret b = rely r ⋒ m.ret b := rfl

theorem le_relyClose (r : Set (α × α)) (m : Comp C β) : m ≤ m.relyClose r :=
  ⟨le_rely_conj r _, fun _ => le_rely_conj r _⟩

@[gcongr] theorem relyClose_mono {m n : Comp C β} (h : m ≤ n) : m.relyClose r ≤ n.relyClose r :=
  ⟨conj_mono_right _ h.1, fun b => conj_mono_right _ (h.2 b)⟩

@[simp] theorem relyClose_idem (r : Set (α × α)) (m : Comp C β) :
    (m.relyClose r).relyClose r = m.relyClose r :=
  ext (rely_conj_idem r _) fun _ => rely_conj_idem r _

/-- Bind closes like sequential composition: closing the parts and then the whole is closing
the whole. -/
theorem relyClose_bind [Nonempty β] (r : Set (α × α)) (m : Comp C β) (k : β → Comp C γ) :
    (m.relyClose r >>= fun b => (k b).relyClose r).relyClose r = (m >>= k).relyClose r := by
  refine ext ?_ fun g => ?_ <;>
  simp only [relyClose_div, relyClose_ret, bind_div, bind_ret, conj_sup, rely_conj_iSup,
    rely_conj_idem, rely_conj_seq]

/-- Equal under the rely: alike in divergence and in each result's returns, once closed. -/
def RelyEq (r : Set (α × α)) (m n : Comp C β) : Prop := m.relyClose r = n.relyClose r

namespace RelyEq

variable {m n o : Comp C β}

theorem iff : RelyEq r m n ↔ rely r ⋒ m.div = rely r ⋒ n.div ∧
    ∀ b, rely r ⋒ m.ret b = rely r ⋒ n.ret b :=
  ⟨fun h => ⟨congrArg Comp.div h, fun b => congrFun (congrArg Comp.ret h) b⟩,
    fun ⟨hd, hr⟩ => ext hd hr⟩

@[refl] theorem refl (r : Set (α × α)) (m : Comp C β) : RelyEq r m m := rfl

@[symm] theorem symm (h : RelyEq r m n) : RelyEq r n m := Eq.symm h

theorem trans (h₁ : RelyEq r m n) (h₂ : RelyEq r n o) : RelyEq r m o := Eq.trans h₁ h₂

/-- Refinements both ways, up to the closure. -/
theorem of_le (h₁ : m ≤ n.relyClose r) (h₂ : n ≤ m.relyClose r) : RelyEq r m n :=
  le_antisymm ((relyClose_mono h₁).trans_eq (relyClose_idem r n))
    ((relyClose_mono h₂).trans_eq (relyClose_idem r m))

/-- A congruence for bind. -/
theorem bind [Nonempty β] {k k' : β → Comp C γ} (hm : RelyEq r m n)
    (hk : ∀ b, RelyEq r (k b) (k' b)) : RelyEq r (m >>= k) (n >>= k') := by
  unfold RelyEq at *
  rw [← relyClose_bind, hm, funext hk, relyClose_bind]

/-- Refinement of a specification closed under the rely transfers. -/
theorem le_spec [Nonempty β] {Q : β → C} (h : RelyEq r m n)
    (hQ : ∀ b, rely r ⋒ Q b = Q b) (hn : n ≤ spec Q) : m ≤ spec Q := by
  have hS : (spec Q).relyClose r = spec Q := by
    refine ext ?_ fun b => ?_
    · rw [relyClose_div, spec_div, rely_conj_iSup]
      simp only [rely_conj_seq_bot, hQ]
    · change rely r ⋒ (Q b ⊔ (spec Q).div) = Q b ⊔ (spec Q).div
      rw [conj_sup, hQ, spec_div, rely_conj_iSup]
      simp only [rely_conj_seq_bot, hQ]
  calc m ≤ m.relyClose r := le_relyClose r m
    _ = n.relyClose r := h
    _ ≤ (spec Q).relyClose r := relyClose_mono hn
    _ = spec Q := hS

/-- Rely-guarantee triples under the rely transfer. -/
theorem rgTriple [Nonempty β] {g : Set (α × α)} {p : Set α} {q : β → Set α}
    (h : RelyEq r m n) (hn : RGTriple r g p n q) : RGTriple r g p m q :=
  rgTriple_iff_le_spec_assert.mpr
    (h.le_spec (fun _ => rely_conj_assert_seq_rgt _ _ _ _) (rgTriple_iff_le_spec_assert.mp hn))

end RelyEq

end Comp

end RGAlgebra
