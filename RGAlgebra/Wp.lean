import RGAlgebra.CompSpec

/-!
# Weakest preconditions as residuals

Sequential composition preserves all joins on the left, so `· ⨾ d` has a right adjoint, the
weakest prespecification of Hoare and He:

    x ⨾ d ≤ s  ↔  x ≤ resid s d                  (`le_resid_iff`)

It is a predicate transformer on commands, and its laws come from the adjunction, not from the
model: it is exact for sequential composition (`resid_seq`), conjunctive (`resid_inf`), and turns
choice into meet (`resid_sup_right`).

For programs sorted by outcome, the weakest precondition of `m` for a postcondition family
`Q : β → C` is the weakest command `x` such that running `x` and then `m` meets `Comp.spec Q`
(`Comp.wp`, `Comp.le_wp_iff`). A program meets a specification exactly when `nil` is below its
weakest precondition (`Comp.le_spec_iff`), returning is the specification at the result
(`Comp.wp_pure`), and bind composes weakest preconditions exactly (`Comp.wp_bind`), because the
bind rule is an equivalence (`Comp.bind_le_spec_iff`). Preconditions and postconditions are
commands, so nothing is lost by projecting to predicates on states.

## Main results

* `le_resid_iff`, `resid_seq`, `resid_inf`, `resid_sup_right` : the residual of `⨾`.
* `Comp.le_wp_iff`, `Comp.le_spec_iff` : weakest preconditions of programs.
* `Comp.wp_pure`, `Comp.wp_bind` : they commute with the monad, exactly.
-/

namespace RGAlgebra

open SeqAlgebra

section Resid

variable {C : Type*} [SeqAlgebra C] {s s' d d' x : C}

/-- The weakest prespecification: the weakest `x` with `x ⨾ d ≤ s`. -/
def resid (s d : C) : C := sSup {x | x ⨾ d ≤ s}

theorem le_resid_iff : x ≤ resid s d ↔ x ⨾ d ≤ s := by
  refine ⟨fun h => (seq_mono_left h d).trans ?_, fun h => le_sSup h⟩
  rw [resid, sSup_seq]
  exact iSup₂_le fun _ h => h

theorem resid_seq_le (s d : C) : resid s d ⨾ d ≤ s := le_resid_iff.mp le_rfl

theorem gc_seq_resid (d : C) : GaloisConnection (· ⨾ d) (resid · d) :=
  fun _ _ => le_resid_iff.symm

@[gcongr] theorem resid_mono_left (h : s ≤ s') : resid s d ≤ resid s' d :=
  (gc_seq_resid d).monotone_u h

@[gcongr] theorem resid_anti_right (h : d ≤ d') : resid s d' ≤ resid s d :=
  le_resid_iff.mpr ((seq_mono_right _ h).trans (resid_seq_le s d'))

/-- Exact for sequential composition: the adjoints compose. -/
theorem resid_seq (s d₁ d₂ : C) : resid s (d₁ ⨾ d₂) = resid (resid s d₂) d₁ :=
  eq_of_forall_le_iff fun x => by
    rw [le_resid_iff, le_resid_iff, le_resid_iff, SeqAlgebra.seq_assoc]

/-- Conjunctive. -/
theorem resid_inf (s s' d : C) : resid (s ⊓ s') d = resid s d ⊓ resid s' d :=
  (gc_seq_resid d).u_inf

theorem resid_iInf {ι : Sort*} (f : ι → C) (d : C) : resid (⨅ i, f i) d = ⨅ i, resid (f i) d :=
  (gc_seq_resid d).u_iInf

/-- Choice becomes meet. -/
theorem resid_sup_right (s d d' : C) : resid s (d ⊔ d') = resid s d ⊓ resid s d' :=
  eq_of_forall_le_iff fun x => by
    rw [le_inf_iff, le_resid_iff, le_resid_iff, le_resid_iff, seq_sup_right, sup_le_iff]

theorem resid_nil (s : C) : resid s nil = s :=
  eq_of_forall_le_iff fun x => by rw [le_resid_iff, seq_nil]

theorem resid_top (d : C) : resid ⊤ d = ⊤ := top_le_iff.mp (le_resid_iff.mpr le_top)

end Resid

/-- Bind distributes into a conditional, in any monad. -/
theorem ite_bind {m : Type → Type*} [Monad m] {α β : Type} {p : Prop} [Decidable p]
    (x y : m α) (k : α → m β) : (if p then x else y) >>= k = if p then x >>= k else y >>= k := by
  split <;> rfl

namespace Comp

variable {C : Type*} [SeqAlgebra C] {β γ : Type}

/-- Run a command, then a program. -/
def seqL (x : C) (m : Comp C β) : Comp C β where
  div := x ⨾ m.div
  ret b := x ⨾ m.ret b
  div_seq_bot := by rw [SeqAlgebra.seq_assoc, m.div_seq_bot]
  ret_seq_bot b := by rw [SeqAlgebra.seq_assoc, m.ret_seq_bot]

theorem cmd_bind_eq (x : C) (m : Comp C β) : (cmd x >>= fun _ => m) = seqL x m := by
  refine ext ?_ fun b => ?_
  · change x ⨾ ⊥ ⊔ ⨆ _ : Unit, x ⨾ m.div = x ⨾ m.div
    rw [iSup_const]
    exact sup_eq_right.mpr (seq_mono_right x bot_le)
  · change x ⨾ ⊥ ⊔ ⨆ _ : Unit, x ⨾ m.ret b = x ⨾ m.ret b
    rw [iSup_const]
    exact sup_eq_right.mpr (seq_mono_right x bot_le)

theorem seqL_nil (m : Comp C β) : seqL nil m = m :=
  ext (SeqAlgebra.nil_seq _) fun _ => SeqAlgebra.nil_seq _

theorem seqL_bind (x : C) (m : Comp C β) (k : β → Comp C γ) :
    seqL x (m >>= k) = seqL x m >>= k := by
  rw [← cmd_bind_eq, ← cmd_bind_eq, bind_assoc]

@[gcongr] theorem seqL_mono {x y : C} (h : x ≤ y) (m : Comp C β) : seqL x m ≤ seqL y m :=
  ⟨seq_mono_left h _, fun _ => seq_mono_left h _⟩

/-- The weakest precondition of `m` for `Q`: the weakest command after which `m` meets
`spec Q`. -/
def wp (m : Comp C β) (Q : β → C) : C :=
  resid (spec Q).div m.div ⊓ ⨅ b, resid ((spec Q).ret b) (m.ret b)

theorem le_wp_iff {x : C} {m : Comp C β} {Q : β → C} : x ≤ wp m Q ↔ seqL x m ≤ spec Q := by
  rw [wp, le_inf_iff, le_iInf_iff, le_resid_iff, le_def]
  simp only [le_resid_iff]
  rfl

theorem seqL_wp_le (m : Comp C β) (Q : β → C) : seqL (wp m Q) m ≤ spec Q :=
  le_wp_iff.mp le_rfl

/-- A program meets a specification exactly when `nil` is below its weakest precondition. -/
theorem le_spec_iff {m : Comp C β} {Q : β → C} : m ≤ spec Q ↔ nil ≤ wp m Q := by
  rw [le_wp_iff, seqL_nil]

theorem le_spec_of_le_wp {m : Comp C β} {Q : β → C} {x : C} (h : x ≤ wp m Q) (hx : nil ≤ x) :
    m ≤ spec Q :=
  le_spec_iff.mpr (hx.trans h)

@[gcongr] theorem wp_mono {m : Comp C β} {Q Q' : β → C} (h : ∀ b, Q b ≤ Q' b) : wp m Q ≤ wp m Q' :=
  le_wp_iff.mpr ((seqL_wp_le m Q).trans (spec_mono h))

/-- A program refining another has at least its weakest preconditions. -/
@[gcongr] theorem wp_anti {m m' : Comp C β} (h : m ≤ m') (Q : β → C) : wp m' Q ≤ wp m Q :=
  le_wp_iff.mpr (le_trans ⟨seq_mono_right _ h.1, fun b => seq_mono_right _ (h.2 b)⟩
    (seqL_wp_le m' Q))

/-- So a program can be replaced by a specification it meets. -/
theorem le_wp_of_le_spec {x : C} {m : Comp C β} {P Q : β → C} (h : m ≤ spec P)
    (hP : x ≤ wp (spec P) Q) : x ≤ wp m Q :=
  hP.trans (wp_anti h Q)

/-- What never returns is in every weakest precondition. -/
theorem spec_div_seq (Q : β → C) (c : C) : (spec Q).div ⨾ c = (spec Q).div :=
  (spec Q).div_seq c

/-- Returning is the specification at the result. -/
theorem wp_pure (b : β) (Q : β → C) : wp (pure b : Comp C β) Q = (spec Q).ret b := by
  refine eq_of_forall_le_iff fun x => ?_
  rw [le_wp_iff, le_def]
  change (x ⨾ ⊥ ≤ (spec Q).div ∧ ∀ b', x ⨾ unit b b' ≤ (spec Q).ret b') ↔ _
  constructor
  · rintro ⟨-, h⟩
    simpa [unit_self, seq_nil] using h b
  · intro h
    have hdiv : x ⨾ ⊥ ≤ (spec Q).div := by
      calc x ⨾ ⊥ ≤ (spec Q).ret b ⨾ ⊥ := seq_mono_left h _
        _ = (spec Q).div := (spec Q).ret_seq_bot b
    refine ⟨hdiv, fun b' => ?_⟩
    by_cases hb : b' = b
    · subst hb
      rwa [unit_self, seq_nil]
    · rw [unit_of_ne hb]
      exact hdiv.trans ((spec Q).div_le_ret b')

theorem le_wp_pure {x : C} {b : β} {Q : β → C} (h : x ≤ Q b) : x ≤ wp (pure b : Comp C β) Q :=
  h.trans ((le_spec_ret Q b).trans (wp_pure b Q).ge)

/-- The bind rule is an equivalence: a program and then a continuation meets a specification
exactly when the program meets the weakest preconditions of the continuation. -/
theorem bind_le_spec_iff [Nonempty β] {m : Comp C β} {k : β → Comp C γ} {R : γ → C} :
    m >>= k ≤ spec R ↔ m ≤ spec fun b => wp (k b) R := by
  -- The weakest preconditions of the continuation diverge no more than `R` allows.
  have hW : (spec fun b => wp (k b) R).div ≤ (spec R).div := by
    refine iSup_le fun b => ?_
    calc wp (k b) R ⨾ ⊥ ≤ wp (k b) R ⨾ (k b).div := seq_mono_right _ bot_le
      _ ≤ (spec R).div := (seqL_wp_le (k b) R).1
  constructor
  · intro h
    rw [le_def, bind_div] at h
    obtain ⟨hd, hr⟩ := h
    simp only [bind_ret] at hr
    -- The program's own non-returning runs are below every weakest precondition.
    have hdiv (b : β) : m.div ≤ wp (k b) R := le_wp_iff.mpr
      ⟨by change m.div ⨾ (k b).div ≤ _; rw [m.div_seq]; exact le_sup_left.trans hd,
        fun g => by
          change m.div ⨾ (k b).ret g ≤ _; rw [m.div_seq]; exact le_sup_left.trans (hr g)⟩
    obtain ⟨b₀⟩ := ‹Nonempty β›
    have hmdiv : m.div ≤ (spec fun b => wp (k b) R).div := by
      calc m.div = m.div ⨾ ⊥ := m.div_seq_bot.symm
        _ ≤ wp (k b₀) R ⨾ ⊥ := seq_mono_left (hdiv b₀) _
        _ ≤ (spec fun b => wp (k b) R).div := le_iSup (fun b => wp (k b) R ⨾ ⊥) b₀
    refine ⟨hmdiv, fun b => le_sup_of_le_left (le_wp_iff.mpr ⟨?_, fun g => ?_⟩)⟩
    · exact (le_iSup (fun b => m.ret b ⨾ (k b).div) b).trans le_sup_right |>.trans hd
    · exact (le_iSup (fun b => m.ret b ⨾ (k b).ret g) b).trans le_sup_right |>.trans (hr g)
  · intro h
    rw [le_def] at h
    obtain ⟨hd, hr⟩ := h
    have hW' (c : C) : (spec fun b => wp (k b) R).div ⨾ c ≤ (spec R).div :=
      (spec_div_seq _ c).le.trans hW
    refine ⟨sup_le (hd.trans hW) (iSup_le fun b => ?_), fun g => sup_le ?_ (iSup_le fun b => ?_)⟩
    · calc m.ret b ⨾ (k b).div ≤ (wp (k b) R ⊔ (spec fun b => wp (k b) R).div) ⨾ (k b).div :=
            seq_mono_left (hr b) _
        _ = wp (k b) R ⨾ (k b).div ⊔ (spec fun b => wp (k b) R).div ⨾ (k b).div :=
            seq_sup_left _ _ _
        _ ≤ (spec R).div := sup_le (seqL_wp_le (k b) R).1 (hW' _)
    · exact (hd.trans hW).trans ((spec R).div_le_ret g)
    · calc m.ret b ⨾ (k b).ret g ≤
            (wp (k b) R ⊔ (spec fun b => wp (k b) R).div) ⨾ (k b).ret g :=
            seq_mono_left (hr b) _
        _ = wp (k b) R ⨾ (k b).ret g ⊔ (spec fun b => wp (k b) R).div ⨾ (k b).ret g :=
            seq_sup_left _ _ _
        _ ≤ (spec R).ret g :=
            sup_le ((seqL_wp_le (k b) R).2 g) ((hW' _).trans ((spec R).div_le_ret g))

/-- Weakest preconditions compose through bind, exactly. -/
theorem wp_bind [Nonempty β] (m : Comp C β) (k : β → Comp C γ) (R : γ → C) :
    wp (m >>= k) R = wp m fun b => wp (k b) R :=
  eq_of_forall_le_iff fun x => by rw [le_wp_iff, le_wp_iff, seqL_bind, bind_le_spec_iff]

/-- To meet a postcondition after bind, meet the continuation's weakest preconditions first. -/
theorem le_wp_bind [Nonempty β] {x : C} {m : Comp C β} {k : β → Comp C γ} {Q : β → C}
    {R : γ → C} (hk : ∀ b, Q b ≤ wp (k b) R) (hm : x ≤ wp m Q) : x ≤ wp (m >>= k) R := by
  rw [wp_bind]
  exact hm.trans (wp_mono hk)

/-- A command: the residual of the postcondition at its one result. -/
theorem le_wp_cmd {x c : C} {Q : Unit → C} (h : x ⨾ c ≤ Q ()) : x ≤ wp (cmd c) Q := by
  refine le_wp_iff.mpr ⟨?_, fun _ => (le_spec_ret Q ()).trans' h⟩
  calc x ⨾ (c ⨾ ⊥) = (x ⨾ c) ⨾ ⊥ := (SeqAlgebra.seq_assoc _ _ _).symm
    _ ≤ Q () ⨾ ⊥ := seq_mono_left h _
    _ ≤ (spec Q).div := le_iSup (fun b => Q b ⨾ ⊥) ()

/-- A specification leaf: the residual at each result. -/
theorem le_wp_spec [Nonempty β] {x : C} {P Q : β → C} (h : ∀ b, x ⨾ P b ≤ Q b) :
    x ≤ wp (spec P) Q := by
  refine le_wp_iff.mpr ⟨?_, fun b => ?_⟩
  · change x ⨾ ⨆ b, P b ⨾ ⊥ ≤ ⨆ b, Q b ⨾ ⊥
    rw [seq_iSup_right]
    exact iSup_mono fun b => by rw [← SeqAlgebra.seq_assoc]; exact seq_mono_left (h b) _
  · change x ⨾ (P b ⊔ ⨆ b', P b' ⨾ ⊥) ≤ Q b ⊔ ⨆ b', Q b' ⨾ ⊥
    rw [seq_sup_iSup_right]
    exact sup_le_sup (h b) (iSup_mono fun b' => by
      rw [← SeqAlgebra.seq_assoc]; exact seq_mono_left (h b') _)

/-- A conditional on a value: each branch under its own precondition. -/
theorem le_wp_ite {p : Prop} [Decidable p] {x y : C} {m m' : Comp C β} {Q : β → C}
    (h : x ≤ wp m Q) (h' : y ≤ wp m' Q) : (if p then x else y) ≤ wp (if p then m else m') Q := by
  split
  · exact h
  · exact h'

end Comp

end RGAlgebra
