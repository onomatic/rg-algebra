import RGAlgebra.RelyClose

/-!
# Partial correctness under a rely

A thread that polls may never exit: its specification is partial, `rgp r g q`, under rely `r`,
guaranteeing `g`, and related by `q` *if* it ends (`pspec` for `tspec`). The guarantee still
covers every run, finite or infinite, which is what the parallel rule needs.

A loop that need not exit meets such a specification only if each iteration that continues
takes a step: iterating forever without one is Zeno, and abort (`infiter nil = ⊤`). So the
iterations that continue meet a *stepping* specification (`rgps r g q`): rely-guarantee runs
around at least one atomic step. Sequenced with partial specifications it stays stepping
(`rgps_seq_rgp`, `rgp_seq_rgps`), a padded step is one, and its infinite iteration stays
within the rely and guarantee, as an infinite run (`infiter_le_of_pos`): an iteration of the
atoms with at least one atom, infinitely often, is infinitely many atoms. That is what is
asked of the infinite runs of a partial specification (`rgSpec_seq_bot_le_rgp`).

The progress is carried by sequential composition with an atom, not by weak conjunction with a
command that steps, as weak conjunction does not distribute over sequential composition.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

set_option linter.unusedSectionVars false

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  {r g : Set (α × α)}

/-! ### Infinite iteration with progress -/

section Iter

variable {D : Type*} [SeqAlgebra D] [AbortSeq D]

/-- An iteration of `a` with at least one `a`, infinitely often, is `a` infinitely often. -/
theorem infiter_le_of_pos {a c : D} (h : c ≤ iter a ⨾ a ⨾ iter a) : infiter c ≤ infiter a := by
  have hB : iter a ⨾ (iter a ⨾ a) = iter a ⨾ a := by rw [← SeqAlgebra.seq_assoc, iter_seq_iter]
  calc infiter c ≤ infiter ((iter a ⨾ a) ⨾ iter a) := infiter_mono h
    _ = (iter a ⨾ a) ⨾ infiter (iter a ⨾ (iter a ⨾ a)) := (infiter_leapfrog _ _).symm
    _ = (iter a ⨾ a) ⨾ infiter a := by rw [hB, ← infiter_decomp, sup_idem]
    _ = iter a ⨾ infiter a := by rw [SeqAlgebra.seq_assoc, ← infiter_unfold]
    _ = infiter a := by
      rw [infiter_eq_iter_seq_bot, ← SeqAlgebra.seq_assoc, iter_seq_iter]

/-- So iterating such a `c`, then something that only runs `a` forever, only runs `a` forever:
the finitely many iterations are within `iter a`, and the infinitely many are `a` infinitely
often. -/
theorem iter_seq_le_of_pos {a c e : D} (h : c ≤ iter a ⨾ a ⨾ iter a) (he : e ≤ infiter a) :
    iter c ⨾ e ≤ infiter a := by
  have hc : c ≤ iter a :=
    h.trans ((seq_mono_left (seq_mono_right _ (le_iter_self a)) _).trans (by
      rw [iter_seq_iter, iter_seq_iter]))
  have hf : fiter c ≤ iter a :=
    fiter_le (sup_le (nil_le_iter a) ((seq_mono_left hc _).trans (iter_seq_iter a).le))
  rw [iter_isolate]
  refine sup_le ?_ (infiter_le_of_pos h)
  calc fiter c ⨾ e ≤ iter a ⨾ infiter a := seq_mono hf he
    _ = infiter a := by rw [infiter_eq_iter_seq_bot, ← SeqAlgebra.seq_assoc, iter_seq_iter]

end Iter

/-- The rely-guarantee specification is the iteration of its atoms and of leaving the rely,
which aborts. -/
theorem rgSpec_eq_iter_abort (r g : Set (α × α)) :
    (rgSpec r g : C) = iter (atom g r ⊔ ε rᶜ ⨾ ⊤) := by
  have h : rgHom r g = iterHom (atom g r ⊔ ε rᶜ ⨾ ⊤ : C) := by
    refine OrderHom.ext _ _ (funext fun x => ?_)
    change nil ⊔ atom g r ⨾ x ⊔ ε rᶜ ⨾ ⊤ = nil ⊔ (atom g r ⊔ ε rᶜ ⨾ ⊤) ⨾ x
    rw [seq_sup_left, SeqAlgebra.seq_assoc, abort_seq, sup_assoc]
  rw [rgSpec, iter, h]

/-! ### Partial specifications -/

/-- Under rely `r`, guaranteeing `g`, related by `q` if it ends. -/
def rgp (r g q : Set (α × α)) : C := rgSpec r g ⋒ pspec q

theorem rgp_eq (r g q : Set (α × α)) : (rgp r g q : C) = rgSpec r g ⋒ pspec q := rfl

theorem rgt_le_rgp (r g q : Set (α × α)) : (rgt r g q : C) ≤ rgp r g q := by
  rw [rgt_eq]
  refine conj_mono ?_ (tspec_le_pspec q)
  have h := (rgSpec_conj r Set.univ Set.univ g : (_ : C) ≤ _)
  rwa [Set.inter_univ, Set.univ_inter] at h

/-- A partial specification is closed under its rely. -/
@[simp] theorem rely_conj_rgp (r g q : Set (α × α)) : rely r ⋒ (rgp r g q : C) = rgp r g q := by
  refine le_antisymm ?_ (le_rely_conj r _)
  rw [rgp, ← conj_assoc]
  refine conj_mono ?_ le_rfl
  have h := (rgSpec_conj r Set.univ r g : (_ : C) ≤ _)
  rwa [Set.inter_self, Set.univ_inter] at h

@[gcongr] theorem rgp_mono {a b : Set (α × α)} (h : a ⊆ b) : (rgp r g a : C) ≤ rgp r g b :=
  conj_mono_right _ (pspec_mono h)

/-- A weaker rely and a stronger guarantee refine. -/
@[gcongr] theorem rgp_mono_rg {r' g' q : Set (α × α)} (hr : r' ⊆ r) (hg : g ⊆ g') :
    (rgp r g q : C) ≤ rgp r' g' q :=
  conj_mono (rgSpec_mono hr hg) le_rfl

theorem rgp_seq (a b : Set (α × α)) : (rgp r g a : C) ⨾ rgp r g b ≤ rgp r g (a ○ b) := by
  simp only [rgp_eq]
  exact (conj_seq_le _ _ _ _).trans (conj_mono (rgSpec_seq _ _) (pspec_seq _ _))

theorem rgp_seq_test_eq {q : Set (α × α)} {p : Set α} (h : ∀ x ∈ q, x.2 ∈ p) :
    (rgp r g q : C) ⨾ τ p = rgp r g q := by
  have hq : {x | x ∈ q ∧ x.2 ∈ p} = q := Set.ext fun x => ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩
  rw [rgp, ← conj_seq_test, pspec_seq_test, hq]

theorem rgp_seq_assert {q : Set (α × α)} {p : Set α} (h : ∀ x ∈ q, x.2 ∈ p) :
    (rgp r g q : C) ⨾ assert p = rgp r g q := by
  rw [← rgp_seq_test_eq h, SeqAlgebra.seq_assoc, test_seq_assert, rgp_seq_test_eq h]

/-- A run that never ends meets any partial postcondition. -/
theorem seq_bot_le_pspec (c : C) (q : Set (α × α)) (hc : c ≤ chaos) : c ⨾ ⊥ ≤ pspec q := by
  have hn : (nil : C) = ⨆ s : α, τ {s} := by
    rw [← test_iSup, ← SeqTests.test_top (C := C)]
    congr 1
    ext s
    simp
  rw [pspec, relSpec]
  calc c ⨾ ⊥ = (⨆ s : α, τ {s}) ⨾ (c ⨾ ⊥) := by rw [← hn, SeqAlgebra.nil_seq]
    _ = ⨆ s : α, τ {s} ⨾ (c ⨾ ⊥) := seq_iSup_left _ _
    _ ≤ _ := iSup_le fun s => le_iSup_of_le s (by
      rw [← SeqAlgebra.seq_assoc]
      exact seq_mono (seq_mono_right _ hc) bot_le)

/-- Running forever within the rely and guarantee meets any partial specification. -/
theorem rgSpec_seq_bot_le_rgp (q : Set (α × α)) : (rgSpec r g : C) ⨾ ⊥ ≤ rgp r g q := by
  have h := conj_seq_test (rgSpec r g : C) chaos ∅
  simp only [show (∅ : Set α) = ⊥ from rfl, test_bot, conj_chaos] at h
  rw [← h]
  exact conj_mono_right _ (seq_bot_le_pspec _ q le_rfl)

/-! ### Stepping specifications -/

/-- Rely-guarantee runs around at least one atomic step. -/
def rgStep (r g : Set (α × α)) : C := rgSpec r g ⨾ atom g r ⨾ rgSpec r g

/-- Under rely `r`, guaranteeing `g`, taking at least one step, related by `q` if it ends. -/
def rgps (r g q : Set (α × α)) : C := rgStep r g ⋒ pspec q

theorem atom_le_rgSpec (r g : Set (α × α)) : (atom g r : C) ≤ rgSpec r g := by
  rw [rgSpec_eq_iter_abort]
  exact le_sup_left.trans (le_iter_self _)

theorem rgStep_le_rgSpec (r g : Set (α × α)) : (rgStep r g : C) ≤ rgSpec r g :=
  (seq_mono_left (seq_mono_right _ (atom_le_rgSpec r g)) _).trans
    ((seq_mono_left (rgSpec_seq r g) _).trans (rgSpec_seq r g))

theorem rgps_le_rgp (r g q : Set (α × α)) : (rgps r g q : C) ≤ rgp r g q := by
  rw [rgp_eq]
  exact conj_mono (rgStep_le_rgSpec r g) le_rfl

@[gcongr] theorem rgps_mono {a b : Set (α × α)} (h : a ⊆ b) : (rgps r g a : C) ≤ rgps r g b :=
  conj_mono_right _ (pspec_mono h)

theorem rgps_seq_rgp (a b : Set (α × α)) : (rgps r g a : C) ⨾ rgp r g b ≤ rgps r g (a ○ b) := by
  rw [rgp_eq]
  refine (conj_seq_le _ _ _ _).trans (conj_mono ?_ (pspec_seq _ _))
  simp only [rgStep, SeqAlgebra.seq_assoc]
  exact seq_mono_right _ (seq_mono_right _ (rgSpec_seq r g))

theorem rgp_seq_rgps (a b : Set (α × α)) : (rgp r g a : C) ⨾ rgps r g b ≤ rgps r g (a ○ b) := by
  rw [rgp_eq]
  refine (conj_seq_le _ _ _ _).trans (conj_mono ?_ (pspec_seq _ _))
  simp only [rgStep, ← SeqAlgebra.seq_assoc]
  exact seq_mono_left (seq_mono_left (rgSpec_seq r g) _) _

theorem rgps_seq_test_eq {q : Set (α × α)} {p : Set α} (h : ∀ x ∈ q, x.2 ∈ p) :
    (rgps r g q : C) ⨾ τ p = rgps r g q := by
  have hq : {x | x ∈ q ∧ x.2 ∈ p} = q := Set.ext fun x => ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩
  rw [rgps, ← conj_seq_test, pspec_seq_test, hq]

/-- Stepping, infinitely often, within the rely and guarantee: an infinite run. -/
theorem iter_rgStep_seq_le {e : C} (he : e ≤ rgSpec r g ⨾ ⊥) :
    iter (rgStep r g) ⨾ e ≤ rgSpec r g ⨾ ⊥ := by
  rw [rgSpec_eq_iter_abort, ← infiter_eq_iter_seq_bot] at he ⊢
  refine iter_seq_le_of_pos ?_ he
  rw [rgStep, rgSpec_eq_iter_abort]
  exact seq_mono_left (seq_mono_right _ le_sup_left) _

theorem rgp_le_rgSpec (r g q : Set (α × α)) : (rgp r g q : C) ≤ rgSpec r g :=
  (conj_mono_right _ (pspec_le_chaos q)).trans_eq (conj_chaos _)

theorem rgps_le_rgStep (r g q : Set (α × α)) : (rgps r g q : C) ≤ rgStep r g :=
  (conj_mono_right _ (pspec_le_chaos q)).trans_eq (conj_chaos _)

theorem rgps_seq_assert {q : Set (α × α)} {p : Set α} (h : ∀ x ∈ q, x.2 ∈ p) :
    (rgps r g q : C) ⨾ assert p = rgps r g q := by
  rw [← rgps_seq_test_eq h, SeqAlgebra.seq_assoc, test_seq_assert, rgps_seq_test_eq h]


theorem test_seq_pspec_le (p : Set α) (q : Set (α × α)) :
    (τ p : C) ⨾ pspec q ≤ pspec {x | x ∈ q ∧ x.1 ∈ p} := by
  rw [pspec, pspec, test_seq_relSpec]
  exact test_seq_le _ _

theorem test_seq_rgp_le (p : Set α) (q : Set (α × α)) :
    (τ p : C) ⨾ rgp r g q ≤ rgp r g {x | x ∈ q ∧ x.1 ∈ p} :=
  (test_seq_conj_le _ _ _).trans (conj_mono (test_seq_le _ _) (test_seq_pspec_le _ _))

theorem test_seq_rgps_le (p : Set α) (q : Set (α × α)) :
    (τ p : C) ⨾ rgps r g q ≤ rgps r g {x | x ∈ q ∧ x.1 ∈ p} :=
  (test_seq_conj_le _ _ _).trans (conj_mono (test_seq_le _ _) (test_seq_pspec_le _ _))

/-- A test meets a partial specification that changes nothing. -/
theorem test_le_rgp (p : Set α) (r g : Set (α × α)) :
    (τ p : C) ≤ rgp r g {x | x.2 = x.1 ∧ x.1 ∈ p} := by
  have ht : (τ p : C) ≤ pspec {x : α × α | x.2 = x.1 ∧ x.1 ∈ p} := by
    simpa using test_le_pspec (C := C) {x : α × α | x.2 = x.1 ∧ x.1 ∈ p}
  exact le_conj ((test_le_nil p).trans (nil_le_rgSpec _ _)) ht

/-- Idling, when the guarantee allows stuttering, relates by rely steps and stuttering. -/
theorem idle_le_rgp (hd : Set.diagonal α ⊆ g) :
    (idle : C) ≤ rgp r g (relRTC (r ∪ Set.diagonal α)) := by
  have h₁ : (idle : C) ≤ rgSpec r (Set.diagonal α) :=
    idle_le_guar.trans (rgSpec_mono (Set.subset_univ r) subset_rfl)
  have h₂ := h₁.trans (rgSpec_le_rely_conj_pspec r _)
  refine (le_conj (h₁.trans (rgSpec_mono subset_rfl hd)) h₂).trans ?_
  rw [rgp, ← conj_assoc]
  refine conj_mono ?_ le_rfl
  have h := (rgSpec_conj r g r Set.univ : (_ : C) ≤ _)
  rwa [Set.inter_self, Set.inter_univ] at h

/-- A padded step, when the guarantee allows it and stuttering, takes a step: it is a
stepping specification, relating by rely steps, the step, and rely steps. -/
theorem pstep_le_rgps {w : Set (α × α)} (hd : Set.diagonal α ⊆ g) (hw : w ⊆ g) :
    (pstep w : C) ≤ rgps r g (relRTC (r ∪ Set.diagonal α) ○ w ○ relRTC (r ∪ Set.diagonal α)) := by
  have hs : (π w : C) ≤ atom g r ⋒ pspec w :=
    le_conj ((step_mono hw).trans le_sup_left) (step_le_pspec w)
  have hi := idle_le_rgp (r := r) (C := C) hd
  rw [rgp] at hi
  calc (pstep w : C) = idle ⨾ π w ⨾ idle := rfl
    _ ≤ (rgSpec r g ⋒ pspec (relRTC (r ∪ Set.diagonal α))) ⨾ (atom g r ⋒ pspec w) ⨾
        (rgSpec r g ⋒ pspec (relRTC (r ∪ Set.diagonal α))) := seq_mono (seq_mono hi hs) hi
    _ ≤ (rgSpec r g ⨾ atom g r ⨾ rgSpec r g) ⋒ (pspec (relRTC (r ∪ Set.diagonal α)) ⨾ pspec w ⨾
        pspec (relRTC (r ∪ Set.diagonal α))) :=
      (seq_mono_left (conj_seq_le _ _ _ _) _).trans (conj_seq_le _ _ _ _)
    _ ≤ rgps r g (relRTC (r ∪ Set.diagonal α) ○ w ○ relRTC (r ∪ Set.diagonal α)) :=
      conj_mono le_rfl ((seq_mono_left (pspec_seq _ _) _).trans (pspec_seq _ _))

/-! ### Programs -/

namespace Comp

variable {β γ : Type}

/-- From a state in `p`, `m` meets the specification `Q` of its results. -/
def STriple (p : Set α) (m : Comp C β) (Q : β → C) : Prop := seqL (τ p) m ≤ spec Q

theorem sTriple_iff_le_wp {p : Set α} {m : Comp C β} {Q : β → C} :
    STriple p m Q ↔ τ p ≤ wp m Q := le_wp_iff.symm

/-- Bind: a specification of the first part that ends in the second's precondition, and
composes with the second's specification into the whole's. -/
theorem STriple.bind [Nonempty β] [Nonempty γ] {p : Set α} {m : Comp C β} {k : β → Comp C γ}
    {Q₁ : β → C} {q : β → Set α} {R : β → γ → C} {Q₂ : γ → C} (hm : STriple p m Q₁)
    (hq : ∀ b, Q₁ b ⨾ τ (q b) = Q₁ b) (hk : ∀ b, STriple (q b) (k b) (R b))
    (hR : ∀ b c, Q₁ b ⨾ R b c ≤ Q₂ c) : STriple p (m >>= k) Q₂ := by
  refine sTriple_iff_le_wp.mpr (le_wp_bind (fun b => le_wp_iff.mpr ?_) (sTriple_iff_le_wp.mp hm))
  rw [← hq b, ← seqL_seqL]
  exact (seqL_mono_right _ (hk b)).trans (by rw [seqL_spec]; exact spec_mono (hR b))

/-- Under rely `r`, guaranteeing `g`, from `p`, `m` ends in `q b` of its result `b` if it
ends. -/
def RGPTriple (r g : Set (α × α)) (p : Set α) (m : Comp C β) (q : β → Set α) : Prop :=
  STriple p m fun b => rgp r g {x | x.2 ∈ q b}

/-- The infinitely iterating runs of a loop, from the invariant: each iteration that continues
is within `c` and lands in the invariant, or within `e`, which never ends; and an iteration
that never returns is within `e`. Then they iterate `c` and end in `e`. -/
theorem infiter_body_div_le_inv (f : β → Comp C (β ⊕ γ)) {I : β → Set α} {c e : C}
    (he : e ⨾ ⊥ = e)
    (hret : ∀ b b', (τ (I b) : C) ⨾ (f b).ret (.inl b') ≤ c ⨾ τ (I b') ⊔ e)
    (hdiv : ∀ b, (τ (I b) : C) ⨾ (f b).div ≤ e) (b : β) :
    (τ (I b) : C) ⨾ (infiter (body f) (.inl b)).div ≤ iter c ⨾ e := by
  have he' : ∀ x : C, e ⨾ x = e := fun x => by
    rw [← he, SeqAlgebra.seq_assoc, magic_seq]
  refine le_trans ?_ (iter_induct (x := ⨆ b, (τ (I b) : C) ⨾ (infiter (body f) (.inl b)).div)
    (iSup_le fun b => ?_))
  · exact le_iSup (fun b => (τ (I b) : C) ⨾ (infiter (body f) (.inl b)).div) b
  have hu : infiter (body f) (.inl b) = f b >>= infiter (body f) := by
    conv_lhs => rw [infiter_unfold]
    rfl
  rw [hu, bind_div, seq_sup_right, test_seq_iSup]
  refine sup_le ((hdiv b).trans le_sup_left) (iSup_le fun x => ?_)
  rw [← SeqAlgebra.seq_assoc]
  cases x with
  | inl b' =>
    calc (τ (I b) : C) ⨾ (f b).ret (.inl b') ⨾ (infiter (body f) (.inl b')).div
        ≤ (c ⨾ τ (I b') ⊔ e) ⨾ (infiter (body f) (.inl b')).div := seq_mono_left (hret b b') _
      _ = c ⨾ (τ (I b') ⨾ (infiter (body f) (.inl b')).div) ⊔ e := by
        rw [seq_sup_left, he', SeqAlgebra.seq_assoc]
      _ ≤ e ⊔ c ⨾ ⨆ b, (τ (I b) : C) ⨾ (infiter (body f) (.inl b)).div :=
        sup_le (le_sup_of_le_right (seq_mono_right _ (le_iSup
          (fun b => (τ (I b) : C) ⨾ (infiter (body f) (.inl b)).div) b'))) le_sup_left
  | inr g =>
    rw [infiter_body_inr, bot_div, SeqAlgebra.seq_assoc, ret_seq_bot]
    exact (hdiv b).trans le_sup_left

/-- A loop that need not exit, by an invariant: each iteration from the invariant either
continues, taking a step, into the invariant, or exits into the postcondition. Then from the
invariant the loop keeps to the rely and guarantee, forever if it never exits, and ends in the
postcondition if it does. No variant: the steps make the infinitely iterating runs runs. -/
theorem RGPTriple.loop [Nonempty γ] (f : β → Comp C (β ⊕ γ)) {I : β → Set α} {Q : γ → Set α}
    (hstep : ∀ b, STriple (I b) (f b)
      (Sum.elim (fun b' => rgps r g {x | x.2 ∈ I b'}) fun c => rgp r g {x | x.2 ∈ Q c}))
    (b : β) : RGPTriple r g (I b) (loop f b) Q := by
  set P : γ → C := fun c => rgp r g {x | x.2 ∈ Q c}
  set Qs : β ⊕ γ → C := Sum.elim (fun b' => rgps r g {x | x.2 ∈ I b'}) P
  set S : β → Comp C γ := fun b => seqL (assert (I b)) (spec P)
  have hS : ∀ b, f b >>= Sum.elim S pure ≤ S b := fun b => by
    refine le_def.mpr ⟨le_assert_seq_iff.mpr ?_, fun c => le_assert_seq_iff.mpr ?_⟩ <;>
    · have h : seqL (τ (I b)) (f b >>= Sum.elim S pure) ≤ spec P := by
        rw [seqL_bind]
        refine le_spec_iff.mpr (le_wp_bind (Q := Qs) (fun s => ?_) (le_spec_iff.mp (hstep b)))
        · cases s with
          | inl b' =>
            refine le_wp_iff.mpr ?_
            change seqL _ (seqL (assert (I b')) (spec P)) ≤ spec P
            rw [seqL_seqL]
            change seqL (rgps r g {x | x.2 ∈ I b'} ⨾ assert (I b')) (spec P) ≤ spec P
            rw [rgps_seq_assert (fun _ h => h), seqL_spec]
            exact spec_mono fun c => (rgps_seq_rgp _ _).trans ((rgps_le_rgp _ _ _).trans
              (rgp_mono fun _ ⟨_, _, h⟩ => h))
          | inr c => exact le_wp_pure le_rfl
      first
        | exact (le_def.mp h).1
        | exact (le_def.mp h).2 c
  have he : (rgSpec r g : C) ⨾ ⊥ ⨾ ⊥ = rgSpec r g ⨾ ⊥ := by
    rw [SeqAlgebra.seq_assoc, magic_seq]
  have hQs : ∀ s, Qs s ≤ rgSpec r g := fun s => by
    cases s with
    | inl _ => exact (rgps_le_rgp _ _ _).trans (rgp_le_rgSpec _ _ _)
    | inr _ => exact rgp_le_rgSpec _ _ _
  have hdivs : ∀ b, (τ (I b) : C) ⨾ (f b).div ≤ rgSpec r g ⨾ ⊥ := fun b =>
    (le_def.mp (hstep b)).1.trans (iSup_le fun s => seq_mono_left (hQs s) _)
  have hinf : ∀ b, (infiter (body f) (.inl b)).div ≤ (S b).div := fun b => by
    have h := infiter_body_div_le_inv f (I := I) (c := rgStep r g) he
      (fun b b' => by
        refine ((le_def.mp (hstep b)).2 (.inl b')).trans (sup_le ?_ ?_)
        · change rgps r g {x | x.2 ∈ I b'} ≤ _
          rw [← rgps_seq_test_eq (fun _ h => h)]
          exact le_sup_of_le_left (seq_mono_left (rgps_le_rgStep _ _ _) _)
        · exact le_sup_of_le_right (iSup_le fun s => seq_mono_left (hQs s) _))
      hdivs b
    have h' := h.trans (iter_rgStep_seq_le le_rfl)
    obtain ⟨c₀⟩ := (inferInstance : Nonempty γ)
    calc (infiter (body f) (.inl b)).div
        ≤ τ (I b) ⨾ (infiter (body f) (.inl b)).div ⊔ τ (I b)ᶜ ⨾ ⊤ := by
          simpa only [SeqTests.test_top, SeqAlgebra.nil_seq] using
            test_seq_split_le (C := C) ⊤ (I b) (infiter (body f) (.inl b)).div
      _ ≤ τ (I b) ⨾ (P c₀ ⨾ ⊥) ⊔ τ (I b)ᶜ ⨾ ⊤ := by
          refine sup_le_sup_right ?_ _
          calc (τ (I b) : C) ⨾ (infiter (body f) (.inl b)).div
              = τ (I b) ⨾ (τ (I b) ⨾ (infiter (body f) (.inl b)).div) := by
                rw [← SeqAlgebra.seq_assoc, test_idem]
            _ ≤ τ (I b) ⨾ (P c₀ ⨾ ⊥) := seq_mono_right _
                (h'.trans (he.symm.le.trans (seq_mono_left (rgSpec_seq_bot_le_rgp _) _)))
      _ = (assert (I b) ⨾ P c₀) ⨾ ⊥ := by rw [SeqAlgebra.seq_assoc, assert_seq]
      _ ≤ (S b).div := by
          rw [show S b = spec fun c => assert (I b) ⨾ P c from seqL_spec _ _]
          exact le_iSup (fun c => (assert (I b) ⨾ P c) ⨾ ⊥) c₀
  have hl := loop_le f hS hinf b
  refine (seqL_mono_right _ hl).trans ?_
  change seqL (τ (I b)) (seqL (assert (I b)) (spec P)) ≤ spec P
  rw [seqL_seqL, test_seq_assert, seqL_spec]
  exact spec_mono fun c => test_seq_le _ _

/-- A step of `forIn` as a step of `Comp.loop`: continue with the new value, or exit with the
result. -/
def stepSum {γ : Type} : ForInStep γ → γ ⊕ γ
  | .done c => .inr c
  | .yield b => .inl b

/-- The body of `Comp.loop` from the body of a `while` or `repeat` loop. -/
def loopBody (f : Unit → γ → Comp C (ForInStep γ)) (b : γ) : Comp C (γ ⊕ γ) :=
  f () b >>= fun s => pure (stepSum s)

/-- Lean's `while` and `repeat` loops, which are only pinned to some fixed point of their
unfolding, refine `Comp.loop`, the greatest: it keeps every run that iterates forever. -/
theorem forIn_loop_le (f : Unit → γ → Comp C (ForInStep γ)) (b : γ) :
    forIn Lean.Loop.mk b f ≤ loop (loopBody f) b := by
  have : Nonempty γ := ⟨b⟩
  set X : γ → Comp C γ := fun b => forIn Lean.Loop.mk b f
  have hX : ∀ b, X b = f () b >>= fun s => match s with
      | .done c => pure c
      | .yield b' => X b' := fun b => by
    change Lean.Loop.forIn _ b f = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    rfl
  let inr' : γ → Comp C (γ ⊕ γ) := fun c => pure (.inr c)
  let Y : KEnd C (γ ⊕ γ) := Sum.elim (fun b => X b >>= inr') inr'
  have hY : Y ≤ iter (body (loopBody f)) := by
    refine le_iter (KEnd.le_iff.mpr fun i => ?_)
    rw [KEnd.sup_apply, KEnd.nil_apply, KEnd.seq_apply]
    cases i with
    | inl b =>
      refine le_sup_of_le_right (le_of_eq ?_)
      change X b >>= inr' = loopBody f b >>= Y
      rw [hX, loopBody, bind_assoc, bind_assoc]
      congr 1
      funext s
      cases s with
      | done c => simp only [pure_bind, stepSum]; rfl
      | yield b' => simp only [pure_bind, stepSum]; rfl
    | inr c => exact le_sup_left
  calc X b = (X b >>= inr') >>= exits := by
        rw [bind_assoc]
        simp only [inr', pure_bind]
        exact (bind_pure _).symm
    _ = Y (.inl b) >>= exits := rfl
    _ ≤ iter (body (loopBody f)) (.inl b) >>= exits :=
        bind_mono (KEnd.le_iff.mp hY (.inl b)) fun _ => le_rfl

theorem STriple.conseq {p p' : Set α} {m : Comp C β} {Q Q' : β → C} (hp : p' ⊆ p)
    (hQ : ∀ b, Q b ≤ Q' b) (h : STriple p m Q) : STriple p' m Q' :=
  sTriple_iff_le_wp.mpr ((test_mono hp).trans ((sTriple_iff_le_wp.mp h).trans (wp_mono hQ)))

theorem STriple.pure {p : Set α} {b : β} {Q : β → C} (h : (τ p : C) ≤ Q b) :
    STriple p (Pure.pure b : Comp C β) Q :=
  sTriple_iff_le_wp.mpr (le_wp_pure h)

/-- Bind with returning: the first part's specification at each result is the whole's at the
value returned. -/
theorem STriple.bind_pure [Nonempty β] {p : Set α} {m : Comp C β} {φ : β → γ} {Q₁ : β → C}
    {Q : γ → C} (h : STriple p m Q₁) (hQ : ∀ b, Q₁ b ≤ Q (φ b)) :
    STriple p (m >>= fun b => Pure.pure (φ b)) Q :=
  sTriple_iff_le_wp.mpr (le_wp_bind (fun b => le_wp_pure (hQ b)) (sTriple_iff_le_wp.mp h))

/-- A read: the rest at each value, from where the state has it. -/
theorem STriple.read_bind [Nonempty β] {p : Set α} {f : α → β} {k : β → Comp C γ} {Q : γ → C}
    (h : ∀ v, STriple (p ∩ {s | f s = v}) (k v) Q) : STriple p (read f >>= k) Q := by
  refine sTriple_iff_le_wp.mpr ?_
  rw [wp_bind, read_eq_spec]
  exact le_wp_spec fun v => by
    rw [test_seq]
    exact sTriple_iff_le_wp.mp (h v)

theorem STriple.ite {c : Prop} [Decidable c] {p : Set α} {m m' : Comp C β} {Q : β → C}
    (h : c → STriple p m Q) (h' : ¬c → STriple p m' Q) :
    STriple p (if c then m else m') Q := by
  split
  · exact h ‹_›
  · exact h' ‹_›

/-- A padded step takes a step: from `p`, by rely steps, the step and rely steps, into `q`. -/
theorem STriple.pstep {p q : Set α} {w : Set (α × α)} (hd : Set.diagonal α ⊆ g) (hw : w ⊆ g)
    (h : ∀ x ∈ relRTC (r ∪ Set.diagonal α) ○ w ○ relRTC (r ∪ Set.diagonal α), x.1 ∈ p → x.2 ∈ q) :
    STriple p (Comp.pstep (C := C) w) fun _ => rgps r g {x | x.2 ∈ q} :=
  sTriple_iff_le_wp.mpr (le_wp_cmd ((seq_mono_right _ (pstep_le_rgps hd hw)).trans
    ((test_seq_rgps_le _ _).trans (rgps_mono fun x hx => h x hx.1 hx.2))))

/-- Partial triples are weaker than total ones. -/
theorem RGPTriple.of_rgTriple {p : Set α} {m : Comp C β} {q : β → Set α}
    (h : RGTriple r g p m q) : RGPTriple r g p m q :=
  h.trans (spec_mono fun _ => rgt_le_rgp _ _ _)

/-- A `while` or `repeat` loop that need not exit, by an invariant: each iteration either
continues, taking a step, into the invariant, or exits into the postcondition. -/
theorem RGPTriple.while_ (f : Unit → γ → Comp C (ForInStep γ)) {I : γ → Set α} {Q : γ → Set α}
    (hstep : ∀ b, STriple (I b) (f () b) fun s => match s with
      | .yield b' => rgps r g {x | x.2 ∈ I b'}
      | .done c => rgp r g {x | x.2 ∈ Q c}) (b : γ) :
    RGPTriple r g (I b) (forIn Lean.Loop.mk b f) Q := by
  have : Nonempty γ := ⟨b⟩
  have : Nonempty (ForInStep γ) := ⟨.done b⟩
  refine (seqL_mono_right _ (forIn_loop_le f b)).trans (RGPTriple.loop _ (fun b => ?_) b)
  refine (hstep b).bind_pure fun s => ?_
  cases s <;> exact le_rfl

/-- A stronger rely and a weaker guarantee. -/
@[gcongr] theorem RGPTriple.mono_rg {r' g' : Set (α × α)} {p : Set α} {m : Comp C β} {q : β → Set α}
    (hr : r' ⊆ r) (hg : g ⊆ g') (h : RGPTriple r g p m q) : RGPTriple r' g' p m q :=
  STriple.conseq subset_rfl (fun _ => rgp_mono_rg hr hg) h

/-- Bind of partial triples. -/
theorem RGPTriple.bind [Nonempty β] [Nonempty γ] {p : Set α} {m : Comp C β} {k : β → Comp C γ}
    {q : β → Set α} {q' : γ → Set α} (hm : RGPTriple r g p m q)
    (hk : ∀ b, RGPTriple r g (q b) (k b) q') : RGPTriple r g p (m >>= k) q' :=
  STriple.bind hm (fun _ => rgp_seq_test_eq fun _ h => h) hk
    (fun _ _ => (rgp_seq _ _).trans (rgp_mono fun _ ⟨_, _, h⟩ => h))

/-- A padded step under a reflexive and transitive rely, from a precondition and to a
postcondition the rely keeps. -/
theorem RGPTriple.pstep [SetRel.IsRefl r] [SetRel.IsTrans r] {p q : Set α} {w : Set (α × α)}
    (hg : Set.diagonal α ∪ w ⊆ g) (hp : Stable p r) (hq : Stable q r)
    (hw : ∀ x ∈ w, x.1 ∈ p → x.2 ∈ q) :
    RGPTriple r g p (Comp.pstep (C := C) w) fun _ => q :=
  RGPTriple.of_rgTriple (RGTriple.pstep hg hp hq hw)

end Comp

end RGAlgebra
