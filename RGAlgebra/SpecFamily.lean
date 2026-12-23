import RGAlgebra.RGWp

/-!
# Families of relational specifications

`rg_vcgen` computes relational weakest preconditions backwards through a program, in the form
`S pre ≤ Comp.wp m post`, where `S q` is a specification under a rely and a guarantee related by
`q`. Its rules need only a few laws of the specifications they compute through, so they are
stated once here, for any family with those laws (`RGFamily`). Total correctness, `rgt`
(`rgtFamily`), is one; partial correctness, `rgp` (`rgpFamily`, in `RGAlgebra.PartialWp`), is
another.

A member `F.spec s r g q` of a family is under rely `r`, guaranteeing `g`, related by `q`; with
the flag `s`, it also takes at least one step. The flag is what a loop that need not exit asks of
an iteration that continues, so that iterating forever is a run, not Zeno. Backwards, a
precondition flagged is one that assumes what came before took a step: what does not step
passes the flag back unchanged, and a step clears it. For total correctness the flag is
ignored.

The laws (`RGFamily`): the family is monotone, a flagged member being below an unflagged one;
members compose by sequencing, keeping the flag of either; `rgt` is below the unflagged member,
and a padded step below the flagged one; a postcondition may assume it is reached by rely and
guarantee steps; asserting or testing where a member ends changes nothing; and members in
parallel, each relying on the other's guarantee, compose into one relating by both, which steps
if either does.

The rules (`RGFamily.le_wp_*`) are those of `RGAlgebra.RGWp`, for any family.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

/-- A family of relational specifications that `rg_vcgen` computes through: `spec s r g q` is
under rely `r`, guaranteeing `g`, related by `q`, and with `s` takes a step. -/
structure RGFamily (C : Type*) (α : Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] where
  /-- Under rely `r`, guaranteeing `g`, related by `q`; with `s`, taking a step. -/
  spec : Bool → Set (α × α) → Set (α × α) → Set (α × α) → C
  mono {s s' : Bool} {r g a b : Set (α × α)} :
    (s' = true → s = true) → a ⊆ b → spec s r g a ≤ spec s' r g b
  mono_rg {s : Bool} {r r' g g' q : Set (α × α)} :
    r' ⊆ r → g ⊆ g' → spec s r g q ≤ spec s r' g' q
  seq_left {s : Bool} {r g a b : Set (α × α)} :
    spec s r g a ⨾ spec false r g b ≤ spec s r g (a ○ b)
  seq_right {s : Bool} {r g a b : Set (α × α)} :
    spec false r g a ⨾ spec s r g b ≤ spec s r g (a ○ b)
  rgt_le {r g q : Set (α × α)} : rgt r g q ≤ spec false r g q
  pstep_le {s : Bool} {r g w : Set (α × α)} [SetRel.IsRefl r] [SetRel.IsTrans r] :
    Set.diagonal α ∪ w ⊆ g → (pstep w : C) ≤ spec s r g (r ○ w ○ r)
  trading {s : Bool} {r g q : Set (α × α)} : spec s r g q ≤ spec s r g (relRTC (r ∪ g) ∩ q)
  seq_assert {s : Bool} {r g q : Set (α × α)} {p : Set α} :
    (∀ x ∈ q, x.2 ∈ p) → spec s r g q ⨾ assert p = spec s r g q
  seq_test {s : Bool} {r g q : Set (α × α)} {p : Set α} :
    (∀ x ∈ q, x.2 ∈ p) → spec s r g q ⨾ τ p = spec s r g q
  par_le [InfiniteSync C α] {s₁ s₂ : Bool} {r g₁ g₂ q₁ q₂ : Set (α × α)} :
    spec s₁ (r ∪ g₂) g₁ q₁ ∥ spec s₂ (r ∪ g₁) g₂ q₂ ≤ spec (s₁ || s₂) r (g₁ ∪ g₂) (q₁ ∩ q₂)

attribute [gcongr] RGFamily.mono_rg

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Total correctness: the flag is ignored, since a terminating specification takes what steps
it takes. -/
def rgtFamily : RGFamily C α where
  spec _ r g q := rgt r g q
  mono _ h := rgt_mono h
  mono_rg hr hg := rgt_mono_rg hr hg
  seq_left := rgt_seq _ _ _ _
  seq_right := rgt_seq _ _ _ _
  rgt_le := le_rfl
  pstep_le hg := pstep_le_rgt_rely hg
  trading := (rgt_trading _ _ _).le
  seq_assert h := Comp.rgt_seq_assert h
  seq_test h := Comp.rgt_seq_test_eq h
  par_le := rgt_par_rgt_le _ _ _ _ _

/-- Rely and guarantee steps, and a step guaranteed, relate within the closure of rely and
guarantee steps. -/
theorem comp_subset_relRTC {r g w : Set (α × α)} (hw : w ⊆ g) :
    r ○ w ○ r ⊆ relRTC (r ∪ g) := by
  rintro ⟨a, d⟩ ⟨c, ⟨b, hab, hbc⟩, hcd⟩
  have h₁ : (a, b) ∈ relRTC (r ∪ g) := subset_relRTC _ (Or.inl hab)
  have h₂ : (b, c) ∈ relRTC (r ∪ g) := subset_relRTC _ (Or.inr (hw hbc))
  have h₃ : (c, d) ∈ relRTC (r ∪ g) := subset_relRTC _ (Or.inl hcd)
  exact SetRel.trans (R := relRTC (r ∪ g)) (SetRel.trans (R := relRTC (r ∪ g)) h₁ h₂) h₃

namespace RGFamily

variable (F : RGFamily C α) {β : Type} {r g : Set (α × α)}

/-- A flagged member is below the unflagged one. -/
theorem step_le (q : Set (α × α)) : F.spec true r g q ≤ F.spec false r g q :=
  F.mono (fun _ => rfl) subset_rfl

/-- A test relates a state to itself, where it holds. -/
theorem test_le (p : Set α) (r g : Set (α × α)) :
    (τ p : C) ≤ F.spec false r g {x | x.2 = x.1 ∧ x.1 ∈ p} :=
  (test_le_rgt p r g).trans F.rgt_le

theorem nil_le {q : Set (α × α)} (hq : ∀ s, (s, s) ∈ q) : (nil : C) ≤ F.spec false r g q :=
  (nil_le_rgt hq).trans F.rgt_le

/-- Under a reflexive and transitive rely, idling relates by rely steps. -/
theorem idle_le [SetRel.IsRefl r] [SetRel.IsTrans r] (hd : Set.diagonal α ⊆ g) :
    (idle : C) ≤ F.spec false r g r :=
  (idle_le_rgt_rely hd).trans F.rgt_le

/-- A padded step, with what it relates traded for the closure of rely and guarantee steps. -/
theorem pstep_le_traded {s : Bool} {w : Set (α × α)} [SetRel.IsRefl r] [SetRel.IsTrans r]
    (hg : Set.diagonal α ∪ w ⊆ g) :
    (pstep w : C) ≤ F.spec s r g (relRTC (r ∪ g) ∩ (r ○ w ○ r)) :=
  (F.pstep_le hg).trans (F.mono id fun _ hx =>
    ⟨comp_subset_relRTC (Set.subset_union_right.trans hg) hx, hx⟩)

/-! ### Rules -/

/-- Weaken a precondition: a smaller relation, and a flag only where the weaker one has it. -/
theorem le_wp_of_subset {m : Comp C β} {Q : β → C} {s s' : Bool} {p p' : Set (α × α)}
    (hs : s' = true → s = true) (hp : p ⊆ p') (h : F.spec s' r g p' ≤ Comp.wp m Q) :
    F.spec s r g p ≤ Comp.wp m Q :=
  (F.mono hs hp).trans h

/-- A command below an unflagged member related by `t`: residual through `t`, with the flag
passed back. -/
theorem le_wp_cmd {d : C} {t : Set (α × α)} {s : Bool} (hd : d ≤ F.spec false r g t)
    (q : Unit → Set (α × α)) :
    F.spec s r g (relResid (q ()) t) ≤ Comp.wp (Comp.cmd d) fun u => F.spec s r g (q u) :=
  Comp.le_wp_cmd ((seq_mono_right _ hd).trans
    (F.seq_left.trans (F.mono id (relResid_comp_subset _ _))))

/-- A command that steps, below a member related by `t` with the flag asked for: residual
through `t`, with the flag cleared. -/
theorem le_wp_cmd_step {d : C} {t : Set (α × α)} {s : Bool} (hd : d ≤ F.spec s r g t)
    (q : Unit → Set (α × α)) :
    F.spec false r g (relResid (q ()) t) ≤ Comp.wp (Comp.cmd d) fun u => F.spec s r g (q u) :=
  Comp.le_wp_cmd ((seq_mono_right _ hd).trans
    (F.seq_right.trans (F.mono id (relResid_comp_subset _ _))))

/-- A padded step, under a reflexive and transitive rely: residual through rely steps, the step,
and rely steps. It steps, so the flag is cleared. -/
theorem le_wp_pstep [SetRel.IsRefl r] [SetRel.IsTrans r] {w : Set (α × α)} {s : Bool}
    (hg : Set.diagonal α ∪ w ⊆ g) (q : Unit → Set (α × α)) :
    F.spec false r g (relResid (q ()) (r ○ w ○ r)) ≤
      Comp.wp (Comp.pstep (C := C) w) fun u => F.spec s r g (q u) :=
  F.le_wp_cmd_step (F.pstep_le hg) q

/-- Idling, under a reflexive and transitive rely: residual through rely steps. -/
theorem le_wp_idle [SetRel.IsRefl r] [SetRel.IsTrans r] {s : Bool} (hg : Set.diagonal α ⊆ g)
    (q : Unit → Set (α × α)) :
    F.spec s r g (relResid (q ()) r) ≤
      Comp.wp (Comp.idle (C := C) (α := α)) fun u => F.spec s r g (q u) :=
  F.le_wp_cmd (F.idle_le hg) q

/-- A specification leaf below unflagged members, traded: residual through each result's
relation. -/
theorem le_wp_spec_traded [Nonempty β] {P : β → C} {t q : β → Set (α × α)} {s : Bool}
    (hP : ∀ b, P b ≤ F.spec false r g (relRTC (r ∪ g) ∩ t b)) :
    F.spec s r g {x | ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} ≤
      Comp.wp (Comp.spec P) fun b => F.spec s r g (q b) :=
  Comp.le_wp_spec fun b => by
    have hpre : {x | ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} ⊆
        relResid (q b) (relRTC (r ∪ g) ∩ t b) := fun _ h => h b
    exact (seq_mono_right _ (hP b)).trans (F.seq_left.trans (F.mono id
      ((SetRel.comp_subset_comp_left hpre).trans (relResid_comp_subset _ _))))

/-- A specification leaf `rgt r' g'`, with a rely and a guarantee at least as strong as the
context's. -/
theorem le_wp_spec_rgt_rg [Nonempty β] {r' g' : Set (α × α)} {t q : β → Set (α × α)} {s : Bool}
    (hr : r ⊆ r') (hg : g' ⊆ g) :
    F.spec s r g {x | ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} ≤
      Comp.wp (Comp.spec fun b => (rgt r' g' (t b) : C)) fun b => F.spec s r g (q b) :=
  F.le_wp_spec_traded fun _ =>
    (rgt_mono_rg hr hg).trans ((rgt_trading _ _ _).le.trans F.rgt_le)

/-- A specification leaf of the family itself, with a rely and a guarantee at least as strong as
the context's. -/
theorem le_wp_spec_rg [Nonempty β] {r' g' : Set (α × α)} {t q : β → Set (α × α)} {s : Bool}
    (hr : r ⊆ r') (hg : g' ⊆ g) :
    F.spec s r g {x | ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} ≤
      Comp.wp (Comp.spec fun b => F.spec false r' g' (t b)) fun b => F.spec s r g (q b) :=
  F.le_wp_spec_traded fun _ => (F.mono_rg hr hg).trans F.trading

/-- A specification leaf used from a phase `S`: a set of states from which the leaf, restricted
to `S`, meets the context's member and ends in `S` (`hL`), as when its rely and guarantee keep `S`
and agree with the context's on steps from `S`. The state must be in `S` before it. -/
theorem le_wp_spec_phase [Nonempty β] {L : Set (α × α) → C} {S : Set α} {t q : β → Set (α × α)}
    {s : Bool}
    (hL : ∀ b, (τ S : C) ⨾ L (t b) ≤ F.spec false r g ({p | p.1 ∈ S → p.2 ∈ S} ∩ t b)) :
    F.spec s r g {x | (∀ b, x ∈ relResid (q b)
        (relRTC (r ∪ g) ∩ ({p | p.1 ∈ S → p.2 ∈ S} ∩ t b))) ∧ x.2 ∈ S} ≤
      Comp.wp (Comp.spec fun b => L (t b)) fun b => F.spec s r g (q b) :=
  Comp.le_wp_spec fun b => by
    set pre : Set (α × α) := {x | (∀ b, x ∈ relResid (q b)
      (relRTC (r ∪ g) ∩ ({p | p.1 ∈ S → p.2 ∈ S} ∩ t b))) ∧ x.2 ∈ S}
    have hS : ∀ x ∈ pre, x.2 ∈ S := fun _ hx => hx.2
    rw [← F.seq_test (s := s) hS, SeqAlgebra.seq_assoc]
    refine (seq_mono_right _ ((hL b).trans F.trading)).trans (F.seq_left.trans (F.mono id ?_))
    have hq : pre ⊆ relResid (q b) (relRTC (r ∪ g) ∩ ({p | p.1 ∈ S → p.2 ∈ S} ∩ t b)) :=
      fun _ hx => hx.1 b
    exact (SetRel.comp_subset_comp_left hq).trans (relResid_comp_subset _ _)

/-- A specification leaf that steps, below members with the flag asked for: residual through
each result's relation, with the flag cleared. -/
theorem le_wp_spec_step [Nonempty β] {P : β → C} {t q : β → Set (α × α)} {s : Bool}
    (hP : ∀ b, P b ≤ F.spec s r g (t b)) :
    F.spec false r g {x | ∀ b, x ∈ relResid (q b) (t b)} ≤
      Comp.wp (Comp.spec P) fun b => F.spec s r g (q b) :=
  Comp.le_wp_spec fun b => by
    have hpre : {x | ∀ b, x ∈ relResid (q b) (t b)} ⊆ relResid (q b) (t b) := fun _ h => h b
    exact (seq_mono_right _ (hP b)).trans (F.seq_right.trans (F.mono id
      ((SetRel.comp_subset_comp_left hpre).trans (relResid_comp_subset _ _))))

/-- A relational atomic step, under a reflexive and transitive rely: the postcondition at each
result, residual through rely steps, the step, and rely steps. -/
theorem le_wp_atomicRel {γ : Type} [Nonempty γ] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {t : γ → Set (α × α)} {s : Bool} (hg : ∀ a, Set.diagonal α ∪ t a ⊆ g)
    (q : γ → Set (α × α)) :
    F.spec false r g {x | ∀ a, x ∈ relResid (q a) (relRTC (r ∪ g) ∩ (r ○ t a ○ r))} ≤
      Comp.wp (Comp.atomicRel (C := C) t) fun a => F.spec s r g (q a) := by
  unfold Comp.atomicRel
  exact F.le_wp_spec_step fun a => F.pstep_le_traded (hg a)

/-- An atomic step, under a reflexive and transitive rely: the postcondition at each result,
residual through rely steps, the step, and rely steps. -/
theorem le_wp_atomic {γ : Type} [Nonempty γ] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {f : α → γ × α} {s : Bool} (hg : Set.diagonal α ∪ {x | x.2 = (f x.1).2} ⊆ g)
    (q : γ → Set (α × α)) :
    F.spec false r g {x | ∀ a, x ∈ relResid (q a)
        (relRTC (r ∪ g) ∩ (r ○ {y : α × α | f y.1 = (a, y.2)} ○ r))} ≤
      Comp.wp (Comp.atomic (C := C) f) fun a => F.spec s r g (q a) := by
  unfold Comp.atomic
  refine F.le_wp_spec_step fun a => F.pstep_le_traded (Set.Subset.trans ?_ hg)
  refine Set.union_subset_union_right _ fun x hx => ?_
  change f x.1 = (a, x.2) at hx
  change x.2 = (f x.1).2
  rw [hx]

/-- Reading `f`: the postcondition at the value read. -/
theorem le_wp_read [Nonempty β] (f : α → β) (q : β → Set (α × α)) {s : Bool} :
    F.spec s r g {x | x ∈ q (f x.2)} ≤
      Comp.wp (Comp.read (C := C) f) fun b => F.spec s r g (q b) := by
  rw [Comp.read_eq_spec]
  refine Comp.le_wp_spec fun b => (seq_mono_right _ (F.test_le _ r g)).trans
    (F.seq_left.trans (F.mono id ?_))
  rintro ⟨a, c⟩ ⟨b', hab, hbc, hc⟩
  obtain rfl : c = b' := hbc
  obtain rfl : f c = b := hc
  exact hab

/-- A flag of either branch is one of a conditional. -/
theorem mono_or_left {s₁ s₂ : Bool} {q : Set (α × α)} :
    F.spec (s₁ || s₂) r g q ≤ F.spec s₁ r g q :=
  F.mono (fun h => by simp [h]) subset_rfl

theorem mono_or_right {s₁ s₂ : Bool} {q : Set (α × α)} :
    F.spec (s₁ || s₂) r g q ≤ F.spec s₂ r g q :=
  F.mono (fun h => by simp [h]) subset_rfl

/-- A conditional on a value: the preconditions of the branches. The flag is either branch's,
so it does not depend on the value. -/
theorem le_wp_ite {p : Prop} [Decidable p] {m m' : Comp C β} {Q : β → C} {s₁ s₂ : Bool}
    {q₁ q₂ : Set (α × α)} (h : F.spec s₁ r g q₁ ≤ Comp.wp m Q)
    (h' : F.spec s₂ r g q₂ ≤ Comp.wp m' Q) :
    F.spec (s₁ || s₂) r g (if p then q₁ else q₂) ≤ Comp.wp (if p then m else m') Q := by
  split
  · exact F.mono_or_left.trans h
  · exact F.mono_or_right.trans h'

/-- A dependent conditional on a value: the preconditions of the branches. -/
theorem le_wp_dite {p : Prop} [Decidable p] {m : p → Comp C β} {m' : ¬p → Comp C β}
    {Q : β → C} {s₁ s₂ : Bool} {q₁ : p → Set (α × α)} {q₂ : ¬p → Set (α × α)}
    (h : ∀ hp, F.spec s₁ r g (q₁ hp) ≤ Comp.wp (m hp) Q)
    (h' : ∀ hp, F.spec s₂ r g (q₂ hp) ≤ Comp.wp (m' hp) Q) :
    F.spec (s₁ || s₂) r g (if hp : p then q₁ hp else q₂ hp) ≤
      Comp.wp (if hp : p then m hp else m' hp) Q := by
  split
  · exact F.mono_or_left.trans (h _)
  · exact F.mono_or_right.trans (h' _)

/-- A case split on a sum: the preconditions of the cases. -/
theorem le_wp_sumElim {β₁ β₂ : Type} {f : β₁ → Comp C β} {f' : β₂ → Comp C β} {Q : β → C}
    {s₁ s₂ : Bool} {q₁ : β₁ → Set (α × α)} {q₂ : β₂ → Set (α × α)}
    (x : β₁ ⊕ β₂) (h₁ : ∀ a, F.spec s₁ r g (q₁ a) ≤ Comp.wp (f a) Q)
    (h₂ : ∀ b, F.spec s₂ r g (q₂ b) ≤ Comp.wp (f' b) Q) :
    F.spec (s₁ || s₂) r g (Sum.elim q₁ q₂ x) ≤ Comp.wp (Sum.elim f f' x) Q := by
  cases x
  · exact F.mono_or_left.trans (h₁ _)
  · exact F.mono_or_right.trans (h₂ _)

/-- Parallel composition: residual through the conjunction of the threads' postconditions. -/
theorem le_wp_par [InfiniteSync C α] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r₁ r₂ g₁ g₂ : Set (α × α)} {q₁ : β₁ → Set (α × α)}
    {q₂ : β₂ → Set (α × α)} {q : β₁ × β₂ → Set (α × α)} {s : Bool}
    (h₁ : m₁ ≤ Comp.spec fun a => rgt r₁ g₁ (q₁ a)) (h₂ : m₂ ≤ Comp.spec fun b => rgt r₂ g₂ (q₂ b))
    (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g) :
    F.spec s r g {x | ∀ p : β₁ × β₂, x ∈ relResid (q p) (relRTC (r ∪ g) ∩ (q₁ p.1 ∩ q₂ p.2))} ≤
      Comp.wp (Comp.par m₁ m₂) fun p => F.spec s r g (q p) :=
  Comp.le_wp_of_le_spec (Comp.par_le_spec_rgt h₁ h₂ hr₁ hr₂) (F.le_wp_spec_rgt_rg subset_rfl hg)

/-- Parallel composition, each thread by a member of the family. -/
theorem le_wp_par_fam [InfiniteSync C α] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r₁ r₂ g₁ g₂ : Set (α × α)} {q₁ : β₁ → Set (α × α)}
    {q₂ : β₂ → Set (α × α)} {q : β₁ × β₂ → Set (α × α)} {s : Bool}
    (h₁ : m₁ ≤ Comp.spec fun a => F.spec false r₁ g₁ (q₁ a))
    (h₂ : m₂ ≤ Comp.spec fun b => F.spec false r₂ g₂ (q₂ b))
    (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g) :
    F.spec s r g {x | ∀ p : β₁ × β₂, x ∈ relResid (q p) (relRTC (r ∪ g) ∩ (q₁ p.1 ∩ q₂ p.2))} ≤
      Comp.wp (Comp.par m₁ m₂) fun p => F.spec s r g (q p) :=
  Comp.le_wp_of_le_spec (Comp.par_le_spec h₁ h₂ fun _ _ =>
    (RGAlgebra.par_mono (F.mono_rg hr₁ subset_rfl) (F.mono_rg hr₂ subset_rfl)).trans F.par_le)
    (F.le_wp_spec_rg subset_rfl hg)

/-- Parallel composition, each thread by a member of the family, one of them stepping: so does
the composition, and the flag is cleared (`RGFamily.par_le`). -/
theorem le_wp_par_step [InfiniteSync C α] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r₁ r₂ g₁ g₂ : Set (α × α)} {q₁ : β₁ → Set (α × α)}
    {q₂ : β₂ → Set (α × α)} {q : β₁ × β₂ → Set (α × α)} {s s₁ s₂ : Bool}
    (hst : (s₁ || s₂) = true)
    (h₁ : m₁ ≤ Comp.spec fun a => F.spec s₁ r₁ g₁ (q₁ a))
    (h₂ : m₂ ≤ Comp.spec fun b => F.spec s₂ r₂ g₂ (q₂ b))
    (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g) :
    F.spec false r g {x | ∀ p : β₁ × β₂, x ∈ relResid (q p) (q₁ p.1 ∩ q₂ p.2)} ≤
      Comp.wp (Comp.par m₁ m₂) fun p => F.spec s r g (q p) :=
  Comp.le_wp_of_le_spec (Comp.par_le_spec h₁ h₂ fun _ _ =>
    (RGAlgebra.par_mono (F.mono_rg hr₁ subset_rfl) (F.mono_rg hr₂ subset_rfl)).trans F.par_le)
    (F.le_wp_spec_step fun _ => (F.mono_rg subset_rfl hg).trans (F.mono (fun _ => hst) subset_rfl))

/-- One atomic step related by `t a` for its result `a`, checked: `p` after rely steps, and the
postcondition at each result, residual through rely steps, the step, and rely steps. -/
theorem le_wp_atomicRelAssert {γ : Type} [Nonempty γ] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {p : Set α} {t : γ → Set (α × α)} {s : Bool} (hg : ∀ a, Set.diagonal α ∪ t a ⊆ g)
    (q : γ → Set (α × α)) :
    F.spec false r g {x | (∀ y, (x.2, y) ∈ r → y ∈ p) ∧ ∀ a, x ∈ relResid (q a) (r ○ t a ○ r)} ≤
      Comp.wp (Comp.atomicRelAssert (C := C) p t) fun a => F.spec s r g (q a) := by
  unfold Comp.atomicRelAssert
  refine Comp.le_wp_spec fun a => ?_
  set pre := {x : α × α | (∀ y, (x.2, y) ∈ r → y ∈ p) ∧ ∀ a, x ∈ relResid (q a) (r ○ t a ○ r)}
  have hd : Set.diagonal α ⊆ g := Set.subset_union_left.trans (hg a)
  have h₁ : F.spec false r g pre ⨾ RGAlgebra.idle ≤ F.spec false r g (pre ○ r) :=
    (seq_mono_right _ (F.idle_le hd)).trans F.seq_left
  have h₂ : F.spec false r g (pre ○ r) ⨾ assert p = F.spec false r g (pre ○ r) :=
    F.seq_assert fun _ ⟨_, hy, hyz⟩ => hy.1 _ hyz
  have h₃ : (π (t a) : C) ⨾ RGAlgebra.idle ≤ F.spec s r g (r ○ t a ○ r) := by
    refine le_trans ?_ (F.pstep_le (hg a))
    calc (π (t a) : C) ⨾ RGAlgebra.idle = nil ⨾ (π (t a) ⨾ RGAlgebra.idle) := (nil_seq _).symm
      _ ≤ RGAlgebra.idle ⨾ (π (t a) ⨾ RGAlgebra.idle) := seq_mono_left nil_le_idle _
      _ = RGAlgebra.pstep (t a) := by rw [RGAlgebra.pstep, SeqAlgebra.seq_assoc]
  calc F.spec false r g pre ⨾ (RGAlgebra.idle ⨾ (assert p ⨾ (π (t a) ⨾ RGAlgebra.idle)))
      = (F.spec false r g pre ⨾ RGAlgebra.idle) ⨾ assert p ⨾ (π (t a) ⨾ RGAlgebra.idle) := by
        simp only [SeqAlgebra.seq_assoc]
    _ ≤ F.spec false r g (pre ○ r) ⨾ assert p ⨾ (π (t a) ⨾ RGAlgebra.idle) :=
        seq_mono_left (seq_mono_left h₁ _) _
    _ ≤ F.spec false r g (pre ○ r) ⨾ F.spec s r g (r ○ t a ○ r) := by
        rw [h₂]; exact seq_mono_right _ h₃
    _ ≤ F.spec s r g (q a) := F.seq_right.trans (F.mono id ?_)
  rintro ⟨x, z⟩ ⟨y, ⟨y₀, hpre, hy⟩, hz⟩
  obtain ⟨m, ⟨k, hk, hkm⟩, hmz⟩ := hz
  exact hpre.2 a z ⟨m, ⟨k, SetRel.trans (R := r) hy hk, hkm⟩, hmz⟩

/-! ### Guarantees from where a step is taken

The rules above ask a step to keep to the guarantee from every state. Jones's rule asks it only
from the states where the step can be taken: those the precondition allows, after rely steps.
These rules put that condition into the precondition, so a step that keeps to the guarantee
only while, say, a lock is held is accepted where the precondition says the lock is held.
`rg_vcgen` uses them when it cannot show a step keeps to the guarantee from every state. -/

/-- A padded step after a member keeps to the guarantee if it does from the states the member
ends in, after rely steps: before the step, the state is one of those. -/
theorem seq_pstep_le_guarded [SetRel.IsRefl r] [SetRel.IsTrans r] {pre w : Set (α × α)}
    {s : Bool} (hd : Set.diagonal α ⊆ g)
    (hw : ∀ x ∈ pre, ∀ y z, (x.2, y) ∈ r → (y, z) ∈ w → (y, z) ∈ g) :
    F.spec false r g pre ⨾ RGAlgebra.pstep w ≤
      F.spec s r g (pre ○ (relRTC (r ∪ g) ∩ (r ○ w ○ r))) := by
  set P : Set α := {y | ∃ x ∈ pre, (x.2, y) ∈ r}
  have h₁ : F.spec false r g pre ⨾ RGAlgebra.idle ≤ F.spec false r g (pre ○ r) :=
    (seq_mono_right _ (F.idle_le hd)).trans F.seq_left
  have h₂ : F.spec false r g (pre ○ r) ⨾ τ P = F.spec false r g (pre ○ r) :=
    F.seq_test fun x ⟨y, hy, hyz⟩ => ⟨(x.1, y), hy, hyz⟩
  have hg : Set.diagonal α ∪ {x | x ∈ w ∧ x.1 ∈ P} ⊆ g :=
    Set.union_subset hd fun x ⟨hx, y, hy, hyx⟩ => hw y hy x.1 x.2 hyx hx
  have h₃ : (π {x | x ∈ w ∧ x.1 ∈ P} : C) ⨾ RGAlgebra.idle ≤
      F.spec s r g (relRTC (r ∪ g) ∩ (r ○ {x | x ∈ w ∧ x.1 ∈ P} ○ r)) := by
    refine le_trans ?_ (F.pstep_le_traded hg)
    calc (π {x | x ∈ w ∧ x.1 ∈ P} : C) ⨾ RGAlgebra.idle
        = nil ⨾ (π {x | x ∈ w ∧ x.1 ∈ P} ⨾ RGAlgebra.idle) := (nil_seq _).symm
      _ ≤ RGAlgebra.idle ⨾ (π {x | x ∈ w ∧ x.1 ∈ P} ⨾ RGAlgebra.idle) :=
          seq_mono_left nil_le_idle _
      _ = RGAlgebra.pstep {x | x ∈ w ∧ x.1 ∈ P} := by rw [RGAlgebra.pstep, SeqAlgebra.seq_assoc]
  calc F.spec false r g pre ⨾ RGAlgebra.pstep w
      = (F.spec false r g pre ⨾ RGAlgebra.idle) ⨾ (π w ⨾ RGAlgebra.idle) := by
        rw [RGAlgebra.pstep]
        simp only [SeqAlgebra.seq_assoc]
    _ ≤ F.spec false r g (pre ○ r) ⨾ (π w ⨾ RGAlgebra.idle) := seq_mono_left h₁ _
    _ = F.spec false r g (pre ○ r) ⨾ (π {x | x ∈ w ∧ x.1 ∈ P} ⨾ RGAlgebra.idle) := by
        conv_lhs => rw [← h₂]
        rw [SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc (τ P), Steps.test_step]
    _ ≤ F.spec false r g (pre ○ r) ⨾
        F.spec s r g (relRTC (r ∪ g) ∩ (r ○ {x | x ∈ w ∧ x.1 ∈ P} ○ r)) := seq_mono_right _ h₃
    _ ≤ F.spec s r g (pre ○ (relRTC (r ∪ g) ∩ (r ○ w ○ r))) := F.seq_right.trans (F.mono id ?_)
  rintro ⟨x, z⟩ ⟨y, ⟨y₀, hpre, hy⟩, hz, m, ⟨k, hk, hkm, -⟩, hmz⟩
  exact ⟨y₀, hpre, SetRel.trans (R := relRTC (r ∪ g)) (subset_relRTC _ (Or.inl hy)) hz,
    m, ⟨k, SetRel.trans (R := r) hy hk, hkm⟩, hmz⟩

/-- A padded step, keeping to the guarantee from where it is taken: residual through rely steps,
the step, and rely steps, and the step guaranteed from every state reached by rely steps. -/
theorem le_wp_pstep_guarded [SetRel.IsRefl r] [SetRel.IsTrans r] {w : Set (α × α)} {s : Bool}
    (hd : Set.diagonal α ⊆ g) (q : Unit → Set (α × α)) :
    F.spec false r g {x | x ∈ relResid (q ()) (r ○ w ○ r) ∧
        ∀ y z, (x.2, y) ∈ r → (y, z) ∈ w → (y, z) ∈ g} ≤
      Comp.wp (Comp.pstep (C := C) w) fun u => F.spec s r g (q u) :=
  Comp.le_wp_cmd <| by
    refine (F.seq_pstep_le_guarded hd fun _ hx => ?_).trans (F.mono id fun _ ⟨_, hy, _, hyz⟩ => ?_)
    · exact hx.2
    · exact hy.1 _ hyz

/-- A relational atomic step, keeping to the guarantee from where it is taken. -/
theorem le_wp_atomicRel_guarded {γ : Type} [Nonempty γ] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {t : γ → Set (α × α)} {s : Bool} (hd : Set.diagonal α ⊆ g) (q : γ → Set (α × α)) :
    F.spec false r g {x | ∀ a, x ∈ relResid (q a) (relRTC (r ∪ g) ∩ (r ○ t a ○ r)) ∧
        ∀ y z, (x.2, y) ∈ r → (y, z) ∈ t a → (y, z) ∈ g} ≤
      Comp.wp (Comp.atomicRel (C := C) t) fun a => F.spec s r g (q a) := by
  unfold Comp.atomicRel
  refine Comp.le_wp_spec fun a =>
    (F.seq_pstep_le_guarded hd fun _ hx => ?_).trans (F.mono id fun _ ⟨_, hy, hyz⟩ => ?_)
  · exact (hx a).2
  · exact (hy a).1 _ hyz

/-- An atomic step, keeping to the guarantee from where it is taken. -/
theorem le_wp_atomic_guarded {γ : Type} [Nonempty γ] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {f : α → γ × α} {s : Bool} (hd : Set.diagonal α ⊆ g) (q : γ → Set (α × α)) :
    F.spec false r g {x | (∀ a, x ∈ relResid (q a)
        (relRTC (r ∪ g) ∩ (r ○ {y : α × α | f y.1 = (a, y.2)} ○ r))) ∧
        ∀ y, (x.2, y) ∈ r → (y, (f y).2) ∈ g} ≤
      Comp.wp (Comp.atomic (C := C) f) fun a => F.spec s r g (q a) := by
  unfold Comp.atomic
  refine Comp.le_wp_spec fun a =>
    (F.seq_pstep_le_guarded hd fun x hx y z hy hz => ?_).trans (F.mono id fun _ ⟨_, hy, hyz⟩ => ?_)
  · have hz : f y = (a, z) := hz
    simpa [hz] using hx.2 y hy
  · exact hy.1 a _ hyz

/-- One atomic step related by `t a` for its result `a`, checked, keeping to the guarantee from
where it is taken: `p` after rely steps, and at each result the postcondition, residual through
rely steps, the step, and rely steps, and the step guaranteed from every state reached by rely
steps. -/
theorem le_wp_atomicRelAssert_guarded {γ : Type} [Nonempty γ] [SetRel.IsRefl r]
    [SetRel.IsTrans r] {p : Set α} {t : γ → Set (α × α)} {s : Bool} (hd : Set.diagonal α ⊆ g)
    (q : γ → Set (α × α)) :
    F.spec false r g {x | (∀ y, (x.2, y) ∈ r → y ∈ p) ∧ ∀ a,
        x ∈ relResid (q a) (relRTC (r ∪ g) ∩ (r ○ t a ○ r)) ∧
        ∀ y z, (x.2, y) ∈ r → (y, z) ∈ t a → (y, z) ∈ g} ≤
      Comp.wp (Comp.atomicRelAssert (C := C) p t) fun a => F.spec s r g (q a) := by
  unfold Comp.atomicRelAssert
  refine Comp.le_wp_spec fun a => ?_
  set pre := {x : α × α | (∀ y, (x.2, y) ∈ r → y ∈ p) ∧ ∀ a,
    x ∈ relResid (q a) (relRTC (r ∪ g) ∩ (r ○ t a ○ r)) ∧
    ∀ y z, (x.2, y) ∈ r → (y, z) ∈ t a → (y, z) ∈ g}
  have h₁ : F.spec false r g pre ⨾ RGAlgebra.idle ≤ F.spec false r g (pre ○ r) :=
    (seq_mono_right _ (F.idle_le hd)).trans F.seq_left
  have h₂ : F.spec false r g (pre ○ r) ⨾ assert p = F.spec false r g (pre ○ r) :=
    F.seq_assert fun _ ⟨_, hy, hyz⟩ => hy.1 _ hyz
  have h₃ : (π (t a) : C) ⨾ RGAlgebra.idle ≤ RGAlgebra.pstep (t a) :=
    calc (π (t a) : C) ⨾ RGAlgebra.idle = nil ⨾ (π (t a) ⨾ RGAlgebra.idle) := (nil_seq _).symm
      _ ≤ RGAlgebra.idle ⨾ (π (t a) ⨾ RGAlgebra.idle) := seq_mono_left nil_le_idle _
      _ = RGAlgebra.pstep (t a) := by rw [RGAlgebra.pstep, SeqAlgebra.seq_assoc]
  calc F.spec false r g pre ⨾ (RGAlgebra.idle ⨾ (assert p ⨾ (π (t a) ⨾ RGAlgebra.idle)))
      = (F.spec false r g pre ⨾ RGAlgebra.idle) ⨾ assert p ⨾ (π (t a) ⨾ RGAlgebra.idle) := by
        simp only [SeqAlgebra.seq_assoc]
    _ ≤ F.spec false r g (pre ○ r) ⨾ assert p ⨾ (π (t a) ⨾ RGAlgebra.idle) :=
        seq_mono_left (seq_mono_left h₁ _) _
    _ ≤ F.spec false r g (pre ○ r) ⨾ RGAlgebra.pstep (t a) := by
        rw [h₂]
        exact seq_mono_right _ h₃
    _ ≤ F.spec s r g ((pre ○ r) ○ (relRTC (r ∪ g) ∩ (r ○ t a ○ r))) :=
        F.seq_pstep_le_guarded hd fun _ ⟨_, hk, hkx⟩ _ _ hy hz =>
          (hk.2 a).2 _ _ (SetRel.trans (R := r) hkx hy) hz
    _ ≤ F.spec s r g (q a) := F.mono id ?_
  rintro ⟨x, z⟩ ⟨m, ⟨k, hpre, hkm⟩, hz, n, ⟨j, hmj, hjn⟩, hnz⟩
  exact (hpre.2 a).1 z ⟨SetRel.trans (R := relRTC (r ∪ g)) (subset_relRTC _ (Or.inl hkm)) hz,
    n, ⟨j, SetRel.trans (R := r) hkm hmj, hjn⟩, hnz⟩

/-- A specification leaf `rgt r' g'` asserting `p` first: the context must end in `p`. -/
theorem le_wp_assert_spec_rgt_rg [Nonempty β] {p : Set α} {r' g' : Set (α × α)}
    {t q : β → Set (α × α)} {s : Bool} (hr : r ⊆ r') (hg : g' ⊆ g) :
    F.spec s r g {x | x.2 ∈ p ∧ ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} ≤
      Comp.wp (Comp.seqL (assert p) (Comp.spec fun b => (rgt r' g' (t b) : C)))
        fun b => F.spec s r g (q b) := by
  have hp : ∀ x ∈ {x : α × α | x.2 ∈ p ∧ ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)},
      x.2 ∈ p := fun _ hx => hx.1
  have hsub : {x : α × α | x.2 ∈ p ∧ ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} ⊆
      {x | ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} := fun _ hx => hx.2
  exact Comp.le_wp_seqL ((F.seq_assert (s := s) (r := r) (g := g) hp).trans_le
    ((F.mono id hsub).trans (F.le_wp_spec_rgt_rg hr hg)))

/-- A specification leaf `rgt r' g'` asserting `p` first, its rely and guarantee fitting the
context's only where the precondition says so: the fit joins `p`, so that it may rest on values
the program computed, the part of the state a callee is given, say (Jones's rule, for a leaf).
The leaf's run is then known by its relation and by the context's rely and its own guarantee:
what the context's rely keeps and the leaf does not touch, it keeps. -/
theorem le_wp_assert_spec_rgt_rg_guarded [Nonempty β] {p : Set α} {r' g' : Set (α × α)}
    {t q : β → Set (α × α)} {s : Bool} :
    F.spec s r g {x | x.2 ∈ {_y | r ⊆ r' ∧ g' ⊆ g} ∩ p ∧
        ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g') ∩ t b)} ≤
      Comp.wp (Comp.seqL (assert p) (Comp.spec fun b => (rgt r' g' (t b) : C)))
        fun b => F.spec s r g (q b) := by
  refine le_trans ?_ ((F.le_wp_assert_spec_rgt_rg (p := {_y | r ⊆ r' ∧ g' ⊆ g} ∩ p)
    (t := fun b => relRTC (r ∪ g') ∩ t b) subset_rfl subset_rfl).trans (Comp.wp_anti ?_ _))
  · exact F.mono id fun x hx => ⟨hx.1, fun b y hy => hx.2 b y hy.2⟩
  rw [← assert_seq_assert, ← Comp.seqL_seqL]
  refine Comp.le_seqL_assert_of_imp fun h => ?_
  have hm := Comp.le_def.mp (Comp.spec_mono (C := C) fun b =>
    ((rgt_mono_rg (q := t b) h.1 subset_rfl).trans (rgt_trading _ _ _).le).trans
      (rgt_mono_rg subset_rfl h.2))
  exact Comp.le_def.mpr ⟨seq_mono_right _ hm.1, fun b => seq_mono_right _ (hm.2 b)⟩

/-- A specification leaf of the family asserting `p` first: the context must end in `p`. -/
theorem le_wp_assert_spec_rg [Nonempty β] {p : Set α} {r' g' : Set (α × α)}
    {t q : β → Set (α × α)} {s : Bool} (hr : r ⊆ r') (hg : g' ⊆ g) :
    F.spec s r g {x | x.2 ∈ p ∧ ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} ≤
      Comp.wp (Comp.seqL (assert p) (Comp.spec fun b => F.spec false r' g' (t b)))
        fun b => F.spec s r g (q b) := by
  have hp : ∀ x ∈ {x : α × α | x.2 ∈ p ∧ ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)},
      x.2 ∈ p := fun _ hx => hx.1
  have hsub : {x : α × α | x.2 ∈ p ∧ ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} ⊆
      {x | ∀ b, x ∈ relResid (q b) (relRTC (r ∪ g) ∩ t b)} := fun _ hx => hx.2
  exact Comp.le_wp_seqL ((F.seq_assert (s := s) (r := r) (g := g) hp).trans_le
    ((F.mono id hsub).trans (F.le_wp_spec_rg hr hg)))

/-! ### Specifications and triples -/

/-- A program meets a specification when a precondition, unflagged, holds of the identity. -/
theorem le_spec_of_le_wp {m : Comp C β} {Q : β → C} {pre : Set (α × α)}
    (h : F.spec false r g pre ≤ Comp.wp m Q) (hpre : ∀ s, (s, s) ∈ pre) : m ≤ Comp.spec Q :=
  Comp.le_spec_of_le_wp h (F.nil_le hpre)

/-- The same, for a specification of the family. -/
theorem le_spec_of_le_wp' {m : Comp C β} {q : β → Set (α × α)} {pre : Set (α × α)}
    (h : F.spec false r g pre ≤ Comp.wp m fun b => F.spec false r g (q b))
    (hpre : ∀ s, (s, s) ∈ pre) : m ≤ Comp.spec fun b => F.spec false r g (q b) :=
  F.le_spec_of_le_wp h hpre

/-- A triple of the family, encoded with a test, holds when a precondition holds of the identity
on `p`. -/
theorem triple_of_le_wp {p : Set α} {m : Comp C β} {q : β → Set α} {pre : Set (α × α)}
    (h : F.spec false r g pre ≤ Comp.wp m fun b => F.spec false r g {x | x.2 ∈ q b})
    (hpre : ∀ s ∈ p, (s, s) ∈ pre) :
    Comp.seqL (τ p) m ≤ Comp.spec fun b => F.spec false r g {x | x.2 ∈ q b} := by
  refine Comp.le_wp_iff.mp ((F.test_le p r g).trans ((F.mono id ?_).trans h))
  rintro ⟨s, t⟩ ⟨ht, hs⟩
  change t = s at ht
  subst ht
  exact hpre t hs

/-- A program meets a specification once `p` is asserted when a precondition holds of the
identity on `p`. -/
theorem le_assert_spec_of_le_wp {m : Comp C β} {Q : β → C} {p : Set α} {pre : Set (α × α)}
    (h : F.spec false r g pre ≤ Comp.wp m Q) (hpre : ∀ s ∈ p, (s, s) ∈ pre) :
    m ≤ Comp.seqL (assert p) (Comp.spec Q) := by
  have hsub : {x : α × α | x.2 = x.1 ∧ x.1 ∈ p} ⊆ pre := by
    rintro ⟨s, t⟩ ⟨ht, hs⟩
    change t = s at ht
    subst ht
    exact hpre t hs
  have ht := Comp.le_wp_iff.mp ((F.test_le p r g).trans ((F.mono id hsub).trans h))
  exact Comp.le_def.mpr ⟨le_assert_seq_iff.mpr (Comp.le_def.mp ht).1,
    fun b => le_assert_seq_iff.mpr ((Comp.le_def.mp ht).2 b)⟩

end RGFamily

end RGAlgebra
