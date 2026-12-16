import RGAlgebra.Partial
import RGAlgebra.SpecFamily

/-!
# Partial correctness for `rg_vcgen`

Partial specifications, `rgp`, with the stepping ones, `rgps`, as flagged members, form a family
that `rg_vcgen` computes through (`rgpFamily`). Their laws are those of `RGAlgebra.Partial`, and
trading (`rgp_trading`).

A `while` or `repeat` loop that need not exit meets a family of partial specifications `S b c`,
from an iteration at `b` to the loop returning `c`, related by `R b c`, when each iteration
either exits, related by `R b c`, or continues at `b'` taking a step, related so that the rest of
the loop then relates by `R b c` (`RGFamily.le_wp_while_partial`). No variant is needed: the
specification of the rest is assumed, which is sound for the runs that exit, by induction on the
iterations, and the runs that never exit are within the rely and guarantee since every iteration
steps (`Comp.loop_le_of_steps`). As a rule for `rg_vcgen`, it reduces each iteration with the
flag asked for where it continues.

Partial triples compose in parallel, each thread relying on the other's guarantee
(`Comp.RGPTriple.par`). And a partial triple whose runs stay inside a set of states `S`, which
its rely and guarantee keep, needs its rely and guarantee only on steps from `S`
(`Comp.RGPTriple.restrict`, from `test_seq_rgSpec_le`): a critical section proved with no
interference holds under a lock protocol in which nothing changes while the lock is held.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

set_option linter.unusedSectionVars false

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  {r g : Set (α × α)}

/-- A postcondition may assume it is reached by rely and guarantee steps. -/
theorem rgp_trading (q : Set (α × α)) : (rgp r g q : C) ≤ rgp r g (relRTC (r ∪ g) ∩ q) := by
  have h₁ : (rgSpec r g : C) ≤ rgSpec r g ⋒ (rely r ⋒ pspec (relRTC (r ∪ g))) :=
    (conj_idem _).symm.le.trans (conj_mono_right _ (rgSpec_le_rely_conj_pspec r g))
  have h₂ : (rgSpec r g : C) ⋒ rely r ≤ rgSpec r g := by
    have h := (rgSpec_conj r g r Set.univ : (_ : C) ≤ _)
    rwa [Set.inter_self, Set.inter_univ] at h
  calc (rgp r g q : C) = rgSpec r g ⋒ pspec q := rfl
    _ ≤ (rgSpec r g ⋒ (rely r ⋒ pspec (relRTC (r ∪ g)))) ⋒ pspec q := conj_mono h₁ le_rfl
    _ = (rgSpec r g ⋒ rely r) ⋒ (pspec (relRTC (r ∪ g)) ⋒ pspec q) := by
        simp only [conj_assoc]
    _ ≤ rgSpec r g ⋒ pspec (relRTC (r ∪ g) ∩ q) := conj_mono h₂ (conj_pspec_pspec _ _).le

/-- Partial specifications in parallel: each thread relies on what the other guarantees, and
together they guarantee either's steps; if both end, both postconditions hold. Unlike for
total ones (`rgt_par_rgt_le`), nothing is assumed of synchronisation: a run that does not end
is allowed. -/
theorem rgp_par_rgp_le (r g₁ g₂ q₁ q₂ : Set (α × α)) :
    (rgp (r ∪ g₂) g₁ q₁ : C) ∥ rgp (r ∪ g₁) g₂ q₂ ≤ rgp r (g₁ ∪ g₂) (q₁ ∩ q₂) :=
  (par_conj_exchange _ _ _ _).trans (conj_mono
    (rgSpec_par Set.subset_union_left Set.subset_union_left Set.subset_union_right
      Set.subset_union_right Set.subset_union_left Set.subset_union_right)
    (par_pspec_pspec _ _).le)

/-! ### Steps in parallel

A thread that takes a step makes the composition take one: synchronously, its step is a step of
both. Unfolded, a stepping specification starts with a step, or aborts; against the other
thread's unfolding, each pair of first moves is a step within the guarantee or outside the rely
(`rgStep_par_rgSpec`, by the cases of `rgSpec_par`). -/

/-- A step within the guarantee then rely-guarantee runs, or a step outside the rely, steps. -/
theorem atom_seq_sup_abort_le_rgStep (r g : Set (α × α)) :
    (atom g r : C) ⨾ rgSpec r g ⊔ ε rᶜ ⨾ ⊤ ≤ rgStep r g := by
  refine sup_le ?_ ?_
  · calc (atom g r : C) ⨾ rgSpec r g = nil ⨾ atom g r ⨾ rgSpec r g := by rw [nil_seq]
      _ ≤ rgStep r g := seq_mono_left (seq_mono_left (nil_le_rgSpec r g) _) _
  · calc (ε rᶜ : C) ⨾ ⊤ = ε rᶜ ⨾ ⊤ ⨾ (atom g r ⨾ rgSpec r g) := by
          rw [SeqAlgebra.seq_assoc (ε rᶜ) ⊤, abort_seq]
      _ ≤ rgSpec r g ⨾ (atom g r ⨾ rgSpec r g) := by
          refine seq_mono_left ?_ _
          rw [rgSpec_unfold]
          exact le_sup_right
      _ = rgStep r g := by rw [rgStep, SeqAlgebra.seq_assoc]

/-- A stepping specification starts with a step, or aborts. -/
theorem rgStep_le_unfold (r g : Set (α × α)) :
    (rgStep r g : C) ≤ atom g r ⨾ rgSpec r g ⊔ ε rᶜ ⨾ ⊤ := by
  have e : (rgStep r g : C) = rgSpec r g ⨾ (atom g r ⨾ rgSpec r g) := by
    rw [rgStep, SeqAlgebra.seq_assoc]
  rw [e]
  refine (seq_mono_left (rgSpec_unfold r g).le _).trans ?_
  simp only [seq_sup_left, nil_seq, SeqAlgebra.seq_assoc, abort_seq, sup_le_iff]
  refine ⟨⟨le_sup_left, ?_⟩, le_sup_right⟩
  refine le_sup_of_le_left (seq_mono_right _ ?_)
  have h := rgStep_le_rgSpec (C := C) r g
  rwa [rgStep, SeqAlgebra.seq_assoc] at h

/-- An atomic step within the guarantee continues; one outside the rely aborts. -/
theorem atom_seq_le_step {r g G R : Set (α × α)} (hG : G ⊆ g) (x : C) :
    atom G R ⨾ x ≤ atom g r ⨾ x ⊔ ε rᶜ ⨾ ⊤ := by
  have hR : (ε R : C) ≤ ε r ⊔ ε rᶜ := by
    rw [← env_union, Set.union_compl_self]
    exact env_mono (Set.subset_univ _)
  calc atom G R ⨾ x ≤ (atom g r ⊔ ε rᶜ) ⨾ x := by
        refine seq_mono_left ?_ _
        unfold atom
        exact sup_le (le_sup_of_le_left (le_sup_of_le_left (step_mono hG)))
          (hR.trans (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    _ ≤ atom g r ⨾ x ⊔ ε rᶜ ⨾ ⊤ := by
        rw [seq_sup_left]
        exact sup_le_sup_left (seq_mono_right _ le_top) _

/-- A step that is only an environment step outside the rely aborts. -/
theorem env_seq_le_abort {r G R : Set (α × α)} (hG : G ⊆ ∅) (hR : R ⊆ rᶜ) (y : C) :
    atom G R ⨾ y ≤ ε rᶜ ⨾ ⊤ := by
  refine (seq_mono_left (atom_mono hG subset_rfl) y).trans ?_
  rw [atom_empty]
  exact seq_mono (env_mono hR) le_top

/-- A stepping thread beside any: the composition steps (the parallel rule, `rgSpec_par`). -/
theorem rgStep_par_rgSpec {r₁ r₂ r g₁ g₂ g : Set (α × α)} (hr₁ : r ⊆ r₁) (hr₂ : r ⊆ r₂)
    (h₁₂ : g₁ ⊆ r₂) (h₂₁ : g₂ ⊆ r₁) (hg₁ : g₁ ⊆ g) (hg₂ : g₂ ⊆ g) :
    (rgStep r₁ g₁ : C) ∥ rgSpec r₂ g₂ ≤ rgStep r g := by
  refine (RGAlgebra.par_mono (rgStep_le_unfold r₁ g₁) (rgSpec_unfold r₂ g₂).le).trans
    (le_trans ?_ (atom_seq_sup_abort_le_rgStep r g))
  have e₁ : (ε r₁ᶜ : C) = atom ∅ r₁ᶜ := (atom_empty _).symm
  have e₂ : (ε r₂ᶜ : C) = atom ∅ r₂ᶜ := (atom_empty _).symm
  rw [e₁, e₂]
  simp only [par_sup_left, par_sup, sup_le_iff]
  repeat' refine And.intro ?_ ?_
  all_goals first
    | (rw [par_comm, nil_par_atom]; exact bot_le)
    | (rw [atom_par_sync, atom_par_atom]
       first
         | exact (atom_seq_le_step (Set.union_subset (Set.inter_subset_left.trans hg₁)
             (Set.inter_subset_left.trans hg₂)) _).trans
             (sup_le_sup_right (seq_mono_right _ (rgSpec_par hr₁ hr₂ h₁₂ h₂₁ hg₁ hg₂)) _)
         | (refine (env_seq_le_abort ?_ ?_ _).trans le_sup_right
            · rintro e (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
                first | exact h1 | exact h2 (h₁₂ h1) | exact h2 (h₂₁ h1)
            · rintro e ⟨h1, h2⟩ hr
              first | exact h1 (hr₁ hr) | exact h2 (hr₂ hr)))

/-- Stepping, under a stronger rely and a weaker guarantee: a step outside the stronger rely
aborts. -/
@[gcongr] theorem rgStep_mono_rg {r r' g g' : Set (α × α)} (hr : r' ⊆ r) (hg : g ⊆ g') :
    (rgStep r g : C) ≤ rgStep r' g' := by
  have hS := rgSpec_mono (C := C) hr hg
  calc (rgStep r g : C) = rgSpec r g ⨾ (atom g r ⨾ rgSpec r g) := by
        rw [rgStep, SeqAlgebra.seq_assoc]
    _ ≤ rgSpec r' g' ⨾ (atom g r ⨾ rgSpec r' g') := seq_mono hS (seq_mono_right _ hS)
    _ ≤ rgSpec r' g' ⨾ rgStep r' g' :=
        seq_mono_right _ ((atom_seq_le_step hg _).trans (atom_seq_sup_abort_le_rgStep r' g'))
    _ ≤ rgStep r' g' := by
        have e : (rgSpec r' g' : C) ⨾ rgStep r' g' =
            rgSpec r' g' ⨾ rgSpec r' g' ⨾ atom g' r' ⨾ rgSpec r' g' := by
          simp only [rgStep, SeqAlgebra.seq_assoc]
        rw [e]
        exact seq_mono_left (seq_mono_left (rgSpec_seq r' g') _) _

@[gcongr] theorem rgps_mono_rg {r r' g g' q : Set (α × α)} (hr : r' ⊆ r) (hg : g ⊆ g') :
    (rgps r g q : C) ≤ rgps r' g' q :=
  conj_mono (rgStep_mono_rg hr hg) le_rfl

/-- Partial specifications in parallel, one stepping: the composition steps. -/
theorem rgps_par_rgp_le (r g₁ g₂ q₁ q₂ : Set (α × α)) :
    (rgps (r ∪ g₂) g₁ q₁ : C) ∥ rgp (r ∪ g₁) g₂ q₂ ≤ rgps r (g₁ ∪ g₂) (q₁ ∩ q₂) :=
  (par_conj_exchange _ _ _ _).trans (conj_mono
    (rgStep_par_rgSpec Set.subset_union_left Set.subset_union_left Set.subset_union_right
      Set.subset_union_right Set.subset_union_left Set.subset_union_right)
    (par_pspec_pspec _ _).le)

theorem rgp_par_rgps_le (r g₁ g₂ q₁ q₂ : Set (α × α)) :
    (rgp (r ∪ g₂) g₁ q₁ : C) ∥ rgps (r ∪ g₁) g₂ q₂ ≤ rgps r (g₁ ∪ g₂) (q₁ ∩ q₂) := by
  rw [par_comm, Set.union_comm g₁, Set.inter_comm q₁]
  exact rgps_par_rgp_le r g₂ g₁ q₂ q₁

/-- Partial specifications in parallel, flagged where they step: the composition steps if
either does. -/
theorem rgpFlag_par_le (s₁ s₂ : Bool) (r g₁ g₂ q₁ q₂ : Set (α × α)) :
    (cond s₁ (rgps (r ∪ g₂) g₁ q₁) (rgp (r ∪ g₂) g₁ q₁) : C) ∥
        cond s₂ (rgps (r ∪ g₁) g₂ q₂) (rgp (r ∪ g₁) g₂ q₂) ≤
      cond (s₁ || s₂) (rgps r (g₁ ∪ g₂) (q₁ ∩ q₂)) (rgp r (g₁ ∪ g₂) (q₁ ∩ q₂)) := by
  cases s₁ <;> cases s₂
  · exact rgp_par_rgp_le _ _ _ _ _
  · exact rgp_par_rgps_le _ _ _ _ _
  · exact rgps_par_rgp_le _ _ _ _ _
  · exact (RGAlgebra.par_mono le_rfl (rgps_le_rgp _ _ _)).trans (rgps_par_rgp_le _ _ _ _ _)

/-- A stepping specification relates by rely and guarantee steps: its parts do, rely-guarantee
runs (`rgSpec_le_rely_conj_pspec`) and the atomic step, and the relation is transitive. -/
theorem rgStep_le_conj_pspec (r g : Set (α × α)) :
    (rgStep r g : C) ≤ rgStep r g ⋒ pspec (relRTC (r ∪ g)) := by
  set R := relRTC (r ∪ g)
  have hS : (rgSpec r g : C) ≤ rgSpec r g ⋒ pspec R := by
    have h₂ : (rgSpec r g : C) ⋒ rely r ≤ rgSpec r g := by
      have h := (rgSpec_conj r g r Set.univ : (_ : C) ≤ _)
      rwa [Set.inter_self, Set.inter_univ] at h
    calc (rgSpec r g : C) = rgSpec r g ⋒ rgSpec r g := (conj_idem _).symm
      _ ≤ rgSpec r g ⋒ (rely r ⋒ pspec R) :=
          conj_mono_right _ (rgSpec_le_rely_conj_pspec r g)
      _ = (rgSpec r g ⋒ rely r) ⋒ pspec R := (conj_assoc _ _ _).symm
      _ ≤ rgSpec r g ⋒ pspec R := conj_mono h₂ le_rfl
  have ha : (atom g r : C) ≤ atom g r ⋒ pspec R := by
    unfold atom
    rw [conj_sup_left]
    refine sup_le_sup ?_ ?_
    · calc (π g : C) = π g ⋒ π g := by rw [conj_step_step, Set.inter_self]
        _ ≤ π g ⋒ pspec R := conj_mono_right _ ((step_le_pspec g).trans
            (pspec_mono fun _ hx => subset_relRTC _ (Or.inr hx)))
    · calc (ε r : C) = ε r ⋒ ε r := by rw [conj_env_env, Set.inter_self]
        _ ≤ ε r ⋒ pspec R := conj_mono_right _ ((env_le_pspec r).trans
            (pspec_mono fun _ hx => subset_relRTC _ (Or.inl hx)))
  have hRR : R ○ R ⊆ R := fun _ ⟨_, h₁, h₂⟩ => SetRel.trans (R := R) h₁ h₂
  calc (rgStep r g : C) = rgSpec r g ⨾ atom g r ⨾ rgSpec r g := rfl
    _ ≤ (rgSpec r g ⋒ pspec R) ⨾ (atom g r ⋒ pspec R) ⨾ (rgSpec r g ⋒ pspec R) :=
        seq_mono (seq_mono hS ha) hS
    _ ≤ (rgSpec r g ⨾ atom g r ⋒ pspec R ⨾ pspec R) ⨾ (rgSpec r g ⋒ pspec R) :=
        seq_mono_left (conj_seq_le _ _ _ _) _
    _ ≤ (rgSpec r g ⨾ atom g r ⨾ rgSpec r g) ⋒ (pspec R ⨾ pspec R ⨾ pspec R) :=
        conj_seq_le _ _ _ _
    _ ≤ rgStep r g ⋒ pspec R := conj_mono_right _
        ((seq_mono_left ((pspec_seq _ _).trans (pspec_mono hRR)) _).trans
          ((pspec_seq _ _).trans (pspec_mono hRR)))

/-- A postcondition of a stepping specification may assume it is reached by rely and guarantee
steps. -/
theorem rgps_trading (q : Set (α × α)) : (rgps r g q : C) ≤ rgps r g (relRTC (r ∪ g) ∩ q) :=
  calc (rgps r g q : C) = rgStep r g ⋒ pspec q := rfl
    _ ≤ (rgStep r g ⋒ pspec (relRTC (r ∪ g))) ⋒ pspec q :=
        conj_mono (rgStep_le_conj_pspec r g) le_rfl
    _ = rgStep r g ⋒ pspec (relRTC (r ∪ g) ∩ q) := by
        rw [conj_assoc, conj_pspec_pspec]

/-- Partial correctness: `rgp`, and flagged, `rgps`, which takes a step. -/
def rgpFamily : RGFamily C α where
  spec s r g q := cond s (rgps r g q) (rgp r g q)
  mono {s s' _ _ _ _} hs h := by
    cases s <;> cases s'
    · exact rgp_mono h
    · exact absurd (hs rfl) Bool.false_ne_true
    · exact (rgps_mono h).trans (rgps_le_rgp _ _ _)
    · exact rgps_mono h
  mono_rg {s _ _ _ _ _} hr hg := by
    cases s
    · exact rgp_mono_rg hr hg
    · exact rgps_mono_rg hr hg
  seq_left {s _ _ _ _} := by
    cases s
    · exact rgp_seq _ _
    · exact rgps_seq_rgp _ _
  seq_right {s _ _ _ _} := by
    cases s
    · exact rgp_seq _ _
    · exact rgp_seq_rgps _ _
  rgt_le := rgt_le_rgp _ _ _
  pstep_le {s r g w} _ _ hg := by
    cases s
    · exact (pstep_le_rgt_rely hg).trans (rgt_le_rgp _ _ _)
    · have h := pstep_le_rgps (C := C) (r := r) (Set.subset_union_left.trans hg)
        (Set.subset_union_right.trans hg)
      rw [relRTC_union_diagonal] at h
      exact h
  trading {s _ _ _} := by
    cases s
    · exact rgp_trading _
    · exact rgps_trading _
  seq_assert {s _ _ _ _} h := by
    cases s
    · exact rgp_seq_assert h
    · exact rgps_seq_assert h
  seq_test {s _ _ _ _} h := by
    cases s
    · exact rgp_seq_test_eq h
    · exact rgps_seq_test_eq h
  par_le := rgpFlag_par_le _ _ _ _ _ _ _

/-! ### Restricting to where a specification runs -/

/-- A specification from where `S` holds meets one whose rely and guarantee agree with its own on
steps from `S`, when its rely and guarantee keep `S`: its runs stay in `S` until the environment
leaves its rely, from a state of `S`, so leaving the other's, and then both allow anything. -/
theorem test_seq_rgSpec_le {S : Set α} {r g r' g' : Set (α × α)} (hS : Stable S (r' ∪ g'))
    (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r') (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g) :
    (τ S : C) ⨾ rgSpec r' g' ≤ rgSpec r g := by
  have hu : (τ S : C) ⨾ rgSpec r' g' = τ S ⊔ (τ S ⨾ (π g' ⨾ rgSpec r' g') ⊔
      τ S ⨾ (ε r' ⨾ rgSpec r' g')) ⊔ τ S ⨾ ((ε r'ᶜ ⨾ ⊤) ⨾ rgSpec r' g') := by
    conv_lhs => rw [rgSpec_eq_iter_abort, iter_unfold, ← rgSpec_eq_iter_abort]
    rw [atom, seq_sup_right, seq_nil, seq_sup_left, seq_sup_left, seq_sup_right, seq_sup_right]
    simp only [sup_assoc]
  rw [rgSpec_eq_iter_abort r g, ← seq_nil (iter _)]
  refine iter_induct ((le_of_eq hu).trans ?_)
  set X := (τ S : C) ⨾ rgSpec r' g'
  -- A step guaranteed from `S` lands in `S`.
  have hπ : (τ S : C) ⨾ (π g' ⨾ rgSpec r' g') ≤ π g ⨾ X := by
    rw [← SeqAlgebra.seq_assoc, Steps.test_step,
      ← step_test_of (q := S) fun x (hx : x ∈ g' ∧ x.1 ∈ S) => hS x (Or.inr hx.1) hx.2,
      SeqAlgebra.seq_assoc]
    exact seq_mono_left (step_mono (r := {x | x ∈ g' ∧ x.1 ∈ S}) fun x hx => hg x hx.1 hx.2) _
  -- An environment step from `S`: within both relies it lands in `S`; outside `r` it aborts.
  set A : Set (α × α) := {x | (x ∈ r ∧ x ∈ r') ∧ x.1 ∈ S}
  have hA : (ε A : C) ⨾ τ S = ε A := by
    have h := SyncSteps.env_test (C := C) A S
    have hAS : {x | x ∈ A ∧ x.2 ∈ S} = A :=
      Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, hS x (Or.inl h.1.2) h.2⟩⟩
    rwa [hAS] at h
  have hε : (τ S : C) ⨾ (ε r' ⨾ rgSpec r' g') ≤ ε r ⨾ X ⊔ ε rᶜ ⨾ ⊤ := by
    rw [← SeqAlgebra.seq_assoc, SyncSteps.test_env]
    have hsplit : {x | x ∈ r' ∧ x.1 ∈ S} ⊆ A ∪ rᶜ := fun x hx => by
      by_cases h : x ∈ r
      · exact Or.inl ⟨⟨h, hx.1⟩, hx.2⟩
      · exact Or.inr h
    refine (seq_mono_left (env_mono hsplit) _).trans ?_
    rw [env_union, seq_sup_left]
    refine sup_le_sup ?_ (seq_mono_right _ le_top)
    rw [← hA, SeqAlgebra.seq_assoc]
    exact seq_mono_left (env_mono (r := A) fun x hx => hx.1.1) _
  -- Leaving `r'` from `S` leaves `r`.
  have hab : (τ S : C) ⨾ ((ε r'ᶜ ⨾ ⊤) ⨾ rgSpec r' g') ≤ ε rᶜ ⨾ ⊤ := by
    rw [SeqAlgebra.seq_assoc (ε r'ᶜ), AbortSeq.top_seq, ← SeqAlgebra.seq_assoc, SyncSteps.test_env]
    exact seq_mono_left
      (env_mono (r := {x | x ∈ r'ᶜ ∧ x.1 ∈ S}) (s := rᶜ) fun x hx h => hx.1 (hr x h hx.2)) _
  have htop : (ε rᶜ ⨾ ⊤ : C) ⨾ X = ε rᶜ ⨾ ⊤ := by rw [SeqAlgebra.seq_assoc, AbortSeq.top_seq]
  rw [atom, seq_sup_left, seq_sup_left, htop]
  refine sup_le (sup_le (le_sup_of_le_left (test_le_nil _)) (sup_le ?_ ?_)) ?_
  · exact le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_left hπ))
  · refine hε.trans (sup_le ?_ ?_)
    · exact le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right le_rfl))
    · exact le_sup_of_le_right le_sup_right
  · exact le_sup_of_le_right (hab.trans le_sup_right)

/-- The same for a partial specification. -/
theorem test_seq_rgp_le_restrict {S : Set α} {r g r' g' q : Set (α × α)}
    (hS : Stable S (r' ∪ g')) (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r') (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g) :
    (τ S : C) ⨾ rgp r' g' q ≤ rgp r g q :=
  (test_seq_conj_le _ _ _).trans (conj_mono (test_seq_rgSpec_le hS hr hg)
    ((seq_mono_left (test_le_nil _) _).trans (nil_seq _).le))

/-- From a phase `S` that its rely and guarantee keep, a partial specification restricted to `S`
meets one whose rely and guarantee agree with its own on steps from `S`, and ends in `S`. -/
theorem test_seq_rgp_le_phase {S : Set α} {r g r' g' : Set (α × α)} (hS : Stable S (r' ∪ g'))
    (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r') (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g) (q : Set (α × α)) :
    (τ S : C) ⨾ rgp r' g' q ≤ rgp r g ({p | p.1 ∈ S → p.2 ∈ S} ∩ q) :=
  (seq_mono_right _ (rgp_trading q)).trans ((test_seq_rgp_le_restrict hS hr hg).trans
    (rgp_mono fun _ hp => ⟨fun h => hS.relRTC hp.1 h, hp.2⟩))

namespace Comp

variable {β γ : Type}

/-- A loop refines a family `S` when one iteration followed by `S`, or exiting, refines `S`,
each iteration that continues takes a step, and `S` allows the runs that run forever within the
rely and guarantee. No variant: the runs that never exit step infinitely often. -/
theorem loop_le_of_steps (f : β → Comp C (β ⊕ γ)) {S : β → Comp C γ}
    (hS : ∀ b, f b >>= Sum.elim S pure ≤ S b)
    (hstep : ∀ b, f b ≤ spec (Sum.elim (fun _ => rgStep r g) fun _ => rgSpec r g))
    (hS' : ∀ b, (rgSpec r g : C) ⨾ ⊥ ≤ (S b).div) (b : β) : loop f b ≤ S b := by
  refine loop_le f hS (fun b => ?_) b
  have he : (rgSpec r g : C) ⨾ ⊥ ⨾ ⊥ = rgSpec r g ⨾ ⊥ := by
    rw [SeqAlgebra.seq_assoc, magic_seq]
  have hP : ∀ s : β ⊕ γ, Sum.elim (fun _ => (rgStep r g : C)) (fun _ => rgSpec r g) s ≤
      rgSpec r g := fun s => by
    cases s
    · exact rgStep_le_rgSpec _ _
    · exact le_rfl
  have hu : ∀ c : C, (τ (Set.univ : Set α) : C) ⨾ c = c := fun c => by
    change (τ (⊤ : Set α) : C) ⨾ c = c
    rw [SeqTests.test_top, SeqAlgebra.nil_seq]
  have hu' : ∀ c : C, c ⨾ (τ (Set.univ : Set α) : C) = c := fun c => by
    change c ⨾ (τ (⊤ : Set α) : C) = c
    rw [SeqTests.test_top, SeqAlgebra.seq_nil]
  have h := infiter_body_div_le_inv f (I := fun _ => Set.univ) (c := rgStep r g) he
    (fun b b' => by
      rw [hu, hu']
      refine ((le_def.mp (hstep b)).2 (.inl b')).trans ?_
      rw [spec_ret]
      exact sup_le_sup le_rfl (iSup_le fun s => seq_mono_left (hP s) _))
    (fun b => by
      rw [hu]
      exact (le_def.mp (hstep b)).1.trans (iSup_le fun s => seq_mono_left (hP s) _)) b
  rw [hu] at h
  exact (h.trans (iter_rgStep_seq_le le_rfl)).trans (hS' b)

/-- A triple is a refinement: the program meets, result by result, the specification once its
precondition is asserted. -/
theorem sTriple_iff_le_assert {p : Set α} {m : Comp C β} {Q : β → C} :
    STriple p m Q ↔ m ≤ seqL (assert p) (spec Q) := by
  rw [STriple, le_def, le_def]
  exact ⟨fun ⟨hd, hr⟩ => ⟨le_assert_seq_iff.mpr hd, fun b => le_assert_seq_iff.mpr (hr b)⟩,
    fun ⟨hd, hr⟩ => ⟨le_assert_seq_iff.mp hd, fun b => le_assert_seq_iff.mp (hr b)⟩⟩

/-- Partial triples in parallel: each thread relying on the environment and the other's
guarantee, from both preconditions; if both end, both postconditions hold. -/
theorem RGPTriple.par {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂] {m₁ : Comp C β₁}
    {m₂ : Comp C β₂} {r r₁ r₂ g g₁ g₂ : Set (α × α)} {p₁ p₂ : Set α} {q₁ : β₁ → Set α}
    {q₂ : β₂ → Set α} (h₁ : RGPTriple r₁ g₁ p₁ m₁ q₁) (h₂ : RGPTriple r₂ g₂ p₂ m₂ q₂)
    (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) (hg : g₁ ∪ g₂ ⊆ g) :
    RGPTriple r g (p₁ ∩ p₂) (Comp.par m₁ m₂) fun b => q₁ b.1 ∩ q₂ b.2 := by
  rw [RGPTriple, sTriple_iff_le_assert, seqL_spec] at h₁ h₂ ⊢
  refine par_le_spec h₁ h₂ fun b₁ b₂ => (assert_par subset_rfl _ _).trans (seq_mono_right _ ?_)
  exact ((RGAlgebra.par_mono (rgp_mono_rg hr₁ subset_rfl) (rgp_mono_rg hr₂ subset_rfl)).trans
    (rgp_par_rgp_le _ _ _ _ _)).trans ((rgp_mono_rg subset_rfl hg).trans (rgp_mono fun _ h => h))

/-- A partial triple run inside `S`, which its rely and guarantee keep, holds under any rely and
guarantee agreeing with its own on steps from `S`. A critical section proved with no
interference, say, holds under a lock protocol in which, while the lock is held, the environment
does nothing. -/
theorem RGPTriple.restrict [Nonempty β] {S p : Set α} {r g r' g' : Set (α × α)} {m : Comp C β}
    {q : β → Set α} (hp : p ⊆ S) (hS : Stable S (r' ∪ g')) (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r')
    (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g) (h : RGPTriple r' g' p m q) : RGPTriple r g p m q := by
  have hpS : (τ p : C) = τ S ⨾ τ p := by
    rw [test_seq]
    exact congrArg _ (inf_eq_right.mpr hp).symm
  unfold RGPTriple STriple at h ⊢
  rw [hpS, ← seqL_seqL]
  refine (seqL_mono_right _ h).trans ?_
  rw [seqL_spec]
  exact spec_mono fun _ => test_seq_rgp_le_restrict hS hr hg

end Comp

namespace RGFamily

variable {β γ : Type}

/-- A `while` or `repeat` loop that need not exit, with a family of partial specifications of the
rest of the loop, related by `R b c` from an iteration at `b` to the loop returning `c`: each
iteration either exits related by `R b c`, or continues at `b'`, taking a step, related so that
then `R b' c` relates by `R b c`. The specification `S` is given as written, and `R` read off it
(`hS`). -/
theorem le_wp_while_partial {f : Unit → γ → Comp C (ForInStep γ)} (S : γ → γ → C)
    {R : γ → γ → Set (α × α)} (hS : S = fun b c => rgp r g (R b c))
    (hstep : ∀ b, f () b ≤ Comp.spec fun st => match st with
      | .yield b' => (rgpFamily : RGFamily C α).spec true r g
          {x | ∀ c, x ∈ relResid (R b c) (relRTC (r ∪ g) ∩ R b' c)}
      | .done c => (rgpFamily : RGFamily C α).spec false r g (R b c))
    {b : γ} {x : C} {Q : γ → C} (h : x ≤ Comp.wp (Comp.spec (S b)) Q) :
    x ≤ Comp.wp (forIn Lean.Loop.mk b f) Q := by
  subst hS
  have : Nonempty γ := ⟨b⟩
  have : Nonempty (ForInStep γ) := ⟨.done b⟩
  set F : RGFamily C α := rgpFamily
  set P : γ → ForInStep γ → C := fun b st => match st with
    | .yield b' => F.spec true r g {x | ∀ c, x ∈ relResid (R b c) (relRTC (r ∪ g) ∩ R b' c)}
    | .done c => F.spec false r g (R b c)
  set Ps : γ → γ ⊕ γ → C := fun b => Sum.elim
    (fun b' => F.spec true r g {x | ∀ c, x ∈ relResid (R b c) (relRTC (r ∪ g) ∩ R b' c)})
    fun c => F.spec false r g (R b c)
  -- The iteration as the body of `Comp.loop`.
  have hbody : ∀ b, Comp.loopBody f b ≤ Comp.spec (Ps b) := fun b => by
    refine Comp.le_spec_iff.mpr (Comp.le_wp_bind (Q := P b) (fun st => ?_)
      (Comp.le_spec_iff.mp (hstep b)))
    cases st <;> exact Comp.le_wp_pure le_rfl
  refine Comp.le_wp_of_le_spec ((Comp.forIn_loop_le f b).trans
    (Comp.loop_le_of_steps (r := r) (g := g)
      (S := fun b => Comp.spec fun c => rgp r g (R b c)) (Comp.loopBody f) (fun b => ?_)
      (fun b => ?_)
      (fun b => ?_) b)) h
  · -- An iteration followed by the rest of the loop.
    refine Comp.le_spec_iff.mpr (Comp.le_wp_bind (Q := Ps b) (fun s => ?_)
      (Comp.le_spec_iff.mp (hbody b)))
    cases s with
    | inl b' =>
      exact (F.le_wp_spec_rg (s := true) (q := R b) (t := R b') subset_rfl subset_rfl).trans
        (Comp.wp_mono fun c => F.step_le _)
    | inr c => exact Comp.le_wp_pure le_rfl
  · -- Each iteration that continues steps.
    refine (hbody b).trans (Comp.spec_mono fun s => ?_)
    cases s
    · exact rgps_le_rgStep _ _ _
    · exact rgp_le_rgSpec _ _ _
  · -- Running forever is allowed.
    obtain ⟨c₀⟩ := (inferInstance : Nonempty γ)
    rw [Comp.spec_div]
    refine le_iSup_of_le c₀ ?_
    calc (rgSpec r g : C) ⨾ ⊥ = rgSpec r g ⨾ ⊥ ⨾ ⊥ := by rw [SeqAlgebra.seq_assoc, magic_seq]
      _ ≤ rgp r g (R b c₀) ⨾ ⊥ := seq_mono_left (rgSpec_seq_bot_le_rgp _) _

/-- A partial specification leaf, used from a phase `S` that its rely and guarantee keep, under
partial specifications whose rely and guarantee agree with its own on steps from `S`: the state
is in `S` before it, and the leaf ends in `S`. A critical section proved with no interference,
say, used where the thread holds the lock. -/
theorem le_wp_spec_rgp_phase [Nonempty β] {S : Set α} {r g r' g' : Set (α × α)}
    {t q : β → Set (α × α)} {s : Bool} (hS : Stable S (r' ∪ g'))
    (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r') (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g) :
    (rgpFamily : RGFamily C α).spec s r g {x | (∀ b, x ∈ relResid (q b)
        (relRTC (r ∪ g) ∩ ({p | p.1 ∈ S → p.2 ∈ S} ∩ t b))) ∧ x.2 ∈ S} ≤
      Comp.wp (Comp.spec fun b => (rgp r' g' (t b) : C)) fun b => rgpFamily.spec s r g (q b) :=
  rgpFamily.le_wp_spec_phase fun b => test_seq_rgp_le_phase hS hr hg (t b)

/-- A total specification leaf, used from a phase, under partial specifications: as
`le_wp_spec_rgp_phase`, a total specification being a partial one. -/
theorem le_wp_spec_rgt_rgp_phase [Nonempty β] {S : Set α} {r g r' g' : Set (α × α)}
    {t q : β → Set (α × α)} {s : Bool} (hS : Stable S (r' ∪ g'))
    (hr : ∀ x ∈ r, x.1 ∈ S → x ∈ r') (hg : ∀ x ∈ g', x.1 ∈ S → x ∈ g) :
    (rgpFamily : RGFamily C α).spec s r g {x | (∀ b, x ∈ relResid (q b)
        (relRTC (r ∪ g) ∩ ({p | p.1 ∈ S → p.2 ∈ S} ∩ t b))) ∧ x.2 ∈ S} ≤
      Comp.wp (Comp.spec fun b => (rgt r' g' (t b) : C)) fun b => rgpFamily.spec s r g (q b) :=
  rgpFamily.le_wp_spec_phase fun b =>
    (seq_mono_right _ (rgt_le_rgp _ _ _)).trans (test_seq_rgp_le_phase hS hr hg (t b))

end RGFamily

end RGAlgebra
