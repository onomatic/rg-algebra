import RGAlgebra.Trading

/-!
# Parallel introduction

Following `General/Rely_Quotient.thy` and `Programming/IntroPar.thy` of the Isabelle
rg-algebra development.

The rely quotient `relyQuot c i` is the most general `d` with `d ∥ i ≤ c`: what is left of `c`
for a thread whose environment is `i`. When `i` is strict for magic (`i ∥ ⊥ = ⊥`, as for
anything that does not abort), it is right adjoint to `· ∥ i` (`le_relyQuot_iff`). Jones's
parallel introduction is then a law of the algebra (`introduce_par`), and quotients distribute
over the operators.

For specifications, a rely absorbs a guarantee of itself in parallel (`rely_par_guar_le`), so a
specification under a rely splits into two threads, each relying on the other's guarantee
(`pspec_introduce_par`, `tspec_introduce_par`).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

/-! ### The rely quotient -/

section Quotient

variable {C : Type*} [RelyGuaranteeAlgebra C] {c d i j : C}

/-- The rely quotient: the most general `d` with `d ∥ i ≤ c`. -/
def relyQuot (c i : C) : C := sSup {d | d ∥ i ≤ c}

theorem sSup_par (hi : i ∥ ⊥ = ⊥) (S : Set C) : sSup S ∥ i = ⨆ d ∈ S, d ∥ i := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [sSup_empty, par_comm, hi]
    simp
  · rw [par_comm, par_sSup i hS]
    simp_rw [par_comm i]

/-- The rely quotient is right adjoint to `· ∥ i`, for `i` strict for magic. -/
theorem le_relyQuot_iff (hi : i ∥ ⊥ = ⊥) : d ≤ relyQuot c i ↔ d ∥ i ≤ c := by
  refine ⟨fun h => ?_, fun h => le_sSup h⟩
  refine (par_mono h le_rfl).trans ?_
  rw [relyQuot, sSup_par hi]
  exact iSup₂_le fun _ h => h

theorem relyQuot_par_le (hi : i ∥ ⊥ = ⊥) (c : C) : relyQuot c i ∥ i ≤ c :=
  (le_relyQuot_iff hi).mp le_rfl

@[simp] theorem relyQuot_skip (c : C) : relyQuot c skip = c :=
  le_antisymm ((par_skip _).symm.le.trans (relyQuot_par_le (skip_par ⊥) c))
    (le_sSup (show c ∥ skip ≤ c from (par_skip c).le))

@[gcongr] theorem relyQuot_mono (h : c ≤ d) (i : C) : relyQuot c i ≤ relyQuot d i :=
  sSup_le_sSup fun _ hx => le_trans hx h

/-- A larger environment leaves less. -/
@[gcongr]
theorem relyQuot_anti (hj : j ∥ ⊥ = ⊥) (h : i ≤ j) (c : C) : relyQuot c j ≤ relyQuot c i :=
  le_sSup ((par_mono_right _ h).trans (relyQuot_par_le hj c))

theorem par_bot_par (hi : i ∥ ⊥ = ⊥) (hj : j ∥ ⊥ = ⊥) : (i ∥ j) ∥ ⊥ = ⊥ := by
  rw [par_assoc, hj, hi]

/-- Nested quotients are a quotient by the parallel composition. -/
theorem relyQuot_relyQuot (hi : i ∥ ⊥ = ⊥) (hj : j ∥ ⊥ = ⊥) (c : C) :
    relyQuot (relyQuot c j) i = relyQuot c (i ∥ j) := by
  refine le_antisymm ?_ ?_
  · rw [le_relyQuot_iff (par_bot_par hi hj), ← par_assoc]
    exact (par_mono (relyQuot_par_le hi _) le_rfl).trans (relyQuot_par_le hj c)
  · rw [le_relyQuot_iff hi, le_relyQuot_iff hj, par_assoc]
    exact relyQuot_par_le (par_bot_par hi hj) c

/-- Parallel introduction (Jones): each thread meets its part of the conjunction, relying on
the other's guarantee. -/
theorem introduce_par (hi : i ∥ ⊥ = ⊥) (hj : j ∥ ⊥ = ⊥) (c d : C) :
    (j ⋒ relyQuot c i) ∥ (i ⋒ relyQuot d j) ≤ c ⋒ d :=
  calc (j ⋒ relyQuot c i) ∥ (i ⋒ relyQuot d j) = (relyQuot c i ⋒ j) ∥ (i ⋒ relyQuot d j) := by
        rw [conj_comm j]
    _ ≤ (relyQuot c i ∥ i) ⋒ (j ∥ relyQuot d j) := par_conj_exchange _ _ _ _
    _ ≤ c ⋒ d := conj_mono (relyQuot_par_le hi c)
        ((par_comm _ _).le.trans (relyQuot_par_le hj d))

theorem relyQuot_conj_le (hi : i ∥ ⊥ = ⊥) (c d : C) :
    relyQuot c i ⋒ relyQuot d i ≤ relyQuot (c ⋒ d) i := by
  rw [le_relyQuot_iff hi]
  calc (relyQuot c i ⋒ relyQuot d i) ∥ i = (relyQuot c i ⋒ relyQuot d i) ∥ (i ⋒ i) := by
        rw [conj_idem]
    _ ≤ (relyQuot c i ∥ i) ⋒ (relyQuot d i ∥ i) := par_conj_exchange _ _ _ _
    _ ≤ c ⋒ d := conj_mono (relyQuot_par_le hi c) (relyQuot_par_le hi d)

theorem relyQuot_sup_le (c d i : C) : relyQuot c i ⊔ relyQuot d i ≤ relyQuot (c ⊔ d) i :=
  sup_le (relyQuot_mono le_sup_left i) (relyQuot_mono le_sup_right i)

theorem relyQuot_par_relyQuot_le (hi : i ∥ ⊥ = ⊥) (hj : j ∥ ⊥ = ⊥) (c d : C) :
    relyQuot c i ∥ relyQuot d j ≤ relyQuot (c ∥ d) (i ∥ j) := by
  rw [le_relyQuot_iff (par_bot_par hi hj)]
  calc relyQuot c i ∥ relyQuot d j ∥ (i ∥ j) = (relyQuot c i ∥ i) ∥ (relyQuot d j ∥ j) := by
        rw [par_assoc, ← par_assoc (relyQuot d j), par_comm (relyQuot d j) i, par_assoc i,
          ← par_assoc]
    _ ≤ c ∥ d := par_mono (relyQuot_par_le hi c) (relyQuot_par_le hj d)

/-- Quotients distribute over sequential composition when the environment does. -/
theorem relyQuot_seq_le (hi : i ∥ ⊥ = ⊥) (h : ∀ c d : C, (c ⨾ d) ∥ i ≤ (c ∥ i) ⨾ (d ∥ i))
    (c d : C) : relyQuot c i ⨾ relyQuot d i ≤ relyQuot (c ⨾ d) i := by
  rw [le_relyQuot_iff hi]
  exact (h _ _).trans (seq_mono (relyQuot_par_le hi c) (relyQuot_par_le hi d))

/-- Quotients distribute over iteration when the environment distributes over sequential
composition. -/
theorem relyQuot_iter_le (hi : i ∥ ⊥ = ⊥) (h : ∀ c d : C, (c ⨾ d) ∥ i ≤ (c ∥ i) ⨾ (d ∥ i))
    (c d : C) : iter (relyQuot c i) ⨾ relyQuot d i ≤ relyQuot (iter c ⨾ d) i := by
  rw [le_relyQuot_iff hi]
  refine iter_induct ?_
  conv_lhs => rw [iter_seq_unfold, par_sup_left]
  exact sup_le_sup (relyQuot_par_le hi d) ((h _ _).trans (seq_mono_left (relyQuot_par_le hi c) _))

/-- A non-aborting environment that allows `skip` may be wrapped around a quotient. -/
theorem conj_relyQuot_le (h₁ : i ≤ chaos) (h₂ : skip ≤ i) (hi : i ∥ ⊥ = ⊥) (c : C) :
    i ⋒ relyQuot c i ≤ c :=
  calc i ⋒ relyQuot c i ≤ chaos ⋒ relyQuot c i := conj_mono h₁ le_rfl
    _ = relyQuot c i := chaos_conj _
    _ ≤ relyQuot c skip := relyQuot_anti hi h₂ c
    _ = c := relyQuot_skip c

end Quotient

/-! ### Specifications -/

set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- A rely absorbs a guarantee of itself in parallel. -/
theorem rely_par_guar_le (r : Set (α × α)) : (rely r : C) ∥ guar r ≤ rely r :=
  rgSpec_par subset_rfl (Set.subset_univ r) subset_rfl subset_rfl subset_rfl
    (Set.subset_univ r)

@[gcongr] theorem rely_mono {r r' : Set (α × α)} (h : r ⊆ r') : (rely r' : C) ≤ rely r :=
  rgSpec_mono h subset_rfl

@[gcongr] theorem guar_mono {g g' : Set (α × α)} (h : g ⊆ g') : (guar g : C) ≤ guar g' :=
  rgSpec_mono subset_rfl h

theorem pspec_par_chaos (q : Set (α × α)) : (pspec q : C) ∥ chaos = pspec q := by
  rw [← pspec_univ, par_pspec_pspec, Set.inter_univ]

/-- One thread of a parallel introduction. -/
theorem rely_conj_pspec_par_guar_le (r r₁ q : Set (α × α)) :
    (rely (r ∪ r₁) ⋒ pspec q) ∥ guar (r ∪ r₁) ≤ (rely r : C) ⋒ pspec q :=
  calc ((rely (r ∪ r₁) : C) ⋒ pspec q) ∥ guar (r ∪ r₁)
      = (rely (r ∪ r₁) ⋒ pspec q) ∥ (guar (r ∪ r₁) ⋒ chaos) := by
        rw [conj_comm (guar _), chaos_conj]
    _ ≤ (rely (r ∪ r₁) ∥ guar (r ∪ r₁)) ⋒ (pspec q ∥ chaos) := par_conj_exchange _ _ _ _
    _ ≤ rely r ⋒ pspec q := by
        rw [pspec_par_chaos]
        exact conj_mono ((rely_par_guar_le _).trans (rely_mono Set.subset_union_left)) le_rfl

/-- Parallel introduction for partial correctness: each thread guarantees what the other
relies on. -/
theorem pspec_introduce_par (r r₁ r₂ q₁ q₂ : Set (α × α)) :
    (guar (r ∪ r₂) ⋒ rely (r ∪ r₁) ⋒ pspec q₁) ∥ (guar (r ∪ r₁) ⋒ rely (r ∪ r₂) ⋒ pspec q₂) ≤
      (rely r : C) ⋒ pspec (q₁ ∩ q₂) :=
  calc ((guar (r ∪ r₂) : C) ⋒ rely (r ∪ r₁) ⋒ pspec q₁) ∥
        (guar (r ∪ r₁) ⋒ rely (r ∪ r₂) ⋒ pspec q₂)
      = ((rely (r ∪ r₁) ⋒ pspec q₁) ⋒ guar (r ∪ r₂)) ∥
          (guar (r ∪ r₁) ⋒ (rely (r ∪ r₂) ⋒ pspec q₂)) := by
        rw [conj_assoc (guar (r ∪ r₂)), conj_comm (guar (r ∪ r₂)), conj_assoc (guar (r ∪ r₁))]
    _ ≤ ((rely (r ∪ r₁) ⋒ pspec q₁) ∥ guar (r ∪ r₁)) ⋒
          (guar (r ∪ r₂) ∥ (rely (r ∪ r₂) ⋒ pspec q₂)) := par_conj_exchange _ _ _ _
    _ ≤ (rely r ⋒ pspec q₁) ⋒ (rely r ⋒ pspec q₂) :=
        conj_mono (rely_conj_pspec_par_guar_le r r₁ q₁)
          ((par_comm _ _).le.trans (rely_conj_pspec_par_guar_le r r₂ q₂))
    _ = rely r ⋒ pspec (q₁ ∩ q₂) := by
        rw [← conj_pspec_pspec, conj_assoc, ← conj_assoc (pspec q₁), conj_comm (pspec q₁),
          conj_assoc (rely r), ← conj_assoc (rely r), conj_idem]

/-- Parallel introduction for total correctness: both threads terminating, so does their
composition. -/
theorem tspec_introduce_par (r r₁ r₂ q₁ q₂ : Set (α × α)) :
    (guar (r ∪ r₂) ⋒ rely (r ∪ r₁) ⋒ tspec q₁) ∥ (guar (r ∪ r₁) ⋒ rely (r ∪ r₂) ⋒ tspec q₂) ≤
      (rely r : C) ⋒ tspec (q₁ ∩ q₂) := by
  simp only [tspec, ← conj_assoc]
  calc ((guar (r ∪ r₂) : C) ⋒ rely (r ∪ r₁) ⋒ pspec q₁ ⋒ terminate) ∥
        (guar (r ∪ r₁) ⋒ rely (r ∪ r₂) ⋒ pspec q₂ ⋒ terminate)
      ≤ ((guar (r ∪ r₂) ⋒ rely (r ∪ r₁) ⋒ pspec q₁) ∥
          (guar (r ∪ r₁) ⋒ rely (r ∪ r₂) ⋒ pspec q₂)) ⋒ (terminate ∥ terminate) :=
        par_conj_exchange _ _ _ _
    _ ≤ rely r ⋒ pspec (q₁ ∩ q₂) ⋒ terminate := by
        rw [terminate_par_terminate]
        exact conj_mono (pspec_introduce_par r r₁ r₂ q₁ q₂) le_rfl

/-- A rely distributes into both sides of a parallel composition, with its own guarantee. -/
theorem rely_par_distrib (r : Set (α × α)) (c d : C) :
    (rely r ⋒ guar r ⋒ c) ∥ (rely r ⋒ guar r ⋒ d) ≤ rely r ⋒ (c ∥ d) :=
  calc (rely r ⋒ guar r ⋒ c) ∥ (rely r ⋒ guar r ⋒ d)
      ≤ ((rely r ⋒ guar r) ∥ (rely r ⋒ guar r)) ⋒ (c ∥ d) := par_conj_exchange _ _ _ _
    _ ≤ ((rely r ∥ guar r) ⋒ (guar r ∥ rely r)) ⋒ (c ∥ d) := by
        refine conj_mono ?_ le_rfl
        calc (rely r ⋒ guar r) ∥ (rely r ⋒ guar r)
            = (rely r ⋒ guar r) ∥ (guar r ⋒ rely r) := by rw [conj_comm (rely r) (guar r)]
          _ ≤ (rely r ∥ guar r) ⋒ (guar r ∥ rely r) := par_conj_exchange _ _ _ _
    _ ≤ (rely r ⋒ rely r) ⋒ (c ∥ d) :=
        conj_mono (conj_mono (rely_par_guar_le r)
          ((par_comm _ _).le.trans (rely_par_guar_le r))) le_rfl
    _ = rely r ⋒ (c ∥ d) := by rw [conj_idem]

end RGAlgebra
