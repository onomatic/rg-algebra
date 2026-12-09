import RGAlgebra.RelSpec

/-!
# Stability and trading

Following `General/Relations.thy`, `AbstractAtomicTest/Relies_Guarantees.thy` and
`Programming/TradingRG.thy` of the Isabelle rg-algebra development.

A rely-guarantee specification is an iteration of its atomic steps, aborting once the
environment leaves the rely (`rgSpec_eq_iter`). So a predicate stable under the rely and the
guarantee is an invariant of it (`rgSpec_htriple`), and it ends related to where it started by
any number of rely and guarantee steps (`rgSpec_le_rely_conj_pspec`). That relation may then be
traded in and out of a postcondition under the rely and guarantee (`pspec_trading`,
`tspec_trading`).

With infinite synchronisation, weak conjunction of specifications is exact
(`rgSpec_conj_eq`), so a rely and a guarantee make up the specification
(`rely_conj_guar_eq`), and a stable postcondition can be moved past the guarantee under the
rely (`rely_guar_stable`, Isabelle's Lemma 18).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

/-- `p` is preserved by every step of `r`. -/
def Stable {α : Type*} (p : Set α) (r : Set (α × α)) : Prop := ∀ x ∈ r, x.1 ∈ p → x.2 ∈ p

@[gcongr] theorem Stable.mono {α : Type*} {p : Set α} {r r' : Set (α × α)} (h : Stable p r)
    (hr : r' ⊆ r) : Stable p r' :=
  fun x hx => h x (hr hx)

/-- What `r` reaches from `s` is stable under `r`. -/
theorem stable_relImage_relRTC {α : Type*} (r : Set (α × α)) (s : α) :
    Stable (relImage (relRTC r) s) r :=
  fun _ hx h => Relation.ReflTransGen.tail h hx

set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- A specification iterates its atomic steps, aborting once the environment leaves the
rely. -/
theorem rgSpec_eq_iter (r g : Set (α × α)) :
    (rgSpec r g : C) = iter (atom g r) ⨾ (nil ⊔ ε rᶜ ⨾ ⊤) := by
  have h : rgHom r g = unfoldHom (atom g r : C) (nil ⊔ ε rᶜ ⨾ ⊤) :=
    OrderHom.ext _ _ (funext fun _ => sup_right_comm _ _ _)
  rw [iter_seq_eq_gfp, rgSpec, h]

/-- An environment step of any kind, then the specification, meets the specification. -/
theorem env_seq_rgSpec_le (e r g : Set (α × α)) : (ε e : C) ⨾ rgSpec r g ≤ rgSpec r g := by
  have he : (ε e : C) ≤ ε r ⊔ ε rᶜ := by
    rw [← env_union, Set.union_compl_self]
    exact env_mono (Set.subset_univ e)
  refine (seq_mono_left he _).trans ?_
  rw [seq_sup_left]
  conv_rhs => rw [rgSpec_unfold]
  exact sup_le (le_sup_of_le_left (le_sup_of_le_right (seq_mono_left
      (le_sup_right : (ε r : C) ≤ atom g r) _)))
    (le_sup_of_le_right (seq_mono_right _ le_top))

/-! ### Invariants -/

theorem htriple_atom {p : Set α} {r g : Set (α × α)} (h : Stable p (r ∪ g)) :
    HTriple p (atom g r : C) p :=
  (htriple_step fun x hx hp => h x (Or.inr hx) hp).sup
    (htriple_env fun x hx hp => h x (Or.inl hx) hp)

/-- Nothing is promised once a command has aborted. -/
theorem htriple_seq_top (c : C) (p q : Set α) : HTriple p (c ⨾ ⊤) q := by
  unfold HTriple
  rw [SeqAlgebra.seq_assoc c ⊤, abort_seq]
  exact test_seq_le p _

/-- A predicate stable under the rely and the guarantee is an invariant of the
specification. -/
theorem rgSpec_htriple {p : Set α} {r g : Set (α × α)} (h : Stable p (r ∪ g)) :
    HTriple p (rgSpec r g : C) p := by
  rw [rgSpec_eq_iter]
  exact (HTriple.iter (htriple_atom h)).seq ((HTriple.nil p).sup (htriple_seq_top _ p p))

/-- A specification ends related to where it started by rely and guarantee steps. -/
theorem rgSpec_le_rely_conj_pspec (r g : Set (α × α)) :
    (rgSpec r g : C) ≤ rely r ⋒ pspec (relRTC (r ∪ g)) := by
  rw [pspec, conj_relSpec, conj_comm, chaos_conj]
  refine le_relSpec (rgSpec_mono subset_rfl (Set.subset_univ g)) fun s => ?_
  exact (rgSpec_htriple (stable_relImage_relRTC (r ∪ g) s)).conseq
    (Set.singleton_subset_iff.mpr Relation.ReflTransGen.refl) le_rfl

/-! ### Trading -/

theorem rely_conj_guar_le_pspec (r g : Set (α × α)) :
    (rely r : C) ⋒ guar g ≤ rely r ⋒ guar g ⋒ pspec (relRTC (r ∪ g)) := by
  have h := (rely_conj_guar (C := C) r g).trans (rgSpec_le_rely_conj_pspec r g)
  calc (rely r : C) ⋒ guar g = (rely r ⋒ guar g) ⋒ (rely r ⋒ guar g) := (conj_idem _).symm
    _ ≤ (rely r ⋒ guar g) ⋒ (rely r ⋒ pspec (relRTC (r ∪ g))) := conj_mono_right _ h
    _ = rely r ⋒ guar g ⋒ pspec (relRTC (r ∪ g)) := by
        rw [conj_assoc (rely r) (guar g), ← conj_assoc (guar g) (rely r), conj_comm (guar g),
          conj_assoc (rely r) (guar g), ← conj_assoc (rely r) (rely r), conj_idem,
          ← conj_assoc]

/-- Under a rely and a guarantee, a postcondition may assume it is reached by rely and
guarantee steps. -/
theorem pspec_trading (r g q : Set (α × α)) :
    (rely r : C) ⋒ guar g ⋒ pspec (relRTC (r ∪ g) ∩ q) = rely r ⋒ guar g ⋒ pspec q := by
  refine le_antisymm (conj_mono_right _ (pspec_mono Set.inter_subset_right)) ?_
  calc (rely r : C) ⋒ guar g ⋒ pspec q
      ≤ rely r ⋒ guar g ⋒ pspec (relRTC (r ∪ g)) ⋒ pspec q :=
        conj_mono (rely_conj_guar_le_pspec r g) le_rfl
    _ = rely r ⋒ guar g ⋒ pspec (relRTC (r ∪ g) ∩ q) := by
        rw [conj_assoc (rely r ⋒ guar g), conj_pspec_pspec]

theorem tspec_trading (r g q : Set (α × α)) :
    (rely r : C) ⋒ guar g ⋒ tspec (relRTC (r ∪ g) ∩ q) = rely r ⋒ guar g ⋒ tspec q := by
  rw [tspec, tspec, ← conj_assoc, ← conj_assoc, pspec_trading]

/-! ### Exact weak conjunction of specifications -/

section InfiniteSync

variable [InfiniteSync C α]

/-- Weak conjunction of specifications is exact: both take every step, their guarantees
intersect, and leaving either rely aborts. -/
theorem rgSpec_conj_eq (r₁ g₁ r₂ g₂ : Set (α × α)) :
    (rgSpec r₁ g₁ : C) ⋒ rgSpec r₂ g₂ = rgSpec (r₁ ∩ r₂) (g₁ ∩ g₂) := by
  refine le_antisymm (rgSpec_conj r₁ g₁ r₂ g₂) ?_
  have hS : ∀ r g : Set (α × α), iter (atom g r : C) ≤ rgSpec r g := fun r g => by
    rw [rgSpec_eq_iter]
    exact (seq_nil _).symm.le.trans (seq_mono_right _ le_sup_left)
  have hstep : ∀ r g : Set (α × α), (atom g r : C) ⨾ rgSpec r g ≤ rgSpec r g := fun r g => by
    conv_rhs => rw [rgSpec_unfold]
    exact le_sup_of_le_left le_sup_right
  have habort : ∀ (e : Set (α × α)) (S₂ : C), (ε e : C) ⨾ ⊤ = (ε e ⨾ ⊤) ⋒ (ε e ⨾ S₂) :=
    fun e S₂ => by
      rw [← atom_empty, atom_conj_sync, conj_idem, abort_conj]
  rw [rgSpec_eq_iter, ← atom_conj_atom, iter_isolate]
  refine sup_le (fiter_induct (sup_le (sup_le ?_ ?_) ?_)) ?_
  · exact conj_nil_nil.symm.le.trans (conj_mono (nil_le_rgSpec _ _) (nil_le_rgSpec _ _))
  · rw [Set.compl_inter, env_union, seq_sup_left]
    refine sup_le ?_ ?_
    · rw [habort r₁ᶜ (rgSpec r₂ g₂)]
      refine conj_mono ?_ (env_seq_rgSpec_le _ _ _)
      conv_rhs => rw [rgSpec_unfold]
      exact le_sup_right
    · rw [habort r₂ᶜ (rgSpec r₁ g₁), conj_comm]
      refine conj_mono (env_seq_rgSpec_le _ _ _) ?_
      conv_rhs => rw [rgSpec_unfold]
      exact le_sup_right
  · rw [← atom_conj_sync]
    exact conj_mono (hstep r₁ g₁) (hstep r₂ g₂)
  · exact (InfiniteSync.infiter_conj g₁ r₁ g₂ r₂).trans
      (conj_mono ((infiter_le_iter _).trans (hS r₁ g₁)) ((infiter_le_iter _).trans (hS r₂ g₂)))

/-- A rely and a guarantee make up the specification. -/
theorem rely_conj_guar_eq (r g : Set (α × α)) : (rely r : C) ⋒ guar g = rgSpec r g := by
  rw [rely, guar, rgSpec_conj_eq, Set.inter_univ, Set.univ_inter]

/-- A postcondition stable under the rely and the guarantee may be moved past the guarantee
(Isabelle's `rely_guar_stable`, Lemma 18). -/
theorem rely_guar_stable {p : Set α} {r g : Set (α × α)} (h : Stable p (r ∪ g)) :
    (rely r : C) ⋒ (τ p ⨾ guar g) ≤ rely r ⋒ (guar g ⨾ τ p) := by
  rw [rely, rgSpec_conj_test_seq, conj_seq_test, ← rely, rely_conj_guar_eq]
  exact rgSpec_htriple h

end InfiniteSync

end RGAlgebra
