import RGAlgebra.Idle
import RGAlgebra.IntroPar
import Mathlib.Data.Finset.Fold
import Mathlib.Order.CompleteLattice.Finset

/-!
# Rely-guarantee specifications with a postcondition

The usual shape of a thread's specification (`rgt r g q`): under rely `r`, guaranteeing `g`,
terminating related by `q`. A sequential program's specification, with nobody else acting and
nothing promised to others, is `atspec q`: `alone ⋒ tspec q`, under the rely `alone` that
nobody else changes the state. Reasoning
about such specifications is reasoning about their
relations: they get weaker as the relation does (`rgt_mono`), compose sequentially by composing
relations (`rgt_seq`), an initial test restricts the domain (`test_seq_rgt`), and a
postcondition may assume it is reached by rely and guarantee steps (`rgt_trading`).
Introducing parallel composition needs each thread to guarantee what the other relies on
(`rgt_introduce_par`); the composition then guarantees either's steps (`rgt_par_rgt_le`). For a
finite family of threads (`parBig`, a fold of `∥` with unit `skip`), each relies on the outer
rely and the others' guarantees (`rgt_introduce_parBig`, `introduce_parBig`), by induction on
the family, adding one thread at a time by the binary rule. Any finite number of copies of a
thread (`parStar`) is the least fixed point of `X ↦ skip ⊔ c ∥ X`; each copy relies on the
outer rely and the copies' guarantee (`rgt_introduce_parStar`).

Below them, `nil` meets a reflexive postcondition (`nil_le_rgt`), idling relates by rely steps
and stuttering (`idle_le_rgt`), and a padded step relates by rely steps, its step, and rely
steps (`pstep_le_rgt`), when the guarantee allows stuttering and the step. When the rely is
reflexive and transitive, its closure is itself, and these simplify (`idle_le_rgt_rely`,
`pstep_le_rgt_rely`, `idle_seq_rgt_le`).

Relations are Mathlib's `SetRel`, composed by `○`. An inclusion of relations given by
set-builder notation is usually closed by `rel_grind`, which unfolds memberships of
compositions, intersections and the given definitions, then calls `grind`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Under rely `r`, guaranteeing `g`, terminating related by `q`: `guar g ⋒ rely r ⋒ ⟦q⟧`. -/
def rgt (r g q : Set (α × α)) : C := guar g ⋒ rely r ⋒ tspec q

theorem rgt_eq (r g q : Set (α × α)) : (rgt r g q : C) = rely r ⋒ guar g ⋒ tspec q := by
  rw [rgt, conj_comm (guar g)]

/-- Running alone: the rely that nobody else changes the state. -/
def alone : C := rely (Set.diagonal α)

/-- Running alone, terminating related by `q`: `alone ⋒ tspec q`, as `tspec q` is
`pspec q ⋒ terminate` (`atspec_eq`). A sequential program's specification, a Hoare triple
relating initial and final states. Stated as `rgt`, with nothing promised to others, so that
`rg_vcgen` reads it as one. -/
def atspec (q : Set (α × α)) : C := rgt (Set.diagonal α) Set.univ q

/-- `atspec q`, with `q`'s state type read off the algebra: `q` is elaborated once the algebra
is known, so `{x | x.2 = x.1 + 1}` needs no type ascription. -/
syntax (name := atspecStx) "atspec " term:max : term

open Lean Elab Term Meta in
@[term_elab atspecStx] def elabAtspec : TermElab := fun stx expected? => do
  let `(atspec $q) := stx | throwUnsupportedSyntax
  tryPostponeIfNoneOrMVar expected?
  let some C := expected? | throwError "`atspec`: the algebra of commands is not known"
  -- The instances fix the state type, as an output parameter.
  let f ← elabTerm (← `(@RGAlgebra.atspec $(← exprToSyntax C) _ _ _ _)) none
  synthesizeSyntheticMVarsNoPostponing
  let .forallE _ qTy _ _ ← whnf (← inferType f)
    | throwError "`atspec`: expected a specification over {C}"
  return mkApp f (← elabTermEnsuringType q (← instantiateMVars qTy))

@[app_unexpander RGAlgebra.atspec] meta def unexpandAtspec : Lean.PrettyPrinter.Unexpander
  | `($_ $q) => `(atspec $q)
  | _ => throw ()

theorem guar_univ : (guar Set.univ : C) = chaos := by
  rw [guar_eq_iter, chaos_eq_iter]

theorem atspec_eq (q : Set (α × α)) : (atspec q : C) = alone ⋒ tspec q := by
  rw [RGAlgebra.atspec, rgt_eq, alone, guar_univ, conj_assoc, chaos_conj]

@[gcongr] theorem rgt_mono {r g a b : Set (α × α)} (h : a ⊆ b) : (rgt r g a : C) ≤ rgt r g b :=
  conj_mono_right _ (tspec_mono h)

/-- A weaker rely and a stronger guarantee refine. -/
@[gcongr] theorem rgt_mono_rg {r r' g g' q : Set (α × α)} (hr : r' ⊆ r) (hg : g ⊆ g') :
    (rgt r g q : C) ≤ rgt r' g' q :=
  conj_mono (conj_mono (rgSpec_mono subset_rfl hg) (rely_mono hr)) le_rfl

theorem rgt_seq (r g a b : Set (α × α)) : (rgt r g a : C) ⨾ rgt r g b ≤ rgt r g (a ○ b) :=
  (conj_seq_le _ _ _ _).trans (conj_mono ((conj_seq_le _ _ _ _).trans
    (conj_mono (rgSpec_seq _ _) (rgSpec_seq _ _))) (tspec_seq _ _))

/-- An initial test restricts the domain. -/
theorem test_seq_rgt (p : Set α) (r g q : Set (α × α)) :
    (τ p : C) ⨾ rgt r g q ≤ rgt r g {x | x ∈ q ∧ x.1 ∈ p} :=
  (test_seq_conj_le _ _ _).trans (conj_mono (test_seq_le _ _) (test_seq_tspec_le _ _))

/-- A postcondition may assume it is reached by rely and guarantee steps. -/
theorem rgt_trading (r g q : Set (α × α)) :
    (rgt r g q : C) = rgt r g (relRTC (r ∪ g) ∩ q) := by
  rw [rgt_eq, rgt_eq, tspec_trading]

theorem nil_le_rgt {r g q : Set (α × α)} (hq : ∀ s, (s, s) ∈ q) : (nil : C) ≤ rgt r g q :=
  le_conj (le_conj (nil_le_rgSpec _ _) (nil_le_rgSpec _ _))
    (le_conj (nil_le_pspec hq) nil_le_terminate)

/-- Idling relates by rely steps and stuttering. -/
theorem idle_le_rgt {r g : Set (α × α)} (hg : Set.diagonal α ⊆ g) :
    (idle : C) ≤ rgt r g (relRTC (r ∪ Set.diagonal α)) := by
  have h := le_conj (le_conj (idle_le_guar.trans (rgSpec_mono subset_rfl hg) : (idle : C) ≤ guar g)
    (idle_le_rely_pspec r)) idle_le_terminate
  rw [rgt, tspec]
  exact h.trans_eq (by ac_rfl)

/-- A padded step relates by rely steps, its step, and rely steps. -/
theorem pstep_le_rgt {r g w : Set (α × α)} (hg : Set.diagonal α ∪ w ⊆ g) :
    (pstep w : C) ≤ rgt r g (relRTC (r ∪ Set.diagonal α) ○ w ○
      relRTC (r ∪ Set.diagonal α)) := by
  have h := le_conj (le_conj ((pstep_le_guar w).trans (rgSpec_mono subset_rfl hg) :
    (pstep w : C) ≤ guar g) (pstep_le_rely_pspec r w)) (pstep_le_terminate w)
  rw [rgt, tspec]
  exact h.trans_eq (by ac_rfl)

/-- Under a reflexive and transitive rely, idling relates by rely steps. -/
theorem idle_le_rgt_rely {r g : Set (α × α)} [SetRel.IsRefl r] [SetRel.IsTrans r]
    (hg : Set.diagonal α ⊆ g) : (idle : C) ≤ rgt r g r := by
  simpa only [relRTC_union_diagonal] using idle_le_rgt (C := C) (r := r) hg

/-- Under a reflexive and transitive rely, a padded step relates by rely steps, its step, and
rely steps. -/
theorem pstep_le_rgt_rely {r g w : Set (α × α)} [SetRel.IsRefl r] [SetRel.IsTrans r]
    (hg : Set.diagonal α ∪ w ⊆ g) : (pstep w : C) ≤ rgt r g (r ○ w ○ r) := by
  simpa only [relRTC_union_diagonal] using pstep_le_rgt (C := C) (r := r) hg

/-- Idling before a postcondition that rely steps preserve. -/
theorem idle_seq_rgt_le {r g q : Set (α × α)} [SetRel.IsRefl r] [SetRel.IsTrans r]
    (hg : Set.diagonal α ⊆ g) (hq : r ○ q ⊆ q) : (idle : C) ⨾ rgt r g q ≤ rgt r g q :=
  (seq_mono_left (idle_le_rgt_rely hg) _).trans ((rgt_seq _ _ _ _).trans (rgt_mono hq))

/-- Parallel introduction: each thread guarantees what the other relies on. -/
theorem rgt_introduce_par [InfiniteSync C α] (r r₁ r₂ q₁ q₂ : Set (α × α)) :
    (rgt (r ∪ r₁) (r ∪ r₂) q₁ : C) ∥ rgt (r ∪ r₂) (r ∪ r₁) q₂ ≤ rely r ⋒ tspec (q₁ ∩ q₂) :=
  tspec_introduce_par r r₁ r₂ q₁ q₂

/-- Parallel composition, carrying the guarantees: each thread relies on what the other
guarantees, and together they guarantee either's steps. -/
theorem rgt_par_rgt_le [InfiniteSync C α] (r g₁ g₂ q₁ q₂ : Set (α × α)) :
    (rgt (r ∪ g₂) g₁ q₁ : C) ∥ rgt (r ∪ g₁) g₂ q₂ ≤ rgt r (g₁ ∪ g₂) (q₁ ∩ q₂) := by
  have hg : ∀ (r' g q : Set (α × α)), (rgt r' g q : C) = guar g ⋒ rgt r' g q := fun r' g q => by
    rw [rgt, conj_assoc, ← conj_assoc (guar g) (guar g), conj_idem]
  calc (rgt (r ∪ g₂) g₁ q₁ : C) ∥ rgt (r ∪ g₁) g₂ q₂
      = (guar g₁ ⋒ rgt (r ∪ g₂) g₁ q₁) ∥ (guar g₂ ⋒ rgt (r ∪ g₁) g₂ q₂) := by rw [← hg, ← hg]
    _ ≤ (guar g₁ ∥ guar g₂) ⋒ (rgt (r ∪ g₂) g₁ q₁ ∥ rgt (r ∪ g₁) g₂ q₂) :=
        par_conj_exchange _ _ _ _
    _ ≤ guar (g₁ ∪ g₂) ⋒ (rely r ⋒ tspec (q₁ ∩ q₂)) := by
        rw [guar_par_guar_union]
        exact conj_mono_right _ ((RGAlgebra.par_mono
          (rgt_mono_rg subset_rfl Set.subset_union_right)
          (rgt_mono_rg subset_rfl Set.subset_union_right)).trans
          (rgt_introduce_par r g₂ g₁ q₁ q₂))
    _ = rgt r (g₁ ∪ g₂) (q₁ ∩ q₂) := by rw [rgt, conj_assoc]

/-! ### Parallel composition of finitely many threads -/

section ParBig

variable {ι : Type*}

/-- Parallel composition of a finite family of threads; `skip` for none. -/
def parBig (s : Finset ι) (c : ι → C) : C := s.fold (· ∥ ·) skip c

@[simp] theorem parBig_empty (c : ι → C) : parBig ∅ c = skip := Finset.fold_empty

theorem parBig_insert [DecidableEq ι] {s : Finset ι} {i : ι} (h : i ∉ s) (c : ι → C) :
    parBig (insert i s) c = c i ∥ parBig s c :=
  Finset.fold_insert h

@[gcongr] theorem parBig_mono {s : Finset ι} {c d : ι → C} (h : ∀ i ∈ s, c i ≤ d i) :
    parBig s c ≤ parBig s d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | insert i s hi ih =>
    rw [parBig_insert hi, parBig_insert hi]
    exact RGAlgebra.par_mono (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem skip_le_rgt (r : Set (α × α)) : (skip : C) ≤ rgt r ∅ Set.univ := by
  rw [rgt, tspec_univ]
  exact le_conj (le_conj (skip_le_rgSpec _ _) (skip_le_rgSpec _ _)) skip_le_terminate

/-- Parallel introduction for finitely many threads: each relies on the outer rely and the
others' guarantees, and together they guarantee all their steps, ending related by all their
postconditions. -/
theorem rgt_introduce_parBig [InfiniteSync C α] [DecidableEq ι] (s : Finset ι)
    (r : Set (α × α)) (g q : ι → Set (α × α)) :
    parBig s (fun i => (rgt (r ∪ ⋃ j ∈ s.erase i, g j) (g i) (q i) : C)) ≤
      rgt r (⋃ i ∈ s, g i) (⋂ i ∈ s, q i) := by
  induction s using Finset.induction_on generalizing r with
  | empty => simpa using skip_le_rgt (C := C) r
  | insert a s ha ih =>
    rw [parBig_insert ha, Finset.set_biUnion_insert, Finset.set_biInter_insert,
      Finset.erase_insert ha]
    -- The others rely on the outer rely and `a`'s guarantee.
    have hrest : parBig s (fun i => (rgt (r ∪ ⋃ j ∈ (insert a s).erase i, g j) (g i) (q i) : C))
        ≤ rgt (r ∪ g a) (⋃ i ∈ s, g i) (⋂ i ∈ s, q i) := by
      refine (parBig_mono fun i hi => rgt_mono_rg ?_ subset_rfl).trans (ih (r ∪ g a))
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hi), Finset.set_biUnion_insert,
        Set.union_assoc]
    exact (RGAlgebra.par_mono le_rfl hrest).trans (rgt_par_rgt_le _ _ _ _ _)

/-- Parallel introduction for finitely many threads, forgetting the joint guarantee (Isabelle's
`spec_introduce_par_big`). -/
theorem introduce_parBig [InfiniteSync C α] [DecidableEq ι] (s : Finset ι)
    (r : Set (α × α)) (g q : ι → Set (α × α)) :
    parBig s (fun i => (rgt (r ∪ ⋃ j ∈ s.erase i, g j) (g i) (q i) : C)) ≤
      rely r ⋒ tspec (⋂ i ∈ s, q i) :=
  (rgt_introduce_parBig s r g q).trans ((conj_assoc _ _ _).le.trans (guar_conj_le _ _))

end ParBig

/-! ### Any finite number of copies -/

section ParStar

/-- Any finite number of copies of `c` in parallel, `skip` for none: the least fixed point of
`X ↦ skip ⊔ c ∥ X` (`parStar_eq_lfp`). Unlike `X = c ∥ X`, whose least fixed point has no
behaviours when `c` cannot abort, the recursion is guarded by `skip`. -/
def parStar (c : C) : C := ⨆ n, parBig (Finset.range n) fun _ => c

theorem parBig_range_succ (c : C) (n : ℕ) :
    parBig (Finset.range (n + 1)) (fun _ => c) = c ∥ parBig (Finset.range n) fun _ => c := by
  rw [Finset.range_add_one, parBig_insert Finset.notMem_range_self]

/-- **No copies, or one beside any number.** -/
theorem parStar_unfold (c : C) : parStar c = skip ⊔ c ∥ parStar c := by
  rw [parStar, par_iSup, ← sup_iSup_nat_succ, Finset.range_zero, parBig_empty]
  simp_rw [parBig_range_succ]

/-- **Induction**: anything closed under no copies and one more copy is above any number. -/
theorem parStar_le {c x : C} (h : skip ⊔ c ∥ x ≤ x) : parStar c ≤ x := by
  refine iSup_le fun n => ?_
  induction n with
  | zero => rw [Finset.range_zero, parBig_empty]; exact le_sup_left.trans h
  | succ n ih => rw [parBig_range_succ]; exact (par_mono_right c ih).trans (le_sup_right.trans h)

/-- The least fixed point of `X ↦ skip ⊔ c ∥ X`. -/
theorem parStar_eq_lfp (c : C) :
    parStar c = OrderHom.lfp ⟨fun x => skip ⊔ c ∥ x, fun _ _ h => sup_le_sup_left
      (par_mono_right c h) _⟩ := by
  set F : C →o C := ⟨fun x => skip ⊔ c ∥ x, fun _ _ h => sup_le_sup_left (par_mono_right c h) _⟩
  exact le_antisymm (parStar_le (OrderHom.map_lfp F).le) (OrderHom.lfp_le F (parStar_unfold c).ge)

@[gcongr] theorem parStar_mono {c d : C} (h : c ≤ d) : parStar c ≤ parStar d :=
  iSup_mono fun _ => parBig_mono fun _ _ => h

/-- **Parallel introduction for any finite number of copies**: each copy relies on the outer
rely and the copies' guarantee. Doing nothing must meet the specification too. -/
theorem rgt_introduce_parStar [InfiniteSync C α] (r g q : Set (α × α))
    (hskip : (skip : C) ≤ rgt r g q) : parStar (rgt (r ∪ g) g q : C) ≤ rgt r g q := by
  refine iSup_le fun n => ?_
  rcases n with _ | n
  · rw [Finset.range_zero, parBig_empty]
    exact hskip
  refine (parBig_mono fun i _ => rgt_mono_rg (Set.union_subset_union_right r
    (Set.iUnion₂_subset fun _ _ => subset_rfl)) subset_rfl).trans
    ((rgt_introduce_parBig _ r (fun _ => g) (fun _ => q)).trans
      ((rgt_mono_rg subset_rfl (Set.iUnion₂_subset fun _ _ => subset_rfl)).trans
        (rgt_mono (Set.biInter_subset_of_mem (Finset.mem_coe.mpr
          (Finset.mem_range.mpr n.succ_pos))))))

end ParStar

end RGAlgebra
