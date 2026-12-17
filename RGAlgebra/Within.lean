import RGAlgebra.Partial

/-!
# Runs staying in a set of states

Facts of one command algebra about relations on its states: the preimage of a relation along a
map of states (`relPre`), the runs staying in a set of states (`within`), and runs that may
abort after an environment step, `iter (atom g r ⊔ ε b ⨾ ⊤)`, which synchronise with
rely-guarantee specifications step by step (`rgSpec_conj_iter_abort_le`,
`iter_abort_le_rgSpec_conj_iter`). Nothing here relates command algebras over different state
types: that is the presheaf layer (`RGAlgebra.Presheaf`).
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

/-- The preimage of a relation on `τ` along `h : σ → ρ`. -/
def relPre {σ ρ : Type} (h : σ → ρ) (r : Set (ρ × ρ)) : Set (σ × σ) := {x | (h x.1, h x.2) ∈ r}

@[simp] theorem mem_relPre {σ ρ : Type} {h : σ → ρ} {r : Set (ρ × ρ)} {x : σ × σ} :
    x ∈ relPre h r ↔ (h x.1, h x.2) ∈ r := Iff.rfl

theorem relPre_compl {σ ρ : Type} (h : σ → ρ) (r : Set (ρ × ρ)) :
    relPre h rᶜ = (relPre h r)ᶜ := rfl

instance {σ ρ : Type} (h : σ → ρ) (r : Set (ρ × ρ)) [SetRel.IsRefl r] :
    SetRel.IsRefl (relPre h r) := ⟨fun x => (‹SetRel.IsRefl r›).1 (h x)⟩

instance {σ ρ : Type} (h : σ → ρ) (r : Set (ρ × ρ)) [SetRel.IsTrans r] :
    SetRel.IsTrans (relPre h r) :=
  ⟨fun _ _ _ h₁ h₂ => (‹SetRel.IsTrans r›).1 _ _ _ h₁ h₂⟩

@[simp] theorem relPre_univ {σ ρ : Type} (h : σ → ρ) :
    relPre h (Set.univ : Set (ρ × ρ)) = Set.univ :=
  rfl

/-! ### Runs staying in a set of states -/

section Within

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- The steps between states of `R`. -/
def relOn (R : Set α) : Set (α × α) := {x | x.1 ∈ R ∧ x.2 ∈ R}

/-- Runs staying in `R`: from a state of `R`, any steps, program or environment, each between
states of `R`. It never aborts. -/
def within (R : Set α) : C := τ R ⨾ iter (atom (relOn R) (relOn R))

theorem within_le_iter (R : Set α) : (within R : C) ≤ iter (atom (relOn R) (relOn R)) :=
  (seq_mono_left (test_le_nil R) _).trans (nil_seq _).le

/-- Runs staying in `R` start and end in it. -/
theorem within_le_pspec (R : Set α) : (within R : C) ≤ pspec (relOn R) := by
  have hc : (within R : C) ≤ chaos := (within_le_iter R).trans (by
    rw [chaos_eq_iter]
    exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _)))
  have hI : HTriple R (iter (atom (relOn R) (relOn R)) : C) R :=
    HTriple.iter (htriple_atom fun x hx _ => by rcases hx with hx | hx <;> exact hx.2)
  refine le_relSpec hc fun s => ?_
  by_cases hs : s ∈ R
  · have himg : relImage (relOn R) s = R := by
      ext t
      simp [relImage, relOn, hs]
    rw [himg]
    exact ((HTriple.test {s} R).conseq le_rfl inf_le_right).seq hI
  · have himg : relImage (relOn R) s = ∅ := by
      ext t
      simp [relImage, relOn, hs]
    rw [himg]
    have h0 : ({s} : Set α) ⊓ R ≤ ∅ := fun t ⟨ht, htR⟩ => hs (ht ▸ htR)
    exact ((HTriple.test {s} R).conseq le_rfl h0).seq
      (HTriple.iter (htriple_atom fun _ _ h => h))

/-- Runs staying in `R` end in it. -/
theorem within_seq_test (R : Set α) : (within R : C) ⨾ τ R = within R := by
  have hI : HTriple R (iter (atom (relOn R) (relOn R)) : C) R :=
    HTriple.iter (htriple_atom fun x hx _ => by rcases hx with hx | hx <;> exact hx.2)
  refine le_antisymm ((seq_mono_right _ (test_le_nil R)).trans (seq_nil _).le) ?_
  unfold within
  calc (τ R ⨾ iter (atom (relOn R) (relOn R)) : C)
      = τ R ⨾ (τ R ⨾ iter (atom (relOn R) (relOn R))) := by
        rw [← SeqAlgebra.seq_assoc, test_seq, inf_idem]
    _ ≤ τ R ⨾ (iter (atom (relOn R) (relOn R)) ⨾ τ R) := seq_mono_right _ hI
    _ = (τ R ⨾ iter (atom (relOn R) (relOn R))) ⨾ τ R := (SeqAlgebra.seq_assoc _ _ _).symm

/-- A rely-guarantee specification beside atoms of `D` and `E` only meets its relations on
them. -/
theorem rgSpec_conj_iter_le {r g r' g' D E : Set (α × α)} (hg : g ∩ D ⊆ g') (hr : r' ∩ E ⊆ r) :
    (rgSpec r g : C) ⋒ iter (atom D E) ≤ rgSpec r' g' := by
  refine le_rgSpec ?_
  set S : C := rgSpec r g
  set I : C := iter (atom D E)
  have e₁ : (ε rᶜ : C) = atom ∅ rᶜ := (atom_empty _).symm
  conv_lhs => rw [show S = _ from rgSpec_unfold r g, show I = _ from iter_unfold (atom D E)]
  conv_lhs => rw [e₁]
  simp only [conj_sup_left, conj_sup, sup_le_iff]
  repeat' refine And.intro ?_ ?_
  all_goals first
    | (rw [conj_nil_nil]; exact le_sup_of_le_left le_sup_left)
    | (rw [nil_conj_atom]; exact bot_le)
    | (rw [conj_comm, nil_conj_atom]; exact bot_le)
    | (rw [atom_conj_sync, atom_conj_atom]
       first
         | exact atom_seq_le hg _
         | (refine env_seq_le (Set.empty_inter _).subset ?_ _ _
            rintro e ⟨he, heE⟩ her
            exact he (hr ⟨her, heE⟩)))

theorem conj_conj_distrib (a b w : C) : (a ⋒ b) ⋒ w = (a ⋒ w) ⋒ (b ⋒ w) := by
  conv_lhs => rw [← conj_idem w]
  rw [conj_assoc, ← conj_assoc b w w, conj_comm (b ⋒ w) w, ← conj_assoc]

/-- A rely-guarantee specification beside runs staying in `G` only meets its relations between
states of `G`. -/
theorem rgt_conj_within_le {r g q r' g' q' : Set (α × α)} {G : Set α}
    (hr : r' ∩ relOn G ⊆ r) (hg : g ∩ relOn G ⊆ g') (hq : q ∩ relOn G ⊆ q') :
    (rgt r g q : C) ⋒ within G ≤ rgt r' g' q' := by
  have hW := within_le_iter (C := C) G
  have hguar : (guar g : C) ⋒ within G ≤ guar g' :=
    (conj_mono_right _ hW).trans (rgSpec_conj_iter_le hg (Set.subset_univ _))
  have hrely : (rely r : C) ⋒ within G ≤ rely r' :=
    (conj_mono_right _ hW).trans (rgSpec_conj_iter_le (Set.subset_univ _) hr)
  have hpspec : (pspec q : C) ⋒ within G ≤ pspec q' :=
    (conj_mono_right _ (within_le_pspec G)).trans
      ((conj_pspec_pspec _ _).le.trans (pspec_mono hq))
  have htspec : (tspec q : C) ⋒ within G ≤ tspec q' := by
    rw [tspec, tspec, conj_assoc, conj_comm terminate, ← conj_assoc]
    exact conj_mono hpspec le_rfl
  rw [rgt, rgt, conj_conj_distrib (guar g ⋒ rely r) (tspec q),
    conj_conj_distrib (guar g) (rely r)]
  exact conj_mono (conj_mono hguar hrely) htspec

end Within

/-- Along the inclusion of a subset, staying in it pulls back to every step. -/
theorem relPre_val_relOn {σ : Type} (R : Set σ) :
    relPre (Subtype.val : R → σ) (relOn R) = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨x.1.2, x.2.2⟩


/-! ### Runs that may abort after an environment step -/

section AbortIter

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Iterating `a` or `e` after which anything may happen is iterating `a`, then possibly `e`
and the abort. -/
theorem iter_sup_seq_abort_le (a e : C) : iter (a ⊔ e ⨾ ⊤) ≤ iter a ⨾ (nil ⊔ e ⨾ ⊤) := by
  refine iter_induct ?_
  conv_lhs => rw [iter_unfold]
  rw [seq_sup_left, SeqAlgebra.seq_assoc e ⊤, abort_seq]
  exact sup_le (le_sup_of_le_left le_sup_left)
    (sup_le le_sup_right (le_sup_of_le_left le_sup_right))

/-- Iterating `a` or an environment step of `b` after which anything may happen is iterating
`a`, then possibly such a step. -/
theorem iter_sup_abort_le (a : C) (b : Set (α × α)) :
    iter (a ⊔ ε b ⨾ ⊤) ≤ iter a ⨾ (nil ⊔ ε b ⨾ ⊤) :=
  iter_sup_seq_abort_le a (ε b)

/-- To bound such an iteration: bound the iteration of `a`, and the aborting step, by something
closed under `a` in front. -/
theorem iter_sup_abort_le_of {a L : C} {b : Set (α × α)} (hL : a ⨾ L ≤ L) (hi : iter a ≤ L)
    (hb : ε b ⨾ ⊤ ≤ L) : iter (a ⊔ ε b ⨾ ⊤) ≤ L := by
  refine (iter_sup_abort_le a b).trans ?_
  rw [seq_sup_right, seq_nil, iter_isolate]
  exact sup_le hi (sup_le (fiter_induct (sup_le hb hL)) ((infiter_le_iter a).trans hi))

theorem iter_sup_abort_mono {g r b g' r' b' : Set (α × α)} (hg : g ⊆ g') (hr : r ⊆ r')
    (hb : b ⊆ b') : (iter (atom g r ⊔ ε b ⨾ ⊤) : C) ≤ iter (atom g' r' ⊔ ε b' ⨾ ⊤) :=
  iter_mono (sup_le_sup (atom_mono hg hr) (seq_mono_left (env_mono hb) _))

/-- Without aborting steps, it is the plain iteration. -/
theorem iter_sup_abort_empty (g r : Set (α × α)) :
    (iter (atom g r ⊔ ε ∅ ⨾ ⊤) : C) = iter (atom g r) := by
  rw [env_empty, magic_seq, sup_bot_eq]

/-- Its steps synchronise with a rely-guarantee specification's: an environment step that
leaves the rely, or one of `B`, aborts. -/
theorem rgSpec_conj_iter_abort_le {r g D E B g' r' b' : Set (α × α)} (hg : g ∩ D ⊆ g')
    (hr : r ∩ E ⊆ r' ∪ b') (hE : rᶜ ∩ E ⊆ b') (hB : B ⊆ b') :
    (rgSpec r g : C) ⋒ iter (atom D E ⊔ ε B ⨾ ⊤) ≤ iter (atom g' r' ⊔ ε b' ⨾ ⊤) := by
  set S : C := rgSpec r g
  set I : C := iter (atom D E ⊔ ε B ⨾ ⊤)
  set x : C := S ⋒ I
  refine le_iter ?_
  have hrhs : (atom g' r' ⊔ ε b' ⨾ ⊤ : C) ⨾ x = atom g' r' ⨾ x ⊔ ε b' ⨾ ⊤ := by
    rw [seq_sup_left, SeqAlgebra.seq_assoc, abort_seq]
  rw [hrhs]
  have key : ∀ G R : Set (α × α), G ⊆ g' → R ⊆ r' ∪ b' →
      atom G R ⨾ x ≤ nil ⊔ (atom g' r' ⨾ x ⊔ ε b' ⨾ ⊤) := by
    intro G R hG hR
    have hR' : (ε R : C) ≤ ε r' ⊔ ε b' := by rw [← env_union]; exact env_mono hR
    calc atom G R ⨾ x ≤ (atom g' r' ⊔ ε b') ⨾ x := by
          refine seq_mono_left ?_ _
          unfold atom
          exact sup_le (le_sup_of_le_left (le_sup_of_le_left (step_mono hG)))
            (hR'.trans (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
      _ ≤ nil ⊔ (atom g' r' ⨾ x ⊔ ε b' ⨾ ⊤) := by
          rw [seq_sup_left]
          exact le_sup_of_le_right (sup_le_sup le_rfl (seq_mono_right _ le_top))
  have keyab : ∀ G R : Set (α × α), G ⊆ ∅ → R ⊆ b' → ∀ y : C,
      atom G R ⨾ y ≤ nil ⊔ (atom g' r' ⨾ x ⊔ ε b' ⨾ ⊤) := by
    intro G R hG hR y
    refine (seq_mono_left (atom_mono hG subset_rfl) y).trans ?_
    rw [atom_empty]
    exact le_sup_of_le_right (le_sup_of_le_right (seq_mono (env_mono hR) le_top))
  have hI : I = nil ⊔ atom D E ⨾ I ⊔ atom ∅ B ⨾ ⊤ := by
    conv_lhs => rw [show I = iter _ from rfl, iter_unfold]
    rw [seq_sup_left, SeqAlgebra.seq_assoc, abort_seq, atom_empty, sup_assoc]
  have e₁ : (ε rᶜ : C) = atom ∅ rᶜ := (atom_empty _).symm
  change S ⋒ I ≤ _
  conv_lhs => rw [show S = _ from rgSpec_unfold r g, hI]
  conv_lhs => rw [e₁]
  simp only [conj_sup_left, conj_sup, sup_le_iff]
  repeat' refine And.intro ?_ ?_
  all_goals first
    | (rw [conj_nil_nil]; exact le_sup_left)
    | (rw [nil_conj_atom]; exact bot_le)
    | (rw [conj_comm, nil_conj_atom]; exact bot_le)
    | (rw [atom_conj_sync, atom_conj_atom]
       first
         | exact key _ _ hg hr
         | exact keyab _ _ Set.inter_subset_right (Set.inter_subset_right.trans hB) _
         | exact keyab _ _ Set.inter_subset_left hE _
         | exact keyab _ _ Set.inter_subset_left (Set.inter_subset_right.trans hB) _)

/-- A rely-guarantee specification absorbs aborting after environment steps that leave its
rely. -/
theorem rgSpec_conj_iter_abort_le_rgSpec {r g D E B r' g' : Set (α × α)} (hg : g ∩ D ⊆ g')
    (hr : r' ∩ E ⊆ r) (hB : B ⊆ r'ᶜ) :
    (rgSpec r g : C) ⋒ iter (atom D E ⊔ ε B ⨾ ⊤) ≤ rgSpec r' g' := by
  refine le_rgSpec ?_
  set S : C := rgSpec r g
  set I : C := iter (atom D E ⊔ ε B ⨾ ⊤)
  have hI : I = nil ⊔ atom D E ⨾ I ⊔ atom ∅ B ⨾ ⊤ := by
    conv_lhs => rw [show I = iter _ from rfl, iter_unfold]
    rw [seq_sup_left, SeqAlgebra.seq_assoc, abort_seq, atom_empty, sup_assoc]
  have e₁ : (ε rᶜ : C) = atom ∅ rᶜ := (atom_empty _).symm
  conv_lhs => rw [show S = _ from rgSpec_unfold r g, hI]
  conv_lhs => rw [e₁]
  simp only [conj_sup_left, conj_sup, sup_le_iff]
  repeat' refine And.intro ?_ ?_
  all_goals first
    | (rw [conj_nil_nil]; exact le_sup_of_le_left le_sup_left)
    | (rw [nil_conj_atom]; exact bot_le)
    | (rw [conj_comm, nil_conj_atom]; exact bot_le)
    | (rw [atom_conj_sync, atom_conj_atom]
       first
         | exact atom_seq_le hg _
         | exact env_seq_le Set.inter_subset_right (Set.inter_subset_right.trans hB) _ _
         | exact env_seq_le Set.inter_subset_left (Set.inter_subset_right.trans hB) _ _
         | (refine env_seq_le Set.inter_subset_left ?_ _ _
            rintro e ⟨he, heE⟩ her
            exact he (hr ⟨her, heE⟩)))

/-- Conversely, a rely-guarantee specification beside an iteration of atoms takes their common
steps, and aborts after an environment step of the iteration that leaves the rely. -/
theorem iter_abort_le_rgSpec_conj_iter [InfiniteSync C α] (r g g₂ r₂ : Set (α × α)) :
    (iter (atom (g ∩ g₂) (r ∩ r₂) ⊔ ε (rᶜ ∩ r₂) ⨾ ⊤) : C) ≤
      rgSpec r g ⋒ iter (atom g₂ r₂) := by
  set S : C := rgSpec r g
  set I : C := iter (atom g₂ r₂)
  have hS₁ : atom g r ⨾ S ≤ S :=
    (le_sup_of_le_left le_sup_right : _ ≤ nil ⊔ atom g r ⨾ S ⊔ ε rᶜ ⨾ ⊤).trans
      (rgSpec_unfold r g).ge
  have hS₂ : ε rᶜ ⨾ ⊤ ≤ S :=
    (le_sup_right : _ ≤ nil ⊔ atom g r ⨾ S ⊔ ε rᶜ ⨾ ⊤).trans (rgSpec_unfold r g).ge
  have hI : atom g₂ r₂ ⨾ I ≤ I := le_sup_right.trans (iter_unfold _).ge
  refine iter_sup_abort_le_of ?_ ?_ ?_
  · rw [← atom_conj_atom, ← atom_conj_sync]
    exact conj_mono hS₁ hI
  · rw [← atom_conj_atom, ← iter_atom_conj_iter]
    refine conj_mono ?_ le_rfl
    change iter (atom g r) ≤ rgSpec r g
    rw [rgSpec_eq_iter_abort]
    exact iter_mono le_sup_left
  · calc ε (rᶜ ∩ r₂) ⨾ ⊤ = (atom ∅ rᶜ ⋒ atom g₂ r₂) ⨾ (⊤ ⋒ I) := by
          rw [atom_conj_atom, Set.empty_inter, atom_empty, abort_conj]
      _ = (ε rᶜ ⨾ ⊤) ⋒ (atom g₂ r₂ ⨾ I) := by rw [← atom_conj_sync, atom_empty]
      _ ≤ S ⋒ I := conj_mono hS₂ hI

/-- An iteration that may abort after a step of `B` is the plain iteration beside chaos that
may so abort, when the plain iteration can take the step. -/
theorem iter_abort_le_conj {G E B : Set (α × α)} (hB : B ⊆ E) :
    (iter (atom G E ⊔ ε B ⨾ ⊤) : C) ≤
      iter (atom G E) ⋒ iter (atom Set.univ Set.univ ⊔ ε B ⨾ ⊤) := by
  set I : C := iter (atom G E)
  set A : C := iter (atom Set.univ Set.univ ⊔ ε B ⨾ ⊤)
  have hI : atom G E ⨾ I ≤ I := le_sup_right.trans (iter_unfold _).ge
  have hA : A = nil ⊔ atom Set.univ Set.univ ⨾ A ⊔ ε B ⨾ ⊤ := by
    conv_lhs => rw [show A = iter _ from rfl, iter_unfold]
    rw [seq_sup_left, SeqAlgebra.seq_assoc, abort_seq, sup_assoc]
  have hA₁ : atom Set.univ Set.univ ⨾ A ≤ A := (le_sup_of_le_left le_sup_right).trans hA.ge
  have hA₂ : ε B ⨾ ⊤ ≤ A := le_sup_right.trans hA.ge
  refine iter_sup_abort_le_of ?_ ?_ ?_
  · calc atom G E ⨾ (I ⋒ A) = (atom G E ⋒ atom Set.univ Set.univ) ⨾ (I ⋒ A) := by
          rw [atom_conj_atom, Set.inter_univ, Set.inter_univ]
      _ = (atom G E ⨾ I) ⋒ (atom Set.univ Set.univ ⨾ A) := (atom_conj_sync _ _ _ _ _ _).symm
      _ ≤ I ⋒ A := conj_mono hI hA₁
  · calc iter (atom G E) = I ⋒ chaos := (conj_chaos I).symm
      _ ≤ I ⋒ A := by
          refine conj_mono le_rfl ?_
          rw [chaos_eq_iter]
          exact iter_mono le_sup_left
  · calc ε B ⨾ ⊤ = (atom G E ⋒ atom ∅ B) ⨾ (I ⋒ ⊤) := by
          rw [atom_conj_atom, Set.inter_empty, Set.inter_eq_right.mpr hB, atom_empty, conj_abort]
      _ = (atom G E ⨾ I) ⋒ (ε B ⨾ ⊤) := by rw [← atom_conj_sync, atom_empty]
      _ ≤ I ⋒ A := conj_mono hI hA₂

end AbortIter

/-- A termination specification beside runs staying in `G` only meets its relation between
states of `G`. -/
theorem tspec_conj_within_le {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] {q q' : Set (α' × α')} {G : Set α'} {W : C} (hW : W ≤ within G)
    (hq : q ∩ relOn G ⊆ q') : (tspec q : C) ⋒ W ≤ tspec q' := by
  have hpspec : (pspec q : C) ⋒ W ≤ pspec q' :=
    (conj_mono_right _ (hW.trans (within_le_pspec G))).trans
      ((conj_pspec_pspec _ _).le.trans (pspec_mono hq))
  rw [tspec, tspec, conj_assoc, conj_comm terminate, ← conj_assoc]
  exact conj_mono hpspec le_rfl

/-- A termination specification beside runs staying in `G` and taking steps whose chains are
in `S` only meets its relation between states of `G` related by `S`. -/
theorem tspec_conj_run_le {α' C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α')]
    [SyncSteps C α'] {q q' S : Set (α' × α')} {G : Set α'} {W : C} (hW : W ≤ within G)
    (hS : W ≤ pspec S) (hq : q ∩ relOn G ∩ S ⊆ q') : (tspec q : C) ⋒ W ≤ tspec q' := by
  have hpspec : (pspec q : C) ⋒ W ≤ pspec q' :=
    calc (pspec q : C) ⋒ W = pspec q ⋒ (W ⋒ W) := by rw [conj_idem]
      _ ≤ pspec q ⋒ (pspec (relOn G) ⋒ pspec S) :=
          conj_mono le_rfl (conj_mono (hW.trans (within_le_pspec G)) hS)
      _ ≤ pspec q' := by
          rw [conj_pspec_pspec, conj_pspec_pspec, ← Set.inter_assoc]
          exact pspec_mono hq
  rw [tspec, tspec, conj_assoc, conj_comm terminate, ← conj_assoc]
  exact conj_mono hpspec le_rfl

end RGAlgebra
