import RGAlgebra.Partial

/-!
# Commands across state types

Command algebras indexed by state types, `K σ`, each a rely-guarantee algebra with tests and
steps over `σ`, related along maps of states `h : σ → ρ` that are onto: commands over `τ` are
pulled back to `σ` (`StateMaps.pull`, a map of command algebras), and pushed forward along `h`
as its left adjoint (`StateMaps.push`). Pulling back a step, an environment step or a test is
taking its preimage, and pulling back commutes with weak conjunction, parallel composition and
`skip`; pushing
forward satisfies Frobenius, `push (c ⋒ pull d) = push c ⋒ d`. The `Obs` model is the instance:
pulling and pushing along state relabellings (`Obs.IndexedObs.pullHom`, `Obs.Cmd.push`).

From these, pulling back the specifications is pulling back their relations: rely-guarantee
specifications (`pull_rgSpec`), relational specifications (`pull_relSpec`), and so `rgt`
(`pull_rgt`). This is what data refinement uses (`RGAlgebra.DataRef`, `RGAlgebra.DataReif`).

Hiding a local state commutes with `⨾` when what follows lifts one step at a time from where the
lift of what came before ends: the junction law, for iterated steps (`push_seq_iter_le`), one
step (`push_seq_atom_le`), and iterated steps that may abort after an environment step
(`push_seq_iter_abort_le`). Runs that may so abort are iterations `iter (atom g r ⊔ ε b ⨾ ⊤)`,
and synchronise with rely-guarantee specifications step by step
(`rgSpec_conj_iter_abort_le`, `iter_abort_le_rgSpec_conj_iter`).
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

/-! ### Runs that may abort after an environment step -/

section AbortIter

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Iterating `a` or an environment step of `b` after which anything may happen is iterating
`a`, then possibly such a step. -/
theorem iter_sup_abort_le (a : C) (b : Set (α × α)) :
    iter (a ⊔ ε b ⨾ ⊤) ≤ iter a ⨾ (nil ⊔ ε b ⨾ ⊤) := by
  refine iter_induct ?_
  conv_lhs => rw [iter_unfold]
  rw [seq_sup_left, SeqAlgebra.seq_assoc (ε b) ⊤, abort_seq]
  exact sup_le (le_sup_of_le_left le_sup_left)
    (sup_le le_sup_right (le_sup_of_le_left le_sup_right))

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

/-- Command algebras over every state type, related along onto maps of states. -/
class StateMaps (K : Type → Type u) [∀ σ, RelyGuaranteeAlgebra (K σ)]
    [∀ σ, Tests (K σ) (Set σ)] [∀ σ, SyncSteps (K σ) σ] where
  /-- Pulling commands back along a map of states, as a map of command algebras. -/
  pull {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) : SeqHom (K ρ) (K σ)
  /-- Pushing commands forward along a map of states. -/
  push {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) : K σ → K ρ
  gc {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (c : K σ) (d : K ρ) :
    push h hh c ≤ d ↔ c ≤ pull h hh d
  pull_step {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (r : Set (ρ × ρ)) :
    pull h hh (π r) = π (relPre h r)
  pull_env {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (r : Set (ρ × ρ)) :
    pull h hh (ε r) = ε (relPre h r)
  pull_test {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (p : Set ρ) :
    pull h hh (τ p) = τ (h ⁻¹' p)
  pull_conj {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (c d : K ρ) :
    pull h hh (c ⋒ d) = pull h hh c ⋒ pull h hh d
  pull_skip {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) :
    pull h hh skip = skip
  pull_par {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (c d : K ρ) :
    pull h hh (c ∥ d) = pull h hh c ∥ pull h hh d
  push_conj_pull {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (c : K σ) (d : K ρ) :
    push h hh (c ⋒ pull h hh d) = push h hh c ⋒ d
  /-- Every run lifts into states of `R` over each state of `ρ`: runs staying in `R` push forward
  onto everything. -/
  chaos_le_push_within {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (R : Set σ)
    (hR : ∀ t, ∃ s ∈ R, h s = t) : (chaos : K ρ) ≤ push h hh (within R)
  pull_id {σ : Type} (hh : Function.Surjective (id : σ → σ)) (c : K σ) : pull id hh c = c
  pull_comp {σ ρ ρ' : Type} (f : σ → ρ) (g : ρ → ρ') (hf : Function.Surjective f)
    (hg : Function.Surjective g) (hgf : Function.Surjective (g ∘ f)) (c : K ρ') :
    pull (g ∘ f) hgf c = pull f hf (pull g hg c)
  /-- A test lifts: each state where it holds is the image of one where the lifted test does. -/
  test_image_le {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (p : Set σ) :
    (τ (h '' p) : K ρ) ≤ push h hh (τ p)
  /-- An abort lifts: from wherever the lift of `c` ends. -/
  push_seq_top {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (c : K σ) :
    push h hh c ⨾ ⊤ ≤ push h hh (c ⨾ ⊤)
  /-- The junction law: runs of `c` ending in `Q`, continued by steps each of which lifts from
  any state of `Q` to a step into `Q`, lift as a whole, with the lift of the continuation
  starting where that of `c` ends. -/
  push_seq_iter_le {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (Q : Set σ)
    (g r : Set (ρ × ρ)) (g' r' : Set (σ × σ))
    (hg : ∀ s ∈ Q, ∀ t', (h s, t') ∈ g → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (h s, t') ∈ r → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ r') (c : K σ) :
    push h hh (c ⨾ τ Q) ⨾ iter (atom g r) ≤ push h hh (c ⨾ τ Q ⨾ iter (atom g' r'))
  /-- The junction law for one step: a step that lifts from any state of `Q` lifts, from where
  the lift of `c` ends. -/
  push_seq_atom_le {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (Q : Set σ)
    (g r : Set (ρ × ρ)) (g' r' : Set (σ × σ))
    (hg : ∀ s ∈ Q, ∀ t', (h s, t') ∈ g → ∃ t, h t = t' ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (h s, t') ∈ r → ∃ t, h t = t' ∧ (s, t) ∈ r') (c : K σ) :
    push h hh (c ⨾ τ Q) ⨾ atom g r ≤ push h hh (c ⨾ τ Q ⨾ atom g' r')

namespace StateMaps

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K] {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h)

/-- Pulling back preserves meets, as a right adjoint. -/
theorem pull_sInf (S : Set (K ρ)) : pull h hh (sInf S) = ⨅ c ∈ S, pull h hh c :=
  (GaloisConnection.u_sInf (fun c d => gc h hh c d) : _)

theorem pull_top : pull h hh (⊤ : K ρ) = ⊤ :=
  (GaloisConnection.u_top (fun c d => gc h hh c d) : _)

/-- An assertion pulls back to the assertion of the preimage. -/
theorem pull_assert (p : Set ρ) : pull h hh (assert p : K ρ) = assert (h ⁻¹' p) := by
  rw [assert, assert, (pull h hh).map_sup, (pull h hh).map_seq, pull_test, pull_test, pull_top,
    Set.preimage_compl]

theorem pull_iter (c : K ρ) : pull h hh (iter c) = iter (pull h hh c) :=
  (pull h hh).map_iter (pull_sInf h hh) c

theorem pull_atom (g r : Set (ρ × ρ)) :
    pull h hh (atom g r : K ρ) = atom (relPre h g) (relPre h r) := by
  rw [atom, (pull h hh).map_sup, pull_step, pull_env, atom]

theorem pull_rgSpec (r g : Set (ρ × ρ)) :
    pull h hh (rgSpec r g : K ρ) = rgSpec (relPre h r) (relPre h g) := by
  rw [rgSpec_eq_iter_abort, rgSpec_eq_iter_abort, pull_iter, (pull h hh).map_sup, pull_atom,
    (pull h hh).map_seq, pull_env, pull_top, relPre_compl]

theorem pull_guar (g : Set (ρ × ρ)) : pull h hh (guar g : K ρ) = guar (relPre h g) := by
  rw [guar, pull_rgSpec, relPre_univ, guar]

theorem pull_rely (r : Set (ρ × ρ)) : pull h hh (rely r : K ρ) = rely (relPre h r) := by
  rw [rely, pull_rgSpec, relPre_univ, rely]

theorem pull_chaos : pull h hh (chaos : K ρ) = chaos := by
  rw [chaos_eq_iter, chaos_eq_iter, pull_iter, pull_atom, relPre_univ]

/-- Pulling back a relational specification pulls back the relation. -/
theorem pull_relSpec (c : K ρ) (q : Set (ρ × ρ)) :
    pull h hh (relSpec c q) = relSpec (pull h hh c) (relPre h q) := by
  have hB : ∀ s, relImage (relPre h q) s = h ⁻¹' relImage q (h s) := fun _ => rfl
  rw [relSpec, (pull h hh).map_iSup, relSpec]
  simp only [(pull h hh).map_seq, pull_test, hB]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have e : h ⁻¹' {t} = ⨆ s : {s // h s = t}, ({s.1} : Set σ) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.iSup_eq_iUnion, Set.mem_iUnion]
      exact ⟨fun hs => ⟨⟨s, hs⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.2⟩
    rw [e, test_iSup, seq_iSup_left, seq_iSup_left]
    refine iSup_le fun s => le_iSup_of_le s.1 ?_
    rw [s.2]
  · refine iSup_le fun s => le_iSup_of_le (h s) ?_
    refine seq_mono_left (seq_mono_left (test_mono fun u (hu : u = s) => ?_) _) _
    rw [hu]
    rfl

theorem pull_seqPow (c : K ρ) (n : ℕ) : pull h hh (seqPow c n) = seqPow (pull h hh c) n := by
  induction n with
  | zero => exact (pull h hh).map_nil
  | succ n ih => rw [seqPow, (pull h hh).map_seq, ih, seqPow]

theorem pull_fiter (c : K ρ) : pull h hh (fiter c) = fiter (pull h hh c) := by
  rw [fiter_eq_iSup, (pull h hh).map_iSup, fiter_eq_iSup]
  simp only [pull_seqPow]

theorem pull_terminate : pull h hh (terminate : K ρ) = terminate := by
  rw [terminate, (pull h hh).map_seq, pull_fiter, pull_atom, relPre_univ, pull_skip, terminate]

theorem pull_pspec (q : Set (ρ × ρ)) : pull h hh (pspec q : K ρ) = pspec (relPre h q) := by
  rw [pspec, pull_relSpec, pull_chaos, pspec]

theorem pull_tspec (q : Set (ρ × ρ)) : pull h hh (tspec q : K ρ) = tspec (relPre h q) := by
  rw [tspec, pull_conj, pull_pspec, pull_terminate, tspec]

/-- Pulling back a rely-guarantee specification pulls back its relations. -/
theorem pull_rgt (r g q : Set (ρ × ρ)) :
    pull h hh (rgt r g q : K ρ) = rgt (relPre h r) (relPre h g) (relPre h q) := by
  rw [rgt, pull_conj, pull_conj, pull_guar, pull_rely, pull_tspec, rgt]

theorem pull_rgp (r g q : Set (ρ × ρ)) :
    pull h hh (rgp r g q : K ρ) = rgp (relPre h r) (relPre h g) (relPre h q) := by
  rw [rgp, pull_conj, pull_rgSpec, pull_pspec, rgp]

@[gcongr] theorem push_mono {c d : K σ} (hcd : c ≤ d) : push h hh c ≤ push h hh d :=
  (gc h hh c _).mpr (hcd.trans ((gc h hh d _).mp le_rfl))

theorem gc' : GaloisConnection (push h hh : K σ → K ρ) (pull h hh) := fun c d => gc h hh c d

theorem push_id (hid : Function.Surjective (id : σ → σ)) (c : K σ) : push id hid c = c := by
  refine le_antisymm ((gc id hid c c).mpr (pull_id hid c).ge) ?_
  have := (gc id hid c (push id hid c)).mp le_rfl
  rwa [pull_id] at this

theorem push_congr {h₁ h₂ : σ → ρ} (e : h₁ = h₂) (hh₁ : Function.Surjective h₁)
    (hh₂ : Function.Surjective h₂) (c : K σ) : push h₁ hh₁ c = push h₂ hh₂ c := by
  subst e
  rfl

/-- Pushing forward along a composite is pushing forward twice. -/
theorem push_comp {ρ' : Type} (f : σ → ρ) (g : ρ → ρ') (hf : Function.Surjective f)
    (hg : Function.Surjective g) (c : K σ) :
    push (g ∘ f) (hg.comp hf) c = push g hg (push f hf c) := by
  refine le_antisymm ?_ ?_
  · rw [gc, pull_comp f g hf hg]
    exact (gc f hf _ _).mp ((gc g hg _ _).mp le_rfl)
  · rw [gc, gc f hf, ← pull_comp f g hf hg (hg.comp hf)]
    exact (gc _ _ _ _).mp le_rfl

/-- Pushing forward is lax for `⨾`: the two lifts need not meet at the junction. -/
theorem push_seq_le (c d : K σ) : push h hh (c ⨾ d) ≤ push h hh c ⨾ push h hh d := by
  rw [gc, (pull h hh).map_seq]
  exact seq_mono ((gc' h hh).le_u_l c) ((gc' h hh).le_u_l d)

theorem push_nil_le : push h hh (nil : K σ) ≤ nil := by
  rw [gc, (pull h hh).map_nil]

theorem push_atom_le {g r : Set (ρ × ρ)} {g' r' : Set (σ × σ)} (hg : g' ⊆ relPre h g)
    (hr : r' ⊆ relPre h r) : push h hh (atom g' r' : K σ) ≤ atom g r := by
  rw [gc, pull_atom]
  exact atom_mono hg hr

theorem push_iter_le {a : K σ} {b : K ρ} (hab : push h hh a ≤ b) :
    push h hh (iter a) ≤ iter b := by
  refine le_iter ?_
  calc push h hh (iter a) = push h hh (nil ⊔ a ⨾ iter a) := by rw [← iter_unfold]
    _ = push h hh nil ⊔ push h hh (a ⨾ iter a) := (gc' h hh).l_sup
    _ ≤ nil ⊔ b ⨾ push h hh (iter a) :=
        sup_le_sup (push_nil_le h hh) ((push_seq_le h hh _ _).trans (seq_mono_left hab _))

/-- The junction law as an equation (Meinicke, Hayes and Jones's law (27), relative to `Q`):
hiding commutes with `⨾` when the continuation's steps lift one at a time from `Q` into `Q`,
and the hidden steps map into the visible ones. -/
theorem push_seq_iter (Q : Set σ) {g r : Set (ρ × ρ)} {g' r' : Set (σ × σ)}
    (hg : ∀ s ∈ Q, ∀ t', (h s, t') ∈ g → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (h s, t') ∈ r → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ r')
    (hg' : g' ⊆ relPre h g) (hr' : r' ⊆ relPre h r) (c : K σ) :
    push h hh (c ⨾ τ Q ⨾ iter (atom g' r')) = push h hh (c ⨾ τ Q) ⨾ iter (atom g r) :=
  le_antisymm
    ((push_seq_le h hh _ _).trans
      (seq_mono_right _ (push_iter_le h hh (push_atom_le h hh hg' hr'))))
    (push_seq_iter_le h hh Q g r g' r' hg hr c)

/-- The junction law for runs that may abort after an environment step: the steps lift from `Q`
into `Q` as before, and the aborting step lifts from `Q` to anywhere. -/
theorem push_seq_iter_abort_le (Q : Set σ) {g r b : Set (ρ × ρ)} {g' r' b' : Set (σ × σ)}
    (hg : ∀ s ∈ Q, ∀ t', (h s, t') ∈ g → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (h s, t') ∈ r → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ r')
    (hb : ∀ s ∈ Q, ∀ t', (h s, t') ∈ b → ∃ t, h t = t' ∧ (s, t) ∈ b') (c : K σ) :
    push h hh (c ⨾ τ Q) ⨾ iter (atom g r ⊔ ε b ⨾ ⊤) ≤
      push h hh (c ⨾ τ Q ⨾ iter (atom g' r' ⊔ ε b' ⨾ ⊤)) := by
  -- The lifted steps that land in `Q`.
  set gQ : Set (σ × σ) := {x | x ∈ g' ∧ x.2 ∈ Q}
  set rQ : Set (σ × σ) := {x | x ∈ r' ∧ x.2 ∈ Q}
  set D : K σ := c ⨾ τ Q
  set T : K σ := iter (atom g' r' ⊔ ε b' ⨾ ⊤)
  set J : K σ := D ⨾ iter (atom gQ rQ)
  have hQ : ∀ (u : Set (ρ × ρ)) (u' : Set (σ × σ)),
      (∀ s ∈ Q, ∀ t', (h s, t') ∈ u → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ u') →
      ∀ s ∈ Q, ∀ t', (h s, t') ∈ u → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ {x | x ∈ u' ∧ x.2 ∈ Q} :=
    fun _ _ hu s hs t' ht => by
      obtain ⟨t, htQ, e, ht'⟩ := hu s hs t' ht
      exact ⟨t, htQ, e, ht', htQ⟩
  have hlift : push h hh D ⨾ iter (atom g r) ≤ push h hh J :=
    push_seq_iter_le h hh Q g r gQ rQ (hQ g g' hg) (hQ r r' hr) c
  -- The lift of the steps ends in `Q`.
  have hJ : J ≤ J ⨾ τ Q := by
    have ht : HTriple Q (iter (atom gQ rQ) : K σ) Q :=
      HTriple.iter (htriple_atom fun x hx _ => by rcases hx with hx | hx <;> exact hx.2)
    have hD : D = D ⨾ τ Q := by
      change c ⨾ τ Q = c ⨾ τ Q ⨾ τ Q
      rw [SeqAlgebra.seq_assoc, test_seq, inf_idem]
    calc J = D ⨾ τ Q ⨾ iter (atom gQ rQ) := by rw [← hD]
      _ = D ⨾ (τ Q ⨾ iter (atom gQ rQ)) := SeqAlgebra.seq_assoc _ _ _
      _ ≤ D ⨾ (iter (atom gQ rQ) ⨾ τ Q) := seq_mono_right _ ht
      _ = J ⨾ τ Q := (SeqAlgebra.seq_assoc _ _ _).symm
  have hstep : push h hh J ⨾ ε b ≤ push h hh (J ⨾ τ Q ⨾ ε b') := by
    have e := push_seq_atom_le h hh Q ∅ b ∅ b' (fun _ _ _ h => absurd h (Set.notMem_empty _))
      hb J
    rw [atom_empty, atom_empty] at e
    exact (seq_mono_left (push_mono h hh hJ) _).trans e
  have hT₁ : J ≤ D ⨾ T :=
    seq_mono_right _ (iter_mono (le_sup_of_le_left (atom_mono (fun _ hx => hx.1)
      (fun _ hx => hx.1))))
  have hT₂ : J ⨾ τ Q ⨾ ε b' ⨾ ⊤ ≤ D ⨾ T := by
    have hab : (ε b' ⨾ ⊤ : K σ) ≤ T :=
      (le_sup_right : _ ≤ atom g' r' ⊔ ε b' ⨾ ⊤).trans (le_iter_self _)
    calc J ⨾ τ Q ⨾ ε b' ⨾ ⊤ = D ⨾ (iter (atom gQ rQ) ⨾ (τ Q ⨾ (ε b' ⨾ ⊤))) := by
          simp only [J, SeqAlgebra.seq_assoc]
      _ ≤ D ⨾ (T ⨾ T) := by
          refine seq_mono_right _ (seq_mono ?_ ((test_seq_le _ _).trans hab))
          exact iter_mono (le_sup_of_le_left (atom_mono (fun _ hx => hx.1) (fun _ hx => hx.1)))
      _ = D ⨾ T := by rw [iter_seq_iter]
  calc push h hh D ⨾ iter (atom g r ⊔ ε b ⨾ ⊤)
      ≤ push h hh D ⨾ (iter (atom g r) ⨾ (nil ⊔ ε b ⨾ ⊤)) :=
        seq_mono_right _ (iter_sup_abort_le _ _)
    _ = push h hh D ⨾ iter (atom g r) ⊔ push h hh D ⨾ iter (atom g r) ⨾ ε b ⨾ ⊤ := by
        rw [← SeqAlgebra.seq_assoc, seq_sup_right, seq_nil, ← SeqAlgebra.seq_assoc]
    _ ≤ push h hh (D ⨾ T) := by
        refine sup_le (hlift.trans (push_mono h hh hT₁)) ?_
        calc push h hh D ⨾ iter (atom g r) ⨾ ε b ⨾ ⊤ ≤ push h hh J ⨾ ε b ⨾ ⊤ :=
              seq_mono_left (seq_mono_left hlift _) _
          _ ≤ push h hh (J ⨾ τ Q ⨾ ε b') ⨾ ⊤ := seq_mono_left hstep _
          _ ≤ push h hh (J ⨾ τ Q ⨾ ε b' ⨾ ⊤) := push_seq_top h hh _
          _ ≤ push h hh (D ⨾ T) := push_mono h hh hT₂

end StateMaps

/-! ### Data refinement -/

open StateMaps

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K]

/-- An abstract command, lifted across the coupling `R` of concrete states `γ` and abstract
states `α`: pulled up to pairs along the abstract projection, kept in `R` at every state, and
pushed down along the concrete one. A concrete run is in it when some abstract run, coupled to
it at every state, is in the abstract command. -/
def liftSpec {γ α : Type} [Nonempty γ] [Nonempty α] (R : Set (γ × α)) (a : K α) : K γ :=
  push Prod.fst Prod.fst_surjective (pull Prod.snd Prod.snd_surjective a ⋒ within R)

/-- Data refinement of an abstract specification `Q` by a concrete program `mc`, under the
coupling `R`: every run of `mc` has an abstract run of `Q`, coupled to it at every state. -/
def DataRef {γ α β : Type} [Nonempty γ] [Nonempty α] (R : Set (γ × α)) (mc : Comp (K γ) β)
    (Q : β → K α) : Prop :=
  mc ≤ Comp.spec fun b => liftSpec R (Q b)

/-- When the coupling is a function, the abstract rely-guarantee specification lifts to the one
on concrete states with its relations pulled back along it. -/
theorem rgt_le_liftSpec_graph {γ α : Type} [Nonempty γ] [Nonempty α] (f : γ → α)
    (r g q : Set (α × α)) :
    (rgt (relPre f r) (relPre f g) (relPre f q) : K γ) ≤
      liftSpec {p | p.2 = f p.1} (rgt r g q) := by
  set G : Set (γ × α) := {p | p.2 = f p.1}
  set x : K γ := rgt (relPre f r) (relPre f g) (relPre f q)
  set W : K (γ × α) := within G
  have hfst : Function.Surjective (Prod.fst : γ × α → γ) := Prod.fst_surjective
  -- On states of `G`, the concrete relations pulled up are the abstract ones.
  have hagree : ∀ (t : Set (α × α)) (y : (γ × α) × (γ × α)), y ∈ relOn G →
      (y ∈ relPre Prod.fst (relPre f t) ↔ y ∈ relPre Prod.snd t) := by
    rintro t ⟨⟨c₁, a₁⟩, ⟨c₂, a₂⟩⟩ ⟨(h₁ : a₁ = f c₁), (h₂ : a₂ = f c₂)⟩
    simp [h₁, h₂]
  have hle : pull Prod.fst hfst x ⋒ W ≤ pull Prod.snd Prod.snd_surjective (rgt r g q) := by
    rw [pull_rgt, pull_rgt]
    refine rgt_conj_within_le ?_ ?_ ?_ <;>
    · rintro y ⟨hy, hyG⟩
      first | exact (hagree _ y hyG).mpr hy | exact (hagree _ y hyG).mp hy
  calc x = x ⋒ chaos := (conj_chaos x).symm
    _ ≤ x ⋒ push Prod.fst hfst W :=
        conj_mono_right _ (chaos_le_push_within _ hfst G fun t => ⟨(t, f t), rfl, rfl⟩)
    _ = push Prod.fst hfst (W ⋒ pull Prod.fst hfst x) := by rw [push_conj_pull, conj_comm]
    _ ≤ liftSpec G (rgt r g q) := by
        refine push_mono _ hfst ?_
        calc W ⋒ pull Prod.fst hfst x = (pull Prod.fst hfst x ⋒ W) ⋒ W := by
              rw [conj_assoc, conj_idem, conj_comm]
          _ ≤ pull Prod.snd Prod.snd_surjective (rgt r g q) ⋒ W := conj_mono hle le_rfl

/-- With a function as the coupling, data refinement of an abstract rely-guarantee
specification is meeting the concrete one with its relations pulled back: provable by
`rg_vcgen` on the concrete program alone. -/
theorem DataRef.of_graph {γ α β : Type} [Nonempty γ] [Nonempty α] (f : γ → α) {mc : Comp (K γ) β}
    {r g : Set (α × α)} {q : β → Set (α × α)}
    (h : mc ≤ Comp.spec fun b => rgt (relPre f r) (relPre f g) (relPre f (q b))) :
    DataRef {p | p.2 = f p.1} mc fun b => (rgt r g (q b) : K α) :=
  h.trans (Comp.spec_mono fun b => rgt_le_liftSpec_graph f r g (q b))


end RGAlgebra
