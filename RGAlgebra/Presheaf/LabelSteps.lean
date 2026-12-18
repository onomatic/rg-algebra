import RGAlgebra.Presheaf.Labels
import RGAlgebra.Sync

/-!
# Steps over label types, and the rely-guarantee algebra they give

Each command algebra of a `Labelled` family has tests, and labelled atomic steps: `latom ρ`
takes one step, labelled `l`, in the relation `ρ l` (`LabelledSteps`). Their laws within one
label type are those of weak conjunction with steps, as `SyncSteps` has them, stated for
labelled steps; across label types, relabelling takes a step to the step of the relabelled
label, and leaves tests alone. Two more say that pushing forward commutes with iterating a
step (`iter_push_latom_le`), and what pushing forward along an embedding of labels is: pulling
back along a retraction, among the relabelled runs that do not abort (`push_embed`).

Over the labels of one thread, program steps, environment steps and atoms are labelled steps,
and parallel composition is the span (`Labelled.par`). Every law of the rely-guarantee algebra
for `∥`, and every law of steps with `∥`, then follows (`instRelyGuaranteeAlgebra`,
`instSyncSteps`):

* a step of each thread beside the other's: pull back to the pair, conjoin, push forward
  (`latom_par`);
* synchronisation, since pulling back keeps `⨾` and pushing forward does too;
* `skip ∥ c = c`: the pairs whose left thread only lets its environment act are the right
  thread run alone, an embedding of labels whose merge is the identity.

## Main definitions

* `LabelledSteps` : tests and labelled steps over each label type.
* `Labelled.instRelyGuaranteeAlgebra`, `Labelled.instTests`, `Labelled.instSyncSteps` : the
  commands over the labels of one thread form a rely-guarantee algebra with steps, with `∥`
  the span.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests ConjAlgebra Labelled

/-- Tests and labelled steps over each label type of a `Labelled` family. -/
class LabelledSteps (K : Type → Type u) (σ : outParam Type) [∀ L, ConjAlgebra (K L)]
    [∀ L, SeqTests (K L) (Set σ)] [Labelled K] where
  /-- One step, labelled `l`, in the relation `ρ l`. -/
  latom {L : Type} : (L → Set (σ × σ)) → K L
  latom_iSup {L ι : Type} (ρ : ι → L → Set (σ × σ)) :
    latom (fun l => ⋃ i, ρ i l) = ⨆ i, latom (ρ i)
  test_latom {L : Type} (p : Set σ) (ρ : L → Set (σ × σ)) :
    τ p ⨾ latom ρ = latom fun l => {x | x ∈ ρ l ∧ x.1 ∈ p}
  latom_test {L : Type} (ρ : L → Set (σ × σ)) (q : Set σ) :
    latom (fun l => {x | x ∈ ρ l ∧ x.2 ∈ q}) ⨾ τ q = latom fun l => {x | x ∈ ρ l ∧ x.2 ∈ q}
  test_seq_conj {L : Type} (p : Set σ) (c d : K L) : τ p ⨾ (c ⋒ d) = (τ p ⨾ c) ⋒ (τ p ⨾ d)
  latom_conj {L : Type} (ρ ρ' : L → Set (σ × σ)) :
    latom ρ ⋒ latom ρ' = latom fun l => ρ l ∩ ρ' l
  conj_nil_nil {L : Type} : (nil : K L) ⋒ nil = nil
  conj_nil_latom {L : Type} (ρ : L → Set (σ × σ)) (c : K L) : nil ⋒ (latom ρ ⨾ c) = ⊥
  conj_sync {L : Type} (ρ ρ' : L → Set (σ × σ)) (c d : K L) :
    (latom ρ ⨾ c) ⋒ (latom ρ' ⨾ d) = (latom ρ ⋒ latom ρ') ⨾ (c ⋒ d)
  chaos_eq {L : Type} : (chaos : K L) = iter (latom fun _ => Set.univ)
  /-- Relabelling takes a step to the step of the relabelled label. -/
  pull_latom {L L' : Type} (g : L → L') (ρ : L' → Set (σ × σ)) :
    pull g (latom ρ) = latom (ρ ∘ g)
  push_latom {L L' : Type} (g : L → L') (ρ : L → Set (σ × σ)) :
    push g (latom ρ) = latom fun l' => ⋃ (l) (_ : g l = l'), ρ l
  /-- Relabelling leaves tests alone. -/
  pull_test {L L' : Type} (g : L → L') (p : Set σ) : pull g (τ p : K L') = τ p
  push_test {L L' : Type} (g : L → L') (p : Set σ) : push g (τ p : K L) = τ p
  /-- Any number of relabelled steps is the relabelling of any number of steps. -/
  iter_push_latom_le {L L' : Type} (g : L → L') (ρ : L → Set (σ × σ)) :
    iter (push g (latom ρ)) ≤ push g (iter (latom ρ))
  /-- Pushing forward along an embedding of labels with a retraction is pulling back along the
  retraction, among the relabelled runs that do not abort. -/
  push_embed {L L' : Type} (g : L → L') (r : L' → L) (hr : ∀ l, r (g l) = l) (c : K L) :
    push g c = pull r c ⋒ push g chaos

namespace Labelled

variable {K : Type → Type u} {σ : Type} [∀ L, ConjAlgebra (K L)] [∀ L, SeqTests (K L) (Set σ)]
  [Labelled K] [LabelledSteps K σ]

open LabelledSteps

section Maps

variable {L L' : Type}

theorem push_id (c : K L) : push id c = c :=
  le_antisymm ((gc _ _ _).mpr (by rw [pull_id])) (by
    have := (gc' (K := K) (id : L → L)).le_u_l c
    rwa [pull_id] at this)

theorem push_bot (g : L → L') : push g (⊥ : K L) = ⊥ := (gc' g).l_bot

include σ in
theorem push_nil (g : L → L') : push g (nil : K L) = nil := by
  rw [← test_top, push_test, test_top]

theorem pull_iter (g : L → L') (c : K L') : pull g (iter c) = iter (pull g c) :=
  (pull g).map_iter (fun _ => (gc' g).u_sInf) c

theorem latom_empty : (latom fun _ => (∅ : Set (σ × σ)) : K L) = ⊥ := by
  have h := latom_iSup (K := K) (L := L) (ι := Empty) (fun i => i.elim)
  simp only [Set.iUnion_of_empty, iSup_of_empty] at h
  exact h

theorem latom_sup (ρ ρ' : L → Set (σ × σ)) :
    (latom ρ ⊔ latom ρ' : K L) = latom fun l => ρ l ∪ ρ' l := by
  have h := latom_iSup (K := K) (L := L) (ι := Bool) (fun b => cond b ρ ρ')
  rw [iSup_bool_eq] at h
  refine h.symm.trans (congrArg latom (funext fun l => ?_))
  ext x
  simp [Bool.exists_bool, or_comm]

end Maps

/-! ### Steps of one thread -/

/-- A relation for each label of one thread: `g` for the program's, `r` for the
environment's. -/
def onThread (g r : Set (σ × σ)) : Thread → Set (σ × σ)
  | .prog => g
  | .env => r

/-- An atomic step of one thread: the program's in `g` or the environment's in `r`. -/
abbrev tatom (g r : Set (σ × σ)) : K Thread := latom (onThread g r)

/-- A step of the thread beside a step of the other: the pair takes a step of either thread,
or of their environment, and forgets which. -/
theorem latom_par (ρ ρ' : Thread → Set (σ × σ)) :
    (latom ρ ∥ latom ρ' : K Thread) =
      tatom (ρ .prog ∩ ρ' .env ∪ ρ .env ∩ ρ' .prog) (ρ .env ∩ ρ' .env) := by
  rw [par, pull_latom, pull_latom, latom_conj, push_latom]
  congr 1
  funext t
  ext x
  cases t <;> simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union, onThread,
    exists_prop] <;> constructor
  · rintro ⟨l, hl, h₁, h₂⟩
    cases l <;> simp_all [Thread2.merge, Thread2.fst, Thread2.snd]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨.left, rfl, h₁, h₂⟩
    · exact ⟨.right, rfl, h₁, h₂⟩
  · rintro ⟨l, hl, h₁, h₂⟩
    cases l <;> simp_all [Thread2.merge, Thread2.fst, Thread2.snd]
  · rintro ⟨h₁, h₂⟩
    exact ⟨.env, rfl, h₁, h₂⟩

theorem par_tatom (g₁ r₁ g₂ r₂ : Set (σ × σ)) :
    (tatom g₁ r₁ ∥ tatom g₂ r₂ : K Thread) = tatom (g₁ ∩ r₂ ∪ r₁ ∩ g₂) (r₁ ∩ r₂) :=
  latom_par _ _

theorem tatom_empty : (tatom ∅ ∅ : K Thread) = ⊥ := by
  rw [tatom, show onThread (σ := σ) ∅ ∅ = fun _ => ∅ from funext fun t => by cases t <;> rfl,
    latom_empty]

theorem tatom_sup (g₁ r₁ g₂ r₂ : Set (σ × σ)) :
    (tatom g₁ r₁ ⊔ tatom g₂ r₂ : K Thread) = tatom (g₁ ∪ g₂) (r₁ ∪ r₂) := by
  rw [tatom, tatom, latom_sup]
  congr 1
  funext t
  cases t <;> rfl

theorem tatom_eq_sup (g r : Set (σ × σ)) :
    (tatom g r : K Thread) = tatom g ∅ ⊔ tatom ∅ r := by
  rw [tatom_sup, Set.union_empty, Set.empty_union]

include σ in
theorem par_nil_nil : (nil : K Thread) ∥ nil = nil := by
  rw [par, (pull _).map_nil, (pull _).map_nil, conj_nil_nil, push_nil]

theorem par_nil_latom (ρ : Thread → Set (σ × σ)) (c : K Thread) : nil ∥ (latom ρ ⨾ c) = ⊥ := by
  rw [par, (pull _).map_nil, (pull _).map_seq, pull_latom, conj_nil_latom, push_bot]

/-- Synchronisation: a step of each thread, then the rest of each. -/
theorem par_sync (ρ ρ' : Thread → Set (σ × σ)) (c d : K Thread) :
    (latom ρ ⨾ c) ∥ (latom ρ' ⨾ d) = (latom ρ ∥ latom ρ') ⨾ (c ∥ d) := by
  rw [par, par, par, (pull _).map_seq, (pull _).map_seq, pull_latom, pull_latom, conj_sync,
    push_seq]

/-- A test before a parallel composition is before each thread. -/
theorem test_seq_par (p : Set σ) (c d : K Thread) : τ p ⨾ (c ∥ d) = (τ p ⨾ c) ∥ (τ p ⨾ d) := by
  rw [par, par, ← push_test Thread2.merge p, ← push_seq, push_test, (pull _).map_seq,
    (pull _).map_seq, pull_test, pull_test, test_seq_conj]

/-- Doing nothing but letting the environment act. -/
def skip : K Thread := iter (tatom ∅ Set.univ)

/-- The right thread alone: its steps are the pair's right thread's. -/
def soloR : Thread → Thread2
  | .prog => .right
  | .env => .env

/-- Pushing forward commutes with iterating a step. -/
theorem push_iter_latom {L L' : Type} (g : L → L') (ρ : L → Set (σ × σ)) :
    push g (iter (latom ρ) : K L) = iter (push g (latom ρ)) := by
  refine le_antisymm (le_iter ?_) (iter_push_latom_le g ρ)
  conv_lhs => rw [iter_unfold (latom ρ)]
  rw [(gc' g).l_sup, push_nil, push_seq]

/-- **`skip` is the unit of `∥`.** The pairs whose left thread lets only its environment act
are the right thread run alone, without aborting. -/
theorem skip_par (c : K Thread) : skip ∥ c = c := by
  have hl : (pull Thread2.fst (skip : K Thread)) = push soloR ConjAlgebra.chaos := by
    rw [skip, pull_iter, pull_latom, LabelledSteps.chaos_eq, push_iter_latom, push_latom]
    congr 2
    funext l'
    ext x
    cases l' <;> simp only [Function.comp, onThread, Thread2.fst, Set.mem_iUnion,
      Set.mem_empty_iff_false, Set.mem_univ, exists_prop, and_true] <;> decide
  rw [par, hl, conj_comm, ← push_embed soloR Thread2.snd (by intro l; cases l <;> rfl),
    ← push_comp, push_congr (g := id) (by intro l; cases l <;> rfl), push_id]

/-! ### The rely-guarantee algebra -/

theorem onThread_ext {g r g' r' : Set (σ × σ)} (hg : g = g') (hr : r = r') :
    onThread g r = onThread g' r' := by
  rw [hg, hr]

variable (K) in
/-- **Commands over one thread form a rely-guarantee algebra**, with `∥` the span over two
threads: every law of `∥` is a theorem. -/
@[reducible] noncomputable def rga : RelyGuaranteeAlgebra (K Thread) where
  toSeqAlgebra := inferInstance
  par := par
  conj := ConjAlgebra.conj
  skip := skip
  chaos := ConjAlgebra.chaos
  abort_seq := ConjAlgebra.abort_seq
  abort_par := top_par
  par_assoc := par_assoc
  par_comm := par_comm
  skip_par := skip_par
  par_sSup c _ hS := par_sSup c hS
  conj_assoc := ConjAlgebra.conj_assoc
  conj_comm := ConjAlgebra.conj_comm
  conj_idem := ConjAlgebra.conj_idem
  chaos_conj := ConjAlgebra.chaos_conj
  conj_sSup c _ hS := ConjAlgebra.conj_sSup c hS
  conj_abort := ConjAlgebra.conj_abort
  seq_par_exchange := seq_par_exchange
  seq_conj_exchange := ConjAlgebra.seq_conj_exchange
  par_conj_exchange := par_conj_exchange

attribute [local instance] rga

variable (K) in
/-- Tests, with `∥`. -/
@[reducible] noncomputable def tests : Tests (K Thread) (Set σ) where
  toSeqTests := inferInstance
  test_seq_par := test_seq_par
  test_seq_conj := test_seq_conj

attribute [local instance] tests

theorem tatom_iSup (g r : Set (Set (σ × σ)) → Set (σ × σ)) (S : Set (Set (σ × σ)))
    (hg : g S = ⋃ x ∈ S, x) (hr : r S = ∅) :
    (tatom (g S) (r S) : K Thread) = ⨆ x ∈ S, tatom x ∅ := by
  rw [← iSup_subtype'', tatom, ← latom_iSup]
  congr 1
  funext t
  ext y
  cases t <;> simp [onThread, hg, hr]

theorem tatom_iSup_env (S : Set (Set (σ × σ))) :
    (tatom ∅ (sSup S) : K Thread) = ⨆ x ∈ S, tatom ∅ x := by
  rw [← iSup_subtype'', tatom, ← latom_iSup]
  congr 1
  funext t
  ext y
  cases t <;> simp [onThread]

theorem tatom_test_onThread (g r : Set (σ × σ)) (q : Set σ) :
    (tatom {x | x ∈ g ∧ x.2 ∈ q} {x | x ∈ r ∧ x.2 ∈ q} : K Thread) =
      latom fun l => {x | x ∈ onThread g r l ∧ x.2 ∈ q} := by
  show latom _ = latom _
  congr 1
  funext t
  cases t <;> rfl

variable (K) in
/-- **Steps of one thread, synchronised by `∥` and `⋒`**: the laws with `∥` are theorems. -/
@[reducible] noncomputable def syncSteps : SyncSteps (K Thread) σ where
  step r := tatom r ∅
  step_sSup S := tatom_iSup (fun S => sSup S) (fun _ => ∅) S (Set.sSup_eq_sUnion S ▸
    Set.sUnion_eq_biUnion) rfl
  test_step p r := by
    rw [tatom, test_latom]
    congr 1
    funext t
    ext x
    cases t <;> simp [onThread]
  step_test r q := by
    have h := latom_test (K := K) (onThread r ∅) q
    rw [← tatom_test_onThread] at h
    rw [show ({x | x ∈ (∅ : Set (σ × σ)) ∧ x.2 ∈ q} : Set (σ × σ)) = ∅ by ext; simp] at h
    exact h
  env r := tatom ∅ r
  env_sSup S := tatom_iSup_env S
  test_env p r := by
    rw [tatom, test_latom]
    congr 1
    funext t
    ext x
    cases t <;> simp [onThread]
  env_test r q := by
    have h := latom_test (K := K) (onThread ∅ r) q
    rw [← tatom_test_onThread] at h
    rw [show ({x | x ∈ (∅ : Set (σ × σ)) ∧ x.2 ∈ q} : Set (σ × σ)) = ∅ by ext; simp] at h
    exact h
  par_step_step r s := by
    change par (tatom r ∅) (tatom s ∅) = ⊥
    rw [par_tatom]
    simp only [Set.inter_empty, Set.empty_inter, Set.union_empty]
    exact tatom_empty
  par_step_env r s := by
    change par (tatom r ∅) (tatom ∅ s) = tatom (r ∩ s) ∅
    rw [par_tatom]
    simp only [Set.inter_empty, Set.empty_inter, Set.union_empty]
  par_env_env r s := by
    change par (tatom ∅ r) (tatom ∅ s) = tatom ∅ (r ∩ s)
    rw [par_tatom]
    simp only [Set.inter_empty, Set.empty_inter, Set.union_empty, Set.empty_union]
  conj_step_step r s := by
    change ConjAlgebra.conj (tatom r ∅) (tatom s ∅) = tatom (r ∩ s) ∅
    rw [tatom, tatom, latom_conj]
    congr 1
    funext t
    cases t <;> simp [onThread]
  conj_step_env r s := by
    change ConjAlgebra.conj (tatom r ∅) (tatom ∅ s) = ⊥
    rw [tatom, tatom, latom_conj, ← tatom_empty]
    congr 1
    funext t
    cases t <;> simp [onThread]
  conj_env_env r s := by
    change ConjAlgebra.conj (tatom ∅ r) (tatom ∅ s) = tatom ∅ (r ∩ s)
    rw [tatom, tatom, latom_conj]
    congr 1
    funext t
    cases t <;> simp [onThread]
  par_nil_nil := par_nil_nil
  conj_nil_nil := conj_nil_nil
  par_nil_atom g r c := by
    change par nil ((tatom g ∅ ⊔ tatom ∅ r) ⨾ c) = ⊥
    rw [tatom_sup, Set.union_empty, Set.empty_union]
    exact par_nil_latom _ c
  conj_nil_atom g r c := by
    change ConjAlgebra.conj nil ((tatom g ∅ ⊔ tatom ∅ r) ⨾ c) = ⊥
    rw [tatom_sup, Set.union_empty, Set.empty_union]
    exact conj_nil_latom _ c
  par_sync g₁ r₁ g₂ r₂ c d := by
    change par ((tatom g₁ ∅ ⊔ tatom ∅ r₁) ⨾ c) ((tatom g₂ ∅ ⊔ tatom ∅ r₂) ⨾ d) =
      par (tatom g₁ ∅ ⊔ tatom ∅ r₁) (tatom g₂ ∅ ⊔ tatom ∅ r₂) ⨾ par c d
    rw [tatom_sup, tatom_sup, Set.union_empty, Set.empty_union, Set.union_empty,
      Set.empty_union]
    exact par_sync _ _ c d
  conj_sync g₁ r₁ g₂ r₂ c d := by
    change ConjAlgebra.conj ((tatom g₁ ∅ ⊔ tatom ∅ r₁) ⨾ c) ((tatom g₂ ∅ ⊔ tatom ∅ r₂) ⨾ d) =
      ConjAlgebra.conj (tatom g₁ ∅ ⊔ tatom ∅ r₁) (tatom g₂ ∅ ⊔ tatom ∅ r₂) ⨾
        ConjAlgebra.conj c d
    rw [tatom_sup, tatom_sup, Set.union_empty, Set.empty_union, Set.union_empty,
      Set.empty_union]
    exact conj_sync _ _ c d
  skip_eq := rfl
  chaos_eq := by
    change ConjAlgebra.chaos = iter (tatom Set.univ ∅ ⊔ tatom ∅ Set.univ)
    rw [tatom_sup, Set.union_empty, Set.empty_union, tatom, LabelledSteps.chaos_eq]
    congr 2
    funext t
    cases t <;> rfl

end Labelled

end RGAlgebra
