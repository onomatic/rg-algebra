import RGAlgebra.Steps
import RGAlgebra.Iteration

/-!
# Environment steps, synchronisation, and rely-guarantee specifications

Rely-guarantee reasoning needs to tell the program's steps from its environment's. Following
the synchronous algebra of Hayes and colleagues, there are environment steps `ε r` alongside
program steps `π r`, and parallel composition and weak conjunction synchronise them step by
step:

* two program steps cannot happen together (`π r ∥ π s = ⊥`); a program step on one side is an
  environment step on the other (`π r ∥ ε s = π (r ∩ s)`); environment steps synchronise
  (`ε r ∥ ε s = ε (r ∩ s)`);
* under weak conjunction both sides take the same kind of step
  (`π r ⋒ π s = π (r ∩ s)`, `ε r ⋒ ε s = ε (r ∩ s)`, `π r ⋒ ε s = ⊥`);
* sequences headed by atomic steps synchronise step by step (`par_sync`, `conj_sync`), and
  `nil` cannot synchronise with a step;
* `skip` is any number of environment steps.

These are axioms (`SyncSteps`). Tests distribute over both sides of `∥` (`Tests`), Hayes et al.'s
axiom (50). Moving a test from one side to the front, `c ∥ (τ p ⨾ d) = τ p ⨾ (c ∥ d)`, is not
an axiom: they note it fails in general, since `∥` is abort-strict and an immediate abort of
`c` outside `p` survives magic on the other side. It holds when `c ∥ ⊥ = ⊥`
(`par_test_seq`), so in particular for `c` headed by an atomic step or below `skip` (their
Lemma 4: `atom_par_test_seq`, `par_test_seq_of_le_skip`). From these:

* `assert p`: the precondition `p` as an assumption, aborting if it fails;
* `rgSpec r g`: the program's steps are in `g` while the environment's steps are in `r`, and
  anything may happen once the environment leaves `r`. Its parts are `guar g` and `rely r`,
  with `rely r ⋒ guar g ≤ rgSpec r g` (`rely_conj_guar`);
* the parallel rule (`rgSpec_par`, `spec_par`): if each side's guarantee lies in the other's
  rely, the parallel composition meets the combined specification;
* `skip` meets every specification (`skip_le_spec`).

All proofs are by coinduction from the axioms.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps

/-- Environment steps, synchronised with program steps by parallel composition and weak
conjunction. -/
class SyncSteps (C : Type*) (α : outParam Type*) [RelyGuaranteeAlgebra C]
    [Tests C (Set α)] extends Steps C α where
  /-- The atomic environment step for a relation. -/
  env : Set (α × α) → C
  env_sSup (S : Set (Set (α × α))) : env (sSup S) = ⨆ r ∈ S, env r
  test_env (p : Set α) (r : Set (α × α)) : τ p ⨾ env r = env {x | x ∈ r ∧ x.1 ∈ p}
  env_test (r : Set (α × α)) (q : Set α) :
    env {x | x ∈ r ∧ x.2 ∈ q} ⨾ τ q = env {x | x ∈ r ∧ x.2 ∈ q}
  par_step_step (r s : Set (α × α)) : step r ∥ step s = ⊥
  par_step_env (r s : Set (α × α)) : step r ∥ env s = step (r ∩ s)
  par_env_env (r s : Set (α × α)) : env r ∥ env s = env (r ∩ s)
  conj_step_step (r s : Set (α × α)) : step r ⋒ step s = step (r ∩ s)
  conj_step_env (r s : Set (α × α)) : step r ⋒ env s = ⊥
  conj_env_env (r s : Set (α × α)) : env r ⋒ env s = env (r ∩ s)
  par_nil_nil : (nil : C) ∥ nil = nil
  conj_nil_nil : (nil : C) ⋒ nil = nil
  par_nil_atom (g r : Set (α × α)) (c : C) : nil ∥ ((step g ⊔ env r) ⨾ c) = ⊥
  conj_nil_atom (g r : Set (α × α)) (c : C) : nil ⋒ ((step g ⊔ env r) ⨾ c) = ⊥
  par_sync (g₁ r₁ g₂ r₂ : Set (α × α)) (c d : C) :
    ((step g₁ ⊔ env r₁) ⨾ c) ∥ ((step g₂ ⊔ env r₂) ⨾ d) =
      ((step g₁ ⊔ env r₁) ∥ (step g₂ ⊔ env r₂)) ⨾ (c ∥ d)
  conj_sync (g₁ r₁ g₂ r₂ : Set (α × α)) (c d : C) :
    ((step g₁ ⊔ env r₁) ⨾ c) ⋒ ((step g₂ ⊔ env r₂) ⨾ d) =
      ((step g₁ ⊔ env r₁) ⋒ (step g₂ ⊔ env r₂)) ⨾ (c ⋒ d)
  skip_eq : (skip : C) = iter (env Set.univ)
  /-- Chaos is any number of steps of either kind. -/
  chaos_eq : (chaos : C) = iter (step Set.univ ⊔ env Set.univ)

@[inherit_doc] scoped notation "ε" => SyncSteps.env

open SyncSteps

-- All lemmas share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-! ### Atomic steps -/

/-- The atomic step taking a program step in `g` or an environment step in `r`. -/
def atom (g r : Set (α × α)) : C := π g ⊔ ε r

theorem step_empty : (π (∅ : Set (α × α)) : C) = ⊥ := by
  simpa using step_sSup (C := C) (∅ : Set (Set (α × α)))

theorem env_empty : (ε (∅ : Set (α × α)) : C) = ⊥ := by
  simpa using env_sSup (C := C) (∅ : Set (Set (α × α)))

theorem env_union (r s : Set (α × α)) : (ε (r ∪ s) : C) = ε r ⊔ ε s := by
  have := env_sSup (C := C) {r, s}
  rwa [Set.sSup_eq_sUnion, Set.sUnion_pair, iSup_pair] at this

@[gcongr] theorem env_mono {r s : Set (α × α)} (h : r ⊆ s) : (ε r : C) ≤ ε s := by
  rw [← Set.union_eq_right.mpr h, env_union]
  exact le_sup_left

theorem atom_empty (r : Set (α × α)) : (atom ∅ r : C) = ε r := by
  rw [atom, step_empty, bot_sup_eq]

@[gcongr] theorem atom_mono {g g' r r' : Set (α × α)} (hg : g ⊆ g') (hr : r ⊆ r') :
    (atom g r : C) ≤ atom g' r' :=
  sup_le_sup (step_mono hg) (env_mono hr)

theorem par_sup_left (a b c : C) : (a ⊔ b) ∥ c = a ∥ c ⊔ b ∥ c := by
  rw [par_comm, par_sup, par_comm c, par_comm c]

theorem conj_sup_left (a b c : C) : (a ⊔ b) ⋒ c = a ⋒ c ⊔ b ⋒ c := by
  rw [conj_comm, conj_sup, conj_comm c, conj_comm c]

/-- Synchronising two atomic steps. -/
theorem atom_par_atom (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (atom g₁ r₁ : C) ∥ atom g₂ r₂ = atom ((g₁ ∩ r₂) ∪ (g₂ ∩ r₁)) (r₁ ∩ r₂) := by
  unfold atom
  rw [par_sup_left, par_sup, par_sup, par_step_step, par_step_env, par_comm (ε r₁),
    par_step_env, par_env_env, step_union]
  simp only [bot_sup_eq, sup_assoc]

theorem atom_conj_atom (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (atom g₁ r₁ : C) ⋒ atom g₂ r₂ = atom (g₁ ∩ g₂) (r₁ ∩ r₂) := by
  unfold atom
  rw [conj_sup_left, conj_sup, conj_sup, conj_step_step, conj_step_env, conj_comm (ε r₁),
    conj_step_env]
  simp only [sup_bot_eq, bot_sup_eq, conj_env_env]

theorem nil_par_atom (g r : Set (α × α)) (c : C) : nil ∥ (atom g r ⨾ c) = ⊥ :=
  par_nil_atom g r c

theorem nil_conj_atom (g r : Set (α × α)) (c : C) : nil ⋒ (atom g r ⨾ c) = ⊥ :=
  conj_nil_atom g r c

theorem atom_par_sync (g₁ r₁ g₂ r₂ : Set (α × α)) (c d : C) :
    (atom g₁ r₁ ⨾ c) ∥ (atom g₂ r₂ ⨾ d) = (atom g₁ r₁ ∥ atom g₂ r₂) ⨾ (c ∥ d) :=
  par_sync g₁ r₁ g₂ r₂ c d

theorem atom_conj_sync (g₁ r₁ g₂ r₂ : Set (α × α)) (c d : C) :
    (atom g₁ r₁ ⨾ c) ⋒ (atom g₂ r₂ ⨾ d) = (atom g₁ r₁ ⋒ atom g₂ r₂) ⨾ (c ⋒ d) :=
  conj_sync g₁ r₁ g₂ r₂ c d

/-! ### Assertions -/

/-- The precondition `p` as an assumption: continue if it holds, abort otherwise. -/
def assert (p : Set α) : C := τ p ⊔ τ pᶜ ⨾ ⊤

theorem assert_seq (p : Set α) (c : C) : assert p ⨾ c = τ p ⨾ c ⊔ τ pᶜ ⨾ ⊤ := by
  rw [assert, seq_sup_left, SeqAlgebra.seq_assoc, abort_seq]

/-- A test either establishes `p`, or has failed it. -/
theorem test_seq_split_le (q p : Set α) (x : C) : τ q ⨾ x ≤ τ p ⨾ x ⊔ τ pᶜ ⨾ ⊤ := by
  have hq : (τ q : C) = τ (q ∩ p) ⊔ τ (q ∩ pᶜ) := by
    rw [← test_sup]
    congr 1
    exact (Set.inter_union_compl q p).symm
  rw [hq, seq_sup_left]
  exact sup_le_sup (seq_mono_left (test_mono Set.inter_subset_right) _)
    (seq_mono (test_mono Set.inter_subset_right) le_top)

theorem test_seq_le_of_subset_compl {q p : Set α} (h : q ⊆ pᶜ) (x y : C) :
    τ q ⨾ x ≤ τ p ⨾ y ⊔ τ pᶜ ⨾ ⊤ :=
  le_sup_of_le_right (seq_mono (test_mono h) le_top)

/-- Every command is its part starting in `p`, or starts outside `p`. -/
theorem le_test_seq_sup (p : Set α) (z : C) : z ≤ τ p ⨾ z ⊔ τ pᶜ ⨾ ⊤ := by
  calc z = (τ p ⊔ τ pᶜ) ⨾ z := by rw [← test_sup, sup_compl_eq_top, test_top, nil_seq]
    _ = τ p ⨾ z ⊔ τ pᶜ ⨾ z := seq_sup_left _ _ _
    _ ≤ τ p ⨾ z ⊔ τ pᶜ ⨾ ⊤ := sup_le_sup_left (seq_mono_right _ le_top) _

/-- A test in front of tests on both sides of `∥`. -/
theorem test_seq_par_test (p a b : Set α) (c d : C) :
    τ p ⨾ ((τ a ⨾ c) ∥ (τ b ⨾ d)) = (τ (p ∩ a) ⨾ c) ∥ (τ (p ∩ b) ⨾ d) := by
  rw [Tests.test_seq_par, ← SeqAlgebra.seq_assoc, test_seq, ← SeqAlgebra.seq_assoc, test_seq]
  rfl

/-- A test after `c ∥` moves to the front when `c` is strict for magic: `c ∥ ⊥ = ⊥`. -/
theorem par_test_seq {c : C} (h : c ∥ ⊥ = ⊥) (p : Set α) (d : C) :
    c ∥ (τ p ⨾ d) = τ p ⨾ (c ∥ d) := by
  have hsplit : c ∥ (τ p ⨾ d) = τ p ⨾ (c ∥ (τ p ⨾ d)) ⊔ τ pᶜ ⨾ (c ∥ (τ p ⨾ d)) := by
    rw [← seq_sup_left, ← test_sup, sup_compl_eq_top, test_top, nil_seq]
  have hp : τ p ⨾ (c ∥ (τ p ⨾ d)) = τ p ⨾ (c ∥ d) := by
    rw [Tests.test_seq_par, ← SeqAlgebra.seq_assoc, test_seq, inf_idem, ← Tests.test_seq_par]
  have hq : τ pᶜ ⨾ (c ∥ (τ p ⨾ d)) = ⊥ := by
    rw [Tests.test_seq_par, ← SeqAlgebra.seq_assoc, test_seq, compl_inf_self, test_bot, magic_seq]
    exact le_bot_iff.mp ((par_mono (test_seq_le _ c) le_rfl).trans h.le)
  rw [hsplit, hp, hq, sup_bot_eq]

/-- A command headed by an atomic step is strict for magic. -/
theorem atom_seq_par_bot (g r : Set (α × α)) (c : C) : (atom g r ⨾ c) ∥ ⊥ = ⊥ :=
  le_bot_iff.mp ((par_mono_right _ (bot_le : (⊥ : C) ≤ nil)).trans
    (by rw [par_comm, nil_par_atom]))

/-- A command below `skip` is strict for magic. -/
theorem par_bot_of_le_skip {c : C} (h : c ≤ skip) : c ∥ ⊥ = ⊥ :=
  le_bot_iff.mp ((par_mono h le_rfl).trans (skip_par ⊥).le)

/-- Hayes et al., Lemma 4, for a command headed by an atomic step. -/
theorem atom_par_test_seq (g r : Set (α × α)) (c : C) (p : Set α) (d : C) :
    (atom g r ⨾ c) ∥ (τ p ⨾ d) = τ p ⨾ ((atom g r ⨾ c) ∥ d) :=
  par_test_seq (atom_seq_par_bot g r c) p d

/-- Hayes et al., Lemma 4, for a command below `skip`; tests are such commands. -/
theorem par_test_seq_of_le_skip {c : C} (h : c ≤ skip) (p : Set α) (d : C) :
    c ∥ (τ p ⨾ d) = τ p ⨾ (c ∥ d) :=
  par_test_seq (par_bot_of_le_skip h) p d

theorem test_le_skip (q : Set α) : (τ q : C) ≤ skip := by
  rw [skip_eq (C := C) (α := α)]
  exact (test_le_nil q).trans (nil_le_iter _)

/-- Preconditions in parallel: if `p` implies both, the composition assumes `p`. -/
theorem assert_par {p p₁ p₂ : Set α} (hp : p ⊆ p₁ ∩ p₂) (c d : C) :
    (assert p₁ ⨾ c) ∥ (assert p₂ ⨾ d) ≤ assert p ⨾ (c ∥ d) := by
  have h₁ : p ∩ p₁ = p := Set.inter_eq_left.mpr fun _ h => (hp h).1
  have h₂ : p ∩ p₂ = p := Set.inter_eq_left.mpr fun _ h => (hp h).2
  have h₁' : p ∩ p₁ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.2 (hp h.1).1
  have h₂' : p ∩ p₂ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.2 (hp h.1).2
  have hb : (τ (∅ : Set α) : C) = ⊥ := test_bot
  rw [assert_seq, assert_seq, assert_seq]
  refine (le_test_seq_sup p _).trans (sup_le_sup_right ?_ _)
  rw [par_sup_left, par_sup, par_sup, seq_sup_right, seq_sup_right, seq_sup_right,
    test_seq_par_test, test_seq_par_test, test_seq_par_test, test_seq_par_test, h₁, h₂, h₁',
    h₂', hb, magic_seq, Tests.test_seq_par]
  have hc : (⊥ : C) ≤ τ p ⨾ c := bot_le
  have hd : (⊥ : C) ≤ τ p ⨾ d := bot_le
  exact sup_le (sup_le le_rfl (par_mono_right _ hd)) (sup_le (par_mono hc le_rfl) (par_mono hc hd))

/-! ### Rely-guarantee specifications -/

/-- One unfolding of a rely-guarantee specification. -/
def rgHom (r g : Set (α × α)) : C →o C :=
  ⟨fun x => nil ⊔ atom g r ⨾ x ⊔ ε rᶜ ⨾ ⊤,
    fun _ _ h => sup_le_sup_right (sup_le_sup_left (seq_mono_right _ h) _) _⟩

/-- The program's steps are in `g` while the environment's steps are in `r`; once the
environment leaves `r`, anything may happen. -/
def rgSpec (r g : Set (α × α)) : C := OrderHom.gfp (rgHom r g)

/-- The guarantee: the program's steps are in `g`, whatever the environment does. -/
def guar (g : Set (α × α)) : C := rgSpec Set.univ g

/-- The rely: the program may do anything while the environment's steps are in `r`. -/
def rely (r : Set (α × α)) : C := rgSpec r Set.univ

theorem rgSpec_unfold (r g : Set (α × α)) :
    (rgSpec r g : C) = nil ⊔ atom g r ⨾ rgSpec r g ⊔ ε rᶜ ⨾ ⊤ :=
  (OrderHom.map_gfp (rgHom r g)).symm

theorem le_rgSpec {r g : Set (α × α)} {x : C} (h : x ≤ nil ⊔ atom g r ⨾ x ⊔ ε rᶜ ⨾ ⊤) :
    x ≤ rgSpec r g :=
  OrderHom.le_gfp (rgHom r g) h

/-- An atomic step within the guarantee continues; one outside the rely aborts. -/
theorem atom_seq_le {r g G R : Set (α × α)} (hG : G ⊆ g) (x : C) :
    atom G R ⨾ x ≤ nil ⊔ atom g r ⨾ x ⊔ ε rᶜ ⨾ ⊤ := by
  have hR : (ε R : C) ≤ ε r ⊔ ε rᶜ := by
    rw [← env_union, Set.union_compl_self]
    exact env_mono (Set.subset_univ _)
  calc atom G R ⨾ x ≤ (atom g r ⊔ ε rᶜ) ⨾ x := by
        refine seq_mono_left ?_ _
        unfold atom
        exact sup_le (le_sup_of_le_left (le_sup_of_le_left (step_mono hG)))
          (hR.trans (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    _ ≤ nil ⊔ atom g r ⨾ x ⊔ ε rᶜ ⨾ ⊤ := by
        rw [seq_sup_left]
        exact sup_le_sup (le_sup_right) (seq_mono_right _ le_top)

/-- A step that is only an environment step outside the rely aborts. -/
theorem env_seq_le {r g G R : Set (α × α)} (hG : G ⊆ ∅) (hR : R ⊆ rᶜ) (x y : C) :
    atom G R ⨾ y ≤ nil ⊔ atom g r ⨾ x ⊔ ε rᶜ ⨾ ⊤ := by
  refine (seq_mono_left (atom_mono hG subset_rfl) y).trans ?_
  rw [atom_empty]
  exact le_sup_of_le_right (seq_mono (env_mono hR) le_top)

/-- The parallel rule: if each side's guarantee lies in the other's rely, the composition
guarantees the union, relying on what both rely on. -/
theorem rgSpec_par {r₁ r₂ r g₁ g₂ g : Set (α × α)} (hr₁ : r ⊆ r₁) (hr₂ : r ⊆ r₂)
    (h₁₂ : g₁ ⊆ r₂) (h₂₁ : g₂ ⊆ r₁) (hg₁ : g₁ ⊆ g) (hg₂ : g₂ ⊆ g) :
    (rgSpec r₁ g₁ : C) ∥ rgSpec r₂ g₂ ≤ rgSpec r g := by
  refine le_rgSpec ?_
  set S₁ : C := rgSpec r₁ g₁
  set S₂ : C := rgSpec r₂ g₂
  have e₁ : (ε r₁ᶜ : C) = atom ∅ r₁ᶜ := (atom_empty _).symm
  have e₂ : (ε r₂ᶜ : C) = atom ∅ r₂ᶜ := (atom_empty _).symm
  conv_lhs => rw [show S₁ = _ from rgSpec_unfold r₁ g₁, show S₂ = _ from rgSpec_unfold r₂ g₂]
  rw [e₁, e₂]
  simp only [par_sup_left, par_sup, sup_le_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  -- nine cases: both terminate; `nil` against a step (impossible); two steps, where each
  -- side's program steps are environment steps for the other; and a step against an
  -- environment step outside a rely (abort)
  all_goals first
    | (rw [par_nil_nil]; exact le_sup_of_le_left le_sup_left)
    | (rw [nil_par_atom]; exact bot_le)
    | (rw [par_comm, nil_par_atom]; exact bot_le)
    | (rw [atom_par_sync, atom_par_atom]
       first
         | exact atom_seq_le (Set.union_subset (Set.inter_subset_left.trans hg₁)
             (Set.inter_subset_left.trans hg₂)) _
         | (refine env_seq_le ?_ ?_ _ _
            · rintro e (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
                first | exact h1 | exact h2 (h₁₂ h1) | exact h2 (h₂₁ h1)
            · rintro e ⟨h1, h2⟩ hr
              first | exact h1 (hr₁ hr) | exact h2 (hr₂ hr)))

/-- A specification with a precondition: assume `p`, then rely on `r` and guarantee `g`. -/
def spec (p : Set α) (r g : Set (α × α)) : C := assert p ⨾ rgSpec r g

/-- The parallel rule, with preconditions. -/
theorem spec_par {p₁ p₂ p : Set α} {r₁ r₂ r g₁ g₂ g : Set (α × α)} (hp : p ⊆ p₁ ∩ p₂)
    (hr₁ : r ⊆ r₁) (hr₂ : r ⊆ r₂) (h₁₂ : g₁ ⊆ r₂) (h₂₁ : g₂ ⊆ r₁) (hg₁ : g₁ ⊆ g)
    (hg₂ : g₂ ⊆ g) : (spec p₁ r₁ g₁ : C) ∥ spec p₂ r₂ g₂ ≤ spec p r g :=
  (assert_par hp _ _).trans
    (seq_mono_right _ (rgSpec_par hr₁ hr₂ h₁₂ h₂₁ hg₁ hg₂))

/-- Doing nothing meets every rely-guarantee specification: `skip` only takes environment
steps. -/
theorem skip_le_rgSpec (r g : Set (α × α)) : (skip : C) ≤ rgSpec r g := by
  refine le_rgSpec ?_
  conv_lhs => rw [skip_eq, iter_unfold, ← skip_eq]
  refine sup_le (le_sup_of_le_left le_sup_left) ?_
  rw [← atom_empty]
  exact atom_seq_le (Set.empty_subset g) _

theorem skip_le_spec (p : Set α) (r g : Set (α × α)) : (skip : C) ≤ spec p r g := by
  calc (skip : C) = τ Set.univ ⨾ skip := by
        rw [show (Set.univ : Set α) = ⊤ from rfl, test_top, nil_seq]
    _ ≤ τ p ⨾ skip ⊔ τ pᶜ ⨾ ⊤ := test_seq_split_le _ _ _
    _ ≤ spec p r g := by
        rw [spec, assert_seq]
        exact sup_le_sup_right (seq_mono_right _ (skip_le_rgSpec r g)) _

/-- A rely and a guarantee together meet the rely-guarantee specification. -/
theorem rely_conj_guar (r g : Set (α × α)) : (rely r : C) ⋒ guar g ≤ rgSpec r g := by
  refine le_rgSpec ?_
  set R : C := rely r
  set G : C := guar g
  have eR : (ε rᶜ : C) = atom ∅ rᶜ := (atom_empty _).symm
  have eG : (ε (Set.univ : Set (α × α))ᶜ : C) = atom ∅ Set.univᶜ := (atom_empty _).symm
  conv_lhs => rw [show R = _ from rgSpec_unfold r Set.univ,
    show G = _ from rgSpec_unfold Set.univ g]
  conv_lhs => rw [eR, eG]
  simp only [conj_sup_left, conj_sup, sup_le_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  all_goals first
    | (rw [conj_nil_nil]; exact le_sup_of_le_left le_sup_left)
    | (rw [nil_conj_atom]; exact bot_le)
    | (rw [conj_comm, nil_conj_atom]; exact bot_le)
    | (rw [atom_conj_sync, atom_conj_atom]
       first
         | (refine atom_seq_le ?_ _
            intro e he
            exact he.2)
         | (refine env_seq_le ?_ ?_ _ _
            · intro e he
              first | exact he.1 | exact he.2
            · intro e he
              first | exact he.1 | exact (he.2 trivial).elim))


/-- Weak conjunction of specifications: both take every step, so their guarantees intersect,
and an environment step outside either rely aborts the whole. No compatibility is needed. -/
theorem rgSpec_conj (r₁ g₁ r₂ g₂ : Set (α × α)) :
    (rgSpec r₁ g₁ : C) ⋒ rgSpec r₂ g₂ ≤ rgSpec (r₁ ∩ r₂) (g₁ ∩ g₂) := by
  refine le_rgSpec ?_
  set S₁ : C := rgSpec r₁ g₁
  set S₂ : C := rgSpec r₂ g₂
  have e₁ : (ε r₁ᶜ : C) = atom ∅ r₁ᶜ := (atom_empty _).symm
  have e₂ : (ε r₂ᶜ : C) = atom ∅ r₂ᶜ := (atom_empty _).symm
  conv_lhs => rw [show S₁ = _ from rgSpec_unfold r₁ g₁, show S₂ = _ from rgSpec_unfold r₂ g₂]
  conv_lhs => rw [e₁, e₂]
  simp only [conj_sup_left, conj_sup, sup_le_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  all_goals first
    | (rw [conj_nil_nil]; exact le_sup_of_le_left le_sup_left)
    | (rw [nil_conj_atom]; exact bot_le)
    | (rw [conj_comm, nil_conj_atom]; exact bot_le)
    | (rw [atom_conj_sync, atom_conj_atom]
       first
         | exact atom_seq_le subset_rfl _
         | (refine env_seq_le ?_ ?_ _ _
            · intro e he
              first | exact he.1 | exact he.2
            · intro e he hr
              first | exact he.1 hr.1 | exact he.2 hr.2))

/-! ### Monotonicity and sequencing -/

/-- A larger guarantee or a smaller rely gives a weaker specification. -/
@[gcongr] theorem rgSpec_mono {r r' g g' : Set (α × α)} (hr : r' ⊆ r) (hg : g ⊆ g') :
    (rgSpec r g : C) ≤ rgSpec r' g' := by
  refine le_rgSpec ?_
  conv_lhs => rw [rgSpec_unfold r g]
  refine sup_le (sup_le (le_sup_of_le_left le_sup_left) (atom_seq_le hg _)) ?_
  exact le_sup_of_le_right (seq_mono_left (env_mono (Set.compl_subset_compl.mpr hr)) _)

theorem nil_le_rgSpec (r g : Set (α × α)) : (nil : C) ≤ rgSpec r g := by
  rw [rgSpec_unfold]
  exact le_sup_of_le_left le_sup_left

/-- A rely-guarantee specification is closed under sequential composition. -/
theorem rgSpec_seq (r g : Set (α × α)) : (rgSpec r g : C) ⨾ rgSpec r g ≤ rgSpec r g := by
  refine le_rgSpec ?_
  set S : C := rgSpec r g
  have hS : S ≤ S ⨾ S :=
    calc S = S ⨾ nil := (seq_nil S).symm
      _ ≤ S ⨾ S := seq_mono_right S (nil_le_rgSpec r g)
  calc S ⨾ S = (nil ⊔ atom g r ⨾ S ⊔ ε rᶜ ⨾ ⊤) ⨾ S := congrArg (· ⨾ S) (rgSpec_unfold r g)
    _ = S ⊔ atom g r ⨾ (S ⨾ S) ⊔ ε rᶜ ⨾ ⊤ := by
        rw [seq_sup_left, seq_sup_left, nil_seq, SeqAlgebra.seq_assoc, SeqAlgebra.seq_assoc,
          abort_seq]
    _ ≤ nil ⊔ atom g r ⨾ (S ⨾ S) ⊔ ε rᶜ ⨾ ⊤ := by
        refine sup_le (sup_le ?_ (le_sup_of_le_left le_sup_right)) le_sup_right
        calc S = nil ⊔ atom g r ⨾ S ⊔ ε rᶜ ⨾ ⊤ := rgSpec_unfold r g
          _ ≤ nil ⊔ atom g r ⨾ (S ⨾ S) ⊔ ε rᶜ ⨾ ⊤ :=
            sup_le_sup_right (sup_le_sup_left (seq_mono_right _ hS) _) _

/-- A smaller precondition aborts more often. -/
theorem assert_seq_mono {p p' : Set α} (hp : p' ⊆ p) (c : C) :
    assert p ⨾ c ≤ assert p' ⨾ c := by
  rw [assert_seq, assert_seq]
  exact sup_le (test_seq_split_le _ _ _)
    (le_sup_of_le_right (seq_mono_left (test_mono (Set.compl_subset_compl.mpr hp)) _))

@[gcongr] theorem spec_mono {p p' : Set α} {r r' g g' : Set (α × α)} (hp : p' ⊆ p) (hr : r' ⊆ r)
    (hg : g ⊆ g') : (spec p r g : C) ≤ spec p' r' g' :=
  (assert_seq_mono hp _).trans (seq_mono_right _ (rgSpec_mono hr hg))

end RGAlgebra
