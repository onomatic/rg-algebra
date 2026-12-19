import RGAlgebra.Termination
import Mathlib.Basic.Rel
import RGAlgebra.Bracket

/-!
# Specifications by relations

Following `Programming/PartialSpecification.thy` and `Programming/Specification.thy` of the
Isabelle rg-algebra development.

`relSpec c q = ⨆ s, τ {s} ⨾ c ⨾ τ (q “ {s})` is `c` constrained to end, when it ends, in a
state that `q` relates its initial state to. Constraining `chaos` gives the partial-correctness
specification `pspec q`: anything that does not abort, ending related by `q` if it ends.
Constraining `terminate` gives the total-correctness specification `tspec q = pspec q ⋒
terminate` (`tspec_eq`), which must also end.

The laws hold for any `c`, under the hypotheses on `c` they need, and are proved once:

* refinement: `d ≤ c` refines `relSpec c q` when it satisfies `{s} d (q “ {s})` for every `s`
  (`le_relSpec`), so steps in `q` do (`step_le_relSpec`, `env_le_relSpec`);
* sequencing, when `c ⨾ c ≤ c`: `relSpec c a ⨾ relSpec c b ≤ relSpec c (a ○ b)`
  (`relSpec_seq`), and so finite iteration (`fiter_relSpec_le`);
* `∥` and `⋒` pass through the constraint (`par_relSpec`, `conj_relSpec`), so specifications
  meet: `relSpec c a ∥ relSpec c b = relSpec c (a ∩ b)` when `c ∥ c = c`.

Relations are Mathlib's `SetRel`, composed by `○`. Reflexive transitive closures
(`relRTC`) are reflexive and transitive, and lie in any reflexive and transitive relation
containing their steps (`relRTC_subset`); closing such a relation with stuttering gives it back
(`relRTC_union_diagonal`). An inclusion of relations given by set-builder notation is usually
closed by `rel_grind [defs]`, which unfolds memberships and the given definitions, takes apart
witnesses and substitutes equations, and calls `grind`.

## Main results

* `pspec_seq`, `par_pspec_pspec`, `conj_pspec_pspec`, `par_conj_pspec` : partial correctness.
* `tspec_seq`, `par_tspec_tspec`, `conj_tspec_tspec`, `tspec_par_terminate` : total
  correctness.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

/-! ### Relations -/

section Relations

variable {α : Type*}

/-- The states `q` relates `s` to. -/
def relImage (q : Set (α × α)) (s : α) : Set α := {t | (s, t) ∈ q}

/-- The states `q` relates some state of `p` to. -/
def relImageSet (q : Set (α × α)) (p : Set α) : Set α := {t | ∃ s ∈ p, (s, t) ∈ q}

/-- The reflexive transitive closure. -/
def relRTC (r : Set (α × α)) : Set (α × α) :=
  {x | Relation.ReflTransGen (fun a b => (a, b) ∈ r) x.1 x.2}

instance (r : Set (α × α)) : SetRel.IsRefl (relRTC r) := ⟨fun _ => .refl⟩

instance (r : Set (α × α)) : SetRel.IsTrans (relRTC r) := ⟨fun _ _ _ => .trans⟩

theorem subset_relRTC (r : Set (α × α)) : r ⊆ relRTC r := fun _ h => .single h

@[gcongr] theorem relRTC_mono {r r' : Set (α × α)} (h : r ⊆ r') : relRTC r ⊆ relRTC r' := by
  rintro ⟨a, b⟩ (hx : Relation.ReflTransGen _ a b)
  exact Relation.ReflTransGen.mono (fun _ _ hab => h hab) a b hx

instance : SetRel.IsRefl (Set.diagonal α) := ⟨fun _ => rfl⟩

instance : SetRel.IsTrans (Set.diagonal α) := ⟨fun _ _ _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂⟩

/-- Stuttering lies in any reflexive relation. -/
theorem diagonal_subset (t : Set (α × α)) [SetRel.IsRefl t] : Set.diagonal α ⊆ t := SetRel.id_subset

/-- The closure of `r` lies in any reflexive and transitive relation containing `r`. -/
theorem relRTC_subset {r t : Set (α × α)} [SetRel.IsRefl t] [SetRel.IsTrans t] (hr : r ⊆ t) :
    relRTC r ⊆ t := by
  rintro ⟨a, b⟩ (h : Relation.ReflTransGen _ a b)
  induction h with
  | refl => exact SetRel.rfl (R := t)
  | tail _ hbc ih => exact SetRel.trans (R := t) ih (hr hbc)

/-- Steps of a reflexive and transitive relation, or stuttering, are steps of it. -/
theorem relRTC_union_diagonal (t : Set (α × α)) [SetRel.IsRefl t] [SetRel.IsTrans t] :
    relRTC (t ∪ Set.diagonal α) = t :=
  (relRTC_subset (Set.union_subset subset_rfl (diagonal_subset t))).antisymm
    (subset_rfl.trans ((Set.subset_union_left).trans (subset_relRTC _)))

/-- Any steps at all. -/
@[simp] theorem relRTC_univ : relRTC (Set.univ : Set (α × α)) = Set.univ :=
  (Set.subset_univ _).antisymm (subset_relRTC _)

/-- Close an inclusion or membership of relations given by set-builder notation: unfold
memberships of compositions, intersections, unions, differences, inclusions and emptiness, and
the given definitions; take apart conjunctions and witnesses, and substitute states given by
equations; then `grind`, evaluating updates of functions. -/
syntax "rel_grind" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| rel_grind) => `(tactic| rel_grind [])
  | `(tactic| rel_grind [$ts,*]) => `(tactic| (
      try rintro ⟨_, _⟩ _
      try simp only [SetRel.mem_comp, Set.mem_inter_iff, Set.mem_union, Set.mem_diagonal_iff,
        Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, Set.subset_def,
        Set.eq_empty_iff_forall_notMem, $ts,*] at *
      try casesm* _ ∧ _, ∃ _, _
      try subst_vars
      grind [Function.update_apply]))

end Relations

set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-! ### Tests over states -/

theorem test_iSup {ι : Sort*} (f : ι → Set α) : (τ (⨆ i, f i) : C) = ⨆ i, τ (f i) := by
  rw [iSup, test_sSup, iSup_range]

theorem iSup_test_singleton : ⨆ s : α, (τ ({s} : Set α) : C) = nil := by
  have h : (⨆ s : α, ({s} : Set α)) = ⊤ := by
    ext x
    simp
  rw [← test_iSup, h, test_top]

/-- Every command is the choice of its runs from each state. -/
theorem iSup_test_singleton_seq (x : C) : ⨆ s : α, (τ ({s} : Set α) : C) ⨾ x = x := by
  rw [← seq_iSup_left, iSup_test_singleton, nil_seq]

theorem test_seq_iSup {ι : Sort*} (p : Set α) (f : ι → C) :
    τ p ⨾ ⨆ i, f i = ⨆ i, τ p ⨾ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [test_seq_bot]
  · exact seq_iSup_right _ _

theorem test_seq_test_singleton_seq {p : Set α} {s : α} (hs : s ∉ p) (x : C) :
    τ p ⨾ (τ {s} ⨾ x) = ⊥ := by
  have hps : (p ⊓ {s} : Set α) = ⊥ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht => hs (ht.2 ▸ ht.1)
  rw [← SeqAlgebra.seq_assoc, test_seq, hps, test_bot, magic_seq]

theorem test_seq_test_singleton_seq_seq {p : Set α} {s : α} (hs : s ∉ p) (x y : C) :
    τ p ⨾ (τ {s} ⨾ x ⨾ y) = ⊥ := by
  rw [SeqAlgebra.seq_assoc (τ ({s} : Set α) : C) x y]
  exact test_seq_test_singleton_seq hs _

theorem env_test_of {r : Set (α × α)} {q : Set α} (h : ∀ x ∈ r, x.2 ∈ q) :
    (ε r : C) ⨾ τ q = ε r := by
  have hr : {x | x ∈ r ∧ x.2 ∈ q} = r := Set.ext fun x => ⟨fun h' => h'.1, fun h' => ⟨h', h x h'⟩⟩
  rw [← hr, env_test]

/-- An environment step satisfies every triple its relation justifies. -/
theorem htriple_env {p q : Set α} {r : Set (α × α)} (h : ∀ x ∈ r, x.1 ∈ p → x.2 ∈ q) :
    HTriple p (ε r : C) q := by
  unfold HTriple
  rw [test_env]
  have hq : ∀ x ∈ {x : α × α | x ∈ r ∧ x.1 ∈ p}, x.2 ∈ q := fun x hx => h x hx.1 hx.2
  rw [← env_test_of hq]
  exact seq_mono_left (env_mono (Set.sep_subset r _)) _

/-! ### Constraining a command by a relation -/

/-- `c`, ending (if it ends) in a state that `q` relates its initial state to. -/
def relSpec (c : C) (q : Set (α × α)) : C := ⨆ s, τ {s} ⨾ c ⨾ τ (relImage q s)

theorem test_singleton_seq_relSpec (c : C) (q : Set (α × α)) (t : α) :
    τ {t} ⨾ relSpec c q = τ {t} ⨾ c ⨾ τ (relImage q t) := by
  rw [relSpec, test_seq_iSup]
  refine le_antisymm (iSup_le fun s => ?_) (le_iSup_of_le t (le_of_eq ?_))
  · by_cases h : s = t
    · subst h
      rw [← SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc, test_idem]
    · rw [test_seq_test_singleton_seq_seq h]
      exact bot_le
  · rw [← SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc, test_idem]

@[gcongr]
theorem relSpec_mono_rel {c : C} {a b : Set (α × α)} (h : a ⊆ b) : relSpec c a ≤ relSpec c b :=
  iSup_mono fun _ => seq_mono_right _ (test_mono fun _ ht => h ht)

@[gcongr]
theorem relSpec_mono {c d : C} (h : c ≤ d) (q : Set (α × α)) : relSpec c q ≤ relSpec d q :=
  iSup_mono fun _ => seq_mono_left (seq_mono_right _ h) _

@[simp] theorem relSpec_univ (c : C) : relSpec c (Set.univ : Set (α × α)) = c := by
  have h : ∀ s : α, relImage (Set.univ : Set (α × α)) s = ⊤ :=
    fun _ => Set.eq_univ_of_forall fun _ => trivial
  simp only [relSpec, h, test_top, seq_nil]
  exact iSup_test_singleton_seq c

theorem relSpec_le (c : C) (q : Set (α × α)) : relSpec c q ≤ c :=
  (relSpec_mono_rel (Set.subset_univ q)).trans_eq (relSpec_univ c)

/-- A final test restricts the range. -/
theorem relSpec_seq_test (c : C) (q : Set (α × α)) (p : Set α) :
    relSpec c q ⨾ τ p = relSpec c {x | x ∈ q ∧ x.2 ∈ p} := by
  rw [relSpec, seq_iSup_left]
  refine iSup_congr fun s => ?_
  change _ = τ {s} ⨾ c ⨾ τ (relImage q s ⊓ p)
  rw [SeqAlgebra.seq_assoc _ (τ (relImage q s)), test_seq]

/-- An initial test restricts the domain. -/
theorem test_seq_relSpec (c : C) (q : Set (α × α)) (p : Set α) :
    τ p ⨾ relSpec c q = τ p ⨾ relSpec c {x | x ∈ q ∧ x.1 ∈ p} := by
  rw [relSpec, relSpec, test_seq_iSup, test_seq_iSup]
  refine iSup_congr fun s => ?_
  by_cases hs : s ∈ p
  · have h : relImage {x | x ∈ q ∧ x.1 ∈ p} s = relImage q s :=
      Set.ext fun t => ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
    rw [h]
  · rw [test_seq_test_singleton_seq_seq hs, test_seq_test_singleton_seq_seq hs]

/-- A test before carries over to the states related to it. -/
theorem test_seq_relSpec_le (c : C) (q : Set (α × α)) (p : Set α) :
    τ p ⨾ relSpec c q ≤ relSpec c q ⨾ τ (relImageSet q p) := by
  have h : {x | x ∈ {x | x ∈ q ∧ x.1 ∈ p} ∧ x.2 ∈ relImageSet q p} = {x | x ∈ q ∧ x.1 ∈ p} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨h, -⟩
      exact h
    · rintro ⟨hq, hp⟩
      exact ⟨⟨hq, hp⟩, a, hp, hq⟩
  calc τ p ⨾ relSpec c q = τ p ⨾ relSpec c {x | x ∈ q ∧ x.1 ∈ p} := test_seq_relSpec c q p
    _ ≤ relSpec c {x | x ∈ q ∧ x.1 ∈ p} := test_seq_le p _
    _ = relSpec c {x | x ∈ q ∧ x.1 ∈ p} ⨾ τ (relImageSet q p) := by rw [relSpec_seq_test, h]
    _ ≤ relSpec c q ⨾ τ (relImageSet q p) :=
        seq_mono_left (relSpec_mono_rel (Set.sep_subset q _)) _

/-- Refinement: a command below `c` that relates each initial state as `q` does. -/
theorem le_relSpec {c d : C} {q : Set (α × α)} (hd : d ≤ c)
    (h : ∀ s, HTriple {s} d (relImage q s)) : d ≤ relSpec c q :=
  calc d = ⨆ s : α, τ {s} ⨾ d := (iSup_test_singleton_seq d).symm
    _ ≤ relSpec c q := iSup_mono fun s =>
        calc τ {s} ⨾ d = τ {s} ⨾ (τ {s} ⨾ d) := by rw [← SeqAlgebra.seq_assoc, test_idem]
          _ ≤ τ {s} ⨾ (d ⨾ τ (relImage q s)) := seq_mono_right _ (h s)
          _ ≤ τ {s} ⨾ c ⨾ τ (relImage q s) := by
              rw [← SeqAlgebra.seq_assoc]
              exact seq_mono_left (seq_mono_right _ hd) _

theorem relSpec_seq {c : C} (hc : c ⨾ c ≤ c) (a b : Set (α × α)) :
    relSpec c a ⨾ relSpec c b ≤ relSpec c (a ○ b) :=
  calc relSpec c a ⨾ relSpec c b = (⨆ s, τ {s} ⨾ c ⨾ τ (relImage a s)) ⨾ relSpec c b := rfl
    _ = ⨆ s, τ {s} ⨾ c ⨾ τ (relImage a s) ⨾ relSpec c b := seq_iSup_left _ _
    _ ≤ ⨆ s, τ {s} ⨾ c ⨾ τ (relImage (a ○ b) s) := iSup_mono fun s =>
        calc τ {s} ⨾ c ⨾ τ (relImage a s) ⨾ relSpec c b
            = τ {s} ⨾ c ⨾ (τ (relImage a s) ⨾ relSpec c b) := SeqAlgebra.seq_assoc _ _ _
          _ ≤ τ {s} ⨾ c ⨾ (relSpec c b ⨾ τ (relImageSet b (relImage a s))) :=
              seq_mono_right _ (test_seq_relSpec_le _ _ _)
          _ ≤ τ {s} ⨾ c ⨾ (c ⨾ τ (relImage (a ○ b) s)) :=
              seq_mono_right _ (seq_mono_left (relSpec_le _ _) _)
          _ = τ {s} ⨾ (c ⨾ c) ⨾ τ (relImage (a ○ b) s) := by
              simp only [SeqAlgebra.seq_assoc]
          _ ≤ τ {s} ⨾ c ⨾ τ (relImage (a ○ b) s) :=
              seq_mono_left (seq_mono_right _ hc) _
    _ = relSpec c (a ○ b) := rfl

theorem relSpec_relSpec (c : C) (a b : Set (α × α)) :
    relSpec (relSpec c a) b = relSpec c (a ∩ b) :=
  iSup_congr fun s => by
    change τ {s} ⨾ relSpec c a ⨾ τ (relImage b s) = τ {s} ⨾ c ⨾ τ (relImage a s ⊓ relImage b s)
    rw [test_singleton_seq_relSpec, SeqAlgebra.seq_assoc _ (τ (relImage a s)), test_seq]

/-- Weak conjunction passes through the constraint. -/
theorem conj_relSpec (x c : C) (q : Set (α × α)) : x ⋒ relSpec c q = relSpec (x ⋒ c) q :=
  calc x ⋒ relSpec c q = ⨆ t : α, τ {t} ⨾ (x ⋒ relSpec c q) := (iSup_test_singleton_seq _).symm
    _ = ⨆ t, τ {t} ⨾ (x ⋒ c) ⨾ τ (relImage q t) := iSup_congr fun t => by
        rw [Tests.test_seq_conj, test_singleton_seq_relSpec, conj_seq_test,
          ← Tests.test_seq_conj]
    _ = relSpec (x ⋒ c) q := rfl

/-- Parallel composition passes through the constraint. -/
theorem par_relSpec (x c : C) (q : Set (α × α)) : x ∥ relSpec c q = relSpec (x ∥ c) q :=
  calc x ∥ relSpec c q = ⨆ t : α, τ {t} ⨾ (x ∥ relSpec c q) := (iSup_test_singleton_seq _).symm
    _ = ⨆ t, τ {t} ⨾ (x ∥ c) ⨾ τ (relImage q t) := iSup_congr fun t => by
        rw [Tests.test_seq_par, test_singleton_seq_relSpec, par_seq_test,
          ← Tests.test_seq_par]
    _ = relSpec (x ∥ c) q := rfl

theorem relSpec_par_relSpec {c : C} (hc : c ∥ c = c) (a b : Set (α × α)) :
    relSpec c a ∥ relSpec c b = relSpec c (a ∩ b) := by
  rw [par_relSpec, par_comm (relSpec c a) c, par_relSpec, hc, relSpec_relSpec]

theorem relSpec_conj_relSpec (c : C) (a b : Set (α × α)) :
    relSpec c a ⋒ relSpec c b = relSpec c (a ∩ b) := by
  rw [conj_relSpec, conj_comm (relSpec c a) c, conj_relSpec, conj_idem, relSpec_relSpec]

theorem test_le_relSpec {c : C} (hn : nil ≤ c) (q : Set (α × α)) :
    τ {s | (s, s) ∈ q} ≤ relSpec c q :=
  le_relSpec ((test_le_nil _).trans hn) fun s =>
    (HTriple.test {s} {s | (s, s) ∈ q}).conseq le_rfl (by
      rintro t ⟨rfl, ht⟩
      exact ht)

theorem step_le_relSpec {c : C} {q : Set (α × α)} (h : π q ≤ c) : π q ≤ relSpec c q :=
  le_relSpec h fun _ => htriple_step fun x hx hs => by
    obtain ⟨a, b⟩ := x
    obtain rfl : a = _ := hs
    exact hx

theorem env_le_relSpec {c : C} {q : Set (α × α)} (h : ε q ≤ c) : ε q ≤ relSpec c q :=
  le_relSpec h fun _ => htriple_env fun x hx hs => by
    obtain ⟨a, b⟩ := x
    obtain rfl : a = _ := hs
    exact hx

theorem comp_relRTC_subset (r : Set (α × α)) : r ○ relRTC r ⊆ relRTC r :=
  fun _ ⟨_, h₁, h₂⟩ => Relation.ReflTransGen.head h₁ h₂

/-- Finitely many rounds of a specification meet the iterated relation. -/
theorem fiter_relSpec_le {c : C} (hc : c ⨾ c ≤ c) (hn : nil ≤ c) (r : Set (α × α)) :
    fiter (relSpec c r) ≤ relSpec c (relRTC r) := by
  refine fiter_le (sup_le ?_ ((relSpec_seq hc r _).trans (relSpec_mono_rel
    (comp_relRTC_subset r))))
  exact le_relSpec hn fun s => (HTriple.nil ({s} : Set α)).conseq le_rfl
    (Set.singleton_subset_iff.mpr Relation.ReflTransGen.refl)

/-! ### Chaos -/

theorem chaos_seq_chaos (α : Type*) [Tests C (Set α)] [SyncSteps C α] :
    (chaos : C) ⨾ chaos = chaos := by
  rw [chaos_eq_iter (α := α)]
  exact iter_seq_iter _

theorem nil_le_chaos (α : Type*) [Tests C (Set α)] [SyncSteps C α] : (nil : C) ≤ chaos := by
  rw [chaos_eq_iter (α := α)]
  exact nil_le_iter _

theorem atom_le_chaos (g r : Set (α × α)) : (atom g r : C) ≤ chaos := by
  rw [chaos_eq_iter (α := α)]
  exact (atom_mono (Set.subset_univ g) (Set.subset_univ r)).trans (le_iter_self _)

/-! ### Partial correctness -/

/-- Partial correctness: anything that does not abort, ending related by `q` if it ends. -/
def pspec (q : Set (α × α)) : C := relSpec chaos q

theorem pspec_univ : (pspec Set.univ : C) = chaos := relSpec_univ _

theorem pspec_le_chaos (q : Set (α × α)) : (pspec q : C) ≤ chaos := relSpec_le _ _

@[gcongr] theorem pspec_mono {a b : Set (α × α)} (h : a ⊆ b) : (pspec a : C) ≤ pspec b :=
  relSpec_mono_rel h

theorem pspec_seq_test (q : Set (α × α)) (p : Set α) :
    (pspec q : C) ⨾ τ p = pspec {x | x ∈ q ∧ x.2 ∈ p} := relSpec_seq_test _ _ _

theorem le_pspec {d : C} {q : Set (α × α)} (hd : d ≤ chaos)
    (h : ∀ s, HTriple {s} d (relImage q s)) : d ≤ pspec q :=
  le_relSpec hd h

theorem pspec_seq (a b : Set (α × α)) : (pspec a : C) ⨾ pspec b ≤ pspec (a ○ b) :=
  relSpec_seq (chaos_seq_chaos α).le a b

/-- Introducing sequential composition with an intermediate assertion. -/
theorem pspec_seq_assert_seq (a b : Set (α × α)) (p : Set α) :
    (pspec {x | x ∈ a ∧ x.2 ∈ p} : C) ⨾ assert p ⨾ pspec b ≤ pspec (a ○ b) := by
  rw [← pspec_seq_test, SeqAlgebra.seq_assoc (pspec a), test_seq_assert]
  exact (seq_mono_left ((seq_mono_right _ (test_le_nil p)).trans (seq_nil _).le) _).trans
    (pspec_seq a b)

theorem par_pspec_pspec (a b : Set (α × α)) : (pspec a : C) ∥ pspec b = pspec (a ∩ b) :=
  relSpec_par_relSpec (chaos_par_chaos α) a b

theorem conj_pspec_pspec (a b : Set (α × α)) : (pspec a : C) ⋒ pspec b = pspec (a ∩ b) :=
  relSpec_conj_relSpec _ a b

/-- A partial specification conjoined with one side of `∥` constrains the whole. -/
theorem par_conj_pspec (c d : C) (q : Set (α × α)) :
    c ∥ (d ⋒ pspec q) = (c ∥ d) ⋒ pspec q := by
  rw [pspec, conj_relSpec, conj_relSpec, conj_comm d, chaos_conj, conj_comm (c ∥ d), chaos_conj,
    par_relSpec]

theorem step_le_pspec (q : Set (α × α)) : (π q : C) ≤ pspec q :=
  step_le_relSpec ((step_mono (Set.subset_univ q)).trans
    ((le_sup_left : (π Set.univ : C) ≤ atom Set.univ Set.univ).trans (atom_le_chaos _ _)))

theorem env_le_pspec (q : Set (α × α)) : (ε q : C) ≤ pspec q :=
  env_le_relSpec ((env_mono (Set.subset_univ q)).trans
    ((le_sup_right : (ε Set.univ : C) ≤ atom Set.univ Set.univ).trans (atom_le_chaos _ _)))

theorem test_le_pspec (q : Set (α × α)) : (τ {s | (s, s) ∈ q} : C) ≤ pspec q :=
  test_le_relSpec (nil_le_chaos α) q

/-- Terminating at once satisfies a reflexive postcondition. -/
theorem nil_le_pspec {q : Set (α × α)} (hq : ∀ s, (s, s) ∈ q) : (nil : C) ≤ pspec q := by
  have h := test_le_pspec (C := C) q
  rwa [show {s | (s, s) ∈ q} = Set.univ from Set.eq_univ_of_forall hq, ← Set.top_eq_univ,
    test_top] at h

theorem fiter_pspec_le (r : Set (α × α)) : fiter (pspec r : C) ≤ pspec (relRTC r) :=
  fiter_relSpec_le (chaos_seq_chaos α).le (nil_le_chaos α) r

/-! ### Total correctness -/

/-- Total correctness: partial correctness, and terminating. -/
def tspec (q : Set (α × α)) : C := pspec q ⋒ terminate

/-- `⟦q⟧` (`RGAlgebra.bracketStx`). -/
@[scoped app_unexpander tspec] meta def unexpandTspec : Lean.PrettyPrinter.Unexpander
  | `($_ $q) => `(⟦$q⟧)
  | _ => throw ()

theorem tspec_eq (q : Set (α × α)) : (tspec q : C) = relSpec terminate q := by
  rw [tspec, conj_comm, pspec, conj_relSpec, conj_comm, chaos_conj]

theorem tspec_univ : (tspec Set.univ : C) = terminate := by rw [tspec_eq, relSpec_univ]

theorem tspec_le_terminate (q : Set (α × α)) : (tspec q : C) ≤ terminate := by
  rw [tspec_eq]
  exact relSpec_le _ _

theorem tspec_le_pspec (q : Set (α × α)) : (tspec q : C) ≤ pspec q := by
  rw [tspec_eq]
  exact relSpec_mono terminate_le_chaos q

@[gcongr] theorem tspec_mono {a b : Set (α × α)} (h : a ⊆ b) : (tspec a : C) ≤ tspec b := by
  rw [tspec_eq, tspec_eq]
  exact relSpec_mono_rel h

theorem tspec_seq_test (q : Set (α × α)) (p : Set α) :
    (tspec q : C) ⨾ τ p = tspec {x | x ∈ q ∧ x.2 ∈ p} := by
  rw [tspec_eq, tspec_eq, relSpec_seq_test]

/-- An initial test restricts the domain. -/
theorem test_seq_tspec_le (p : Set α) (q : Set (α × α)) :
    (τ p : C) ⨾ tspec q ≤ tspec {x | x ∈ q ∧ x.1 ∈ p} := by
  rw [tspec_eq, tspec_eq, test_seq_relSpec]
  exact test_seq_le _ _

theorem le_tspec {d : C} {q : Set (α × α)} (hd : d ≤ terminate)
    (h : ∀ s, HTriple {s} d (relImage q s)) : d ≤ tspec q := by
  rw [tspec_eq]
  exact le_relSpec hd h

theorem tspec_seq (a b : Set (α × α)) : (tspec a : C) ⨾ tspec b ≤ tspec (a ○ b) := by
  rw [tspec_eq, tspec_eq, tspec_eq]
  exact relSpec_seq terminate_seq_terminate.le a b

theorem tspec_seq_assert_seq (a b : Set (α × α)) (p : Set α) :
    (tspec {x | x ∈ a ∧ x.2 ∈ p} : C) ⨾ assert p ⨾ tspec b ≤ tspec (a ○ b) := by
  rw [← tspec_seq_test, SeqAlgebra.seq_assoc (tspec a), test_seq_assert]
  exact (seq_mono_left ((seq_mono_right _ (test_le_nil p)).trans (seq_nil _).le) _).trans
    (tspec_seq a b)

theorem par_tspec_tspec (a b : Set (α × α)) : (tspec a : C) ∥ tspec b = tspec (a ∩ b) := by
  rw [tspec_eq, tspec_eq, tspec_eq]
  exact relSpec_par_relSpec terminate_par_terminate a b

theorem conj_tspec_tspec (a b : Set (α × α)) : (tspec a : C) ⋒ tspec b = tspec (a ∩ b) := by
  rw [tspec_eq, tspec_eq, tspec_eq]
  exact relSpec_conj_relSpec _ a b

theorem tspec_par_terminate (q : Set (α × α)) : (tspec q : C) ∥ terminate = tspec q := by
  rw [tspec_eq, par_comm, par_relSpec, terminate_par_terminate]

theorem atom_le_terminate (g r : Set (α × α)) : (atom g r : C) ≤ terminate :=
  (atom_mono (Set.subset_univ g) (Set.subset_univ r)).trans ((le_fiter_self _).trans
    ((seq_nil _).symm.le.trans (seq_mono_right _
      (by rw [skip_eq (α := α)]; exact nil_le_iter _))))

theorem step_le_tspec (q : Set (α × α)) : (π q : C) ≤ tspec q := by
  rw [tspec_eq]
  exact step_le_relSpec ((step_mono (Set.subset_univ q)).trans
    ((le_sup_left : (π Set.univ : C) ≤ atom Set.univ Set.univ).trans (atom_le_terminate _ _)))

theorem env_le_tspec (q : Set (α × α)) : (ε q : C) ≤ tspec q := by
  rw [tspec_eq]
  exact env_le_relSpec ((env_mono (Set.subset_univ q)).trans
    ((le_sup_right : (ε Set.univ : C) ≤ atom Set.univ Set.univ).trans (atom_le_terminate _ _)))

theorem test_le_tspec (q : Set (α × α)) : (τ {s | (s, s) ∈ q} : C) ≤ tspec q := by
  rw [tspec_eq]
  exact test_le_relSpec nil_le_terminate q

theorem fiter_tspec_le (r : Set (α × α)) : fiter (tspec r : C) ≤ tspec (relRTC r) := by
  rw [tspec_eq, tspec_eq]
  exact fiter_relSpec_le terminate_seq_terminate.le nil_le_terminate r

end RGAlgebra
