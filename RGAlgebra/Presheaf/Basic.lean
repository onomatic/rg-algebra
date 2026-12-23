import RGAlgebra.Within

/-!
# Commands as a presheaf over state types

The algebra describes the commands over one state type. Commands over different state types are
related along maps of states `h : σ → ρ`: a command over `ρ` is pulled back to `σ`
(`Presheaf.pull`, a map of command algebras), and a command over `σ` pushed forward to `ρ`, its
left adjoint (`Presheaf.push`). This is the presheaf layer: data refinement, hiding local state
and state invariants as images live here, over the algebra's laws.

The laws are grouped by the maps they hold along.

* Every map: pulling back takes a step, an environment step and a test to the preimage of its
  relation or predicate, commutes with `∥`, and is functorial; and Frobenius for `⋒` holds from a
  state of the image (`push_conj_pull_test`).
* Inclusions of subsets: a run staying in `R` lifts to a run of `R` (`within_le_push_chaos`).
* Maps onto: pulling back commutes with `⋒`; tests and aborts lift; every run lifts into a set of
  states meeting every fibre; and the junction laws, that a continuation whose steps lift one at
  a time lifts from where the lift of what came before ends (`push_seq_iter_le`,
  `push_seq_atom_le`).

From these, pulling back the specifications is pulling back their relations
(`pull_rgSpec`, `pull_relSpec`, `pull_rgt`); hiding commutes with `⨾` under the junction
law (`push_seq_iter`, `push_seq_iter_abort_le`); and the runs staying in `R` are the image of all
runs of `R` (`push_val_chaos`), so conjoining with them is restricting to `R` and extending back,
which splits over `⨾` and `∥` (`test_seq_seq_conj_within_le`, `test_seq_par_conj_within_le`).
The `Obs` model is an instance (`Obs.Cmd.instPresheaf`).

The rest of the layer builds on this: data refinement under a coupling (`RGAlgebra.DataRef`), of
encapsulated data structures (`RGAlgebra.Implements`) and with an explicit environment
(`RGAlgebra.ImplementsE`); coupled refinement, thread by thread (`RGAlgebra.CoupledRef`); running
a program on a larger state (`RGAlgebra.keep`); and commands of the subsystems of steps of one
state type (`RGAlgebra.Subsystems`). The algebra below needs none of it: its own splits of a
state invariant are axiomatic (`RGAlgebra.Swap.test_seq_seq_conj_within_le`).

## Main results

* `Presheaf` : command algebras over every state type, related along maps of states.
* `Presheaf.pull_rgt`, `Presheaf.pull_rgSpec`, `Presheaf.pull_relSpec` : pulling back
  specifications.
* `Presheaf.push_seq_iter`, `Presheaf.push_seq_iter_abort_le` : hiding commutes with `⨾`.
* `Presheaf.push_val_chaos` : the runs staying in `R` are the image of the runs of `R`.
* `Presheaf.test_seq_seq_conj_within_le`, `Presheaf.test_seq_par_conj_within_le` : so
  conjoining with them splits over `⨾` and `∥`.
* `Presheaf.push_pull_of_surjective`, `Presheaf.pull_le_pull_iff` : along a map onto every run
  lifts, so pulling back reflects refinement.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

/-- Command algebras over every state type, related along maps of states. -/
class Presheaf (K : Type → Type u) [∀ σ, RelyGuaranteeAlgebra (K σ)]
    [∀ σ, Tests (K σ) (Set σ)] [∀ σ, SyncSteps (K σ) σ] where
  -- Every map of states.
  /-- Pulling commands back along a map of states, as a map of command algebras. -/
  pull {σ ρ : Type} (h : σ → ρ) : SeqHom (K ρ) (K σ)
  /-- Pushing commands forward along a map of states. -/
  push {σ ρ : Type} (h : σ → ρ) : K σ → K ρ
  gc {σ ρ : Type} (h : σ → ρ) (c : K σ) (d : K ρ) : push h c ≤ d ↔ c ≤ pull h d
  pull_id {σ : Type} (c : K σ) : pull id c = c
  pull_comp {σ ρ ρ' : Type} (f : σ → ρ) (g : ρ → ρ') (c : K ρ') :
    pull (g ∘ f) c = pull f (pull g c)
  pull_step {σ ρ : Type} (h : σ → ρ) (r : Set (ρ × ρ)) : pull h (π r) = π (relPre h r)
  pull_env {σ ρ : Type} (h : σ → ρ) (r : Set (ρ × ρ)) : pull h (ε r) = ε (relPre h r)
  pull_test {σ ρ : Type} (h : σ → ρ) (p : Set ρ) : pull h (τ p) = τ (h ⁻¹' p)
  pull_par {σ ρ : Type} (h : σ → ρ) (c d : K ρ) : pull h (c ∥ d) = pull h c ∥ pull h d
  /-- Frobenius for `⋒`, from a state of the image: a command aborting at once outside the
  image keeps that abort under `⋒`, while nothing pushed forward has anything there. -/
  push_conj_pull_test {σ ρ : Type} (h : σ → ρ) (c : K σ) (d : K ρ) :
    push h (c ⋒ pull h (τ (Set.range h) ⨾ d)) = push h c ⋒ (τ (Set.range h) ⨾ d)
  -- Inclusions of subsets of states.
  /-- A run staying in `R` lifts to a run of `R`. -/
  within_le_push_chaos {σ : Type} (R : Set σ) :
    (within R : K σ) ≤ push (Subtype.val : R → σ) chaos
  -- Maps of states onto.
  pull_conj {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (c d : K ρ) :
    pull h (c ⋒ d) = pull h c ⋒ pull h d
  /-- Every run lifts into states of `R` over each state of `ρ`: runs staying in `R` push forward
  onto everything. -/
  chaos_le_push_within {σ ρ : Type} (h : σ → ρ) (R : Set σ) (hR : ∀ t, ∃ s ∈ R, h s = t) :
    (chaos : K ρ) ≤ push h (within R)
  /-- A test lifts: each state where it holds is the image of one where the lifted test does. -/
  test_image_le {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (p : Set σ) :
    (τ (h '' p) : K ρ) ≤ push h (τ p)
  /-- An abort lifts: from wherever the lift of `c` ends. -/
  push_seq_top {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (c : K σ) :
    push h c ⨾ ⊤ ≤ push h (c ⨾ ⊤)
  /-- The junction law: runs of `c` ending in `Q`, continued by steps each of which lifts from
  any state of `Q` to a step into `Q`, lift as a whole, with the lift of the continuation
  starting where that of `c` ends. -/
  push_seq_iter_le {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (Q : Set σ)
    (g r : Set (ρ × ρ)) (g' r' : Set (σ × σ))
    (hg : ∀ s ∈ Q, ∀ t', (h s, t') ∈ g → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (h s, t') ∈ r → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ r') (c : K σ) :
    push h (c ⨾ τ Q) ⨾ iter (atom g r) ≤ push h (c ⨾ τ Q ⨾ iter (atom g' r'))
  /-- The junction law for one step: a step that lifts from any state of `Q` lifts, from where
  the lift of `c` ends. -/
  push_seq_atom_le {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h) (Q : Set σ)
    (g r : Set (ρ × ρ)) (g' r' : Set (σ × σ))
    (hg : ∀ s ∈ Q, ∀ t', (h s, t') ∈ g → ∃ t, h t = t' ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (h s, t') ∈ r → ∃ t, h t = t' ∧ (s, t) ∈ r') (c : K σ) :
    push h (c ⨾ τ Q) ⨾ atom g r ≤ push h (c ⨾ τ Q ⨾ atom g' r')

namespace Presheaf

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-! ### Along every map -/

section Every

variable {σ ρ : Type} (h : σ → ρ)

/-- Pulling back preserves meets, as a right adjoint. -/
theorem pull_sInf (S : Set (K ρ)) : pull h (sInf S) = ⨅ c ∈ S, pull h c :=
  (GaloisConnection.u_sInf (fun c d => gc h c d) : _)

theorem pull_top : pull h (⊤ : K ρ) = ⊤ :=
  (GaloisConnection.u_top (fun c d => gc h c d) : _)

/-- An assertion pulls back to the assertion of the preimage. -/
theorem pull_assert (p : Set ρ) : pull h (assert p : K ρ) = assert (h ⁻¹' p) := by
  rw [assert, assert, (pull h).map_sup, (pull h).map_seq, pull_test, pull_test, pull_top,
    Set.preimage_compl]

theorem pull_iter (c : K ρ) : pull h (iter c) = iter (pull h c) :=
  (pull h).map_iter (pull_sInf h) c

theorem pull_atom (g r : Set (ρ × ρ)) :
    pull h (atom g r : K ρ) = atom (relPre h g) (relPre h r) := by
  rw [atom, (pull h).map_sup, pull_step, pull_env, atom]

theorem pull_rgSpec (r g : Set (ρ × ρ)) :
    pull h (rgSpec r g : K ρ) = rgSpec (relPre h r) (relPre h g) := by
  rw [rgSpec_eq_iter_abort, rgSpec_eq_iter_abort, pull_iter, (pull h).map_sup, pull_atom,
    (pull h).map_seq, pull_env, pull_top, relPre_compl]

theorem pull_guar (g : Set (ρ × ρ)) : pull h (guar g : K ρ) = guar (relPre h g) := by
  rw [guar, pull_rgSpec, relPre_univ, guar]

theorem pull_rely (r : Set (ρ × ρ)) : pull h (rely r : K ρ) = rely (relPre h r) := by
  rw [rely, pull_rgSpec, relPre_univ, rely]

theorem pull_chaos : pull h (chaos : K ρ) = chaos := by
  rw [chaos_eq_iter, chaos_eq_iter, pull_iter, pull_atom, relPre_univ]

theorem pull_skip : pull h (skip : K ρ) = skip := by
  rw [skip_eq, skip_eq, pull_iter, pull_env, relPre_univ]

/-- Pulling back a relational specification pulls back the relation. -/
theorem pull_relSpec (c : K ρ) (q : Set (ρ × ρ)) :
    pull h (relSpec c q) = relSpec (pull h c) (relPre h q) := by
  have hB : ∀ s, relImage (relPre h q) s = h ⁻¹' relImage q (h s) := fun _ => rfl
  rw [relSpec, (pull h).map_iSup, relSpec]
  simp only [(pull h).map_seq, pull_test, hB]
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

theorem pull_seqPow (c : K ρ) (n : ℕ) : pull h (seqPow c n) = seqPow (pull h c) n := by
  induction n with
  | zero => exact (pull h).map_nil
  | succ n ih => rw [seqPow, (pull h).map_seq, ih, seqPow]

theorem pull_fiter (c : K ρ) : pull h (fiter c) = fiter (pull h c) := by
  rw [fiter_eq_iSup, (pull h).map_iSup, fiter_eq_iSup]
  simp only [pull_seqPow]

theorem pull_terminate : pull h (terminate : K ρ) = terminate := by
  rw [terminate, (pull h).map_seq, pull_fiter, pull_atom, relPre_univ, pull_skip, terminate]

theorem pull_pspec (q : Set (ρ × ρ)) : pull h (pspec q : K ρ) = pspec (relPre h q) := by
  rw [pspec, pull_relSpec, pull_chaos, pspec]

@[gcongr] theorem push_mono {c d : K σ} (hcd : c ≤ d) : push h c ≤ push h d :=
  (gc h c _).mpr (hcd.trans ((gc h d _).mp le_rfl))

theorem gc' : GaloisConnection (push h : K σ → K ρ) (pull h) := fun c d => gc h c d

theorem le_pull_push (c : K σ) : c ≤ pull h (push h c) := (gc h _ _).mp le_rfl

theorem push_id (c : K σ) : push id c = c := by
  refine le_antisymm ((gc id c c).mpr (pull_id c).ge) ?_
  have := (gc id c (push id c)).mp le_rfl
  rwa [pull_id] at this

/-- Pushing forward along a composite is pushing forward twice. -/
theorem push_comp {ρ' : Type} (f : σ → ρ) (g : ρ → ρ') (c : K σ) :
    push (g ∘ f) c = push g (push f c) := by
  refine le_antisymm ?_ ?_
  · rw [gc, pull_comp f g]
    exact (gc f _ _).mp ((gc g _ _).mp le_rfl)
  · rw [gc, gc f, ← pull_comp f g]
    exact (gc _ _ _).mp le_rfl

/-- Pushing forward is lax for `⨾`: the two lifts need not meet at the junction. -/
theorem push_seq_le (c d : K σ) : push h (c ⨾ d) ≤ push h c ⨾ push h d := by
  rw [gc, (pull h).map_seq]
  exact seq_mono (le_pull_push h c) (le_pull_push h d)

/-- Pushing forward is lax for `∥`. -/
theorem push_par_le (c d : K σ) : push h (c ∥ d) ≤ push h c ∥ push h d := by
  rw [gc, pull_par]
  exact par_mono (le_pull_push h c) (le_pull_push h d)

theorem push_nil_le : push h (nil : K σ) ≤ nil := by
  rw [gc, (pull h).map_nil]

theorem push_atom_le {g r : Set (ρ × ρ)} {g' r' : Set (σ × σ)} (hg : g' ⊆ relPre h g)
    (hr : r' ⊆ relPre h r) : push h (atom g' r' : K σ) ≤ atom g r := by
  rw [gc, pull_atom]
  exact atom_mono hg hr

theorem push_iter_le {a : K σ} {b : K ρ} (hab : push h a ≤ b) :
    push h (iter a) ≤ iter b := by
  refine le_iter ?_
  calc push h (iter a) = push h (nil ⊔ a ⨾ iter a) := by rw [← iter_unfold]
    _ = push h nil ⊔ push h (a ⨾ iter a) := (gc' h).l_sup
    _ ≤ nil ⊔ b ⨾ push h (iter a) :=
        sup_le_sup (push_nil_le h) ((push_seq_le h _ _).trans (seq_mono_left hab _))

end Every

/-! ### Along inclusions of subsets: state invariants -/

section Subset

variable {σ : Type} (R : Set σ)

/-- A test for `R` holds everywhere inside `R`. -/
theorem pull_val_test_self : pull (Subtype.val : R → σ) (τ R : K σ) = nil := by
  rw [pull_test, Subtype.coe_preimage_self]
  exact test_top

theorem pull_val_test_seq (c : K σ) :
    pull (Subtype.val : R → σ) (τ R ⨾ c) = pull Subtype.val c := by
  rw [(pull _).map_seq, pull_val_test_self, nil_seq]

/-- The runs staying in `R` restrict to every run inside `R`. -/
theorem pull_val_within : pull (Subtype.val : R → σ) (within R : K σ) = chaos := by
  rw [within, pull_val_test_seq, pull_iter, pull_atom, relPre_val_relOn, ← chaos_eq_iter]

/-- So they are the image of every run inside `R`. -/
theorem push_val_chaos : push (Subtype.val : R → σ) (chaos : K R) = within R :=
  le_antisymm ((gc _ _ _).mpr (pull_val_within R).ge) (within_le_push_chaos R)

/-- Conjoining with the runs staying in `R`, from a state of `R`, is restricting to `R` and
extending back: the interior operator of the adjunction. -/
theorem test_seq_conj_within (c : K σ) :
    (τ R ⨾ c) ⋒ within R = push (Subtype.val : R → σ) (pull Subtype.val c) := by
  have e := push_conj_pull_test (K := K) (Subtype.val : R → σ) chaos c
  rw [Subtype.range_coe, chaos_conj, pull_val_test_seq, push_val_chaos] at e
  rw [conj_comm, ← e]

/-- Conjoining with a state invariant splits over `⨾`, from a state of the invariant. -/
theorem test_seq_seq_conj_within_le (c d : K σ) :
    (τ R ⨾ (c ⨾ d)) ⋒ within R ≤ ((τ R ⨾ c) ⋒ within R) ⨾ ((τ R ⨾ d) ⋒ within R) := by
  rw [test_seq_conj_within, test_seq_conj_within, test_seq_conj_within, (pull _).map_seq]
  exact push_seq_le _ _ _

/-- Conjoining with a state invariant splits over `∥`, from a state of the invariant. -/
theorem test_seq_par_conj_within_le (c d : K σ) :
    (τ R ⨾ (c ∥ d)) ⋒ within R ≤ ((τ R ⨾ c) ⋒ within R) ∥ ((τ R ⨾ d) ⋒ within R) := by
  rw [test_seq_conj_within, test_seq_conj_within, test_seq_conj_within, pull_par]
  exact push_par_le _ _ _

end Subset

/-! ### Along maps onto -/

section Onto

variable {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h)

include hh in
/-- Frobenius for `⋒`: every state is in the image. -/
theorem push_conj_pull (c : K σ) (d : K ρ) : push h (c ⋒ pull h d) = push h c ⋒ d := by
  have e := push_conj_pull_test h c d
  rwa [Set.range_eq_univ.mpr hh, show (τ Set.univ : K ρ) = nil from test_top, nil_seq] at e

include hh in
/-- **Along a map onto, pushing forward after pulling back is nothing**: every run lifts. -/
theorem push_pull_of_surjective (d : K ρ) : push h (pull h d) = d := by
  refine le_antisymm ((gc h _ _).mpr le_rfl) ?_
  have hc : (chaos : K ρ) ≤ push h chaos := by
    refine (chaos_le_push_within h Set.univ fun t => ?_).trans (push_mono h ?_)
    · obtain ⟨s, hs⟩ := hh t
      exact ⟨s, Set.mem_univ s, hs⟩
    · refine (within_le_iter _).trans ?_
      rw [chaos_eq_iter (α := σ)]
      exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))
  calc d = chaos ⋒ d := (chaos_conj d).symm
    _ ≤ push h chaos ⋒ d := conj_mono hc le_rfl
    _ = push h (chaos ⋒ pull h d) := (push_conj_pull h hh _ _).symm
    _ = push h (pull h d) := by rw [chaos_conj]

include hh in
/-- So pulling back along a map onto reflects refinement. -/
theorem pull_le_pull_iff {c d : K ρ} : pull h c ≤ pull h d ↔ c ≤ d :=
  ⟨fun hcd => by
    rw [← push_pull_of_surjective h hh c, gc]
    exact hcd, fun hcd => (pull h).map_mono hcd⟩

include hh in
theorem pull_tspec (q : Set (ρ × ρ)) : pull h (tspec q : K ρ) = tspec (relPre h q) := by
  rw [tspec, pull_conj h hh, pull_pspec, pull_terminate, tspec]

include hh in
/-- Pulling back a rely-guarantee specification pulls back its relations. -/
theorem pull_rgt (r g q : Set (ρ × ρ)) :
    pull h (rgt r g q : K ρ) = rgt (relPre h r) (relPre h g) (relPre h q) := by
  rw [rgt, pull_conj h hh, pull_conj h hh, pull_guar, pull_rely, pull_tspec h hh, rgt]

include hh in
theorem pull_rgp (r g q : Set (ρ × ρ)) :
    pull h (rgp r g q : K ρ) = rgp (relPre h r) (relPre h g) (relPre h q) := by
  rw [rgp, pull_conj h hh, pull_rgSpec, pull_pspec, rgp]

include hh in
/-- The junction law as an equation (Meinicke, Hayes and Jones's law (27), relative to `Q`):
hiding commutes with `⨾` when the continuation's steps lift one at a time from `Q` into `Q`,
and the hidden steps map into the visible ones. -/
theorem push_seq_iter (Q : Set σ) {g r : Set (ρ × ρ)} {g' r' : Set (σ × σ)}
    (hg : ∀ s ∈ Q, ∀ t', (h s, t') ∈ g → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (h s, t') ∈ r → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ r')
    (hg' : g' ⊆ relPre h g) (hr' : r' ⊆ relPre h r) (c : K σ) :
    push h (c ⨾ τ Q ⨾ iter (atom g' r')) = push h (c ⨾ τ Q) ⨾ iter (atom g r) :=
  le_antisymm
    ((push_seq_le h _ _).trans
      (seq_mono_right _ (push_iter_le h (push_atom_le h hg' hr'))))
    (push_seq_iter_le h hh Q g r g' r' hg hr c)

include hh in
/-- The junction law for runs that may abort after an environment step: the steps lift from `Q`
into `Q` as before, and the aborting step lifts from `Q` to anywhere. -/
theorem push_seq_iter_abort_le (Q : Set σ) {g r b : Set (ρ × ρ)} {g' r' b' : Set (σ × σ)}
    (hg : ∀ s ∈ Q, ∀ t', (h s, t') ∈ g → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (h s, t') ∈ r → ∃ t ∈ Q, h t = t' ∧ (s, t) ∈ r')
    (hb : ∀ s ∈ Q, ∀ t', (h s, t') ∈ b → ∃ t, h t = t' ∧ (s, t) ∈ b') (c : K σ) :
    push h (c ⨾ τ Q) ⨾ iter (atom g r ⊔ ε b ⨾ ⊤) ≤
      push h (c ⨾ τ Q ⨾ iter (atom g' r' ⊔ ε b' ⨾ ⊤)) := by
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
  have hlift : push h D ⨾ iter (atom g r) ≤ push h J :=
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
  have hstep : push h J ⨾ ε b ≤ push h (J ⨾ τ Q ⨾ ε b') := by
    have e := push_seq_atom_le h hh Q ∅ b ∅ b' (fun _ _ _ h => absurd h (Set.notMem_empty _))
      hb J
    rw [atom_empty, atom_empty] at e
    exact (seq_mono_left (push_mono h hJ) _).trans e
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
  calc push h D ⨾ iter (atom g r ⊔ ε b ⨾ ⊤)
      ≤ push h D ⨾ (iter (atom g r) ⨾ (nil ⊔ ε b ⨾ ⊤)) :=
        seq_mono_right _ (iter_sup_abort_le _ _)
    _ = push h D ⨾ iter (atom g r) ⊔ push h D ⨾ iter (atom g r) ⨾ ε b ⨾ ⊤ := by
        rw [← SeqAlgebra.seq_assoc, seq_sup_right, seq_nil, ← SeqAlgebra.seq_assoc]
    _ ≤ push h (D ⨾ T) := by
        refine sup_le (hlift.trans (push_mono h hT₁)) ?_
        calc push h D ⨾ iter (atom g r) ⨾ ε b ⨾ ⊤ ≤ push h J ⨾ ε b ⨾ ⊤ :=
              seq_mono_left (seq_mono_left hlift _) _
          _ ≤ push h (J ⨾ τ Q ⨾ ε b') ⨾ ⊤ := seq_mono_left hstep _
          _ ≤ push h (J ⨾ τ Q ⨾ ε b' ⨾ ⊤) := push_seq_top h hh _
          _ ≤ push h (D ⨾ T) := push_mono h hT₂

end Onto

end Presheaf

end RGAlgebra
