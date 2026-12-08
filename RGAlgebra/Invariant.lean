import RGAlgebra.StateMaps

/-!
# State invariants as images of subsets

`StateMaps` relates command algebras along maps of states onto. A subset `R ⊆ σ` gives a map
that is not onto, its inclusion `↥R → σ`, and along it the same two operations: restricting a
command to runs inside `R` (`SubsetMaps.restrict`, pulling back), and extending a command on
`↥R` to `σ` (`SubsetMaps.extend`, pushing forward), its left adjoint.

The runs staying in `R`, `within R`, are then the image of all runs inside `R`,
`extend R chaos` (`SubsetMaps.extend_chaos_eq_within`). Conjoining with them, after a test for
`R`, is restricting and then extending (`SubsetMaps.test_seq_conj_within`): the interior operator
of the adjunction, as liberation is the closure operator of the adjunction along a projection.
Restricting preserves `⨾` and `∥`, so extending splits over them in one direction, and hence so
does conjoining with a state invariant (`SubsetMaps.test_seq_par_conj_within_le`,
`SubsetMaps.test_seq_seq_conj_within_le`). Nothing is assumed about `within` beyond its being
the image.

The fields are those of `StateMaps` that make sense along an inclusion, with Frobenius for `⋒`
weakened to a leading test for `R`: a command aborting at once outside `R` keeps that abort under
`⋒`, while nothing extended from `↥R` has anything there. `Obs` is an instance
(`Obs.Cmd.instSubsetMaps`).

## Main results

* `SubsetMaps.restrict_within`, `SubsetMaps.extend_chaos_eq_within` : the runs staying in `R`
  restrict to everything, and are the image of everything.
* `SubsetMaps.test_seq_conj_within` : conjoining with them after a test is restricting then
  extending.
* `SubsetMaps.extend_seq_le`, `SubsetMaps.extend_par_le` : extending splits over `⨾` and `∥`.
* `SubsetMaps.test_seq_seq_conj_within_le`, `SubsetMaps.test_seq_par_conj_within_le` : so does
  conjoining with a state invariant.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

/-- Command algebras over every state type, related along inclusions of subsets of states. -/
class SubsetMaps (K : Type → Type u) [∀ σ, RelyGuaranteeAlgebra (K σ)]
    [∀ σ, Tests (K σ) (Set σ)] [∀ σ, SyncSteps (K σ) σ] where
  /-- Restricting commands to runs inside `R`, as a map of command algebras. -/
  restrict {σ : Type} (R : Set σ) : SeqHom (K σ) (K R)
  /-- Extending commands on `R` to all states. -/
  extend {σ : Type} (R : Set σ) : K R → K σ
  gc {σ : Type} (R : Set σ) (c : K R) (d : K σ) : extend R c ≤ d ↔ c ≤ restrict R d
  restrict_step {σ : Type} (R : Set σ) (r : Set (σ × σ)) :
    restrict R (π r) = π (relPre Subtype.val r)
  restrict_env {σ : Type} (R : Set σ) (r : Set (σ × σ)) :
    restrict R (ε r) = ε (relPre Subtype.val r)
  restrict_test {σ : Type} (R : Set σ) (p : Set σ) : restrict R (τ p) = τ (Subtype.val ⁻¹' p)
  restrict_par {σ : Type} (R : Set σ) (c d : K σ) :
    restrict R (c ∥ d) = restrict R c ∥ restrict R d
  /-- Frobenius for `⋒`, from a state of `R`. -/
  extend_conj_restrict {σ : Type} (R : Set σ) (c : K R) (d : K σ) :
    extend R (c ⋒ restrict R (τ R ⨾ d)) = extend R c ⋒ (τ R ⨾ d)
  /-- A run staying in `R` lifts to a run inside `R`. -/
  within_le_extend {σ : Type} (R : Set σ) : (within R : K σ) ≤ extend R chaos

namespace SubsetMaps

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [SubsetMaps K] {σ : Type} (R : Set σ)

theorem le_restrict_extend (c : K R) : c ≤ restrict R (extend R c) := (gc R _ _).mp le_rfl

/-- Restricting preserves meets, as a right adjoint. -/
theorem restrict_sInf (S : Set (K σ)) : restrict R (sInf S) = ⨅ c ∈ S, restrict R c :=
  (GaloisConnection.u_sInf (fun c d => gc R c d) : _)

theorem restrict_iter (c : K σ) : restrict R (iter c) = iter (restrict R c) :=
  (restrict R).map_iter (restrict_sInf R) c

theorem restrict_atom (g r : Set (σ × σ)) :
    restrict R (atom g r : K σ) = atom (relPre Subtype.val g) (relPre Subtype.val r) := by
  rw [atom, (restrict R).map_sup, restrict_step, restrict_env, atom]

/-- A test for `R` holds everywhere inside `R`. -/
theorem restrict_test_self : restrict R (τ R : K σ) = nil := by
  rw [restrict_test, Subtype.coe_preimage_self]
  exact test_top

theorem restrict_test_seq (c : K σ) : restrict R (τ R ⨾ c) = restrict R c := by
  rw [(restrict R).map_seq, restrict_test_self, nil_seq]

theorem relPre_val_relOn : relPre (Subtype.val : R → σ) (relOn R) = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨x.1.2, x.2.2⟩

/-- The runs staying in `R` restrict to every run inside `R`. -/
theorem restrict_within : restrict R (within R : K σ) = chaos := by
  rw [within, restrict_test_seq, restrict_iter, restrict_atom, relPre_val_relOn, ← chaos_eq_iter]

/-- So they are the image of every run inside `R`. -/
theorem extend_chaos_eq_within : extend R (chaos : K R) = within R :=
  le_antisymm ((gc R _ _).mpr (restrict_within R).ge) (within_le_extend R)

/-- Conjoining with the runs staying in `R`, from a state of `R`, is restricting to `R` and
extending back: the interior operator of the adjunction. -/
theorem test_seq_conj_within (c : K σ) :
    (τ R ⨾ c) ⋒ within R = extend R (restrict R c) := by
  rw [← extend_chaos_eq_within, conj_comm, ← extend_conj_restrict, chaos_conj,
    restrict_test_seq]

/-- Extending splits over `⨾`, since restricting preserves it. -/
theorem extend_seq_le (c d : K R) : extend R (c ⨾ d) ≤ extend R c ⨾ extend R d :=
  (gc R _ _).mpr (by
    rw [(restrict R).map_seq]
    exact seq_mono (le_restrict_extend R c) (le_restrict_extend R d))

/-- Extending splits over `∥`, since restricting preserves it. -/
theorem extend_par_le (c d : K R) : extend R (c ∥ d) ≤ extend R c ∥ extend R d :=
  (gc R _ _).mpr (by
    rw [restrict_par]
    exact par_mono (le_restrict_extend R c) (le_restrict_extend R d))

/-- Conjoining with a state invariant splits over `⨾`, from a state of the invariant. -/
theorem test_seq_seq_conj_within_le (c d : K σ) :
    (τ R ⨾ (c ⨾ d)) ⋒ within R ≤ ((τ R ⨾ c) ⋒ within R) ⨾ ((τ R ⨾ d) ⋒ within R) := by
  rw [test_seq_conj_within, test_seq_conj_within, test_seq_conj_within, (restrict R).map_seq]
  exact extend_seq_le R _ _

/-- Conjoining with a state invariant splits over `∥`, from a state of the invariant. -/
theorem test_seq_par_conj_within_le (c d : K σ) :
    (τ R ⨾ (c ∥ d)) ⋒ within R ≤ ((τ R ⨾ c) ⋒ within R) ∥ ((τ R ⨾ d) ⋒ within R) := by
  rw [test_seq_conj_within, test_seq_conj_within, test_seq_conj_within, restrict_par]
  exact extend_par_le R _ _

end SubsetMaps

end RGAlgebra
