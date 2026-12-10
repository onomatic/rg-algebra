import RGAlgebra

/-!
# Data refinement beside a device

A cell `out`, observable, and a device register `dev`, hidden, which the device advances on its
own. The caller leaves `out` alone. A block with the lens onto `out` alone would freeze `dev`
and let the caller change `out` (`block`); with an explicit environment (`blockE`), the concrete
environment is the device's steps, which change `dev` only, and the abstract one does nothing.
Writing `out` concretely implements writing it abstractly, by the retrieve function reading
`out` (`ImplementsE.of_pull`).

An assertion the coupling guarantees is discharged in a coupled refinement
(`CoupledRef.assert`): checking that the device register is in range, where the coupling says
it is, refines doing nothing.

An assertion the code before it establishes is erased from the block (`blockE_erase_assert`):
after writing `5` to `out`, padded with the device's steps, `out` is `5`, since the device never
touches it. The write's triple holds once closed under the device's rely
(`rely_conj_rawPadded_htriple`), which inside the block constrains nothing.
-/

open RGAlgebra SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps StateMaps Optics

namespace DataReifEnvExample

universe u

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K]

/-- The observable cell, first; the device register, second. -/
def outL : LawfulLens (ℕ × ℕ) ℕ where
  get s := s.1
  set s v := (v, s.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The device advances its register, and changes nothing else. -/
def device : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1}

/-- Writing `v` to `out`, concretely and abstractly. -/
def writeC (v : ℕ) : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2 = (v, x.1.2)}
def writeA (v : ℕ) : Set (ℕ × ℕ) := {x | x.2 = v}

/-- The concrete write implements the abstract one, the device running beside it and the
abstract environment doing nothing. -/
example (v : ℕ) :
    ImplementsE outL device Set.univ (π (writeC v) : K (ℕ × ℕ))
      (wholeLens ℕ) (Set.diagonal ℕ) Set.univ (π (writeA v)) := by
  refine ImplementsE.of_pull Prod.fst Prod.fst_surjective rfl ?_
  rw [(pull _ _).map_seq, pull_test, pull_conj, pull_step, envOf, envOf, pull_iter, pull_atom]
  refine seq_mono (test_mono (Set.subset_univ _)) (conj_mono (step_mono ?_) (iter_mono
    (atom_mono (Set.subset_univ _) ?_)))
  · rintro ⟨s, t⟩ (h : t = (v, s.2))
    exact congrArg Prod.fst h
  · rintro ⟨s, t⟩ (h : t.1 = s.1)
    exact h.symm

/-- An assertion the coupling guarantees is discharged: under a coupling that keeps the device
register below `256`, checking it refines doing nothing. -/
example [SubsetMaps K] :
    CoupledRef {x : (ℕ × ℕ) × ℕ | x.1.2 < 256 ∧ x.2 = x.1.1}
      (assert {s : ℕ × ℕ | s.2 < 256} : K (ℕ × ℕ)) nil :=
  CoupledRef.assert fun _ hx => hx.1

/-- Writing `5` to `out`. -/
def write5 : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2 = (5, x.1.2)}

/-- The assertion that `out` is `5`, after the write, is erased. -/
example [∀ σ, InfiniteSync (K σ) σ] (d : K (ℕ × ℕ)) :
    blockE outL device Set.univ (rawPadded (π write5) ⨾ (assert {s | s.1 = 5} ⨾ d)) ≤
      blockE outL device Set.univ (rawPadded (π write5) ⨾ d) :=
  blockE_erase_assert outL subset_rfl (rely_conj_rawPadded_htriple (fun _ _ _ => trivial)
    (fun _ hx hs => (show _ = _ from hx).trans hs)
    (htriple_step fun x (hx : x.2 = _) _ => by rw [Set.mem_ofPred_eq, hx]))

end DataReifEnvExample
