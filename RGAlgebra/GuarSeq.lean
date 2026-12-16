import RGAlgebra.Within
import RGAlgebra.Idle
import RGAlgebra.RGWp

/-!
# Guarantees through sequential composition

Weak conjunction does not distribute over sequential composition: the algebra gives only the lax
law `(c₀ ⋒ d₀) ⨾ (c₁ ⋒ d₁) ≤ (c₀ ⨾ c₁) ⋒ (d₀ ⨾ d₁)`. A guarantee does, in both directions:
Hayes and Meinicke's distributive law,

`guar g ⋒ (c ⨾ d) = (guar g ⋒ c) ⨾ (guar g ⋒ d)`.

The direction the algebra lacks is assumed (`GuarSeq`), as Jones's rules take it: a guarantee
constrains every step of the program, so it carries into any splitting of what the program
does. Runs have it (`Obs.Cmd.instGuarSeq`): there a guarantee is the image of the subsystem
with only the steps it allows, and images split by functoriality.

The program's steps and the environment's play symmetric parts everywhere but in `∥`, where the
environment is shared. Swapping them (`Swap`) is an automorphism of `⨾`, `⋒` and `nil` taking
`π r` to `ε r` and back, and so takes a guarantee to the environment's: a constraint on the
environment's steps (`Swap.map_guar`). So that splits too (`Swap.env_conj_seq_le`), and so does
every iterated atom, the weak conjunction of the two (`iter_atom_conj_seq`). A state invariant,
`within R`, is an iterated atom behind a test for `R` whose steps keep to `R`, so it splits
too, from a state of `R` (`Swap.test_seq_seq_conj_within_le`). The test cannot be dropped: an
abort outside `R` survives `⋒`. Runs have the swap (`Obs.Cmd.instSwap`): pull back along the
relabelling that exchanges the program and the environment. Commands indexed by the subsystems
of the transition system of all steps give all of these splits by functoriality instead, with
no swap or infinite synchronisation (`RGAlgebra.Subsystems`).

With `GuarSeq`, conjoining a guarantee is a map of command algebras (`guarHom`). Running a
program on a larger state with its steps kept within a relation is built from it, in the
presheaf layer (`RGAlgebra.keep`).

## Main results

* `GuarSeq` : a guarantee distributes over `⨾`, assumed.
* `Swap` : swapping the program's and the environment's steps, an automorphism of `⨾` and `⋒`.
* `Swap.map_guar`, `Swap.env_conj_seq_le` : the swap takes a guarantee to a constraint on the
  environment, which so splits over `⨾`.
* `iter_atom_conj_seq` : every iterated atom distributes over `⨾`.
* `Swap.test_seq_seq_conj_within_le` : so does conjoining with a state invariant, from a state
  of it, without maps between state spaces (compare
  `Presheaf.test_seq_seq_conj_within_le`).
* `guar_conj_seq` : a guarantee distributes over `⨾`.
* `guarHom` : conjoining a guarantee, as a map of command algebras.
* `guar_conj_atom` : a guarantee keeps the program steps of an atom it allows.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

/-- A guarantee distributes over sequential composition, in the direction the algebra lacks:
the steps it allows the whole, it allows each part. -/
class GuarSeq (C : Type*) (α : outParam Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] : Prop where
  guar_conj_seq_le (g : Set (α × α)) (c d : C) :
    guar g ⋒ (c ⨾ d) ≤ (guar g ⋒ c) ⨾ (guar g ⋒ d)

/-- Swapping the program's steps and the environment's: an involutive automorphism of the
order, `⨾`, `⋒` and `nil`, exchanging `π` and `ε`. Not of `∥`, where the environment is shared:
two environment steps synchronise, two program steps do not. -/
class Swap (C : Type*) (α : outParam Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] where
  /-- The swap. -/
  swap : C ≃o C
  swap_swap (c : C) : swap (swap c) = c
  swap_seq (c d : C) : swap (c ⨾ d) = swap c ⨾ swap d
  swap_conj (c d : C) : swap (c ⋒ d) = swap c ⋒ swap d
  swap_nil : swap nil = nil
  swap_step (r : Set (α × α)) : swap (π r) = ε r
  swap_env (r : Set (α × α)) : swap (ε r) = π r

namespace Swap

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  [Swap C α]

theorem swap_atom (g r : Set (α × α)) : swap (atom g r : C) = atom r g := by
  rw [atom, OrderIso.map_sup, swap_step, swap_env, atom, sup_comm]

theorem swap_iter_le (c : C) : swap (iter c) ≤ iter (swap c) := by
  refine le_iter ?_
  conv_lhs => rw [iter_unfold, OrderIso.map_sup, swap_seq, swap_nil]

theorem swap_iter (c : C) : swap (iter c) = iter (swap c) := by
  refine le_antisymm (swap_iter_le c) ?_
  have h := swap_iter_le (swap c)
  rw [swap_swap] at h
  calc iter (swap c) = swap (swap (iter (swap c))) := (swap_swap _).symm
    _ ≤ swap (iter c) := (swap (α := α)).monotone h

/-- The swap of a guarantee is the same constraint on the environment's steps. -/
theorem map_guar (g : Set (α × α)) : swap (guar g : C) = iter (atom Set.univ g) := by
  rw [guar_eq_iter, swap_iter, swap_atom]

/-- A constraint on the environment's steps splits over `⨾`: the swap of `GuarSeq`. -/
theorem env_conj_seq_le [GuarSeq C α] (r : Set (α × α)) (c d : C) :
    iter (atom Set.univ r) ⋒ (c ⨾ d) ≤
      (iter (atom Set.univ r) ⋒ c) ⨾ (iter (atom Set.univ r) ⋒ d) := by
  rw [← (swap (α := α)).le_iff_le, swap_conj, swap_seq, swap_seq, swap_conj, swap_conj,
    ← map_guar, swap_swap]
  exact GuarSeq.guar_conj_seq_le r _ _

end Swap

section Split

variable {C : Type*} [RelyGuaranteeAlgebra C]

/-- The weak conjunction of two commands that split over `⨾` splits. -/
theorem conj_seq_split {A B : C} (hA : ∀ c d : C, A ⋒ (c ⨾ d) ≤ (A ⋒ c) ⨾ (A ⋒ d))
    (hB : ∀ c d : C, B ⋒ (c ⨾ d) ≤ (B ⋒ c) ⨾ (B ⋒ d)) (c d : C) :
    (A ⋒ B) ⋒ (c ⨾ d) ≤ ((A ⋒ B) ⋒ c) ⨾ ((A ⋒ B) ⋒ d) := by
  rw [conj_assoc, conj_assoc, conj_assoc]
  exact (conj_mono_right A (hB c d)).trans (hA _ _)

end Split

section IterAtom

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  [GuarSeq C α] [Swap C α] [InfiniteSync C α]

/-- Iterated atoms distribute over `⨾`: guarantees, environment constraints, chaos. An iterated
atom is the weak conjunction of a guarantee and an environment constraint. -/
theorem iter_atom_conj_seq (g r : Set (α × α)) (c d : C) :
    iter (atom g r) ⋒ (c ⨾ d) = (iter (atom g r) ⋒ c) ⨾ (iter (atom g r) ⋒ d) := by
  refine le_antisymm ?_ ((conj_seq_le _ _ _ _).trans (conj_mono (iter_seq_iter _).le le_rfl))
  have e : (iter (atom g r) : C) = guar g ⋒ iter (atom Set.univ r) := by
    rw [guar_eq_iter, iter_atom_conj_iter, atom_conj_atom, Set.inter_univ, Set.univ_inter]
  rw [e]
  exact conj_seq_split (GuarSeq.guar_conj_seq_le g) (Swap.env_conj_seq_le r) c d

/-- Conjoining with a state invariant splits over `⨾`, from a state of the invariant: the runs
staying in `R` are an iterated atom behind a test for `R`, and end in `R`. -/
theorem Swap.test_seq_seq_conj_within_le (R : Set α) (c d : C) :
    (τ R ⨾ (c ⨾ d)) ⋒ within R ≤ ((τ R ⨾ c) ⋒ within R) ⨾ ((τ R ⨾ d) ⋒ within R) := by
  set I : C := iter (atom (relOn R) (relOn R))
  -- A test in front of both sides comes out.
  have hout (x : C) : (τ R ⨾ x) ⋒ within R = τ R ⨾ (x ⋒ I) := by
    rw [show (within R : C) = τ R ⨾ I from rfl, Tests.test_seq_conj]
  -- From a state of `R`, the invariant ends in `R`.
  have hend (x : C) : τ R ⨾ (x ⋒ I) = (τ R ⨾ (x ⋒ I)) ⨾ τ R := by
    rw [← hout, ← conj_seq_test, within_seq_test]
  calc (τ R ⨾ (c ⨾ d)) ⋒ within R
      = τ R ⨾ (I ⋒ (c ⨾ d)) := by rw [hout, conj_comm]
    _ ≤ τ R ⨾ ((I ⋒ c) ⨾ (I ⋒ d)) := seq_mono_right _ (iter_atom_conj_seq _ _ c d).le
    _ = (τ R ⨾ (c ⋒ I)) ⨾ (d ⋒ I) := by
        rw [conj_comm I c, conj_comm I d, SeqAlgebra.seq_assoc]
    _ = (τ R ⨾ (c ⋒ I)) ⨾ (τ R ⨾ (d ⋒ I)) := by
        rw [hend c, SeqAlgebra.seq_assoc _ (τ R), ← hend c]
    _ = ((τ R ⨾ c) ⋒ within R) ⨾ ((τ R ⨾ d) ⋒ within R) := by rw [hout, hout]

end IterAtom

section Guar

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

theorem guar_conj_nil (g : Set (α × α)) : (guar g : C) ⋒ nil = nil := by
  rw [guar_unfold, conj_sup_left, conj_comm (atom g Set.univ ⨾ guar g), nil_conj_atom,
    conj_nil_nil, sup_bot_eq]

/-- A guarantee keeps the program steps of an atom it allows, and then goes on beside what
follows. -/
theorem guar_conj_atom_seq (g D R : Set (α × α)) (c : C) :
    guar g ⋒ (atom D R ⨾ c) = atom (g ∩ D) R ⨾ (guar g ⋒ c) := by
  conv_lhs => rw [guar_unfold]
  rw [conj_sup_left, nil_conj_atom, bot_sup_eq, atom_conj_sync, atom_conj_atom, Set.univ_inter]

theorem guar_conj_atom (g D R : Set (α × α)) : (guar g : C) ⋒ atom D R = atom (g ∩ D) R := by
  rw [← seq_nil (atom D R : C), guar_conj_atom_seq, guar_conj_nil, seq_nil]

theorem guar_conj_step (g D : Set (α × α)) : (guar g : C) ⋒ π D = π (g ∩ D) := by
  rw [← atom_step, guar_conj_atom, atom_step]

theorem guar_conj_bot (g : Set (α × α)) : (guar g : C) ⋒ ⊥ = ⊥ :=
  conj_bot_of_le_chaos (guar_le_chaos g)

variable [GuarSeq C α]

/-- A guarantee distributes over sequential composition. -/
theorem guar_conj_seq (g : Set (α × α)) (c d : C) :
    guar g ⋒ (c ⨾ d) = (guar g ⋒ c) ⨾ (guar g ⋒ d) :=
  le_antisymm (GuarSeq.guar_conj_seq_le g c d)
    ((conj_seq_le _ _ _ _).trans (conj_mono (guar_seq_guar g) le_rfl))

/-- Conjoining a guarantee, as a map of command algebras. -/
noncomputable def guarHom (g : Set (α × α)) : SeqHom C C where
  toFun c := guar g ⋒ c
  map_sSup' S := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [guar_conj_bot]
    · exact conj_sSup _ hS
  map_seq' := guar_conj_seq g
  map_nil' := guar_conj_nil g

theorem guarHom_apply (g : Set (α × α)) (c : C) : guarHom g c = guar g ⋒ c :=
  rfl

/-- Idling by steps of `D` under a guarantee idles, when the program steps of `D` that the
guarantee allows change nothing. -/
theorem guar_conj_fiter_seq_skip_le {g D : Set (α × α)} (hD : g ∩ D ⊆ Set.diagonal α) :
    guar g ⋒ (fiter (atom D Set.univ) ⨾ skip) ≤ (idle : C) := by
  rw [← guarHom_apply, (guarHom g).map_seq, (guarHom g).map_fiter, guarHom_apply,
    guarHom_apply, guar_conj_atom]
  exact seq_mono (fiter_mono (atom_mono hD le_rfl)) (guar_conj_le g skip)

/-- A step between stretches of idling by steps of `D`, under a guarantee, is a padded step of
what the guarantee allows. -/
theorem guar_conj_pstep_le {g D : Set (α × α)} (hD : g ∩ D ⊆ Set.diagonal α) (w : Set (α × α)) :
    guar g ⋒ ((fiter (atom D Set.univ) ⨾ skip) ⨾ π w ⨾ (fiter (atom D Set.univ) ⨾ skip)) ≤
      (pstep (g ∩ w) : C) := by
  rw [← guarHom_apply, (guarHom g).map_seq, (guarHom g).map_seq]
  simp only [guarHom_apply, guar_conj_step]
  exact seq_mono (seq_mono (guar_conj_fiter_seq_skip_le hD) le_rfl)
    (guar_conj_fiter_seq_skip_le hD)

end Guar

end RGAlgebra
