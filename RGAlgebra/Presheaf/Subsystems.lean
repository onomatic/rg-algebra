import RGAlgebra.GuarSeq

/-!
# Subsystems: commands indexed by the steps they may take

The steps a program and its environment may take form a transition system, and a pair of
relations `g r` picks out a subsystem of it: program steps in `g`, environment steps in `r`.
Each subsystem has commands of its own (`Subsystems.Sub g r`), and they are related to the
commands of the whole the way a presheaf relates its values along an inclusion:

* restricting a command to the subsystem (`Subsystems.res`) is a map of command algebras;
* including the subsystem's commands back (`Subsystems.ext`) is left adjoint to it, and
  preserves `⨾`;
* restricting and including back is conjoining the runs of the subsystem, the iterated atom
  `iter (atom g r)` (`Subsystems.ext_res`).

Then conjoining an iterated atom is a composite of maps preserving `⨾`, and distributes over
`⨾` (`Subsystems.iter_atom_conj_seq`): no splitting law, symmetry of program and environment or
infinite synchronisation. A guarantee is the subsystem with every environment step
(`Subsystems.toGuarSeq`), and a state invariant splits too
(`Subsystems.test_seq_seq_conj_within_le`). Runs are an instance (`Obs.Cmd.instSubsystems`):
the commands of a subsystem are those over the runs inside its steps.

Restricting and including back relate command algebras, so this is part of the presheaf layer
(`RGAlgebra.Presheaf`), over one state type and its subsystems of steps rather than along maps of
states. The subsystems are indexed by steps, and their images identified with iterated atoms,
using the algebra's step layer (`SyncSteps`). The splitting itself does not need steps: on
observations, any set closed under concatenation and factors has an image that splits over `⨾`
(`Obs.Subsystem.image_conj_seq`).

## Main results

* `Subsystems` : commands indexed by the subsystems of the transition system of all steps.
* `Subsystems.iter_atom_conj_seq` : conjoining a subsystem's runs distributes over `⨾`.
* `Subsystems.toGuarSeq` : so guarantees distribute over `⨾`.
* `Subsystems.test_seq_seq_conj_within_le` : so does a state invariant, from a state of it.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

/-- Commands indexed by the subsystems of the transition system of all steps: for program steps
in `g` and environment steps in `r`, the subsystem's own commands, with restriction to it and
inclusion back. -/
class Subsystems (C : Type*) (α : outParam Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] where
  /-- The commands of the subsystem with program steps in `g` and environment steps in `r`. -/
  Sub (g r : Set (α × α)) : Type u
  instSub (g r : Set (α × α)) : SeqAlgebra (Sub g r)
  /-- Restricting a command to the subsystem, as a map of command algebras. -/
  res (g r : Set (α × α)) : SeqHom C (Sub g r)
  /-- Including the subsystem's commands back. -/
  ext (g r : Set (α × α)) : Sub g r → C
  gc (g r : Set (α × α)) (c : Sub g r) (d : C) : ext g r c ≤ d ↔ c ≤ res g r d
  ext_seq (g r : Set (α × α)) (c d : Sub g r) : ext g r (c ⨾ d) = ext g r c ⨾ ext g r d
  /-- Restricting and including back is conjoining the runs of the subsystem. -/
  ext_res (g r : Set (α × α)) (c : C) : ext g r (res g r c) = iter (atom g r) ⋒ c

attribute [instance_reducible, instance] Subsystems.instSub

namespace Subsystems

variable {α : Type*} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  [Subsystems.{u} C α]

/-- Conjoining the runs of a subsystem distributes over `⨾`: restricting and including back each
preserve it. -/
theorem iter_atom_conj_seq (g r : Set (α × α)) (c d : C) :
    iter (atom g r) ⋒ (c ⨾ d) = (iter (atom g r) ⋒ c) ⨾ (iter (atom g r) ⋒ d) := by
  rw [← ext_res, ← ext_res, ← ext_res, (res g r).map_seq, ext_seq]

/-- A guarantee is the subsystem with every environment step, so it distributes over `⨾`. -/
instance (priority := 100) toGuarSeq : GuarSeq C α :=
  ⟨fun g c d => by rw [guar_eq_iter]; exact (iter_atom_conj_seq.{u} g Set.univ c d).le⟩

/-- Conjoining with a state invariant splits over `⨾`, from a state of the invariant: the runs
staying in `R` are a subsystem's behind a test for `R`, and end in `R`. -/
theorem test_seq_seq_conj_within_le (R : Set α) (c d : C) :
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
    _ ≤ τ R ⨾ ((I ⋒ c) ⨾ (I ⋒ d)) := seq_mono_right _ (iter_atom_conj_seq.{u} _ _ c d).le
    _ = (τ R ⨾ (c ⋒ I)) ⨾ (d ⋒ I) := by
        rw [conj_comm I c, conj_comm I d, SeqAlgebra.seq_assoc]
    _ = (τ R ⨾ (c ⋒ I)) ⨾ (τ R ⨾ (d ⋒ I)) := by
        rw [hend c, SeqAlgebra.seq_assoc _ (τ R), ← hend c]
    _ = ((τ R ⨾ c) ⋒ within R) ⨾ ((τ R ⨾ d) ⋒ within R) := by rw [hout, hout]

end Subsystems

end RGAlgebra
