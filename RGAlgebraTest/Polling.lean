import RGAlgebra.RGVCGen

/-!
# Polling, partially

A thread that spins until a flag is set need not exit: nothing makes the environment set the
flag. Its specification is partial (`Comp.RGPTriple`): it keeps to its guarantee forever if it
spins forever, and if it exits, the flag was set. No variant is needed; each iteration that
continues takes a step (here a stuttering step, a pause), so spinning forever is a run, not
Zeno.

Threads in parallel compose by their partial specifications, each relying on the other's
guarantee (`rgp_par_rgp_le`, `waitBoth`), and a thread that steps makes the composition step
(`rgStep_par_rgSpec`, `waitPar`).

The same proofs by `rg_vcgen`: a `while` loop is given its partial specification without a
variant, and the tactic checks that each iteration that continues steps. One that does not is
left as a condition `False`, named `progress` (`spin`). The same loop written once for any monad
(`waitWith`) has Lean's own loop, and the same proof goes through.
-/

open RGAlgebra SeqAlgebra SeqTests RelyGuaranteeAlgebra

namespace PollingExample

section Wait

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- Spin until the flag is set. -/
noncomputable def waitFlag (flag : σ → Bool) : Comp C Unit := do
  while !(← Comp.read flag) do
    Comp.pstep (Set.diagonal σ)

/-- If it exits, the flag was set; it changes nothing, whatever the environment does. -/
theorem waitFlag_spec (flag : σ → Bool) (r : Set (σ × σ)) :
    Comp.RGPTriple r (Set.diagonal σ) Set.univ (waitFlag flag : Comp C Unit)
      fun _ => {s | flag s = true} := by
  unfold waitFlag
  refine Comp.STriple.bind_pure ?_ fun _ => le_rfl
  refine Comp.RGPTriple.while_ _ (I := fun _ => Set.univ) (fun _ => ?_) ()
  refine Comp.STriple.read_bind fun v => Comp.STriple.ite (fun hv => ?_) fun hv => ?_
  · exact (Comp.STriple.pstep subset_rfl subset_rfl fun _ _ _ => trivial).bind_pure
      fun _ => le_rfl
  · refine Comp.STriple.pure ((test_le_rgp _ _ _).trans (rgp_mono ?_))
    rintro x ⟨hx, -, rfl⟩
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hv
    rw [Set.mem_ofPred_eq, hx]
    exact hv

/-- As a relational specification, for `rg_vcgen`. -/
@[rg_spec]
theorem waitFlag_le (flag : σ → Bool) (r : Set (σ × σ)) :
    (waitFlag flag : Comp C Unit) ≤
      Comp.spec fun _ => rgp r (Set.diagonal σ) {x | flag x.2 = true} := by
  have h := waitFlag_spec (C := C) flag r
  rwa [Comp.RGPTriple, Comp.STriple,
    show (τ (Set.univ : Set σ) : C) = nil from SeqTests.test_top, Comp.seqL_nil] at h

/-- By `rg_vcgen`, under a reflexive and transitive rely: the loop's specification, from an
iteration to the loop's end, is that the flag is set at the end. -/
example (flag : σ → Bool) (r : Set (σ × σ)) [SetRel.IsRefl r] [SetRel.IsTrans r] :
    Comp.RGPTriple r (Set.diagonal σ) Set.univ (waitFlag flag : Comp C Unit)
      fun _ => {s | flag s = true} := by
  unfold waitFlag
  rg_vcgen [fun _ _ => rgp r (Set.diagonal σ) {x | flag x.2 = true}] with simp_all

/-- The same loop, written once for any monad: its `while` is Lean's own loop, some solution of
its unfolding, not the loop of programs. -/
def waitWith {m : Type → Type} [Monad m] (check : m Bool) (pause : m Unit) : m Unit := do
  while !(← check) do
    pause

/-- `rg_vcgen` proves it the same way, through the loop of programs, which is above it
(`GreatestLoop.leanLoop_le_gloop`). -/
example {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ] (flag : σ → Bool)
    (r : Set (σ × σ)) [SetRel.IsRefl r] [SetRel.IsTrans r] :
    Comp.RGPTriple r (Set.diagonal σ) Set.univ
      (waitWith (Comp.read flag) (Comp.pstep (Set.diagonal σ)) : Comp C Unit)
      fun _ => {s | flag s = true} := by
  unfold waitWith
  rg_vcgen [fun _ _ => rgp r (Set.diagonal σ) {x | flag x.2 = true}] with simp_all

/-- Spinning without a pause: an iteration that continues does not step. -/
noncomputable def spin (flag : σ → Bool) : Comp C Unit := do
  while !(← Comp.read flag) do
    pure ()

/--
error: unsolved goals
case progress
σ : Type
C : Type u_1
inst✝² : RelyGuaranteeAlgebra C
inst✝¹ : Tests C (Set σ)
inst✝ : SyncSteps C σ
flag : σ → Bool
r : Set (σ × σ)
b : PUnit.{1}
⊢ False
-/
#guard_msgs in
/-- So spinning forever would be Zeno, and what is left is `False`. -/
example (flag : σ → Bool) (r : Set (σ × σ)) :
    (spin flag : Comp C Unit) ≤
      Comp.spec fun _ => rgp r (Set.diagonal σ) {x | flag x.2 = true} := by
  unfold spin
  rg_vcgen [fun _ _ => rgp r (Set.diagonal σ) {x | flag x.2 = true}] with simp_all

end Wait

section Handshake

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set (Bool × Bool))]
  [SyncSteps C (Bool × Bool)]

/-- Wait for the flag, then acknowledge: the state is the flag and the acknowledgement. -/
noncomputable def handshake : Comp C Unit := do
  waitFlag (σ := Bool × Bool) Prod.fst
  Comp.pstep {x : (Bool × Bool) × (Bool × Bool) | x.2 = (x.1.1, true)}

/-- The environment keeps the flag once set and leaves the acknowledgement alone. -/
def HandshakeRely : Set ((Bool × Bool) × (Bool × Bool)) :=
  {x | (x.1.1 = true → x.2.1 = true) ∧ x.2.2 = x.1.2}

instance : SetRel.IsRefl HandshakeRely := ⟨fun _ => ⟨id, rfl⟩⟩
instance : SetRel.IsTrans HandshakeRely :=
  ⟨fun _ _ _ ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ => ⟨fun h => h₂ (h₁ h), e₂.trans e₁⟩⟩

/-- If it ends, the flag is still set and the acknowledgement made: the rely keeps the flag
across the environment's steps around the write. -/
example :
    Comp.RGPTriple HandshakeRely
      (Set.diagonal _ ∪ {x | x.2 = (x.1.1, true)}) Set.univ (handshake : Comp C Unit)
      fun _ => {s | s.1 = true ∧ s.2 = true} := by
  unfold handshake
  refine Comp.RGPTriple.bind (q := fun _ => {s : Bool × Bool | s.1 = true}) ?_ fun _ => ?_
  · exact (waitFlag_spec Prod.fst HandshakeRely).mono_rg subset_rfl Set.subset_union_left
  · refine Comp.RGPTriple.pstep subset_rfl ?_ ?_ ?_
    · rintro ⟨a, b⟩ ⟨h, -⟩ (ha : a.1 = true)
      exact h ha
    · rintro ⟨a, b⟩ ⟨h, e⟩ ⟨ha, hb⟩
      exact ⟨h ha, e.trans hb⟩
    · rintro ⟨a, b⟩ (rfl : b = (a.1, true)) (ha : a.1 = true)
      exact ⟨ha, rfl⟩

/-- By `rg_vcgen`, with the waiting by its specification. -/
example :
    Comp.RGPTriple HandshakeRely
      (Set.diagonal _ ∪ {x | x.2 = (x.1.1, true)}) Set.univ (handshake : Comp C Unit)
      fun _ => {s | s.1 = true ∧ s.2 = true} := by
  unfold handshake
  rg_vcgen
  case guar => exact Set.subset_union_left
  case vc =>
    -- The flag, set before the write, is kept by the rely across it.
    rintro s y ⟨-, hy⟩ y₁ ⟨h₁, -⟩ _ rfl y₂ ⟨h₂, e₂⟩
    exact ⟨h₂ (h₁ hy), e₂⟩

end Handshake

section Both

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set (Bool × Bool))]
  [SyncSteps C (Bool × Bool)] [InfiniteSync C (Bool × Bool)]

/-- Wait for two flags, in parallel. -/
noncomputable def waitBoth : Comp C (Unit × Unit) :=
  Comp.par (waitFlag (σ := Bool × Bool) Prod.fst) (waitFlag Prod.snd)

/-- Partial threads in parallel, each by its partial specification: if both end, both flags
are set. -/
example (r : Set ((Bool × Bool) × (Bool × Bool))) :
    (waitBoth : Comp C (Unit × Unit)) ≤
      Comp.spec fun _ => rgp r (Set.diagonal _) {x | x.2.1 = true ∧ x.2.2 = true} := by
  unfold waitBoth
  rg_vcgen
  rintro _ _ ⟨-, h₁, h₂⟩
  exact ⟨h₁, h₂⟩

end Both

section PausePar

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]
  [InfiniteSync C σ]

/-- A pause: a stuttering step. -/
noncomputable def pause : Comp C Unit := Comp.pstep (Set.diagonal σ)

omit [InfiniteSync C σ] in
/-- A pause steps, under any rely. -/
@[rg_spec]
theorem pause_le (r : Set (σ × σ)) :
    (pause (σ := σ) : Comp C Unit) ≤ Comp.spec fun _ => rgps r (Set.diagonal σ) Set.univ :=
  Comp.cmd_le_spec ((pstep_le_rgps subset_rfl subset_rfl).trans (rgps_mono (Set.subset_univ _)))

/-- Spin until the flag is set, pausing in two threads at once. -/
noncomputable def waitPar (flag : σ → Bool) : Comp C Unit := do
  while !(← Comp.read flag) do
    let _ ← Comp.par (pause (σ := σ)) (pause (σ := σ))

/-- The iteration that continues steps only inside the parallel composition: a thread that steps
makes the composition step (`rgStep_par_rgSpec`). -/
example (flag : σ → Bool) (r : Set (σ × σ)) [SetRel.IsRefl r] [SetRel.IsTrans r] :
    Comp.RGPTriple r (Set.diagonal σ) Set.univ (waitPar flag : Comp C Unit)
      fun _ => {s | flag s = true} := by
  unfold waitPar
  rg_vcgen [fun _ _ => rgp r (Set.diagonal σ) {x | flag x.2 = true}] with simp_all

end PausePar

end PollingExample
