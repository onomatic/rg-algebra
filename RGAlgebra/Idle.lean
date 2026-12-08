import RGAlgebra.Termination
import RGAlgebra.Trading
import RGAlgebra.IterSync
import RGAlgebra.CompPar

/-!
# Idling and padded steps

Following `Programming/Idle.thy` of the Isabelle rg-algebra development.

Parallel composition is synchronous: both threads see every step, each as its own or the
environment's. So a thread that takes exactly one program step admits no environment step, and
two such threads in parallel are magic (`par_step_step`). Statements are padded with idling
(`idle`): finitely many program steps that change nothing, among environment steps, then only
environment steps. Isabelle defines it as `guar Id ⋒ term`; here it is its `idle_def2`, the
form of `terminate` with program steps restricted to the identity.

Idling is a guarantee of the identity (`idle_le_guar`), idles twice is idling once
(`idle_seq_idle`), and two threads idling in parallel idle (`idle_par_idle`). A padded step
(`pstep`) idles, takes a step, and idles. It guarantees its step or the identity
(`pstep_le_guar`), and two padded steps in parallel interleave (`step_seq_step_le_pstep_par`).
Under a rely, a padded step ends related by rely steps, its step and rely steps
(`pstep_le_rely_pspec`), and it terminates (`pstep_le_terminate`). As programs, `Comp.pstep`
runs a padded step, and `Comp.idle` idles.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

set_option linter.unusedSectionVars false

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-! ### Idling -/

/-- Idling: finitely many program steps that change nothing, among environment steps, then only
environment steps. -/
def idle : C := fiter (atom (Set.diagonal α) Set.univ : C) ⨾ skip

/-- Finitely many rounds of environment steps and a stuttering program step, then environment
steps. -/
theorem idle_eq : (idle : C) = fiter (skip ⨾ π (Set.diagonal α)) ⨾ skip := by
  rw [idle, atom, sup_comm, skip_eq (α := α), fiter_sup_seq_iter, fiter_leapfrog]

theorem nil_le_skip (α : Type*) [Tests C (Set α)] [SyncSteps C α] : (nil : C) ≤ skip := by
  rw [← test_top (C := C) (P := Set α)]
  exact test_le_skip _

theorem skip_le_idle : (skip : C) ≤ idle :=
  (nil_seq skip).symm.le.trans (seq_mono_left (nil_le_fiter _) _)

theorem nil_le_idle : (nil : C) ≤ idle :=
  (nil_le_skip α).trans skip_le_idle

theorem env_le_idle : (ε Set.univ : C) ≤ idle :=
  calc (ε Set.univ : C) ≤ fiter (atom (Set.diagonal α) Set.univ) :=
        (le_sup_right : (ε Set.univ : C) ≤ atom _ _).trans (le_fiter_self _)
    _ = fiter (atom (Set.diagonal α) Set.univ) ⨾ nil := (seq_nil _).symm
    _ ≤ idle := seq_mono_right _ (nil_le_skip α)

theorem idle_le_terminate : (idle : C) ≤ terminate :=
  seq_mono_left (fiter_mono (atom_mono (Set.subset_univ _) le_rfl)) _

theorem idle_le_chaos : (idle : C) ≤ chaos :=
  idle_le_terminate.trans terminate_le_chaos

/-- Idling only takes program steps that change nothing. -/
theorem idle_le_guar : (idle : C) ≤ guar (Set.diagonal α) := by
  rw [guar_eq_iter, idle, skip_eq (α := α)]
  calc fiter (atom (Set.diagonal α) Set.univ) ⨾ iter (ε Set.univ) ≤
        iter (atom (Set.diagonal α) Set.univ) ⨾ iter (atom (Set.diagonal α) Set.univ : C) :=
        seq_mono (fiter_le_iter _) (iter_mono le_sup_right)
    _ = iter (atom (Set.diagonal α) Set.univ) := iter_seq_iter _

theorem idle_seq_idle : (idle : C) ⨾ idle = idle := by
  rw [idle_eq]
  exact fiter_skip_step_seq _

theorem idle_par_idle : (idle : C) ∥ idle = idle := by
  rw [idle_eq]
  exact fiter_skip_step_par _

/-! ### Padded steps -/

/-- A padded step: idle, take a step in `r`, idle. -/
def pstep (r : Set (α × α)) : C := idle ⨾ π r ⨾ idle

/-- A padded step takes its step or changes nothing. -/
theorem pstep_le_guar (r : Set (α × α)) : (pstep r : C) ≤ guar (Set.diagonal α ∪ r) := by
  have hG : (guar (Set.diagonal α ∪ r) : C) ⨾ guar (Set.diagonal α ∪ r) ≤
      guar (Set.diagonal α ∪ r) := rgSpec_seq _ _
  have hi : (idle : C) ≤ guar (Set.diagonal α ∪ r) :=
    idle_le_guar.trans (rgSpec_mono subset_rfl Set.subset_union_left)
  have hs : (π r : C) ≤ guar (Set.diagonal α ∪ r) := by
    rw [guar_eq_iter]
    exact ((step_mono Set.subset_union_right).trans le_sup_left).trans (le_iter_self _)
  exact (seq_mono (seq_mono hi hs) hi).trans ((seq_mono_left hG _).trans hG)

theorem step_seq_env_le_pstep (r : Set (α × α)) : (π r ⨾ ε Set.univ : C) ≤ pstep r :=
  calc (π r ⨾ ε Set.univ : C) = nil ⨾ π r ⨾ ε Set.univ := by rw [nil_seq]
    _ ≤ idle ⨾ π r ⨾ idle := seq_mono (seq_mono_left nil_le_idle _) env_le_idle

theorem env_seq_step_le_pstep (r : Set (α × α)) : (ε Set.univ ⨾ π r : C) ≤ pstep r :=
  calc (ε Set.univ ⨾ π r : C) = ε Set.univ ⨾ π r ⨾ nil := by rw [seq_nil]
    _ ≤ idle ⨾ π r ⨾ idle := seq_mono (seq_mono_left env_le_idle _) nil_le_idle

/-- Two padded steps in parallel interleave: either may go first, the other thread seeing it as
an environment step. -/
theorem step_seq_step_le_pstep_par (r s : Set (α × α)) :
    (π r ⨾ π s : C) ≤ pstep r ∥ pstep s :=
  calc (π r ⨾ π s : C) = (π r ∥ ε Set.univ) ⨾ (ε Set.univ ∥ π s) := by
        rw [par_step_env, RelyGuaranteeAlgebra.par_comm (ε _), par_step_env, Set.inter_univ,
          Set.inter_univ]
    _ ≤ (π r ⨾ ε Set.univ) ∥ (ε Set.univ ⨾ π s) := seq_par_exchange _ _ _ _
    _ ≤ pstep r ∥ pstep s :=
        RGAlgebra.par_mono (step_seq_env_le_pstep r) (env_seq_step_le_pstep s)

/-! ### Padded steps under a rely -/

/-- A single program step satisfies any rely: it stops after one step of its own. -/
theorem step_le_rely (R r : Set (α × α)) : (π r : C) ≤ rely R :=
  calc (π r : C) = π r ⨾ nil := (seq_nil _).symm
    _ ≤ atom Set.univ R ⨾ rely R :=
        seq_mono ((step_mono (Set.subset_univ r)).trans le_sup_left) (nil_le_rgSpec _ _)
    _ ≤ rely R := by
        conv_rhs => rw [rely, rgSpec_unfold]
        exact le_sup_of_le_left le_sup_right

theorem step_le_rely_pspec (R r : Set (α × α)) : (π r : C) ≤ rely R ⋒ pspec r :=
  le_conj (step_le_rely R r) (step_le_pspec r)

/-- Idling under a rely ends related by rely steps and stuttering. -/
theorem idle_le_rely_pspec (R : Set (α × α)) :
    (idle : C) ≤ rely R ⋒ pspec (relRTC (R ∪ Set.diagonal α)) :=
  idle_le_guar.trans ((rgSpec_mono (Set.subset_univ R) subset_rfl).trans
    (rgSpec_le_rely_conj_pspec R _))

/-- Under a rely, a padded step ends related by rely steps, its step, and rely steps. -/
theorem pstep_le_rely_pspec (R r : Set (α × α)) :
    (pstep r : C) ≤ rely R ⋒ pspec (relRTC (R ∪ Set.diagonal α) ○ r ○
      relRTC (R ∪ Set.diagonal α)) := by
  have hR : (rely R : C) ⨾ rely R ≤ rely R := rgSpec_seq _ _
  calc (pstep r : C) = idle ⨾ π r ⨾ idle := rfl
    _ ≤ (rely R ⋒ pspec (relRTC (R ∪ Set.diagonal α))) ⨾ (rely R ⋒ pspec r) ⨾
          (rely R ⋒ pspec (relRTC (R ∪ Set.diagonal α))) :=
        seq_mono (seq_mono (idle_le_rely_pspec R) (step_le_rely_pspec R r)) (idle_le_rely_pspec R)
    _ ≤ (rely R ⋒ pspec (relRTC (R ∪ Set.diagonal α) ○ r)) ⨾
          (rely R ⋒ pspec (relRTC (R ∪ Set.diagonal α))) :=
        seq_mono_left ((conj_seq_le _ _ _ _).trans (conj_mono hR (pspec_seq _ _))) _
    _ ≤ _ := (conj_seq_le _ _ _ _).trans (conj_mono hR (pspec_seq _ _))

/-! ### Termination -/

theorem step_le_terminate (r : Set (α × α)) : (π r : C) ≤ terminate :=
  calc (π r : C) ≤ fiter (atom Set.univ Set.univ) :=
        ((step_mono (Set.subset_univ r)).trans le_sup_left).trans (le_fiter_self _)
    _ = fiter (atom Set.univ Set.univ) ⨾ nil := (seq_nil _).symm
    _ ≤ terminate := seq_mono_right _ (nil_le_skip α)

theorem pstep_le_terminate (r : Set (α × α)) : (pstep r : C) ≤ terminate :=
  (seq_mono (seq_mono idle_le_terminate (step_le_terminate r)) idle_le_terminate).trans
    (by rw [terminate_seq_terminate, terminate_seq_terminate])

namespace Comp

/-- Idle. -/
def idle : Comp C Unit := cmd (RGAlgebra.idle (α := α))

/-- Run a padded step. -/
def pstep (r : Set (α × α)) : Comp C Unit := cmd (RGAlgebra.pstep r)

/-- Two padded steps run in parallel include either order. -/
theorem step_seq_step_le_par_pstep (r s : Set (α × α)) :
    (π r ⨾ π s : C) ≤ (par (pstep r) (pstep s)).ret ((), ()) :=
  le_sup_of_le_right (step_seq_step_le_pstep_par r s)

end Comp

end RGAlgebra
