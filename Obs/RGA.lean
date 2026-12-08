import Obs.Run

/-!
# Commands form a rely-guarantee algebra

For observations indexed by labels (`Obs.Indexed`), commands over flagged observations of one
thread, labelled by agent, form a rely-guarantee algebra. Sequential composition is the
convolution of concatenation, `∥` is the span over pairs of threads, `⋒` is weak conjunction
for `⊑`, `skip` is chaos with every step the environment's, and `chaos` is everything that does
not abort. Runs are an instance (`Run.instIndexedObs`).

## Main results

* `Cmd.instRelyGuaranteeAlgebra` : commands form a rely-guarantee algebra.
-/

namespace Obs

namespace Cmd

open Indexed

variable {O : Type*} {P : Type → Type*} [∀ L, SeqObs O (P L)] [Indexed O P]

/-- Parallel composition is abort-strict. -/
theorem top_par' (c : Cmd (Flagged.fails (P Agent))) : par (span P) ⊤ c = ⊤ := by
  change push (rel (P := P) Agent2.merge) (pull (rel (P := P) Agent2.fst) ⊤ ⋒
    pull (rel (P := P) Agent2.snd) c) = ⊤
  rw [(gc_push_pull _).u_top, conj_comm, conj_top]
  exact push_relabel_top _

/-- Commands over observations indexed by labels form a rely-guarantee algebra. -/
noncomputable instance instRelyGuaranteeAlgebra :
    RGAlgebra.RelyGuaranteeAlgebra (Cmd (Flagged.fails (P Agent))) where
  toSeqAlgebra := instSeqAlgebra
  par := par (span P)
  conj := conj
  skip := skip
  chaos := chaos
  abort_seq := top_seq
  abort_par := top_par'
  par_assoc := par_assoc'
  par_comm := par_comm'
  skip_par := skip_par
  par_sSup c S hS := by rw [par_sSup _ c hS, sSup_image]
  conj_assoc := conj_assoc
  conj_comm := conj_comm
  conj_idem := conj_idem
  chaos_conj := chaos_conj
  conj_sSup c S hS := by rw [conj_sSup c hS, sSup_image]
  conj_abort := conj_top
  seq_par_exchange := seq_par_exchange'
  seq_conj_exchange := seq_conj_exchange
  par_conj_exchange := par_conj_exchange'

end Cmd

noncomputable example {S : Type} :
    RGAlgebra.RelyGuaranteeAlgebra (Cmd (Flagged.fails (Runs S Agent))) :=
  inferInstance

end Obs
