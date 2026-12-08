import Obs.Atomic
import RGAlgebra.Termination

/-!
# Runs tell termination from divergence

With infinite runs, commands over runs distinguish total from partial correctness: termination
(`RGAlgebra.terminate`, finitely many steps, then only environment steps) is strictly below chaos
(`Run.terminate_lt_chaos`). The witness is a run of program steps forever. It never aborts, so it
is in chaos, but every terminating run leaves all its steps to the environment from some point on
(`Run.terminate_le_evCmd`).

With finite runs only, the two were equal, so total correctness meant no more than partial
correctness there (`docs/InfiniteObservations.md`).
-/

namespace Obs

open Set SeqObs Flagged IndexedObs StepObs Cmd Indexed

namespace Run

variable {S : Type}

/-- A run that stops, or from some point on takes only environment steps. -/
def EventuallyEnv (r : Runs S Agent) : Prop :=
  match r.tail with
  | .fin _ => True
  | .inf w => ∃ n, ∀ m, n ≤ m → (w.get m).1 = .env

theorem eventuallyEnv_of_prefix {p q : Runs S Agent} (h : Prefix p q) (hq : EventuallyEnv q) :
    EventuallyEnv p := by
  obtain ⟨s, xs | w⟩ := p
  · trivial
  · rwa [h.eq_of_tgt_none (tgt_inf s w)]

/-- Commands that never abort and that, if they go on forever, eventually leave every step to
the environment. -/
def evCmd (S : Type) : Cmd (Flagged.fails (Runs S Agent)) where
  carrier := ⟨{y | y ∈ (chaos : Cmd (Flagged.fails (Runs S Agent))).carrier ∧ EventuallyEnv y.obs},
    fun y z hzy ⟨hc, he⟩ => by
      refine ⟨chaos.carrier.lower hzy hc, ?_⟩
      -- An aborting run in chaos is infinite.
      have hinf (h : y.st = .abort) : tgt y.obs = none := hc.resolve_left (not_not.mpr h)
      rcases le_iff.mp hzy with rfl | ⟨-, hp⟩ | ⟨hy, hp⟩ | ⟨-, hy, r, hzr, hyr⟩ | ⟨e, -⟩
      · exact he
      · exact eventuallyEnv_of_prefix hp he
      · rwa [← hp.eq_of_tgt_none (hinf hy)]
      · exact eventuallyEnv_of_prefix ((hyr.eq_of_tgt_none (hinf hy)) ▸ hzr) he
      · rwa [e]⟩
  fails := by
    rintro _ ⟨o, rfl⟩
    exact ⟨Or.inl (by simp), trivial⟩

/-- `skip` leaves every step to the environment. -/
theorem skip_le_evCmd : skip (P := Runs S) ≤ evCmd S := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_push.mp hx
  refine (evCmd S).carrier.lower hxy ⟨hy.imp id (tgt_map_none (P := Runs S) envOnly).mpr, ?_⟩
  obtain ⟨⟨s, xs | w⟩, st⟩ := y
  · exact True.intro
  · exact Exists.intro 0 fun m _ => rfl

/-- A step in front changes nothing about eventually leaving steps to the environment. -/
theorem atom_seq_evCmd_le :
    (RGAlgebra.atom univ univ : Cmd (Flagged.fails (Runs S Agent))) ⨾ evCmd S ≤ evCmd S := by
  rw [atom_eq_stepsCmd]
  intro x hx
  rcases mem_stepsCmd_seq.mp hx with h | ⟨s, l, t, q, st, -, hq, ⟨hc, he⟩, hx'⟩
  · exact mem_of_mem_bot _ h
  refine (evCmd S).carrier.lower hx' ⟨(mem_chaos_cat_step hq).mpr hc, ?_⟩
  obtain ⟨u, ys | w⟩ := q
  · exact True.intro
  · obtain ⟨n, hn⟩ := he
    refine Exists.intro (n + 1) fun m hm => ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact hn k (by omega)

/-- Every terminating run leaves all its steps to the environment from some point on. -/
theorem terminate_le_evCmd :
    (RGAlgebra.terminate (α := S) : Cmd (Flagged.fails (Runs S Agent))) ≤ evCmd S :=
  RGAlgebra.fiter_induct (sup_le skip_le_evCmd atom_seq_evCmd_le)

/-- Program steps forever. -/
def forever (s : S) : Flagged (Runs S Agent) := ⟨⟨s, .inf (Stream'.const (.prog, s))⟩, .done⟩

/-- Over runs, termination is strictly below chaos: a run of program steps forever never aborts,
but does not terminate. So total correctness says more than partial correctness here. -/
theorem terminate_lt_chaos [Nonempty S] :
    (RGAlgebra.terminate (α := S) : Cmd (Flagged.fails (Runs S Agent))) <
      RGAlgebra.RelyGuaranteeAlgebra.chaos := by
  refine lt_of_le_of_ne RGAlgebra.terminate_le_chaos fun e => ?_
  obtain ⟨s⟩ := ‹Nonempty S›
  have hc : forever s ∈ (chaos : Cmd (Flagged.fails (Runs S Agent))).carrier := Or.inr rfl
  have ht : forever s ∈
      (RGAlgebra.terminate (α := S) : Cmd (Flagged.fails (Runs S Agent))).carrier := e ▸ hc
  obtain ⟨n, hn⟩ := (terminate_le_evCmd ht).2
  exact absurd (hn n le_rfl) (by simp [Stream'.get_const])

end Run

end Obs
