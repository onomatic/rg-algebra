import RGAlgebra.CompRepeat
import RGAlgebra.CompPar

/-!
# Programs as commands

A program `m : Comp C β` means, as a command, its runs: those that return, whatever they return,
and those that do not (`Comp.run`). For programs built from commands, `run` is computed
construct by construct, so a statement about programs' runs is one about commands:

* running a command and then the rest is `⨾` (`run_cmd_bind`); `cmd_run`, `run_pure`, `run_bot`;
* choice is `⊔` (`run_sup`, `run_choice`), and parallel composition `∥` (`run_par`);
* discarding the result changes no run (`run_bind_pure`);
* a `repeat` loop, or one that `break`s, carrying nothing between iterations, is `iter` of an
  iteration that continues, then one that exits (`run_forIn_unit`):

      (forIn Lean.Loop.mk () f).run = iter (f () () >>= yields).run ⨾ (f () () >>= dones).run.

  A loop that never breaks exits only by diverging within an iteration, so with its runs that
  iterate forever it is `iter Y ⨾ (Y ⨾ ⊥)`, for `Y` the body.

`Comp.run_simps` is the set of these rewrites, which `coupled_vcgen` and `dr_vcgen sim` apply
before reducing a refinement between programs construct by construct.

## Main results

* `run_bind`, `run_cmd_bind`, `run_bind_pure`, `run_bot`, `run_sup`, `run_choice`.
* `run_forIn_unit`, `run_forIn_unit_ret` : a loop carrying nothing is `iter` of its continuing
  iterations, then an exiting one.
-/

namespace RGAlgebra

open SeqAlgebra

set_option linter.unusedSectionVars false

namespace Comp

variable {C : Type*} [SeqAlgebra C] {β γ : Type}

theorem run_bind (m : Comp C β) (k : β → Comp C γ) :
    (m >>= k).run = m.toProg fun b => (k b).run := by
  rw [run, toProg_bind]
  rfl

/-- Running a command, then the rest. -/
theorem run_cmd_bind (c : C) (k : Unit → Comp C γ) : (cmd c >>= k).run = c ⨾ (k ()).run := by
  rw [run_bind, toProg_cmd]
  rfl

/-- Discarding the result. -/
theorem run_bind_pure (m : Comp C β) (b : γ) : (m >>= fun _ => pure b).run = m.run := by
  simp only [run_bind, run_pure]
  rfl

theorem run_choice (m m' : Comp C β) : (choice m m').run = m.run ⊔ m'.run := by
  simp only [run_eq]
  change m.div ⊔ m'.div ⊔ ⨆ b, m.ret b ⊔ m'.ret b = _
  rw [iSup_sup_eq, sup_sup_sup_comm]

theorem run_test {P : Type*} [CompleteBooleanAlgebra P] [SeqTests C P] (p : P) :
    (test p : Comp C Unit).run = τ p :=
  cmd_run _

theorem run_step {α : Type*} [SeqTests C (Set α)] [Steps C α] (r : Set (α × α)) :
    (step r : Comp C Unit).run = π r :=
  cmd_run _

variable [AbortSeq C]

theorem run_bot : (⊥ : Comp C β).run = ⊥ := by
  rw [run_eq, bot_div]
  simp only [bot_ret, iSup_bot, sup_bot_eq]

theorem run_sup (m m' : Comp C β) : (m ⊔ m').run = m.run ⊔ m'.run := by
  simp only [run_eq, sup_div, sup_ret, iSup_sup_eq]
  rw [sup_sup_sup_comm]

/-! ### Loops carrying nothing -/

/-- Keep an iteration that continues. -/
def yields : ForInStep Unit → Comp C Unit
  | .yield _ => pure ()
  | .done _ => ⊥

/-- Keep an iteration that exits. -/
def dones : ForInStep Unit → Comp C Unit
  | .done _ => pure ()
  | .yield _ => ⊥

@[simp] theorem yields_yield (u : Unit) : (yields (.yield u) : Comp C Unit) = pure () := rfl
@[simp] theorem yields_done (u : Unit) : (yields (.done u) : Comp C Unit) = ⊥ := rfl
@[simp] theorem dones_done (u : Unit) : (dones (.done u) : Comp C Unit) = pure () := rfl
@[simp] theorem dones_yield (u : Unit) : (dones (.yield u) : Comp C Unit) = ⊥ := rfl

private theorem iSup_step (F : ForInStep Unit → C) :
    ⨆ s, F s = F (.done ()) ⊔ F (.yield ()) :=
  le_antisymm
    (iSup_le fun s => by
      rcases s with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · exact le_sup_left
      · exact le_sup_right)
    (sup_le (le_iSup F _) (le_iSup F _))

private theorem run_bind_yields (g : Comp C (ForInStep Unit)) :
    (g >>= yields).run = g.div ⊔ g.ret (.yield ()) := by
  rw [run_bind, toProg_apply, iSup_step, yields_done, yields_yield, run_bot, run_pure, ret_seq_bot,
    seq_nil, ← sup_assoc, sup_idem]

private theorem run_bind_dones (g : Comp C (ForInStep Unit)) :
    (g >>= dones).run = g.div ⊔ g.ret (.done ()) := by
  rw [run_bind, toProg_apply, iSup_step, dones_done, dones_yield, run_bot, run_pure, ret_seq_bot,
    seq_nil, sup_comm (g.ret _), ← sup_assoc, sup_idem]

/-- **A loop carrying nothing between iterations**, Lean's `repeat` with or without `break`: the
iterations that continue, then one that exits. -/
theorem run_forIn_unit (f : Unit → Unit → Comp C (ForInStep Unit)) (u : Unit) :
    (forIn Lean.Loop.mk u f).run = iter (f () u >>= yields).run ⨾ (f () u >>= dones).run := by
  cases u
  set g := f () ()
  set L := forIn Lean.Loop.mk () f
  rw [run_bind_yields, run_bind_dones]
  -- One unfolding: the loop exits, or continues and loops again.
  have hfix : L.run = (g.div ⊔ g.ret (.done ())) ⊔ (g.div ⊔ g.ret (.yield ())) ⨾ L.run := by
    conv_lhs => rw [show L = _ from forIn_loop_unfold f ()]
    rw [run_bind, toProg_apply, iSup_step, seq_sup_left, div_seq]
    change g.div ⊔ (g.ret _ ⨾ (pure () : Comp C Unit).run ⊔ g.ret _ ⨾ L.run) = _
    rw [run_pure, seq_nil, sup_assoc, sup_left_comm (g.ret (.done ())) g.div,
      ← sup_assoc g.div g.div, sup_idem]
  refine le_antisymm (iter_induct hfix.le) ?_
  rw [iter_isolate]
  refine sup_le (fiter_induct hfix.ge) ?_
  -- The runs that iterate forever, by coinduction over the loop's matrix.
  set Y := g.div ⊔ g.ret (.yield ())
  let W : Comp C (Unit ⊕ Unit) := cmd (infiter Y) >>= fun _ => ⊥
  have hWd : W.div = infiter Y := by
    change (cmd (infiter Y) >>= fun _ => (⊥ : Comp C (Unit ⊕ Unit))).div = _
    rw [cmd_bind_div, bot_div, infiter_seq]
  have hWr : ∀ r, W.ret r = infiter Y := fun r => by
    change (cmd (infiter Y) >>= fun _ => (⊥ : Comp C (Unit ⊕ Unit))).ret r = _
    rw [bind_bot_ret]
    exact infiter_seq _ _
  let Z : KEnd C (Unit ⊕ Unit) := Sum.elim (fun _ => W) fun _ => ⊥
  have hZ : Z ≤ body (loopBody f) ⨾ Z := KEnd.le_iff.mpr fun r => by
    rcases r with ⟨⟩ | ⟨⟩
    · change W ≤ (g >>= fun s => pure (stepSum s)) >>= Z
      rw [bind_assoc]
      simp only [pure_bind]
      have hd : infiter Y ≤ (g >>= fun s => Z (stepSum s)).div := by
        rw [infiter_unfold, seq_sup_left, div_seq, bind_div]
        refine sup_le_sup_left (le_iSup_of_le (.yield ()) ?_) _
        change _ ≤ g.ret _ ⨾ W.div
        rw [hWd]
      exact le_def.mpr ⟨hWd.trans_le hd, fun r => (hWr r).trans_le (hd.trans (div_le_ret _ _))⟩
    · exact bot_le
  have hW : W ≤ iter (body (loopBody f)) (.inl ()) :=
    KEnd.le_iff.mp ((le_infiter hZ).trans (infiter_le_iter _)) (.inl ())
  have hL : W >>= exits ≤ L := bind_mono hW fun _ => le_rfl
  calc infiter Y = W.div := hWd.symm
    _ ≤ (W >>= exits).div := by rw [bind_div]; exact le_sup_left
    _ ≤ (W >>= exits).run := by rw [run_eq]; exact le_sup_left
    _ ≤ L.run := run_mono hL

/-- The same by results: the iterations that continue return `yield`, the one that exits
returns `done`. -/
theorem run_forIn_unit_ret (f : Unit → Unit → Comp C (ForInStep Unit)) (u : Unit) :
    (forIn Lean.Loop.mk u f).run = iter ((f () u).ret (.yield ())) ⨾ (f () u).ret (.done ()) := by
  rw [run_forIn_unit, run_bind_yields, run_bind_dones, sup_eq_right.mpr (div_le_ret _ _),
    sup_eq_right.mpr (div_le_ret _ _)]

end Comp

end RGAlgebra
