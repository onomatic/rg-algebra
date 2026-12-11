import Obs.Atomic
import RGAlgebra.Feasible

/-!
# Runs as commands, and what they show is feasible

A run, its initial state and then its steps, each by an agent to a new state, is a command built
from tests and atomic steps (`runCmd`, and `infRunCmd` for an infinite run, by coinduction).
These are the witnesses of `RGAlgebra.Feasible`: to show that `c` can terminate, or run forever,
exhibit a run that is genuine in `c` (`RGAlgebra.Genuine`): `c` allows it, proved by refinement
(`runCmd_le_test_seq`, `runCmd_cons_le`, `runCmd_append_le`, …), and does not abort along it
(`genuine_runCmd_rgSpec` for a rely-guarantee specification, `RGAlgebra.genuine_of_le_chaos`
for a command that never aborts, and the rules of `RGAlgebra.Feasible` for the rest).

That a single run is feasible is a fact about the model, proved here for runs
(`feasible_runCmd`, `feasibleForever_infRunCmd`): a completed run terminates, and an infinite run
is not finite. Below a command, a run is its completed observation (`runCmd_le_iff`), so a
witness found by looking at observations is a refinement.

## Main definitions

* `Agent.cmd l r` : a step by `l` between states related by `r`.
* `runCmd s xs`, `infRunCmd s w` : a finite run, an infinite one.
* `StepsIn G E s xs`, `InfStepsIn G E s w` : each step is the program's in `G` or the
  environment's in `E`.

## Main results

* `runCmd_le_iter`, `infRunCmd_le_iter` : a run whose steps are in `G` and `E` is below
  `iter (atom G E)`, so genuine in `rgSpec r g` when `G ⊆ g` and `E ⊆ r`
  (`genuine_runCmd_rgSpec`, `genuine_infRunCmd_rgSpec`).
* `feasible_of_genuine_runCmd` : a command with a genuine finite run can terminate.
* `feasibleForever_of_genuine_infRunCmd` : a command with a genuine infinite run can run
  forever.
* `runCmd_le_iff` : a run is below a command exactly when its completed observation is in it.
-/

namespace Obs

open Set RGAlgebra SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

/-! ### Runs as commands, in any algebra -/

section Algebra

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- A step by an agent, between states related by `r`. -/
def Agent.cmd : Agent → Set (α × α) → C
  | .prog => π
  | .env => ε

/-- The relation for an agent's steps: `G` for the program's, `E` for the environment's. -/
def Agent.rel (G E : Set (α × α)) : Agent → Set (α × α)
  | .prog => G
  | .env => E

@[gcongr] theorem Agent.cmd_mono (l : Agent) {r r' : Set (α × α)} (h : r ⊆ r') :
    (l.cmd r : C) ≤ l.cmd r' := by
  cases l
  · exact step_mono h
  · exact env_mono h

theorem Agent.cmd_le_atom {l : Agent} {r G E : Set (α × α)} (h : r ⊆ l.rel G E) :
    (l.cmd r : C) ≤ atom G E := by
  cases l
  · exact (step_mono h).trans le_sup_left
  · exact (env_mono h).trans le_sup_right

theorem Agent.rel_univ (l : Agent) : l.rel (univ : Set (α × α)) univ = univ := by
  cases l <;> rfl

/-- A finite run from `s`: each step by its agent, to the state given. -/
def runCmd (s : α) : List (Agent × α) → C
  | [] => τ {s}
  | (l, t) :: xs => τ {s} ⨾ (l.cmd {(s, t)} ⨾ runCmd t xs)

/-- Each step of a run is the program's in `G` or the environment's in `E`. -/
def StepsIn (G E : Set (α × α)) : α → List (Agent × α) → Prop
  | _, [] => True
  | s, (l, t) :: xs => (s, t) ∈ l.rel G E ∧ StepsIn G E t xs

theorem stepsIn_univ (s : α) (xs : List (Agent × α)) : StepsIn univ univ s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih => exact ⟨by rw [Agent.rel_univ]; trivial, ih _⟩

theorem test_seq_runCmd (s : α) (xs : List (Agent × α)) :
    τ {s} ⨾ (runCmd s xs : C) = runCmd s xs := by
  cases xs with
  | nil => exact test_idem _
  | cons x xs => rw [runCmd, ← SeqAlgebra.seq_assoc, test_idem]

@[simp] theorem endOf_nil (s : α) : Run.endOf s ([] : List (Agent × α)) = s := rfl

theorem endOf_cons (s : α) (l : Agent) (t : α) (xs : List (Agent × α)) :
    Run.endOf s ((l, t) :: xs) = Run.endOf t xs := by
  rw [show (l, t) :: xs = [(l, t)] ++ xs from rfl, Run.endOf_append]
  rfl

/-- A run ends where its last step does. -/
theorem runCmd_seq_test_endOf (s : α) (xs : List (Agent × α)) :
    (runCmd s xs : C) ⨾ τ {Run.endOf s xs} = runCmd s xs := by
  induction xs generalizing s with
  | nil => exact test_idem _
  | cons x xs ih =>
    obtain ⟨l, t⟩ := x
    rw [endOf_cons, runCmd, SeqAlgebra.seq_assoc, SeqAlgebra.seq_assoc, ih]

/-- A run continued from where it ends. -/
theorem runCmd_append (s : α) (xs ys : List (Agent × α)) :
    (runCmd s (xs ++ ys) : C) = runCmd s xs ⨾ runCmd (Run.endOf s xs) ys := by
  induction xs generalizing s with
  | nil => exact (test_seq_runCmd s ys).symm
  | cons x xs ih =>
    obtain ⟨l, t⟩ := x
    rw [List.cons_append, runCmd, runCmd, ih, endOf_cons, SeqAlgebra.seq_assoc,
      SeqAlgebra.seq_assoc]

theorem runCmd_le_iter {G E : Set (α × α)} {s : α} {xs : List (Agent × α)} (h : StepsIn G E s xs) :
    (runCmd s xs : C) ≤ iter (atom G E) := by
  induction xs generalizing s with
  | nil => exact (test_le_nil _).trans (nil_le_iter _)
  | cons x xs ih =>
    obtain ⟨l, t⟩ := x
    calc (runCmd s ((l, t) :: xs) : C) ≤ nil ⨾ (atom G E ⨾ iter (atom G E)) :=
          seq_mono (test_le_nil _)
            (seq_mono (Agent.cmd_le_atom (singleton_subset_iff.mpr h.1)) (ih h.2))
      _ = atom G E ⨾ iter (atom G E) := nil_seq _
      _ ≤ iter (atom G E) := le_sup_right.trans (iter_unfold _).ge

theorem runCmd_le_chaos (s : α) (xs : List (Agent × α)) : (runCmd s xs : C) ≤ chaos :=
  (runCmd_le_iter (stepsIn_univ s xs)).trans (iter_atom_le_chaos _ _)

/-- A run is genuine in a rely-guarantee specification whose guarantee has its program steps
and whose rely has its environment steps. -/
theorem genuine_runCmd_rgSpec {r g G E : Set (α × α)} (hG : G ⊆ g) (hE : E ⊆ r) {s : α}
    {xs : List (Agent × α)} (h : StepsIn G E s xs) : Genuine (rgSpec r g : C) (runCmd s xs) :=
  genuine_rgSpec hG hE (runCmd_le_iter h)

/-- A rely aborts nowhere along a run whose environment steps it relies on. -/
theorem noAbortOn_rely_runCmd {r E : Set (α × α)} (hE : E ⊆ r) {s : α}
    {xs : List (Agent × α)} (h : StepsIn univ E s xs) : NoAbortOn (rely r : C) (runCmd s xs) :=
  noAbortOn_rely hE (runCmd_le_iter h)

/-! #### A run below a command -/

theorem runCmd_nil_le_nil (s : α) : (runCmd s [] : C) ≤ nil := test_le_nil _

theorem runCmd_le_test_seq {p : Set α} {s : α} {xs : List (Agent × α)} {c : C} (hs : s ∈ p)
    (h : runCmd s xs ≤ c) : runCmd s xs ≤ τ p ⨾ c :=
  calc (runCmd s xs : C) = τ {s} ⨾ runCmd s xs := (test_seq_runCmd s xs).symm
    _ ≤ τ p ⨾ c := seq_mono (test_mono (singleton_subset_iff.mpr hs)) h

theorem runCmd_le_seq_test {q : Set α} {s : α} {xs : List (Agent × α)} {c : C}
    (he : Run.endOf s xs ∈ q) (h : runCmd s xs ≤ c) : runCmd s xs ≤ c ⨾ τ q :=
  calc (runCmd s xs : C) = runCmd s xs ⨾ τ {Run.endOf s xs} := (runCmd_seq_test_endOf s xs).symm
    _ ≤ c ⨾ τ q := seq_mono h (test_mono (singleton_subset_iff.mpr he))

theorem runCmd_cons_le {l : Agent} {r : Set (α × α)} {s t : α} {xs : List (Agent × α)} {c : C}
    (hst : (s, t) ∈ r) (h : runCmd t xs ≤ c) : runCmd s ((l, t) :: xs) ≤ l.cmd r ⨾ c :=
  calc (runCmd s ((l, t) :: xs) : C) ≤ nil ⨾ (l.cmd r ⨾ c) :=
        seq_mono (test_le_nil _) (seq_mono (l.cmd_mono (singleton_subset_iff.mpr hst)) h)
    _ = l.cmd r ⨾ c := nil_seq _

theorem runCmd_single_le {l : Agent} {r : Set (α × α)} {s t : α} (hst : (s, t) ∈ r) :
    (runCmd s [(l, t)] : C) ≤ l.cmd r :=
  (runCmd_cons_le hst (runCmd_nil_le_nil t)).trans_eq (seq_nil _)

theorem runCmd_append_le {s : α} {xs ys : List (Agent × α)} {c d : C} (h₁ : runCmd s xs ≤ c)
    (h₂ : runCmd (Run.endOf s xs) ys ≤ d) : runCmd s (xs ++ ys) ≤ c ⨾ d := by
  rw [runCmd_append]
  exact seq_mono h₁ h₂

/-! #### Infinite runs -/

/-- The state after the first `n` steps of a stream of steps from `s`. -/
def infState (s : α) (w : Stream' (Agent × α)) : ℕ → α
  | 0 => s
  | n + 1 => (w.get n).2

/-- Each step of an infinite run is the program's in `G` or the environment's in `E`. -/
def InfStepsIn (G E : Set (α × α)) (s : α) (w : Stream' (Agent × α)) : Prop :=
  ∀ n, (infState s w n, (w.get n).2) ∈ (w.get n).1.rel G E

theorem infState_tail (s : α) (w : Stream' (Agent × α)) (n : ℕ) :
    infState w.head.2 w.tail n = infState s w (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => exact congrArg Prod.snd (Stream'.get_succ n w).symm

theorem InfStepsIn.tail {G E : Set (α × α)} {s : α} {w : Stream' (Agent × α)}
    (h : InfStepsIn G E s w) : InfStepsIn G E w.head.2 w.tail := fun n => by
  have := h (n + 1)
  rw [Stream'.get_succ] at this
  rwa [infState_tail]

theorem infStepsIn_univ (s : α) (w : Stream' (Agent × α)) : InfStepsIn univ univ s w :=
  fun n => by rw [Agent.rel_univ]; trivial

/-- One step of an infinite run, then the rest. -/
def infRunHom : (α → Stream' (Agent × α) → C) →o (α → Stream' (Agent × α) → C) where
  toFun X s w := τ {s} ⨾ (w.head.1.cmd {(s, w.head.2)} ⨾ X w.head.2 w.tail)
  monotone' _ _ h _ _ := seq_mono_right _ (seq_mono_right _ (h _ _))

/-- An infinite run from `s`: each step by its agent, to the state given, forever. -/
def infRunCmd : α → Stream' (Agent × α) → C := OrderHom.gfp infRunHom

theorem infRunCmd_unfold (s : α) (w : Stream' (Agent × α)) :
    (infRunCmd s w : C) = τ {s} ⨾ (w.head.1.cmd {(s, w.head.2)} ⨾ infRunCmd w.head.2 w.tail) :=
  congrFun (congrFun (OrderHom.map_gfp (infRunHom (C := C))).symm s) w

theorem test_seq_infRunCmd (s : α) (w : Stream' (Agent × α)) :
    τ {s} ⨾ (infRunCmd s w : C) = infRunCmd s w := by
  rw [infRunCmd_unfold, ← SeqAlgebra.seq_assoc, test_idem]

theorem infRunCmd_le_iter {G E : Set (α × α)} {s : α} {w : Stream' (Agent × α)}
    (h : InfStepsIn G E s w) : (infRunCmd s w : C) ≤ iter (atom G E) := by
  set x : C := ⨆ (p : α × Stream' (Agent × α)) (_ : InfStepsIn G E p.1 p.2), infRunCmd p.1 p.2
  have hx : x ≤ nil ⊔ atom G E ⨾ x := iSup₂_le fun p hp => by
    rw [infRunCmd_unfold]
    calc τ {p.1} ⨾ (p.2.head.1.cmd {(p.1, p.2.head.2)} ⨾ infRunCmd p.2.head.2 p.2.tail) ≤
          nil ⨾ (atom G E ⨾ x) :=
          seq_mono (test_le_nil _) (seq_mono (Agent.cmd_le_atom (singleton_subset_iff.mpr (hp 0)))
            (le_iSup₂_of_le (f := fun (p : α × Stream' (Agent × α)) (_ : InfStepsIn G E p.1 p.2) =>
              (infRunCmd p.1 p.2 : C)) (p.2.head.2, p.2.tail) hp.tail le_rfl))
      _ ≤ nil ⊔ atom G E ⨾ x := by rw [nil_seq]; exact le_sup_right
  exact (le_iSup₂_of_le (f := fun (p : α × Stream' (Agent × α)) (_ : InfStepsIn G E p.1 p.2) =>
    (infRunCmd p.1 p.2 : C)) (s, w) h le_rfl).trans (le_iter hx)

theorem infRunCmd_le_chaos (s : α) (w : Stream' (Agent × α)) : (infRunCmd s w : C) ≤ chaos :=
  (infRunCmd_le_iter (infStepsIn_univ s w)).trans (iter_atom_le_chaos _ _)

theorem genuine_infRunCmd_rgSpec {r g G E : Set (α × α)} (hG : G ⊆ g) (hE : E ⊆ r) {s : α}
    {w : Stream' (Agent × α)} (h : InfStepsIn G E s w) :
    Genuine (rgSpec r g : C) (infRunCmd s w) :=
  genuine_rgSpec hG hE (infRunCmd_le_iter h)

theorem infRunCmd_le_test_seq {p : Set α} {s : α} {w : Stream' (Agent × α)} {c : C} (hs : s ∈ p)
    (h : infRunCmd s w ≤ c) : infRunCmd s w ≤ τ p ⨾ c :=
  calc (infRunCmd s w : C) = τ {s} ⨾ infRunCmd s w := (test_seq_infRunCmd s w).symm
    _ ≤ τ p ⨾ c := seq_mono (test_mono (singleton_subset_iff.mpr hs)) h

end Algebra

/-! ### The command of one observation -/

namespace Cmd

variable {β : Type*} [Preorder β] {Z : Set β}

/-- The command of one observation: what is below it, and the immediate failures. -/
def principal (x : β) : Cmd Z :=
  ⟨lowerClosure ({x} ∪ Z), fun _ hz => subset_lowerClosure (Or.inr hz)⟩

theorem mem_principal (x : β) : x ∈ (principal x : Cmd Z).carrier :=
  subset_lowerClosure (Or.inl rfl)

theorem principal_le {x : β} {c : Cmd Z} (h : x ∈ c.carrier) : principal x ≤ c := fun y hy => by
  obtain ⟨z, hz | hz, hyz⟩ := mem_lowerClosure.mp hy
  · rw [Set.mem_singleton_iff.mp hz] at hyz
    exact c.carrier.lower hyz h
  · exact c.carrier.lower hyz (c.fails hz)

end Cmd

/-! ### Runs in the model of runs -/

namespace Run

variable {L S : Type*}

/-- A completed finite run. -/
def completed (s : S) (xs : List (L × S)) : Flagged (Run L S) := ⟨⟨s, .fin xs⟩, .done⟩

/-- An infinite run. -/
def infinite (s : S) (w : Stream' (L × S)) : Flagged (Run L S) := ⟨⟨s, .inf w⟩, .done⟩

end Run

open Flagged SeqObs StepObs

variable {S : Type}

local notation "Cm" => Cmd (Flagged.fails (Runs S Agent))

theorem Agent.cmd_eq_stepCmd (l : Agent) (r : Set (S × S)) : (l.cmd r : Cm) = Cmd.stepCmd l r := by
  cases l <;> rfl

theorem completed_mem_seq {c d : Cm} {s : S} {xs ys : List (Agent × S)}
    (hx : Run.completed s xs ∈ c.carrier) (hy : Run.completed (Run.endOf s xs) ys ∈ d.carrier) :
    Run.completed s (xs ++ ys) ∈ (c ⨾ d).carrier := by
  refine Cmd.mem_seq.mpr ⟨_, hx, _, hy, ?_⟩
  unfold Run.completed
  rw [sq_done_pos (show tgt (⟨s, .fin xs⟩ : Runs S Agent) =
    some (Run.endOf s xs) from rfl)]
  exact le_rfl

/-- A run's completed observation is one of its observations. -/
theorem completed_mem_runCmd (s : S) (xs : List (Agent × S)) :
    Run.completed s xs ∈ (runCmd s xs : Cm).carrier := by
  induction xs generalizing s with
  | nil => exact Cmd.mem_test.mpr (Or.inr ⟨rfl, le_rfl⟩)
  | cons x xs ih =>
    obtain ⟨l, t⟩ := x
    have hs : Run.completed s [] ∈ (τ {s} : Cm).carrier := Cmd.mem_test.mpr (Or.inr ⟨rfl, le_rfl⟩)
    have ht : Run.completed s [(l, t)] ∈ (l.cmd {(s, t)} : Cm).carrier := by
      rw [Agent.cmd_eq_stepCmd]
      exact Cmd.mem_stepCmd.mpr (Or.inr ⟨s, t, rfl, le_rfl⟩)
    have := completed_mem_seq (xs := []) hs (completed_mem_seq (xs := [(l, t)]) ht (ih t))
    rw [runCmd]
    simpa only [List.nil_append, List.singleton_append] using this

/-- A terminated finite observation is below no observation that fails, or aborts only by
being infinite. -/
theorem not_le_of_done {x y : Flagged (Runs S Agent)} (hx : x.st = .done)
    (hfin : tgt x.obs ≠ none) (hy : y.st ≠ .done) (hya : y.st = .abort → tgt y.obs = none) :
    ¬ x ≤ y := fun h => by
  rcases le_iff.mp h with rfl | ⟨e, -⟩ | ⟨e, hp⟩ | ⟨e, -⟩ | ⟨-, e⟩
  · exact hy hx
  · exact absurd (hx.symm.trans e) (by decide)
  · exact hfin ((hp.eq_of_tgt_none (hya e)) ▸ hya e)
  · exact absurd (hx.symm.trans e) (by decide)
  · exact hfin e

/-- No terminated finite observation of a command that never aborts is one that does not
terminate. -/
theorem completed_not_mem_seq_bot {c : Cm} (hc : c ≤ chaos) (s : S) (xs : List (Agent × S)) :
    Run.completed s xs ∉ (c ⨾ ⊥).carrier := fun h => by
  obtain ⟨a, ha, z, hz, hle⟩ := Cmd.mem_seq.mp h
  have hzs : z.st = .fail := by
    obtain ⟨_, ⟨o, rfl⟩, hzo⟩ := mem_lowerClosure.mp hz
    rcases le_iff.mp hzo with rfl | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, hi⟩
    · rfl
    · exact e
    · cases e
    · exact e
    · rw [e] at hi
      cases hi
  have hca : a.st = .abort → tgt a.obs = none := fun e => (hc ha).resolve_left (not_not.mpr e)
  have hy : (Flagged.sq a z).st = .fail ∨ (Flagged.sq a z = a ∧ a.st ≠ .done) := by
    obtain ⟨p, _ | _ | _⟩ := a
    · exact Or.inr ⟨sq_of_ne_done (fun h => by cases h) z, fun h => by cases h⟩
    · exact Or.inr ⟨sq_of_ne_done (fun h => by cases h) z, fun h => by cases h⟩
    · by_cases htg : tgt p = some (src z.obs)
      · rw [sq_done_pos htg]
        exact Or.inl hzs
      · rw [sq_done_neg htg]
        exact Or.inl rfl
  refine not_le_of_done (x := Run.completed s xs) rfl (by simp [Run.completed, Run.tgt_fin]) ?_ ?_
    hle
  · rcases hy with e | ⟨e, hne⟩
    · rw [e]; decide
    · rwa [e]
  · intro e
    rcases hy with e' | ⟨e', -⟩
    · rw [e'] at e; cases e
    · rw [e'] at e ⊢; exact hca e

theorem feasible_of_completed_mem {c : Cm} (hc : c ≤ chaos) {s : S} {xs : List (Agent × S)}
    (h : Run.completed s xs ∈ c.carrier) : Feasible c :=
  fun hle => completed_not_mem_seq_bot hc s xs (hle h)

/-- A finite run can terminate. -/
theorem feasible_runCmd (s : S) (xs : List (Agent × S)) : Feasible (runCmd s xs : Cm) :=
  feasible_of_completed_mem (runCmd_le_chaos s xs) (completed_mem_runCmd s xs)

/-- A command with a genuine finite run can terminate. -/
theorem feasible_of_genuine_runCmd {c : Cm} {s : S} {xs : List (Agent × S)}
    (h : Genuine c (runCmd s xs)) : Feasible c :=
  (feasible_runCmd s xs).of_genuine h

/-! #### A run is its completed observation -/

/-- The command of one observation of a run. -/
abbrev principal (x : Flagged (Runs S Agent)) : Cm := Cmd.principal x

theorem mem_principal (x : Flagged (Runs S Agent)) : x ∈ (principal x).carrier :=
  Cmd.mem_principal x

theorem principal_le {x : Flagged (Runs S Agent)} {c : Cm} (h : x ∈ c.carrier) :
    principal x ≤ c :=
  Cmd.principal_le h

theorem runCmd_le_principal (s : S) (xs : List (Agent × S)) :
    (runCmd s xs : Cm) ≤ principal (Run.completed s xs) := by
  induction xs generalizing s with
  | nil =>
    intro x hx
    rcases Cmd.mem_test.mp hx with h | ⟨hs, hle⟩
    · exact Cmd.mem_of_mem_bot _ h
    · rw [mem_singleton_iff.mp hs] at hle
      exact (principal _).carrier.lower hle (mem_principal _)
  | cons x xs ih =>
    obtain ⟨l, t⟩ := x
    have hstep : (l.cmd {(s, t)} : Cm) ⨾ principal (Run.completed t xs) ≤
        principal (Run.completed s ((l, t) :: xs)) := by
      rw [Agent.cmd_eq_stepCmd, Cmd.stepCmd_eq]
      intro x hx
      rcases Cmd.mem_stepsCmd_seq.mp hx with h | ⟨s', l', t', q, st, ⟨hl, hst⟩, hq, hc, hle⟩
      · exact Cmd.mem_of_mem_bot _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp hst)
      subst hl
      refine (principal _).carrier.lower hle ?_
      have hsq : (⟨cat (step s' l' t') q, st⟩ : Flagged (Runs S Agent)) =
          Flagged.sq ⟨step s' l' t', .done⟩ ⟨q, st⟩ :=
        (sq_done_pos (y := (⟨q, st⟩ : Flagged (Runs S Agent))) (tgt_step_eq hq)).symm
      rw [hsq]
      obtain ⟨z, hz | hz, hqz⟩ := mem_lowerClosure.mp hc
      · rw [mem_singleton_iff.mp hz] at hqz
        refine (principal _).carrier.lower (sq_mono_right _ hqz) ?_
        rw [show Flagged.sq ⟨step (P := Runs) s' l' t', .done⟩ (Run.completed t' xs) =
          Run.completed s' ((l', t') :: xs) from sq_done_pos (y := Run.completed t' xs) rfl]
        exact mem_principal _
      · obtain ⟨o, rfl⟩ := hz
        have hqz' : (⟨q, st⟩ : Flagged (Runs S Agent)) ≤ ⟨unit o, .fail⟩ := hqz
        have ho : o = t' := ((src_eq_of_le hqz').trans (src_unit o)).symm.trans hq
        subst ho
        refine (principal _).carrier.lower (sq_mono_right _ hqz') ?_
        refine (principal _).carrier.lower ?_ (mem_principal _)
        rw [sq_done_pos (show tgt (step (P := Runs) s' l' o) = some (src (unit o : Runs S Agent))
          from rfl), cat_unit (show tgt (step (P := Runs) s' l' o) = some o from rfl)]
        exact le_of_fail rfl (prefix_cat (q := (⟨o, .fin xs⟩ : Runs S Agent)) rfl)
    have hle : (runCmd s ((l, t) :: xs) : Cm) ≤
        τ {s} ⨾ (l.cmd {(s, t)} ⨾ principal (Run.completed t xs)) :=
      seq_mono_right _ (seq_mono_right _ (ih t))
    intro x hx
    rcases Cmd.mem_test_seq.mp (hle hx) with h | ⟨h, -⟩
    · exact Cmd.mem_of_mem_bot _ h
    · exact hstep h

/-- A run is below a command exactly when its completed observation is one of the command's. -/
theorem runCmd_le_iff {c : Cm} {s : S} {xs : List (Agent × S)} :
    runCmd s xs ≤ c ↔ Run.completed s xs ∈ c.carrier :=
  ⟨fun h => h (completed_mem_runCmd s xs),
    fun h => (runCmd_le_principal s xs).trans (principal_le h)⟩

/-! #### Infinite runs -/

/-- An infinite run's observation is one of its observations. -/
theorem infinite_mem_infRunCmd (s : S) (w : Stream' (Agent × S)) :
    Run.infinite s w ∈ (infRunCmd s w : Cm).carrier := by
  have hY : (fun s w => principal (Run.infinite s w) : S → Stream' (Agent × S) → Cm) ≤
      infRunHom (fun s w => principal (Run.infinite s w)) := fun s w => by
    apply principal_le
    have hs : Run.completed s [] ∈ (τ {s} : Cm).carrier := Cmd.mem_test.mpr (Or.inr ⟨rfl, le_rfl⟩)
    have ht : Run.completed s [w.head] ∈ (w.head.1.cmd {(s, w.head.2)} : Cm).carrier := by
      rw [Agent.cmd_eq_stepCmd]
      exact Cmd.mem_stepCmd.mpr (Or.inr ⟨s, w.head.2, rfl, le_rfl⟩)
    have e : Flagged.sq (Run.completed s [w.head]) (Run.infinite w.head.2 w.tail) =
        Run.infinite s w := by
      unfold Run.completed Run.infinite
      rw [sq_done_pos (show tgt (⟨s, .fin [w.head]⟩ : Runs S Agent) = some w.head.2 from rfl)]
      congr 1
      refine Run.ext rfl ?_
      change Tail.inf (Stream'.cons w.head w.tail) = Tail.inf w
      exact congrArg Tail.inf (Stream'.eta w)
    refine Cmd.mem_seq.mpr ⟨_, hs, _, Cmd.mem_seq.mpr ⟨_, ht, _, mem_principal _, e.ge⟩, ?_⟩
    exact (unit_src_sq (Run.infinite s w)).ge
  exact OrderHom.le_gfp _ hY s w (mem_principal _)

/-- Observations that are finite and do not abort. -/
def finiteCmd : Cm where
  carrier := ⟨{x | x.st ≠ .abort ∧ (tgt x.obs).isSome}, fun y x hxy hy => by
    rcases le_iff.mp hxy with rfl | ⟨e, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
    · exact hy
    · refine ⟨(by rw [e]; decide), ?_⟩
      rcases hp with h | ⟨r, hr, -⟩
      · exact h ▸ hy.2
      · simp [hr]
    · exact absurd e hy.1
    · exact absurd e hy.1
    · have := hy.2
      rw [← e, hi] at this
      cases this⟩
  fails := by
    rintro _ ⟨o, rfl⟩
    exact ⟨(by intro h; cases h), (by rw [tgt_unit]; rfl)⟩

theorem fiter_le_finiteCmd : (fiter (atom univ univ) : Cm) ≤ finiteCmd := by
  refine fiter_le (sup_le ?_ ?_)
  · intro x hx
    obtain ⟨he, hn⟩ := Cmd.mem_nil.mp hx
    exact ⟨hn, by rw [he, tgt_unit]; rfl⟩
  · rw [Cmd.atom_eq_stepsCmd]
    intro x hx
    rcases Cmd.mem_stepsCmd_seq.mp hx with h | ⟨s, l, t, q, st, -, hq, hc, hle⟩
    · exact Cmd.mem_of_mem_bot _ h
    · refine finiteCmd.carrier.lower hle ⟨hc.1, ?_⟩
      rw [tgt_cat (tgt_step_eq hq)]
      exact hc.2

theorem infinite_not_mem_fiter (s : S) (w : Stream' (Agent × S)) :
    Run.infinite s w ∉ (fiter (atom univ univ) : Cm).carrier := fun h => by
  have := (fiter_le_finiteCmd h).2
  simp [Run.infinite, Run.tgt_inf] at this

/-- An infinite run can run forever. -/
theorem feasibleForever_infRunCmd (s : S) (w : Stream' (Agent × S)) :
    FeasibleForever (infRunCmd s w : Cm) :=
  ⟨_, infRunCmd_le_chaos s w, .refl _,
    fun h => infinite_not_mem_fiter s w (h (infinite_mem_infRunCmd s w))⟩

/-- A command with a genuine infinite run can run forever. -/
theorem feasibleForever_of_genuine_infRunCmd {c : Cm} {s : S} {w : Stream' (Agent × S)}
    (h : Genuine c (infRunCmd s w)) : FeasibleForever c :=
  (feasibleForever_infRunCmd s w).of_genuine h

end Obs
