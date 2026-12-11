import Obs.Spatial
import Obs.StateMaps

/-!
# Noninterference

An observer sees only the public part of the state, through `low`. Two notions of noninterference
for a program `c`:

* *Observational determinism* (`ObsDeterministic`): from all states with the same public part,
  what the observer sees is a single run that does not abort, a point of the commands over the
  public part (`RGAlgebra.IsPoint`) below `chaos`. This is a property of pairs of runs, not of
  each run alone: `l := 0` and `l := 1` each have it, and their choice does not, so it is not a
  refinement, which a choice of two programs meeting it would meet. It needs single runs to
  quantify over.
* *Possibilistic noninterference* (`PossNI`): what the observer can see from one state, they can
  see from every state with the same public part. This is a refinement between what is seen,
  `push low (τ {s} ⨾ c) ≤ push low (τ {s'} ⨾ c)`, so a choice of programs meeting it meets it.
  It says nothing of how likely a run is, and allows nondeterminism that does not depend on the
  secret, as concurrency has.

With a secret `h` and a public `l`, `l := l + 1` is observationally deterministic
(`bump_obsDet`), and `l := h` is neither (`leak_not_obsDet`, `leak_not_possNI`): from public `0`
it shows public `0` with secret `0`, and public `1` with secret `1`; a point that never aborts has
only one terminated run (`Obs.completed_eq_of_mem_point`).

A thread that changes the secret beside one that changes the public part,
`h := anything ∥ l := l + 1`, is not observationally deterministic in general, as the threads
interleave, but it is possibilistically noninterfering (`threads_possNI`). The proof is by
symmetry (`possNI_of_symmetry`): exchanging two secrets leaves both threads alone and the public
part unchanged, so it carries the runs from one secret to the runs from the other, a refinement
of the whole program. A program whose runs from different secrets differ in shape, so that the
matching run must be built from each run, would instead take each run of `c ∥ e` apart into runs
of the threads (`RGAlgebra.IsPoint.le_par`).
-/

namespace RGAlgebraTest.Noninterference

open Set RGAlgebra SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps StateMaps Obs

/-- Commands over runs with states `σ`. -/
abbrev K (σ : Type) := Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))

/-! ### Pushing forward -/

section Push

variable {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h)

/-- Pushing forward is lax for `∥`. -/
theorem push_par_le (c e : K σ) : push h hh (c ∥ e) ≤ push h hh c ∥ push h hh e := by
  rw [gc, pull_par]
  exact par_mono ((gc' h hh).le_u_l c) ((gc' h hh).le_u_l e)

/-- A test pushes forward to the test of its image. -/
theorem push_test_le (p : Set σ) : push h hh (τ p : K σ) ≤ τ (h '' p) := by
  rw [gc, pull_test]
  exact test_mono (subset_preimage_image h p)

/-- A step from public `L` to public `L'`, seen publicly, is the run `L → L'`. -/
theorem test_step_le_pull_run {p : Set σ} {r : Set (σ × σ)} {L L' : ρ} (hp : ∀ s ∈ p, h s = L)
    (hr : ∀ x ∈ r, x.1 ∈ p → h x.2 = L') :
    (τ p ⨾ π r : K σ) ≤ pull h hh (runCmd L [(.prog, L')]) := by
  have hpull : pull h hh (runCmd L [(.prog, L')] : K ρ) =
      τ (h ⁻¹' {L}) ⨾ (π (relPre h {(L, L')}) ⨾ τ (h ⁻¹' {L'})) := by
    change pull h hh (τ {L} ⨾ (π {(L, L')} ⨾ τ {L'}) : K ρ) = _
    rw [SeqHom.map_seq, SeqHom.map_seq, pull_test, pull_step, pull_test]
  have hend : ∀ x ∈ {x : σ × σ | x ∈ r ∧ x.1 ∈ p}, x.2 ∈ h ⁻¹' {L'} :=
    fun x hx => hr x hx.1 hx.2
  have hsub : {x : σ × σ | x ∈ r ∧ x.1 ∈ p} ⊆ relPre h {(L, L')} := fun x hx => by
    change (h x.1, h x.2) = (L, L')
    rw [hp _ hx.2, hr _ hx.1 hx.2]
  rw [hpull]
  calc (τ p ⨾ π r : K σ) = τ p ⨾ (τ p ⨾ π r) := by rw [← SeqAlgebra.seq_assoc, test_idem]
    _ = τ p ⨾ (π {x | x ∈ r ∧ x.1 ∈ p} ⨾ τ (h ⁻¹' {L'})) := by
        rw [test_step, step_test_of hend]
    _ ≤ τ (h ⁻¹' {L}) ⨾ (π (relPre h {(L, L')}) ⨾ τ (h ⁻¹' {L'})) :=
        seq_mono (test_mono hp) (seq_mono_left (step_mono hsub) _)

end Push

/-! ### The two notions -/

/-- What an observer of `low` sees of `c`, from all states with the same `low` part, is one run,
which does not abort. -/
def ObsDeterministic {σ ρ : Type} (low : σ → ρ) (hl : Function.Surjective low) (c : K σ) :
    Prop :=
  ∀ L, ∃ d : K ρ, IsPoint d ∧ d ≤ chaos ∧ τ (low ⁻¹' {L}) ⨾ c ≤ pull low hl d

/-- What an observer of `low` can see of `c` from one state, they can see from every state with
the same `low` part. -/
def PossNI {σ ρ : Type} (low : σ → ρ) (hl : Function.Surjective low) (c : K σ) : Prop :=
  ∀ s s', low s = low s' → push low hl (τ {s} ⨾ c) ≤ push low hl (τ {s'} ⨾ c)

/-- Possibilistic noninterference by symmetry: for states with the same public part, a map of
states that keeps the public part, takes the first to the second, and maps the program's runs to
runs of the program. -/
theorem possNI_of_symmetry {σ ρ : Type} (low : σ → ρ) (hl : Function.Surjective low) (c : K σ)
    (hsym : ∀ s s', low s = low s' → ∃ (g : σ → σ) (hg : Function.Surjective g),
      low ∘ g = low ∧ g s = s' ∧ push g hg c ≤ c) : PossNI low hl c := by
  intro s s' hs
  obtain ⟨g, hg, hlg, hgs, hc⟩ := hsym s s' hs
  calc push low hl (τ {s} ⨾ c) = push (low ∘ g) (hl.comp hg) (τ {s} ⨾ c) :=
        push_congr hlg.symm hl _ _
    _ = push low hl (push g hg (τ {s} ⨾ c)) := push_comp g low hg hl _
    _ ≤ push low hl (τ {s'} ⨾ c) := push_mono low hl
        (calc push g hg (τ {s} ⨾ c) ≤ push g hg (τ {s}) ⨾ push g hg c := push_seq_le g hg _ _
          _ ≤ τ (g '' {s}) ⨾ c := seq_mono (push_test_le g hg _) hc
          _ = τ {s'} ⨾ c := by rw [image_singleton, hgs])

/-! ### Examples -/

/-- The state: a secret, then a public value. -/
abbrev State := ℕ × ℕ

theorem snd_surjective : Function.Surjective (Prod.snd : State → ℕ) := fun l => ⟨(0, l), rfl⟩

/-- `l := l + 1`. -/
def bump : Set (State × State) := {x | x.2 = (x.1.1, x.1.2 + 1)}

/-- `l := h`. -/
def leak : Set (State × State) := {x | x.2 = (x.1.1, x.1.1)}

/-- `h := anything`. -/
def havoc : Set (State × State) := {x | x.2.2 = x.1.2}

/-- `l := n`. -/
def setTo (n : ℕ) : Set (State × State) := {x | x.2 = (x.1.1, n)}

/-- `l := l + 1` shows the public part only what it already knew: from public `L`, the one run
`L → L + 1`. -/
theorem bump_obsDet : ObsDeterministic Prod.snd snd_surjective (π bump : K State) := fun L =>
  ⟨runCmd L [(.prog, L + 1)], isPoint_runCmd _ _, runCmd_le_chaos _ _,
    test_step_le_pull_run _ _ (fun _ hs => hs) fun x hx hp => by
      change x.2 = (x.1.1, x.1.2 + 1) at hx
      change x.1.2 = L at hp
      rw [hx, hp]⟩

/-- `l := h` shows the secret: from public `0`, the run with secret `0` ends at public `0`, and
the run with secret `1` at public `1`. -/
theorem leak_not_obsDet : ¬ ObsDeterministic Prod.snd snd_surjective (π leak : K State) := by
  intro h
  obtain ⟨d, hd, hc, hle⟩ := h 0
  have r₀ : (runCmd (0, 0) [(.prog, (0, 0))] : K State) ≤ τ (Prod.snd ⁻¹' {0}) ⨾ π leak :=
    runCmd_le_test_seq rfl (runCmd_single_le (l := .prog) rfl)
  have r₁ : (runCmd (1, 0) [(.prog, (1, 1))] : K State) ≤ τ (Prod.snd ⁻¹' {0}) ⨾ π leak :=
    runCmd_le_test_seq rfl (runCmd_single_le (l := .prog) rfl)
  have m₀ : Run.completed 0 [(.prog, 0)] ∈ d.carrier := (r₀.trans hle) (completed_mem_runCmd _ _)
  have m₁ : Run.completed 0 [(.prog, 1)] ∈ d.carrier := (r₁.trans hle) (completed_mem_runCmd _ _)
  have := (completed_eq_of_mem_point hd hc m₀ m₁).2
  simp at this

/-- Observational determinism is not closed under choice, so it is no refinement: `l := 0` and
`l := 1` each have it, and their choice does not. -/
example : ¬ ObsDeterministic Prod.snd snd_surjective (π (setTo 0) ⊔ π (setTo 1) : K State) := by
  intro h
  obtain ⟨d, hd, hc, hle⟩ := h 0
  have r₀ : (runCmd (0, 0) [(.prog, (0, 0))] : K State) ≤
      τ (Prod.snd ⁻¹' {0}) ⨾ (π (setTo 0) ⊔ π (setTo 1)) :=
    runCmd_le_test_seq rfl ((runCmd_single_le (l := .prog) rfl).trans le_sup_left)
  have r₁ : (runCmd (0, 0) [(.prog, (0, 1))] : K State) ≤
      τ (Prod.snd ⁻¹' {0}) ⨾ (π (setTo 0) ⊔ π (setTo 1)) :=
    runCmd_le_test_seq rfl ((runCmd_single_le (l := .prog) rfl).trans le_sup_right)
  have m₀ : Run.completed 0 [(.prog, 0)] ∈ d.carrier := (r₀.trans hle) (completed_mem_runCmd _ _)
  have m₁ : Run.completed 0 [(.prog, 1)] ∈ d.carrier := (r₁.trans hle) (completed_mem_runCmd _ _)
  have := (completed_eq_of_mem_point hd hc m₀ m₁).2
  simp at this

/-- A thread that changes the secret beside one that changes the public part: exchanging the
two secrets maps the runs from one to the runs from the other, and the observer cannot tell. -/
theorem threads_possNI : PossNI Prod.snd snd_surjective (π havoc ∥ π bump : K State) := by
  refine possNI_of_symmetry _ _ _ fun s s' hs => ?_
  let e : State ≃ State := Equiv.prodCongr (Equiv.swap s.1 s'.1) (Equiv.refl ℕ)
  have hstep {r : Set (State × State)} (hr : r ⊆ relPre e r) :
      push e e.surjective (π r : K State) ≤ π r := by
    rw [← atom_step]
    exact push_atom_le e e.surjective hr (empty_subset _)
  refine ⟨e, e.surjective, rfl, Prod.ext (Equiv.swap_apply_left _ _) hs, ?_⟩
  refine (push_par_le e e.surjective _ _).trans (par_mono (hstep fun x hx => hx) (hstep ?_))
  intro x hx
  change x.2 = (x.1.1, x.1.2 + 1) at hx
  change e x.2 = ((e x.1).1, (e x.1).2 + 1)
  rw [hx]
  rfl

/-- `l := h` lets the observer tell the secrets apart: from secret `0` they can see public `0`
become `0`, which from secret `1` they cannot. -/
theorem leak_not_possNI : ¬ PossNI Prod.snd snd_surjective (π leak : K State) := by
  intro h
  have hle := h (0, 0) (1, 0) rfl
  have r₀ : (runCmd (0, 0) [(.prog, (0, 0))] : K State) ≤ τ {(0, 0)} ⨾ π leak :=
    runCmd_le_test_seq rfl (runCmd_single_le (l := .prog) rfl)
  have m₀ : Run.completed 0 [(.prog, 0)] ∈
      (push Prod.snd snd_surjective (τ {(0, 0)} ⨾ π leak : K State)).carrier :=
    (r₀.trans ((gc' _ _).le_u_l _)) (completed_mem_runCmd _ _)
  have hup : push Prod.snd snd_surjective (τ {(1, 0)} ⨾ π leak : K State) ≤
      runCmd 0 [(.prog, 1)] :=
    (gc _ _ _ _).mpr (test_step_le_pull_run _ _ (fun _ hs => by rw [mem_singleton_iff.mp hs])
      fun x hx hp => by
        change x.2 = (x.1.1, x.1.1) at hx
        rw [mem_singleton_iff.mp hp] at hx
        rw [hx])
  have := (completed_eq_of_mem_point (isPoint_runCmd 0 [(.prog, 1)]) (runCmd_le_chaos _ _)
    (hup (hle m₀)) (completed_mem_runCmd _ _)).2
  simp at this

end RGAlgebraTest.Noninterference
