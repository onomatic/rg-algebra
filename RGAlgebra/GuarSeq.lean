import RGAlgebra.StateMaps
import RGAlgebra.Idle
import RGAlgebra.RGWp

/-!
# Guarantees through sequential composition

Weak conjunction does not distribute over sequential composition: the algebra gives only the lax
law `(c₀ ⋒ d₀) ⨾ (c₁ ⋒ d₁) ≤ (c₀ ⨾ c₁) ⋒ (d₀ ⨾ d₁)`. A guarantee does: a run all of whose program
steps are in `g` splits, wherever it is cut, into two such runs. This is Hayes and Meinicke's
distributive law for guarantees,

`guar g ⋒ (c ⨾ d) = (guar g ⋒ c) ⨾ (guar g ⋒ d)`,

which they derive from an axiom expanding every command into its first step and the rest. It is
added here as a mixin (`GuarSeq`), the one direction the algebra lacks; runs have it
(`Obs.Cmd.instGuarSeq`).

With it, conjoining a guarantee is a map of command algebras (`guarHom`), and so is running a
program on a larger state with its own steps kept within a relation `E` (`keep`): pull it back,
then conjoin `guar E`. A program that never touches a ghost component of the state, run on the
state with the ghost, its steps keeping the ghost unchanged, is how an implementation's code is
related to the same code in proofs with ghost state: `keep` carries the program along
(`Comp.map`), taking each atomic step to the one that changes the real part alike and keeps the
rest (`map_keep_atomic_le`).

## Main results

* `guar_conj_seq` : a guarantee distributes over `⨾`.
* `guarHom` : conjoining a guarantee, as a map of command algebras.
* `guar_conj_atom` : a guarantee keeps the program steps of an atom it allows.
* `keep`, `keep_pstep_le`, `map_keep_atomic_le` : running a program on a larger state, its steps
  kept within `E`.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

/-- A guarantee distributes over sequential composition: the direction the algebra lacks. -/
class GuarSeq (C : Type*) (α : outParam Type*) [RelyGuaranteeAlgebra C] [Tests C (Set α)]
    [SyncSteps C α] : Prop where
  guar_conj_seq_le (g : Set (α × α)) (c d : C) :
    guar g ⋒ (c ⨾ d) ≤ (guar g ⋒ c) ⨾ (guar g ⋒ d)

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

/-! ### Running a program on a larger state, its steps kept within a relation -/

section Keep

open StateMaps

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K] [∀ σ, GuarSeq (K σ) σ] {σ ρ : Type} (h : σ → ρ)
  (hh : Function.Surjective h) (E : Set (σ × σ))

/-- Run commands over `ρ` on the states `σ` that map onto it, with every program step within
`E`: pull back along `h`, then guarantee `E`. -/
noncomputable def keep : SeqHom (K ρ) (K σ) := (guarHom E).comp (pull h hh)

theorem keep_apply (c : K ρ) : keep h hh E c = guar E ⋒ pull h hh c :=
  rfl

/-- A padded step, run on `σ`: a padded step of what `E` allows, when a step that `E` allows and
that `h` sees as no change changes nothing. -/
theorem keep_pstep_le (hE : E ∩ relPre h (Set.diagonal ρ) ⊆ Set.diagonal σ) (w : Set (ρ × ρ)) :
    keep h hh E (pstep w : K ρ) ≤ (pstep (E ∩ relPre h w) : K σ) := by
  rw [keep_apply, pstep, idle, (pull h hh).map_seq, (pull h hh).map_seq, (pull h hh).map_seq,
    pull_fiter, pull_atom, pull_skip, pull_step, relPre_univ]
  exact guar_conj_pstep_le hE (relPre h w)

/-- An atomic step, run on `σ`: the atomic step that, wherever `E` allows, changes the state as
the original does what `h` sees, and returns the same. -/
theorem map_keep_atomic_le (hE : E ∩ relPre h (Set.diagonal ρ) ⊆ Set.diagonal σ) {γ : Type}
    {f : ρ → γ × ρ} {f' : σ → γ × σ}
    (hf : ∀ x ∈ E, ∀ a, f (h x.1) = (a, h x.2) → f' x.1 = (a, x.2)) :
    Comp.map (keep h hh E) (Comp.atomic f : Comp (K ρ) γ) ≤ Comp.atomic f' := by
  unfold Comp.atomic
  rw [Comp.map_spec]
  refine Comp.spec_mono fun a => (keep_pstep_le h hh E hE _).trans ?_
  exact seq_mono (seq_mono le_rfl (step_mono fun x hx => hf x hx.1 a hx.2)) le_rfl

end Keep

end RGAlgebra
