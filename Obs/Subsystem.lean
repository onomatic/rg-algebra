import Obs.Functor
import RGAlgebra.Comp

/-!
# Subsystems of observations

A subsystem of an observation type is a set of its observations that contains the units, is
closed under concatenation, and is closed under factors: both parts of an observation in it are
in it (`Subsystem`). It is an observation type in its own right (`Subsystem.Sub`), on the same
places, and including it (`Subsystem.incl`) lifts prefixes, since a prefix and what follows it
stay inside.

Everything the subsystem does without aborting, pushed forward, is a command of the whole
(`Subsystem.image`). Conjoining it is restricting to the subsystem and including back, and both
preserve `⨾`, so it distributes over `⨾` (`Subsystem.image_conj_seq`). This is Jones's reading
of a guarantee, on observations: closure under factors is carrying into every splitting.

Nothing here is about steps: the observations need only concatenate, with linear prefixes and
left cancellation. Observations built from single steps are a layer above (`Obs.StepObs`,
`Obs.CompleteSteps`), and there a subsystem closed under limits as well is determined by its
single steps: the runs inside a set of steps (`Obs.StepSub`).

## Main results

* `Subsystem`, `Subsystem.Sub`, `Subsystem.incl` : a subsystem, its observations and their
  inclusion.
* `Subsystem.image_conj_seq` : the image of what it does distributes over `⨾`.
* `Subsystem.mem_image` : what is in the image.
* `Subsystem.resHom` : restricting to it, as a map of command algebras, when only units are
  prefixes of units.
-/

namespace Obs

open Set SeqObs Flagged Cmd

/-- A subsystem of observations: containing the units, closed under concatenation and under
factors. -/
structure Subsystem (O : Type*) (P : Type*) [SeqObs O P] where
  /-- The observations of the subsystem. -/
  mem : P → Prop
  unit_mem (o : O) : mem (unit o)
  cat_mem {p q : P} : tgt p = some (src q) → mem p → mem q → mem (cat p q)
  of_cat {p q : P} : tgt p = some (src q) → mem (cat p q) → mem p ∧ mem q

namespace Subsystem

variable {O P : Type*} [SeqObs O P] (X : Subsystem O P)

/-- The observations of the subsystem. -/
abbrev Sub : Type _ := {p : P // X.mem p}

open Classical in
/-- They concatenate as the whole does. -/
noncomputable instance instSeqObs : SeqObs O X.Sub where
  src p := src p.1
  tgt p := tgt p.1
  unit o := ⟨unit o, X.unit_mem o⟩
  cat p q := if h : tgt p.1 = some (src q.1) then ⟨cat p.1 q.1, X.cat_mem h p.2 q.2⟩ else p
  src_unit o := src_unit (P := P) o
  tgt_unit o := tgt_unit (P := P) o
  src_cat {p q} h := by rw [dite_eq_left_of_eq_true (eq_true h)]; exact src_cat h
  tgt_cat {p q} h := by rw [dite_eq_left_of_eq_true (eq_true h)]; exact tgt_cat h
  unit_cat p := by
    rw [dite_eq_left_of_eq_true (eq_true (tgt_unit (P := P) _))]
    exact Subtype.ext (unit_cat p.1)
  cat_unit {p o} h := by
    rw [dite_eq_left_of_eq_true
      (eq_true (show tgt p.1 = some (src (unit o : P)) by rw [src_unit]; exact h))]
    exact Subtype.ext (cat_unit h)
  cat_assoc {p q r} h₁ h₂ := by
    have h₁₂ : tgt (cat p.1 q.1) = some (src r.1) := by rw [tgt_cat h₁]; exact h₂
    have h₁' : tgt p.1 = some (src (cat q.1 r.1)) := by rw [src_cat h₂]; exact h₁
    rw [dite_eq_left_of_eq_true (eq_true h₂), dite_eq_left_of_eq_true (eq_true h₁),
      dite_eq_left_of_eq_true (eq_true h₁₂), dite_eq_left_of_eq_true (eq_true h₁')]
    exact Subtype.ext (cat_assoc h₁ h₂)

open Classical in
theorem cat_val {p q : X.Sub} (h : tgt p.1 = some (src q.1)) : (cat p q).1 = cat p.1 q.1 := by
  change (if h' : tgt p.1 = some (src q.1) then (⟨cat p.1 q.1, X.cat_mem h' p.2 q.2⟩ : X.Sub)
    else p).1 = _
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- Including the subsystem's observations among all. -/
noncomputable def incl : SeqHom X.Sub P where
  obj := id
  toFun := Subtype.val
  src_map _ := rfl
  tgt_map p := by
    change tgt p.1 = Option.map id (tgt p.1)
    cases tgt p.1 <;> rfl
  map_unit _ := rfl
  map_cat h := X.cat_val h

theorem incl_surjective : Function.Surjective X.incl.obj := fun o => ⟨o, rfl⟩

theorem incl_injective : Function.Injective X.incl.obj := fun _ _ h => h

/-- A prefix of an observation of the subsystem is one, and so is what follows it. -/
theorem incl_prefixLift : X.incl.PrefixLift := fun p q' h => by
  rcases h with rfl | ⟨s, hs, e⟩
  · exact ⟨p, Or.inl rfl, rfl⟩
  · change cat q' s = p.1 at e
    have hm := X.of_cat hs (by rw [e]; exact p.2)
    refine ⟨⟨q', hm.1⟩, Or.inr ⟨⟨s, hm.2⟩, hs, Subtype.ext ?_⟩, rfl⟩
    rw [X.cat_val hs]
    exact e

/-! ### The image of the subsystem -/

/-- Everything the subsystem does without aborting, among all observations. -/
noncomputable def image : Cmd (Flagged.fails P) :=
  Cmd.push (Flagged.relabel X.incl X.incl_surjective) Cmd.chaos

/-- It distributes over `⨾`: restricting to the subsystem and including back each preserve
`⨾`. -/
theorem image_conj_seq [LinearPrefix P] [LeftCancel P] (c d : Cmd (Flagged.fails P)) :
    X.image ⋒ (c ⨾ d) = (X.image ⋒ c) ⨾ (X.image ⋒ d) :=
  Cmd.image_chaos_conj_seq _ X.incl_injective X.incl_prefixLift c d

/-- Conjoining it is restricting to the subsystem and including back. -/
theorem push_pull_eq_image_conj (c : Cmd (Flagged.fails P)) :
    Cmd.push (Flagged.relabel X.incl X.incl_surjective)
        (Cmd.pull (Flagged.relabel X.incl X.incl_surjective) c) = X.image ⋒ c :=
  Cmd.push_pull_eq_image_conj _ X.incl_prefixLift c

theorem mem_image {x : Flagged P} :
    x ∈ X.image.carrier ↔ ∃ h : X.mem x.obs,
      (⟨⟨x.obs, h⟩, x.st⟩ : Flagged X.Sub) ∈ (Cmd.chaos : Cmd (Flagged.fails X.Sub)).carrier := by
  constructor
  · intro hx
    obtain ⟨a, ha, hxa⟩ := mem_push.mp hx
    obtain ⟨x', hx'a, rfl⟩ := Cmd.exists_map_of_le_map X.incl_prefixLift ha hxa
    exact ⟨x'.obs.2, (Cmd.chaos : Cmd (Flagged.fails X.Sub)).carrier.lower hx'a ha⟩
  · rintro ⟨h, hc⟩
    exact mem_push.mpr ⟨_, hc, le_rfl⟩

/-! ### Restricting, as a map of command algebras -/

section Restrict

variable (hu : ∀ {p : P} {o : O}, Prefix p (unit o) → p = unit o)

include hu in
/-- Restricting magic leaves magic: below an immediate failure is only an immediate failure. -/
theorem pull_bot : Cmd.pull (Flagged.relabel X.incl X.incl_surjective) ⊥ = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  change map X.incl x ∈ lowerClosure (Flagged.fails P) at hx
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp hx
  have ho : x.obs.1 = unit o ∧ x.st = .fail := by
    rcases le_iff.mp hle with e | ⟨hs, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
    · exact ⟨congrArg Flagged.obs e, congrArg Flagged.st e⟩
    · exact ⟨hu hp, hs⟩
    · cases e
    · cases e
    · exact absurd (show tgt x.obs.1 = none from hi) (by
        rw [show x.obs.1 = unit o from e, tgt_unit]; exact Option.some_ne_none _)
  exact mem_lowerClosure.mpr ⟨⟨(unit o : X.Sub), .fail⟩, ⟨o, rfl⟩,
    le_of_eq (Flagged.ext (Subtype.ext ho.1) ho.2)⟩

include hu in
/-- Restricting `nil` leaves `nil`: below an immediate termination is only a unit. -/
theorem pull_nil : Cmd.pull (Flagged.relabel X.incl X.incl_surjective) Cmd.nil = Cmd.nil := by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp
      (show map X.incl x ∈ lowerClosure (range fun o => (⟨unit o, .done⟩ : Flagged P)) from hx)
    refine mem_lowerClosure.mpr ⟨⟨(unit o : X.Sub), .done⟩, ⟨o, rfl⟩, ?_⟩
    rcases le_iff.mp hle with e | ⟨hs, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
    · have e₁ : x.obs.1 = unit o := congrArg Flagged.obs e
      have e₂ : x.st = .done := congrArg Flagged.st e
      exact le_of_eq (Flagged.ext (Subtype.ext e₁) e₂)
    · refine le_of_fail hs ?_
      have hx : x.obs = (unit o : X.Sub) := Subtype.ext (hu hp)
      rw [hx]
      exact Prefix.refl _
    · cases e
    · cases e
    · exact absurd (show tgt x.obs.1 = none from hi) (by
        rw [show x.obs.1 = unit o from e, tgt_unit]; exact Option.some_ne_none _)
  · obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp hx
    exact mem_lowerClosure.mpr ⟨⟨unit o, .done⟩, ⟨o, rfl⟩, map_mono X.incl hle⟩

/-- Restricting to the subsystem, as a map of command algebras. -/
noncomputable def resHom [LinearPrefix P] [LeftCancel P] :
    RGAlgebra.SeqHom (Cmd (Flagged.fails P)) (Cmd (Flagged.fails X.Sub)) where
  toFun := Cmd.pull (Flagged.relabel X.incl X.incl_surjective)
  map_sSup' T := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [sSup_empty, X.pull_bot hu]
      simp
    · rw [Cmd.pull_sSup _ hT, sSup_image]
  map_seq' := Cmd.pull_seq _ X.incl_prefixLift
  map_nil' := X.pull_nil hu

end Restrict

end Subsystem

end Obs
