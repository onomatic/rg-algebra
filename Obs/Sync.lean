import Obs.Steps
import RGAlgebra.Sync

/-!
# Synchronising atomic steps

Commands headed by steps (`Cmd.stepsCmd`) synchronise step by step under `⋒` and `∥`, and the
environment steps `ε r` together with the program steps `π r` satisfy the synchronisation
axioms of `RGAlgebra.SyncSteps` (`Cmd.instSyncSteps`).

* Under `⋒` both sides must take the same first step, and what follows is the weak conjunction
  of the rests (`Cmd.stepsCmd_seq_conj`). An abort of one side after the step stays an abort
  after the step.
* Under `∥` the span's legs pull a step-headed command back to one headed by the steps that
  relabel into it, and the merge pushes the conjoined result forward step by step, since
  relabelling commutes with concatenation (`Cmd.stepsCmd_seq_par`).
* `nil` has no steps, so it meets no step-headed command (`Cmd.nil_conj_stepsCmd_seq`).
* `skip` and `chaos` unfold into steps, so they are below their ω-iterations, by coinduction
  (`Cmd.skip_le_iter`, `Cmd.chaos_le_iter`), with no finiteness.
* For the converses, observations are the completion of the finite ones by ω-chains
  (`CompleteSteps`). Finite observations are handled by induction on `FinSteps`
  (`Cmd.le_of_guarded_fin`). An infinite one in a greatest fixpoint of relabelled steps is the
  relabelling of one of the steps themselves, the limit of a chain chosen one step at a time
  (`Cmd.le_push_of_guarded`). So `skip` is any number of environment steps (`Cmd.skip_eq_iter`),
  and `chaos` any number of steps of either kind (`Cmd.chaos_eq_iter`).

## Main results

* `Cmd.stepsCmd_seq_conj`, `Cmd.stepsCmd_seq_par` : step-headed commands synchronise.
* `Cmd.skip_le_iter`, `Cmd.chaos_le_iter` : by coinduction, for any observations.
* `Cmd.le_push_of_guarded` : pushing forward commutes with greatest fixpoints of steps.
* `Cmd.skip_eq_iter` : `skip = iter (ε univ)`.
* `Cmd.instSyncSteps` : the synchronisation axioms of `RGAlgebra.SyncSteps`.

The heart of it is that putting a step in front of an observation is an order embedding
(`Flagged.cat_step_le_iff`), and that anything below a step-headed observation either fails
immediately or has the same first step (`Flagged.le_cat_step_cases`). Both come from the unique
first-step decomposition of `Obs.StepObs`.
-/

namespace Obs

open Set SeqObs Flagged IndexedObs StepObs

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  {S L : Type}

namespace StepObs

theorem tgt_step_eq {s : S} {l : L} {t : S} {q : P S L} (hq : src q = t) :
    tgt (step (P := P) s l t) = some (src q) := (tgt_step s l t).trans (congrArg some hq.symm)

theorem prefix_cat_step_iff {s s' : S} {l l' : L} {t t' : S} {q q' : P S L} (hq : src q = t)
    (hq' : src q' = t') :
    Prefix (cat (step s l t) q) (cat (step s' l' t') q') ↔
      s = s' ∧ l = l' ∧ t = t' ∧ Prefix q q' := by
  constructor
  · rintro (e | ⟨r, hr, e⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := cat_step_inj hq hq' e
      exact ⟨rfl, rfl, rfl, Prefix.refl _⟩
    rw [cat_assoc (tgt_step_eq hq) (by rwa [tgt_cat (tgt_step_eq hq)] at hr)] at e
    have hr' : tgt q = some (src r) := by rwa [tgt_cat (tgt_step_eq hq)] at hr
    obtain ⟨rfl, rfl, rfl, he⟩ := cat_step_inj (by rw [src_cat hr', hq]) hq' e
    exact ⟨rfl, rfl, rfl, Or.inr ⟨r, hr', he⟩⟩
  · rintro ⟨rfl, rfl, rfl, h⟩
    exact h.cat_left (tgt_step_eq hq)

theorem not_prefix_cat_step_unit {s : S} {l : L} {t : S} {q : P S L} (hq : src q = t) (o : S) :
    ¬Prefix (cat (step s l t) q) (unit o) := fun h =>
  cat_step_ne_unit hq o (prefix_unit h)

theorem joint_cat_step_iff {s s' : S} {l l' : L} {t t' : S} {q q' : P S L} (hq : src q = t)
    (hq' : src q' = t') :
    Joint (cat (step s l t) q) (cat (step s' l' t') q') ↔
      s = s' ∧ l = l' ∧ t = t' ∧ Joint q q' := by
  constructor
  · rintro ⟨r, rfl | ⟨a, ha, rfl⟩, h⟩
    · obtain ⟨rfl, rfl, rfl, hp⟩ := (prefix_cat_step_iff hq' hq).mp h
      exact ⟨rfl, rfl, rfl, q, Prefix.refl _, hp⟩
    have ha' : tgt q = some (src a) := by rwa [tgt_cat (tgt_step_eq hq)] at ha
    rw [cat_assoc (tgt_step_eq hq) ha'] at h
    obtain ⟨rfl, rfl, rfl, hp⟩ :=
      (prefix_cat_step_iff hq' (by rw [src_cat ha', hq])).mp h
    exact ⟨rfl, rfl, rfl, cat q a, prefix_cat ha', hp⟩
  · rintro ⟨rfl, rfl, rfl, r, h₁, h₂⟩
    exact ⟨cat (step s l t) r, h₁.cat_left (tgt_step_eq hq), h₂.cat_left (tgt_step_eq hq')⟩

end StepObs

namespace Flagged

/-- A step in front, as an order embedding of flagged observations. -/
theorem cat_step_le_iff {s s' : S} {l l' : L} {t t' : S} {q q' : P S L} {st st' : Status}
    (hq : src q = t) (hq' : src q' = t') :
    (⟨cat (step s l t) q, st⟩ : Flagged (P S L)) ≤ ⟨cat (step s' l' t') q', st'⟩ ↔
      s = s' ∧ l = l' ∧ t = t' ∧ (⟨q, st⟩ : Flagged (P S L)) ≤ ⟨q', st'⟩ := by
  constructor
  · intro h
    rcases le_iff.mp h with e | ⟨hs, hp⟩ | ⟨hs, hp⟩ | ⟨hs, hs', hj⟩ | ⟨e, hi⟩
    · rw [Flagged.mk.injEq] at e
      have hst := e.2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := cat_step_inj hq hq' e.1
      exact ⟨rfl, rfl, rfl, by rw [hst]⟩
    · obtain ⟨rfl, rfl, rfl, hp'⟩ := (prefix_cat_step_iff hq hq').mp hp
      exact ⟨rfl, rfl, rfl, le_of_fail hs hp'⟩
    · obtain ⟨rfl, rfl, rfl, hp'⟩ := (prefix_cat_step_iff hq' hq).mp hp
      exact ⟨rfl, rfl, rfl, le_of_abort hs hp'⟩
    · obtain ⟨rfl, rfl, rfl, hj'⟩ := (joint_cat_step_iff hq hq').mp hj
      exact ⟨rfl, rfl, rfl, le_of_joint hs hs' hj'⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := cat_step_inj hq hq' e
      refine ⟨rfl, rfl, rfl, le_of_tgt_none rfl ?_⟩
      change tgt (cat (step s l t) q) = none at hi
      rwa [tgt_cat (tgt_step_eq hq)] at hi
  · rintro ⟨rfl, rfl, rfl, h⟩
    rcases le_iff.mp h with e | ⟨hs, hp⟩ | ⟨hs, hp⟩ | ⟨hs, hs', hj⟩ | ⟨e, hi⟩
    · rw [Flagged.mk.injEq] at e
      rw [e.1, e.2]
    · exact le_of_fail hs (hp.cat_left (tgt_step_eq hq))
    · exact le_of_abort hs (hp.cat_left (tgt_step_eq hq'))
    · exact le_of_joint hs hs' ((joint_cat_step_iff hq hq').mpr ⟨rfl, rfl, rfl, hj⟩)
    · change q = q' at e
      subst e
      refine le_of_tgt_none rfl ?_
      change tgt (cat (step s l t) q) = none
      rwa [tgt_cat (tgt_step_eq hq)]

/-- Below a step-headed observation: an immediate failure, or the same step in front of
something below the rest. -/
theorem le_cat_step_cases {x : Flagged (P S L)} {s : S} {l : L} {t : S} {q : P S L}
    {st : Status} (hq : src q = t) (h : x ≤ ⟨cat (step s l t) q, st⟩) :
    x ∈ lowerClosure (Flagged.fails (P S L)) ∨
      ∃ q₀, src q₀ = t ∧ x = ⟨cat (step s l t) q₀, x.st⟩ ∧
        (⟨q₀, x.st⟩ : Flagged (P S L)) ≤ ⟨q, st⟩ := by
  rcases cases x.obs with hu | ⟨l₀, t₀, q₀, hq₀, he⟩
  · have hfail : x.st = .fail → x ∈ lowerClosure (Flagged.fails (P S L)) := fun hs =>
      mem_lowerClosure.mpr ⟨_, ⟨src x.obs, rfl⟩, le_of_eq (Flagged.ext hu hs)⟩
    rcases le_iff.mp h with e | ⟨hs, -⟩ | ⟨-, hp⟩ | ⟨hs, -, -⟩ | ⟨e, -⟩
    · exact absurd (hu.symm.trans (congrArg Flagged.obs e)).symm (cat_step_ne_unit hq _)
    · exact Or.inl (hfail hs)
    · exact absurd (hu ▸ hp) (not_prefix_cat_step_unit hq _)
    · exact Or.inl (hfail hs)
    · exact absurd (hu.symm.trans e).symm (cat_step_ne_unit hq _)
  · have hx : x = ⟨cat (step (src x.obs) l₀ t₀) q₀, x.st⟩ := Flagged.ext he rfl
    rw [hx] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (cat_step_le_iff hq₀ hq).mp h
    exact Or.inr ⟨q₀, hq₀.trans h₃, Flagged.ext (he.trans (by rw [h₁, h₂, h₃])) rfl, h₄⟩

end Flagged

namespace Cmd

/-- One terminated step, from a set of steps. -/
def stepsCmd (T : Set (S × L × S)) : Cmd (Flagged.fails (P S L)) :=
  ⟨lowerClosure ((fun e : S × L × S => (⟨step e.1 e.2.1 e.2.2, .done⟩ : Flagged (P S L))) '' T ∪
    Flagged.fails (P S L)), fun _ hz => subset_lowerClosure (Or.inr hz)⟩

theorem cat_step_not_mem_bot {s : S} {l : L} {t : S} {q : P S L} (hq : src q = t)
    (st : Status) : (⟨cat (step s l t) q, st⟩ : Flagged (P S L)) ∉
      lowerClosure (Flagged.fails (P S L)) := fun h => by
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp h
  rcases le_iff.mp hle with e | ⟨-, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
  · exact cat_step_ne_unit hq o (congrArg Flagged.obs e)
  · exact not_prefix_cat_step_unit hq o hp
  · cases e
  · cases e
  · exact cat_step_ne_unit hq o e

/-- A step-headed command: an immediate failure, or below a step from `T` in front of
something in `c`. -/
theorem mem_stepsCmd_seq {T : Set (S × L × S)} {c : Cmd (Flagged.fails (P S L))}
    {x : Flagged (P S L)} :
    x ∈ (stepsCmd T ⨾ c).carrier ↔ x ∈ lowerClosure (Flagged.fails (P S L)) ∨
      ∃ s l t q st, (s, l, t) ∈ T ∧ src q = t ∧ (⟨q, st⟩ : Flagged (P S L)) ∈ c.carrier ∧
        x ≤ ⟨cat (step s l t) q, st⟩ := by
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, hx⟩ := mem_seq.mp hx
    obtain ⟨y, hy | hy, hay⟩ := mem_lowerClosure.mp ha
    · obtain ⟨⟨s, l, t⟩, hT, rfl⟩ := hy
      have hx' := hx.trans (sq_mono_left b hay)
      by_cases h : tgt (step (P := P) s l t) = src b.obs
      · rw [sq_done_pos h] at hx'
        exact Or.inr ⟨s, l, t, b.obs, b.st, hT,
          (Option.some_injective _ ((tgt_step s l t).symm.trans h)).symm, hb, hx'⟩
      · rw [sq_done_neg h] at hx'
        refine Or.inr ⟨s, l, t, unit t, .fail, hT, src_unit t, c.fails ⟨t, rfl⟩, ?_⟩
        rwa [show cat (step s l t) (unit t) = (step s l t : P S L) from cat_unit (tgt_step s l t)]
    · exact Or.inl ((lowerClosure _).lower hx (sq_mem_bot b (mem_lowerClosure.mpr ⟨y, hy, hay⟩)))
  · rintro (hx | ⟨s, l, t, q, st, hT, hq, hc, hx⟩)
    · exact mem_of_mem_bot _ hx
    · exact mem_seq.mpr ⟨⟨step s l t, .done⟩, subset_lowerClosure (Or.inl ⟨(s, l, t), hT, rfl⟩),
        ⟨q, st⟩, hc, hx.trans_eq (sq_done_pos (y := ⟨q, st⟩) (tgt_step_eq hq)).symm⟩

theorem aborts_stepsCmd_seq {T : Set (S × L × S)} {c : Cmd (Flagged.fails (P S L))} {p : P S L}
    (h : Aborts (stepsCmd T ⨾ c).carrier p) :
    ∃ s l t p₁, (s, l, t) ∈ T ∧ src p₁ = t ∧ p = cat (step s l t) p₁ ∧ Aborts c.carrier p₁ := by
  rcases mem_stepsCmd_seq.mp h with h | ⟨s, l, t, q, st, hT, hq, hc, hx⟩
  · exact absurd h (not_mem_bot_of_abort rfl)
  rcases le_cat_step_cases hq hx with h | ⟨q₀, hq₀, he, hle⟩
  · exact absurd h (not_mem_bot_of_abort rfl)
  exact ⟨s, l, t, q₀, hT, hq₀, congrArg Flagged.obs he, c.carrier.lower hle hc⟩

theorem passes_stepsCmd_seq {T : Set (S × L × S)} {c : Cmd (Flagged.fails (P S L))} {s : S}
    {l : L} {t : S} {p₁ : P S L} (hp₁ : src p₁ = t)
    (h : Passes (stepsCmd T ⨾ c).carrier (cat (step s l t) p₁)) :
    (s, l, t) ∈ T ∧ Passes c.carrier p₁ := by
  rcases mem_stepsCmd_seq.mp h with h | ⟨s', l', t', q, st, hT, hq, hc, hx⟩
  · exact absurd h (cat_step_not_mem_bot hp₁ _)
  obtain ⟨rfl, rfl, rfl, hle⟩ := (cat_step_le_iff hp₁ hq).mp hx
  exact ⟨hT, c.carrier.lower hle hc⟩

theorem mem_stepsCmd_seq_of {T : Set (S × L × S)} {c : Cmd (Flagged.fails (P S L))} {s : S}
    {l : L} {t : S} {q : P S L} {st : Status} (hT : (s, l, t) ∈ T) (hq : src q = t)
    (hc : (⟨q, st⟩ : Flagged (P S L)) ∈ c.carrier) :
    (⟨cat (step s l t) q, st⟩ : Flagged (P S L)) ∈ (stepsCmd T ⨾ c).carrier :=
  mem_stepsCmd_seq.mpr (Or.inr ⟨s, l, t, q, st, hT, hq, hc, le_rfl⟩)

/-- Step-headed commands synchronise under `⋒`, step by step. -/
theorem stepsCmd_seq_conj (T₁ T₂ : Set (S × L × S)) (c d : Cmd (Flagged.fails (P S L))) :
    (stepsCmd T₁ ⨾ c) ⋒ (stepsCmd T₂ ⨾ d) = stepsCmd (T₁ ∩ T₂) ⨾ (c ⋒ d) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_conj.mp hx with ⟨h₁, h₂⟩ | ⟨p, hk, hxp⟩
    · rcases mem_stepsCmd_seq.mp h₁ with h | ⟨s, l, t, q, st, hT, hq, hc, hx₁⟩
      · exact mem_of_mem_bot _ h
      rcases le_cat_step_cases hq hx₁ with h | ⟨q₀, hq₀, hxe, hle⟩
      · exact mem_of_mem_bot _ h
      rcases mem_stepsCmd_seq.mp h₂ with h | ⟨s', l', t', q', st', hT', hq', hd, hx₂⟩
      · exact mem_of_mem_bot _ h
      rw [hxe] at hx₂ ⊢
      obtain ⟨rfl, rfl, rfl, hle'⟩ := (cat_step_le_iff hq₀ hq').mp hx₂
      exact mem_stepsCmd_seq_of ⟨hT, hT'⟩ hq₀
        (mem_conj.mpr (Or.inl ⟨c.carrier.lower hle hc, d.carrier.lower hle' hd⟩))
    · rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨s, l, t, p₁, hT, hp₁, rfl, hab⟩ := aborts_stepsCmd_seq ha
        obtain ⟨hT', hpa⟩ := passes_stepsCmd_seq hp₁ hb
        exact (stepsCmd (T₁ ∩ T₂) ⨾ (c ⋒ d)).carrier.lower hxp (mem_stepsCmd_seq_of ⟨hT, hT'⟩ hp₁
          (mem_conj.mpr (Or.inr ⟨p₁, Or.inl ⟨hab, hpa⟩, le_rfl⟩)))
      · obtain ⟨s, l, t, p₁, hT', hp₁, rfl, hab⟩ := aborts_stepsCmd_seq hb
        obtain ⟨hT, hpa⟩ := passes_stepsCmd_seq hp₁ ha
        exact (stepsCmd (T₁ ∩ T₂) ⨾ (c ⋒ d)).carrier.lower hxp (mem_stepsCmd_seq_of ⟨hT, hT'⟩ hp₁
          (mem_conj.mpr (Or.inr ⟨p₁, Or.inr ⟨hpa, hab⟩, le_rfl⟩)))
  · rcases mem_stepsCmd_seq.mp hx with h | ⟨s, l, t, q, st, ⟨hT, hT'⟩, hq, hcd, hx⟩
    · exact mem_of_mem_bot _ h
    refine ((stepsCmd T₁ ⨾ c) ⋒ (stepsCmd T₂ ⨾ d)).carrier.lower hx ?_
    rcases mem_conj.mp hcd with ⟨hc, hd⟩ | ⟨p₁, hk, hqp⟩
    · exact mem_conj.mpr (Or.inl ⟨mem_stepsCmd_seq_of hT hq hc, mem_stepsCmd_seq_of hT' hq hd⟩)
    · have hp₁ : src p₁ = t := (src_eq_of_le hqp).symm.trans hq
      refine mem_conj.mpr (Or.inr ⟨cat (step s l t) p₁, ?_, (cat_step_le_iff hq hp₁).mpr
        ⟨rfl, rfl, rfl, hqp⟩⟩)
      rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨mem_stepsCmd_seq_of hT hp₁ ha, mem_stepsCmd_seq_of hT' hp₁ hb⟩
      · exact Or.inr ⟨mem_stepsCmd_seq_of hT hp₁ ha, mem_stepsCmd_seq_of hT' hp₁ hb⟩

end Cmd

/-! ### Relabelling step-headed commands -/

namespace Cmd

open Indexed

/-- Relabel a set of steps. -/
def relSteps {L' : Type} (g : L → L') (T : Set (S × L × S)) : Set (S × L' × S) :=
  (fun e => (e.1, g e.2.1, e.2.2)) '' T

/-- The steps that relabel into `T`. -/
def preSteps {L' : Type} (g : L → L') (T : Set (S × L' × S)) : Set (S × L × S) :=
  (fun e => (e.1, g e.2.1, e.2.2)) ⁻¹' T

theorem rel_cat_step {L' : Type} (g : L → L') {s : S} {l : L} {t : S} {q : P S L}
    (hq : src q = t) (st : Status) :
    rel (P := P S) g ⟨cat (step s l t) q, st⟩ =
      ⟨cat (step s (g l) t) (IndexedObs.map id g q), st⟩ := by
  refine Flagged.ext ?_ rfl
  change IndexedObs.map id g (cat (step s l t) q) = _
  rw [(IndexedObs.map id g).map_cat (tgt_step_eq hq), map_step]
  rfl

omit [StepObs P] in
theorem src_map_id {L' : Type} (g : L → L') (q : P S L) :
    src (IndexedObs.map id g q) = src q := by
  rw [(IndexedObs.map id g).src_map, obj_map]
  rfl

/-- Pulling back a step-headed command along a map of labels. -/
theorem pull_stepsCmd_seq {L' : Type} (g : L → L') (T : Set (S × L' × S))
    (c : Cmd (Flagged.fails (P S L'))) :
    pull (rel (P := P S) g) (stepsCmd T ⨾ c) = stepsCmd (preSteps g T) ⨾ pull (rel g) c := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_stepsCmd_seq.mp (show rel g x ∈ (stepsCmd T ⨾ c).carrier from hx) with
      h | ⟨s, l, t, q, st, hT, hq, hc, hx⟩
    · exact mem_of_mem_bot _ (mem_bot_of_rel g h)
    rcases StepObs.cases x.obs with hu | ⟨l₀, t₀, q₀, hq₀, he⟩
    · have hx' : rel (P := P S) g x ∈ lowerClosure (Flagged.fails (P S L')) := by
        rcases le_cat_step_cases hq hx with h | ⟨q₁, hq₁, he', -⟩
        · exact h
        · refine absurd ?_ (cat_step_ne_unit (P := P) (s := s) (l := l) (q := q₁) hq₁ (src x.obs))
          have h₁ : (rel (P := P S) g x).obs = cat (step s l t) q₁ := congrArg Flagged.obs he'
          rw [← h₁]
          change IndexedObs.map id g x.obs = unit (src x.obs)
          rw [congrArg (IndexedObs.map id g) hu, (IndexedObs.map id g).map_unit, obj_map]
          rfl
      exact mem_of_mem_bot _ (mem_bot_of_rel g hx')
    · have hxe : x = ⟨cat (step (src x.obs) l₀ t₀) q₀, x.st⟩ := Flagged.ext he rfl
      rw [hxe, rel_cat_step g hq₀] at hx
      obtain ⟨hs, hl, ht, hle⟩ := (cat_step_le_iff (by rw [src_map_id, hq₀]) hq).mp hx
      rw [hxe]
      refine mem_stepsCmd_seq_of (show (src x.obs, g l₀, t₀) ∈ T by rw [hs, hl, ht]; exact hT)
        hq₀ ?_
      exact c.carrier.lower hle hc
  · rcases mem_stepsCmd_seq.mp hx with h | ⟨s, l, t, q, st, hT, hq, hc, hx⟩
    · exact mem_of_mem_bot _ h
    refine (pull (rel (P := P S) g) (stepsCmd T ⨾ c)).carrier.lower hx ?_
    change rel g ⟨cat (step s l t) q, st⟩ ∈ (stepsCmd T ⨾ c).carrier
    rw [rel_cat_step g hq]
    exact mem_stepsCmd_seq_of hT (by rw [src_map_id, hq]) hc

/-- Pushing forward a step command along a map of labels. -/
theorem push_stepsCmd {L' : Type} (g : L → L') (T : Set (S × L × S)) :
    push (rel (P := P S) g) (stepsCmd T) = stepsCmd (relSteps g T) := by
  have hstep (s : S) (l : L) (t : S) : rel (P := P S) g ⟨step s l t, .done⟩ =
      ⟨step s (g l) t, .done⟩ :=
    Flagged.ext (map_step id g s l t) rfl
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨a, ha, hxa⟩ := mem_push.mp hx
    obtain ⟨y, hy | hy, hay⟩ := mem_lowerClosure.mp ha
    · obtain ⟨⟨s, l, t⟩, hT, rfl⟩ := hy
      refine mem_lowerClosure.mpr ⟨_, Or.inl ⟨(s, g l, t), ⟨(s, l, t), hT, rfl⟩, rfl⟩, ?_⟩
      exact hxa.trans ((rel (P := P S) g).monotone hay |>.trans_eq (hstep s l t))
    · exact mem_of_mem_bot _ ((lowerClosure _).lower hxa
        (rel_mem_bot g (mem_lowerClosure.mpr ⟨y, hy, hay⟩)))
  · obtain ⟨y, hy | hy, hxy⟩ := mem_lowerClosure.mp hx
    · obtain ⟨_, ⟨⟨s, l, t⟩, hT, rfl⟩, rfl⟩ := hy
      exact mem_push.mpr ⟨⟨step s l t, .done⟩,
        subset_lowerClosure (Or.inl ⟨(s, l, t), hT, rfl⟩), hxy.trans_eq (hstep s l t).symm⟩
    · exact mem_of_mem_bot _ (mem_lowerClosure.mpr ⟨y, hy, hxy⟩)

/-- Step-headed commands synchronise under `∥`, step by step. -/
theorem stepsCmd_seq_par (T₁ T₂ : Set (S × Agent × S)) (c d : Cmd (Flagged.fails (P S Agent))) :
    par (span (P S)) (stepsCmd T₁ ⨾ c) (stepsCmd T₂ ⨾ d) =
      stepsCmd (relSteps Agent2.merge (preSteps Agent2.fst T₁ ∩ preSteps Agent2.snd T₂)) ⨾
        par (span (P S)) c d := by
  change push (rel (P := P S) Agent2.merge) (pull (rel (P := P S) Agent2.fst)
      (stepsCmd T₁ ⨾ c) ⋒ pull (rel (P := P S) Agent2.snd) (stepsCmd T₂ ⨾ d)) =
    _ ⨾ push (rel (P := P S) Agent2.merge) (pull (rel (P := P S) Agent2.fst) c ⋒
      pull (rel (P := P S) Agent2.snd) d)
  rw [pull_stepsCmd_seq, pull_stepsCmd_seq, stepsCmd_seq_conj]
  exact (push_seq (Indexed.obj_surjective (P := P S) Agent2.merge)
    (Indexed.obj_injective _) _ _).trans
    (congrArg (· ⨾ _) (push_stepsCmd _ _))

end Cmd

/-! ### Steps of the program and its environment -/

namespace Cmd

open Indexed

/-- The steps labelled `l` between states related by `r`. -/
def labelled (l : L) (r : Set (S × S)) : Set (S × L × S) := {e | e.2.1 = l ∧ (e.1, e.2.2) ∈ r}

theorem stepCmd_eq (l : L) (r : Set (S × S)) :
    stepCmd (P := P) l r = stepsCmd (labelled l r) := by
  refine Cmd.ext (congrArg (fun A => lowerClosure (A ∪ Flagged.fails (P S L)))
    (Set.ext fun x => ?_))
  constructor
  · rintro ⟨⟨s, t⟩, h, rfl⟩
    exact ⟨(s, l, t), ⟨rfl, h⟩, rfl⟩
  · rintro ⟨⟨s, l', t⟩, ⟨rfl, h⟩, rfl⟩
    exact ⟨(s, t), h, rfl⟩

theorem stepsCmd_union (T T' : Set (S × L × S)) :
    stepsCmd (P := P) (T ∪ T') = stepsCmd T ⊔ stepsCmd T' := by
  refine Cmd.ext ?_
  change lowerClosure _ = lowerClosure _ ⊔ lowerClosure _
  rw [← lowerClosure_union, Set.image_union]
  congr 1
  ext x
  simp only [Set.mem_union]
  tauto

theorem stepsCmd_empty : stepsCmd (P := P) (∅ : Set (S × L × S)) = ⊥ := by
  refine Cmd.ext ?_
  change lowerClosure _ = lowerClosure _
  rw [Set.image_empty, Set.empty_union]

omit [StepObs P] in
theorem mem_nil {x : Flagged (P S L)} :
    x ∈ (nil : Cmd (Flagged.fails (P S L))).carrier ↔
      x.obs = unit (src x.obs) ∧ x.st ≠ .abort := by
  constructor
  · intro hx
    obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp hx
    rcases le_iff.mp hle with e | ⟨hs, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
    · rw [e, src_unit]
      exact ⟨rfl, by simp⟩
    · rw [prefix_unit hp, src_unit, hs]
      exact ⟨rfl, by simp⟩
    · cases e
    · cases e
    · rw [e] at hi
      simp [tgt_unit] at hi
  · rintro ⟨hu, hs⟩
    refine mem_lowerClosure.mpr ⟨_, ⟨src x.obs, rfl⟩, ?_⟩
    obtain ⟨o, st⟩ := x
    change o = unit (src o) at hu
    cases st with
    | abort => exact absurd rfl hs
    | fail =>
      refine le_of_fail rfl ?_
      change Prefix o (unit (src o))
      rw [← hu]
      exact Prefix.refl _
    | done => exact le_of_eq (Flagged.ext hu rfl)

omit [StepObs P] in
theorem rel_unit {L' : Type} (g : L → L') (o : S) (st : Status) :
    rel (P := P S) g ⟨unit o, st⟩ = ⟨unit o, st⟩ := by
  refine Flagged.ext ?_ rfl
  change IndexedObs.map id g (unit o) = unit o
  rw [(IndexedObs.map id g).map_unit, obj_map]
  rfl

omit [StepObs P] in
theorem pull_rel_nil {L' : Type} (g : L → L') :
    pull (rel (P := P S) g) nil = nil := by
  refine Cmd.ext (SetLike.ext fun x => ?_)
  change rel g x ∈ (nil : Cmd _).carrier ↔ x ∈ (nil : Cmd _).carrier
  rw [mem_nil, mem_nil]
  constructor
  · rintro ⟨hu, hs⟩
    exact ⟨unit_of_map (P := P) hu, hs⟩
  · rintro ⟨hu, hs⟩
    obtain ⟨o, st⟩ := x
    change o = unit (src o) at hu
    rw [hu, rel_unit]
    exact ⟨by rw [src_unit], hs⟩

omit [StepObs P] in
theorem push_rel_nil {L' : Type} (g : L → L') :
    push (rel (P := P S) g) nil = nil := by
  refine le_antisymm ((gc_push_pull _).l_le (pull_rel_nil g).ge) fun x hx => ?_
  obtain ⟨hu, hs⟩ := mem_nil.mp hx
  refine mem_push.mpr ⟨⟨unit (src x.obs), x.st⟩, mem_nil.mpr ⟨by rw [src_unit], hs⟩, ?_⟩
  rw [rel_unit]
  exact le_of_eq (Flagged.ext hu rfl)

/-- `nil` meets no step. -/
theorem nil_conj_stepsCmd_seq (T : Set (S × L × S)) (c : Cmd (Flagged.fails (P S L))) :
    nil ⋒ (stepsCmd T ⨾ c) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rcases mem_conj.mp hx with ⟨h₁, h₂⟩ | ⟨p, ⟨ha, -⟩ | ⟨hpn, hb⟩, -⟩
  · rcases mem_stepsCmd_seq.mp h₂ with h | ⟨s, l, t, q, st, -, hq, -, hx'⟩
    · exact h
    rcases le_cat_step_cases hq hx' with h | ⟨q₀, hq₀, he, -⟩
    · exact h
    exact absurd ((congrArg Flagged.obs he).symm.trans (mem_nil.mp h₁).1)
      (cat_step_ne_unit hq₀ _)
  · exact absurd rfl (mem_nil.mp ha).2
  · obtain ⟨s, l, t, p₁, -, hp₁, rfl, -⟩ := aborts_stepsCmd_seq hb
    exact absurd (mem_nil.mp hpn).1 (cat_step_ne_unit hp₁ _)

omit [StepObs P] in
theorem par_nil_nil' : par (span (P S)) nil nil = nil := by
  change push (rel (P := P S) Agent2.merge) (pull (rel (P := P S) Agent2.fst) nil ⋒
    pull (rel (P := P S) Agent2.snd) nil) = nil
  rw [pull_rel_nil, pull_rel_nil, conj_idem, push_rel_nil]

/-- `nil` synchronises with no step. -/
theorem nil_par_stepsCmd_seq (T : Set (S × Agent × S)) (c : Cmd (Flagged.fails (P S Agent))) :
    par (span (P S)) nil (stepsCmd T ⨾ c) = ⊥ := by
  change push (rel (P := P S) Agent2.merge) (pull (rel (P := P S) Agent2.fst) nil ⋒
    pull (rel (P := P S) Agent2.snd) (stepsCmd T ⨾ c)) = ⊥
  rw [pull_rel_nil, pull_stepsCmd_seq, nil_conj_stepsCmd_seq]
  exact (gc_push_pull _).l_bot

theorem stepsCmd_par (T₁ T₂ : Set (S × Agent × S)) :
    par (span (P S)) (stepsCmd T₁) (stepsCmd T₂) =
      stepsCmd (relSteps Agent2.merge (preSteps Agent2.fst T₁ ∩ preSteps Agent2.snd T₂)) := by
  have := stepsCmd_seq_par (P := P) T₁ T₂ nil nil
  rwa [seq_nil, seq_nil, par_nil_nil', seq_nil] at this

theorem stepsCmd_conj (T₁ T₂ : Set (S × L × S)) :
    stepsCmd (P := P) T₁ ⋒ stepsCmd T₂ = stepsCmd (T₁ ∩ T₂) := by
  have := stepsCmd_seq_conj (P := P) T₁ T₂ nil nil
  rwa [seq_nil, seq_nil, conj_idem, seq_nil] at this

theorem atom_eq (g r : Set (S × S)) :
    stepCmd (P := P) Agent.prog g ⊔ stepCmd Agent.env r =
      stepsCmd (labelled Agent.prog g ∪ labelled Agent.env r) := by
  rw [stepsCmd_union, stepCmd_eq, stepCmd_eq]

theorem relSteps_pp (r s : Set (S × S)) :
    relSteps Agent2.merge (preSteps Agent2.fst (labelled Agent.prog r) ∩
      preSteps Agent2.snd (labelled Agent.prog s)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨⟨a, k, b⟩, ⟨⟨h₁, -⟩, h₂, -⟩, -⟩
  cases k <;> simp_all [RGAlgebra.Thread2.fst, RGAlgebra.Thread2.snd]

theorem relSteps_pe (r s : Set (S × S)) :
    relSteps Agent2.merge (preSteps Agent2.fst (labelled Agent.prog r) ∩
      preSteps Agent2.snd (labelled Agent.env s)) = labelled Agent.prog (r ∩ s) := by
  ext ⟨a, l, b⟩
  constructor
  · rintro ⟨⟨a', k, b'⟩, ⟨⟨h₁, hr⟩, h₂, hs⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases k <;> simp_all [RGAlgebra.Thread2.fst, RGAlgebra.Thread2.snd,
        RGAlgebra.Thread2.merge, labelled]
  · rintro ⟨rfl, hr, hs⟩
    exact ⟨(a, .left, b), ⟨⟨rfl, hr⟩, rfl, hs⟩, rfl⟩

theorem relSteps_ee (r s : Set (S × S)) :
    relSteps Agent2.merge (preSteps Agent2.fst (labelled Agent.env r) ∩
      preSteps Agent2.snd (labelled Agent.env s)) = labelled Agent.env (r ∩ s) := by
  ext ⟨a, l, b⟩
  constructor
  · rintro ⟨⟨a', k, b'⟩, ⟨⟨h₁, hr⟩, h₂, hs⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases k <;> simp_all [RGAlgebra.Thread2.fst, RGAlgebra.Thread2.snd,
        RGAlgebra.Thread2.merge, labelled]
  · rintro ⟨rfl, hr, hs⟩
    exact ⟨(a, .env, b), ⟨⟨rfl, hr⟩, rfl, hs⟩, rfl⟩

theorem labelled_inter (l : L) (r s : Set (S × S)) :
    labelled l r ∩ labelled l s = labelled l (r ∩ s) := by
  ext ⟨a, l', b⟩
  simp only [labelled, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

theorem labelled_pe (r s : Set (S × S)) :
    labelled Agent.prog r ∩ labelled Agent.env s = (∅ : Set (S × Agent × S)) := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨a, l, b⟩ ⟨⟨h₁, -⟩, h₂, -⟩
  exact absurd (h₁.symm.trans h₂) (by decide)

/-! ### Skip -/

omit [IndexedObs P] [StepObs P] in
/-- A unit in chaos does not abort. -/
theorem st_ne_abort_of_unit {x : Flagged (P S L)} (hu : x.obs = unit (src x.obs))
    (hx : x ∈ (chaos : Cmd (Flagged.fails (P S L))).carrier) : x.st ≠ .abort :=
  hx.resolve_right (by rw [hu, tgt_unit]; exact Option.some_ne_none _)

/-- A step in front changes nothing about being in chaos. -/
theorem mem_chaos_cat_step {s : S} {l : L} {t : S} {q : P S L} {st : Status} (hq : src q = t) :
    (⟨cat (step s l t) q, st⟩ : Flagged (P S L)) ∈ (chaos : Cmd (Flagged.fails (P S L))).carrier ↔
      (⟨q, st⟩ : Flagged (P S L)) ∈ (chaos : Cmd (Flagged.fails (P S L))).carrier := by
  change st ≠ .abort ∨ tgt (cat (step s l t) q) = none ↔ st ≠ .abort ∨ tgt q = none
  rw [tgt_cat (tgt_step_eq hq)]

theorem skip_cons {s t : S} {q : P S Agent} {st : Status} (hq : src q = t)
    (h : (⟨q, st⟩ : Flagged (P S Agent)) ∈ (skip (P := P S)).carrier) :
    (⟨cat (step s Agent.env t) q, st⟩ : Flagged (P S Agent)) ∈ (skip (P := P S)).carrier := by
  obtain ⟨y, hy, hle⟩ := mem_push.mp h
  have hy' : src y.obs = t := by
    rw [← src_map_id envOnly y.obs]
    exact (src_eq_of_le hle).symm.trans hq
  refine mem_push.mpr ⟨⟨cat (step s () t) y.obs, y.st⟩, (mem_chaos_cat_step hy').mpr hy, ?_⟩
  rw [rel_cat_step envOnly hy']
  exact (cat_step_le_iff hq (by rw [src_map_id, hy'])).mpr ⟨rfl, rfl, rfl, hle⟩

/-- `skip` unfolds into environment steps, so it is below any number of them, by coinduction.
This needs no finiteness. -/
theorem skip_le_iter :
    skip (P := P S) ≤ RGAlgebra.iter (stepCmd (P := P) Agent.env (univ : Set (S × S))) := by
  rw [stepCmd_eq]
  refine RGAlgebra.le_iter fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_push.mp hx
  refine (nil ⊔ stepsCmd (labelled Agent.env univ) ⨾ skip (P := P S)).carrier.lower hxy ?_
  rcases StepObs.cases y.obs with hu | ⟨u, t, q, hq, he⟩
  · refine LowerSet.mem_sup_iff.mpr (Or.inl (mem_nil.mpr ⟨?_,
      st_ne_abort_of_unit (x := y) (by rw [hu, src_unit]) hy⟩))
    change IndexedObs.map id envOnly y.obs = unit (src (IndexedObs.map id envOnly y.obs))
    rw [src_map_id, congrArg (IndexedObs.map id envOnly) hu,
      (IndexedObs.map id envOnly).map_unit, obj_map]
    rfl
  · refine LowerSet.mem_sup_iff.mpr (Or.inr ?_)
    have hye : y = ⟨cat (step (src y.obs) u t) q, y.st⟩ := Flagged.ext he rfl
    rw [hye, rel_cat_step envOnly hq]
    exact mem_stepsCmd_seq_of ⟨rfl, trivial⟩ (by rw [src_map_id, hq])
      (mem_push.mpr ⟨⟨q, y.st⟩, (mem_chaos_cat_step hq).mp (hye ▸ hy), le_rfl⟩)

/-- Chaos unfolds into steps of either kind, so it is below any number of them, by
coinduction. This needs no finiteness. -/
theorem chaos_le_iter :
    (chaos : Cmd (Flagged.fails (P S Agent))) ≤
      RGAlgebra.iter (stepCmd (P := P) Agent.prog univ ⊔ stepCmd Agent.env univ) := by
  rw [atom_eq]
  refine RGAlgebra.le_iter fun x hx => LowerSet.mem_sup_iff.mpr ?_
  rcases StepObs.cases x.obs with hu | ⟨l, t, q, hq, he⟩
  · exact Or.inl (mem_nil.mpr ⟨hu, st_ne_abort_of_unit hu hx⟩)
  · refine Or.inr ?_
    have hxe : x = ⟨cat (step (src x.obs) l t) q, x.st⟩ := Flagged.ext he rfl
    rw [hxe]
    exact mem_stepsCmd_seq_of (by cases l <;> simp [labelled]) hq
      ((mem_chaos_cat_step hq).mp (hxe ▸ hx))

/-! ### Finite observations, and limits of them

The converse inclusions, and infinite synchronisation, hold when observations are the completion
of the finite ones by ω-chains (`CompleteSteps`). Finite observations are handled by induction on
`FinSteps`. For an infinite one, a chain of finite observations is chosen one step at a time, and
its limit is the observation wanted. -/

omit [StepObs P] in
/-- Below a unit that does not abort, an observation is finite. -/
theorem tgt_ne_none_of_le_unit {x : Flagged (P S L)} {o : S} {st : Status} (hst : st ≠ .abort)
    (h : x ≤ ⟨unit o, st⟩) : tgt x.obs ≠ none := by
  have hu : x.obs = unit o := by
    rcases le_iff.mp h with e | ⟨-, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
    · exact congrArg Flagged.obs e
    · exact prefix_unit hp
    · exact absurd e hst
    · exact absurd e hst
    · exact e
  rw [hu, tgt_unit]
  exact Option.some_ne_none o

omit [StepObs P] in
theorem tgt_ne_none_of_mem_bot {x : Flagged (P S L)}
    (h : x ∈ lowerClosure (Flagged.fails (P S L))) : tgt x.obs ≠ none := by
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp h
  exact tgt_ne_none_of_le_unit (st := .fail) (by simp) hle

omit [StepObs P] in
theorem tgt_ne_none_of_mem_nil {x : Flagged (P S L)}
    (h : x ∈ (nil : Cmd (Flagged.fails (P S L))).carrier) : tgt x.obs ≠ none := by
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp h
  exact tgt_ne_none_of_le_unit (st := .done) (by simp) hle

/-- An infinite observation below a step-headed unfolding unfolds: a first step of `T`, and the
rest, again below. -/
theorem exists_unfold {T : Set (S × L × S)} {b X : Cmd (Flagged.fails (P S L))}
    (hb : ∀ x ∈ b.carrier, tgt x.obs ≠ none) (hX : X ≤ b ⊔ stepsCmd T ⨾ X)
    {x : Flagged (P S L)} (hx : x ∈ X.carrier) (hi : tgt x.obs = none) :
    ∃ s l t q, (s, l, t) ∈ T ∧ src q = t ∧ x.obs = cat (step s l t) q ∧
      (⟨q, x.st⟩ : Flagged (P S L)) ∈ X.carrier := by
  rcases LowerSet.mem_sup_iff.mp (hX hx) with h | h
  · exact absurd hi (hb x h)
  rcases mem_stepsCmd_seq.mp h with h | ⟨s, l, t, q, st, hT, hq, hc, hx'⟩
  · exact absurd hi (tgt_ne_none_of_mem_bot h)
  rcases le_cat_step_cases hq hx' with h | ⟨q₀, hq₀, he, hle⟩
  · exact absurd hi (tgt_ne_none_of_mem_bot h)
  exact ⟨s, l, t, q₀, hT, hq₀, congrArg Flagged.obs he, X.carrier.lower hle hc⟩

/-- On finite observations, a step-headed unfolding has at most one fixpoint: anything of finitely
many steps that unfolds into a step of `T` before something of its own is below anything closed
under that unfolding. By induction on `FinSteps`. Not on infinite observations: the least
fixpoint of `x ↦ T ⨾ x` has only failed prefixes, the greatest the infinite runs. -/
theorem le_of_guarded_fin {T : Set (S × L × S)} {b X Y : Cmd (Flagged.fails (P S L))}
    (hX : X ≤ b ⊔ stepsCmd T ⨾ X) (hY : b ⊔ stepsCmd T ⨾ Y ≤ Y) {x : Flagged (P S L)}
    (hx : x ∈ X.carrier) (hf : FinSteps x.obs) : x ∈ Y.carrier := by
  obtain ⟨p, st⟩ := x
  change FinSteps p at hf
  induction hf generalizing st with
  | unit o =>
    rcases LowerSet.mem_sup_iff.mp (hX hx) with h | h
    · exact hY (LowerSet.mem_sup_iff.mpr (Or.inl h))
    rcases mem_stepsCmd_seq.mp h with h | ⟨s, l, t, q, st', hT, hq, hc, hx'⟩
    · exact mem_of_mem_bot _ h
    rcases le_cat_step_cases hq hx' with h | ⟨q₀, hq₀, he, -⟩
    · exact mem_of_mem_bot _ h
    exact absurd (congrArg Flagged.obs he).symm (cat_step_ne_unit hq₀ o)
  | @cons s l t q hq _ ih =>
    rcases LowerSet.mem_sup_iff.mp (hX hx) with h | h
    · exact hY (LowerSet.mem_sup_iff.mpr (Or.inl h))
    rcases mem_stepsCmd_seq.mp h with h | ⟨s', l', t', q', st', hT, hq', hc, hx'⟩
    · exact mem_of_mem_bot _ h
    rcases le_cat_step_cases hq' hx' with h | ⟨q₀, hq₀, he, hle⟩
    · exact mem_of_mem_bot _ h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := cat_step_inj hq hq₀ (congrArg Flagged.obs he)
    exact hY (LowerSet.mem_sup_iff.mpr (Or.inr
      (mem_stepsCmd_seq_of hT hq (ih st (X.carrier.lower hle hc)))))

section Complete

variable [CompleteSteps P]

/-- A prefix of a finite observation is finite. -/
theorem finSteps_of_prefix {p q : P S L} (h : Prefix p q) (hq : FinSteps q) : FinSteps p := by
  rcases h with rfl | ⟨s, hs, -⟩
  · exact hq
  · exact CompleteSteps.finSteps_of_tgt hs

/-- An iteration of steps never aborts: an abort is finite, and so not reached by unfolding
forever. -/
theorem iter_stepsCmd_le_chaos (T : Set (S × L × S)) :
    RGAlgebra.iter (stepsCmd (P := P) T) ≤ chaos := by
  intro x hx
  cases ht : tgt x.obs with
  | none => exact Or.inr ht
  | some o =>
    refine le_of_guarded_fin (b := nil) (RGAlgebra.iter_unfold _).le ?_ hx
      (CompleteSteps.finSteps_of_tgt ht)
    refine sup_le (fun y hy => Or.inl (mem_nil.mp hy).2) fun y hy => ?_
    rcases mem_stepsCmd_seq.mp hy with h | ⟨s, l, t, q, st, -, hq, hc, hy'⟩
    · exact mem_of_mem_bot _ h
    · exact chaos.carrier.lower hy' ((mem_chaos_cat_step hq).mpr hc)

omit [CompleteSteps P] in
/-- So far in lifting `x` along `g`: an observation `σ.1` over `L`, of finitely many steps, whose
relabelling is followed in `x` by the rest `σ.2`, which is still below `X` and still infinite. -/
def LiftStage {L' : Type} (g : L → L') (X : Cmd (Flagged.fails (P S L'))) (x : Flagged (P S L'))
    (σ : P S L × Flagged (P S L')) : Prop :=
  tgt σ.1 = some (src σ.2.obs) ∧ σ.2 ∈ X.carrier ∧ tgt σ.2.obs = none ∧
    cat (IndexedObs.map id g σ.1) σ.2.obs = x.obs ∧ σ.2.st = x.st

omit [StepObs P] in
theorem tgt_map_id {L' : Type} (g : L → L') (p : P S L) :
    tgt (IndexedObs.map id g p) = tgt p := by
  rw [SeqHom.tgt_map, obj_map, Option.map_id]
  rfl

/-- An infinite observation below a step-headed unfolding of relabelled steps is the relabelling of
one in any coinductive bound for the steps themselves. Choose, one step at a time, a step of `U`
relabelling into the observation's next step. The chosen observations form a chain, and its
limit relabels to the observation. -/
theorem mem_push_of_unfold {L' : Type} (g : L → L') {U : Set (S × L × S)}
    {b' X : Cmd (Flagged.fails (P S L'))} {Y : Cmd (Flagged.fails (P S L))}
    (hb' : ∀ x ∈ b'.carrier, tgt x.obs ≠ none) (hX : X ≤ b' ⊔ stepsCmd (relSteps g U) ⨾ X)
    (hYco : ∀ Z, Z ≤ stepsCmd U ⨾ Z → Z ≤ Y) {x : Flagged (P S L')} (hx : x ∈ X.carrier)
    (hi : tgt x.obs = none) : x ∈ (push (rel (P := P S) g) Y).carrier := by
  let M := IndexedObs.map (P := P) (id : S → S) g
  -- One more step of the lift.
  have hadv : ∀ σ : {σ // LiftStage g X x σ}, ∃ σ' : {σ // LiftStage g X x σ}, ∃ s l t,
      (s, l, t) ∈ U ∧ σ'.1.1 = cat σ.1.1 (step s l t) ∧
        σ.1.2.obs = cat (step s (g l) t) σ'.1.2.obs ∧ src σ'.1.2.obs = t := by
    rintro ⟨⟨p, r⟩, hpt, hr, hri, he, hst⟩
    obtain ⟨s, l', t, q, ⟨⟨s₀, l, t₀⟩, hU, hl⟩, hq, hrq, hqX⟩ := exists_unfold hb' hX hr hri
    simp only [Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    have hs : tgt p = some (src (step (P := P) s₀ l t₀)) := by
      rw [hpt, hrq, src_cat (tgt_step_eq hq), src_step, src_step]
    refine ⟨⟨(cat p (step s₀ l t₀), ⟨q, r.st⟩), ?_, hqX, ?_, ?_, hst⟩, s₀, l, t₀, hU, rfl, hrq, hq⟩
    · change tgt (cat p (step s₀ l t₀)) = some (src q)
      rw [tgt_cat hs, tgt_step, hq]
    · change tgt q = none
      rwa [hrq, tgt_cat (tgt_step_eq hq)] at hri
    · change cat (M (cat p (step s₀ l t₀))) q = x.obs
      rw [M.map_cat hs, cat_assoc (by rw [M.tgt_map_some hs, M.src_map])
        (by rw [show M (step s₀ l t₀) = step s₀ (g l) t₀ from map_step id g s₀ l t₀]
            exact tgt_step_eq hq),
        show M (step s₀ l t₀) = step s₀ (g l) t₀ from map_step id g s₀ l t₀, ← hrq]
      exact he
  choose adv hadv using hadv
  have hσ₀ : LiftStage g X x (unit (src x.obs), x) := by
    refine ⟨tgt_unit _, hx, hi, ?_, rfl⟩
    change cat (M (unit (src x.obs))) x.obs = x.obs
    rw [M.map_unit, obj_map]
    exact unit_cat x.obs
  let seq : ℕ → {σ // LiftStage g X x σ} := fun n =>
    Nat.rec (motive := fun _ => {σ // LiftStage g X x σ}) ⟨_, hσ₀⟩ (fun _ σ => adv σ) n
  have hseq (n : ℕ) : seq (n + 1) = adv (seq n) := rfl
  -- Where each step starts and ends.
  have hstep (n : ℕ) : ∃ s l t, (s, l, t) ∈ U ∧ (seq (n + 1)).1.1 = cat (seq n).1.1 (step s l t) ∧
      (seq n).1.2.obs = cat (step s (g l) t) (seq (n + 1)).1.2.obs ∧
      tgt (seq n).1.1 = some s ∧ src (seq (n + 1)).1.2.obs = t := by
    obtain ⟨s, l, t, hU, hp, hr, ht⟩ := hadv (seq n)
    rw [← hseq] at hp hr ht
    refine ⟨s, l, t, hU, hp, hr, ?_, ht⟩
    rw [(seq n).2.1, hr, src_cat (tgt_step_eq ht), src_step]
  -- The stages form a chain of finite observations.
  have hfin (n : ℕ) : FinSteps (seq n).1.1 := CompleteSteps.finSteps_of_tgt (seq n).2.1
  have hmono (n m : ℕ) (h : n ≤ m) : Prefix (seq n).1.1 (seq m).1.1 := by
    induction m, h using Nat.le_induction with
    | base => exact Prefix.refl _
    | succ m _ ih =>
      obtain ⟨s, l, t, -, hp, -, hs, -⟩ := hstep m
      rw [hp]
      exact ih.trans (prefix_cat (by rw [hs, src_step]))
  let I : Set (P S L) := {r | FinSteps r ∧ ∃ n, Prefix r (seq n).1.1}
  have hchain : IsChain Prefix I := by
    rintro r₁ ⟨-, n, h₁⟩ r₂ ⟨-, m, h₂⟩ -
    exact LinearPrefix.prefix_total (h₁.trans (hmono n (max n m) (le_max_left _ _)))
      (h₂.trans (hmono m (max n m) (le_max_right _ _)))
  obtain ⟨w, hw⟩ := CompleteSteps.complete I ⟨_, hfin 0, 0, Prefix.refl _⟩ (fun _ h => h.1)
    (fun q hq r hr => ⟨finSteps_of_prefix hr hq.1, hq.2.imp fun _ h => hr.trans h⟩) hchain
  have hwn (n : ℕ) : Prefix (seq n).1.1 w := (hw _ (hfin n)).mpr ⟨hfin n, n, Prefix.refl _⟩
  -- The relabelling of each stage is a prefix of `x`.
  have hxn (n : ℕ) : Prefix (M (seq n).1.1) x.obs := by
    rw [← (seq n).2.2.2.2.1]
    exact prefix_cat (by rw [tgt_map_id]; exact (seq n).2.1)
  -- A finite prefix of what remains of `x` at a stage is reached by a later stage.
  have hreach : ∀ q, FinSteps q → ∀ n, Prefix q (seq n).1.2.obs →
      ∃ m, Prefix (cat (M (seq n).1.1) q) (M (seq m).1.1) := by
    intro q hq
    induction hq with
    | unit o =>
      intro n h
      refine ⟨n, ?_⟩
      have ho : src (seq n).1.2.obs = o := by rw [h.src_eq, src_unit]
      rw [cat_unit (by rw [tgt_map_id, (seq n).2.1, ho])]
      exact Prefix.refl _
    | @cons s l t q hq _ ih =>
      intro n h
      obtain ⟨s', l', t', -, hp, hr, hs', ht'⟩ := hstep n
      rw [hr] at h
      obtain ⟨rfl, rfl, rfl, h'⟩ := (prefix_cat_step_iff hq ht').mp h
      obtain ⟨m, hm⟩ := ih (n + 1) h'
      refine ⟨m, ?_⟩
      rw [hp, M.map_cat (by rw [hs', src_step]),
        show M (step s l' t) = step s (g l') t from map_step id g s l' t,
        cat_assoc (by rw [tgt_map_id, hs', src_step]) (tgt_step_eq hq)] at hm
      exact hm
  -- The limit relabels to `x`.
  have hA : M w = x.obs := by
    refine CompleteSteps.ext fun q hq => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q₀, hq₀, rfl⟩ := IndexedObs.prefixLift id g h
      have hf₀ : FinSteps q₀ := by
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hq.tgt_isSome
        exact CompleteSteps.finSteps_of_tgt ((tgt_map_id g q₀).symm.trans ho)
      obtain ⟨-, n, hn⟩ := (hw q₀ hf₀).mp hq₀
      exact (M.map_prefix hn).trans (hxn n)
    · obtain ⟨m, hm⟩ := hreach q hq 0 h
      have h0 : cat (M (seq 0).1.1) q = q := by
        change cat (M (unit (src x.obs))) q = q
        rw [M.map_unit, obj_map, h.src_eq]
        exact unit_cat q
      rw [h0] at hm
      obtain ⟨q₀, hq₀, rfl⟩ := IndexedObs.prefixLift id g hm
      have hf₀ : FinSteps q₀ := finSteps_of_prefix hq₀ (hfin m)
      exact M.map_prefix ((hw q₀ hf₀).mpr ⟨hf₀, m, hq₀⟩)
  -- The limit is in `Y`: what follows each stage unfolds into what follows the next.
  have hsuf (n : ℕ) : ∃ r, tgt (seq n).1.1 = some (src r) ∧ cat (seq n).1.1 r = w :=
    (hwn n).exists_cat (seq n).2.1
  choose T' hT' using hsuf
  let Z : Cmd (Flagged.fails (P S L)) :=
    ⟨lowerClosure (range (fun n => (⟨T' n, x.st⟩ : Flagged (P S L))) ∪ Flagged.fails (P S L)),
      fun _ hz => subset_lowerClosure (Or.inr hz)⟩
  have hZ : Z ≤ stepsCmd U ⨾ Z := by
    intro y hy
    obtain ⟨z, hz | hz, hyz⟩ := mem_lowerClosure.mp hy
    · obtain ⟨n, rfl⟩ := hz
      refine (stepsCmd U ⨾ Z).carrier.lower hyz ?_
      obtain ⟨s, l, t, hU, hp, -, hs, -⟩ := hstep n
      have hs' : tgt (seq n).1.1 = some (src (step (P := P) s l t)) := by rw [hs, src_step]
      have ht : tgt (step (P := P) s l t) = some (src (T' (n + 1))) := by
        rw [← (hT' (n + 1)).1, hp, tgt_cat hs']
      have he : T' n = cat (step s l t) (T' (n + 1)) :=
        LeftCancel.cat_left_cancel (hT' n).1 (by rw [hs', src_cat ht])
          ((hT' n).2.trans ((hT' (n + 1)).2.symm.trans (by rw [hp, cat_assoc hs' ht])))
      change (⟨T' n, x.st⟩ : Flagged (P S L)) ∈ (stepsCmd U ⨾ Z).carrier
      rw [he]
      exact mem_stepsCmd_seq_of hU (Option.some_injective _ ((tgt_step s l t).symm.trans ht)).symm
        (subset_lowerClosure (Or.inl ⟨n + 1, rfl⟩))
    · exact mem_of_mem_bot _ (mem_lowerClosure.mpr ⟨z, hz, hyz⟩)
  have hw0 : T' 0 = w := by
    have h := (hT' 0).2
    have hsrc : src (T' 0) = src x.obs :=
      Option.some_injective _ ((hT' 0).1.symm.trans (tgt_unit (P := P S L) (src x.obs)))
    change cat (unit (src x.obs)) (T' 0) = w at h
    rwa [← hsrc, unit_cat] at h
  have hwY : (⟨w, x.st⟩ : Flagged (P S L)) ∈ Y.carrier :=
    hYco Z hZ (subset_lowerClosure (Or.inl ⟨0, by
      change (⟨T' 0, x.st⟩ : Flagged (P S L)) = _
      rw [hw0]⟩))
  exact mem_push.mpr ⟨⟨w, x.st⟩, hwY, le_of_eq (Flagged.ext hA.symm rfl)⟩

/-- Pushing forward along a relabelling commutes with greatest fixpoints of step-headed
unfoldings: below an unfolding into relabelled steps is below the relabelling of any coinductive
bound for the steps themselves. Finite observations by induction, infinite ones as limits. -/
theorem le_push_of_guarded {L' : Type} (g : L → L') {U : Set (S × L × S)}
    {b' X : Cmd (Flagged.fails (P S L'))} {Y : Cmd (Flagged.fails (P S L))}
    (hb' : ∀ x ∈ b'.carrier, tgt x.obs ≠ none) (hX : X ≤ b' ⊔ stepsCmd (relSteps g U) ⨾ X)
    (hbY : b' ≤ push (rel (P := P S) g) Y) (hY : stepsCmd U ⨾ Y ≤ Y)
    (hYco : ∀ Z, Z ≤ stepsCmd U ⨾ Z → Z ≤ Y) : X ≤ push (rel (P := P S) g) Y := by
  intro x hx
  cases ht : tgt x.obs with
  | none => exact mem_push_of_unfold g hb' hX hYco hx ht
  | some o =>
    refine le_of_guarded_fin hX (sup_le hbY ?_) hx (CompleteSteps.finSteps_of_tgt ht)
    rw [← push_stepsCmd]
    exact (push_seq_le (Indexed.obj_surjective (P := P S) g) (Indexed.obj_injective g) _ _).trans
      ((gc_push_pull _).monotone_l hY)

theorem labelled_env_univ :
    labelled Agent.env (univ : Set (S × S)) = relSteps envOnly (univ : Set (S × Unit × S)) := by
  ext ⟨a, l, b⟩
  constructor
  · rintro ⟨rfl, -⟩
    exact ⟨(a, (), b), trivial, rfl⟩
  · rintro ⟨⟨a', u, b'⟩, -, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨rfl, trivial⟩

/-- Any number of environment steps is `skip`: lift the steps to steps of one thread, which never
abort. -/
theorem iter_le_skip :
    RGAlgebra.iter (stepCmd (P := P) Agent.env (univ : Set (S × S))) ≤ skip (P := P S) := by
  rw [stepCmd_eq, labelled_env_univ]
  refine (le_push_of_guarded envOnly
    (Y := RGAlgebra.iter (stepsCmd (P := P) (univ : Set (S × Unit × S))))
    (fun x hx => tgt_ne_none_of_mem_nil hx) (RGAlgebra.iter_unfold _).le ?_
    (le_sup_right.trans (RGAlgebra.iter_unfold _).ge)
    (fun Z hZ => RGAlgebra.le_iter (hZ.trans le_sup_right))).trans
    ((gc_push_pull _).monotone_l (iter_stepsCmd_le_chaos _))
  rw [← push_rel_nil (P := P) envOnly]
  exact (gc_push_pull _).monotone_l (RGAlgebra.nil_le_iter _)

/-- `skip` is any number of environment steps. -/
theorem skip_eq_iter :
    skip (P := P S) = RGAlgebra.iter (stepCmd (P := P) Agent.env (univ : Set (S × S))) :=
  le_antisymm skip_le_iter iter_le_skip

/-- Chaos is any number of steps of either kind. -/
theorem chaos_eq_iter :
    (chaos : Cmd (Flagged.fails (P S Agent))) =
      RGAlgebra.iter (stepCmd (P := P) Agent.prog univ ⊔ stepCmd Agent.env univ) := by
  refine le_antisymm chaos_le_iter ?_
  rw [atom_eq]
  exact iter_stepsCmd_le_chaos _

end Complete

/-! ### Synchronisation -/

/-- Commands over observations built from single steps synchronise their atomic steps.
Completeness is used only for `skip_eq` and `chaos_eq`. -/
noncomputable instance instSyncSteps [CompleteSteps P] :
    RGAlgebra.SyncSteps (Cmd (Flagged.fails (P S Agent))) S where
  toSteps := instSteps
  env := stepCmd Agent.env
  env_sSup := stepCmd_sSup Agent.env
  test_env := test_seq_stepCmd Agent.env
  env_test := stepCmd_seq_test Agent.env
  par_step_step r s := by
    change par (span (P S)) (stepCmd Agent.prog r) (stepCmd Agent.prog s) = ⊥
    rw [stepCmd_eq, stepCmd_eq, stepsCmd_par, relSteps_pp, stepsCmd_empty]
  par_step_env r s := by
    change par (span (P S)) (stepCmd Agent.prog r) (stepCmd Agent.env s) = stepCmd _ _
    rw [stepCmd_eq, stepCmd_eq, stepCmd_eq, stepsCmd_par, relSteps_pe]
  par_env_env r s := by
    change par (span (P S)) (stepCmd Agent.env r) (stepCmd Agent.env s) = stepCmd _ _
    rw [stepCmd_eq, stepCmd_eq, stepCmd_eq, stepsCmd_par, relSteps_ee]
  conj_step_step r s := by
    change stepCmd Agent.prog r ⋒ stepCmd Agent.prog s = stepCmd _ _
    rw [stepCmd_eq, stepCmd_eq, stepCmd_eq, stepsCmd_conj, labelled_inter]
  conj_step_env r s := by
    change stepCmd Agent.prog r ⋒ stepCmd Agent.env s = ⊥
    rw [stepCmd_eq, stepCmd_eq, stepsCmd_conj, labelled_pe, stepsCmd_empty]
  conj_env_env r s := by
    change stepCmd Agent.env r ⋒ stepCmd Agent.env s = stepCmd _ _
    rw [stepCmd_eq, stepCmd_eq, stepCmd_eq, stepsCmd_conj, labelled_inter]
  par_nil_nil := par_nil_nil'
  conj_nil_nil := conj_idem _
  par_nil_atom g r c := by
    change par (span (P S)) nil ((stepCmd Agent.prog g ⊔ stepCmd Agent.env r) ⨾ c) = ⊥
    rw [atom_eq, nil_par_stepsCmd_seq]
  conj_nil_atom g r c := by
    change nil ⋒ ((stepCmd Agent.prog g ⊔ stepCmd Agent.env r) ⨾ c) = ⊥
    rw [atom_eq, nil_conj_stepsCmd_seq]
  par_sync g₁ r₁ g₂ r₂ c d := by
    change par (span (P S)) ((stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁) ⨾ c)
        ((stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂) ⨾ d) =
      par (span (P S)) (stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁)
        (stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂) ⨾ par (span (P S)) c d
    rw [atom_eq, atom_eq, stepsCmd_seq_par, stepsCmd_par]
  conj_sync g₁ r₁ g₂ r₂ c d := by
    change ((stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁) ⨾ c) ⋒
        ((stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂) ⨾ d) =
      ((stepCmd Agent.prog g₁ ⊔ stepCmd Agent.env r₁) ⋒
        (stepCmd Agent.prog g₂ ⊔ stepCmd Agent.env r₂)) ⨾ (c ⋒ d)
    rw [atom_eq, atom_eq, stepsCmd_seq_conj, stepsCmd_conj]
  skip_eq := skip_eq_iter
  chaos_eq := chaos_eq_iter

end Cmd

end Obs
