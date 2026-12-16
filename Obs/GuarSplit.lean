import Obs.Atomic
import Obs.ConjCut
import Obs.RGA
import Obs.StepSub

/-!
# Commands that unfold step by step split over sequential composition

A command that unfolds step by step, `k = nil ⊔ stepsCmd T ⨾ k`, splits over sequential
composition (`unfold_conj_seq_le`):

`k ⋒ (c ⨾ d) ≤ (k ⋒ c) ⨾ (k ⋒ d)`.

A run of `k` cut after finitely many steps is a terminated run of `k` followed by a run of `k`,
peeling one step at a time off the unfolding (`mem_cat_of_unfold`); an abort of `c ⨾ d` that `k`
passes through is one of `c`, or one of `d` after a terminated run of `c`, and `k` passes through
both parts. Any solution of the unfolding splits, not only iterated steps, which are the
greatest: finitely many steps, for one. For the guarantees themselves the split needs none of
this: a guarantee is the image of a subsystem, and images split by functoriality
(`Obs.StepSub`, which gives runs the mixin `RGAlgebra.GuarSeq`). With it, Hayes and Meinicke's
distributive law for guarantees (`guar_conj_seq`).

Weak conjunction does not distribute over `⨾` in general. Two steps one after the other,
`π a ⨾ π b`, conjoined with `π a ⨾ π b` has a terminated run; split as `π a` then `π b`, the first
part conjoined with `π a ⨾ π b` has none, as one step does not finish what two steps do. What a
command that unfolds step by step has that `π a ⨾ π b` lacks is that it splits anywhere.

## Main results

* `le_cat_cases` : below a terminated observation continued, a failure before the junction or
  the observation continued by something below the continuation.
* `mem_cat_of_unfold` : a command that unfolds step by step splits where an observation does.
* `unfold_conj_seq_le` : so it splits over `⨾`.
* `guar_conj_seq` : a guarantee distributes over `⨾`.
-/

namespace Obs

namespace Cmd

open Set SeqObs StepObs Flagged

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  [CompleteSteps P] {S L : Type}

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
/-- An observation that does not terminate, or never ends, is one of any sequential composition
whose first part has it: nothing need follow. -/
theorem mem_seq_of_not_done {c d : Cmd (Flagged.fails (P S L))} {y : Flagged (P S L)}
    (hy : y ∈ c.carrier) (h : y.st ≠ .done ∨ tgt y.obs = none) : y ∈ (c ⨾ d).carrier := by
  refine mem_seq.mpr ⟨y, hy, ⟨unit (src y.obs), .fail⟩, d.fails ⟨_, rfl⟩, ?_⟩
  obtain ⟨p, st⟩ := y
  by_cases hd : st = .done
  · subst hd
    have hi : tgt p = none := h.resolve_left fun h' => h' rfl
    rw [sq_done_neg (by rw [hi]; simp)]
    exact le_of_tgt_none rfl hi
  · rw [sq_of_ne_done hd]

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
/-- Below a failure, an observation does not terminate, or never ends. -/
theorem not_done_of_le_fail {y : Flagged (P S L)} {r : P S L} (h : y ≤ ⟨r, .fail⟩) :
    y.st ≠ .done ∨ tgt y.obs = none := by
  rcases le_iff.mp h with rfl | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨-, hi⟩
  · exact Or.inl (by simp)
  · exact Or.inl (by rw [hs]; simp)
  · cases hs
  · exact Or.inl (by rw [hs]; simp)
  · exact Or.inr hi

omit [StepObs P] [CompleteSteps P] in
/-- Below a terminated observation `pa` continued by `w`: a failure before the junction, or `pa`
continued by something below `w`. -/
theorem le_cat_cases {pa : P S L} {w y : Flagged (P S L)} (hpa : tgt pa = some (src w.obs))
    (h : y ≤ ⟨cat pa w.obs, w.st⟩) :
    (y.st = .fail ∧ Prefix y.obs pa) ∨
      ∃ q, tgt pa = some (src q) ∧ y.obs = cat pa q ∧ (⟨q, y.st⟩ : Flagged (P S L)) ≤ w := by
  have hpa' : tgt pa ≠ none := by rw [hpa]; exact Option.some_ne_none _
  have failed (hs : y.st = .fail) (hp : Prefix y.obs (cat pa w.obs)) :
      (y.st = .fail ∧ Prefix y.obs pa) ∨
        ∃ q, tgt pa = some (src q) ∧ y.obs = cat pa q ∧ (⟨q, y.st⟩ : Flagged (P S L)) ≤ w := by
    rcases LinearPrefix.prefix_total hp (prefix_cat hpa) with h₁ | h₁
    · exact Or.inl ⟨hs, h₁⟩
    · obtain ⟨e, hpe, he⟩ := exists_cat_of_prefix hpa' h₁
      refine Or.inr ⟨e, hpe, he.symm, le_of_fail hs (prefix_of_prefix_cat hpe hpa ?_)⟩
      rw [he]
      exact hp
  by_cases hw : w.st = .abort
  · have h' : y ≤ ⟨cat pa w.obs, .abort⟩ := by
      rw [← hw]
      exact h
    rcases le_abort_cases h' with ⟨hs, hp⟩ | hp
    · exact failed hs hp
    · obtain ⟨e, hpe, he⟩ := exists_cat_of_prefix hpa' ((prefix_cat hpa).trans hp)
      refine Or.inr ⟨e, hpe, he.symm, le_of_abort hw (prefix_of_prefix_cat hpa hpe ?_)⟩
      rw [he]
      exact hp
  · rcases le_iff.mp h with e | ⟨hs, hp⟩ | ⟨hs, -⟩ | ⟨-, hs, -⟩ | ⟨e, hi⟩
    · subst e
      exact Or.inr ⟨w.obs, hpa, rfl, le_rfl⟩
    · exact failed hs hp
    · exact absurd hs hw
    · exact absurd hs hw
    · change y.obs = cat pa w.obs at e
      exact Or.inr ⟨w.obs, hpa, e,
        le_of_tgt_none rfl (by rw [← tgt_cat hpa, ← e]; exact hi)⟩

omit [CompleteSteps P] in
/-- A command that unfolds step by step splits where an observation does: what comes before
terminates in it, and what comes after is in it. -/
theorem mem_cat_of_unfold {T : Set (S × L × S)} {K : Cmd (Flagged.fails (P S L))}
    (hK : K = nil ⊔ stepsCmd T ⨾ K) {d q : P S L} {st : Status} (hd : FinSteps d)
    (hdq : tgt d = some (src q)) (h : (⟨cat d q, st⟩ : Flagged (P S L)) ∈ K.carrier) :
    (⟨d, .done⟩ : Flagged (P S L)) ∈ K.carrier ∧ (⟨q, st⟩ : Flagged (P S L)) ∈ K.carrier := by
  induction hd generalizing st with
  | unit o =>
    have ho : src q = o := (Option.some_injective _ ((tgt_unit o).symm.trans hdq)).symm
    rw [← ho, unit_cat] at h
    refine ⟨?_, h⟩
    rw [hK]
    exact LowerSet.mem_sup_iff.mpr (Or.inl (mem_nil.mpr ⟨by rw [src_unit], fun h => by cases h⟩))
  | @cons s l t r hr _ ih =>
    have hrq : tgt r = some (src q) := by rw [← tgt_cat (tgt_step_eq hr)]; exact hdq
    have hsrc : src (cat r q) = t := by rw [src_cat hrq]; exact hr
    rw [cat_assoc (tgt_step_eq hr) hrq, hK] at h
    rcases LowerSet.mem_sup_iff.mp h with h | h
    · exact absurd (mem_nil.mp h).1 (cat_step_ne_unit hsrc _)
    rcases mem_stepsCmd_seq.mp h with h | ⟨s', l', t', q₀, st', hT, hq₀, hc, hle⟩
    · exact absurd h (cat_step_not_mem_bot hsrc st)
    obtain ⟨rfl, rfl, rfl, hle'⟩ := (cat_step_le_iff hsrc hq₀).mp hle
    obtain ⟨hr', hq'⟩ := ih hrq (K.carrier.lower hle' hc)
    refine ⟨?_, hq'⟩
    rw [hK]
    exact LowerSet.mem_sup_iff.mpr (Or.inr (mem_stepsCmd_seq_of hT hr hr'))

/-- A command that unfolds step by step splits over sequential composition. -/
theorem unfold_conj_seq_le {T : Set (S × L × S)} {K : Cmd (Flagged.fails (P S L))}
    (hK : K = nil ⊔ stepsCmd T ⨾ K) (c d : Cmd (Flagged.fails (P S L))) :
    K ⋒ (c ⨾ d) ≤ (K ⋒ c) ⨾ (K ⋒ d) := by
  have hKc := (RGAlgebra.le_iter hK.le).trans (iter_stepsCmd_le_chaos (P := P) T)
  have split {pa q : P S L} {st : Status} (hpa : tgt pa = some (src q))
      (h : (⟨cat pa q, st⟩ : Flagged (P S L)) ∈ K.carrier) :
      (⟨pa, .done⟩ : Flagged (P S L)) ∈ K.carrier ∧ (⟨q, st⟩ : Flagged (P S L)) ∈ K.carrier :=
    mem_cat_of_unfold hK (CompleteSteps.finSteps_of_tgt hpa) hpa h
  -- An observation of both.
  have meet (x : Flagged (P S L)) (hI : x ∈ K.carrier) (hx : x ∈ (c ⨾ d).carrier) :
      x ∈ ((K ⋒ c) ⨾ (K ⋒ d)).carrier := by
    obtain ⟨⟨pa, sta⟩, ha, b, hb, hxab⟩ := mem_seq.mp hx
    by_cases hcont : sta = .done ∧ tgt pa = some (src b.obs)
    · obtain ⟨rfl, hpa⟩ := hcont
      rw [sq_done_pos hpa] at hxab
      rcases le_cat_cases hpa hxab with ⟨hs, hp⟩ | ⟨q, hq, hxq, hqb⟩
      · exact mem_seq_of_not_done
          (mem_conj.mpr (Or.inl ⟨hI, c.carrier.lower (le_of_fail hs hp) ha⟩))
          (Or.inl (by rw [hs]; simp))
      · have hx' : x = ⟨cat pa q, x.st⟩ := Flagged.ext hxq rfl
        obtain ⟨hpaI, hqI⟩ := split hq (K.carrier.lower (le_of_eq hx'.symm) hI)
        refine mem_seq.mpr ⟨⟨pa, .done⟩, mem_conj.mpr (Or.inl ⟨hpaI, ha⟩), ⟨q, x.st⟩,
          mem_conj.mpr (Or.inl ⟨hqI, d.carrier.lower hqb hb⟩), ?_⟩
        rw [sq_done_pos (y := ⟨q, x.st⟩) hq]
        exact le_of_eq hx'
    · have hle : x ≤ ⟨pa, sta⟩ := hxab.trans (sq_le_of_not_cont hcont)
      by_cases hab : sta = .abort
      · subst hab
        rcases le_abort_cases hle with ⟨hs, -⟩ | hp
        · exact mem_seq_of_not_done (mem_conj.mpr (Or.inl ⟨hI, c.carrier.lower hle ha⟩))
            (Or.inl (by rw [hs]; simp))
        · have hk : Key K.carrier c.carrier pa :=
            Or.inr ⟨K.carrier.lower (le_of_fail rfl hp) hI, ha⟩
          exact ((K ⋒ c) ⨾ (K ⋒ d)).carrier.lower hle
            (mem_seq_of_not_done (mem_conj.mpr (Or.inr ⟨pa, hk, le_rfl⟩)) (Or.inl (by simp)))
      · have hsq : sq ⟨pa, sta⟩ b = ⟨pa, .fail⟩ := by
          cases sta with
          | done => exact sq_done_neg fun e => hcont ⟨rfl, e⟩
          | abort => exact absurd rfl hab
          | fail => exact sq_of_ne_done (by simp) b
        have hf : x ≤ ⟨pa, .fail⟩ := hxab.trans (le_of_eq hsq)
        exact mem_seq_of_not_done (mem_conj.mpr (Or.inl ⟨hI,
          c.carrier.lower (hf.trans (le_of_fail rfl (Prefix.refl pa))) ha⟩))
          (not_done_of_le_fail hf)
  intro x hx
  rcases mem_conj.mp hx with ⟨hI, hcd⟩ | ⟨p, hk, hxp⟩
  · exact meet x hI hcd
  by_cases hp : tgt p = none
  · have hxf : x ≤ ⟨p, .fail⟩ := hxp.trans (le_of_tgt_none rfl hp)
    exact meet x (K.carrier.lower hxf hk.passes.1) ((c ⨾ d).carrier.lower hxf hk.passes.2)
  rcases hk with ⟨hIa, -⟩ | ⟨hIp, hcda⟩
  · -- A command that unfolds step by step aborts only at the end of an infinite run.
    rcases hKc hIa with h | h
    · exact absurd rfl h
    · exact absurd h hp
  refine ((K ⋒ c) ⨾ (K ⋒ d)).carrier.lower hxp ?_
  obtain ⟨⟨pa, sta⟩, ha, b, hb, hyab⟩ := mem_seq.mp hcda
  by_cases hcont : sta = .done ∧ tgt pa = some (src b.obs)
  · -- An abort of `d`, after a terminated run of `c`.
    obtain ⟨rfl, hpa⟩ := hcont
    rw [sq_done_pos hpa] at hyab
    rcases le_cat_cases hpa hyab with ⟨hs, -⟩ | ⟨q, hq, hpq, hqb⟩
    · cases hs
    · have hIq : (⟨cat pa q, .fail⟩ : Flagged (P S L)) ∈ K.carrier := by
        change p = cat pa q at hpq
        rw [← hpq]
        exact hIp
      obtain ⟨hpaI, hqI⟩ := split hq hIq
      have hkd : Key K.carrier d.carrier q := Or.inr ⟨hqI, d.carrier.lower hqb hb⟩
      refine mem_seq.mpr ⟨⟨pa, .done⟩, mem_conj.mpr (Or.inl ⟨hpaI, ha⟩), ⟨q, .abort⟩,
        mem_conj.mpr (Or.inr ⟨q, hkd, le_rfl⟩), ?_⟩
      rw [sq_done_pos (y := ⟨q, .abort⟩) hq]
      exact le_of_eq (Flagged.ext hpq rfl)
  · -- An abort of `c`.
    have hca : (⟨p, .abort⟩ : Flagged (P S L)) ∈ c.carrier :=
      c.carrier.lower (hyab.trans (sq_le_of_not_cont hcont)) ha
    exact mem_seq_of_not_done (mem_conj.mpr (Or.inr ⟨p, Or.inr ⟨hIp, hca⟩, le_rfl⟩))
      (Or.inl (by simp))

/-- Iterated steps split over sequential composition. -/
theorem iter_conj_seq_le (T : Set (S × L × S)) (c d : Cmd (Flagged.fails (P S L))) :
    RGAlgebra.iter (stepsCmd (P := P) T) ⋒ (c ⨾ d) ≤
      (RGAlgebra.iter (stepsCmd (P := P) T) ⋒ c) ⨾ (RGAlgebra.iter (stepsCmd (P := P) T) ⋒ d) :=
  unfold_conj_seq_le (RGAlgebra.iter_unfold _) c d

/-- A guarantee distributes over sequential composition: Hayes and Meinicke's law, in runs. -/
theorem guar_conj_seq (g : Set (S × S)) (c d : Cmd (Flagged.fails (P S Agent))) :
    RGAlgebra.guar (C := Cmd (Flagged.fails (P S Agent))) g ⋒ (c ⨾ d) =
      (RGAlgebra.guar (C := Cmd (Flagged.fails (P S Agent))) g ⋒ c) ⨾
        (RGAlgebra.guar (C := Cmd (Flagged.fails (P S Agent))) g ⋒ d) :=
  RGAlgebra.guar_conj_seq g c d

end Cmd

end Obs
