import Obs.Sync

/-!
# Cutting a conjunction where both sides have finished

Two commands that only ever take finitely many steps, `c` and `d`, each followed by any number of
steps of its own kind, `u` or `v`. Under weak conjunction both describe one run, so once the later
of `c` and `d` has finished, every step that follows is of both kinds (`conj_cut`):

`(c ⨾ iter u) ⋒ (d ⨾ iter v) ≤ ((c ⨾ fiter u) ⋒ (d ⨾ fiter v)) ⨾ iter (u ∩ v)`.

Up to the cut, each side has taken finitely many steps of its kind; after it, the steps are of
both kinds. The finiteness of `c` and `d` is that every infinite observation of theirs is below a
finite abort (`AbortCovered`), as for anything conjoined with finitely many steps
(`abortCovered_conj_fiter`).

## Main results

* `mem_fiter_of_mem_iter` : a finite observation of iterated steps is one of finitely many.
* `mem_seq_fiter_of_fin` : a finite observation of `c ⨾ iter u` is one of `c ⨾ fiter u`.
* `mem_iter_cat` : iterated steps split where an observation does.
* `iter_conj_iter_le` : `iter u ⋒ iter v ≤ iter (u ∩ v)`.
* `conj_cut` : the cut.
-/

namespace Obs

namespace Cmd

open Set SeqObs StepObs Flagged

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  [CompleteSteps P] {S L : Type}

/-! ### Finitely many steps -/

/-- A finite observation of iterated steps is an observation of finitely many. -/
theorem mem_fiter_of_mem_iter {T : Set (S × L × S)} {x : Flagged (P S L)}
    (hx : x ∈ (RGAlgebra.iter (stepsCmd (P := P) T)).carrier) (hf : tgt x.obs ≠ none) :
    x ∈ (RGAlgebra.fiter (stepsCmd (P := P) T)).carrier := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hf
  exact le_of_guarded_fin (b := nil) (RGAlgebra.iter_unfold _).le (RGAlgebra.fiter_unfold _).ge hx
    (CompleteSteps.finSteps_of_tgt ho)

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
/-- A finite observation below an infinite one is a failed prefix of it. -/
theorem fail_prefix_of_le_inf {x y : Flagged (P S L)} (hx : tgt x.obs ≠ none)
    (hy : tgt y.obs = none) (h : x ≤ y) : x.st = .fail ∧ Prefix x.obs y.obs := by
  rcases le_iff.mp h with rfl | ⟨e, hp⟩ | ⟨-, hp⟩ | ⟨e, -, r, hxr, hyr⟩ | ⟨-, hi⟩
  · exact absurd hy hx
  · exact ⟨e, hp⟩
  · exact absurd ((hp.eq_of_tgt_none hy) ▸ hy) hx
  · exact ⟨e, (hyr.eq_of_tgt_none hy) ▸ hxr⟩
  · exact absurd hi hx

omit [CompleteSteps P] in
/-- Finitely many steps never end infinitely. -/
theorem tgt_ne_none_of_mem_fiter {T : Set (S × L × S)} {x : Flagged (P S L)}
    (hx : x ∈ (RGAlgebra.fiter (stepsCmd (P := P) T)).carrier) : tgt x.obs ≠ none := by
  let F : Cmd (Flagged.fails (P S L)) :=
    ⟨⟨{x | tgt x.obs ≠ none ∧ x.st ≠ .abort}, fun y x hxy hy => by
      rcases le_iff.mp hxy with rfl | ⟨e, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
      · exact hy
      · refine ⟨?_, by rw [e]; exact fun h => by cases h⟩
        rcases hp with h | ⟨r, hr, -⟩
        · exact h ▸ hy.1
        · rw [hr]; exact Option.some_ne_none _
      · exact absurd e hy.2
      · exact absurd e hy.2
      · exact absurd (e ▸ hi) hy.1⟩,
      by
        rintro _ ⟨o, rfl⟩
        exact ⟨by rw [tgt_unit]; exact Option.some_ne_none _, fun h => by cases h⟩⟩
  have hF : RGAlgebra.fiter (stepsCmd (P := P) T) ≤ F := by
    refine RGAlgebra.fiter_le (sup_le (fun y hy => ?_) fun y hy => ?_)
    · obtain ⟨he, hn⟩ := mem_nil.mp hy
      exact ⟨by rw [he, tgt_unit]; exact Option.some_ne_none _, hn⟩
    · rcases mem_stepsCmd_seq.mp hy with h | ⟨s, l, t, q, st, -, hq, hc, hle⟩
      · exact mem_of_mem_bot F h
      · refine F.carrier.lower hle ⟨?_, hc.2⟩
        rw [tgt_cat (tgt_step_eq hq)]
        exact hc.1
  exact (hF hx).1

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
/-- A command is below its sequential composition with anything that can stop at once. -/
theorem le_seq_of_nil_le {c d : Cmd (Flagged.fails (P S L))} (h : nil ≤ d) : c ≤ c ⨾ d :=
  (seq_nil c).symm.le.trans (seq_mono le_rfl h)

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
/-- Concatenating, unless it continues at the junction, keeps below the first observation. -/
theorem sq_le_of_not_cont {pa : P S L} {sta : Status} {w : Flagged (P S L)}
    (h : ¬ (sta = .done ∧ tgt pa = some (src w.obs))) :
    Flagged.sq ⟨pa, sta⟩ w ≤ ⟨pa, sta⟩ := by
  by_cases hs : sta = .done
  · subst hs
    rw [sq_done_neg fun e => h ⟨rfl, e⟩]
    exact le_of_fail rfl (Prefix.refl pa)
  · rw [sq_of_ne_done hs]

/-- A finite observation of `c ⨾ iter u` is one of `c ⨾ fiter u`. -/
theorem mem_seq_fiter_of_fin {c : Cmd (Flagged.fails (P S L))} {T : Set (S × L × S)}
    {x : Flagged (P S L)} (hx : x ∈ (c ⨾ RGAlgebra.iter (stepsCmd (P := P) T)).carrier)
    (hf : tgt x.obs ≠ none) : x ∈ (c ⨾ RGAlgebra.fiter (stepsCmd (P := P) T)).carrier := by
  have hc : c ≤ c ⨾ RGAlgebra.fiter (stepsCmd (P := P) T) :=
    le_seq_of_nil_le (RGAlgebra.nil_le_fiter _)
  obtain ⟨a, ha, w, hw, hxw⟩ := mem_seq.mp hx
  by_cases hwf : tgt w.obs = none
  swap
  · exact mem_seq.mpr ⟨a, ha, w, mem_fiter_of_mem_iter hw hwf, hxw⟩
  obtain ⟨pa, sta⟩ := a
  by_cases hd : sta = .done ∧ tgt pa = some (src w.obs)
  · obtain ⟨rfl, hpa⟩ := hd
    rw [sq_done_pos hpa] at hxw
    have hyinf : tgt (cat pa w.obs) = none := by rw [tgt_cat hpa]; exact hwf
    obtain ⟨hxs, hpre⟩ := fail_prefix_of_le_inf hf hyinf hxw
    rcases LinearPrefix.prefix_total hpre (prefix_cat hpa) with h | h
    · exact hc (c.carrier.lower (le_of_fail hxs h) ha)
    rcases h with e | ⟨d, hd, e⟩
    · exact hc (c.carrier.lower (le_of_fail hxs (e ▸ Prefix.refl _)) ha)
    have hdq : Prefix d w.obs := prefix_of_prefix_cat hd hpa (e ▸ hpre)
    have hdf : tgt d ≠ none := by rw [← tgt_cat hd, e]; exact hf
    have hdw : (⟨d, .fail⟩ : Flagged (P S L)) ∈
        (RGAlgebra.iter (stepsCmd (P := P) T)).carrier :=
      (RGAlgebra.iter (stepsCmd (P := P) T)).carrier.lower (le_of_fail rfl hdq) hw
    refine mem_seq.mpr ⟨⟨pa, .done⟩, ha, ⟨d, .fail⟩, mem_fiter_of_mem_iter hdw hdf, ?_⟩
    rw [sq_done_pos (y := ⟨d, .fail⟩) hd]
    exact le_of_eq (Flagged.ext e.symm hxs)
  · exact hc (c.carrier.lower (hxw.trans (sq_le_of_not_cont hd)) ha)

/-! ### Commands whose infinite observations abort first -/

/-- Every infinite observation of `c` is below a finite abort of `c`. -/
def AbortCovered (c : Cmd (Flagged.fails (P S L))) : Prop :=
  ∀ y ∈ c.carrier, tgt y.obs = none →
    ∃ p, tgt p ≠ none ∧ (⟨p, .abort⟩ : Flagged (P S L)) ∈ c.carrier ∧ y ≤ ⟨p, .abort⟩

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
/-- An infinite observation below one of `c` is below a finite abort of `c`. -/
theorem AbortCovered.of_le {c : Cmd (Flagged.fails (P S L))} (hc : AbortCovered c)
    {x y : Flagged (P S L)} (hy : y ∈ c.carrier) (hx : tgt x.obs = none) (h : x ≤ y) :
    ∃ p, tgt p ≠ none ∧ (⟨p, .abort⟩ : Flagged (P S L)) ∈ c.carrier ∧ x ≤ ⟨p, .abort⟩ := by
  by_cases hyi : tgt y.obs = none
  · obtain ⟨p, hp, hpc, hyp⟩ := hc y hy hyi
    exact ⟨p, hp, hpc, h.trans hyp⟩
  obtain ⟨py, sty⟩ := y
  rcases le_iff.mp h with rfl | ⟨-, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
  · exact absurd hx hyi
  · exact absurd ((hp.eq_of_tgt_none hx) ▸ hx) hyi
  · change sty = .abort at e
    subst e
    exact ⟨py, hyi, hy, h⟩
  · change sty = .abort at e
    subst e
    exact ⟨py, hyi, hy, h⟩
  · exact absurd (e ▸ hx) hyi

omit [CompleteSteps P] in
/-- Anything conjoined with finitely many steps has its infinite observations below finite
aborts. -/
theorem abortCovered_conj_fiter (c : Cmd (Flagged.fails (P S L))) (U : Set (S × L × S)) :
    AbortCovered (c ⋒ RGAlgebra.fiter (stepsCmd (P := P) U)) := by
  intro y hy hi
  rcases mem_conj.mp hy with ⟨-, hf⟩ | ⟨p, hk, hyp⟩
  · exact absurd hi (tgt_ne_none_of_mem_fiter hf)
  · exact ⟨p, tgt_ne_none_of_mem_fiter hk.passes.2, mem_conj.mpr (Or.inr ⟨p, hk, le_rfl⟩), hyp⟩

/-- An infinite observation of `c ⨾ iter u`, for `c` whose infinite observations abort first:
below a finite abort of `c`, or a finite terminated observation of `c` followed by infinitely
many steps of `u`. -/
theorem mem_seq_iter_inf {c : Cmd (Flagged.fails (P S L))} (hc : AbortCovered c)
    {T : Set (S × L × S)} {x : Flagged (P S L)}
    (hx : x ∈ (c ⨾ RGAlgebra.iter (stepsCmd (P := P) T)).carrier) (hi : tgt x.obs = none) :
    (∃ p, tgt p ≠ none ∧ (⟨p, .abort⟩ : Flagged (P S L)) ∈ c.carrier ∧ x ≤ ⟨p, .abort⟩) ∨
      ∃ pa q, (⟨pa, .done⟩ : Flagged (P S L)) ∈ c.carrier ∧ tgt pa = some (src q) ∧
        x.obs = cat pa q ∧
        (⟨q, x.st⟩ : Flagged (P S L)) ∈ (RGAlgebra.iter (stepsCmd (P := P) T)).carrier := by
  obtain ⟨a, ha, w, hw, hxw⟩ := mem_seq.mp hx
  obtain ⟨pa, sta⟩ := a
  by_cases hd : sta = .done ∧ tgt pa = some (src w.obs)
  · obtain ⟨rfl, hpa⟩ := hd
    rw [sq_done_pos hpa] at hxw
    right
    have hwc := iter_stepsCmd_le_chaos T hw
    have hcat (hwi : tgt w.obs = none) : tgt (cat pa w.obs) = none := by
      rw [tgt_cat hpa]; exact hwi
    have hobs : x.obs = cat pa w.obs := by
      rcases le_iff.mp hxw with e | ⟨-, hp⟩ | ⟨e, hp⟩ | ⟨-, e, r, hxr, hyr⟩ | ⟨e, -⟩
      · exact congrArg Flagged.obs e
      · exact hp.eq_of_tgt_none hi
      · exact (hp.eq_of_tgt_none (hcat (hwc.resolve_left (not_not.mpr e)))).symm
      · exact (hxr.eq_of_tgt_none hi).trans
          (hyr.eq_of_tgt_none (hcat (hwc.resolve_left (not_not.mpr e)))).symm
      · exact e
    have hqi : tgt w.obs = none := by rw [← tgt_cat hpa, ← hobs]; exact hi
    exact ⟨pa, w.obs, ha, hpa, hobs,
      (RGAlgebra.iter (stepsCmd (P := P) T)).carrier.lower
        (le_of_tgt_none (x := ⟨w.obs, x.st⟩) (y := w) rfl hqi) hw⟩
  · exact Or.inl (hc.of_le ha hi (hxw.trans (sq_le_of_not_cont hd)))

/-! ### Iterated steps at a cut -/

omit [CompleteSteps P] in
/-- Iterated steps split where an observation does: what comes before is finitely many, and
what comes after is again iterated steps. -/
theorem mem_iter_cat {T : Set (S × L × S)} {d q : P S L} {st : Status} (hd : FinSteps d)
    (hdq : tgt d = some (src q))
    (h : (⟨cat d q, st⟩ : Flagged (P S L)) ∈ (RGAlgebra.iter (stepsCmd (P := P) T)).carrier) :
    (⟨d, .done⟩ : Flagged (P S L)) ∈ (RGAlgebra.fiter (stepsCmd (P := P) T)).carrier ∧
      (⟨q, st⟩ : Flagged (P S L)) ∈ (RGAlgebra.iter (stepsCmd (P := P) T)).carrier := by
  have hu : (RGAlgebra.iter (stepsCmd (P := P) T) : Cmd (Flagged.fails (P S L))) =
      nil ⊔ stepsCmd T ⨾ RGAlgebra.iter (stepsCmd (P := P) T) := RGAlgebra.iter_unfold _
  have hf : (RGAlgebra.fiter (stepsCmd (P := P) T) : Cmd (Flagged.fails (P S L))) =
      nil ⊔ stepsCmd T ⨾ RGAlgebra.fiter (stepsCmd (P := P) T) := RGAlgebra.fiter_unfold _
  induction hd generalizing st with
  | unit o =>
    have ho : src q = o := (Option.some_injective _ ((tgt_unit o).symm.trans hdq)).symm
    rw [← ho, unit_cat] at h
    refine ⟨?_, h⟩
    rw [hf]
    exact LowerSet.mem_sup_iff.mpr (Or.inl (mem_nil.mpr ⟨by rw [src_unit], fun h => by cases h⟩))
  | @cons s l t r hr _ ih =>
    have hrq : tgt r = some (src q) := by rw [← tgt_cat (tgt_step_eq hr)]; exact hdq
    have hsrc : src (cat r q) = t := by rw [src_cat hrq]; exact hr
    rw [cat_assoc (tgt_step_eq hr) hrq, hu] at h
    rcases LowerSet.mem_sup_iff.mp h with h | h
    · exact absurd (mem_nil.mp h).1 (cat_step_ne_unit hsrc _)
    rcases mem_stepsCmd_seq.mp h with h | ⟨s', l', t', q₀, st', hT, hq₀, hc, hle⟩
    · exact absurd h (cat_step_not_mem_bot hsrc st)
    obtain ⟨rfl, rfl, rfl, hle'⟩ := (cat_step_le_iff hsrc hq₀).mp hle
    obtain ⟨hr', hq'⟩ :=
      ih hrq ((RGAlgebra.iter (stepsCmd (P := P) T)).carrier.lower hle' hc)
    refine ⟨?_, hq'⟩
    rw [hf]
    exact LowerSet.mem_sup_iff.mpr (Or.inr (mem_stepsCmd_seq_of hT hr hr'))

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
theorem sup_conj_sup (a b c d : Cmd (Flagged.fails (P S L))) :
    (a ⊔ b) ⋒ (c ⊔ d) = a ⋒ c ⊔ a ⋒ d ⊔ (b ⋒ c ⊔ b ⋒ d) := by
  rw [conj_comm, conj_sup, conj_comm (c ⊔ d) a, conj_comm (c ⊔ d) b, conj_sup, conj_sup]

omit [CompleteSteps P] in
/-- Steps of `u` and steps of `v`, conjoined, are steps of both. -/
theorem iter_conj_iter_le (u v : Set (S × L × S)) :
    RGAlgebra.iter (stepsCmd (P := P) u) ⋒ RGAlgebra.iter (stepsCmd (P := P) v) ≤
      RGAlgebra.iter (stepsCmd (P := P) (u ∩ v)) := by
  set I := RGAlgebra.iter (stepsCmd (P := P) u)
  set J := RGAlgebra.iter (stepsCmd (P := P) v)
  have hu : I = nil ⊔ stepsCmd u ⨾ I := RGAlgebra.iter_unfold _
  have hv : J = nil ⊔ stepsCmd v ⨾ J := RGAlgebra.iter_unfold _
  refine RGAlgebra.le_iter (?_ : I ⋒ J ≤ nil ⊔ stepsCmd (u ∩ v) ⨾ (I ⋒ J))
  conv_lhs => rw [hu, hv]
  rw [sup_conj_sup]
  refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
  · rw [conj_idem]
    exact le_sup_left
  · rw [nil_conj_stepsCmd_seq]
    exact bot_le
  · rw [conj_comm, nil_conj_stepsCmd_seq]
    exact bot_le
  · rw [stepsCmd_seq_conj]
    exact le_sup_right

/-! ### The cut -/

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
/-- Below a finite abort, an infinite observation passes through where it aborts. -/
theorem prefix_of_inf_le_abort {x : Flagged (P S L)} {p : P S L} (hi : tgt x.obs = none)
    (hp : tgt p ≠ none) (h : x ≤ ⟨p, .abort⟩) : Prefix p x.obs := by
  rcases le_iff.mp h with e | ⟨-, hq⟩ | ⟨-, hq⟩ | ⟨-, -, r, hxr, hpr⟩ | ⟨e, -⟩
  · have e' : x.obs = p := congrArg Flagged.obs e
    exact (hp (e' ▸ hi)).elim
  · have e' : x.obs = p := hq.eq_of_tgt_none hi
    exact (hp (e' ▸ hi)).elim
  · exact hq
  · exact (hxr.eq_of_tgt_none hi) ▸ hpr
  · have e' : x.obs = p := e
    exact (hp (e' ▸ hi)).elim

/-- One side finished first, at `pa`; the other at `pa` followed by `e`. -/
theorem mem_cut_of_terminated {c d : Cmd (Flagged.fails (P S L))} {u v : Set (S × L × S)}
    {x : Flagged (P S L)} {pa e q : P S L} (hpa : (⟨pa, .done⟩ : Flagged (P S L)) ∈ c.carrier)
    (hpb : (⟨cat pa e, .done⟩ : Flagged (P S L)) ∈ d.carrier) (hpae : tgt pa = some (src e))
    (heq : tgt e = some (src q)) (hx : x.obs = cat (cat pa e) q)
    (hu : (⟨cat e q, x.st⟩ : Flagged (P S L)) ∈ (RGAlgebra.iter (stepsCmd (P := P) u)).carrier)
    (hv : (⟨q, x.st⟩ : Flagged (P S L)) ∈ (RGAlgebra.iter (stepsCmd (P := P) v)).carrier) :
    x ∈ (((c ⨾ RGAlgebra.fiter (stepsCmd (P := P) u)) ⋒
      (d ⨾ RGAlgebra.fiter (stepsCmd (P := P) v))) ⨾
        RGAlgebra.iter (stepsCmd (P := P) (u ∩ v))).carrier := by
  obtain ⟨he, hqu⟩ := mem_iter_cat (CompleteSteps.finSteps_of_tgt heq) heq hu
  have hq : (⟨q, x.st⟩ : Flagged (P S L)) ∈
      (RGAlgebra.iter (stepsCmd (P := P) (u ∩ v))).carrier :=
    iter_conj_iter_le u v (inf_le_conj _ _ ⟨hqu, hv⟩)
  have hpbq : tgt (cat pa e) = some (src q) := by rw [tgt_cat hpae]; exact heq
  have hc : (⟨cat pa e, .done⟩ : Flagged (P S L)) ∈
      (c ⨾ RGAlgebra.fiter (stepsCmd (P := P) u)).carrier :=
    mem_seq.mpr ⟨_, hpa, _, he, (sq_done_pos (y := ⟨e, .done⟩) hpae).ge⟩
  have hd : (⟨cat pa e, .done⟩ : Flagged (P S L)) ∈
      (d ⨾ RGAlgebra.fiter (stepsCmd (P := P) v)).carrier :=
    le_seq_of_nil_le (RGAlgebra.nil_le_fiter _) hpb
  refine mem_seq.mpr ⟨_, mem_conj.mpr (Or.inl ⟨hc, hd⟩), _, hq, ?_⟩
  rw [sq_done_pos (y := ⟨q, x.st⟩) hpbq]
  exact le_of_eq (Flagged.ext hx rfl)

omit [IndexedObs P] [StepObs P] [CompleteSteps P] in
/-- A prefix of finitely many steps continues by a unit when it is the whole. -/
theorem exists_cat_of_prefix {pa pb : P S L} (hpa : tgt pa ≠ none) (h : Prefix pa pb) :
    ∃ e, tgt pa = some (src e) ∧ cat pa e = pb := by
  rcases h with rfl | ⟨e, he, rfl⟩
  · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hpa
    exact ⟨unit o, by rw [src_unit]; exact ho, cat_unit ho⟩
  · exact ⟨e, he, rfl⟩

/-- Both sides terminated, at `pa` and `pb`, each then taking infinitely many steps of its kind:
the later one cuts. -/
theorem mem_cut_of_both {c d : Cmd (Flagged.fails (P S L))} {u v : Set (S × L × S)}
    {x : Flagged (P S L)} {pa pb q q' : P S L}
    (hpa : (⟨pa, .done⟩ : Flagged (P S L)) ∈ c.carrier) (hpaq : tgt pa = some (src q))
    (hxa : x.obs = cat pa q)
    (hq : (⟨q, x.st⟩ : Flagged (P S L)) ∈ (RGAlgebra.iter (stepsCmd (P := P) u)).carrier)
    (hpb : (⟨pb, .done⟩ : Flagged (P S L)) ∈ d.carrier) (hpbq : tgt pb = some (src q'))
    (hxb : x.obs = cat pb q')
    (hq' : (⟨q', x.st⟩ : Flagged (P S L)) ∈ (RGAlgebra.iter (stepsCmd (P := P) v)).carrier)
    (h : Prefix pa pb) :
    x ∈ (((c ⨾ RGAlgebra.fiter (stepsCmd (P := P) u)) ⋒
      (d ⨾ RGAlgebra.fiter (stepsCmd (P := P) v))) ⨾
        RGAlgebra.iter (stepsCmd (P := P) (u ∩ v))).carrier := by
  obtain ⟨e, hpae, rfl⟩ :=
    exists_cat_of_prefix (by rw [hpaq]; exact Option.some_ne_none _) h
  have heq : tgt e = some (src q') := by rw [← tgt_cat hpae]; exact hpbq
  have hqe : q = cat e q' := LeftCancel.cat_left_cancel hpaq
    (by rw [src_cat heq]; exact hpae)
    (hxa.symm.trans (hxb.trans (cat_assoc hpae heq)))
  exact mem_cut_of_terminated hpa hpb hpae heq hxb (hqe ▸ hq) hq'

/-- The cut: two commands whose infinite observations abort first, each followed by any number
of steps of its own kind, are, under weak conjunction, finitely many steps of each kind, then
steps of both. -/
theorem conj_cut {c d : Cmd (Flagged.fails (P S L))} (hc : AbortCovered c) (hd : AbortCovered d)
    (u v : Set (S × L × S)) :
    (c ⨾ RGAlgebra.iter (stepsCmd (P := P) u)) ⋒ (d ⨾ RGAlgebra.iter (stepsCmd (P := P) v)) ≤
      ((c ⨾ RGAlgebra.fiter (stepsCmd (P := P) u)) ⋒
        (d ⨾ RGAlgebra.fiter (stepsCmd (P := P) v))) ⨾
          RGAlgebra.iter (stepsCmd (P := P) (u ∩ v)) := by
  set R₀ := (c ⨾ RGAlgebra.fiter (stepsCmd (P := P) u)) ⋒
    (d ⨾ RGAlgebra.fiter (stepsCmd (P := P) v)) with hR₀def
  have hR₀ : R₀ ≤ R₀ ⨾ RGAlgebra.iter (stepsCmd (P := P) (u ∩ v)) :=
    le_seq_of_nil_le (RGAlgebra.nil_le_iter _)
  have hcF : c ≤ c ⨾ RGAlgebra.fiter (stepsCmd (P := P) u) :=
    le_seq_of_nil_le (RGAlgebra.nil_le_fiter _)
  have hdF : d ≤ d ⨾ RGAlgebra.fiter (stepsCmd (P := P) v) :=
    le_seq_of_nil_le (RGAlgebra.nil_le_fiter _)
  have meet (x : Flagged (P S L))
      (hxc : x ∈ (c ⨾ RGAlgebra.iter (stepsCmd (P := P) u)).carrier)
      (hxd : x ∈ (d ⨾ RGAlgebra.iter (stepsCmd (P := P) v)).carrier) :
      x ∈ (R₀ ⨾ RGAlgebra.iter (stepsCmd (P := P) (u ∩ v))).carrier := by
    by_cases hi : tgt x.obs = none
    swap
    · exact hR₀ (mem_conj.mpr (Or.inl ⟨mem_seq_fiter_of_fin hxc hi,
        mem_seq_fiter_of_fin hxd hi⟩))
    have passF {e : Cmd (Flagged.fails (P S L))} {T : Set (S × L × S)}
        (hx : x ∈ (e ⨾ RGAlgebra.iter (stepsCmd (P := P) T)).carrier) {p : P S L}
        (hp : tgt p ≠ none) (hpx : Prefix p x.obs) :
        Passes (e ⨾ RGAlgebra.fiter (stepsCmd (P := P) T)).carrier p :=
      mem_seq_fiter_of_fin
        ((e ⨾ RGAlgebra.iter (stepsCmd (P := P) T)).carrier.lower (le_of_fail rfl hpx) hx) hp
    rcases mem_seq_iter_inf hc hxc hi with ⟨p, hp, hpc, hxp⟩ | ⟨pa, q, hpa, hpaq, hxa, hq⟩
    · exact hR₀ (mem_conj.mpr (Or.inr ⟨p,
        Or.inl ⟨hcF hpc, passF hxd hp (prefix_of_inf_le_abort hi hp hxp)⟩, hxp⟩))
    rcases mem_seq_iter_inf hd hxd hi with ⟨p, hp, hpd, hxp⟩ | ⟨pb, q', hpb, hpbq, hxb, hq'⟩
    · exact hR₀ (mem_conj.mpr (Or.inr ⟨p,
        Or.inr ⟨passF hxc hp (prefix_of_inf_le_abort hi hp hxp), hdF hpd⟩, hxp⟩))
    rcases LinearPrefix.prefix_total (hxa ▸ prefix_cat hpaq) (hxb ▸ prefix_cat hpbq) with h | h
    · exact mem_cut_of_both hpa hpaq hxa hq hpb hpbq hxb hq' h
    · have := mem_cut_of_both hpb hpbq hxb hq' hpa hpaq hxa hq h
      rwa [conj_comm, inter_comm] at this
  intro x hx
  rcases mem_conj.mp hx with ⟨h₁, h₂⟩ | ⟨p, hk, hxp⟩
  · exact meet x h₁ h₂
  by_cases hp : tgt p = none
  · have hxf : x ≤ ⟨p, .fail⟩ := hxp.trans (le_of_tgt_none rfl hp)
    exact meet x ((c ⨾ RGAlgebra.iter (stepsCmd (P := P) u)).carrier.lower hxf hk.passes.1)
      ((d ⨾ RGAlgebra.iter (stepsCmd (P := P) v)).carrier.lower hxf hk.passes.2)
  · have hk' : Key (c ⨾ RGAlgebra.fiter (stepsCmd (P := P) u)).carrier
        (d ⨾ RGAlgebra.fiter (stepsCmd (P := P) v)).carrier p :=
      hk.imp (fun h => ⟨mem_seq_fiter_of_fin h.1 hp, mem_seq_fiter_of_fin h.2 hp⟩)
        fun h => ⟨mem_seq_fiter_of_fin h.1 hp, mem_seq_fiter_of_fin h.2 hp⟩
    exact hR₀ (mem_conj.mpr (Or.inr ⟨p, hk', hxp⟩))

end Cmd

end Obs
