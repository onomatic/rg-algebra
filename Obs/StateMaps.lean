import Obs.Sync
import Obs.PullHom
import Obs.PullPar
import RGAlgebra.StateMaps

/-!
# Commands along maps of states

Commands over observations indexed by states, for each state type, with pulling back and pushing
forward along maps of states onto (`IndexedObs.restate`), are an instance of
`RGAlgebra.StateMaps` (`Cmd.instStateMaps`). This justifies the data refinement statement of
`RGAlgebra.StateMaps` in the model.

Pulling back along a map of states relabels steps by the preimage of their relation
(`Cmd.pull_restate_stepCmd`) and tests by the preimage of their predicate
(`Cmd.pull_restate_test`), and fixes `skip`. A run lifts into any set of states covering the
target, one state at a time, by a section of the map (`Cmd.chaos_le_push_within`); infinite runs
included, by coinduction. Runs of steps that lift one at a time lift from any given state, so
the lift of a continuation can start where the lift of what came before ends: the junction law
(`Cmd.push_seq_iter_le`).

## Main results

* `Cmd.pull_map_stepsCmd_seq` : pulling back a step-headed command along a map of states and
  labels.
* `Cmd.chaos_le_push_within` : runs lift into any set covering the target.
* `Cmd.exists_lift_iter` : runs of steps lift step by step, infinite ones as limits.
* `Cmd.push_seq_lift_le` : the junction law, for any continuation that lifts one observation
  at a time; so for iterated steps (`Cmd.push_seq_iter_le`) and one step
  (`Cmd.push_seq_step_le`).
* `Cmd.instStateMaps` : commands along maps of states.
-/

namespace Obs

open Set SeqObs Flagged IndexedObs StepObs
open RGAlgebra (relPre relOn relPre_univ StateMaps)

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]

namespace Cmd

variable {S S' L L' : Type}

/-- The steps that map into `T`. -/
def preMapSteps (h : S → S') (g : L → L') (T : Set (S' × L' × S')) : Set (S × L × S) :=
  (fun e => (h e.1, g e.2.1, h e.2.2)) ⁻¹' T

omit [StepObs P] in
theorem src_map_obs (h : S → S') (g : L → L') (q : P S L) : src (map h g q) = h (src q) := by
  rw [(map h g).src_map, obj_map]

theorem map_cat_step' (h : S → S') (g : L → L') {s : S} {l : L} {t : S} {q : P S L}
    (hq : src q = t) (st : Status) :
    Flagged.map (map (P := P) h g) ⟨cat (step s l t) q, st⟩ =
      ⟨cat (step (h s) (g l) (h t)) (map h g q), st⟩ := by
  refine Flagged.ext ?_ rfl
  change map h g (cat (step s l t) q) = _
  rw [(map h g).map_cat (tgt_step_eq hq), map_step]

theorem map_cat_step (h : S → S') (g : L → L') (hh : Function.Surjective (map (P := P) h g).obj)
    {s : S} {l : L} {t : S} {q : P S L} (hq : src q = t) (st : Status) :
    Flagged.relabel (map (P := P) h g) hh ⟨cat (step s l t) q, st⟩ =
      ⟨cat (step (h s) (g l) (h t)) (map h g q), st⟩ :=
  map_cat_step' h g hq st

/-- Pulling back a step-headed command along a map of states and labels. -/
theorem pullMap_stepsCmd_seq (h : S → S') (g : L → L') (T : Set (S' × L' × S'))
    (c : Cmd (Flagged.fails (P S' L'))) :
    pullMap (map (P := P) h g) (stepsCmd T ⨾ c) =
      stepsCmd (preMapSteps h g T) ⨾ pullMap (map (P := P) h g) c := by
  set f := Flagged.map (map (P := P) h g)
  have hbot : ∀ {x : Flagged (P S L)}, f x ∈ lowerClosure (Flagged.fails (P S' L')) →
      x ∈ lowerClosure (Flagged.fails (P S L)) := fun hx => (pullMap_map_bot (P := P) h g).le hx
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_stepsCmd_seq.mp (show f x ∈ (stepsCmd T ⨾ c).carrier from hx) with
      hb | ⟨s, l, t, q, st, hT, hq, hc, hx⟩
    · exact mem_of_mem_bot _ (hbot hb)
    rcases StepObs.cases x.obs with hu | ⟨l₀, t₀, q₀, hq₀, he⟩
    · have hx' : f x ∈ lowerClosure (Flagged.fails (P S' L')) := by
        rcases le_cat_step_cases hq hx with hb | ⟨q₁, hq₁, he', -⟩
        · exact hb
        · refine absurd ?_ (cat_step_ne_unit (P := P) (s := s) (l := l) (q := q₁) hq₁
            (h (src x.obs)))
          have h₁ : (f x).obs = cat (step s l t) q₁ := congrArg Flagged.obs he'
          rw [← h₁]
          change map h g x.obs = unit (h (src x.obs))
          rw [congrArg (map h g) hu, (map h g).map_unit, obj_map]
      exact mem_of_mem_bot _ (hbot hx')
    · have hxe : x = ⟨cat (step (src x.obs) l₀ t₀) q₀, x.st⟩ := Flagged.ext he rfl
      rw [hxe, show f = Flagged.map (map (P := P) h g) from rfl, map_cat_step' h g hq₀] at hx
      obtain ⟨hs, hl, ht, hle⟩ := (cat_step_le_iff (by rw [src_map_obs, hq₀]) hq).mp hx
      rw [hxe]
      refine mem_stepsCmd_seq_of (T := preMapSteps h g T)
        (show (h (src x.obs), g l₀, h t₀) ∈ T by rw [hs, hl, ht]; exact hT) hq₀ ?_
      exact c.carrier.lower hle hc
  · rcases mem_stepsCmd_seq.mp hx with hb | ⟨s, l, t, q, st, hT, hq, hc, hx⟩
    · exact mem_of_mem_bot _ hb
    refine (pullMap (map (P := P) h g) (stepsCmd T ⨾ c)).carrier.lower hx ?_
    change f ⟨cat (step s l t) q, st⟩ ∈ (stepsCmd T ⨾ c).carrier
    rw [show f = Flagged.map (map (P := P) h g) from rfl, map_cat_step' h g hq]
    exact mem_stepsCmd_seq_of hT (by rw [src_map_obs, hq]) hc

/-- Pulling back a step-headed command along a map of states and labels. -/
theorem pull_map_stepsCmd_seq (h : S → S') (g : L → L')
    (hh : Function.Surjective (map (P := P) h g).obj) (T : Set (S' × L' × S'))
    (c : Cmd (Flagged.fails (P S' L'))) :
    pull (Flagged.relabel (map (P := P) h g) hh) (stepsCmd T ⨾ c) =
      stepsCmd (preMapSteps h g T) ⨾ pull (Flagged.relabel (map (P := P) h g) hh) c :=
  pullMap_stepsCmd_seq h g T c

/-- Pulling back a step along any map of states: the preimage of its relation. -/
theorem pullMap_stepCmd (h : S → S') (l : L) (r : Set (S' × S')) :
    pullMap (map (P := P) h id) (stepCmd l r) = stepCmd l (relPre h r) := by
  have e := pullMap_stepsCmd_seq (P := P) h id (labelled l r) nil
  rw [seq_nil, pullMap_map_nil, seq_nil] at e
  have hT : preMapSteps h id (labelled l r) = labelled l (relPre h r) := by
    ext ⟨a, k, b⟩
    rfl
  rw [stepCmd_eq, stepCmd_eq, ← hT]
  exact e

/-- Pulling back a step along a map of states: the preimage of its relation. -/
theorem pull_restate_stepCmd (h : S → S') (hh : Function.Surjective h) (l : L)
    (r : Set (S' × S')) :
    pull (restate (P := P) h hh L) (stepCmd l r) = stepCmd l (relPre h r) :=
  pullMap_stepCmd h l r

omit [IndexedObs P] [StepObs P] in
/-- A test holds immediately, where it is true. -/
theorem mem_test_iff_nil {p : Set S} {x : Flagged (P S L)} :
    x ∈ (test p : Cmd (Flagged.fails (P S L))).carrier ↔
      x ∈ lowerClosure (Flagged.fails (P S L)) ∨
        (src x.obs ∈ p ∧ x ∈ (nil : Cmd (Flagged.fails (P S L))).carrier) := by
  rw [mem_test]
  refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun hle => mem_lowerClosure.mpr ⟨_, ⟨_, rfl⟩, hle⟩,
    fun hx => ?_⟩)
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp hx
  have hs : src x.obs = o := (src_eq_of_le hle).trans (src_unit o)
  subst hs
  exact hle

omit [StepObs P] in
/-- Pulling back a test along any map of states: the preimage of its predicate. -/
theorem pullMap_test (h : S → S') (p : Set S') :
    pullMap (map (P := P) h (id : L → L)) (test p) = test (h ⁻¹' p) := by
  set f := Flagged.map (map (P := P) h (id : L → L))
  have hbot := pullMap_map_bot (P := P) h (id : L → L)
  have hnil := pullMap_map_nil (P := P) h (id : L → L)
  have hsrc : ∀ x : Flagged (P S L), src (f x).obs = h (src x.obs) := fun x =>
    src_map_obs h id x.obs
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_test_iff_nil.mp (show f x ∈ (test p).carrier from hx) with hb | ⟨hp, hn⟩
    · exact mem_test_iff_nil.mpr (Or.inl (hbot.le hb))
    · exact mem_test_iff_nil.mpr (Or.inr ⟨show h (src x.obs) ∈ p from hsrc x ▸ hp, hnil.le hn⟩)
  · change f x ∈ (test p).carrier
    rcases mem_test_iff_nil.mp hx with hb | ⟨hp, hn⟩
    · exact mem_test_iff_nil.mpr (Or.inl (hbot.ge hb))
    · exact mem_test_iff_nil.mpr (Or.inr ⟨(hsrc x).symm ▸ hp, hnil.ge hn⟩)

omit [StepObs P] in
/-- Pulling back a test along a map of states: the preimage of its predicate. -/
theorem pull_restate_test (h : S → S') (hh : Function.Surjective h) (p : Set S') :
    pull (restate (P := P) h hh L) (test p) = test (h ⁻¹' p) :=
  pullMap_test h p

omit [StepObs P] in
/-- Pulling back along a map of states commutes with iteration. -/
theorem pull_restate_iter (h : S → S') (hh : Function.Surjective h)
    (c : Cmd (Flagged.fails (P S' L))) :
    pull (restate (P := P) h hh L) (RGAlgebra.iter c) = RGAlgebra.iter (pull (restate (P := P) h hh L) c) :=
  (pullHom (P := P) h id (obj_surjective hh L)).map_iter
    (pullHom_sInf (P := P) h id (obj_surjective hh L)) c

/-- Pulling back along a map of states fixes `skip`. -/
theorem pull_restate_skip [CompleteSteps P] (h : S → S') (hh : Function.Surjective h) :
    pull (restate (P := P) h hh Agent) (skip (P := P S')) = skip (P := P S) := by
  rw [skip_eq_iter, skip_eq_iter, pull_restate_iter, pull_restate_stepCmd, relPre_univ]

/-- A run lifts, one state at a time, into any set of states covering the target: runs staying
in `R` push forward onto all runs. Infinite runs too, by coinduction. -/
theorem chaos_le_push_within (h : S → S') (hh : Function.Surjective h) (R : Set S)
    (hR : ∀ t, ∃ s ∈ R, h s = t) :
    (chaos : Cmd (Flagged.fails (P S' Agent))) ≤
      push (restate (P := P) h hh Agent) (test R ⨾
        RGAlgebra.iter (stepCmd Agent.prog (relOn R) ⊔ stepCmd Agent.env (relOn R))) := by
  choose k hkR hk using hR
  set T := labelled Agent.prog (relOn R) ∪ labelled Agent.env (relOn R)
  let lift : Flagged (P S' Agent) → Flagged (P S Agent) := fun x => ⟨map k id x.obs, x.st⟩
  let X : Cmd (Flagged.fails (P S Agent)) :=
    ⟨lowerClosure (lift '' (chaos : Cmd (Flagged.fails (P S' Agent))).carrier ∪
      Flagged.fails (P S Agent)), fun _ hz => subset_lowerClosure (Or.inr hz)⟩
  have hX : X ≤ RGAlgebra.iter (stepsCmd T) := by
    refine RGAlgebra.le_iter fun y hy => ?_
    obtain ⟨z, ⟨x, hx, rfl⟩ | hz, hyz⟩ := mem_lowerClosure.mp hy
    · refine (nil ⊔ stepsCmd T ⨾ X).carrier.lower hyz (LowerSet.mem_sup_iff.mpr ?_)
      rcases StepObs.cases x.obs with hu | ⟨l, t, q, hq, he⟩
      · refine Or.inl (mem_nil.mpr ⟨?_, show x.st ≠ .abort from st_ne_abort_of_unit hu hx⟩)
        change map k id x.obs = unit (src (map k id x.obs))
        rw [hu, (map k id).map_unit, obj_map, src_unit]
      · refine Or.inr ?_
        have hxe : x = ⟨cat (step (src x.obs) l t) q, x.st⟩ := Flagged.ext he rfl
        have hl : lift x = ⟨cat (step (k (src x.obs)) l (k t)) (map k id q), x.st⟩ := by
          refine Flagged.ext ?_ rfl
          change map k id x.obs = cat (step (k (src x.obs)) l (k t)) (map k id q)
          conv_lhs => rw [he]
          rw [(map k id).map_cat (tgt_step_eq hq), map_step]
          rfl
        rw [hl]
        refine mem_stepsCmd_seq_of (by cases l <;> simp [T, labelled, relOn, hkR])
          (by rw [src_map_obs, hq]) ?_
        exact subset_lowerClosure (Or.inl ⟨⟨q, x.st⟩, (mem_chaos_cat_step hq).mp (hxe ▸ hx), rfl⟩)
    · exact mem_of_mem_bot _ (mem_lowerClosure.mpr ⟨z, hz, hyz⟩)
  intro x hx
  refine mem_push.mpr ⟨lift x, ?_, le_of_eq (Flagged.ext ?_ rfl)⟩
  · rw [atom_eq]
    refine mem_test_seq.mpr (Or.inr ⟨hX (subset_lowerClosure (Or.inl ⟨x, hx, rfl⟩)), ?_⟩)
    change src (map k id x.obs) ∈ R
    rw [src_map_obs]
    exact hkR _
  · change x.obs = map h id (map k id x.obs)
    rw [map_map, show h ∘ k = id from funext hk]
    exact (map_id _).symm

/-! ### Functoriality, tests and aborts -/

omit [StepObs P] in
theorem pull_restate_id (hh : Function.Surjective (id : S → S))
    (c : Cmd (Flagged.fails (P S L))) : pull (restate (P := P) id hh L) c = c := by
  have e : ∀ x : Flagged (P S L), restate (P := P) id hh L x = x := fun x =>
    Flagged.ext (map_id x.obs) rfl
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · have hx' : restate (P := P) id hh L x ∈ c.carrier := hx
    rwa [e] at hx'
  · change restate (P := P) id hh L x ∈ c.carrier
    rwa [e]

omit [StepObs P] in
theorem pull_restate_comp {S'' : Type} (f : S → S') (g : S' → S'') (hf : Function.Surjective f)
    (hg : Function.Surjective g) (hgf : Function.Surjective (g ∘ f))
    (c : Cmd (Flagged.fails (P S'' L))) :
    pull (restate (P := P) (g ∘ f) hgf L) c =
      pull (restate f hf L) (pull (restate g hg L) c) := by
  have e : ∀ x : Flagged (P S L),
      restate (P := P) g hg L (restate f hf L x) = restate (g ∘ f) hgf L x :=
    restate_restate_of fun _ => rfl
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · change restate g hg L (restate f hf L x) ∈ c.carrier
    rw [e]
    exact hx
  · change restate (g ∘ f) hgf L x ∈ c.carrier
    rw [← e]
    exact hx

omit [StepObs P] in
/-- A test lifts into the preimage: a unit over a state where it holds is the image of one. -/
theorem test_image_le_push (h : S → S') (hh : Function.Surjective h) (p : Set S) :
    (test (h '' p) : Cmd (Flagged.fails (P S' L))) ≤ push (restate (P := P) h hh L) (test p) := by
  intro x hx
  rcases mem_test.mp hx with hb | ⟨⟨s, hs, hsx⟩, hle⟩
  · exact mem_of_mem_bot _ hb
  refine mem_push.mpr ⟨⟨unit s, .done⟩, mem_test.mpr (Or.inr ⟨?_, le_of_eq ?_⟩),
    hle.trans (le_of_eq (Flagged.ext ?_ rfl))⟩
  · change src (unit s) ∈ p
    rw [src_unit]
    exact hs
  · change (⟨unit s, .done⟩ : Flagged (P S L)) = ⟨unit (src (unit s)), .done⟩
    rw [src_unit]
  · change unit (src x.obs) = map h id (unit s)
    rw [(map h id).map_unit, obj_map, hsx]

omit [IndexedObs P] [StepObs P] in
/-- Whatever follows below `y`, it is below `y` aborted. -/
theorem sq_le_abort_of_le {a y : Flagged (P S L)} (h : a ≤ y) (t : Flagged (P S L)) :
    sq a t ≤ ⟨y.obs, .abort⟩ := by
  rcases le_iff.mp h with e | ⟨hs, hp⟩ | ⟨hp⟩ | ⟨hs, -, hj⟩ | ⟨e, -⟩
  · subst e
    exact le_of_abort rfl (prefix_sq a t)
  · rw [sq_of_ne_done (by rw [hs]; decide)]
    exact le_of_fail hs hp
  · exact le_of_abort rfl (hp.2.trans (prefix_sq a t))
  · rw [sq_of_ne_done (by rw [hs]; decide)]
    exact le_of_joint hs rfl hj
  · exact le_of_abort rfl (by rw [← e]; exact prefix_sq a t)

omit [IndexedObs P] [StepObs P] in
/-- Below something that does not terminate, or never ends, whatever follows changes nothing. -/
theorem sq_le_of_le {a y : Flagged (P S L)} (h : a ≤ y)
    (hy : y.st ≠ .done ∨ tgt y.obs = none) (t : Flagged (P S L)) : sq a t ≤ y := by
  have hsq : ∀ b : Flagged (P S L), b.st = .done → tgt b.obs = none → sq b t = ⟨b.obs, .fail⟩ := by
    rintro ⟨p, st⟩ hd hi
    change st = .done at hd
    subst hd
    exact sq_done_neg (by change tgt p ≠ _; rw [hi]; simp)
  by_cases ha : a.st = .done
  · rcases le_iff.mp h with e | ⟨hs, -⟩ | ⟨hs, hp⟩ | ⟨hs, -, -⟩ | ⟨e, hi⟩
    · subst e
      rcases hy with hy | hy
      · exact absurd ha hy
      · rw [hsq a ha hy]
        exact le_of_tgt_none rfl hy
    · exact absurd (ha.symm.trans hs) (by decide)
    · exact le_of_abort hs (hp.trans (prefix_sq a t))
    · exact absurd (ha.symm.trans hs) (by decide)
    · rw [hsq a ha hi]
      exact le_of_tgt_none e hi
  · rw [sq_of_ne_done ha]
    exact h

omit [StepObs P] in
/-- An abort lifts, from wherever the lift ends. -/
theorem push_restate_seq_top (h : S → S') (hh : Function.Surjective h)
    (c : Cmd (Flagged.fails (P S L))) :
    push (restate (P := P) h hh L) c ⨾ ⊤ ≤ push (restate h hh L) (c ⨾ ⊤) := by
  set f := restate (P := P) h hh L
  intro x hx
  obtain ⟨a, ha, t, -, hxat⟩ := mem_seq.mp hx
  obtain ⟨a', ha', haa'⟩ := mem_push.mp ha
  refine (push f (c ⨾ ⊤)).carrier.lower hxat ?_
  by_cases hd : a'.st = .done ∧ tgt a'.obs ≠ none
  · obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp hd.2
    have hab : (⟨a'.obs, .abort⟩ : Flagged (P S L)) ∈ (c ⨾ ⊤).carrier := by
      refine mem_seq.mpr ⟨a', ha', ⟨unit o, .abort⟩, trivial, le_of_eq ?_⟩
      obtain ⟨p, st⟩ := a'
      obtain ⟨hd', -⟩ := hd
      change st = .done at hd'
      subst hd'
      change tgt p = some o at ho
      rw [sq_done_pos (by rw [ho, src_unit])]
      exact Flagged.ext (cat_unit ho).symm rfl
    exact mem_push.mpr ⟨_, hab, sq_le_abort_of_le haa' t⟩
  · have hy : (f a').st ≠ .done ∨ tgt (f a').obs = none := by
      by_cases hs : a'.st = .done
      · exact Or.inr ((map h id).tgt_map_none.mpr (not_not.mp fun hn => hd ⟨hs, hn⟩))
      · exact Or.inl hs
    have ha'' : a' ∈ (c ⨾ ⊤).carrier := by
      refine mem_seq.mpr ⟨a', ha', ⟨unit (src a'.obs), .fail⟩, trivial, ?_⟩
      by_cases hs : a'.st = .done
      · have hi : tgt a'.obs = none := not_not.mp fun hn => hd ⟨hs, hn⟩
        obtain ⟨p, st⟩ := a'
        change st = .done at hs
        subst hs
        rw [sq_done_neg (by change tgt p ≠ _; rw [hi]; simp)]
        exact le_of_tgt_none rfl hi
      · rw [sq_of_ne_done hs]
    exact mem_push.mpr ⟨a', ha'', sq_le_of_le haa' hy t⟩

omit [IndexedObs P] [StepObs P] in
theorem sq_fail_unit_of_done {p : P S L} (o : S) :
    sq (⟨p, .done⟩ : Flagged (P S L)) ⟨unit o, .fail⟩ = ⟨p, .fail⟩ := by
  by_cases ho : tgt p = some o
  · rw [sq_done_pos (by rw [ho, src_unit])]
    exact Flagged.ext (cat_unit ho) rfl
  · rw [sq_done_neg (by rw [src_unit]; exact ho)]

omit [StepObs P] in
/-- What fails at once lifts, after wherever the lift ends. -/
theorem push_restate_seq_bot (h : S → S') (hh : Function.Surjective h)
    (c : Cmd (Flagged.fails (P S L))) :
    push (restate (P := P) h hh L) c ⨾ ⊥ ≤ push (restate h hh L) (c ⨾ ⊥) := by
  set f := restate (P := P) h hh L
  intro x hx
  obtain ⟨a, ha, t, ht, hxat⟩ := mem_seq.mp hx
  obtain ⟨a', ha', haa'⟩ := mem_push.mp ha
  obtain ⟨_, ⟨o, rfl⟩, hto⟩ := mem_lowerClosure.mp ht
  refine (push f (c ⨾ ⊥)).carrier.lower (hxat.trans (sq_mono_right a hto)) ?_
  have hu : (⟨unit (src a'.obs), .fail⟩ : Flagged (P S L)) ∈
      (⊥ : Cmd (Flagged.fails (P S L))).carrier :=
    subset_lowerClosure ⟨_, rfl⟩
  have hle : sq a ⟨unit o, .fail⟩ ≤ a := by
    by_cases hs : a.st = .done
    · obtain ⟨p, st⟩ := a
      change st = .done at hs
      subst hs
      rw [sq_fail_unit_of_done]
      exact le_of_fail rfl (Prefix.refl _)
    · exact (sq_of_ne_done hs _).le
  by_cases hd : a'.st = .done
  · have hw : (⟨a'.obs, .fail⟩ : Flagged (P S L)) ∈ (c ⨾ ⊥).carrier := by
      refine mem_seq.mpr ⟨a', ha', _, hu, le_of_eq ?_⟩
      obtain ⟨p, st⟩ := a'
      change st = .done at hd
      subst hd
      exact (sq_fail_unit_of_done _).symm
    refine mem_push.mpr ⟨_, hw, ?_⟩
    change sq a _ ≤ (⟨map h id a'.obs, .fail⟩ : Flagged (P S' L))
    rcases le_iff.mp haa' with e | ⟨hs, hp⟩ | ⟨hs, -⟩ | ⟨-, hs, -⟩ | ⟨e, hi⟩
    · rw [e]
      change sq ⟨map h id a'.obs, a'.st⟩ _ ≤ _
      rw [hd, sq_fail_unit_of_done]
    · rw [sq_of_ne_done (by rw [hs]; decide)]
      exact le_of_fail hs hp
    · exact absurd (hd.symm.trans hs) (by simp)
    · exact absurd (hd.symm.trans hs) (by simp)
    · by_cases hs : a.st = .done
      · obtain ⟨p, st⟩ := a
        change st = .done at hs
        subst hs
        rw [sq_fail_unit_of_done]
        exact le_of_tgt_none e hi
      · rw [sq_of_ne_done hs]
        exact le_of_tgt_none e hi
  · exact mem_push.mpr ⟨a', mem_seq.mpr ⟨a', ha', _, hu, (sq_of_ne_done hd _).ge⟩,
      hle.trans haa'⟩

/-- One step of `T` from the image of a state lifts to a step of `U` from that state. -/
theorem exists_lift_step (h : S → S') {T : Set (S' × L × S')} {U : Set (S × L × S)} {s : S}
    (hl : ∀ l t', (h s, l, t') ∈ T → ∃ t, h t = t' ∧ (s, l, t) ∈ U) {x : Flagged (P S' L)}
    (hx : x ∈ (stepsCmd T).carrier) (hb : x ∉ lowerClosure (Flagged.fails (P S' L)))
    (hs : src x.obs = h s) :
    ∃ y ∈ (stepsCmd (P := P) U).carrier, src y.obs = s ∧ x ≤ ⟨map h id y.obs, y.st⟩ := by
  rw [← seq_nil (stepsCmd T)] at hx
  rcases mem_stepsCmd_seq.mp hx with h0 | ⟨s₀, l, t₀, q, st, hT, hq, hn, hle⟩
  · exact absurd h0 hb
  rcases le_cat_step_cases hq hle with h0 | ⟨q₀, hq₀, hxe, -⟩
  · exact absurd h0 hb
  have hs₀ : s₀ = h s := by
    rw [← hs, hxe]
    change s₀ = src (cat (step s₀ l t₀) q₀)
    rw [src_cat (tgt_step_eq hq₀), src_step]
  subst hs₀
  obtain ⟨t, rfl, hU⟩ := hl l t₀ hT
  obtain ⟨hqu, hst⟩ := mem_nil.mp hn
  have hq' : q = unit (h t) := by rw [hq] at hqu; exact hqu
  have hy := mem_stepsCmd_seq_of (c := nil) (P := P) hU (src_unit t)
    (mem_nil.mpr ⟨by rw [src_unit], hst⟩)
  rw [seq_nil] at hy
  refine ⟨_, hy, ?_, ?_⟩
  · change src (cat (step s l t) (unit t)) = s
    rw [src_cat (tgt_step_eq (src_unit t)), src_step]
  · change x ≤ ⟨map h id (cat (step s l t) (unit t)), st⟩
    rw [(map h id).map_cat (tgt_step_eq (src_unit t)), map_step, (map h id).map_unit, obj_map,
      ← hq']
    exact hle

/-! ### The junction law -/

/-- Each step of `T` from the image of a state of `Q` lifts to a step of `U` from that state,
into `Q`. -/
def StepLift (h : S → S') (Q : Set S) (T : Set (S' × L × S')) (U : Set (S × L × S)) : Prop :=
  ∀ s ∈ Q, ∀ l t', (h s, l, t') ∈ T → ∃ t ∈ Q, h t = t' ∧ (s, l, t) ∈ U

omit [IndexedObs P] [StepObs P] in
theorem done_not_mem_bot {x : Flagged (P S L)} (hx : x.st = .done) :
    x ∉ lowerClosure (Flagged.fails (P S L)) := fun hb => by
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp hb
  rcases le_iff.mp hle with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, hi⟩
  · exact absurd (hx.symm.trans (congrArg Flagged.st e)) (by simp)
  · exact absurd (hx.symm.trans e) (by simp)
  · cases e
  · exact absurd (hx.symm.trans e) (by simp)
  · rw [e] at hi
    simp [tgt_unit] at hi

omit [IndexedObs P] [StepObs P] in
/-- A terminated, finite observation of `c ⨾ τ Q` ends in `Q`, unless it extends an abort of
`c ⨾ τ Q`. -/
theorem tgt_mem_of_seq_test {c : Cmd (Flagged.fails (P S L))} {Q : Set S} {x : Flagged (P S L)}
    (hx : x ∈ (c ⨾ test Q).carrier) (hd : x.st = .done) {o : S} (ho : tgt x.obs = some o) :
    o ∈ Q ∨ ∃ z ∈ (c ⨾ test Q).carrier, z.st = .abort ∧ Prefix z.obs x.obs := by
  obtain ⟨a, ha, u, hu, hxu⟩ := mem_seq.mp hx
  have hy : sq a u ∈ (c ⨾ test Q).carrier := mem_seq.mpr ⟨a, ha, u, hu, le_rfl⟩
  have hst : ∀ {y : Flagged (P S L)}, x = y → y.st = .done := fun e => e ▸ hd
  rcases le_iff.mp hxu with e | ⟨hs, -⟩ | ⟨hs, hp⟩ | ⟨hs, -, -⟩ | ⟨e, hi⟩
  · obtain ⟨p, st⟩ := a
    cases st with
    | abort => cases hst e
    | fail => cases hst e
    | done =>
      by_cases ht : tgt p = some (src u.obs)
      · rw [sq_done_pos ht] at e
        have hud : u.st = .done := hst (y := ⟨cat p u.obs, u.st⟩) e
        rcases mem_test.mp hu with hb | ⟨hq, hle⟩
        · exact absurd hb (done_not_mem_bot hud)
        · have huo : u.obs = unit (src u.obs) := congrArg Flagged.obs (eq_of_le_done rfl hle hud)
          have hx' : tgt x.obs = some (src u.obs) := by
            rw [e]
            change tgt (cat p u.obs) = _
            rw [tgt_cat ht, huo, tgt_unit, src_unit]
          left
          rw [ho] at hx'
          rw [Option.some_injective _ hx']
          exact hq
      · rw [sq_done_neg ht] at e
        cases hst e
  · exact absurd (hd.symm.trans hs) (by simp)
  · exact Or.inr ⟨sq a u, hy, hs, hp⟩
  · exact absurd (hd.symm.trans hs) (by simp)
  · exact absurd (ho.symm.trans hi) (by simp)

section Lift

variable [CompleteSteps P]

/-- A run of steps of `T` of finitely many steps, from the image of a state of `Q`, lifts to a
run of steps of `U` from that state. By induction on the steps. -/
theorem exists_lift_iter_fin (h : S → S') {Q : Set S} {T : Set (S' × L × S')}
    {U : Set (S × L × S)} (hl : StepLift h Q T U) {p : P S' L} (hf : FinSteps p) :
    ∀ (st : Status) (s : S), s ∈ Q → src p = h s →
      (⟨p, st⟩ : Flagged (P S' L)) ∈ (RGAlgebra.iter (stepsCmd T)).carrier →
      ∃ y ∈ (RGAlgebra.iter (stepsCmd (P := P) U)).carrier, src y.obs = s ∧
        (⟨p, st⟩ : Flagged (P S' L)) ≤ ⟨map h id y.obs, y.st⟩ := by
  induction hf with
  | unit o =>
    intro st s _ hs hx
    have hne : st ≠ .abort := st_ne_abort_of_unit (x := ⟨unit o, st⟩)
      (by change unit o = unit (src (unit o)); rw [src_unit]) (iter_stepsCmd_le_chaos T hx)
    refine ⟨⟨unit s, st⟩, RGAlgebra.nil_le_iter (stepsCmd (P := P) U)
      (mem_nil.mpr ⟨by rw [src_unit], hne⟩),
      src_unit s, le_of_eq (Flagged.ext ?_ rfl)⟩
    change unit o = map h id (unit s)
    rw [(map h id).map_unit, obj_map, ← hs, src_unit]
  | @cons s₀ l t q hq _ ih =>
    intro st s hsQ hs hx
    have hs₀ : s₀ = h s := by rw [← hs, src_cat (tgt_step_eq hq), src_step]
    subst hs₀
    rcases LowerSet.mem_sup_iff.mp ((RGAlgebra.iter_unfold (stepsCmd (P := P) T)).le hx) with
      hn | hx'
    · exact absurd (mem_nil.mp hn).1 (cat_step_ne_unit hq _)
    rcases mem_stepsCmd_seq.mp hx' with hb | ⟨s₁, l₁, t₁, q₁, st₁, hT, hq₁, hc, hle⟩
    · exact absurd hb (cat_step_not_mem_bot hq st)
    obtain ⟨rfl, rfl, rfl, hle'⟩ := (cat_step_le_iff hq hq₁).mp hle
    obtain ⟨t', ht'Q, ht', hU⟩ := hl s hsQ _ _ hT
    obtain ⟨y, hy, hys, hqy⟩ :=
      ih st t' ht'Q (by rw [hq, ht'])
        ((RGAlgebra.iter (stepsCmd (P := P) T)).carrier.lower hle' hc)
    refine ⟨⟨cat (step s l t') y.obs, y.st⟩, ?_, ?_, ?_⟩
    · exact (RGAlgebra.iter_unfold (stepsCmd (P := P) U)).ge
        (LowerSet.mem_sup_iff.mpr (Or.inr (mem_stepsCmd_seq_of hU hys hy)))
    · change src (cat (step s l t') y.obs) = s
      rw [src_cat (tgt_step_eq hys), src_step]
    · change (⟨cat (step (h s) l t) q, st⟩ : Flagged (P S' L)) ≤
        ⟨map h id (cat (step s l t') y.obs), y.st⟩
      rw [(map h id).map_cat (tgt_step_eq hys), map_step]
      exact (cat_step_le_iff hq (by rw [src_map_obs, hys])).mpr ⟨rfl, rfl, ht'.symm, hqy⟩

omit [CompleteSteps P] in
/-- So far in lifting `x` from `s`: a lifted prefix `σ.1` from `s`, ending at a state of `Q`
over where the rest `σ.2` of `x` begins; the rest is still below `X` and still infinite. -/
def LiftStageS (h : S → S') (Q : Set S) (X : Cmd (Flagged.fails (P S' L)))
    (x : Flagged (P S' L)) (s : S) (σ : P S L × Flagged (P S' L)) : Prop :=
  src σ.1 = s ∧ (∃ s' ∈ Q, tgt σ.1 = some s' ∧ h s' = src σ.2.obs) ∧ σ.2 ∈ X.carrier ∧
    tgt σ.2.obs = none ∧ cat (map h id σ.1) σ.2.obs = x.obs ∧ σ.2.st = x.st

/-- An infinite run of steps of `T`, from the image of a state of `Q`, lifts to a run of steps of
`U` from that state. The lift is chosen one step at a time, each from where the last ended; the
lifted prefixes form a chain, and its limit is the lift. -/
theorem exists_lift_iter_inf (h : S → S') {Q : Set S} {T : Set (S' × L × S')}
    {U : Set (S × L × S)} (hl : StepLift h Q T U) {s : S} (hsQ : s ∈ Q) {x : Flagged (P S' L)}
    (hx : x ∈ (RGAlgebra.iter (stepsCmd T)).carrier) (hs : src x.obs = h s)
    (hi : tgt x.obs = none) :
    ∃ y ∈ (RGAlgebra.iter (stepsCmd (P := P) U)).carrier, src y.obs = s ∧
      x ≤ ⟨map h id y.obs, y.st⟩ := by
  let M := IndexedObs.map (P := P) h (id : L → L)
  let X := RGAlgebra.iter (stepsCmd (P := P) T)
  have hX : X ≤ nil ⊔ stepsCmd T ⨾ X := (RGAlgebra.iter_unfold _).le
  have hb : ∀ y ∈ (nil : Cmd (Flagged.fails (P S' L))).carrier, tgt y.obs ≠ none :=
    fun _ hy => tgt_ne_none_of_mem_nil hy
  -- One more step of the lift, from where the lifted prefix ends.
  have hadv : ∀ σ : {σ // LiftStageS h Q X x s σ}, ∃ σ' : {σ // LiftStageS h Q X x s σ},
      ∃ s' l t, (s', l, t) ∈ U ∧ tgt σ.1.1 = some s' ∧ σ'.1.1 = cat σ.1.1 (step s' l t) ∧
        σ.1.2.obs = cat (step (h s') l (h t)) σ'.1.2.obs ∧ src σ'.1.2.obs = h t := by
    rintro ⟨⟨p, r⟩, hps, ⟨s', hs'Q, hpt, hs'r⟩, hr, hri, he, hst⟩
    obtain ⟨s₁, l, t₁, q, hT, hq, hrq, hqX⟩ := exists_unfold hb hX hr hri
    have hs₁ : s₁ = h s' := by
      rw [hs'r]
      change s₁ = src r.obs
      rw [hrq, src_cat (tgt_step_eq hq), src_step]
    subst hs₁
    obtain ⟨t, htQ, hth, hU⟩ := hl s' hs'Q l t₁ hT
    subst hth
    have hps' : tgt p = some (src (step (P := P) s' l t)) := by rw [hpt, src_step]
    refine ⟨⟨(cat p (step s' l t), ⟨q, r.st⟩), ?_, ⟨t, htQ, ?_, hq.symm⟩, hqX, ?_, ?_, hst⟩,
      s', l, t, hU, hpt, rfl, hrq, hq⟩
    · change src (cat p (step s' l t)) = s
      rw [src_cat hps', hps]
    · change tgt (cat p (step s' l t)) = some t
      rw [tgt_cat hps', tgt_step]
    · change tgt q = none
      rwa [hrq, tgt_cat (tgt_step_eq hq)] at hri
    · change cat (M (cat p (step s' l t))) q = x.obs
      rw [M.map_cat hps', cat_assoc (by rw [M.tgt_map_some hpt, M.src_map, src_step])
        (by rw [show M (step s' l t) = step (h s') l (h t) from map_step h id s' l t]
            exact tgt_step_eq hq),
        show M (step s' l t) = step (h s') l (h t) from map_step h id s' l t, ← hrq]
      exact he
  choose adv hadv using hadv
  have hσ₀ : LiftStageS h Q X x s (unit s, x) := by
    refine ⟨src_unit s, ⟨s, hsQ, tgt_unit s, hs.symm⟩, hx, hi, ?_, rfl⟩
    change cat (M (unit s)) x.obs = x.obs
    rw [M.map_unit, obj_map, ← hs]
    exact unit_cat x.obs
  let seq : ℕ → {σ // LiftStageS h Q X x s σ} := fun n =>
    Nat.rec (motive := fun _ => {σ // LiftStageS h Q X x s σ}) ⟨_, hσ₀⟩ (fun _ σ => adv σ) n
  have hseq (n : ℕ) : seq (n + 1) = adv (seq n) := rfl
  have hstep (n : ℕ) : ∃ s' l t, (s', l, t) ∈ U ∧ tgt (seq n).1.1 = some s' ∧
      (seq (n + 1)).1.1 = cat (seq n).1.1 (step s' l t) ∧
      (seq n).1.2.obs = cat (step (h s') l (h t)) (seq (n + 1)).1.2.obs ∧
      src (seq (n + 1)).1.2.obs = h t := by
    obtain ⟨s', l, t, hU, hpt, hp, hr, ht⟩ := hadv (seq n)
    rw [← hseq] at hp hr ht
    exact ⟨s', l, t, hU, hpt, hp, hr, ht⟩
  have hfin (n : ℕ) : FinSteps (seq n).1.1 := by
    obtain ⟨s', -, hs', -⟩ := (seq n).2.2.1
    exact CompleteSteps.finSteps_of_tgt hs'
  have hmono (n m : ℕ) (hnm : n ≤ m) : Prefix (seq n).1.1 (seq m).1.1 := by
    induction m, hnm using Nat.le_induction with
    | base => exact Prefix.refl _
    | succ m _ ih =>
      obtain ⟨s', l, t, -, hpt, hp, -, -⟩ := hstep m
      rw [hp]
      exact ih.trans (prefix_cat (by rw [hpt, src_step]))
  let I : Set (P S L) := {r | FinSteps r ∧ ∃ n, Prefix r (seq n).1.1}
  have hchain : IsChain Prefix I := by
    rintro r₁ ⟨-, n, h₁⟩ r₂ ⟨-, m, h₂⟩ -
    exact LinearPrefix.prefix_total (h₁.trans (hmono n (max n m) (le_max_left _ _)))
      (h₂.trans (hmono m (max n m) (le_max_right _ _)))
  obtain ⟨w, hw⟩ := CompleteSteps.complete I ⟨_, hfin 0, 0, Prefix.refl _⟩ (fun _ hq => hq.1)
    (fun q hq r hr => ⟨finSteps_of_prefix hr hq.1, hq.2.imp fun _ hn => hr.trans hn⟩) hchain
  have hwn (n : ℕ) : Prefix (seq n).1.1 w := (hw _ (hfin n)).mpr ⟨hfin n, n, Prefix.refl _⟩
  -- The image of each stage is a prefix of `x`.
  have hxn (n : ℕ) : Prefix (M (seq n).1.1) x.obs := by
    rw [← (seq n).2.2.2.2.2.1]
    obtain ⟨s', -, hs', hs'r⟩ := (seq n).2.2.1
    exact prefix_cat (by rw [M.tgt_map_some hs', obj_map, hs'r])
  -- A finite prefix of what remains of `x` at a stage is reached by a later stage.
  have hreach : ∀ q, FinSteps q → ∀ n, Prefix q (seq n).1.2.obs →
      ∃ m, Prefix (cat (M (seq n).1.1) q) (M (seq m).1.1) := by
    intro q hq
    induction hq with
    | unit o =>
      intro n hp
      refine ⟨n, ?_⟩
      obtain ⟨s', -, hs', hs'r⟩ := (seq n).2.2.1
      have ho : src (seq n).1.2.obs = o := by rw [hp.src_eq, src_unit]
      rw [cat_unit (by rw [M.tgt_map_some hs', obj_map, hs'r, ho])]
      exact Prefix.refl _
    | @cons s₀ l₀ t₀ q hq _ ih =>
      intro n hp
      obtain ⟨s', l, t, -, hpt, hpn, hr, ht⟩ := hstep n
      rw [hr] at hp
      obtain ⟨e₁, e₂, e₃, h'⟩ := (prefix_cat_step_iff hq ht).mp hp
      have hq' : src q = h t := hq.trans e₃
      subst s₀ l₀ t₀
      obtain ⟨m, hm⟩ := ih (n + 1) h'
      refine ⟨m, ?_⟩
      rw [hpn, M.map_cat (by rw [hpt, src_step]),
        show M (step s' l t) = step (h s') l (h t) from map_step h id s' l t,
        cat_assoc (by rw [M.tgt_map_some hpt, obj_map, src_step]) (tgt_step_eq hq')] at hm
      rwa [hq']
  -- The limit maps to `x`.
  have hA : M w = x.obs := by
    refine CompleteSteps.ext fun q hq => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨q₀, hq₀, rfl⟩ := IndexedObs.prefixLift h id hp
      have hf₀ : FinSteps q₀ := by
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hq.tgt_isSome
        cases ht : tgt q₀ with
        | none =>
          rw [(M.tgt_map_none).mpr ht] at ho
          cases ho
        | some o' => exact CompleteSteps.finSteps_of_tgt ht
      obtain ⟨-, n, hn⟩ := (hw q₀ hf₀).mp hq₀
      exact (M.map_prefix hn).trans (hxn n)
    · obtain ⟨m, hm⟩ := hreach q hq 0 hp
      have h0 : cat (M (seq 0).1.1) q = q := by
        change cat (M (unit s)) q = q
        rw [M.map_unit, obj_map, ← hs, (hp.src_eq : src x.obs = src q)]
        exact unit_cat q
      rw [h0] at hm
      obtain ⟨q₀, hq₀, rfl⟩ := IndexedObs.prefixLift h id hm
      have hf₀ : FinSteps q₀ := finSteps_of_prefix hq₀ (hfin m)
      exact M.map_prefix ((hw q₀ hf₀).mpr ⟨hf₀, m, hq₀⟩)
  -- The limit is a run of `U`: what follows each stage unfolds into what follows the next.
  have hsuf (n : ℕ) : ∃ r, tgt (seq n).1.1 = some (src r) ∧ cat (seq n).1.1 r = w := by
    obtain ⟨s', -, hs', -⟩ := (seq n).2.2.1
    exact (hwn n).exists_cat hs'
  choose T' hT' using hsuf
  let Z : Cmd (Flagged.fails (P S L)) :=
    ⟨lowerClosure (range (fun n => (⟨T' n, x.st⟩ : Flagged (P S L))) ∪ Flagged.fails (P S L)),
      fun _ hz => subset_lowerClosure (Or.inr hz)⟩
  have hZ : Z ≤ stepsCmd U ⨾ Z := by
    intro y hy
    obtain ⟨z, hz | hz, hyz⟩ := mem_lowerClosure.mp hy
    · obtain ⟨n, rfl⟩ := hz
      refine (stepsCmd U ⨾ Z).carrier.lower hyz ?_
      obtain ⟨s', l, t, hU, hpt, hp, -, -⟩ := hstep n
      have hs' : tgt (seq n).1.1 = some (src (step (P := P) s' l t)) := by rw [hpt, src_step]
      have ht : tgt (step (P := P) s' l t) = some (src (T' (n + 1))) := by
        rw [← (hT' (n + 1)).1, hp, tgt_cat hs']
      have he : T' n = cat (step s' l t) (T' (n + 1)) :=
        LeftCancel.cat_left_cancel (hT' n).1 (by rw [hs', src_cat ht])
          ((hT' n).2.trans ((hT' (n + 1)).2.symm.trans (by rw [hp, cat_assoc hs' ht])))
      change (⟨T' n, x.st⟩ : Flagged (P S L)) ∈ (stepsCmd U ⨾ Z).carrier
      rw [he]
      exact mem_stepsCmd_seq_of hU (Option.some_injective _ ((tgt_step s' l t).symm.trans ht)).symm
        (subset_lowerClosure (Or.inl ⟨n + 1, rfl⟩))
    · exact mem_of_mem_bot _ (mem_lowerClosure.mpr ⟨z, hz, hyz⟩)
  have hw0 : T' 0 = w := by
    have h' := (hT' 0).2
    have hsrc : src (T' 0) = s :=
      Option.some_injective _ ((hT' 0).1.symm.trans (tgt_unit (P := P S L) s))
    change cat (unit s) (T' 0) = w at h'
    rwa [← hsrc, unit_cat] at h'
  have hwU : (⟨w, x.st⟩ : Flagged (P S L)) ∈ (RGAlgebra.iter (stepsCmd U)).carrier :=
    RGAlgebra.le_iter (hZ.trans le_sup_right) (subset_lowerClosure (Or.inl ⟨0, by
      change (⟨T' 0, x.st⟩ : Flagged (P S L)) = _
      rw [hw0]⟩))
  refine ⟨⟨w, x.st⟩, hwU, ?_, le_of_eq (Flagged.ext hA.symm rfl)⟩
  change src w = s
  rw [(hwn 0).src_eq]
  exact src_unit s

/-- A run of steps of `T` from the image of a state of `Q` lifts to a run of steps of `U` from
that state. -/
theorem exists_lift_iter (h : S → S') {Q : Set S} {T : Set (S' × L × S')}
    {U : Set (S × L × S)} (hl : StepLift h Q T U) {s : S} (hsQ : s ∈ Q) {x : Flagged (P S' L)}
    (hx : x ∈ (RGAlgebra.iter (stepsCmd T)).carrier) (hs : src x.obs = h s) :
    ∃ y ∈ (RGAlgebra.iter (stepsCmd (P := P) U)).carrier, src y.obs = s ∧
      x ≤ ⟨map h id y.obs, y.st⟩ := by
  cases ht : tgt x.obs with
  | none => exact exists_lift_iter_inf h hl hsQ hx hs ht
  | some o => exact exists_lift_iter_fin h hl (CompleteSteps.finSteps_of_tgt ht) x.st s hsQ hs hx

omit [StepObs P] [CompleteSteps P] in
/-- The junction law, for any continuation whose observations lift one at a time: runs of `c`
ending in `Q`, continued by `X`, lift as a whole when each observation of `X` that does not fail
at once lifts from any state of `Q` over its start. The lift of the continuation starts exactly
where that of `c` ends. -/
theorem push_seq_lift_le (h : S → S') (hh : Function.Surjective h) {Q : Set S}
    {X : Cmd (Flagged.fails (P S' L))} {Y : Cmd (Flagged.fails (P S L))}
    (hl : ∀ s ∈ Q, ∀ x ∈ X.carrier, x ∉ lowerClosure (Flagged.fails (P S' L)) →
      src x.obs = h s → ∃ y ∈ Y.carrier, src y.obs = s ∧ x ≤ ⟨map h id y.obs, y.st⟩)
    (c : Cmd (Flagged.fails (P S L))) :
    push (restate (P := P) h hh L) (c ⨾ test Q) ⨾ X ≤
      push (restate h hh L) (c ⨾ test Q ⨾ Y) := by
  set f := restate (P := P) h hh L
  set D := c ⨾ test Q ⨾ Y
  have hbot : ∀ z ∈ (push f (c ⨾ test Q) ⨾ ⊥).carrier, z ∈ (push f D).carrier := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_push.mp (push_restate_seq_bot h hh _ hz)
    exact mem_push.mpr ⟨w, seq_mono le_rfl bot_le hw, hzw⟩
  have hpush : ∀ z ∈ (c ⨾ test Q).carrier, z.st ≠ .done → f z ∈ (push f D).carrier :=
    fun z hz hne => mem_push.mpr ⟨z, mem_seq.mpr ⟨z, hz, ⟨unit (src z.obs), .fail⟩,
      Y.fails ⟨_, rfl⟩, (sq_of_ne_done hne _).ge⟩, le_rfl⟩
  intro x hx
  obtain ⟨a, ha, b, hb, hxab⟩ := mem_seq.mp hx
  obtain ⟨a', ha', haa'⟩ := mem_push.mp ha
  refine (push f D).carrier.lower hxab ?_
  by_cases hb0 : b ∈ lowerClosure (Flagged.fails (P S' L))
  · exact hbot _ (mem_seq.mpr ⟨a, ha, b, hb0, le_rfl⟩)
  by_cases hd : a.st = .done ∧ tgt a.obs = some (src b.obs)
  · obtain ⟨had, hab⟩ := hd
    rcases le_iff.mp haa' with e | ⟨hs, -⟩ | ⟨hs, hp⟩ | ⟨hs, -, -⟩ | ⟨e, hi⟩
    · have hd' : a'.st = .done := (congrArg Flagged.st e).symm.trans had
      have hm : Option.map h (tgt a'.obs) = some (src b.obs) := by
        have e' := hab
        rw [e] at e'
        change tgt (map h id a'.obs) = _ at e'
        rwa [(map h id).tgt_map, obj_map] at e'
      obtain ⟨s', hs', hhs'⟩ := Option.map_eq_some_iff.mp hm
      rcases tgt_mem_of_seq_test ha' hd' hs' with hQ | ⟨z, hz, hza, hzp⟩
      · obtain ⟨b', hb', hb's, hbb'⟩ := hl s' hQ b hb hb0 hhs'.symm
        have h1 : tgt a'.obs = some (src b'.obs) := by rw [hs', hb's]
        refine mem_push.mpr ⟨sq a' b', mem_seq.mpr ⟨a', ha', b', hb', le_rfl⟩, ?_⟩
        refine (sq_mono_right a hbb').trans (le_of_eq ?_)
        have ea : a = ⟨map h id a'.obs, .done⟩ := e.trans (Flagged.ext rfl hd')
        have ea' : a' = ⟨a'.obs, .done⟩ := Flagged.ext rfl hd'
        rw [ea, ea', sq_done_pos h1]
        rw [sq_done_pos (show tgt (map h id a'.obs) = some (src (map h id b'.obs)) by
          rw [(map h id).tgt_map_some h1, (map h id).src_map])]
        change (⟨cat (map h id a'.obs) (map h id b'.obs), b'.st⟩ : Flagged (P S' L)) =
          ⟨map h id (cat a'.obs b'.obs), b'.st⟩
        rw [(map h id).map_cat h1]
      · refine (push f D).carrier.lower (le_of_abort hza ?_)
          (hpush z hz (by rw [hza]; decide))
        have hza' : Prefix (map h id z.obs) a.obs := by
          rw [e]
          exact (map h id).map_prefix hzp
        exact hza'.trans (prefix_sq a b)
    · exact absurd (had.symm.trans hs) (by simp)
    · exact (push f D).carrier.lower (le_of_abort hs (hp.trans (prefix_sq a b)))
        (hpush a' ha' fun hd' => absurd (hd'.symm.trans hs) (by simp))
    · exact absurd (had.symm.trans hs) (by simp)
    · exact absurd (hab.symm.trans hi) (by simp)
  · -- The junction fails: what follows might as well fail at once.
    have e : sq a b = sq a ⟨unit (src b.obs), .fail⟩ := by
      by_cases hs : a.st = .done
      · obtain ⟨p, st⟩ := a
        change st = .done at hs
        subst hs
        have hne : tgt p ≠ some (src b.obs) := fun ht => hd ⟨rfl, ht⟩
        rw [sq_done_neg hne, sq_done_neg (by rw [src_unit]; exact hne)]
      · rw [sq_of_ne_done hs, sq_of_ne_done hs]
    rw [e]
    exact hbot _ (mem_seq.mpr ⟨a, ha, _, subset_lowerClosure ⟨_, rfl⟩, le_rfl⟩)

/-- The junction law: runs of `c` ending in `Q`, continued by steps of `T` each of which lifts
from `Q` into `Q`, lift as a whole. -/
theorem push_seq_iter_le (h : S → S') (hh : Function.Surjective h) {Q : Set S}
    {T : Set (S' × L × S')} {U : Set (S × L × S)} (hl : StepLift h Q T U)
    (c : Cmd (Flagged.fails (P S L))) :
    push (restate (P := P) h hh L) (c ⨾ test Q) ⨾ RGAlgebra.iter (stepsCmd T) ≤
      push (restate h hh L) (c ⨾ test Q ⨾ RGAlgebra.iter (stepsCmd U)) :=
  push_seq_lift_le h hh (fun _ hs _ hx _ hxs => exists_lift_iter h hl hs hx hxs) c

omit [CompleteSteps P] in
/-- The junction law for one step, which lifts from any state of `Q`. -/
theorem push_seq_step_le (h : S → S') (hh : Function.Surjective h) {Q : Set S}
    {T : Set (S' × L × S')} {U : Set (S × L × S)}
    (hl : ∀ s ∈ Q, ∀ l t', (h s, l, t') ∈ T → ∃ t, h t = t' ∧ (s, l, t) ∈ U)
    (c : Cmd (Flagged.fails (P S L))) :
    push (restate (P := P) h hh L) (c ⨾ test Q) ⨾ stepsCmd T ≤
      push (restate h hh L) (c ⨾ test Q ⨾ stepsCmd U) :=
  push_seq_lift_le h hh (fun s hs _ hx hb hxs => exists_lift_step h (hl s hs) hx hb hxs) c

end Lift

/-- Commands over observations indexed by states, along maps of states onto: pull back and push
forward. -/
noncomputable instance instStateMaps [CompleteSteps P] :
    StateMaps (fun σ => Cmd (Flagged.fails (P σ Agent))) where
  pull h hh := pullHom h id (obj_surjective hh Agent)
  push h hh := push (restate h hh Agent)
  gc h hh c d := gc_push_pull (restate h hh Agent) c d
  pull_step h hh r := pull_restate_stepCmd h hh Agent.prog r
  pull_env h hh r := pull_restate_stepCmd h hh Agent.env r
  pull_test h hh p := pull_restate_test h hh p
  pull_conj _ hh c d := Cmd.pull_conj _ (resp_restate hh) (wlift_restate hh) c d
  pull_skip h hh := pull_restate_skip h hh
  pull_par h hh c d := pull_restate_par h hh c d
  push_conj_pull _ hh c d := push_conj_pull (lifts_restate hh) c d
  chaos_le_push_within h hh R hR := chaos_le_push_within h hh R hR
  pull_id hh c := pull_restate_id hh c
  pull_comp f g hf hg hgf c := pull_restate_comp f g hf hg hgf c
  test_image_le h hh p := test_image_le_push h hh p
  push_seq_top h hh c := push_restate_seq_top h hh c
  push_seq_iter_le h hh Q g r g' r' hg hr c := by
    change push (restate h hh Agent) (c ⨾ test Q) ⨾
        RGAlgebra.iter (stepCmd Agent.prog g ⊔ stepCmd Agent.env r) ≤
      push (restate h hh Agent) (c ⨾ test Q ⨾
        RGAlgebra.iter (stepCmd Agent.prog g' ⊔ stepCmd Agent.env r'))
    rw [atom_eq, atom_eq]
    refine push_seq_iter_le h hh ?_ c
    rintro s hs l t' (⟨rfl, hst⟩ | ⟨rfl, hst⟩)
    · obtain ⟨t, htQ, rfl, ht⟩ := hg s hs t' hst
      exact ⟨t, htQ, rfl, Or.inl ⟨rfl, ht⟩⟩
    · obtain ⟨t, htQ, rfl, ht⟩ := hr s hs t' hst
      exact ⟨t, htQ, rfl, Or.inr ⟨rfl, ht⟩⟩
  push_seq_atom_le h hh Q g r g' r' hg hr c := by
    change push (restate h hh Agent) (c ⨾ test Q) ⨾
        (stepCmd Agent.prog g ⊔ stepCmd Agent.env r) ≤
      push (restate h hh Agent) (c ⨾ test Q ⨾ (stepCmd Agent.prog g' ⊔ stepCmd Agent.env r'))
    rw [atom_eq, atom_eq]
    refine push_seq_step_le h hh ?_ c
    rintro s hs l t' (⟨rfl, hst⟩ | ⟨rfl, hst⟩)
    · obtain ⟨t, rfl, ht⟩ := hg s hs t' hst
      exact ⟨t, rfl, Or.inl ⟨rfl, ht⟩⟩
    · obtain ⟨t, rfl, ht⟩ := hr s hs t' hst
      exact ⟨t, rfl, Or.inr ⟨rfl, ht⟩⟩

end Cmd

noncomputable example : StateMaps (fun σ => Cmd (Flagged.fails (Runs σ Agent))) :=
  inferInstance

end Obs
