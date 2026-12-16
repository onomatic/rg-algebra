import Obs.Tests
import RGAlgebra.Steps

/-!
# Atomic steps

Observations are built from single steps (`StepObs`). A step `step s l t` goes from `s` to `t`
with label `l`, relabelling acts on it componentwise, and every observation is a unit or a first
step followed by the rest, uniquely and not both. Nothing says the steps run out, so an
observation may be infinite. Observations of finitely many steps (`FinSteps`) are defined
inductively. Models in which every observation is the limit of its finite prefixes satisfy
`CompleteSteps`.

This is the step layer of `Obs`. Below it, observations need only concatenate, with linear
prefixes, left cancellation and relabelling: commands, `⨾`, `⋒` and `∥`, pushing and pulling
along maps, and subsystems and their images (`Obs.Subsystem`) are all defined there. With
`StepObs` and `CompleteSteps` together, observations are described as runs (`Obs.Run`) are: a
start state and a finite or infinite sequence of labelled steps. What the step layer adds is the step commands, atoms and iteration, which the rely-guarantee algebra's
steps (`RGAlgebra.SyncSteps`) need.

The step command for a label (`Cmd.stepCmd`) takes one terminated step with that label, between
states related by `r`, and the program step `π r` is the one labelled by the program. A test
before a step restricts where it starts, and a test after it that it already establishes
changes nothing, so commands have atomic steps in the sense of `RGAlgebra.Steps`
(`Cmd.instSteps`). Runs are an instance (`Run.instStepObs`).

## Main results

* `Cmd.mem_stepCmd` : what a step command contains.
* `Cmd.instSteps` : commands have atomic program steps.
* `Run.instStepObs` : runs are built from single steps.
-/

namespace Obs

open Set SeqObs Flagged IndexedObs

/-- Observations built from single steps: every observation is a unit, or a first step and the
rest, uniquely and not both. Nothing says the steps run out: an observation may go on forever. -/
class StepObs (P : Type → Type → Type*) [∀ S L, SeqObs S (P S L)] [IndexedObs P] where
  /-- A single step from `s` to `t`, labelled `l`. -/
  step {S L : Type} : S → L → S → P S L
  src_step {S L : Type} (s : S) (l : L) (t : S) : src (step s l t) = s
  tgt_step {S L : Type} (s : S) (l : L) (t : S) : tgt (step s l t) = t
  map_step {S S' L L' : Type} (h : S → S') (g : L → L') (s : S) (l : L) (t : S) :
    map h g (step s l t) = step (h s) (g l) (h t)
  cases {S L : Type} (p : P S L) :
    p = unit (src p) ∨ ∃ l t q, src q = t ∧ p = cat (step (src p) l t) q
  cat_step_inj {S L : Type} {s s' : S} {l l' : L} {t t' : S} {q q' : P S L} :
    src q = t → src q' = t' → cat (step s l t) q = cat (step s' l' t') q' →
      s = s' ∧ l = l' ∧ t = t' ∧ q = q'
  /-- A step in front is never a unit. -/
  cat_step_ne_unit {S L : Type} {s : S} {l : L} {t : S} {q : P S L} :
    src q = t → ∀ o, cat (step s l t) q ≠ unit o

section FinSteps

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]

open StepObs

/-- An observation of finitely many steps: a unit, or a step in front of one. Induction on it is
induction on the number of steps, with no length in sight. -/
inductive FinSteps {S L : Type} : P S L → Prop
  | unit (o : S) : FinSteps (SeqObs.unit o)
  | cons {s : S} {l : L} {t : S} {q : P S L} : src q = t → FinSteps q →
      FinSteps (cat (step s l t) q)

/-- Finitely many steps end somewhere. -/
theorem FinSteps.tgt_isSome {S L : Type} {p : P S L} (h : FinSteps p) : (tgt p).isSome := by
  induction h with
  | unit o => rw [tgt_unit]; rfl
  | cons hq _ ih => rwa [tgt_cat ((tgt_step _ _ _).trans (congrArg some hq.symm))]

/-- What follows a first step has one step fewer. -/
theorem FinSteps.of_cat_step {S L : Type} {s : S} {l : L} {t : S} {q : P S L} (hq : src q = t)
    (h : FinSteps (cat (step s l t) q)) : FinSteps q := by
  generalize hp : cat (step s l t) q = p at h
  cases h with
  | unit o => exact absurd hp (cat_step_ne_unit hq o)
  | cons hq' h' =>
    obtain ⟨-, -, -, rfl⟩ := cat_step_inj hq' hq hp.symm
    exact h'

end FinSteps

/-- Observations are the completion of the finite ones by ω-chains. A run with a target has
finitely many steps (no transfinite runs), an observation is determined by its finite prefixes,
and every chain of finite observations, closed under prefixes, is the finite prefixes of an
observation. So an infinite observation is an ω-chain of finite ones, and positions come from
the chain of its finite prefixes rather than from a representation. -/
class CompleteSteps (P : Type → Type → Type*) [∀ S L, SeqObs S (P S L)] [IndexedObs P]
    [StepObs P] : Prop where
  finSteps_of_tgt {S L : Type} {p : P S L} {o : S} : tgt p = some o → FinSteps p
  ext {S L : Type} {p p' : P S L} : (∀ q, FinSteps q → (Prefix q p ↔ Prefix q p')) → p = p'
  complete {S L : Type} (I : Set (P S L)) : I.Nonempty → (∀ q ∈ I, FinSteps q) →
    (∀ q ∈ I, ∀ r, Prefix r q → r ∈ I) → IsChain Prefix I →
      ∃ p, ∀ q, FinSteps q → (Prefix q p ↔ q ∈ I)

namespace Cmd

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  {S L : Type}

open StepObs

/-- One terminated step labelled `l`, between states related by `r`. -/
def stepCmd (l : L) (r : Set (S × S)) : Cmd (Flagged.fails (P S L)) :=
  ⟨lowerClosure ((fun x : S × S => (⟨step x.1 l x.2, .done⟩ : Flagged (P S L))) '' r ∪
    Flagged.fails (P S L)), fun _ hz => subset_lowerClosure (Or.inr hz)⟩

theorem mem_stepCmd {l : L} {r : Set (S × S)} {x : Flagged (P S L)} :
    x ∈ (stepCmd l r).carrier ↔ x ∈ lowerClosure (Flagged.fails (P S L)) ∨
      ∃ s t, (s, t) ∈ r ∧ x ≤ ⟨step s l t, .done⟩ := by
  constructor
  · intro hx
    obtain ⟨y, hy | hy, hxy⟩ := mem_lowerClosure.mp hx
    · obtain ⟨⟨s, t⟩, hst, rfl⟩ := hy
      exact Or.inr ⟨s, t, hst, hxy⟩
    · exact Or.inl (mem_lowerClosure.mpr ⟨y, hy, hxy⟩)
  · rintro (hx | ⟨s, t, hst, hx⟩)
    · exact (lowerClosure_mono subset_union_right : _ ≤ _) hx
    · exact mem_lowerClosure.mpr ⟨_, Or.inl ⟨(s, t), hst, rfl⟩, hx⟩

theorem src_of_le_step {x : Flagged (P S L)} {s : S} {l : L} {t : S}
    (h : x ≤ ⟨step s l t, .done⟩) : src x.obs = s :=
  (src_eq_of_le h).trans (src_step s l t)

/-- Below a terminated step, a terminated observation is the step. -/
theorem eq_of_le_done {O P' : Type*} [SeqObs O P'] {x y : Flagged P'} (hy : y.st = .done)
    (h : x ≤ y) (hx : x.st = .done) : x = y := by
  rcases le_iff.mp h with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  · exact absurd (hx.symm.trans e) (by simp)
  · exact absurd (hy.symm.trans e) (by simp)
  · exact absurd (hx.symm.trans e) (by simp)
  · exact Flagged.ext e (hx.trans hy.symm)

theorem stepCmd_sSup (l : L) (R : Set (Set (S × S))) :
    stepCmd (P := P) l (sSup R) = ⨆ r ∈ R, stepCmd l r :=
  Cmd.ext <| SetLike.ext fun x => by
    rw [mem_biSup, mem_stepCmd]
    simp only [Set.sSup_eq_sUnion, Set.mem_sUnion]
    constructor
    · rintro (h | ⟨s, t, ⟨r, hr, hst⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, mem_stepCmd.mpr (Or.inr ⟨s, t, hst, hx⟩)⟩
    · rintro (h | ⟨r, hr, hx⟩)
      · exact Or.inl h
      · rcases mem_stepCmd.mp hx with h | ⟨s, t, hst, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨s, t, ⟨r, hr, hst⟩, hx⟩

/-- A test before a step restricts where it starts. -/
theorem test_seq_stepCmd (l : L) (p : Set S) (r : Set (S × S)) :
    test p ⨾ stepCmd (P := P) l r = stepCmd l {x | x ∈ r ∧ x.1 ∈ p} :=
  Cmd.ext <| SetLike.ext fun x => by
    rw [mem_test_seq, mem_stepCmd, mem_stepCmd]
    constructor
    · rintro (h | ⟨h | ⟨s, t, hst, hx⟩, hp⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr ⟨s, t, ⟨hst, src_of_le_step hx ▸ hp⟩, hx⟩
    · rintro (h | ⟨s, t, ⟨hst, hp⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr ⟨s, t, hst, hx⟩, (src_of_le_step hx).symm ▸ hp⟩

/-- A test after a step that it establishes changes nothing. -/
theorem stepCmd_seq_test (l : L) (r : Set (S × S)) (q : Set S) :
    stepCmd (P := P) l {x | x ∈ r ∧ x.2 ∈ q} ⨾ test q = stepCmd l {x | x ∈ r ∧ x.2 ∈ q} := by
  refine le_antisymm ?_ fun x hx => ?_
  · exact (RGAlgebra.seq_mono_right _ (RGAlgebra.test_le_nil q)).trans
      (RGAlgebra.SeqAlgebra.seq_nil _).le
  by_cases hd : x.st = .done
  · rcases mem_stepCmd.mp hx with h | ⟨s, t, hst, hxs⟩
    · exact mem_of_mem_bot _ h
    have he := eq_of_le_done rfl hxs hd
    have ht : tgt x.obs = some t := by rw [he]; exact tgt_step s _ t
    have hxt : sq x ⟨unit t, .done⟩ = x := by
      obtain ⟨p, st⟩ := x
      change st = .done at hd
      subst hd
      rw [sq_done_pos (by rw [src_unit]; exact ht), cat_unit ht]
    refine mem_seq.mpr ⟨x, hx, ⟨unit t, .done⟩, ?_, hxt.ge⟩
    exact mem_test.mpr (Or.inr ⟨by rw [src_unit]; exact hst.2, by rw [src_unit]⟩)
  · exact mem_seq.mpr ⟨x, hx, ⟨unit (src x.obs), .fail⟩, (test q).fails ⟨_, rfl⟩,
      (sq_of_ne_done hd _).ge⟩

/-- Commands have atomic program steps. -/
noncomputable instance instSteps : RGAlgebra.Steps (Cmd (Flagged.fails (P S Agent))) S where
  step := stepCmd .prog
  step_sSup := stepCmd_sSup Agent.prog
  test_step := test_seq_stepCmd Agent.prog
  step_test := stepCmd_seq_test Agent.prog

end Cmd

/-! ### Runs -/

namespace Run

/-- Runs are built from single steps. -/
instance instStepObs : StepObs Runs where
  step s l t := ⟨s, .fin [(l, t)]⟩
  src_step _ _ _ := rfl
  tgt_step _ _ _ := rfl
  map_step _ _ _ _ _ := rfl
  cases p := by
    obtain ⟨s, (_ | ⟨⟨l, t⟩, xs⟩) | w⟩ := p
    · exact Or.inl rfl
    · exact Or.inr ⟨l, t, ⟨t, .fin xs⟩, rfl, rfl⟩
    · refine Or.inr ⟨w.head.1, w.head.2, ⟨w.head.2, .inf w.tail⟩, rfl, ?_⟩
      exact Run.ext rfl (congrArg Tail.inf (Stream'.append_stream_head_tail w).symm)
  cat_step_inj {S L s s' l l' t t' q q'} hq hq' h := by
    have hi := congrArg Run.init h
    have ht := congrArg Run.tail h
    obtain ⟨u, ys | w⟩ := q <;> obtain ⟨u', ys' | w'⟩ := q'
    · obtain ⟨hlt, hys⟩ := List.cons.inj (Tail.fin.inj ht)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlt
      exact ⟨hi, rfl, rfl, Run.ext (hq.trans hq'.symm) (congrArg Tail.fin hys)⟩
    · cases ht
    · cases ht
    · obtain ⟨hlt, hw⟩ := Stream'.cons_injective2 (Tail.inf.inj ht)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlt
      exact ⟨hi, rfl, rfl, Run.ext (hq.trans hq'.symm) (congrArg Tail.inf hw)⟩
  cat_step_ne_unit {S L s l t q} _ o h := by
    have ht := congrArg Run.tail h
    obtain ⟨u, ys | w⟩ := q
    · exact List.cons_ne_nil _ _ (Tail.fin.inj ht)
    · cases ht

/-- Finitely many steps are finitely many steps. -/
theorem finSteps_fin {S L : Type} (s : S) (xs : List (L × S)) :
    FinSteps (P := Runs) (⟨s, .fin xs⟩ : Runs S L) := by
  induction xs generalizing s with
  | nil => exact FinSteps.unit s
  | cons x xs ih =>
    exact FinSteps.cons (P := Runs) (s := s) (l := x.1) (t := x.2)
      (q := (⟨x.2, .fin xs⟩ : Runs S L)) rfl (ih x.2)

theorem not_finSteps_inf {S L : Type} (s : S) (w : Stream' (L × S)) :
    ¬FinSteps (P := Runs) (⟨s, .inf w⟩ : Runs S L) := fun h => by
  have := h.tgt_isSome
  rw [tgt_inf] at this
  exact absurd this (by simp)

/-- Runs are the completion of the finite ones by ω-chains: an infinite run is the limit of its
finite prefixes. -/
instance instCompleteSteps : CompleteSteps Runs where
  finSteps_of_tgt {S L p o} h := by
    obtain ⟨s, xs | w⟩ := p
    · exact finSteps_fin s xs
    · cases h
  ext {S L p p'} h := by
    have hu := (h _ (FinSteps.unit (P := Runs) (L := L) p.init)).mp (unit_prefix p)
    have hi : p.init = p'.init := (prefix_iff.mp hu).1
    obtain ⟨s, xs | w⟩ := p <;> obtain ⟨s', ys | w'⟩ := p'
    · have h1 := (prefix_iff.mp ((h _ (finSteps_fin s xs)).mp (Prefix.refl _))).2
      have h2 := (prefix_iff.mp ((h _ (finSteps_fin s' ys)).mpr (Prefix.refl _))).2
      exact Run.ext hi (congrArg Tail.fin (h1.eq_of_length (h1.length_le.antisymm h2.length_le)))
    · exfalso
      have hq : Prefix (⟨s', .fin (w'.take (xs.length + 1))⟩ : Runs S L) ⟨s, .fin xs⟩ :=
        (h _ (finSteps_fin _ _)).mpr
          (prefix_iff.mpr ⟨rfl, ⟨_, (Stream'.append_take_drop _ _).symm⟩⟩)
      have := (prefix_iff.mp hq).2.length_le
      rw [Stream'.length_take] at this
      omega
    · exfalso
      have hq : Prefix (⟨s, .fin (w.take (ys.length + 1))⟩ : Runs S L) ⟨s', .fin ys⟩ :=
        (h _ (finSteps_fin _ _)).mp (prefix_iff.mpr ⟨rfl, ⟨_, (Stream'.append_take_drop _ _).symm⟩⟩)
      have := (prefix_iff.mp hq).2.length_le
      rw [Stream'.length_take] at this
      omega
    · refine Run.ext hi (congrArg Tail.inf (Stream'.take_theorem _ _ fun n => ?_))
      have hq : Prefix (⟨s, .fin (w.take n)⟩ : Runs S L) ⟨s', .inf w'⟩ :=
        (h _ (finSteps_fin _ _)).mp (prefix_iff.mpr ⟨rfl, ⟨_, (Stream'.append_take_drop _ _).symm⟩⟩)
      obtain ⟨r, hr⟩ := (prefix_iff.mp hq).2
      have := Tail.take_of_eq_append hr
      rw [Stream'.length_take] at this
      exact this.symm
  complete {S L} I hne hfin hlow hchain := by
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨ι, hι⟩ : ∃ ι, p₀.init = ι := ⟨_, rfl⟩
    -- Every member is finite and starts where `p₀` does.
    have hJ : ∀ p ∈ I, ∃ xs, p = (⟨ι, .fin xs⟩ : Runs S L) := fun p hp => by
      have hpi : p.init = ι := by
        rw [← hι]
        rcases eq_or_ne p p₀ with rfl | hne'
        · rfl
        · rcases hchain hp hp₀ hne' with h | h
          · exact (prefix_iff.mp h).1
          · exact (prefix_iff.mp h).1.symm
      obtain ⟨s, xs | w⟩ := p
      · exact ⟨xs, Run.ext hpi rfl⟩
      · exact absurd (hfin _ hp) (not_finSteps_inf s w)
    -- So members are lists of steps from `ι`, linearly ordered and closed under prefixes.
    let J : Set (List (L × S)) := {xs | (⟨ι, .fin xs⟩ : Runs S L) ∈ I}
    have hJchain : ∀ xs ∈ J, ∀ ys ∈ J, xs <+: ys ∨ ys <+: xs := fun xs hx ys hy => by
      rcases eq_or_ne xs ys with rfl | hne'
      · exact Or.inl (List.prefix_refl _)
      · rcases hchain hx hy (fun e => hne' (Tail.fin.inj (congrArg Run.tail e))) with h | h
        · exact Or.inl (prefix_iff.mp h).2
        · exact Or.inr (prefix_iff.mp h).2
    obtain ⟨xs₀, hx₀⟩ := hJ p₀ hp₀
    have hxs₀ : xs₀ ∈ J := show (⟨ι, .fin xs₀⟩ : Runs S L) ∈ I from hx₀ ▸ hp₀
    by_cases hmax : ∃ xs ∈ J, ∀ ys ∈ J, ys <+: xs
    · -- A longest member: it is the limit.
      obtain ⟨xs, hx, hmax⟩ := hmax
      refine ⟨⟨ι, .fin xs⟩, fun q hq => ⟨fun h => hlow _ hx _ h, fun h => ?_⟩⟩
      obtain ⟨ys, rfl⟩ := hJ q h
      exact prefix_iff.mpr ⟨rfl, hmax ys h⟩
    · -- No longest member: the limit is infinite.
      push Not at hmax
      have hlonger : ∀ xs ∈ J, ∃ ys ∈ J, xs.length < ys.length := fun xs hx => by
        obtain ⟨ys, hy, hny⟩ := hmax xs hx
        have hxy := (hJchain xs hx ys hy).resolve_right hny
        refine ⟨ys, hy, lt_of_le_of_ne hxy.length_le fun e => hny ?_⟩
        rw [hxy.eq_of_length e]
      have hlong : ∀ n, ∃ xs ∈ J, n < xs.length := by
        intro n
        induction n with
        | zero =>
          obtain ⟨ys, hy, h⟩ := hlonger xs₀ hxs₀
          exact ⟨ys, hy, Nat.lt_of_le_of_lt (Nat.zero_le _) h⟩
        | succ n ih =>
          obtain ⟨xs, hx, hn⟩ := ih
          obtain ⟨ys, hy, h⟩ := hlonger xs hx
          exact ⟨ys, hy, Nat.lt_of_le_of_lt hn h⟩
      choose lst hlst hlen using hlong
      let w : Stream' (L × S) := fun n => (lst n)[n]'(hlen n)
      have hagree : ∀ xs ∈ J, ∀ ys ∈ J, ∀ i (hx : i < xs.length) (hy : i < ys.length),
          xs[i] = ys[i] := fun xs hx ys hy i hix hiy =>
        (hJchain xs hx ys hy).elim (fun h => h.getElem hix) fun h => (h.getElem hiy).symm
      -- Every member is the first steps of the limit.
      have htake : ∀ xs ∈ J, w.take xs.length = xs := fun xs hx =>
        List.ext_getElem (Stream'.length_take _ _) fun i _ h2 => by
          rw [Stream'.take_get]
          exact hagree _ (hlst i) _ hx i (hlen i) h2
      refine ⟨⟨ι, .inf w⟩, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
      · obtain ⟨s, ys | v⟩ := q
        · obtain ⟨hi, r, hr⟩ := prefix_iff.mp h
          have hys := Tail.take_of_eq_append hr
          refine hlow _ (hlst ys.length) _ (prefix_iff.mpr ⟨hi, ?_⟩)
          change ys <+: lst ys.length
          have e : (lst ys.length).take ys.length = ys := by
            rw [← htake _ (hlst ys.length), Stream'.take_take, min_eq_right (hlen _).le, hys]
          exact List.prefix_iff_eq_take.mpr e.symm
        · exact absurd hq (not_finSteps_inf s v)
      · obtain ⟨xs, rfl⟩ := hJ q h
        refine prefix_iff.mpr ⟨rfl, ⟨w.drop xs.length, ?_⟩⟩
        have := Stream'.append_take_drop xs.length w
        rw [htake xs h] at this
        exact this.symm

end Run

end Obs
