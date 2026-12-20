import Obs.PullHom
import Obs.RGA
import RGAlgebra.Presheaf.LabelSteps
import Obs.ParSpan

/-!
# Commands over runs, over label types

For a fixed state type, commands over observations labelled by any label type form a family
over label types with maps of labels (`RGAlgebra.Labelled`), so parallel composition is the span
over thread labels there (`RGAlgebra.Labelled.par`). Each law of `Labelled` is one the model
already has:

* pulling back along a map of labels is a map of command algebras (`IndexedObs.pullHom`);
* pushing forward commutes with `⨾`, since relabelling does not move states (`Cmd.push_seq`);
* along maps onto, pulling back commutes with `⋒` (`Indexed.wlift_rel`), Frobenius holds
  (`Indexed.lifts_rel`), and so does Beck–Chevalley for weak pullbacks
  (`Indexed.beckChevalley_rel`).

## Main results

* `Cmd.instConjAlgebra` : commands over observations with linear prefixes have weak conjunction.
* `Cmd.instLabelled` : commands over observations indexed by labels form a `Labelled` family.
-/

namespace Obs

open Set

namespace Cmd

/-- Commands over observations with linear prefixes form a sequential algebra with weak
conjunction. -/
noncomputable instance instConjAlgebra {O Q : Type*} [SeqObs O Q] [LinearPrefix Q] :
    RGAlgebra.ConjAlgebra (Cmd (Flagged.fails Q)) where
  toSeqAlgebra := instSeqAlgebra
  conj := conj
  chaos := chaos
  abort_seq := top_seq
  conj_assoc := conj_assoc
  conj_comm := conj_comm
  conj_idem := conj_idem
  chaos_conj := chaos_conj
  conj_sSup c S hS := by rw [conj_sSup c hS, sSup_image]
  conj_abort := conj_top
  seq_conj_exchange := seq_conj_exchange

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] (S : Type)

/-- Commands over observations indexed by labels, at a fixed state type, form a family over
label types with maps of labels. -/
noncomputable instance instLabelled :
    RGAlgebra.Labelled (fun L => Cmd (Flagged.fails (P S L))) where
  pull g := IndexedObs.pullHom id g (Indexed.obj_surjective (P := P S) g)
  push g := push (Indexed.rel (P := P S) g)
  gc g c d := gc_push_pull (Indexed.rel (P := P S) g) c d
  pull_id c :=
    (pull_congr (g := Relabel.id _) (Indexed.rel_id (P := P S)) c).trans (pull_id c)
  pull_comp f g c :=
    (pull_congr (f := Indexed.rel (P := P S) (g ∘ f))
      (g := (Indexed.rel (P := P S) g).comp (Indexed.rel f))
      (fun x =>
        (Indexed.rel_rel (P := P S) (f := g) (g := f) (k := g ∘ f) (fun _ => rfl) x).symm)
      c).trans (pull_comp _ _ c)
  push_seq g c d :=
    push_seq (Indexed.obj_surjective (P := P S) g) (Indexed.obj_injective g) c d
  pull_conj g hg c d :=
    pull_conj _ (Indexed.resp_rel (P := P S) g) (Indexed.wlift_rel (P := P S) hg) c d
  push_conj_pull _ hg c d := push_conj_pull (Indexed.lifts_rel (P := P S) hg) c d
  pull_push hsq hpb hf' c :=
    pull_push (Indexed.rel_rel_eq (P := P S) hsq)
      (Indexed.beckChevalley_rel (P := P S) hpb hf') c

end Cmd

/-! ### Steps over label types -/

namespace Cmd

section Steps

open StepObs Flagged SeqObs IndexedObs

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  [CompleteSteps P] {S L : Type}

/-- The steps labelled `l` in `ρ l`. -/
def stepsOf (ρ : L → Set (S × S)) : Set (S × L × S) := {e | (e.1, e.2.2) ∈ ρ e.2.1}

omit [CompleteSteps P] in
theorem mem_stepsCmd {T : Set (S × L × S)} {x : Flagged (P S L)} :
    x ∈ (stepsCmd (P := P) T).carrier ↔ x ∈ lowerClosure (Flagged.fails (P S L)) ∨
      ∃ s l t, (s, l, t) ∈ T ∧ x ≤ ⟨step s l t, .done⟩ := by
  constructor
  · intro hx
    obtain ⟨y, hy | hy, hxy⟩ := mem_lowerClosure.mp hx
    · obtain ⟨⟨s, l, t⟩, hT, rfl⟩ := hy
      exact Or.inr ⟨s, l, t, hT, hxy⟩
    · exact Or.inl (mem_lowerClosure.mpr ⟨y, hy, hxy⟩)
  · rintro (hx | ⟨s, l, t, hT, hx⟩)
    · exact (lowerClosure_mono subset_union_right : _ ≤ _) hx
    · exact mem_lowerClosure.mpr ⟨_, Or.inl ⟨(s, l, t), hT, rfl⟩, hx⟩

omit [CompleteSteps P] in
theorem stepsCmd_iUnion {ι : Type} (T : ι → Set (S × L × S)) :
    stepsCmd (P := P) (⋃ i, T i) = ⨆ i, stepsCmd (T i) := by
  refine Cmd.ext (SetLike.ext fun x => ?_)
  rw [mem_stepsCmd, mem_iSup]
  simp only [Set.mem_iUnion, mem_stepsCmd]
  constructor
  · rintro (h | ⟨s, l, t, ⟨i, hT⟩, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, Or.inr ⟨s, l, t, hT, hx⟩⟩
  · rintro (h | ⟨i, h | ⟨s, l, t, hT, hx⟩⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr ⟨s, l, t, ⟨i, hT⟩, hx⟩

omit [CompleteSteps P] in
/-- A test before a step restricts where it starts. -/
theorem test_seq_stepsCmd (p : Set S) (T : Set (S × L × S)) :
    test p ⨾ stepsCmd (P := P) T = stepsCmd {e | e ∈ T ∧ e.1 ∈ p} :=
  Cmd.ext <| SetLike.ext fun x => by
    rw [mem_test_seq, mem_stepsCmd, mem_stepsCmd]
    constructor
    · rintro (h | ⟨h | ⟨s, l, t, hst, hx⟩, hp⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr ⟨s, l, t, ⟨hst, src_of_le_step hx ▸ hp⟩, hx⟩
    · rintro (h | ⟨s, l, t, ⟨hst, hp⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr ⟨s, l, t, hst, hx⟩, (src_of_le_step hx).symm ▸ hp⟩

omit [CompleteSteps P] in
/-- A test after a step that it establishes changes nothing. -/
theorem stepsCmd_seq_test (T : Set (S × L × S)) (q : Set S) :
    stepsCmd (P := P) {e | e ∈ T ∧ e.2.2 ∈ q} ⨾ test q = stepsCmd {e | e ∈ T ∧ e.2.2 ∈ q} := by
  refine le_antisymm ?_ fun x hx => ?_
  · exact (RGAlgebra.seq_mono_right _ (RGAlgebra.test_le_nil q)).trans
      (RGAlgebra.SeqAlgebra.seq_nil _).le
  by_cases hd : x.st = .done
  · rcases mem_stepsCmd.mp hx with h | ⟨s, l, t, hst, hxs⟩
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

omit [StepObs P] [CompleteSteps P] in
/-- Relabelling leaves a test alone. -/
theorem pull_rel_test {L' : Type} (g : L → L') (p : Set S) :
    pull (Indexed.rel (P := P S) g) (test p) = test p := by
  refine Cmd.ext (SetLike.ext fun x => ?_)
  change Indexed.rel g x ∈ (test p).carrier ↔ x ∈ (test p).carrier
  rw [mem_test, mem_test, src_rel]
  constructor
  · rintro (h | ⟨hp, h⟩)
    · exact Or.inl (mem_bot_of_rel g h)
    · refine Or.inr ⟨hp, ?_⟩
      have hu : x.obs = unit (src x.obs) := by
        rcases le_iff.mp h with e | ⟨-, hpre⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
        · exact unit_of_map (congrArg Flagged.obs e)
        · exact unit_of_map (IndexedObs.prefix_unit hpre)
        · cases e
        · cases e
        · exact unit_of_map e
      have hst : x.st = .done ∨ x.st = .fail := by
        rcases le_iff.mp h with e | ⟨hf, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
        · exact Or.inl (congrArg Flagged.st e)
        · exact Or.inr hf
        · cases e
        · cases e
        · rw [e, tgt_unit] at hi
          cases hi
      rw [show x = ⟨unit (src x.obs), x.st⟩ from Flagged.ext hu rfl]
      rcases hst with h' | h'
      · rw [h']
        exact le_of_eq (by rw [src_unit])
      · rw [h']
        exact le_of_fail rfl (by rw [src_unit]; exact Prefix.refl _)
  · rintro (h | ⟨hp, h⟩)
    · exact Or.inl (rel_mem_bot g h)
    · refine Or.inr ⟨hp, ?_⟩
      have := (Indexed.rel (P := P S) g).monotone h
      rwa [rel_unit] at this

omit [StepObs P] [CompleteSteps P] in
theorem push_rel_test {L' : Type} (g : L → L') (p : Set S) :
    push (Indexed.rel (P := P S) g) (test p) = test p := by
  refine le_antisymm ((gc_push_pull _).l_le (pull_rel_test g p).ge) fun x hx => ?_
  rcases mem_test.mp hx with h | ⟨hp, h⟩
  · exact mem_of_mem_bot _ h
  · refine mem_push.mpr ⟨⟨unit (src x.obs), .done⟩, mem_test.mpr (Or.inr ⟨?_, ?_⟩), ?_⟩
    · rw [src_unit]; exact hp
    · rw [src_unit]
    · rw [rel_unit]; exact h

/-- Any number of relabelled steps is the relabelling of any number of steps. -/
theorem iter_push_stepsCmd_le {L' : Type} (g : L → L') (U : Set (S × L × S)) :
    RGAlgebra.iter (push (Indexed.rel (P := P S) g) (stepsCmd U)) ≤
      push (Indexed.rel (P := P S) g) (RGAlgebra.iter (stepsCmd U)) := by
  rw [push_stepsCmd]
  refine le_push_of_guarded g (fun x hx => tgt_ne_none_of_mem_nil hx) (RGAlgebra.iter_unfold _).le
    ?_ (le_sup_right.trans (RGAlgebra.iter_unfold _).ge)
    (fun Z hZ => RGAlgebra.le_iter (hZ.trans le_sup_right))
  rw [← push_rel_nil (P := P) g]
  exact (gc_push_pull _).monotone_l (RGAlgebra.nil_le_iter _)

omit [StepObs P] [CompleteSteps P] in
theorem rel_tgt_none {L' : Type} (g : L → L') (w : Flagged (P S L)) :
    tgt (Indexed.rel (P := P S) g w).obs = none ↔ tgt w.obs = none :=
  Cmd.tgt_map_none (P := P S) g

omit [StepObs P] [CompleteSteps P] in
/-- Below a relabelled observation that does not abort is a relabelled observation. -/
theorem exists_rel_of_le {L' : Type} (g : L → L') {x : Flagged (P S L')} {w : Flagged (P S L)}
    (hw : w ∈ (chaos : Cmd (Flagged.fails (P S L))).carrier)
    (h : x ≤ Indexed.rel (P := P S) g w) : ∃ x', Indexed.rel (P := P S) g x' = x := by
  have hinf : w.st = .abort → tgt (Indexed.rel (P := P S) g w).obs = none := fun ha =>
    (rel_tgt_none g w).mpr (hw.resolve_left (not_not.mpr ha))
  have hpre (hp : Prefix x.obs (Indexed.rel (P := P S) g w).obs) :
      ∃ x', Indexed.rel (P := P S) g x' = x := by
    obtain ⟨q, -, hq⟩ := IndexedObs.prefixLift (P := P) id g hp
    exact ⟨⟨q, x.st⟩, Flagged.ext hq rfl⟩
  rcases le_iff.mp h with e | ⟨-, hp⟩ | ⟨ha, hp⟩ | ⟨-, ha, r, h₁, h₂⟩ | ⟨e, -⟩
  · exact ⟨w, e.symm⟩
  · exact hpre hp
  · exact ⟨⟨w.obs, x.st⟩, Flagged.ext (hp.eq_of_tgt_none (hinf ha)) rfl⟩
  · exact hpre (h₂.eq_of_tgt_none (hinf ha) ▸ h₁)
  · exact ⟨⟨w.obs, x.st⟩, Flagged.ext e.symm rfl⟩

omit [StepObs P] [CompleteSteps P] in
/-- An abort below a relabelled observation that does not abort is infinite. -/
theorem tgt_none_of_abort_le {L' : Type} (g : L → L') {p : P S L'} {w : Flagged (P S L)}
    (hw : w ∈ (chaos : Cmd (Flagged.fails (P S L))).carrier)
    (h : (⟨p, .abort⟩ : Flagged (P S L')) ≤ Indexed.rel (P := P S) g w) : tgt p = none := by
  have hinf : w.st = .abort → tgt (Indexed.rel (P := P S) g w).obs = none := fun ha =>
    (rel_tgt_none g w).mpr (hw.resolve_left (not_not.mpr ha))
  rcases le_iff.mp h with e | ⟨hf, -⟩ | ⟨ha, hp⟩ | ⟨hf, -⟩ | ⟨e, hi⟩
  · have ha : w.st = .abort := (congrArg Flagged.st e).symm
    have := hinf ha
    rwa [← e] at this
  · cases hf
  · have := hinf ha
    rwa [hp.eq_of_tgt_none this] at this
  · cases hf
  · exact hi

omit [StepObs P] [CompleteSteps P] in
/-- **Pushing forward along an embedding of labels with a retraction** is pulling back along
the retraction, among the relabelled observations that do not abort. -/
theorem push_rel_embed {L' : Type} (g : L → L') (r : L' → L) (hr : ∀ l, r (g l) = l)
    (c : Cmd (Flagged.fails (P S L))) :
    push (Indexed.rel (P := P S) g) c =
      pull (Indexed.rel (P := P S) r) c ⋒ push (Indexed.rel (P := P S) g) chaos := by
  have hrg (a : Flagged (P S L)) :
      Indexed.rel (P := P S) r (Indexed.rel (P := P S) g a) = a :=
    (Indexed.rel_rel (k := id) hr a).trans (Indexed.rel_id a)
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨a, ha, hxa⟩ := mem_push.mp hx
    refine (pull (Indexed.rel (P := P S) r) c ⋒ push (Indexed.rel (P := P S) g) chaos).carrier.lower
      hxa ?_
    have hA : Indexed.rel (P := P S) g a ∈ (pull (Indexed.rel (P := P S) r) c).carrier :=
      show Indexed.rel r (Indexed.rel g a) ∈ c.carrier by rw [hrg]; exact ha
    by_cases hw : a ∈ (chaos : Cmd (Flagged.fails (P S L))).carrier
    · exact mem_conj.mpr (Or.inl ⟨hA, mem_push.mpr ⟨a, hw, le_rfl⟩⟩)
    · have hab : a.st = .abort := by
        by_contra hne
        exact hw (Or.inl hne)
      have he : Indexed.rel (P := P S) g a = ⟨(Indexed.rel (P := P S) g a).obs, .abort⟩ :=
        Flagged.ext rfl hab
      refine mem_conj.mpr (Or.inr ⟨(Indexed.rel (P := P S) g a).obs, Or.inl ⟨he ▸ hA, ?_⟩,
        le_of_eq he⟩)
      exact mem_push.mpr ⟨⟨a.obs, .fail⟩, Or.inl (fun h => by cases h), le_rfl⟩
  · rcases mem_conj.mp hx with ⟨h₁, h₂⟩ | ⟨p, hk, hxp⟩
    · obtain ⟨w, hw, hxw⟩ := mem_push.mp h₂
      obtain ⟨x', rfl⟩ := exists_rel_of_le g hw hxw
      exact mem_push.mpr ⟨x', by
        have : Indexed.rel r (Indexed.rel g x') ∈ c.carrier := h₁
        rwa [hrg] at this, le_rfl⟩
    · rcases hk with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · obtain ⟨w, hw, hpw⟩ := mem_push.mp hB
        obtain ⟨x', hx'⟩ := exists_rel_of_le g hw hpw
        have hp : (⟨p, .abort⟩ : Flagged (P S L')) = Indexed.rel (P := P S) g ⟨x'.obs, .abort⟩ :=
          Flagged.ext (congrArg Flagged.obs hx').symm rfl
        have hc : (⟨x'.obs, .abort⟩ : Flagged (P S L)) ∈ c.carrier := by
          have : Indexed.rel r ⟨p, .abort⟩ ∈ c.carrier := hA
          rwa [hp, hrg] at this
        exact (push (Indexed.rel (P := P S) g) c).carrier.lower hxp
          (mem_push.mpr ⟨_, hc, le_of_eq hp⟩)
      · obtain ⟨w, hw, hpw⟩ := mem_push.mp hB
        have hi : tgt p = none := tgt_none_of_abort_le g hw hpw
        obtain ⟨x', hx'⟩ := exists_rel_of_le g hw hpw
        have hp : (⟨p, .fail⟩ : Flagged (P S L')) = Indexed.rel (P := P S) g ⟨x'.obs, .fail⟩ :=
          Flagged.ext (congrArg Flagged.obs hx').symm rfl
        have hc : (⟨x'.obs, .fail⟩ : Flagged (P S L)) ∈ c.carrier := by
          have : Indexed.rel r ⟨p, .fail⟩ ∈ c.carrier := hA
          rwa [hp, hrg] at this
        exact (push (Indexed.rel (P := P S) g) c).carrier.lower
          (hxp.trans (le_of_tgt_none (y := (⟨p, .fail⟩ : Flagged (P S L'))) rfl hi))
          (mem_push.mpr ⟨_, hc, le_of_eq hp⟩)

variable (S) in
/-- **Commands over runs have tests and labelled steps over every label type**, with the laws
of `LabelledSteps`; so over the labels of one thread they form a rely-guarantee algebra with
`∥` the span (`RGAlgebra.Labelled.rga`). -/
noncomputable instance instLabelledSteps :
    RGAlgebra.LabelledSteps (fun L => Cmd (Flagged.fails (P S L))) S where
  latom ρ := stepsCmd (stepsOf ρ)
  latom_iSup ρ := by
    rw [← stepsCmd_iUnion]
    congr 1
    ext e
    simp [stepsOf]
  test_latom p ρ := test_seq_stepsCmd p (stepsOf ρ)
  latom_test ρ q := stepsCmd_seq_test (stepsOf ρ) q
  test_seq_conj := test_seq_conj
  latom_conj ρ ρ' := stepsCmd_conj _ _
  conj_nil_nil := conj_idem nil
  conj_nil_latom ρ c := nil_conj_stepsCmd_seq _ c
  conj_sync ρ ρ' c d := by
    change (stepsCmd (P := P) (stepsOf ρ) ⨾ c) ⋒ (stepsCmd (stepsOf ρ') ⨾ d) =
      (stepsCmd (stepsOf ρ) ⋒ stepsCmd (stepsOf ρ')) ⨾ (c ⋒ d)
    rw [stepsCmd_seq_conj, stepsCmd_conj]
  chaos_eq {L} := by
    change (chaos : Cmd (Flagged.fails (P S L))) =
      RGAlgebra.iter (stepsCmd (P := P) (stepsOf (L := L) fun _ => univ))
    rw [chaos_eq_iter_univ]
    congr 2
  pull_latom g ρ := by
    change pull (Indexed.rel (P := P S) g) (stepsCmd (stepsOf ρ)) = stepsCmd (stepsOf (ρ ∘ g))
    have := pull_stepsCmd_seq (P := P) g (stepsOf ρ) nil
    rw [seq_nil, pull_rel_nil, seq_nil] at this
    exact this
  push_latom g ρ := by
    change push (Indexed.rel (P := P S) g) (stepsCmd (stepsOf ρ)) = stepsCmd _
    rw [push_stepsCmd]
    congr 1
    ext ⟨a, l', b⟩
    simp only [relSteps, stepsOf, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨⟨a', l, b'⟩, h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨l, rfl, h⟩
    · rintro ⟨l, rfl, h⟩
      exact ⟨(a, l, b), h, rfl⟩
  pull_test g p := pull_rel_test g p
  push_test g p := push_rel_test g p
  iter_push_latom_le g ρ := iter_push_stepsCmd_le g (stepsOf ρ)
  push_embed g r hr c := push_rel_embed g r hr c

/-! ### The same algebra -/

omit [StepObs P] [CompleteSteps P] in
/-- Over runs, the span over thread labels is the parallel composition of the runs model. -/
theorem labelled_par (c d : Cmd (Flagged.fails (P S Agent))) :
    RGAlgebra.Labelled.par (K := fun L => Cmd (Flagged.fails (P S L))) c d =
      par (Indexed.span (P S)) c d := rfl

/-- And its `skip`, any number of environment steps, is the runs model's. -/
theorem labelled_skip :
    RGAlgebra.Labelled.skip (K := fun L => Cmd (Flagged.fails (P S L))) (σ := S) =
      skip (P := P S) := by
  rw [skip_eq_iter, stepCmd_eq]
  change RGAlgebra.iter (stepsCmd (stepsOf _)) = _
  congr 2
  ext ⟨a, l, b⟩
  cases l <;> simp [stepsOf, RGAlgebra.Labelled.onThread, labelled]

end Steps

end Cmd

end Obs
