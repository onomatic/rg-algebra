import Obs.RGA
import RGAlgebra.Tests

/-!
# Tests

A test `τ p` on the places observations begin and end terminates immediately where `p` holds
(`Cmd.test`): the lower set of the terminated units at `p`. Running a test first restricts a
command to the observations beginning in `p` (`Cmd.mem_test_seq`), so:

* tests preserve joins, `τ ⊤` is `nil`, and `τ p ⨾ τ q = τ (p ⊓ q)` (`Cmd.instSeqTests`);
* a test before `⋒` goes into both sides (`Cmd.test_seq_conj`), since `⋒` relates only
  observations beginning at the same place;
* a test before `∥` goes into both sides (`Cmd.test_seq_par`), since relabelling labels leaves
  places alone. Here a pair's thread fails immediately only when the pair does, which takes
  observations indexed by states (`Obs.IndexedObs`).

So commands over observations indexed by states and labels have tests in the sense of
`RGAlgebra.Tests` (`Cmd.instTests`), and Hoare triples (`RGAlgebra.Hoare`) apply.

## Main results

* `Cmd.instSeqTests` : tests for flagged observations of any category.
* `Cmd.test_seq_conj`, `Cmd.test_seq_par` : a test distributes into `⋒` and `∥`.
* `Cmd.instTests` : tests in the rely-guarantee algebra.
-/

namespace Obs

open Set SeqObs Flagged

namespace Cmd

section Seq

variable {O P : Type*} [SeqObs O P]

/-- The test for a predicate on places: terminate immediately where it holds. -/
def test (p : Set O) : Cmd (Flagged.fails P) :=
  ⟨lowerClosure ((fun o => (⟨(unit o : P), .done⟩ : Flagged P)) '' p ∪ Flagged.fails P),
    fun _ hz => subset_lowerClosure (Or.inr hz)⟩

theorem not_mem_bot_of_abort {x : Flagged P} (hx : x.st = .abort) :
    x ∉ lowerClosure (Flagged.fails P) := by
  rintro h
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp h
  rcases le_iff.mp hle with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, hi⟩
  · exact absurd (hx.symm.trans (congrArg Flagged.st e)) (by simp)
  · exact absurd (hx.symm.trans e) (by simp)
  · cases e
  · exact absurd (hx.symm.trans e) (by simp)
  · rw [e] at hi
    simp [tgt_unit] at hi

theorem mem_test {p : Set O} {x : Flagged P} :
    x ∈ (test p : Cmd (Flagged.fails P)).carrier ↔
      x ∈ lowerClosure (Flagged.fails P) ∨ (src x.obs ∈ p ∧ x ≤ ⟨unit (src x.obs), .done⟩) := by
  constructor
  · intro hx
    obtain ⟨y, hy | hy, hxy⟩ := mem_lowerClosure.mp hx
    · obtain ⟨o, ho, rfl⟩ := hy
      have hs : src x.obs = o := (src_eq_of_le hxy).trans (src_unit o)
      subst hs
      exact Or.inr ⟨ho, hxy⟩
    · exact Or.inl (mem_lowerClosure.mpr ⟨y, hy, hxy⟩)
  · rintro (hx | ⟨hp, hx⟩)
    · exact (lowerClosure_mono subset_union_right : _ ≤ _) hx
    · exact mem_lowerClosure.mpr ⟨_, Or.inl ⟨_, hp, rfl⟩, hx⟩

/-- A test first restricts a command to the observations beginning where it holds. -/
theorem mem_test_seq {p : Set O} {c : Cmd (Flagged.fails P)} {x : Flagged P} :
    x ∈ (test p ⨾ c).carrier ↔
      x ∈ lowerClosure (Flagged.fails P) ∨ (x ∈ c.carrier ∧ src x.obs ∈ p) := by
  constructor
  · intro hx
    obtain ⟨w, hw, a, ha, hx⟩ := mem_seq.mp hx
    rcases mem_test.mp hw with hw | ⟨hp, hw⟩
    · exact Or.inl ((lowerClosure _).lower hx (sq_mem_bot a hw))
    have hx' := hx.trans (sq_mono_left a hw)
    by_cases h : src w.obs = src a.obs
    · rw [h, unit_src_sq] at hx'
      refine Or.inr ⟨c.carrier.lower hx' ha, ?_⟩
      rw [src_eq_of_le hx', ← h]
      exact hp
    · rw [sq_done_neg (by rw [tgt_unit]; exact fun e => h (Option.some_injective _ e))] at hx'
      exact Or.inl (mem_lowerClosure.mpr ⟨_, ⟨_, rfl⟩, hx'⟩)
  · rintro (hx | ⟨hx, hp⟩)
    · exact mem_of_mem_bot _ hx
    · exact mem_seq.mpr ⟨⟨(unit (src x.obs) : P), .done⟩,
        mem_lowerClosure.mpr ⟨_, Or.inl ⟨src x.obs, hp, rfl⟩, le_rfl⟩, x, hx, (unit_src_sq x).ge⟩

theorem test_seq_le' (p : Set O) (c : Cmd (Flagged.fails P)) : test p ⨾ c ≤ c := fun _ hx =>
  (mem_test_seq.mp hx).elim (mem_of_mem_bot _) And.left

/-- Tests for flagged observations. -/
noncomputable instance instSeqTests : RGAlgebra.SeqTests (Cmd (Flagged.fails P)) (Set O) where
  test := test
  test_sSup S := Cmd.ext <| SetLike.ext fun x => by
    rw [mem_biSup, mem_test]
    simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, mem_test]
    constructor
    · rintro (h | ⟨⟨q, hq, hx⟩, hle⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, Or.inr ⟨hx, hle⟩⟩
    · rintro (h | ⟨q, hq, h | ⟨hx, hle⟩⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr ⟨⟨q, hq, hx⟩, hle⟩
  test_top := le_antisymm
    (fun _ hx => (mem_test.mp hx).elim (mem_of_mem_bot _)
      fun ⟨_, hle⟩ => mem_lowerClosure.mpr ⟨_, ⟨_, rfl⟩, hle⟩)
    fun x hx => by
      obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp hx
      have hs : src x.obs = o := (src_eq_of_le hle).trans (src_unit o)
      subst hs
      exact mem_test.mpr (Or.inr ⟨trivial, hle⟩)
  test_seq p q := Cmd.ext <| SetLike.ext fun x => by
    change x ∈ (test p ⨾ test q).carrier ↔ x ∈ (test (p ⊓ q)).carrier
    rw [mem_test_seq, mem_test, mem_test]
    constructor
    · rintro (h | ⟨h | ⟨hq, hle⟩, hp⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr ⟨⟨hp, hq⟩, hle⟩
    · rintro (h | ⟨⟨hp, hq⟩, hle⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr ⟨hq, hle⟩, hp⟩

/-- A test before `⋒` goes into both sides. -/
theorem test_seq_conj (p : Set O) (c d : Cmd (Flagged.fails P)) :
    test p ⨾ (c ⋒ d) = (test p ⨾ c) ⋒ (test p ⨾ d) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_test_seq.mp hx with hx | ⟨hx, hp⟩
    · exact mem_of_mem_bot _ hx
    rcases mem_conj.mp hx with ⟨hc, hd⟩ | ⟨q, hk, hxq⟩
    · exact mem_conj.mpr (Or.inl ⟨mem_test_seq.mpr (Or.inr ⟨hc, hp⟩),
        mem_test_seq.mpr (Or.inr ⟨hd, hp⟩)⟩)
    · have hq : src q ∈ p := src_eq_of_le hxq ▸ hp
      refine mem_conj.mpr (Or.inr ⟨q, hk.imp ?_ ?_, hxq⟩)
      · exact fun ⟨ha, hb⟩ => ⟨mem_test_seq.mpr (Or.inr ⟨ha, hq⟩),
          mem_test_seq.mpr (Or.inr ⟨hb, hq⟩)⟩
      · exact fun ⟨ha, hb⟩ => ⟨mem_test_seq.mpr (Or.inr ⟨ha, hq⟩),
          mem_test_seq.mpr (Or.inr ⟨hb, hq⟩)⟩
  · refine mem_test_seq.mpr ?_
    by_cases hZ : x ∈ lowerClosure (Flagged.fails P)
    · exact Or.inl hZ
    refine Or.inr ⟨conj_mono (test_seq_le' p c) (test_seq_le' p d) hx, ?_⟩
    rcases mem_conj.mp hx with ⟨hc, -⟩ | ⟨q, hk, hxq⟩
    · exact (mem_test_seq.mp hc).elim (fun h => absurd h hZ) And.right
    · rw [src_eq_of_le hxq]
      rcases hk with ⟨ha, -⟩ | ⟨-, hb⟩
      · exact (mem_test_seq.mp ha).elim (fun h => absurd h (not_mem_bot_of_abort rfl)) And.right
      · exact (mem_test_seq.mp hb).elim (fun h => absurd h (not_mem_bot_of_abort rfl)) And.right

end Seq

section Par

open Indexed IndexedObs

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] {S : Type}

theorem src_rel {L L' : Type} (g : L → L') (u : Flagged (P S L)) :
    src (rel (P := P S) g u).obs = src u.obs := by
  change src (IndexedObs.map id g u.obs) = _
  rw [(IndexedObs.map id g).src_map, obj_map]
  rfl

theorem rel_mem_bot {L L' : Type} (g : L → L') {u : Flagged (P S L)}
    (hu : u ∈ lowerClosure (Flagged.fails (P S L))) :
    rel (P := P S) g u ∈ lowerClosure (Flagged.fails (P S L')) :=
  (bot_le : (⊥ : Cmd (Flagged.fails (P S L))) ≤ pull (rel (P := P S) g) ⊥) hu

theorem mem_bot_of_rel {L L' : Type} (g : L → L') {u : Flagged (P S L)}
    (hu : rel (P := P S) g u ∈ lowerClosure (Flagged.fails (P S L'))) :
    u ∈ lowerClosure (Flagged.fails (P S L)) :=
  (pull_map_bot (P := P) id g _).le hu

/-- A test before `∥` goes into both sides. -/
theorem test_seq_par (p : Set S) (c d : Cmd (Flagged.fails (P S Agent))) :
    test p ⨾ par (span (P S)) c d = par (span (P S)) (test p ⨾ c) (test p ⨾ d) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_test_seq.mp hx with hx | ⟨hx, hp⟩
    · exact mem_of_mem_bot _ hx
    obtain ⟨u, hu, hxu⟩ := mem_push.mp hx
    have hsu : src u.obs ∈ p := by
      have hm : src ((span (P S)).merge u).obs = src u.obs := src_rel Agent2.merge u
      rw [← hm, ← src_eq_of_le hxu]
      exact hp
    refine mem_push.mpr ⟨u, ?_, hxu⟩
    rcases mem_conj.mp hu with ⟨hA, hB⟩ | ⟨q, hk, huq⟩
    · exact mem_conj.mpr (Or.inl
        ⟨mem_test_seq.mpr (Or.inr ⟨hA, (src_rel _ u).symm ▸ hsu⟩),
          mem_test_seq.mpr (Or.inr ⟨hB, (src_rel _ u).symm ▸ hsu⟩)⟩)
    · have hq : src q ∈ p := src_eq_of_le huq ▸ hsu
      have hq' (g : Agent2 → Agent) (s : Status) : src (rel g ⟨q, s⟩).obs ∈ p :=
        (src_rel g ⟨q, s⟩).symm ▸ hq
      refine mem_conj.mpr (Or.inr ⟨q, hk.imp ?_ ?_, huq⟩)
      · exact fun ⟨ha, hb⟩ => ⟨mem_test_seq.mpr (Or.inr ⟨ha, hq' _ _⟩),
          mem_test_seq.mpr (Or.inr ⟨hb, hq' _ _⟩)⟩
      · exact fun ⟨ha, hb⟩ => ⟨mem_test_seq.mpr (Or.inr ⟨ha, hq' _ _⟩),
          mem_test_seq.mpr (Or.inr ⟨hb, hq' _ _⟩)⟩
  · refine mem_test_seq.mpr ?_
    by_cases hZ : x ∈ lowerClosure (Flagged.fails (P S Agent))
    · exact Or.inl hZ
    refine Or.inr ⟨par_mono _ (test_seq_le' p c) (test_seq_le' p d) hx, ?_⟩
    obtain ⟨u, hu, hxu⟩ := mem_push.mp hx
    have hm : src ((span (P S)).merge u).obs = src u.obs := src_rel Agent2.merge u
    rw [src_eq_of_le hxu, hm]
    rcases mem_conj.mp hu with ⟨hA, -⟩ | ⟨q, hk, huq⟩
    · rcases mem_test_seq.mp hA with h | ⟨-, h⟩
      · exact absurd ((lowerClosure _).lower hxu (rel_mem_bot _ (mem_bot_of_rel _ h))) hZ
      · exact (congrArg (· ∈ p) (src_rel (P := P) Agent2.fst u)).mp h
    · rw [src_eq_of_le huq]
      rcases hk with ⟨ha, -⟩ | ⟨-, hb⟩
      · rcases mem_test_seq.mp ha with h | ⟨-, h⟩
        · exact absurd h (not_mem_bot_of_abort rfl)
        · exact (congrArg (· ∈ p) (src_rel (P := P) Agent2.fst ⟨q, .abort⟩)).mp h
      · rcases mem_test_seq.mp hb with h | ⟨-, h⟩
        · exact absurd h (not_mem_bot_of_abort rfl)
        · exact (congrArg (· ∈ p) (src_rel (P := P) Agent2.snd ⟨q, .abort⟩)).mp h

/-- Tests in the rely-guarantee algebra of commands. -/
noncomputable instance instTests : RGAlgebra.Tests (Cmd (Flagged.fails (P S Agent))) (Set S) where
  toSeqTests := instSeqTests
  test_seq_par := test_seq_par
  test_seq_conj := test_seq_conj

end Par

end Cmd

end Obs
