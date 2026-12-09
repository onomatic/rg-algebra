import Obs.Cmd
import Obs.Status
import RGAlgebra.Basic

/-!
# Sequential composition

Pure observations concatenate (`SeqObs`): a partial monoid with many units. Concatenation is
defined when the first observation ends where the second begins. An observation may not end at
all: an infinite one has no target, so no unit on the right and nothing after it. The finite
observations form a category whose arrows are the observations and whose identities are the
units, acting on the left of the infinite ones. The prefix order is that of concatenation
(`SeqObs.Prefix`), Green's R-preorder; an infinite observation is a prefix only of itself.

Refinement is not an axiom: it comes from adjoining a flag for how an observation ends, aborted,
failed or terminated (`Flagged`). A failed observation is below every extension of it, and an
aborted one above every extension of it, and so a failed observation is below an aborted one
when they have a common extension. An infinite observation never gets to fail or abort, so all
its flaggings are equivalent. Concatenation extends to flagged observations
(`Flagged.sq`): a terminated observation continues with the next, failing at the junction if it
ends elsewhere, and one that does not terminate ignores what would follow. The immediate
failures are the failed units (`Flagged.fails`).

On commands, `c ⨾ d` is the convolution of concatenation (`Cmd.seq`), and `nil` is the lower set
of the terminated units (`Cmd.nil`). Commands are a completely distributive lattice
(`Cmd.instCompletelyDistribLattice`), so with these they form a `SeqAlgebra`.

## Main results

* `Cmd.instCompletelyDistribLattice` : commands form a completely distributive lattice.
* `Flagged.instPreorder`, `Flagged.sq_assoc`, `Flagged.sq_mono_left`, `Flagged.sq_mono_right` :
  refinement and concatenation of flagged observations.
* `Cmd.seq_assoc`, `Cmd.nil_seq`, `Cmd.seq_nil` : `⨾` is a monoid with unit `nil`.
* `Cmd.sSup_seq`, `Cmd.seq_sSup` : `⨾` distributes over all joins on the left and nonempty
  joins on the right.
* `Cmd.top_seq` : abort is a left annihilator.
* `Cmd.instSeqAlgebra` : commands form a sequential algebra.
-/

namespace Obs

open Set

variable {α : Type*} [Preorder α]

namespace Cmd

variable {Z : Set α}

/-- Every command contains magic. -/
theorem mem_of_mem_bot (c : Cmd Z) {x : α} (hx : x ∈ lowerClosure Z) : x ∈ c.carrier :=
  lowerClosure_le.mpr c.fails hx

theorem mem_iSup {ι : Sort*} {f : ι → Cmd Z} {x : α} :
    x ∈ (⨆ i, f i).carrier ↔ x ∈ lowerClosure Z ∨ ∃ i, x ∈ (f i).carrier := by
  simp [iSup, carrier_sSup]

theorem mem_iInf {ι : Sort*} {f : ι → Cmd Z} {x : α} :
    x ∈ (⨅ i, f i).carrier ↔ ∀ i, x ∈ (f i).carrier := by
  simp [iInf, carrier_sInf]

theorem mem_biSup {ι : Type*} {S : Set ι} {f : ι → Cmd Z} {x : α} :
    x ∈ (⨆ c ∈ S, f c).carrier ↔ x ∈ lowerClosure Z ∨ ∃ c ∈ S, x ∈ (f c).carrier := by
  simp only [mem_iSup]
  exact ⟨fun h => h.elim Or.inl fun ⟨c, hc⟩ => hc.imp_right fun ⟨hS, hx⟩ => ⟨c, hS, hx⟩,
    fun h => h.imp_right fun ⟨c, hS, hx⟩ => ⟨c, Or.inr ⟨hS, hx⟩⟩⟩

/-- Commands form a completely distributive lattice: they are the lower sets above `↓Z`, and
`↓Z` is below every command. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (Cmd Z) :=
  .ofMinimalAxioms ⟨fun f => Cmd.ext <| SetLike.ext fun x => by
    simp only [mem_iInf, mem_iSup]
    refine ⟨fun h => ?_, ?_⟩
    · by_cases hx : x ∈ lowerClosure Z
      · exact Or.inl hx
      · exact Or.inr ⟨fun a => ((h a).resolve_left hx).choose,
          fun a => ((h a).resolve_left hx).choose_spec⟩
    · rintro (hx | ⟨g, hg⟩) a
      · exact Or.inl hx
      · exact Or.inr ⟨g a, hg a⟩⟩

end Cmd

/-! ### Pure observations -/

/-- Concatenation of pure observations: a partial monoid with many units, defined when the first
observation ends where the second begins. An observation may not end at all: an infinite one has
no target (`tgt p = none`), so no unit on the right and nothing after it. The finite observations
form a category, with the places `O` they begin and end as objects and the units as identities,
acting on the left of the infinite ones. Concatenation is total here, and constrained only where
it is defined. -/
class SeqObs (O : outParam Type*) (P : Type*) where
  /-- Where an observation begins. -/
  src : P → O
  /-- Where an observation ends, if it does. -/
  tgt : P → Option O
  /-- The unit at a place. -/
  unit : O → P
  /-- Concatenation, meaningful when the first ends where the second begins. -/
  cat : P → P → P
  src_unit (o : O) : src (unit o) = o
  tgt_unit (o : O) : tgt (unit o) = some o
  src_cat {p q : P} : tgt p = some (src q) → src (cat p q) = src p
  tgt_cat {p q : P} : tgt p = some (src q) → tgt (cat p q) = tgt q
  unit_cat (p : P) : cat (unit (src p)) p = p
  cat_unit {p : P} {o : O} : tgt p = some o → cat p (unit o) = p
  cat_assoc {p q r : P} : tgt p = some (src q) → tgt q = some (src r) →
    cat (cat p q) r = cat p (cat q r)

namespace SeqObs

variable {O P : Type*} [SeqObs O P]

/-- `p` is a prefix of `q`: `q` is `p`, or continues it. An infinite observation is a prefix only
of itself. -/
def Prefix (p q : P) : Prop := p = q ∨ ∃ s, tgt p = some (src s) ∧ cat p s = q

theorem Prefix.refl (p : P) : Prefix p p := Or.inl rfl

theorem prefix_cat {p q : P} (h : tgt p = some (src q)) : Prefix p (cat p q) := Or.inr ⟨q, h, rfl⟩

/-- A prefix of a finite observation is a continuation of it, possibly by a unit. -/
theorem Prefix.exists_cat {p q : P} {o : O} (hp : tgt p = some o) (h : Prefix p q) :
    ∃ s, tgt p = some (src s) ∧ cat p s = q := by
  rcases h with rfl | h
  · exact ⟨unit o, by rw [src_unit, hp], cat_unit hp⟩
  · exact h

/-- An infinite observation is a prefix only of itself. -/
theorem Prefix.eq_of_tgt_none {p q : P} (hp : tgt p = none) (h : Prefix p q) : p = q := by
  rcases h with h | ⟨s, hs, -⟩
  · exact h
  · rw [hp] at hs
    cases hs

theorem Prefix.trans {p q r : P} : Prefix p q → Prefix q r → Prefix p r := by
  rintro (rfl | ⟨s, hs, rfl⟩) h
  · exact h
  rcases h with rfl | ⟨t, ht, rfl⟩
  · exact prefix_cat hs
  rw [tgt_cat hs] at ht
  exact Or.inr ⟨cat s t, by rw [src_cat ht, hs], (cat_assoc hs ht).symm⟩

theorem Prefix.src_eq {p q : P} : Prefix p q → src q = src p := by
  rintro (rfl | ⟨s, hs, rfl⟩)
  · rfl
  · exact src_cat hs

/-- A unit is a prefix of everything from its place. -/
theorem unit_prefix (p : P) : Prefix (unit (src p)) p :=
  Or.inr ⟨p, tgt_unit _, unit_cat p⟩

/-- Two observations with a common extension. -/
def Joint (p q : P) : Prop := ∃ r, Prefix p r ∧ Prefix q r

theorem Joint.src_eq {p q : P} : Joint p q → src p = src q := by
  rintro ⟨r, hp, hq⟩
  rw [← hp.src_eq, ← hq.src_eq]

/-- Concatenating on the left preserves prefixes. -/
theorem Prefix.cat_left {p q q' : P} (h : tgt p = some (src q)) : Prefix q q' →
    Prefix (cat p q) (cat p q') := by
  rintro (rfl | ⟨s, hs, rfl⟩)
  · exact Prefix.refl _
  · exact Or.inr ⟨s, by rw [tgt_cat h, hs], cat_assoc h hs⟩

end SeqObs

/-! ### Flagged observations -/

open SeqObs

/-- An observation flagged with how it ends. -/
@[ext]
structure Flagged (P : Type*) where
  /-- The pure observation. -/
  obs : P
  /-- How it ends. -/
  st : Status

namespace Flagged

variable {O P : Type*} [SeqObs O P]

/-- Refinement: a failed observation is below every extension of it, and an aborted one above
every extension of it. Transitivity then puts a failed observation below an aborted one when
they have a common extension, without the prefixes of an observation being comparable. An
infinite observation never reaches the point where it would fail or abort, so its flag does not
matter: all its flaggings are equivalent. -/
instance instPreorder : Preorder (Flagged P) where
  le x y := x = y ∨ (x.st = .fail ∧ Prefix x.obs y.obs) ∨ (y.st = .abort ∧ Prefix y.obs x.obs) ∨
    (x.st = .fail ∧ y.st = .abort ∧ Joint x.obs y.obs) ∨ (x.obs = y.obs ∧ tgt x.obs = none)
  le_refl _ := Or.inl rfl
  le_trans x y z h₁ h₂ := by
    have hne : Status.abort ≠ .fail := by decide
    rcases h₁ with rfl | ⟨hx, hxy⟩ | ⟨hy, hyx⟩ | ⟨hx, hy, q, hxq, hyq⟩ | ⟨e, hi⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨_, hyz⟩ | ⟨hz, hzy⟩ | ⟨_, hz, q, hyq, hzq⟩ | ⟨e, -⟩
      · exact Or.inr (Or.inl ⟨hx, hxy⟩)
      · exact Or.inr (Or.inl ⟨hx, hxy.trans hyz⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hz, y.obs, hxy, hzy⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hz, q, hxy.trans hyq, hzq⟩)))
      · exact Or.inr (Or.inl ⟨hx, e ▸ hxy⟩)
    · rcases h₂ with rfl | ⟨hy', _⟩ | ⟨hz, hzy⟩ | ⟨hy', _⟩ | ⟨e, hi⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hy, hyx⟩))
      · exact absurd (hy.symm.trans hy') hne
      · exact Or.inr (Or.inr (Or.inl ⟨hz, hzy.trans hyx⟩))
      · exact absurd (hy.symm.trans hy') hne
      · have e' := hyx.eq_of_tgt_none hi
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e'.symm.trans e, e' ▸ hi⟩)))
    · rcases h₂ with rfl | ⟨hy', _⟩ | ⟨hz, hzy⟩ | ⟨hy', _⟩ | ⟨e, hi⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, q, hxq, hyq⟩)))
      · exact absurd (hy.symm.trans hy') hne
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hz, q, hxq, hzy.trans hyq⟩)))
      · exact absurd (hy.symm.trans hy') hne
      · have e' := hyq.eq_of_tgt_none hi
        exact Or.inr (Or.inl ⟨hx, e ▸ e' ▸ hxq⟩)
    · rcases h₂ with rfl | ⟨_, hyz⟩ | ⟨hz, hzy⟩ | ⟨_, hz, q, hyq, hzq⟩ | ⟨e', -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, hi⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans (hyz.eq_of_tgt_none (e ▸ hi)), hi⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨hz, e ▸ hzy⟩))
      · have e' := hyq.eq_of_tgt_none (e ▸ hi)
        exact Or.inr (Or.inr (Or.inl ⟨hz, e ▸ e' ▸ hzq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans e', hi⟩)))

theorem le_iff {x y : Flagged P} : x ≤ y ↔ x = y ∨ (x.st = .fail ∧ Prefix x.obs y.obs) ∨
    (y.st = .abort ∧ Prefix y.obs x.obs) ∨ (x.st = .fail ∧ y.st = .abort ∧ Joint x.obs y.obs) ∨
    (x.obs = y.obs ∧ tgt x.obs = none) :=
  Iff.rfl

theorem le_of_fail {x y : Flagged P} (hx : x.st = .fail) (h : Prefix x.obs y.obs) : x ≤ y :=
  Or.inr (Or.inl ⟨hx, h⟩)

theorem le_of_abort {x y : Flagged P} (hy : y.st = .abort) (h : Prefix y.obs x.obs) : x ≤ y :=
  Or.inr (Or.inr (Or.inl ⟨hy, h⟩))

theorem le_of_joint {x y : Flagged P} (hx : x.st = .fail) (hy : y.st = .abort)
    (h : Joint x.obs y.obs) : x ≤ y :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, h⟩)))

/-- Flaggings of one infinite observation are equivalent. -/
theorem le_of_tgt_none {x y : Flagged P} (h : x.obs = y.obs) (hi : tgt x.obs = none) : x ≤ y :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hi⟩)))

theorem src_eq_of_le {x y : Flagged P} (h : x ≤ y) : src x.obs = src y.obs := by
  rcases h with rfl | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, -⟩
  · rfl
  · exact h.src_eq.symm
  · exact h.src_eq
  · exact h.src_eq
  · rw [h]

/-- The immediate failures: the failed units. -/
def fails (P : Type*) [SeqObs O P] : Set (Flagged P) := range fun o => ⟨unit o, .fail⟩

open Classical in
/-- Concatenation of flagged observations. A terminated observation continues with the next,
failing at the junction if it ends elsewhere. One that does not terminate ignores what would
follow, and so does an infinite one: flagging it failed changes nothing. -/
noncomputable def sq : Flagged P → Flagged P → Flagged P
  | ⟨p, .done⟩, y => if tgt p = some (src y.obs) then ⟨cat p y.obs, y.st⟩ else ⟨p, .fail⟩
  | x, _ => x

theorem sq_done_pos {p : P} {y : Flagged P} (h : tgt p = some (src y.obs)) :
    sq ⟨p, .done⟩ y = ⟨cat p y.obs, y.st⟩ := ite_eq_left h

theorem sq_done_neg {p : P} {y : Flagged P} (h : tgt p ≠ some (src y.obs)) :
    sq ⟨p, .done⟩ y = ⟨p, .fail⟩ := ite_eq_right h

theorem sq_of_ne_done {x : Flagged P} (h : x.st ≠ .done) (y : Flagged P) : sq x y = x := by
  obtain ⟨p, _ | _ | _⟩ := x
  · rfl
  · rfl
  · exact absurd rfl h

theorem src_sq (x y : Flagged P) : src (sq x y).obs = src x.obs := by
  obtain ⟨p, _ | _ | _⟩ := x
  · rfl
  · rfl
  · by_cases h : tgt p = src y.obs
    · rw [sq_done_pos h]
      exact src_cat h
    · rw [sq_done_neg h]

theorem prefix_sq (x y : Flagged P) : Prefix x.obs (sq x y).obs := by
  obtain ⟨p, _ | _ | _⟩ := x
  · exact Prefix.refl _
  · exact Prefix.refl _
  · by_cases h : tgt p = src y.obs
    · rw [sq_done_pos h]
      exact prefix_cat h
    · rw [sq_done_neg h]
      exact Prefix.refl _

theorem sq_assoc (x y z : Flagged P) : sq (sq x y) z = sq x (sq y z) := by
  obtain ⟨p, _ | _ | _⟩ := x
  · rfl
  · rfl
  obtain ⟨q, t⟩ := y
  by_cases hpq : tgt p = src q
  swap
  · have h : tgt p ≠ src (sq ⟨q, t⟩ z).obs := by rwa [src_sq]
    rw [sq_done_neg (y := ⟨q, t⟩) hpq, sq_done_neg h]
    rfl
  rw [sq_done_pos (y := ⟨q, t⟩) hpq]
  obtain _ | _ | _ := t
  · exact (sq_done_pos (y := ⟨q, .abort⟩) hpq).symm
  · exact (sq_done_pos (y := ⟨q, .fail⟩) hpq).symm
  obtain ⟨r, u⟩ := z
  by_cases hqr : tgt q = src r
  · have h : tgt (cat p q) = src r := by rw [tgt_cat hpq, hqr]
    have h' : tgt p = src (cat q r) := by rw [src_cat hqr, hpq]
    rw [sq_done_pos (p := cat p q) (y := ⟨r, u⟩) h, sq_done_pos (p := q) (y := ⟨r, u⟩) hqr,
      sq_done_pos (p := p) (y := ⟨cat q r, u⟩) h', cat_assoc hpq hqr]
  · have h : tgt (cat p q) ≠ src r := by rwa [tgt_cat hpq]
    rw [sq_done_neg (p := cat p q) (y := ⟨r, u⟩) h, sq_done_neg (p := q) (y := ⟨r, u⟩) hqr,
      sq_done_pos (p := p) (y := ⟨q, .fail⟩) hpq]

/-- An infinite observation is unchanged by what would follow, up to its flag. -/
theorem sq_obs_of_tgt_none {x : Flagged P} (h : tgt x.obs = none) (y : Flagged P) :
    (sq x y).obs = x.obs := by
  obtain ⟨p, _ | _ | _⟩ := x
  · rfl
  · rfl
  · change tgt p = none at h
    rw [sq_done_neg (by rw [h]; exact Option.some_ne_none _ ∘ Eq.symm)]

@[gcongr]
theorem sq_mono_left {a a' : Flagged P} (b : Flagged P) (h : a ≤ a') : sq a b ≤ sq a' b := by
  rcases h with rfl | ⟨ha, h⟩ | ⟨ha', h⟩ | ⟨ha, ha', h⟩ | ⟨e, hi⟩
  · exact le_rfl
  · rw [sq_of_ne_done (by rw [ha]; decide)]
    exact le_of_fail ha (h.trans (prefix_sq a' b))
  · rw [sq_of_ne_done (x := a') (by rw [ha']; decide)]
    exact le_of_abort ha' (h.trans (prefix_sq a b))
  · rw [sq_of_ne_done (by rw [ha]; decide), sq_of_ne_done (x := a') (by rw [ha']; decide)]
    exact le_of_joint ha ha' h
  · refine le_of_tgt_none ?_ (by rw [sq_obs_of_tgt_none hi]; exact hi)
    rw [sq_obs_of_tgt_none hi, sq_obs_of_tgt_none (e ▸ hi), e]

@[gcongr]
theorem sq_mono_right (a : Flagged P) {b b' : Flagged P} (h : b ≤ b') : sq a b ≤ sq a b' := by
  obtain ⟨p, _ | _ | _⟩ := a
  · exact le_rfl
  · exact le_rfl
  by_cases hp : tgt p = src b.obs
  · have hp' : tgt p = src b'.obs := hp.trans (congrArg some (src_eq_of_le h))
    rw [sq_done_pos hp, sq_done_pos hp']
    rcases h with rfl | ⟨hb, h⟩ | ⟨hb', h⟩ | ⟨hb, hb', q, hq, hq'⟩ | ⟨e, hi⟩
    · exact le_rfl
    · exact le_of_fail hb (h.cat_left hp)
    · exact le_of_abort hb' (h.cat_left hp')
    · exact le_of_joint hb hb' ⟨cat p q, hq.cat_left hp, hq'.cat_left hp'⟩
    · exact le_of_tgt_none (by change cat p b.obs = cat p b'.obs; rw [e])
        (by change tgt (cat p b.obs) = none; rw [tgt_cat hp, hi])
  · rw [sq_done_neg hp,
      sq_done_neg (fun h' => hp (h'.trans (congrArg some (src_eq_of_le h).symm)))]

theorem fail_sq {z : Flagged P} (hz : z ∈ fails P) (b : Flagged P) : sq z b = z := by
  obtain ⟨o, rfl⟩ := hz
  rfl

theorem unit_sq (o : O) (a : Flagged P) :
    sq ⟨(unit o : P), .done⟩ a = a ∨ sq ⟨(unit o : P), .done⟩ a ∈ fails P := by
  by_cases h : tgt (unit o : P) = src a.obs
  · have h' : o = src a.obs := Option.some_injective _ ((tgt_unit o).symm.trans h)
    left
    rw [sq_done_pos h, h', unit_cat]
  · exact Or.inr (by rw [sq_done_neg h]; exact ⟨o, rfl⟩)

theorem sq_unit_le (a : Flagged P) (o : O) : sq a ⟨(unit o : P), .done⟩ ≤ a := by
  obtain ⟨p, _ | _ | _⟩ := a
  · exact le_rfl
  · exact le_rfl
  by_cases h : tgt p = src (unit o : P)
  · rw [sq_done_pos h]
    rw [src_unit] at h
    change (⟨cat p (unit o), .done⟩ : Flagged P) ≤ _
    rw [cat_unit h]
  · rw [sq_done_neg h]
    exact le_of_fail rfl (Prefix.refl p)

theorem unit_src_sq (a : Flagged P) : sq ⟨unit (src a.obs), .done⟩ a = a := by
  rw [sq_done_pos (tgt_unit _), unit_cat]

/-- A unit where an observation ends leaves it alone, and so does any unit after an infinite
one. -/
theorem le_sq_unit (a : Flagged P) : a ≤ sq a ⟨unit ((tgt a.obs).getD (src a.obs)), .done⟩ := by
  obtain ⟨p, _ | _ | _⟩ := a
  · exact le_rfl
  · exact le_rfl
  change (⟨p, .done⟩ : Flagged P) ≤ sq _ ⟨unit ((tgt p).getD (src p)), .done⟩
  cases h : tgt p with
  | none =>
    rw [sq_done_neg (by rw [h]; exact Option.some_ne_none _ ∘ Eq.symm)]
    exact le_of_tgt_none rfl h
  | some o =>
    rw [Option.getD_some, sq_done_pos (by rw [src_unit, h]), cat_unit h]

/-- Every observation is below an abort, which ignores what would follow. -/
theorem le_sq_abort (x y : Flagged P) : x ≤ sq ⟨x.obs, .abort⟩ y :=
  le_of_abort rfl (Prefix.refl _)

end Flagged

/-! ### Sequential composition of commands -/

namespace Cmd

open Flagged

variable {O P : Type*} [SeqObs O P]

theorem sq_mem_bot {a : Flagged P} (b : Flagged P) (ha : a ∈ lowerClosure (Flagged.fails P)) :
    sq a b ∈ lowerClosure (Flagged.fails P) :=
  let ⟨z, hz, haz⟩ := mem_lowerClosure.mp ha
  mem_lowerClosure.mpr ⟨z, hz, (sq_mono_left b haz).trans_eq (fail_sq hz b)⟩

/-- Sequential composition of commands, the convolution of concatenation. -/
noncomputable def seq (c d : Cmd (Flagged.fails P)) : Cmd (Flagged.fails P) :=
  ⟨conv sq c.carrier d.carrier,
    fun z hz => mem_conv.mpr ⟨z, c.fails hz, z, d.fails hz, (fail_sq hz z).ge⟩⟩

@[inherit_doc] scoped infixl:76 " ⨾ " => Cmd.seq

theorem mem_seq {c d : Cmd (Flagged.fails P)} {x : Flagged P} :
    x ∈ (c ⨾ d).carrier ↔ ∃ a ∈ c.carrier, ∃ b ∈ d.carrier, x ≤ sq a b :=
  mem_conv

/-- Terminate immediately, wherever an observation begins or ends. -/
def nil : Cmd (Flagged.fails P) :=
  ⟨lowerClosure (range fun o => ⟨unit o, .done⟩), by
    rintro _ ⟨o, rfl⟩
    exact mem_lowerClosure.mpr ⟨_, ⟨o, rfl⟩, le_of_fail rfl (Prefix.refl _)⟩⟩

@[gcongr] theorem seq_mono {c c' d d' : Cmd (Flagged.fails P)} (hc : c ≤ c') (hd : d ≤ d') :
    c ⨾ d ≤ c' ⨾ d' :=
  lowerClosure_mono (image2_subset hc hd)

theorem seq_assoc (c d e : Cmd (Flagged.fails P)) : c ⨾ d ⨾ e = c ⨾ (d ⨾ e) :=
  Cmd.ext (conv_assoc sq_assoc (fun _ _ b h => sq_mono_left b h) (fun a _ _ h => sq_mono_right a h)
    _ _ _)

theorem nil_seq (c : Cmd (Flagged.fails P)) : nil ⨾ c = c := by
  refine le_antisymm (fun x hx => ?_) fun a ha => ?_
  · obtain ⟨w, hw, a, ha, hx⟩ := mem_seq.mp hx
    obtain ⟨_, ⟨o, rfl⟩, hwu⟩ := mem_lowerClosure.mp hw
    refine c.carrier.lower (hx.trans (sq_mono_left a hwu)) ?_
    rcases unit_sq o a with h | h
    · rwa [h]
    · exact c.fails h
  · exact mem_seq.mpr ⟨_, subset_lowerClosure ⟨src a.obs, rfl⟩, a, ha, (unit_src_sq a).ge⟩

theorem seq_nil (c : Cmd (Flagged.fails P)) : c ⨾ nil = c := by
  refine le_antisymm (fun x hx => ?_) fun a ha => ?_
  · obtain ⟨a, ha, w, hw, hx⟩ := mem_seq.mp hx
    obtain ⟨_, ⟨o, rfl⟩, hwu⟩ := mem_lowerClosure.mp hw
    exact c.carrier.lower (hx.trans ((sq_mono_right a hwu).trans (sq_unit_le a o))) ha
  · exact mem_seq.mpr ⟨a, ha, _, subset_lowerClosure ⟨_, rfl⟩, le_sq_unit a⟩

/-- `⨾` distributes over all joins on the left, magic included. -/
theorem sSup_seq (S : Set (Cmd (Flagged.fails P))) (d : Cmd (Flagged.fails P)) :
    sSup S ⨾ d = ⨆ c ∈ S, c ⨾ d := by
  refine Cmd.ext (SetLike.ext fun x => ?_)
  rw [mem_biSup, mem_seq]
  constructor
  · rintro ⟨a, ha, b, hb, hx⟩
    rw [carrier_sSup] at ha
    rcases ha with ha | ha
    · exact Or.inl ((lowerClosure _).lower hx (sq_mem_bot b ha))
    · obtain ⟨c, hc, ha⟩ := LowerSet.mem_iSup₂_iff.mp ha
      exact Or.inr ⟨c, hc, mem_seq.mpr ⟨a, ha, b, hb, hx⟩⟩
  · rintro (hx | ⟨c, hc, hx⟩)
    · exact mem_seq.mp (mem_of_mem_bot _ hx)
    · exact mem_seq.mp (seq_mono (le_sSup hc) le_rfl hx)

/-- `⨾` distributes over nonempty joins on the right. Not over magic: `c ⨾ ⊥` keeps what `c`
does without terminating. -/
theorem seq_sSup (c : Cmd (Flagged.fails P)) {S : Set (Cmd (Flagged.fails P))} (hS : S.Nonempty) :
    c ⨾ sSup S = ⨆ d ∈ S, c ⨾ d := by
  refine Cmd.ext (SetLike.ext fun x => ?_)
  rw [mem_biSup, mem_seq]
  constructor
  · rintro ⟨a, ha, b, hb, hx⟩
    rw [carrier_sSup_of_nonempty hS] at hb
    obtain ⟨d, hd, hb⟩ := LowerSet.mem_iSup₂_iff.mp hb
    exact Or.inr ⟨d, hd, mem_seq.mpr ⟨a, ha, b, hb, hx⟩⟩
  · rintro (hx | ⟨d, hd, hx⟩)
    · exact mem_seq.mp (mem_of_mem_bot _ hx)
    · exact mem_seq.mp (seq_mono le_rfl (le_sSup hd) hx)

/-- Abort is a left annihilator. -/
theorem top_seq (c : Cmd (Flagged.fails P)) : ⊤ ⨾ c = ⊤ :=
  Cmd.ext (top_conv (fun x : Flagged P => ⟨⟨x.obs, .abort⟩, ⟨unit (src x.obs), .fail⟩,
    mem_range_self (src x.obs), le_sq_abort x _⟩) c.fails)

/-- Commands form a sequential algebra. -/
noncomputable instance instSeqAlgebra : RGAlgebra.SeqAlgebra (Cmd (Flagged.fails P)) where
  seq := seq
  nil := nil
  seq_assoc := seq_assoc
  nil_seq := nil_seq
  seq_nil := seq_nil
  sSup_seq := sSup_seq
  seq_sSup _ _ := seq_sSup _

/-- Abort is a left annihilator. -/
instance instAbortSeq : RGAlgebra.AbortSeq (Cmd (Flagged.fails P)) := ⟨top_seq⟩

end Cmd

end Obs
