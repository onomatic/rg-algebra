import Obs.Seq

/-!
# Weak conjunction of flagged observations

Weak conjunction needs no meet of observations. It is `Obs.wconj` on lower sets: what both
commands allow, together with the aborts of one that the other passes through. That takes only
the relation `⊑` (`Flagged.WLe`) relating an abort to the observations extending it, and it
comes from prefixes and flags.

A lower set of flagged observations passes through `p` when it has `p` failed
(`Flagged.Passes`), and aborts at `p` when it has `p` aborted (`Flagged.Aborts`). Weak
conjunction aborts where one side aborts and the other passes through (`Flagged.Key`), and
otherwise is the meet (`Flagged.mem_wconj`).

Associativity needs the prefixes of an observation to be linearly ordered (`LinearPrefix`), as
they are for runs. Otherwise an abort of `a` extends to `ab = ba`, which passes through `b`. A
third command aborting at `b` then aborts the conjunction there when grouped one way and not the
other.

## Main results

* `Flagged.instWeakLE` : `⊑` relates an abort to the observations passing through it.
* `Flagged.mem_wconj` : `⋒` is the meet, with the aborts of one side that the other passes
  through.
* `Flagged.instWeakAssoc` : `⋒` is associative, for linear prefixes.
* `Cmd.chaos_conj` : chaos, every observation that does not abort, is the unit.
* `Cmd.conj_top` : abort annihilates every command, magic included.
* `Cmd.seq_conj_exchange` : `(c₀ ⋒ d₀) ⨾ (c₁ ⋒ d₁) ≤ (c₀ ⨾ c₁) ⋒ (d₀ ⨾ d₁)`.
-/

namespace Obs

open Set SeqObs

variable {O P : Type*} [SeqObs O P]

/-- The prefixes of an observation are linearly ordered: observations are runs. -/
class LinearPrefix (P : Type*) [SeqObs O P] : Prop where
  prefix_total {p q r : P} : Prefix p r → Prefix q r → Prefix p q ∨ Prefix q p

/-- Concatenation cancels on the left: an observation and where it goes on determine how it goes
on. -/
class LeftCancel (P : Type*) [SeqObs O P] : Prop where
  cat_left_cancel {q m r : P} : tgt q = some (src m) → tgt q = some (src r) → cat q m = cat q r →
    m = r

/-- Prefixes of two continuations of one observation are prefixes of the continuations. -/
theorem prefix_of_prefix_cat [LeftCancel P] {q m r : P} (hm : tgt q = some (src m))
    (hr : tgt q = some (src r)) : Prefix (cat q m) (cat q r) → Prefix m r := by
  rintro (e | ⟨s, hs, e⟩)
  · exact Or.inl (LeftCancel.cat_left_cancel hm hr e)
  rw [tgt_cat hm] at hs
  rw [cat_assoc hm hs] at e
  exact Or.inr ⟨s, hs, LeftCancel.cat_left_cancel (by rw [src_cat hs, hm]) hr e⟩

namespace Flagged

/-- `x ⊑ y`: `x` is `y`, or an abort at a prefix of `y`. Weak conjunction relates an abort to
the observations passing through it. -/
def WLe (x y : Flagged P) : Prop := x = y ∨ (x.st = .abort ∧ Prefix x.obs y.obs)

theorem WLe.refl (x : Flagged P) : WLe x x := Or.inl rfl

/-- `A` passes through `p`. -/
def Passes (A : LowerSet (Flagged P)) (p : P) : Prop := (⟨p, .fail⟩ : Flagged P) ∈ A

/-- `A` aborts at `p`. -/
def Aborts (A : LowerSet (Flagged P)) (p : P) : Prop := (⟨p, .abort⟩ : Flagged P) ∈ A

variable {A B C : LowerSet (Flagged P)} {p q : P}

theorem Aborts.passes (h : Aborts A p) : Passes A p :=
  A.lower (le_of_fail rfl (Prefix.refl p)) h

theorem Passes.of_prefix (hq : Prefix q p) (h : Passes A p) : Passes A q :=
  A.lower (le_of_fail rfl hq) h

theorem Aborts.of_prefix (hp : Prefix p q) (h : Aborts A p) : Aborts A q :=
  A.lower (le_of_abort rfl hp) h

theorem passes_of_mem {x : Flagged P} (h : x ∈ A) : Passes A x.obs :=
  A.lower (le_of_fail (y := x) rfl (Prefix.refl x.obs)) h

theorem prefix_of_abort_le {s : P} (h : (⟨p, .abort⟩ : Flagged P) ≤ ⟨s, .abort⟩) :
    Prefix s p := by
  rcases le_iff.mp h with h | h | h | h | h
  · rw [Flagged.mk.injEq] at h
    rw [h.1]
    exact Prefix.refl _
  · exact absurd h.1 (by simp)
  · exact h.2
  · exact absurd h.1 (by simp)
  · rw [show p = s from h.1]
    exact Prefix.refl _

/-- Below an abort, with linear prefixes: a failure before it, or anything after it. -/
theorem le_abort_cases [LinearPrefix P] {x : Flagged P} {s : P}
    (h : x ≤ ⟨s, .abort⟩) : (x.st = .fail ∧ Prefix x.obs s) ∨ Prefix s x.obs := by
  rcases le_iff.mp h with h | h | h | h | h
  · subst h
    exact Or.inr (Prefix.refl _)
  · exact Or.inl h
  · exact Or.inr h.2
  · obtain ⟨hx, -, r, hxr, hsr⟩ := h
    exact (LinearPrefix.prefix_total hxr hsr).imp (fun h => ⟨hx, h⟩) id
  · exact Or.inr (h.1 ▸ Prefix.refl _)

/-- Where weak conjunction aborts: one side aborts and the other passes through. -/
def Key (A B : LowerSet (Flagged P)) (p : P) : Prop :=
  (Aborts A p ∧ Passes B p) ∨ (Passes A p ∧ Aborts B p)

theorem Key.passes (h : Key A B p) : Passes A p ∧ Passes B p :=
  h.elim (fun h => ⟨h.1.passes, h.2⟩) fun h => ⟨h.1, h.2.passes⟩

theorem Key.aborts (h : Key A B p) : Aborts A p ∨ Aborts B p :=
  h.imp And.left And.right

theorem key_comm : Key A B p ↔ Key B A p := by
  exact ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩

/-- Weak conjunction is the meet, together with the aborts where one side aborts and the
other passes through. -/
theorem mem_wconj {x : Flagged P} :
    x ∈ wconj WLe A B ↔ (x ∈ A ∧ x ∈ B) ∨ ∃ p, Key A B p ∧ x ≤ ⟨p, .abort⟩ := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_lowerClosure.mp hx
    rcases hy with ⟨hyA, z, hzB, rfl | ⟨hy, hyz⟩⟩ | ⟨⟨z, hzA, rfl | ⟨hy, hyz⟩⟩, hyB⟩
    · exact Or.inl ⟨A.lower hxy hyA, B.lower hxy hzB⟩
    · have hy' : y = ⟨y.obs, .abort⟩ := Flagged.ext rfl hy
      refine Or.inr ⟨y.obs, Or.inl ⟨?_, (passes_of_mem hzB).of_prefix hyz⟩, by rwa [← hy']⟩
      rw [Aborts, ← hy']
      exact hyA
    · exact Or.inl ⟨A.lower hxy hzA, B.lower hxy hyB⟩
    · have hy' : y = ⟨y.obs, .abort⟩ := Flagged.ext rfl hy
      refine Or.inr ⟨y.obs, Or.inr ⟨(passes_of_mem hzA).of_prefix hyz, ?_⟩, by rwa [← hy']⟩
      rw [Aborts, ← hy']
      exact hyB
  · rintro (⟨hA, hB⟩ | ⟨p, ⟨hA, hB⟩ | ⟨hA, hB⟩, hx⟩)
    · exact subset_lowerClosure (Or.inl ⟨hA, x, hB, WLe.refl x⟩)
    · exact mem_lowerClosure.mpr
        ⟨⟨p, .abort⟩, Or.inl ⟨hA, ⟨p, .fail⟩, hB, Or.inr ⟨rfl, Prefix.refl p⟩⟩, hx⟩
    · exact mem_lowerClosure.mpr
        ⟨⟨p, .abort⟩, Or.inr ⟨⟨⟨p, .fail⟩, hA, Or.inr ⟨rfl, Prefix.refl p⟩⟩, hB⟩, hx⟩

theorem aborts_wconj : Aborts (wconj WLe A B) p ↔ ∃ s, Key A B s ∧ Prefix s p := by
  refine ⟨fun h => ?_, fun ⟨s, hk, h⟩ => mem_wconj.mpr (Or.inr ⟨s, hk, le_of_abort rfl h⟩)⟩
  rcases mem_wconj.mp h with ⟨hA, hB⟩ | ⟨s, hk, h⟩
  · exact ⟨p, Or.inl ⟨hA, Aborts.passes hB⟩, Prefix.refl p⟩
  · exact ⟨s, hk, prefix_of_abort_le h⟩

/-- Three-way weak conjunction: what all three allow, and the aborts of any one that all three
pass through. -/
def Mem3 (A B C : LowerSet (Flagged P)) (x : Flagged P) : Prop :=
  (x ∈ A ∧ x ∈ B ∧ x ∈ C) ∨ ∃ p, (Aborts A p ∨ Aborts B p ∨ Aborts C p) ∧
    Passes A p ∧ Passes B p ∧ Passes C p ∧ x ≤ ⟨p, .abort⟩

theorem Mem3.rotate {x : Flagged P} (h : Mem3 A B C x) : Mem3 B C A x :=
  h.imp (fun ⟨a, b, c⟩ => ⟨b, c, a⟩)
    fun ⟨p, h, a, b, c, hx⟩ => ⟨p, or_rotate.mp h, b, c, a, hx⟩

theorem mem_wconj_wconj [LinearPrefix P] {x : Flagged P} :
    x ∈ wconj WLe (wconj WLe A B) C ↔ Mem3 A B C x := by
  constructor
  · intro h
    rcases mem_wconj.mp h with ⟨hD, hC⟩ | ⟨p, ⟨hDp, hCp⟩ | ⟨hDp, hCp⟩, hx⟩
    · rcases mem_wconj.mp hD with ⟨hA, hB⟩ | ⟨s, hks, hxs⟩
      · exact Or.inl ⟨hA, hB, hC⟩
      obtain ⟨hsA, hsB⟩ := hks.passes
      rcases le_abort_cases hxs with ⟨hxf, hxp⟩ | hsx
      · have hx' : x = ⟨x.obs, .fail⟩ := Flagged.ext rfl hxf
        rw [hx'] at hC ⊢
        exact Or.inl ⟨hsA.of_prefix hxp, hsB.of_prefix hxp, hC⟩
      · exact Or.inr ⟨s, hks.aborts.elim Or.inl (Or.inr ∘ Or.inl), hsA, hsB,
          (passes_of_mem hC).of_prefix hsx, hxs⟩
    · obtain ⟨s, hks, hsp⟩ := aborts_wconj.mp hDp
      obtain ⟨hsA, hsB⟩ := hks.passes
      exact Or.inr ⟨s, hks.aborts.elim Or.inl (Or.inr ∘ Or.inl), hsA, hsB, hCp.of_prefix hsp,
        hx.trans (le_of_abort rfl hsp)⟩
    · rcases mem_wconj.mp hDp with ⟨hA, hB⟩ | ⟨s, hks, hps⟩
      · exact Or.inr ⟨p, Or.inr (Or.inr hCp), hA, hB, hCp.passes, hx⟩
      obtain ⟨hsA, hsB⟩ := hks.passes
      rcases le_abort_cases hps with ⟨_, hp⟩ | hsp
      · exact Or.inr ⟨p, Or.inr (Or.inr hCp), hsA.of_prefix hp, hsB.of_prefix hp, hCp.passes,
          hx⟩
      · exact Or.inr ⟨s, hks.aborts.elim Or.inl (Or.inr ∘ Or.inl), hsA, hsB,
          hCp.passes.of_prefix hsp, hx.trans (le_of_abort rfl hsp)⟩
  · rintro (⟨hA, hB, hC⟩ | ⟨p, h | h | h, hA, hB, hC, hx⟩)
    · exact mem_wconj.mpr (Or.inl ⟨mem_wconj.mpr (Or.inl ⟨hA, hB⟩), hC⟩)
    · exact mem_wconj.mpr (Or.inr ⟨p,
        Or.inl ⟨aborts_wconj.mpr ⟨p, Or.inl ⟨h, hB⟩, Prefix.refl p⟩, hC⟩, hx⟩)
    · exact mem_wconj.mpr (Or.inr ⟨p,
        Or.inl ⟨aborts_wconj.mpr ⟨p, Or.inr ⟨hA, h⟩, Prefix.refl p⟩, hC⟩, hx⟩)
    · exact mem_wconj.mpr (Or.inr ⟨p, Or.inr ⟨mem_wconj.mpr (Or.inl ⟨hA, hB⟩), h⟩, hx⟩)

theorem wconj_assoc [LinearPrefix P] (A B C : LowerSet (Flagged P)) :
    wconj WLe (wconj WLe A B) C = wconj WLe A (wconj WLe B C) :=
  SetLike.ext fun x => by
    rw [mem_wconj_wconj, Obs.wconj_comm WLe A, mem_wconj_wconj]
    exact ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩

/-- Weak conjunction relates an abort to the observations passing through it. -/
instance instWeakLE : WeakLE (Flagged P) := ⟨WLe, WLe.refl⟩

instance instWeakAssoc [LinearPrefix P] : WeakAssoc (Flagged P) := ⟨wconj_assoc⟩

end Flagged

namespace Cmd

open Flagged

theorem mem_conj {c d : Cmd (Flagged.fails P)} {x : Flagged P} :
    x ∈ (c ⋒ d).carrier ↔
      (x ∈ c.carrier ∧ x ∈ d.carrier) ∨ ∃ p, Key c.carrier d.carrier p ∧ x ≤ ⟨p, .abort⟩ :=
  Flagged.mem_wconj

/-- Every observation that does not abort. An infinite one never aborts, whatever its flag. -/
def chaos : Cmd (Flagged.fails P) where
  carrier := ⟨{x | x.st ≠ .abort ∨ tgt x.obs = none}, fun a b hba ha => by
    have hf : b.st = .fail → b.st ≠ .abort ∨ tgt b.obs = none := fun h => Or.inl (by rw [h]; decide)
    rcases le_iff.mp hba with h | ⟨h, -⟩ | ⟨h, hp⟩ | ⟨h, -⟩ | ⟨h, hi⟩
    · exact h ▸ ha
    · exact hf h
    · rcases ha with ha | ha
      · exact absurd h ha
      · exact Or.inr (hp.eq_of_tgt_none ha ▸ ha)
    · exact hf h
    · exact Or.inr hi⟩
  fails := by
    rintro _ ⟨o, rfl⟩
    exact Or.inl (by simp)

/-- Chaos is the unit of `⋒`. -/
theorem chaos_conj (c : Cmd (Flagged.fails P)) : chaos ⋒ c = c := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_conj.mp hx with ⟨_, hx⟩ | ⟨p, ⟨h, h'⟩ | ⟨_, h⟩, hx⟩
    · exact hx
    · rcases h with h | h
      · exact absurd rfl h
      · exact c.carrier.lower (hx.trans (le_of_tgt_none (y := ⟨p, .fail⟩) rfl h)) h'
    · exact c.carrier.lower hx h
  · by_cases hs : x.st = .abort
    · refine mem_conj.mpr (Or.inr ⟨x.obs, Or.inr ⟨?_, ?_⟩, le_of_abort rfl (Prefix.refl _)⟩)
      · exact Or.inl (by simp)
      · exact c.carrier.lower (le_of_abort hs (Prefix.refl _)) hx
    · exact mem_conj.mpr (Or.inl ⟨Or.inl hs, hx⟩)

/-- Abort annihilates every command, magic included. -/
theorem conj_top (c : Cmd (Flagged.fails P)) : c ⋒ ⊤ = ⊤ :=
  le_antisymm le_top fun x _ => mem_conj.mpr (Or.inr ⟨unit (src x.obs),
    Or.inr ⟨c.fails ⟨_, rfl⟩, LowerSet.mem_top⟩,
    le_of_abort rfl (unit_prefix _)⟩)

/-- What does not terminate is in every sequential composition after it. -/
theorem mem_seq_of_ne_done {c d : Cmd (Flagged.fails P)} {a : Flagged P} (ha : a ∈ c.carrier)
    (hs : a.st ≠ .done) : a ∈ (c ⨾ d).carrier :=
  mem_seq.mpr ⟨a, ha, _, d.fails ⟨src a.obs, rfl⟩, (sq_of_ne_done hs _).ge⟩

theorem key_seq_left {c₀ c₁ d₀ d₁ : Cmd (Flagged.fails P)} {p : P}
    (hk : Key c₀.carrier d₀.carrier p) : Key (c₀ ⨾ c₁).carrier (d₀ ⨾ d₁).carrier p :=
  hk.imp (fun ⟨ha, hb⟩ => ⟨mem_seq_of_ne_done ha Status.noConfusion,
      mem_seq_of_ne_done hb Status.noConfusion⟩)
    fun ⟨ha, hb⟩ => ⟨mem_seq_of_ne_done ha Status.noConfusion,
      mem_seq_of_ne_done hb Status.noConfusion⟩

theorem key_seq_right {c₀ c₁ d₀ d₁ : Cmd (Flagged.fails P)} {p q : P}
    (hc : (⟨p, .done⟩ : Flagged P) ∈ c₀.carrier) (hd : (⟨p, .done⟩ : Flagged P) ∈ d₀.carrier)
    (h : tgt p = src q) (hk : Key c₁.carrier d₁.carrier q) :
    Key (c₀ ⨾ c₁).carrier (d₀ ⨾ d₁).carrier (cat p q) := by
  have step {c d : Cmd (Flagged.fails P)} (hc : (⟨p, .done⟩ : Flagged P) ∈ c.carrier)
      {s : Status} (hq : (⟨q, s⟩ : Flagged P) ∈ d.carrier) :
      (⟨cat p q, s⟩ : Flagged P) ∈ (c ⨾ d).carrier :=
    mem_seq.mpr ⟨_, hc, _, hq, (sq_done_pos (y := ⟨q, s⟩) h).ge⟩
  exact hk.imp (fun ⟨ha, hb⟩ => ⟨step hc ha, step hd hb⟩) fun ⟨ha, hb⟩ => ⟨step hc ha, step hd hb⟩

/-- Exchange of `⨾` and `⋒`: `(c₀ ⋒ d₀) ⨾ (c₁ ⋒ d₁) ≤ (c₀ ⨾ c₁) ⋒ (d₀ ⨾ d₁)`. -/
theorem seq_conj_exchange (c₀ c₁ d₀ d₁ : Cmd (Flagged.fails P)) :
    (c₀ ⋒ d₀) ⨾ (c₁ ⋒ d₁) ≤ (c₀ ⨾ c₁) ⋒ (d₀ ⨾ d₁) := by
  intro x hx
  obtain ⟨u, hu, v, hv, hx⟩ := mem_seq.mp hx
  rcases mem_conj.mp hu with ⟨hu₀, hu₁⟩ | ⟨p, hk, hup⟩
  · rcases mem_conj.mp hv with ⟨hv₀, hv₁⟩ | ⟨q, hk, hvq⟩
    · exact mem_conj.mpr (Or.inl ⟨mem_seq.mpr ⟨u, hu₀, v, hv₀, hx⟩,
        mem_seq.mpr ⟨u, hu₁, v, hv₁, hx⟩⟩)
    have hx' := hx.trans (sq_mono_right u hvq)
    by_cases hs : u.st = .done
    · obtain ⟨p, s⟩ := u
      change s = .done at hs
      subst hs
      by_cases h : tgt p = src q
      · rw [sq_done_pos (y := ⟨q, .abort⟩) h] at hx'
        exact mem_conj.mpr (Or.inr ⟨cat p q, key_seq_right hu₀ hu₁ h hk, hx'⟩)
      · rw [sq_done_neg (y := ⟨q, .abort⟩) h] at hx'
        have hf (c : Cmd (Flagged.fails P)) (hc : (⟨p, .done⟩ : Flagged P) ∈ c.carrier) :
            (⟨p, .fail⟩ : Flagged P) ∈ c.carrier :=
          c.carrier.lower (le_of_fail rfl (Prefix.refl p)) hc
        exact mem_conj.mpr (Or.inl ⟨(c₀ ⨾ c₁).carrier.lower hx'
          (mem_seq_of_ne_done (hf _ hu₀) Status.noConfusion),
          (d₀ ⨾ d₁).carrier.lower hx' (mem_seq_of_ne_done (hf _ hu₁) Status.noConfusion)⟩)
    · rw [sq_of_ne_done hs] at hx'
      exact mem_conj.mpr (Or.inl ⟨(c₀ ⨾ c₁).carrier.lower hx' (mem_seq_of_ne_done hu₀ hs),
        (d₀ ⨾ d₁).carrier.lower hx' (mem_seq_of_ne_done hu₁ hs)⟩)
  · exact mem_conj.mpr (Or.inr ⟨p, key_seq_left hk, hx.trans (sq_mono_left v hup)⟩)

end Cmd

end Obs
