import Obs.FlagConj
import Obs.Run

/-!
# Weak conjunction of any set of commands

Weak conjunction is the meet of an order on commands in which an abort sits below what passes
through it (`Obs.wconj_eq_under_inf`): lift along `⊑`, intersect, and cut back to the aborts one
side has. Intersection exists for any set, and so does the weak conjunction of any set of
commands (`Cmd.sConj`): what every member allows without aborting, and everything below an
abort of one member at a point every member passes through (`Cmd.SKey`). It is `Flagged.Mem3`
for three, and for none it is `chaos`, the unit.

It is weak conjunction folded over the set (`Cmd.sConj_insert`), so it is `⋒` for two
(`Cmd.sConj_pair`), and it is the greatest lower bound in the order `⋒` is the meet of: below
every member (`Cmd.sConj_conj_of_mem`), and above everything below every member
(`Cmd.conj_sConj_of_forall`). The last needs, below an observation, a shortest prefix at which a
command aborts: prefixes are well-founded (`WFPrefix`), as they are for runs
(`Run.instWFPrefix`).

## Main results

* `Cmd.sConj_empty`, `Cmd.sConj_insert`, `Cmd.sConj_singleton`, `Cmd.sConj_pair`,
  `Cmd.sConj_range_mono`.
* `Cmd.sConj_conj_of_mem`, `Cmd.conj_sConj_of_forall` : the greatest lower bound in the weak
  order `c ⋒ d = c`.
-/

namespace Obs

open Set SeqObs

variable {O P : Type*} [SeqObs O P]

/-- Strict prefixes are well-founded: below an observation, a property of its prefixes has a
shortest witness. -/
class WFPrefix (P : Type*) [SeqObs O P] : Prop where
  wf : WellFounded fun p q : P => Prefix p q ∧ p ≠ q

namespace Cmd

open Flagged

variable {S : Set (Cmd (Flagged.fails P))}

/-- Where the weak conjunction of `S` aborts: every member passes through, and one aborts. -/
def SKey (S : Set (Cmd (Flagged.fails P))) (p : P) : Prop :=
  (∀ c ∈ S, Passes c.carrier p) ∧ ∃ c ∈ S, Aborts c.carrier p

/-- Weak conjunction of a set of commands: what every member allows without aborting, and what
is below an abort of one member at a point every member passes through. -/
def sConj (S : Set (Cmd (Flagged.fails P))) : Cmd (Flagged.fails P) where
  carrier := ⟨{x | (x ∈ chaos.carrier ∧ ∀ c ∈ S, x ∈ c.carrier) ∨
      ∃ p, SKey S p ∧ x ≤ ⟨p, .abort⟩}, by
    rintro a b hba (⟨hc, hS⟩ | ⟨p, hk, ha⟩)
    · exact Or.inl ⟨chaos.carrier.lower hba hc, fun c h => c.carrier.lower hba (hS c h)⟩
    · exact Or.inr ⟨p, hk, hba.trans ha⟩⟩
  fails _ hz := Or.inl ⟨chaos.fails hz, fun c _ => c.fails hz⟩

theorem mem_sConj {x : Flagged P} :
    x ∈ (sConj S).carrier ↔
      (x ∈ chaos.carrier ∧ ∀ c ∈ S, x ∈ c.carrier) ∨ ∃ p, SKey S p ∧ x ≤ ⟨p, .abort⟩ :=
  Iff.rfl

theorem passes_sConj {p : P} (h : ∀ c ∈ S, Passes c.carrier p) : Passes (sConj S).carrier p :=
  Or.inl ⟨Or.inl (by simp), h⟩

/-- Of no commands: chaos. -/
theorem sConj_empty : sConj (∅ : Set (Cmd (Flagged.fails P))) = chaos := by
  refine le_antisymm (fun x hx => ?_) fun x hx => Or.inl ⟨hx, fun c hc => hc.elim⟩
  rcases mem_sConj.mp hx with ⟨hx, -⟩ | ⟨p, ⟨-, c, hc, -⟩, -⟩
  · exact hx
  · exact hc.elim

/-- Every member of `insert c S` passes through `p`, from `c` and the members of `S`. -/
private theorem passes_insert {c : Cmd (Flagged.fails P)} {p : P} (hc : Passes c.carrier p)
    (hS : ∀ d ∈ S, Passes d.carrier p) : ∀ d ∈ insert c S, Passes d.carrier p := by
  intro d hd
  rcases mem_insert_iff.mp hd with rfl | hd
  · exact hc
  · exact hS d hd

/-- **Weak conjunction of a set is `⋒` folded over it.** -/
theorem sConj_insert [LinearPrefix P] (c : Cmd (Flagged.fails P))
    (S : Set (Cmd (Flagged.fails P))) :
    sConj (insert c S) = c ⋒ sConj S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_sConj.mp hx with ⟨hch, hS⟩ | ⟨p, ⟨hP, d, hd, hab⟩, hxp⟩
    · exact mem_conj.mpr (Or.inl ⟨hS c (mem_insert c S),
        Or.inl ⟨hch, fun d hd => hS d (mem_insert_of_mem c hd)⟩⟩)
    have hPS : ∀ e ∈ S, Passes e.carrier p := fun e he => hP e (mem_insert_of_mem c he)
    rcases mem_insert_iff.mp hd with rfl | hd
    · exact mem_conj.mpr (Or.inr ⟨p, Or.inl ⟨hab, passes_sConj hPS⟩, hxp⟩)
    · exact mem_conj.mpr (Or.inr ⟨p, Or.inr ⟨hP c (mem_insert c S),
        Or.inr ⟨p, ⟨hPS, d, hd, hab⟩, le_rfl⟩⟩, hxp⟩)
  · rcases mem_conj.mp hx with ⟨hc, hS⟩ | ⟨p, ⟨hab, hP⟩ | ⟨hP, hab⟩, hxp⟩
    · rcases mem_sConj.mp hS with ⟨hch, hS⟩ | ⟨s, ⟨hPs, d, hd, hds⟩, hxs⟩
      · refine Or.inl ⟨hch, fun e he => ?_⟩
        rcases mem_insert_iff.mp he with rfl | he
        · exact hc
        · exact hS e he
      rcases le_abort_cases hxs with ⟨hxf, hxp⟩ | hsx
      · -- A failure before the abort: in every member.
        have hx' : x = ⟨x.obs, .fail⟩ := Flagged.ext rfl hxf
        refine Or.inl ⟨Or.inl (by rw [hxf]; decide), fun e he => ?_⟩
        rcases mem_insert_iff.mp he with rfl | he
        · exact hc
        · rw [hx']
          exact (hPs e he).of_prefix hxp
      · exact Or.inr ⟨s, ⟨passes_insert ((passes_of_mem hc).of_prefix hsx) hPs, d,
          mem_insert_of_mem c hd, hds⟩, hxs⟩
    · -- `c` aborts where the rest pass through.
      rcases mem_sConj.mp hP with ⟨-, hS⟩ | ⟨s, ⟨hPs, d, hd, hds⟩, hps⟩
      · exact Or.inr ⟨p, ⟨passes_insert hab.passes hS, c, mem_insert c S, hab⟩, hxp⟩
      rcases le_abort_cases hps with ⟨-, hp⟩ | hsp
      · exact Or.inr ⟨p, ⟨passes_insert hab.passes fun e he => (hPs e he).of_prefix hp, c,
          mem_insert c S, hab⟩, hxp⟩
      · exact Or.inr ⟨s, ⟨passes_insert (hab.passes.of_prefix hsp) hPs, d,
          mem_insert_of_mem c hd, hds⟩, hxp.trans (le_of_abort rfl hsp)⟩
    · -- The rest abort where `c` passes through.
      rcases mem_sConj.mp hab with ⟨hch, hS⟩ | ⟨s, ⟨hPs, d, hd, hds⟩, hps⟩
      · -- An abort that never ends is no abort: everything below it is in every member.
        have hpi : tgt p = none := hch.resolve_left fun h => h rfl
        refine Or.inl ⟨chaos.carrier.lower hxp hch, fun e he => ?_⟩
        rcases mem_insert_iff.mp he with rfl | he
        · exact e.carrier.lower (hxp.trans (le_of_tgt_none (y := ⟨p, .fail⟩) rfl hpi)) hP
        · exact e.carrier.lower hxp (hS e he)
      have hsp := prefix_of_abort_le hps
      exact Or.inr ⟨s, ⟨passes_insert (hP.of_prefix hsp) hPs, d, mem_insert_of_mem c hd, hds⟩,
        hxp.trans (le_of_abort rfl hsp)⟩

theorem sConj_singleton [LinearPrefix P] (c : Cmd (Flagged.fails P)) : sConj {c} = c := by
  rw [← insert_empty_eq, sConj_insert, sConj_empty, conj_comm, chaos_conj]

/-- Of two commands: `⋒`. -/
theorem sConj_pair [LinearPrefix P] (c d : Cmd (Flagged.fails P)) : sConj {c, d} = c ⋒ d := by
  rw [sConj_insert, sConj_singleton]

/-- Weak conjunction of a family is monotone in each member. -/
theorem sConj_range_mono {I : Type} {a b : I → Cmd (Flagged.fails P)} (h : ∀ i, a i ≤ b i) :
    sConj (range a) ≤ sConj (range b) := by
  intro x hx
  rcases mem_sConj.mp hx with ⟨hch, ha⟩ | ⟨p, ⟨hP, _, ⟨i, rfl⟩, hab⟩, hxp⟩
  · exact Or.inl ⟨hch, by rintro _ ⟨i, rfl⟩; exact h i (ha _ ⟨i, rfl⟩)⟩
  · exact Or.inr ⟨p, ⟨by rintro _ ⟨j, rfl⟩; exact h j (hP _ ⟨j, rfl⟩), b i, ⟨i, rfl⟩, h i hab⟩,
      hxp⟩

/-- Below every member, in the weak order. -/
theorem sConj_conj_of_mem [LinearPrefix P] {c : Cmd (Flagged.fails P)} (hc : c ∈ S) :
    sConj S ⋒ c = sConj S := by
  rw [conj_comm, ← sConj_insert, insert_eq_of_mem hc]

/-- Where `X`, below `c` in the weak order, passes through a point at which `c` aborts, `X`
aborts. -/
private theorem aborts_of_conj_eq {X c : Cmd (Flagged.fails P)} (h : X ⋒ c = X) {p : P}
    (hk : Key X.carrier c.carrier p) : Aborts X.carrier p := by
  rw [Aborts, ← h]
  exact mem_conj.mpr (Or.inr ⟨p, hk, le_rfl⟩)

/-- **Above everything below every member**, in the weak order: weak conjunction of a set is
the greatest lower bound. -/
theorem conj_sConj_of_forall [LinearPrefix P] [WFPrefix P] {X : Cmd (Flagged.fails P)}
    (h : ∀ c ∈ S, X ⋒ c = X) : X ⋒ sConj S = X := by
  rw [← sConj_insert]
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rcases mem_sConj.mp hx with ⟨-, hS⟩ | ⟨p, ⟨hP, d, hd, hab⟩, hxp⟩
    · exact hS X (mem_insert X S)
    refine X.carrier.lower hxp ?_
    rcases mem_insert_iff.mp hd with rfl | hd
    · exact hab
    · exact aborts_of_conj_eq (h d hd) (Or.inr ⟨hP X (mem_insert X S), hab⟩)
  -- A member not allowing `x` aborts, or makes `X` abort, at a prefix of `x` it passes through.
  have hmiss : ∀ c ∈ S, x ∉ c.carrier →
      ∃ p, Prefix p x.obs ∧ Aborts X.carrier p ∧ Passes c.carrier p := by
    intro c hc hxc
    rw [← h c hc] at hx
    rcases mem_conj.mp hx with ⟨-, hx⟩ | ⟨p, hk, hxp⟩
    · exact absurd hx hxc
    rcases le_abort_cases hxp with ⟨hxf, hxp⟩ | hpx
    · have hx' : x = ⟨x.obs, .fail⟩ := Flagged.ext rfl hxf
      exact absurd (hx' ▸ hk.passes.2.of_prefix hxp) hxc
    · exact ⟨p, hpx, hk.elim And.left fun hk' => aborts_of_conj_eq (h c hc)
        (Or.inr hk'), hk.passes.2⟩
  by_cases hall : ∀ c ∈ S, x ∈ c.carrier
  · by_cases hch : x ∈ chaos.carrier
    · refine Or.inl ⟨hch, fun e he => ?_⟩
      rcases mem_insert_iff.mp he with rfl | he
      · exact hx
      · exact hall e he
    -- An abort every member allows: `X` aborts there and all pass through.
    have hxa : x.st = .abort := of_not_not fun h => hch (Or.inl h)
    have hx' : x = ⟨x.obs, .abort⟩ := Flagged.ext rfl hxa
    refine Or.inr ⟨x.obs, ⟨passes_insert (passes_of_mem hx) fun e he => passes_of_mem (hall e he),
      X, mem_insert X S, ?_⟩, le_of_abort rfl (Prefix.refl _)⟩
    rw [Aborts, ← hx']
    exact hx
  -- The shortest prefix of `x` at which `X` aborts: every member passes through it.
  push Not at hall
  obtain ⟨c₀, hc₀, hxc₀⟩ := hall
  obtain ⟨p₀, hp₀⟩ := hmiss c₀ hc₀ hxc₀
  obtain ⟨q, ⟨hqx, hqX⟩, hmin⟩ := (WFPrefix.wf (O := O) (P := P)).has_min
    {q | Prefix q x.obs ∧ Aborts X.carrier q} ⟨p₀, hp₀.1, hp₀.2.1⟩
  refine Or.inr ⟨q, ⟨passes_insert hqX.passes fun e he => ?_, X, mem_insert X S, hqX⟩,
    le_of_abort rfl hqx⟩
  by_cases hxe : x ∈ e.carrier
  · exact (passes_of_mem hxe).of_prefix hqx
  obtain ⟨p, hpx, hpX, hpe⟩ := hmiss e he hxe
  rcases LinearPrefix.prefix_total hqx hpx with hqp | hpq
  · exact hpe.of_prefix hqp
  · by_cases hpq' : p = q
    · exact hpq' ▸ hpe
    · exact absurd ⟨hpq, hpq'⟩ (hmin p ⟨hpx, hpX⟩)

end Cmd

namespace Run

variable {L S : Type*}

/-- How many steps a run takes: infinitely many, or the length of its steps. -/
def length (r : Run L S) : WithTop ℕ :=
  match r.tail with
  | .fin xs => xs.length
  | .inf _ => ⊤

theorem length_lt_of_prefix {p q : Run L S} (h : Prefix p q) (hne : p ≠ q) :
    p.length < q.length := by
  obtain ⟨hi, ht⟩ := prefix_iff.mp h
  obtain ⟨s, xs | w⟩ := p <;> obtain ⟨u, ys | w'⟩ := q
  · have ht : xs <+: ys := ht
    have hne' : xs ≠ ys := fun e => hne (Run.ext hi (congrArg Tail.fin e))
    exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne ht.length_le fun e => hne' (ht.eq_of_length e))
  · exact WithTop.coe_lt_top _
  · exact ht.elim
  · exact absurd (Run.ext hi (congrArg Tail.inf ht)) hne

/-- Strict prefixes of runs are well-founded, by length. -/
instance instWFPrefix : WFPrefix (Run L S) :=
  ⟨Subrelation.wf (fun h => length_lt_of_prefix h.1 h.2) (InvImage.wf length wellFounded_lt)⟩

end Run

end Obs
