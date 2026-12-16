import Obs.FlagConj

/-!
# Functors of observations

A functor of pure observations (`SeqHom`) preserves where observations begin and end, the units
and concatenation. It extends to flagged observations, keeping the flags (`Flagged.map`), and
is a relabelling when it is onto the places observations begin (`Flagged.relabel`).

The hypotheses on relabellings come from two lifting properties of the functor:

* prefix lifting (`SeqHom.PrefixLift`): a prefix of the image of `p` is the image of a prefix
  of `p`;
* continuation lifting (`SeqHom.ContLift`): a continuation of the image of `p` is the image of
  a continuation of `p`.

Together they give the lifting conditions for Frobenius (`Flagged.lifts`) and `f*` commuting with
`⋒` (`Flagged.wlift`). A weak pullback of pure observations, with the lifting properties on the
legs, gives Beck–Chevalley (`Flagged.beckChevalley`).

## Main results

* `Flagged.relabel` : a functor onto the places is a relabelling of flagged observations.
* `Flagged.resp` : it respects `⊑`.
* `Flagged.lifts`, `Flagged.wlift` : with prefix and continuation lifting, it has the lifting
  conditions, and `f*` commutes with `⋒`.
* `Flagged.beckChevalley` : a weak pullback of pure observations has Beck–Chevalley.
* `Flagged.map_sq_le`, `Cmd.seq_pull_le` : any functor is lax for concatenation, so pulling back
  is lax for `⨾`.
* `Cmd.pull_seq` : with prefix lifting, and linear prefixes and left cancellation in the image,
  pulling back commutes with `⨾`, whether or not the functor is injective on places. So it does
  along a functor not onto the places (`Cmd.pullMap`, `Cmd.pullMap_seq`).
* `Flagged.map_sq`, `Cmd.push_seq` : a functor injective on places commutes with concatenation,
  and pushing forward with `⨾`.
* `Cmd.push_pull_eq_image_conj`, `Cmd.image_chaos_conj_seq` : along a functor bijective on
  places with prefix lifting, conjoining the image of the subsystem's chaos is restricting and
  including back, and so distributes over `⨾`.
-/

namespace Obs

open Set SeqObs

variable {O O' P P' : Type*} [SeqObs O P] [SeqObs O' P']

/-- A functor of pure observations: it preserves where observations begin and end, the units,
and concatenation. -/
structure SeqHom (P P' : Type*) [SeqObs O P] [SeqObs O' P'] where
  /-- The map of places. -/
  obj : O → O'
  /-- The map of observations. -/
  toFun : P → P'
  src_map (p : P) : src (toFun p) = obj (src p)
  tgt_map (p : P) : tgt (toFun p) = (tgt p).map obj
  map_unit (o : O) : toFun (unit o) = unit (obj o)
  map_cat {p q : P} : tgt p = some (src q) → toFun (cat p q) = cat (toFun p) (toFun q)

namespace SeqHom

instance : CoeFun (SeqHom P P') fun _ => P → P' := ⟨toFun⟩

variable (F : SeqHom P P')

theorem tgt_map_some {p : P} {o : O} (h : tgt p = some o) : tgt (F p) = some (F.obj o) := by
  rw [F.tgt_map, h]
  rfl

/-- A functor keeps observations infinite, and finite. -/
theorem tgt_map_none {p : P} : tgt (F p) = none ↔ tgt p = none := by
  rw [F.tgt_map, Option.map_eq_none_iff]

theorem map_prefix {p q : P} : Prefix p q → Prefix (F p) (F q) := by
  rintro (rfl | ⟨s, hs, rfl⟩)
  · exact Prefix.refl _
  exact Or.inr ⟨F s, by rw [F.tgt_map_some hs, F.src_map], (F.map_cat hs).symm⟩

theorem map_joint {p q : P} : Joint p q → Joint (F p) (F q) :=
  fun ⟨r, hp, hq⟩ => ⟨F r, F.map_prefix hp, F.map_prefix hq⟩

/-- Prefix lifting: a prefix of the image of `p` is the image of a prefix of `p`. -/
def PrefixLift : Prop := ∀ ⦃p : P⦄ ⦃q' : P'⦄, Prefix q' (F p) → ∃ q, Prefix q p ∧ F q = q'

/-- Continuation lifting: a continuation of the image of `p` is the image of a continuation of
`p`. -/
def ContLift : Prop := ∀ ⦃p : P⦄ ⦃r' : P'⦄, Prefix (F p) r' → ∃ r, Prefix p r ∧ F r = r'

variable {F} in
/-- With prefix lifting and left cancellation, a factorisation of the image of `p` is the image of
a factorisation of `p`. -/
theorem PrefixLift.factor [LeftCancel P'] (hp : F.PrefixLift) {p : P} {q r : P'}
    (hqr : tgt q = some (src r)) (h : F p = cat q r) :
    ∃ q₀ r₀, tgt q₀ = some (src r₀) ∧ cat q₀ r₀ = p ∧ F q₀ = q ∧ F r₀ = r := by
  obtain ⟨q₀, hq₀, rfl⟩ := hp (h ▸ prefix_cat hqr : Prefix q (F p))
  obtain ⟨o, ho⟩ : ∃ o, tgt q₀ = some o := by
    rw [F.tgt_map] at hqr
    obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.mp hqr
    exact ⟨o, ho⟩
  obtain ⟨r₀, hr₀, rfl⟩ := hq₀.exists_cat ho
  refine ⟨q₀, r₀, hr₀, rfl, rfl, LeftCancel.cat_left_cancel ?_ hqr ?_⟩
  · rw [F.tgt_map_some hr₀, F.src_map]
  · rw [← h, F.map_cat hr₀]

end SeqHom

theorem LinearPrefix.joint [LinearPrefix P] {p q : P} (h : Joint p q) :
    Prefix p q ∨ Prefix q p :=
  let ⟨_, hp, hq⟩ := h
  LinearPrefix.prefix_total hp hq

namespace Flagged

/-- A functor of pure observations, on flagged observations: the flags are kept. -/
def map (F : SeqHom P P') (x : Flagged P) : Flagged P' := ⟨F x.obs, x.st⟩

variable (F : SeqHom P P')

@[gcongr] theorem map_mono : Monotone (map F) := by
  intro x y h
  rcases le_iff.mp h with rfl | ⟨hx, h⟩ | ⟨hy, h⟩ | ⟨hx, hy, hj⟩ | ⟨e, hi⟩
  · exact le_rfl
  · exact le_of_fail hx (F.map_prefix h)
  · exact le_of_abort hy (F.map_prefix h)
  · exact le_of_joint hx hy (F.map_joint hj)
  · exact le_of_tgt_none (congrArg F e) (F.tgt_map_none.mpr hi)

theorem image_map_fails (hF : Function.Surjective F.obj) : map F '' fails P = fails P' := by
  ext y
  constructor
  · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
    exact ⟨F.obj o, congrArg (Flagged.mk · .fail) (F.map_unit o).symm⟩
  · rintro ⟨o', rfl⟩
    obtain ⟨o, rfl⟩ := hF o'
    exact ⟨⟨unit o, .fail⟩, ⟨o, rfl⟩, congrArg (Flagged.mk · .fail) (F.map_unit o)⟩

/-- A functor onto the places observations begin is a relabelling. -/
def relabel (hF : Function.Surjective F.obj) : Relabel (fails P) (fails P') :=
  ⟨map F, map_mono F, image_map_fails F hF⟩

theorem resp ⦃x y : Flagged P⦄ (h : WLe x y) : WLe (map F x) (map F y) := by
  rcases h with rfl | ⟨ha, hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ha, F.map_prefix hp⟩

variable {F}

/-- With prefix and continuation lifting, the functor has the lifting conditions for Frobenius
for `⋒`. -/
theorem lifts (hF : Function.Surjective F.obj) (hp : F.PrefixLift) (hc : F.ContLift) :
    (relabel F hF).Lifts where
  le a b h := by
    rcases le_iff.mp h with h | ⟨hb, h⟩ | ⟨ha, h⟩ | ⟨hb, ha, q', hbq, haq⟩ | ⟨e, hi⟩
    · exact ⟨a, le_rfl, h.symm⟩
    · obtain ⟨q, hq, hFq⟩ := hp h
      exact ⟨⟨q, .fail⟩, le_of_fail rfl hq, Flagged.ext hFq hb.symm⟩
    · obtain ⟨r, hr, hFr⟩ := hc h
      exact ⟨⟨r, b.st⟩, le_of_abort ha hr, Flagged.ext hFr rfl⟩
    · obtain ⟨r, hr, hFr⟩ := hc haq
      obtain ⟨q, hq, hFq⟩ := hp (hFr ▸ hbq)
      exact ⟨⟨q, .fail⟩, le_of_joint rfl ha ⟨r, hq, hr⟩, Flagged.ext hFq hb.symm⟩
    · refine ⟨⟨a.obs, b.st⟩, le_of_tgt_none rfl (F.tgt_map_none.mp ?_), Flagged.ext e.symm rfl⟩
      change tgt (F a.obs) = none
      rw [← show b.obs = F a.obs from e]
      exact hi
  resp := resp F
  down a b h := by
    rcases h with h | ⟨hb, h⟩
    · exact ⟨a, Or.inl rfl, h.symm⟩
    · obtain ⟨q, hq, hFq⟩ := hp h
      exact ⟨⟨q, .abort⟩, Or.inr ⟨rfl, hq⟩, Flagged.ext hFq hb.symm⟩
  up a b h := by
    rcases h with h | ⟨ha, h⟩
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨r, hr, hFr⟩ := hc h
      exact ⟨⟨r, b.st⟩, Or.inr ⟨ha, hr⟩, Flagged.ext hFr rfl⟩

/-- With prefix and continuation lifting, `f*` commutes with `⋒`. -/
theorem wlift (hp : F.PrefixLift) (hc : F.ContLift) : WLift (map F) WLe WLe := by
  intro x y z hxy hyz
  rcases hyz with rfl | ⟨hy, hyz⟩
  · exact ⟨x, x, le_rfl, hxy, WLe.refl x, hxy⟩
  obtain ⟨p', s'⟩ := y
  change s' = .abort at hy
  subst hy
  have key : ∃ q, x ≤ ⟨q, .abort⟩ ∧ F q = p' := by
    rcases le_iff.mp hxy with h | ⟨hx, h⟩ | ⟨-, h⟩ | ⟨hx, -, t, hxt, hyt⟩ | ⟨e, -⟩
    · exact ⟨x.obs, le_of_abort rfl (Prefix.refl _), congrArg Flagged.obs h⟩
    · obtain ⟨q, hq, hFq⟩ := hc h
      exact ⟨q, le_of_fail hx hq, hFq⟩
    · obtain ⟨q, hq, hFq⟩ := hp h
      exact ⟨q, le_of_abort rfl hq, hFq⟩
    · obtain ⟨r, hr, hFr⟩ := hc hxt
      obtain ⟨q, hq, hFq⟩ := hp (hFr ▸ hyt)
      exact ⟨q, le_of_joint hx rfl ⟨r, hr, hq⟩, hFq⟩
    · exact ⟨x.obs, le_of_abort rfl (Prefix.refl _), e⟩
  obtain ⟨q, hxq, hFq⟩ := key
  obtain ⟨r, hr, hFr⟩ := hc (hFq ▸ hyz : Prefix (F q) z.obs)
  exact ⟨⟨q, .abort⟩, ⟨r, z.st⟩, hxq, le_of_eq (Flagged.ext hFq rfl), Or.inr ⟨rfl, hr⟩,
    le_of_eq (Flagged.ext hFr rfl)⟩

/-- A functor injective on places commutes with concatenation of flagged observations. -/
theorem map_sq (hF : Function.Injective F.obj) (x y : Flagged P) :
    map F (sq x y) = sq (map F x) (map F y) := by
  obtain ⟨p, _ | _ | _⟩ := x
  · rfl
  · rfl
  by_cases h : tgt p = src y.obs
  · have h' : tgt (F p) = src (map F y).obs := by
      change tgt (F p) = src (F y.obs)
      rw [F.tgt_map_some h, F.src_map]
    rw [sq_done_pos h]
    change (⟨F (cat p y.obs), y.st⟩ : Flagged P') = sq ⟨F p, .done⟩ (map F y)
    rw [sq_done_pos h', F.map_cat h]
    rfl
  · have h' : tgt (F p) ≠ src (map F y).obs := fun e => h (by
      change tgt (F p) = some (src (F y.obs)) at e
      rw [F.tgt_map, F.src_map] at e
      obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.mp e
      rw [ho, hF e])
    rw [sq_done_neg h]
    change (⟨F p, .fail⟩ : Flagged P') = sq ⟨F p, .done⟩ (map F y)
    rw [sq_done_neg h']

/-- Any functor is lax for concatenation: a failure at a junction may become a continuation once
places are identified, and a failure is below its continuations. -/
theorem map_sq_le (F : SeqHom P P') (x y : Flagged P) :
    map F (sq x y) ≤ sq (map F x) (map F y) := by
  obtain ⟨p, _ | _ | _⟩ := x
  · exact le_rfl
  · exact le_rfl
  by_cases h : tgt p = src y.obs
  · have h' : tgt (F p) = src (map F y).obs := by
      change tgt (F p) = src (F y.obs)
      rw [F.tgt_map_some h, F.src_map]
    rw [sq_done_pos h]
    change (⟨F (cat p y.obs), y.st⟩ : Flagged P') ≤ sq ⟨F p, .done⟩ (map F y)
    rw [sq_done_pos h', F.map_cat h]
    exact le_rfl
  · rw [sq_done_neg h]
    change (⟨F p, .fail⟩ : Flagged P') ≤ sq ⟨F p, .done⟩ (map F y)
    by_cases h' : tgt (F p) = src (map F y).obs
    · rw [sq_done_pos h']
      exact le_of_fail rfl (prefix_cat h')
    · rw [sq_done_neg h']

/-- Below an image that does not terminate, an observation is below one that does not terminate,
with image below it. -/
theorem exists_le_not_done {x : Flagged P} {y : Flagged P'} (h : map F x ≤ y)
    (hy : y.st ≠ .done) : ∃ a, x ≤ a ∧ a.st ≠ .done ∧ map F a ≤ y := by
  by_cases hx : x.st = .done
  · rcases le_iff.mp h with e | ⟨hs, -⟩ | ⟨ha, hp⟩ | ⟨hs, -⟩ | ⟨e, hi⟩
    · exact absurd ((congrArg Flagged.st e).symm.trans hx) hy
    · exact absurd (hs.symm.trans hx) (by decide)
    · exact ⟨⟨x.obs, .abort⟩, le_of_abort rfl (Prefix.refl _), (by intro h; cases h),
        le_of_abort ha hp⟩
    · exact absurd (hs.symm.trans hx) (by decide)
    · exact ⟨⟨x.obs, .abort⟩, le_of_abort rfl (Prefix.refl _), (by intro h; cases h),
        le_of_tgt_none e hi⟩
  · exact ⟨x, le_rfl, hx, h⟩

variable {O₁ O₂ O₃ P₁ P₂ P₃ : Type*} [SeqObs O₁ P₁] [SeqObs O₂ P₂] [SeqObs O₃ P₃]

/-- A weak pullback of pure observations has Beck–Chevalley, given prefix lifting on the legs
into the corner and continuation lifting on `f'`, with linear prefixes in the corner. -/
theorem beckChevalley [LinearPrefix P] {f : SeqHom P₁ P} {g : SeqHom P₂ P} {f' : SeqHom P₃ P₂}
    {g' : SeqHom P₃ P₁} (hpb : ∀ a z, f a = g z → ∃ p, g' p = a ∧ f' p = z)
    (hf : f.PrefixLift) (hg : g.PrefixLift) (hf' : f'.ContLift) :
    BeckChevalley (map f) (map g) (map f') (map g') := by
  intro z a h
  have fail_case (hz : z.st = .fail) (h : Prefix (g z.obs) (f a.obs)) :
      ∃ p, map g' p ≤ a ∧ z ≤ map f' p := by
    obtain ⟨q, hq, hfq⟩ := hf h
    obtain ⟨p, hgp, hfp⟩ := hpb q z.obs hfq
    exact ⟨⟨p, .fail⟩, le_of_fail rfl (show Prefix (g' p) a.obs by rw [hgp]; exact hq),
      le_of_eq (Flagged.ext hfp.symm hz)⟩
  have abort_case (ha : a.st = .abort) (h : Prefix (f a.obs) (g z.obs)) :
      ∃ p, map g' p ≤ a ∧ z ≤ map f' p := by
    obtain ⟨z₁, hz₁, hgz⟩ := hg h
    obtain ⟨p₁, hgp, hfp⟩ := hpb a.obs z₁ hgz.symm
    obtain ⟨p, hp, hfp'⟩ := hf' (hfp ▸ hz₁ : Prefix (f' p₁) z.obs)
    refine ⟨⟨p, z.st⟩, le_of_abort ha ?_, le_of_eq (Flagged.ext hfp'.symm rfl)⟩
    rw [← hgp]
    exact g'.map_prefix hp
  rcases le_iff.mp h with h | ⟨hz, h⟩ | ⟨ha, h⟩ | ⟨hz, ha, hj⟩ | ⟨e, hi⟩
  · obtain ⟨p, hgp, hfp⟩ := hpb a.obs z.obs (congrArg Flagged.obs h).symm
    exact ⟨⟨p, a.st⟩, le_of_eq (Flagged.ext hgp rfl),
      le_of_eq (Flagged.ext hfp.symm (congrArg Flagged.st h : z.st = a.st))⟩
  · exact fail_case hz h
  · exact abort_case ha h
  · exact (LinearPrefix.joint hj).elim (fail_case hz) (abort_case ha)
  · obtain ⟨p, hgp, hfp⟩ := hpb a.obs z.obs e.symm
    exact ⟨⟨p, a.st⟩, le_of_eq (Flagged.ext hgp rfl),
      le_of_tgt_none hfp.symm (g.tgt_map_none.mp hi)⟩

end Flagged

namespace Cmd

open Flagged

variable {F : SeqHom P P'} (hF : Function.Surjective F.obj) (hi : Function.Injective F.obj)

/-- Relabelling onto the places pushes abort to abort: an abort at the start is above
everything from there. -/
theorem push_relabel_top : push (relabel F hF) ⊤ = ⊤ := by
  refine top_le_iff.mp fun y _ => ?_
  obtain ⟨o, ho⟩ := hF (src y.obs)
  refine mem_push.mpr ⟨⟨unit o, .abort⟩, LowerSet.mem_top, le_of_abort rfl ?_⟩
  change Prefix (F (unit o)) y.obs
  rw [F.map_unit, ho]
  exact unit_prefix _

/-- Pull back along a functor, not necessarily onto the places. Along one onto the places this
is pulling back along its relabelling (`Cmd.pull_relabel`). -/
def pullMap (F : SeqHom P P') (d : Cmd (Flagged.fails P')) : Cmd (Flagged.fails P) :=
  ⟨Obs.pull (map F) (map_mono F) d.carrier, by
    rintro _ ⟨o, rfl⟩
    have e : map F ⟨unit o, .fail⟩ = ⟨unit (F.obj o), .fail⟩ := Flagged.ext (F.map_unit o) rfl
    change map F ⟨unit o, .fail⟩ ∈ d.carrier
    exact e ▸ d.fails ⟨F.obj o, rfl⟩⟩

theorem mem_pullMap {d : Cmd (Flagged.fails P')} {x : Flagged P} :
    x ∈ (pullMap F d).carrier ↔ map F x ∈ d.carrier :=
  Iff.rfl

theorem pull_relabel (d : Cmd (Flagged.fails P')) : pull (relabel F hF) d = pullMap F d := rfl

/-- Pulling back along a functor is lax for `⨾`. -/
theorem seq_pullMap_le (c d : Cmd (Flagged.fails P')) :
    pullMap F c ⨾ pullMap F d ≤ pullMap F (c ⨾ d) := by
  intro x hx
  obtain ⟨a, ha, b, hb, hx⟩ := mem_seq.mp hx
  exact mem_seq.mpr ⟨map F a, ha, map F b, hb, (map_mono F hx).trans (map_sq_le F a b)⟩

/-- With prefix lifting, and linear prefixes and left cancellation in the image, pulling back
along a functor commutes with `⨾`: a run whose image splits splits where its image does.
The functor need not be injective on places. -/
theorem pullMap_seq [LinearPrefix P'] [LeftCancel P'] (hp : F.PrefixLift)
    (c d : Cmd (Flagged.fails P')) :
    pullMap F (c ⨾ d) = pullMap F c ⨾ pullMap F d := by
  refine le_antisymm (fun x hx => ?_) (seq_pullMap_le c d)
  obtain ⟨a, ha, b, hb, hle⟩ := mem_seq.mp (show map F x ∈ (c ⨾ d).carrier from hx)
  -- An observation below one in `pull c` that does not terminate is in the composite.
  have stop : ∀ a' : Flagged P, map F a' ∈ c.carrier → a'.st ≠ .done → x ≤ a' →
      x ∈ (pullMap F c ⨾ pullMap F d).carrier := fun a' ha' hs hxa =>
    mem_seq.mpr ⟨a', ha', ⟨unit (src x.obs), .fail⟩, (pullMap F d).fails ⟨_, rfl⟩,
      by rw [sq_of_ne_done hs]; exact hxa⟩
  have stop' : ∀ y : Flagged P', y ∈ c.carrier → y.st ≠ .done → map F x ≤ y →
      x ∈ (pullMap F c ⨾ pullMap F d).carrier := fun y hy hs h => by
    obtain ⟨a', hxa, has, hay⟩ := exists_le_not_done h hs
    exact stop a' (c.carrier.lower hay hy) has hxa
  obtain ⟨q, _ | _ | _⟩ := a
  · exact stop' _ ha (by intro h; cases h) (hle.trans_eq (sq_of_ne_done (by intro h; cases h) b))
  · exact stop' _ ha (by intro h; cases h) (hle.trans_eq (sq_of_ne_done (by intro h; cases h) b))
  by_cases hqb : tgt q = src b.obs
  swap
  · rw [sq_done_neg hqb] at hle
    obtain ⟨a', hxa, has, hay⟩ := exists_le_not_done hle (by intro h; cases h)
    exact stop a' (c.carrier.lower (hay.trans (le_of_fail rfl (Prefix.refl q))) ha) has hxa
  obtain ⟨r, t⟩ := b
  obtain ⟨p, s⟩ := x
  change tgt q = src r at hqb
  rw [sq_done_pos hqb] at hle
  change (⟨F p, s⟩ : Flagged P') ≤ ⟨cat q r, t⟩ at hle
  -- Split the run where its image splits, at the end of `q`.
  have split : ∀ {m : P'}, tgt q = some (src m) → F p = cat q m →
      ∃ q₀ r₀, tgt q₀ = some (src r₀) ∧ cat q₀ r₀ = p ∧ map F ⟨q₀, .done⟩ ∈ c.carrier ∧
        F r₀ = m :=
    fun hm e => by
      obtain ⟨q₀, r₀, h₀, rfl, hq₀, hr₀⟩ := hp.factor hm e
      refine ⟨q₀, r₀, h₀, rfl, ?_, hr₀⟩
      rw [show map F ⟨q₀, .done⟩ = ⟨q, .done⟩ from Flagged.ext hq₀ rfl]
      exact ha
  have hfail : s = .fail → Prefix (F p) (cat q r) →
      (⟨p, s⟩ : Flagged P) ∈ (pullMap F c ⨾ pullMap F d).carrier := by
    intro hs hpre
    rcases LinearPrefix.prefix_total hpre (prefix_cat hqb) with h | h
    · exact stop ⟨p, s⟩ (c.carrier.lower (le_of_fail (y := (⟨q, .done⟩ : Flagged P')) hs h) ha)
        (by subst hs; intro h; cases h) le_rfl
    · obtain ⟨m, hm, e⟩ := h.exists_cat hqb
      obtain ⟨q₀, r₀, h₀, rfl, hq₀, hr₀⟩ := split hm e.symm
      refine mem_seq.mpr ⟨⟨q₀, .done⟩, hq₀, ⟨r₀, .fail⟩,
        d.carrier.lower (le_of_fail rfl ?_) hb, ?_⟩
      · change Prefix (F r₀) r
        rw [hr₀]
        exact prefix_of_prefix_cat hm hqb (e ▸ hpre)
      · rw [sq_done_pos h₀, hs]
  -- The image splits exactly where `q` ends.
  have hexact : F p = cat q r → (⟨p, s⟩ : Flagged P) ≤ ⟨p, t⟩ →
      (⟨p, s⟩ : Flagged P) ∈ (pullMap F c ⨾ pullMap F d).carrier := by
    intro e hst
    obtain ⟨q₀, r₀, h₀, rfl, hq₀, hr₀⟩ := split hqb e
    refine mem_seq.mpr ⟨⟨q₀, .done⟩, hq₀, ⟨r₀, t⟩, ?_, ?_⟩
    · change map F ⟨r₀, t⟩ ∈ d.carrier
      rw [show map F ⟨r₀, t⟩ = ⟨r, t⟩ from Flagged.ext hr₀ rfl]
      exact hb
    · rw [sq_done_pos h₀]
      exact hst
  have habort : t = .abort → Prefix (cat q r) (F p) →
      (⟨p, s⟩ : Flagged P) ∈ (pullMap F c ⨾ pullMap F d).carrier := by
    rintro rfl (e | ⟨w, hw, e⟩)
    · exact hexact e.symm (le_of_abort rfl (Prefix.refl _))
    rw [tgt_cat hqb] at hw
    have hrw : tgt q = src (cat r w) := by rw [src_cat hw, hqb]
    obtain ⟨q₀, r₁, h₀, rfl, hq₀, hr₁⟩ := split hrw (by rw [← e, cat_assoc hqb hw])
    refine mem_seq.mpr ⟨⟨q₀, .done⟩, hq₀, ⟨r₁, .abort⟩,
      d.carrier.lower (le_of_abort rfl ?_) hb, ?_⟩
    · change Prefix r (F r₁)
      rw [hr₁]
      exact prefix_cat hw
    · rw [sq_done_pos h₀]
      exact le_of_abort rfl (Prefix.refl _)
  rcases le_iff.mp hle with e | ⟨hs, h⟩ | ⟨ht, h⟩ | ⟨hs, ht, hj⟩ | ⟨e, hi⟩
  · exact hexact (congrArg Flagged.obs e) (le_of_eq (by rw [show s = t from congrArg Flagged.st e]))
  · exact hfail hs h
  · exact habort ht h
  · exact (LinearPrefix.joint hj).elim (hfail hs) (habort ht)
  · exact hexact e (le_of_tgt_none rfl (F.tgt_map_none.mp hi))

/-- Relabelling along a functor is lax for `⨾` backwards. -/
theorem seq_pull_le (c d : Cmd (Flagged.fails P')) :
    pull (relabel F hF) c ⨾ pull (relabel F hF) d ≤ pull (relabel F hF) (c ⨾ d) :=
  seq_pullMap_le c d

/-- With prefix lifting, and linear prefixes and left cancellation in the image, relabelling
along a functor commutes with `⨾` backwards. -/
theorem pull_seq [LinearPrefix P'] [LeftCancel P'] (hp : F.PrefixLift)
    (c d : Cmd (Flagged.fails P')) :
    pull (relabel F hF) (c ⨾ d) = pull (relabel F hF) c ⨾ pull (relabel F hF) d :=
  pullMap_seq hp c d

include hi

/-- Relabelling along a functor is at least a homomorphism for `⨾` forwards. -/
theorem push_seq_le (c d : Cmd (Flagged.fails P)) :
    push (relabel F hF) c ⨾ push (relabel F hF) d ≤ push (relabel F hF) (c ⨾ d) := by
  intro x hx
  obtain ⟨a', ha', b', hb', hx⟩ := mem_seq.mp hx
  obtain ⟨a, ha, haa⟩ := mem_push.mp ha'
  obtain ⟨b, hb, hbb⟩ := mem_push.mp hb'
  refine mem_push.mpr ⟨sq a b, mem_seq.mpr ⟨a, ha, b, hb, le_rfl⟩, ?_⟩
  rw [show relabel F hF (sq a b) = sq (map F a) (map F b) from map_sq hi a b]
  exact hx.trans ((sq_mono_left _ haa).trans (sq_mono_right _ hbb))

/-- So relabelling along a functor commutes with `⨾` forwards. -/
theorem push_seq (c d : Cmd (Flagged.fails P)) :
    push (relabel F hF) (c ⨾ d) = push (relabel F hF) c ⨾ push (relabel F hF) d := by
  refine le_antisymm (fun x hx => ?_) (push_seq_le hF hi c d)
  obtain ⟨y, hy, hxy⟩ := mem_push.mp hx
  obtain ⟨a, ha, b, hb, hyab⟩ := mem_seq.mp hy
  refine mem_seq.mpr ⟨map F a, mem_push.mpr ⟨a, ha, le_rfl⟩, map F b,
    mem_push.mpr ⟨b, hb, le_rfl⟩, ?_⟩
  rw [← map_sq hi a b]
  exact hxy.trans (map_mono F hyab)

end Cmd

/-! ### The image of a subsystem

A functor bijective on places and lifting prefixes includes a subsystem: its observations are
some of the target's, closed under prefixes. Everything the subsystem does without aborting,
pushed forward, is a command `G` of the target, and conjoining `G` is restricting to the
subsystem and including back (`push_pull_eq_image_conj`). This is Frobenius from prefix lifting
alone: continuation lifting fails for an inclusion, since an abort sits above runs that leave
the subsystem, but the subsystem's chaos has no finite aborts. Restricting and including both
preserve `⨾`, so `G` distributes over `⨾` (`image_chaos_conj_seq`). -/

namespace Cmd

open Flagged

/-- Below the image of an observation that does not abort, an observation is the image of one
below it. -/
theorem exists_map_of_le_map {F : SeqHom P P'} (hp : F.PrefixLift) {x : Flagged P'}
    {a : Flagged P} (ha : a ∈ (chaos : Cmd (Flagged.fails P)).carrier) (h : x ≤ map F a) :
    ∃ x', x' ≤ a ∧ map F x' = x := by
  have hnone : a.st = .abort → tgt (F a.obs) = none := fun e =>
    F.tgt_map_none.mpr (ha.resolve_left (not_not.mpr e))
  have viaPrefix (hs : x.st = .fail) (hpx : Prefix x.obs (F a.obs)) :
      ∃ x', x' ≤ a ∧ map F x' = x := by
    obtain ⟨q, hq, hFq⟩ := hp hpx
    exact ⟨⟨q, .fail⟩, le_of_fail rfl hq, Flagged.ext hFq hs.symm⟩
  rcases le_iff.mp h with e | ⟨hs, hpx⟩ | ⟨hab, hpre⟩ | ⟨hs, hab, r, hxr, har⟩ | ⟨e, hi⟩
  · exact ⟨a, le_rfl, e.symm⟩
  · exact viaPrefix hs hpx
  · have e := hpre.eq_of_tgt_none (hnone hab)
    exact ⟨⟨a.obs, x.st⟩, le_of_tgt_none rfl (F.tgt_map_none.mp (hnone hab)),
      Flagged.ext e rfl⟩
  · exact viaPrefix hs (har.eq_of_tgt_none (hnone hab) ▸ hxr)
  · have e' : F a.obs = x.obs := e.symm
    exact ⟨⟨a.obs, x.st⟩, le_of_tgt_none rfl (F.tgt_map_none.mp (by rw [e']; exact hi)),
      Flagged.ext e' rfl⟩

variable {F : SeqHom P P'} (hF : Function.Surjective F.obj)

/-- Conjoining the image of a subsystem's chaos is restricting to the subsystem and including
back. -/
theorem push_pull_eq_image_conj (hp : F.PrefixLift) (c : Cmd (Flagged.fails P')) :
    push (relabel F hF) (pull (relabel F hF) c) = push (relabel F hF) chaos ⋒ c := by
  set G := push (relabel F hF) (chaos : Cmd (Flagged.fails P))
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨y, hy, hxy⟩ := mem_push.mp hx
    change map F y ∈ c.carrier at hy
    refine (G ⋒ c).carrier.lower hxy ?_
    change map F y ∈ (G ⋒ c).carrier
    by_cases hya : y.st = .abort ∧ tgt y.obs ≠ none
    · -- An abort of the subsystem, which the subsystem's chaos passes through.
      have hye : map F y = ⟨F y.obs, .abort⟩ := Flagged.ext rfl hya.1
      have hpass : Passes G.carrier (F y.obs) :=
        mem_push.mpr ⟨⟨y.obs, .fail⟩, Or.inl (show Status.fail ≠ Status.abort by decide), le_rfl⟩
      rw [hye] at hy ⊢
      exact mem_conj.mpr (Or.inr ⟨_, Or.inr ⟨hpass, hy⟩, le_rfl⟩)
    · have hyc : y ∈ (chaos : Cmd (Flagged.fails P)).carrier := by
        by_cases e : y.st = .abort
        · exact Or.inr (not_not.mp fun h => hya ⟨e, h⟩)
        · exact Or.inl e
      exact mem_conj.mpr (Or.inl ⟨mem_push.mpr ⟨y, hyc, le_rfl⟩, hy⟩)
  · rcases mem_conj.mp hx with ⟨hG, hc⟩ | ⟨p, hk, hxp⟩
    · obtain ⟨a, ha, hxa⟩ := mem_push.mp hG
      obtain ⟨x', -, rfl⟩ := exists_map_of_le_map hp ha hxa
      exact mem_push.mpr ⟨x', hc, le_rfl⟩
    · rcases hk with ⟨habG, hpc⟩ | ⟨hpG, habc⟩
      · -- The image aborts only where it never ends.
        obtain ⟨a, ha, hle⟩ := mem_push.mp habG
        obtain ⟨x', hx'a, hmap⟩ := exists_map_of_le_map hp ha hle
        have hx'c : x' ∈ (chaos : Cmd (Flagged.fails P)).carrier :=
          (chaos : Cmd (Flagged.fails P)).carrier.lower hx'a ha
        have hst : x'.st = .abort := congrArg Flagged.st hmap
        have htp : tgt p = none := by
          have := F.tgt_map_none.mpr (hx'c.resolve_left (not_not.mpr hst))
          rwa [show F x'.obs = p from congrArg Flagged.obs hmap] at this
        have hpc' : (⟨p, .abort⟩ : Flagged P') ∈ c.carrier :=
          c.carrier.lower (le_of_tgt_none (x := ⟨p, .abort⟩) (y := ⟨p, .fail⟩) rfl htp) hpc
        refine mem_push.mpr ⟨x', ?_, hxp.trans hmap.ge⟩
        change map F x' ∈ c.carrier
        rwa [hmap]
      · -- An abort of `c` inside the subsystem.
        obtain ⟨a, ha, hle⟩ := mem_push.mp hpG
        obtain ⟨x', -, hmap⟩ := exists_map_of_le_map hp ha hle
        have hpo : F x'.obs = p := congrArg Flagged.obs hmap
        refine mem_push.mpr ⟨⟨x'.obs, .abort⟩, ?_, ?_⟩
        · change (⟨F x'.obs, .abort⟩ : Flagged P') ∈ c.carrier
          rwa [hpo]
        · change x ≤ ⟨F x'.obs, .abort⟩
          rwa [hpo]

/-- The image of a subsystem's chaos distributes over `⨾`: restricting to the subsystem and
including back each preserve `⨾`. -/
theorem image_chaos_conj_seq [LinearPrefix P'] [LeftCancel P'] (hi : Function.Injective F.obj)
    (hp : F.PrefixLift) (c d : Cmd (Flagged.fails P')) :
    push (relabel F hF) chaos ⋒ (c ⨾ d) =
      (push (relabel F hF) chaos ⋒ c) ⨾ (push (relabel F hF) chaos ⋒ d) := by
  rw [← push_pull_eq_image_conj hF hp, ← push_pull_eq_image_conj hF hp,
    ← push_pull_eq_image_conj hF hp, pull_seq hF hp, push_seq hF hi]

end Cmd

end Obs
