import Obs.Tests

/-!
# Pushing and pulling along functors not onto the places

A relabelling (`Relabel`) takes immediate failures onto immediate failures, so it needs the
functor of observations onto the places they begin. Along a functor `F` that is not onto, such
as the inclusion of a subset of states, pulling back still gives a command (`Cmd.pullMap`), and
pushing forward does once magic is added at the places outside the image (`Cmd.pushMap`). They
are still adjoint (`Cmd.gc_pushMap_pullMap`).

Frobenius for `⋒`, `∃_F (c ⋒ F* d) = ∃_F c ⋒ d`, then fails in exactly one way: `d` may abort
immediately at a place outside the image. Abort annihilates under `⋒`, so the right side
aborts there, while the left side has only the added magic there. Everything else carries over,
with only prefix lifting and linear prefixes: no continuation lifting is needed, because an
abort of `c` absorbs whatever `d` does after leaving the image.

So Frobenius holds exactly when `d` does not abort immediately outside the image
(`Cmd.pushMap_conj_pullMap_iff`), in particular when `d` starts with a test inside the image
(`Cmd.pushMap_conj_pullMap_test_seq`).

## Main results

* `Cmd.gc_pushMap_pullMap` : `∃_F ⊣ F*` along any functor.
* `Cmd.pushMap_conj_pullMap_le` : one half of Frobenius, always.
* `Cmd.mem_pushMap_conj` : the other half, up to immediate aborts of `d` outside the image.
* `Cmd.pushMap_conj_pullMap_iff` : Frobenius holds exactly when `d` has no such abort.
* `Cmd.pushMap_conj_pullMap_test_seq` : so it holds under a leading test inside the image.
* `Cmd.pullMap_conj` : pulling back commutes with `⋒`, with prefix lifting alone.
* `IndexedObs.incl_frobenius_test_seq`, `IndexedObs.incl_frobenius_top_ne` : for the inclusion
  of a subset of states, it holds under a test for the subset, and fails without one.
-/

namespace Obs

open Set SeqObs Flagged

variable {O O' P P' : Type*} [SeqObs O P] [SeqObs O' P'] (F : SeqHom P P')

namespace Cmd

/-- Push forward along a functor, not necessarily onto the places: the image, with magic added
at the places outside it. -/
def pushMap (c : Cmd (Flagged.fails P)) : Cmd (Flagged.fails P') :=
  ⟨Obs.push (map F) c.carrier ⊔ lowerClosure (Flagged.fails P'),
    fun _ hz => LowerSet.mem_sup_iff.mpr (Or.inr (subset_lowerClosure hz))⟩

variable {F}

theorem mem_pushMap {c : Cmd (Flagged.fails P)} {x : Flagged P'} :
    x ∈ (pushMap F c).carrier ↔
      (∃ a ∈ c.carrier, x ≤ map F a) ∨ x ∈ lowerClosure (Flagged.fails P') :=
  LowerSet.mem_sup_iff.trans (or_congr_left mem_push)

variable (F)

/-- `∃_F ⊣ F*`, along any functor. -/
theorem gc_pushMap_pullMap : GaloisConnection (pushMap F) (pullMap F) := fun c d =>
  ⟨fun h => (Obs.gc_push_pull (map_mono F) c.carrier d.carrier).mp (le_sup_left.trans h),
    fun h => sup_le ((Obs.gc_push_pull (map_mono F) c.carrier d.carrier).mpr h)
      (lowerClosure_le.mpr d.fails)⟩

/-- One half of Frobenius for `⋒` holds along any functor. -/
theorem pushMap_conj_pullMap_le (c : Cmd (Flagged.fails P)) (d : Cmd (Flagged.fails P')) :
    pushMap F (c ⋒ pullMap F d) ≤ pushMap F c ⋒ d := by
  refine sup_le ?_ (lowerClosure_le.mpr (pushMap F c ⋒ d).fails)
  rw [carrier_conj, carrier_conj]
  exact (push_wconj_le (map_mono F) (resp F) _ _).trans
    (wconj_mono le_sup_left ((Obs.gc_push_pull (map_mono F)).l_u_le _))

variable {F}

/-- An abort of `c` where `d` passes is in `c ⋒ F* d`. -/
theorem mem_conj_pullMap_of_abort {c : Cmd (Flagged.fails P)} {d : Cmd (Flagged.fails P')}
    {a : Flagged P} (ha : a ∈ c.carrier) (hs : a.st = .abort)
    (hd : (⟨F a.obs, .fail⟩ : Flagged P') ∈ d.carrier) : a ∈ (c ⋒ pullMap F d).carrier := by
  rw [carrier_conj]
  exact mem_wconj_iff.mpr ⟨a, le_rfl, Or.inl ⟨ha, ⟨a.obs, .fail⟩, hd, Or.inr ⟨hs, Prefix.refl _⟩⟩⟩

theorem mem_conj_pullMap_of_mem {c : Cmd (Flagged.fails P)} {d : Cmd (Flagged.fails P')}
    {a : Flagged P} (ha : a ∈ c.carrier) (hd : map F a ∈ d.carrier) :
    a ∈ (c ⋒ pullMap F d).carrier := by
  rw [carrier_conj]
  exact inf_le_wconj WLe.refl _ _ ⟨ha, hd⟩

/-- What is below the image of `a`, and either allowed by `d` or an abort where `d` passes, is
below the image of something in `c ⋒ F* d`. -/
theorem exists_of_le_map [LinearPrefix P'] (hp : F.PrefixLift) {c : Cmd (Flagged.fails P)}
    {d : Cmd (Flagged.fails P')} {a : Flagged P} {y : Flagged P'} (ha : a ∈ c.carrier)
    (hya : y ≤ map F a) (hpass : (⟨y.obs, .fail⟩ : Flagged P') ∈ d.carrier)
    (hy : y ∈ d.carrier ∨ y.st = .abort) :
    ∃ w ∈ (c ⋒ pullMap F d).carrier, y ≤ map F w := by
  -- `a` aborts at a prefix of `y`, so it aborts where `d` passes.
  have habort (hs : a.st = .abort) (h : Prefix (F a.obs) y.obs) :
      ∃ w ∈ (c ⋒ pullMap F d).carrier, y ≤ map F w :=
    ⟨a, mem_conj_pullMap_of_abort ha hs
      (d.carrier.lower (le_of_fail (y := ⟨y.obs, .fail⟩) rfl h) hpass), hya⟩
  -- `y` fails at a prefix of the image of `a`, so it is the image of a prefix of `a`.
  have hprefix (hs : y.st = .fail) (h : Prefix y.obs (F a.obs)) :
      ∃ w ∈ (c ⋒ pullMap F d).carrier, y ≤ map F w := by
    obtain ⟨q, hq, hFq⟩ := hp h
    have e : map F ⟨q, .fail⟩ = y := Flagged.ext hFq hs.symm
    refine ⟨⟨q, .fail⟩, mem_conj_pullMap_of_mem (c.carrier.lower (le_of_fail rfl hq) ha) ?_,
      e.ge⟩
    rw [e]
    exact hy.resolve_right (by rw [hs]; decide)
  rcases le_iff.mp hya with e | ⟨hs, h⟩ | ⟨hs, h⟩ | ⟨hs, hs', hj⟩ | ⟨e, hi⟩
  · rcases hy with hy | hs
    · exact ⟨a, mem_conj_pullMap_of_mem ha (e ▸ hy), e.le⟩
    · exact habort (e ▸ hs : (map F a).st = .abort) (e ▸ Prefix.refl _)
  · exact hprefix hs h
  · exact habort hs h
  · rcases LinearPrefix.joint hj with h | h
    · exact hprefix hs h
    · exact habort hs' h
  · refine ⟨a, mem_conj_pullMap_of_mem ha (d.carrier.lower ?_ hpass), hya⟩
    exact le_of_tgt_none (e.symm : (map F a).obs = y.obs) (e ▸ hi)

/-- An abort of `d` at a prefix of something below the image of `a` is below the image of
something in `c ⋒ F* d`. -/
theorem exists_of_abort_prefix [LinearPrefix P'] (hp : F.PrefixLift) {c : Cmd (Flagged.fails P)}
    {d : Cmd (Flagged.fails P')} {a : Flagged P} {y z : Flagged P'} (ha : a ∈ c.carrier)
    (hy : y ∈ d.carrier) (hs : y.st = .abort) (hyz : Prefix y.obs z.obs) (hza : z ≤ map F a) :
    ∃ w ∈ (c ⋒ pullMap F d).carrier, y ≤ map F w := by
  -- `y` aborts at a prefix of the image of `a`: the image of an abort `⊑`-below `a`.
  have hprefix (h : Prefix y.obs (F a.obs)) :
      ∃ w ∈ (c ⋒ pullMap F d).carrier, y ≤ map F w := by
    obtain ⟨q, hq, hFq⟩ := hp h
    have e : map F ⟨q, .abort⟩ = y := Flagged.ext hFq hs.symm
    refine ⟨⟨q, .abort⟩, ?_, e.ge⟩
    rw [carrier_conj]
    exact mem_wconj_iff.mpr ⟨_, le_rfl, Or.inr ⟨⟨a, ha, Or.inr ⟨rfl, hq⟩⟩,
      show map F ⟨q, .abort⟩ ∈ d.carrier from e ▸ hy⟩⟩
  -- `a` aborts at a prefix of `y`: it is above `y`, and aborts where `d` passes.
  have habort (ha' : a.st = .abort) (h : Prefix (F a.obs) y.obs) :
      ∃ w ∈ (c ⋒ pullMap F d).carrier, y ≤ map F w :=
    ⟨a, mem_conj_pullMap_of_abort ha ha' (d.carrier.lower (le_of_fail rfl h) hy),
      le_of_abort ha' h⟩
  rcases le_iff.mp hza with e | ⟨-, h⟩ | ⟨ha', h⟩ | ⟨-, ha', hj⟩ | ⟨e, -⟩
  · subst e
    exact hprefix hyz
  · exact hprefix (hyz.trans h)
  · rcases LinearPrefix.prefix_total hyz h with h' | h'
    · exact hprefix h'
    · exact habort ha' h'
  · rcases LinearPrefix.joint hj with h | h
    · exact hprefix (hyz.trans h)
    · rcases LinearPrefix.prefix_total hyz h with h' | h'
      · exact hprefix h'
      · exact habort ha' h'
  · exact hprefix (show Prefix y.obs (map F a).obs from e ▸ hyz)

/-- An observation below an immediate failure fails immediately there. -/
theorem prefix_unit_of_mem_bot {z : Flagged P'} (hz : z ∈ lowerClosure (Flagged.fails P')) :
    ∃ o, Prefix z.obs (unit o) ∧ z.st = .fail := by
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp hz
  rcases le_iff.mp hle with e | ⟨hs, h⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
  · exact ⟨o, e ▸ Prefix.refl _, e ▸ rfl⟩
  · exact ⟨o, h, hs⟩
  · cases e
  · cases e
  · rw [e] at hi
    simp [tgt_unit] at hi

variable [LinearPrefix P']

/-- The other half of Frobenius for `⋒`, up to the immediate aborts of `d` outside the image of
`F`. -/
theorem mem_pushMap_conj (hp : F.PrefixLift) {c : Cmd (Flagged.fails P)}
    {d : Cmd (Flagged.fails P')} {x : Flagged P'} (hx : x ∈ (pushMap F c ⋒ d).carrier) :
    x ∈ (pushMap F (c ⋒ pullMap F d)).carrier ∨
      ∃ o ∉ range F.obj, (⟨unit o, .abort⟩ : Flagged P') ∈ d.carrier ∧ x ≤ ⟨unit o, .abort⟩ := by
  have hgood {y : Flagged P'} (hxy : x ≤ y)
      (h : ∃ w ∈ (c ⋒ pullMap F d).carrier, y ≤ map F w) :
      x ∈ (pushMap F (c ⋒ pullMap F d)).carrier :=
    let ⟨w, hw, hyw⟩ := h
    mem_pushMap.mpr (Or.inl ⟨w, hw, hxy.trans hyw⟩)
  have hbot {y : Flagged P'} (hxy : x ≤ y) (hy : y ∈ lowerClosure (Flagged.fails P')) :
      x ∈ (pushMap F (c ⋒ pullMap F d)).carrier :=
    mem_pushMap.mpr (Or.inr ((lowerClosure _).lower hxy hy))
  have hpass {y : Flagged P'} (hy : y ∈ d.carrier) : (⟨y.obs, .fail⟩ : Flagged P') ∈ d.carrier :=
    d.carrier.lower (le_of_fail (x := ⟨y.obs, .fail⟩) (y := y) rfl (Prefix.refl _)) hy
  rw [carrier_conj] at hx
  obtain ⟨y, hxy, ⟨hyc, z, hz, hyz⟩ | ⟨⟨z, hzc, hyz⟩, hy⟩⟩ := mem_wconj_iff.mp hx
  · rcases mem_pushMap.mp hyc with ⟨a, ha, hya⟩ | hyb
    · rcases (hyz : WLe y z) with rfl | ⟨hs, hyz⟩
      · exact Or.inl (hgood hxy (exists_of_le_map hp ha hya (hpass hz) (Or.inl hz)))
      · exact Or.inl (hgood hxy (exists_of_le_map hp ha hya
          (d.carrier.lower (le_of_fail rfl hyz) hz) (Or.inr hs)))
    · exact Or.inl (hbot hxy hyb)
  · rcases (hyz : WLe y z) with rfl | ⟨hs, hyz⟩
    · rcases mem_pushMap.mp hzc with ⟨a, ha, hya⟩ | hyb
      · exact Or.inl (hgood hxy (exists_of_le_map hp ha hya (hpass hy) (Or.inl hy)))
      · exact Or.inl (hbot hxy hyb)
    · rcases mem_pushMap.mp hzc with ⟨a, ha, hza⟩ | hzb
      · exact Or.inl (hgood hxy (exists_of_abort_prefix hp ha hy hs hyz hza))
      · -- `d` aborts at a prefix of a unit: immediately, at the place `y` begins.
        obtain ⟨o, hzo, -⟩ := prefix_unit_of_mem_bot hzb
        have hyo : src y.obs = o := by rw [← (hyz.trans hzo).src_eq, src_unit]
        have hu : (⟨unit o, .abort⟩ : Flagged P') ∈ d.carrier :=
          d.carrier.lower (le_of_abort hs (hyz.trans hzo)) hy
        have hxu : x ≤ ⟨unit o, .abort⟩ := hxy.trans (le_of_abort rfl (hyo ▸ unit_prefix _))
        by_cases ho : o ∈ range F.obj
        · obtain ⟨o₀, rfl⟩ := ho
          have e : map F ⟨unit o₀, .abort⟩ = ⟨unit (F.obj o₀), .abort⟩ :=
            Flagged.ext (F.map_unit o₀) rfl
          refine Or.inl (mem_pushMap.mpr (Or.inl ⟨⟨unit o₀, .abort⟩, ?_, e ▸ hxu⟩))
          rw [carrier_conj]
          exact mem_wconj_iff.mpr ⟨_, le_rfl, Or.inr ⟨⟨_, c.fails ⟨o₀, rfl⟩,
            Or.inr ⟨rfl, Prefix.refl _⟩⟩, show map F _ ∈ d.carrier from e ▸ hu⟩⟩
        · exact Or.inr ⟨o, ho, hu, hxu⟩

omit [LinearPrefix P'] in
/-- An immediate abort of `d` outside the image is in `∃_F c ⋒ d`. -/
theorem abort_mem_pushMap_conj {c : Cmd (Flagged.fails P)} {d : Cmd (Flagged.fails P')} {o : O'}
    (hd : (⟨unit o, .abort⟩ : Flagged P') ∈ d.carrier) :
    (⟨unit o, .abort⟩ : Flagged P') ∈ (pushMap F c ⋒ d).carrier := by
  rw [carrier_conj]
  exact mem_wconj_iff.mpr ⟨_, le_rfl, Or.inr ⟨⟨⟨unit o, .fail⟩,
    (pushMap F c).fails ⟨o, rfl⟩, Or.inr ⟨rfl, Prefix.refl _⟩⟩, hd⟩⟩

omit [LinearPrefix P'] in
/-- But nothing pushed forward aborts immediately outside the image. -/
theorem abort_not_mem_pushMap {e : Cmd (Flagged.fails P)} {o : O'} (ho : o ∉ range F.obj) :
    (⟨unit o, .abort⟩ : Flagged P') ∉ (pushMap F e).carrier := by
  rintro h
  rcases mem_pushMap.mp h with ⟨a, -, hle⟩ | hb
  · refine ho ⟨src a.obs, ?_⟩
    have := src_eq_of_le hle
    rw [src_unit] at this
    rw [this]
    exact (F.src_map a.obs).symm
  · exact not_mem_bot_of_abort rfl hb

/-- Frobenius for `⋒` along a functor not onto the places holds exactly when `d` does not abort
immediately outside the image. -/
theorem pushMap_conj_pullMap_iff (hp : F.PrefixLift) (c : Cmd (Flagged.fails P))
    (d : Cmd (Flagged.fails P')) :
    pushMap F (c ⋒ pullMap F d) = pushMap F c ⋒ d ↔
      ∀ o ∉ range F.obj, (⟨unit o, .abort⟩ : Flagged P') ∉ d.carrier := by
  constructor
  · intro h o ho hd
    exact abort_not_mem_pushMap ho (h ▸ abort_mem_pushMap_conj hd :
      (⟨unit o, .abort⟩ : Flagged P') ∈ (pushMap F (c ⋒ pullMap F d)).carrier)
  · intro h
    refine le_antisymm (pushMap_conj_pullMap_le F c d) fun x hx => ?_
    rcases mem_pushMap_conj hp hx with hx | ⟨o, ho, hd, -⟩
    · exact hx
    · exact absurd hd (h o ho)

/-- So Frobenius for `⋒` holds under a leading test inside the image. -/
theorem pushMap_conj_pullMap_test_seq (hp : F.PrefixLift) {p : Set O'} (hpF : p ⊆ range F.obj)
    (c : Cmd (Flagged.fails P)) (e : Cmd (Flagged.fails P')) :
    pushMap F (c ⋒ pullMap F (test p ⨾ e)) = pushMap F c ⋒ (test p ⨾ e) := by
  refine (pushMap_conj_pullMap_iff hp c _).mpr fun o ho hd => ?_
  rcases mem_test_seq.mp hd with hb | ⟨-, hs⟩
  · exact not_mem_bot_of_abort rfl hb
  · exact ho (hpF (by rwa [src_unit] at hs))

/-! ### Pulling back commutes with `⋒` -/

/-- Below an observation of `c` related by `⊑` to one of `d`, the image of `x` comes from
something above `x` whose image is in `c`, related by `⊑` to something whose image is in `d`. -/
theorem exists_of_map_le_wle (hp : F.PrefixLift) {c d : Cmd (Flagged.fails P')} {x : Flagged P}
    {y z : Flagged P'} (hy : y ∈ c.carrier) (hz : z ∈ d.carrier) (hyz : WLe y z)
    (hxy : map F x ≤ y) :
    ∃ y', x ≤ y' ∧ map F y' ∈ c.carrier ∧ ∃ z', map F z' ∈ d.carrier ∧ WLe y' z' := by
  have hFc : map F x ∈ c.carrier := c.carrier.lower hxy hy
  rcases hyz with rfl | ⟨hs, hq⟩
  · exact ⟨x, le_rfl, hFc, x, d.carrier.lower hxy hz, WLe.refl x⟩
  -- `y` aborts at a prefix of the image of `x`: lift the abort, and pass where `d` does.
  have hlift (h : Prefix y.obs (F x.obs)) :
      ∃ y', x ≤ y' ∧ map F y' ∈ c.carrier ∧ ∃ z', map F z' ∈ d.carrier ∧ WLe y' z' := by
    obtain ⟨q, hq₀, hFq⟩ := hp h
    have e : map F ⟨q, .abort⟩ = y := Flagged.ext hFq hs.symm
    refine ⟨⟨q, .abort⟩, le_of_abort rfl hq₀, e ▸ hy, ⟨q, .fail⟩, ?_, Or.inr ⟨rfl, Prefix.refl _⟩⟩
    exact d.carrier.lower
      (le_of_fail (y := z) rfl (by change Prefix (F q) z.obs; rw [hFq]; exact hq)) hz
  have hdirect (h : map F x ≤ z) :
      ∃ y', x ≤ y' ∧ map F y' ∈ c.carrier ∧ ∃ z', map F z' ∈ d.carrier ∧ WLe y' z' :=
    ⟨x, le_rfl, hFc, x, d.carrier.lower h hz, WLe.refl x⟩
  rcases le_iff.mp hxy with e | ⟨hs', h⟩ | ⟨-, h⟩ | ⟨hs', -, hj⟩ | ⟨e, hi⟩
  · exact hlift (by rw [← e]; exact Prefix.refl _)
  · exact hdirect (le_of_fail hs' (h.trans hq))
  · exact hlift h
  · rcases LinearPrefix.joint hj with h | h
    · exact hdirect (le_of_fail hs' (h.trans hq))
    · exact hlift h
  · exact hdirect (le_of_tgt_none (e.trans (hq.eq_of_tgt_none (e ▸ hi))) hi)

/-- Pulling back along any functor with prefix lifting commutes with `⋒`. No continuation
lifting is needed: where `d` passes an abort of `c` by leaving the image, it passes the abort
by failing there. -/
theorem pullMap_conj (hp : F.PrefixLift) (c d : Cmd (Flagged.fails P')) :
    pullMap F (c ⋒ d) = pullMap F c ⋒ pullMap F d := by
  refine le_antisymm (fun x hx => ?_) ?_
  · rw [carrier_conj]
    change map F x ∈ (c ⋒ d).carrier at hx
    rw [carrier_conj] at hx
    obtain ⟨y, hxy, ⟨hy, z, hz, hyz⟩ | ⟨⟨z, hz, hyz⟩, hy⟩⟩ := mem_wconj_iff.mp hx
    · obtain ⟨y', hxy', hy', z', hz', hyz'⟩ := exists_of_map_le_wle hp hy hz hyz hxy
      exact mem_wconj_iff.mpr ⟨y', hxy', Or.inl ⟨hy', z', hz', hyz'⟩⟩
    · obtain ⟨y', hxy', hy', z', hz', hyz'⟩ := exists_of_map_le_wle hp hy hz hyz hxy
      exact mem_wconj_iff.mpr ⟨y', hxy', Or.inr ⟨⟨z', hz', hyz'⟩, hy'⟩⟩
  · rw [← (gc_pushMap_pullMap F).le_iff_le]
    exact (pushMap_conj_pullMap_le F _ d).trans
      (conj_mono ((gc_pushMap_pullMap F).l_u_le c) le_rfl)

end Cmd

/-! ### Restricting states to a subset -/

namespace IndexedObs

open Cmd

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] {S L : Type}

/-- Including the states of a subset `R`. -/
abbrev incl (R : Set S) (L : Type) : SeqHom (P R L) (P S L) := map Subtype.val id

theorem range_incl (R : Set S) (L : Type) : range (incl (P := P) R L).obj = R := by
  rw [incl, obj_map, Subtype.range_coe]

/-- Along the inclusion of a subset of states, Frobenius for `⋒` holds under a leading test
for the subset. -/
theorem incl_frobenius_test_seq (R : Set S) (c : Cmd (Flagged.fails (P R L)))
    (e : Cmd (Flagged.fails (P S L))) :
    pushMap (incl R L) (c ⋒ pullMap (incl R L) (test R ⨾ e)) =
      pushMap (incl R L) c ⋒ (test R ⨾ e) :=
  pushMap_conj_pullMap_test_seq (prefixLift _ _) (range_incl R L).ge c e

/-- Without the test it fails as soon as some state is outside the subset: abort there. -/
theorem incl_frobenius_top_ne {R : Set S} {o : S} (ho : o ∉ R) (c : Cmd (Flagged.fails (P R L))) :
    pushMap (incl R L) (c ⋒ pullMap (incl R L) ⊤) ≠ pushMap (incl R L) c ⋒ ⊤ := fun h =>
  ((pushMap_conj_pullMap_iff (prefixLift _ _) c ⊤).mp h) o (by rwa [range_incl])
    LowerSet.mem_top

end IndexedObs

end Obs
