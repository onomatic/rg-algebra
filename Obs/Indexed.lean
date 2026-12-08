import Obs.Functor
import Obs.Par
import Mathlib.Data.Fintype.Basic

/-!
# Observations indexed by labels

Observations form a family `P L` indexed by the labels `L` of their steps, each a category of
pure observations over the same places (`Indexed`). A map of labels is a functor of
observations, leaving the places alone, so a relabelling of flagged observations (`rel`). The
family is functorial, and satisfies, for every map of labels:

* prefix lifting, and continuation lifting when the map is surjective;
* weak pullbacks of labels are weak pullbacks of observations;
* the prefixes of an observation are linearly ordered.

These are all the relabellings of `Obs.Par` need. For one thread a step is the program's or its
environment's (`Agent`). For a pair of threads it is the left thread's, the right thread's, or
the environment of both (`Agent2`), and for three threads likewise (`Agent3`). The span for `∥`
(`span`) takes a pair's step to each thread's view of it and to the merged view, and every
hypothesis of `Obs.Par` comes down to a finite check on agents, by `decide`.

## Main results

* `Indexed.lifts_rel`, `Indexed.wlift_rel` : relabelling along a surjective map of labels has
  the lifting conditions, and `f*` commutes with `⋒`.
* `Indexed.beckChevalley_rel` : a weak pullback of labels has Beck–Chevalley.
* `Cmd.par_comm'`, `Cmd.par_assoc'`, `Cmd.par_conj'` : `∥` over agents is commutative,
  associative, and a weak conjunct moves inside.
* `Cmd.skip_par`, `Cmd.par_skip` : `skip`, chaos with every step the environment's, is the unit
  of `∥`.
* `Cmd.seq_par_exchange'`, `Cmd.par_conj_exchange'` : the exchange laws of `⨾` and `∥`, and of
  `∥` and `⋒`.
-/

namespace Obs

open Set SeqObs

/-- Observations indexed by the labels of their steps: a category of pure observations for each
set of labels, over the same places, functorial in the labels. -/
class Indexed (O : outParam Type*) (P : Type → Type*) [∀ L, SeqObs O (P L)] where
  /-- Relabelling the steps of observations. -/
  map {L L' : Type} (g : L → L') : SeqHom (P L) (P L')
  obj_map {L L' : Type} (g : L → L') : (map g).obj = id
  map_id {L : Type} (p : P L) : map id p = p
  map_map {L L' L'' : Type} (f : L' → L'') (g : L → L') (p : P L) :
    map f (map g p) = map (f ∘ g) p
  prefixLift {L L' : Type} (g : L → L') : (map g).PrefixLift
  contLift {L L' : Type} {g : L → L'} : Function.Surjective g → (map g).ContLift
  pullback {L L₁ L₂ L₃ : Type} {f : L₁ → L} {g : L₂ → L} {f' : L₃ → L₂} {g' : L₃ → L₁} :
    (∀ a z, f a = g z → ∃ q, g' q = a ∧ f' q = z) →
      ∀ a z, map f a = map g z → ∃ p, map g' p = a ∧ map f' p = z
  linear (L : Type) : LinearPrefix (P L)

/-- Who takes a step of one thread: the program or its environment. -/
inductive Agent
  | prog
  | env
  deriving DecidableEq

instance : Fintype Agent := ⟨{.prog, .env}, by intro x; cases x <;> simp⟩

/-- Who takes a step of a pair of threads: the left thread, the right one, or the environment
of both. -/
inductive Agent2
  | left
  | right
  | env
  deriving DecidableEq

instance : Fintype Agent2 := ⟨{.left, .right, .env}, by intro x; cases x <;> simp⟩

/-- Who takes a step of three threads. -/
inductive Agent3
  | first
  | second
  | third
  | env
  deriving DecidableEq

instance : Fintype Agent3 := ⟨{.first, .second, .third, .env}, by intro x; cases x <;> simp⟩

namespace Agent2

/-- The left thread's view: its own steps are the program's. -/
def fst : Agent2 → Agent
  | left => .prog
  | right => .env
  | env => .env

/-- The right thread's view. -/
def snd : Agent2 → Agent
  | left => .env
  | right => .prog
  | env => .env

/-- The merged view: either thread's step is the program's. -/
def merge : Agent2 → Agent
  | left => .prog
  | right => .prog
  | env => .env

/-- Swap the threads. -/
def swap : Agent2 → Agent2
  | left => right
  | right => left
  | env => env

end Agent2

namespace Agent3

/-- The pair of the first two threads. -/
def init : Agent3 → Agent2
  | first => .left
  | second => .right
  | third => .env
  | env => .env

/-- The first two threads merged, and the third. -/
def initRest : Agent3 → Agent2
  | first => .left
  | second => .left
  | third => .right
  | env => .env

/-- The pair of the last two threads. -/
def tail : Agent3 → Agent2
  | first => .env
  | second => .left
  | third => .right
  | env => .env

/-- The first thread, and the last two merged. -/
def headTail : Agent3 → Agent2
  | first => .left
  | second => .right
  | third => .right
  | env => .env

end Agent3


namespace Indexed

variable {O : Type*} {P : Type → Type*} [∀ L, SeqObs O (P L)] [Indexed O P]
  {L L' L'' L₁ : Type}

instance (L : Type) : LinearPrefix (P L) := linear L

theorem obj_surjective (g : L → L') : Function.Surjective (map (P := P) g).obj := by
  rw [obj_map]
  exact Function.surjective_id

/-- Relabelling flagged observations along a map of labels. -/
def rel (g : L → L') : Relabel (Flagged.fails (P L)) (Flagged.fails (P L')) :=
  Flagged.relabel (map g) (obj_surjective g)

theorem obj_injective (g : L → L') : Function.Injective (map (P := P) g).obj := by
  rw [obj_map]
  exact Function.injective_id

theorem rel_apply (g : L → L') (x : Flagged (P L)) : rel g x = Flagged.map (map g) x := rfl

theorem rel_rel {f : L' → L''} {g : L → L'} {k : L → L''} (h : ∀ l, f (g l) = k l)
    (x : Flagged (P L)) : rel f (rel g x) = rel k x := by
  refine Flagged.ext ?_ rfl
  change map f (map g x.obs) = map k x.obs
  rw [map_map, show f ∘ g = k from funext h]

theorem rel_rel_eq {f : L' → L''} {g : L → L'} {f' : L₁ → L''} {g' : L → L₁}
    (h : ∀ l, f (g l) = f' (g' l)) (x : Flagged (P L)) : rel f (rel g x) = rel f' (rel g' x) :=
  (rel_rel h x).trans (rel_rel (fun _ => rfl) x).symm

theorem rel_id (x : Flagged (P L)) : rel id x = x :=
  Flagged.ext (map_id x.obs) rfl

theorem lifts_rel {g : L → L'} (hg : Function.Surjective g) : (rel (P := P) g).Lifts :=
  Flagged.lifts _ (prefixLift g) (contLift hg)

theorem wlift_rel {g : L → L'} (hg : Function.Surjective g) :
    WLift (rel (P := P) g) WeakLE.wle WeakLE.wle :=
  Flagged.wlift (prefixLift g) (contLift hg)

theorem resp_rel (g : L → L') ⦃x y : Flagged (P L)⦄ (h : WeakLE.wle x y) :
    WeakLE.wle (rel g x) (rel g y) :=
  Flagged.resp _ h

/-- A weak pullback of labels, with the leg `f'` surjective, has Beck–Chevalley. -/
theorem beckChevalley_rel {L₂ L₃ : Type} {f : L₁ → L} {g : L₂ → L} {f' : L₃ → L₂}
    {g' : L₃ → L₁} (hpb : ∀ a z, f a = g z → ∃ q, g' q = a ∧ f' q = z)
    (hf' : Function.Surjective f') :
    BeckChevalley (rel (P := P) f) (rel g) (rel f') (rel g') :=
  Flagged.beckChevalley (pullback hpb) (prefixLift f) (prefixLift g) (contLift hf')

variable (P)

/-- The span for parallel composition. -/
def span : Span (Flagged.fails (P Agent)) (Flagged.fails (P Agent2)) :=
  ⟨rel Agent2.fst, rel Agent2.snd, rel Agent2.merge⟩

/-- Three threads, bracketed `(12)3`. -/
def leftAssoc : (span P).LeftAssoc (Flagged.fails (P Agent3)) where
  inner := rel Agent3.init
  outer := rel Agent3.initRest
  square := rel_rel_eq (by decide)
  bc := beckChevalley_rel (by decide) (by decide)
  lifts := lifts_rel (by decide)
  resp := resp_rel _
  wlift := wlift_rel (by decide)

/-- Three threads, bracketed `1(23)`. -/
def rightAssoc : (span P).RightAssoc (Flagged.fails (P Agent3)) where
  inner := rel Agent3.tail
  outer := rel Agent3.headTail
  square := rel_rel_eq (by decide)
  bc := beckChevalley_rel (by decide) (by decide)
  lifts := lifts_rel (by decide)
  resp := resp_rel _
  wlift := wlift_rel (by decide)

end Indexed

namespace Cmd

open Indexed

variable {O : Type*} {P : Type → Type*} [∀ L, SeqObs O (P L)] [Indexed O P]

/-- Parallel composition is commutative. -/
theorem par_comm' (c d : Cmd (Flagged.fails (P Agent))) : par (span P) c d = par (span P) d c :=
  Cmd.par_comm (span P) (σ := rel Agent2.swap)
    (fun x => (rel_rel (k := id) (by decide) x).trans (rel_id x)) (resp_rel _)
    (rel_rel (by decide)) (rel_rel (by decide)) c d

/-- Parallel composition is associative. -/
theorem par_assoc' (c d e : Cmd (Flagged.fails (P Agent))) :
    par (span P) (par (span P) c d) e = par (span P) c (par (span P) d e) :=
  Cmd.par_assoc (span P) (leftAssoc P) (rightAssoc P) (rel_rel_eq (by decide))
    (rel_rel_eq (by decide)) (rel_rel_eq (by decide)) (rel_rel_eq (by decide)) c d e

/-- A weak conjunct of a parallel composition moves inside. -/
theorem par_conj' (c d e : Cmd (Flagged.fails (P Agent))) :
    par (span P) c d ⋒ e =
      push (span P).merge (pull (span P).fst c ⋒ pull (span P).snd d ⋒ pull (span P).merge e) :=
  Cmd.par_conj (span P) (lifts_rel (by decide)) c d e

/-! ### Skip -/

/-- The environment, as the only agent. -/
def envOnly : Unit → Agent := fun _ => .env

/-- The second thread acting alone: its steps are the right thread's. -/
def soloRight : Agent → Agent2
  | .prog => .right
  | .env => .env

/-- Terminate, allowing environment steps: chaos with every step the environment's. -/
def skip : Cmd (Flagged.fails (P Agent)) := push (rel envOnly) chaos

open Flagged

theorem snd_soloRight (w : Flagged (P Agent)) : (span P).snd (rel soloRight w) = w :=
  (rel_rel (k := id) (by decide) w).trans (rel_id w)

theorem merge_soloRight (w : Flagged (P Agent)) : (span P).merge (rel soloRight w) = w :=
  (rel_rel (k := id) (by decide) w).trans (rel_id w)

theorem tgt_map_none {L L' : Type} (g : L → L') {p : P L} :
    tgt (map g p) = none ↔ tgt p = none :=
  (map g).tgt_map_none

/-- A pair whose left thread's view is `skip` is the second thread acting alone, without
aborting. -/
theorem mem_pull_fst_skip {z : Flagged (P Agent2)}
    (hz : z ∈ (pull (span P).fst skip).carrier) :
    ∃ w : Flagged (P Agent), rel soloRight w = z ∧ w ∈ (chaos : Cmd (Flagged.fails (P Agent))).carrier := by
  obtain ⟨y, hy, h⟩ :=
    mem_push.mp (show (span P).fst z ∈ (push (rel envOnly) chaos).carrier from hz)
  have hpb := pullback (P := P) (f := Agent2.fst) (g := envOnly) (g' := soloRight)
    (f' := fun _ => ()) (by decide)
  -- The left view of an infinite pair is the image of an infinite observation of `skip`.
  have hinf (e : map Agent2.fst z.obs = map envOnly y.obs) (hi : tgt y.obs = none) :
      ∃ w : Flagged (P Agent), rel soloRight w = z ∧
        w ∈ (chaos : Cmd (Flagged.fails (P Agent))).carrier := by
    obtain ⟨p, hp, -⟩ := hpb z.obs y.obs e
    refine ⟨⟨p, z.st⟩, Flagged.ext hp rfl, Or.inr ?_⟩
    rw [← tgt_map_none (P := P) soloRight, hp, ← tgt_map_none (P := P) Agent2.fst, e]
    exact (tgt_map_none (P := P) envOnly).mpr hi
  have hfail (hz : z.st = .fail) (h : Prefix (map Agent2.fst z.obs) (map envOnly y.obs)) :
      ∃ w : Flagged (P Agent), rel soloRight w = z ∧
        w ∈ (chaos : Cmd (Flagged.fails (P Agent))).carrier := by
    obtain ⟨q, -, hq⟩ := prefixLift (P := P) envOnly h
    obtain ⟨p, hp, -⟩ := hpb z.obs q hq.symm
    exact ⟨⟨p, .fail⟩, Flagged.ext hp hz.symm, Or.inl Status.noConfusion⟩
  rcases le_iff.mp h with h | ⟨hz, h⟩ | ⟨hy', h⟩ | ⟨hz, hy', r, hzr, hyr⟩ | ⟨e, hi⟩
  · obtain ⟨p, hp, -⟩ := hpb z.obs y.obs (congrArg Flagged.obs h)
    refine ⟨⟨p, z.st⟩, Flagged.ext hp rfl, ?_⟩
    rcases hy with hy | hy
    · exact Or.inl (by rw [show z.st = y.st from congrArg Flagged.st h]; exact hy)
    · refine Or.inr ?_
      change tgt p = none
      rw [← tgt_map_none (P := P) soloRight, hp]
      exact (tgt_map_none (P := P) Agent2.fst).mp (by
        have e : map Agent2.fst z.obs = map envOnly y.obs := congrArg Flagged.obs h
        rw [e]
        exact (tgt_map_none (P := P) envOnly).mpr hy)
  · exact hfail hz h
  · have hi : tgt y.obs = none := hy.resolve_left (not_not.mpr hy')
    exact hinf ((h.eq_of_tgt_none ((tgt_map_none (P := P) envOnly).mpr hi)).symm) hi
  · have hi : tgt y.obs = none := hy.resolve_left (not_not.mpr hy')
    have e := hyr.eq_of_tgt_none ((tgt_map_none (P := P) envOnly).mpr hi)
    exact hfail hz (e ▸ hzr)
  · exact hinf e ((tgt_map_none (P := P) envOnly).mp
      (show tgt ((rel envOnly).toFun y).obs = none from e ▸ hi))

/-- The second thread acting alone, without aborting, has the left thread's view `skip`. -/
theorem soloRight_mem_pull_fst_skip {w : Flagged (P Agent)}
    (hw : w ∈ (chaos : Cmd (Flagged.fails (P Agent))).carrier) :
    rel soloRight w ∈ (pull (span P).fst skip).carrier :=
  mem_push.mpr ⟨rel (fun _ => ()) w, hw.imp id (tgt_map_none (P := P) _).mpr,
    le_of_eq (rel_rel_eq (g' := fun _ => ()) (f' := envOnly) (by decide) w)⟩

/-- `skip` is the unit of `∥`. -/
theorem skip_par (c : Cmd (Flagged.fails (P Agent))) : par (span P) skip c = c := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨u, hu, hxu⟩ := mem_push.mp hx
    have both : u ∈ (pull (span P).fst skip).carrier → u ∈ (pull (span P).snd c).carrier →
        x ∈ c.carrier := fun hA hB => by
      obtain ⟨w, rfl, -⟩ := mem_pull_fst_skip hA
      rw [merge_soloRight] at hxu
      exact c.carrier.lower hxu (snd_soloRight (P := P) w ▸ hB)
    rcases mem_conj.mp hu with ⟨hA, hB⟩ | ⟨p, ⟨hA, hB⟩ | ⟨hA, hB⟩, hup⟩
    · exact both hA hB
    · obtain ⟨w, hw, hst⟩ := mem_pull_fst_skip hA
      rcases hst with hst | hi
      · exact absurd (congrArg Flagged.st hw) hst
      have hi' : tgt p = none := by
        have e : map soloRight w.obs = p := congrArg Flagged.obs hw
        rw [← e]
        exact (tgt_map_none (P := P) soloRight).mpr hi
      exact both ((pull (span P).fst skip).carrier.lower hup hA)
        ((pull (span P).snd c).carrier.lower
          (hup.trans (le_of_tgt_none (y := ⟨p, .fail⟩) rfl hi')) hB)
    · obtain ⟨w, hw, -⟩ := mem_pull_fst_skip hA
      have hp : (⟨p, .abort⟩ : Flagged (P Agent2)) = rel soloRight ⟨w.obs, .abort⟩ :=
        Flagged.ext (congrArg Flagged.obs hw).symm rfl
      have hB' : (⟨w.obs, .abort⟩ : Flagged (P Agent)) ∈ c.carrier := by
        have := snd_soloRight (P := P) ⟨w.obs, .abort⟩
        rw [← this, ← hp]
        exact hB
      refine c.carrier.lower (hxu.trans ?_) hB'
      rw [← merge_soloRight (P := P) ⟨w.obs, .abort⟩, ← hp]
      exact (span P).merge.monotone hup
  · obtain ⟨q, s⟩ := x
    by_cases hs : s = .abort
    · subst hs
      have hA : Passes (pull (span P).fst skip).carrier (rel soloRight ⟨q, .fail⟩).obs :=
        soloRight_mem_pull_fst_skip (P := P) (w := ⟨q, .fail⟩) (Or.inl Status.noConfusion)
      have hB : Aborts (pull (span P).snd c).carrier (rel soloRight ⟨q, .fail⟩).obs :=
        show (span P).snd (rel soloRight ⟨q, .abort⟩) ∈ c.carrier by rwa [snd_soloRight]
      exact mem_push.mpr ⟨rel soloRight ⟨q, .abort⟩,
        mem_conj.mpr (Or.inr ⟨_, Or.inr ⟨hA, hB⟩, le_rfl⟩), (merge_soloRight _).ge⟩
    · have hB : rel soloRight ⟨q, s⟩ ∈ (pull (span P).snd c).carrier :=
        show (span P).snd (rel soloRight ⟨q, s⟩) ∈ c.carrier by rwa [snd_soloRight]
      exact mem_push.mpr ⟨rel soloRight ⟨q, s⟩,
        mem_conj.mpr (Or.inl ⟨soloRight_mem_pull_fst_skip (Or.inl hs), hB⟩),
        (merge_soloRight _).ge⟩

theorem par_skip (c : Cmd (Flagged.fails (P Agent))) : par (span P) c skip = c := by
  rw [par_comm', skip_par]

/-! ### Exchange laws -/

/-- Exchange of `⨾` and `∥`: `(c₀ ∥ d₀) ⨾ (c₁ ∥ d₁) ≤ (c₀ ⨾ c₁) ∥ (d₀ ⨾ d₁)`. Relabelling
commutes with concatenation, so this is the exchange of `⨾` and `⋒` on pairs. -/
theorem seq_par_exchange' (c₀ c₁ d₀ d₁ : Cmd (Flagged.fails (P Agent))) :
    par (span P) c₀ d₀ ⨾ par (span P) c₁ d₁ ≤ par (span P) (c₀ ⨾ c₁) (d₀ ⨾ d₁) := by
  have hpush := (gc_push_pull (span P).merge).monotone_l
  calc par (span P) c₀ d₀ ⨾ par (span P) c₁ d₁
      ≤ push (span P).merge ((pull (span P).fst c₀ ⋒ pull (span P).snd d₀) ⨾
          (pull (span P).fst c₁ ⋒ pull (span P).snd d₁)) :=
        push_seq_le (obj_surjective _) (obj_injective _) _ _
    _ ≤ push (span P).merge ((pull (span P).fst c₀ ⨾ pull (span P).fst c₁) ⋒
          (pull (span P).snd d₀ ⨾ pull (span P).snd d₁)) :=
        hpush (seq_conj_exchange _ _ _ _)
    _ ≤ par (span P) (c₀ ⨾ c₁) (d₀ ⨾ d₁) :=
        hpush (conj_mono (seq_pull_le (obj_surjective _) _ _)
          (seq_pull_le (obj_surjective _) _ _))

/-- Exchange of `∥` and `⋒`: `(c₀ ⋒ d₀) ∥ (c₁ ⋒ d₁) ≤ (c₀ ∥ c₁) ⋒ (d₀ ∥ d₁)`. -/
theorem par_conj_exchange' (c₀ c₁ d₀ d₁ : Cmd (Flagged.fails (P Agent))) :
    par (span P) (c₀ ⋒ d₀) (c₁ ⋒ d₁) ≤ par (span P) c₀ c₁ ⋒ par (span P) d₀ d₁ :=
  par_conj_exchange (span P) (resp_rel _) (wlift_rel (by decide)) (resp_rel _)
    (wlift_rel (by decide)) (resp_rel _) c₀ c₁ d₀ d₁

end Cmd

end Obs
