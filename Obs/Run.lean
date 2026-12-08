import Obs.IndexedObs
import Mathlib.Data.Stream.Init

/-!
# Runs

The well-formed traces: an initial state, then steps, each by an agent to a new state, finitely
or infinitely many (`Run`). A finite run ends where its last step does. An infinite one does not
end, so nothing follows it. Runs concatenate where one ends and the next begins, keeping the
first's initial state, so the finite runs form a category over the states (`Run.instSeqObs`),
whose units are the runs that only begin, acting on the infinite ones. A run's prefixes are its
initial state followed by prefixes of its steps (`Run.prefix_iff`), so they are linearly ordered
(`Run.instLinearPrefix`).

So the flagged runs give a sequential algebra of commands, with an associative weak conjunction.

Mapping the states and relabelling the steps of runs is a functor (`Run.mapHom`), and runs
indexed by their states and labels satisfy every hypothesis of `Obs.IndexedObs`
(`Run.instIndexedObs`): a prefix of a mapped run is the map of a prefix, a continuation lifts
along surjective maps, and weak pullbacks of states and labels lift to steps one at a time, or at
every position at once for an infinite run.

## Main results

* `Run.instSeqObs` : runs concatenate, the finite ones as a category over the states.
* `Run.prefix_iff` : prefixes of runs are prefixes of their steps.
* `Run.instLinearPrefix` : the prefixes of a run are linearly ordered.
* `Run.instIndexedObs` : runs indexed by their states and labels, so commands over them form
  a rely-guarantee algebra (`Obs.RGA`), and liberation is cylindrification (`Obs.LibLens`).
-/

namespace Obs

open SeqObs

/-- What follows a run's initial state: finitely many steps, or infinitely many. -/
inductive Tail (L S : Type*)
  | fin (xs : List (L × S))
  | inf (w : Stream' (L × S))

namespace Tail

variable {L S L' S' L'' S'' : Type*}

/-- Steps in front. -/
def append (xs : List (L × S)) : Tail L S → Tail L S
  | fin ys => fin (xs ++ ys)
  | inf w => inf (xs ++ₛ w)

/-- Relabel each step. -/
def map (f : L × S → L' × S') : Tail L S → Tail L' S'
  | fin xs => fin (xs.map f)
  | inf w => inf (w.map f)

/-- The steps of one are a prefix of the steps of the other. -/
def IsPrefix : Tail L S → Tail L S → Prop
  | fin xs, fin ys => xs <+: ys
  | fin xs, inf w => ∃ r, w = xs ++ₛ r
  | inf _, fin _ => False
  | inf w, inf w' => w = w'

theorem append_nil (t : Tail L S) : append [] t = t := by
  cases t <;> rfl

theorem append_append (xs ys : List (L × S)) (t : Tail L S) :
    append (xs ++ ys) t = append xs (append ys t) := by
  cases t
  · exact congrArg fin (List.append_assoc _ _ _)
  · exact congrArg inf (Stream'.append_append_stream _ _ _)

theorem map_append (f : L × S → L' × S') (xs : List (L × S)) (t : Tail L S) :
    map f (append xs t) = append (xs.map f) (map f t) := by
  cases t
  · exact congrArg fin (List.map_append ..)
  · exact congrArg inf (Stream'.map_append_stream _ _ _)

theorem map_id (t : Tail L S) : map id t = t := by
  cases t
  · exact congrArg fin (List.map_id _)
  · exact congrArg inf (Stream'.map_id _)

theorem map_map (g : L' × S' → L'' × S'') (f : L × S → L' × S') (t : Tail L S) :
    map g (map f t) = map (g ∘ f) t := by
  cases t
  · exact congrArg fin (List.map_map ..)
  · exact congrArg inf (Stream'.map_map _ _ _)

theorem append_inj (xs : List (L × S)) {t t' : Tail L S} (h : append xs t = append xs t') :
    t = t' := by
  cases t <;> cases t' <;> simp only [append, fin.injEq, inf.injEq, reduceCtorEq] at h
  · exact congrArg fin (List.append_cancel_left h)
  · exact congrArg inf (Stream'.append_right_injective _ _ _ h)

theorem IsPrefix.refl (t : Tail L S) : IsPrefix t t := by
  cases t
  · exact List.prefix_refl _
  · rfl

theorem isPrefix_append (xs : List (L × S)) (t : Tail L S) : IsPrefix (fin xs) (append xs t) := by
  cases t
  · exact List.prefix_append _ _
  · exact ⟨_, rfl⟩

/-- The steps in front of a stream are its first steps. -/
theorem take_of_eq_append {xs : List (L × S)} {w r : Stream' (L × S)} (h : w = xs ++ₛ r) :
    w.take xs.length = xs := by
  rw [h, Stream'.take_append_of_le_length _ _ _ le_rfl, List.take_length]

theorem IsPrefix.total {a b c : Tail L S} (ha : IsPrefix a c) (hb : IsPrefix b c) :
    IsPrefix a b ∨ IsPrefix b a := by
  cases a <;> cases b <;> cases c <;> try exact (ha.elim)
  all_goals try exact (hb.elim)
  · exact List.prefix_or_prefix_of_prefix ha hb
  · rename_i xs ys w
    have hx := take_of_eq_append ha.choose_spec
    have hy := take_of_eq_append hb.choose_spec
    rcases le_total xs.length ys.length with h | h
    · refine Or.inl ?_
      change xs <+: ys
      have e : ys.take xs.length = xs := by
        rw [← hy, Stream'.take_take, min_eq_right h, hx]
      rw [← e]
      exact List.take_prefix _ _
    · refine Or.inr ?_
      change ys <+: xs
      have e : xs.take ys.length = ys := by
        rw [← hx, Stream'.take_take, min_eq_right h, hy]
      rw [← e]
      exact List.take_prefix _ _
  · exact Or.inl (hb ▸ ha)
  · exact Or.inr (ha ▸ hb)
  · exact Or.inl (ha.trans hb.symm)

end Tail

/-- A run: an initial state, then steps, each by an agent to a new state, finitely or infinitely
many. -/
@[ext]
structure Run (L S : Type*) where
  /-- The initial state. -/
  init : S
  /-- The steps, each by an agent to a new state. -/
  tail : Tail L S

namespace Run

variable {L S : Type*}

/-- Where finitely many steps from `s` end. -/
def endOf (s : S) (xs : List (L × S)) : S := (xs.getLast?.map Prod.snd).getD s

theorem endOf_append (s : S) (xs ys : List (L × S)) :
    endOf s (xs ++ ys) = endOf (endOf s xs) ys := by
  simp only [endOf, List.getLast?_append]
  cases ys.getLast? <;> simp

/-- Runs concatenate where one ends and the next begins. An infinite run ignores what would
follow. -/
instance instSeqObs : SeqObs S (Run L S) where
  src := init
  tgt r := match r.tail with
    | .fin xs => some (endOf r.init xs)
    | .inf _ => none
  unit s := ⟨s, .fin []⟩
  cat p q := match p.tail with
    | .fin xs => ⟨p.init, Tail.append xs q.tail⟩
    | .inf _ => p
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_cat {p q} _ := by
    obtain ⟨s, _ | _⟩ := p <;> rfl
  tgt_cat {p q} h := by
    obtain ⟨s, xs | w⟩ := p
    · obtain ⟨u, ys | w'⟩ := q
      · change some (endOf s (xs ++ ys)) = some (endOf u ys)
        rw [endOf_append, Option.some_injective _ h]
      · rfl
    · cases h
  unit_cat p := by
    obtain ⟨s, _ | _⟩ := p <;> rfl
  cat_unit {p o} h := by
    obtain ⟨s, xs | w⟩ := p
    · exact Run.ext rfl (congrArg Tail.fin (List.append_nil xs))
    · cases h
  cat_assoc {p q r} h₁ h₂ := by
    obtain ⟨s, xs | w⟩ := p
    · obtain ⟨u, ys | w'⟩ := q
      · exact Run.ext rfl (Tail.append_append xs ys r.tail)
      · cases h₂
    · cases h₁

theorem tgt_fin (s : S) (xs : List (L × S)) :
    tgt (⟨s, .fin xs⟩ : Run L S) = some (endOf s xs) := rfl

theorem tgt_inf (s : S) (w : Stream' (L × S)) : tgt (⟨s, .inf w⟩ : Run L S) = none := rfl

theorem cat_fin (s : S) (xs : List (L × S)) (q : Run L S) :
    cat (⟨s, .fin xs⟩ : Run L S) q = ⟨s, Tail.append xs q.tail⟩ := rfl

theorem prefix_iff {p q : Run L S} : Prefix p q ↔ p.init = q.init ∧ p.tail.IsPrefix q.tail := by
  constructor
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨rfl, Tail.IsPrefix.refl _⟩
    obtain ⟨s, xs | w⟩ := p
    · exact ⟨rfl, Tail.isPrefix_append xs r.tail⟩
    · cases hr
  · obtain ⟨s, xs | w⟩ := p <;> obtain ⟨u, ys | w'⟩ := q <;> rintro ⟨hi, h⟩
    · obtain ⟨zs, rfl⟩ := h
      exact Or.inr ⟨⟨endOf s xs, .fin zs⟩, rfl, Run.ext hi rfl⟩
    · obtain ⟨r, rfl⟩ := h
      exact Or.inr ⟨⟨endOf s xs, .inf r⟩, rfl, Run.ext hi rfl⟩
    · exact h.elim
    · exact Or.inl (Run.ext hi (congrArg Tail.inf h))

/-- The prefixes of a run are linearly ordered. -/
instance instLinearPrefix : LinearPrefix (Run L S) where
  prefix_total hp hq := by
    rw [prefix_iff] at hp hq
    rw [prefix_iff, prefix_iff]
    exact (Tail.IsPrefix.total hp.2 hq.2).imp (fun h => ⟨hp.1.trans hq.1.symm, h⟩)
      fun h => ⟨hq.1.trans hp.1.symm, h⟩

/-- A run and where it goes on determine how it goes on. -/
instance instLeftCancel : LeftCancel (Run L S) where
  cat_left_cancel {q m r} hm hr e := by
    obtain ⟨s, xs | w⟩ := q
    · exact Run.ext (Option.some_injective _ (hm.symm.trans hr))
        (Tail.append_inj xs (congrArg Run.tail e))
    · cases hm

/-- Map the states and relabel the steps of a run. -/
def map {S' L' : Type*} (h : S → S') (g : L → L') (r : Run L S) : Run L' S' :=
  ⟨h r.init, r.tail.map (Prod.map g h)⟩

theorem endOf_map {S' L' : Type*} (h : S → S') (g : L → L') (s : S) (xs : List (L × S)) :
    endOf (h s) (xs.map (Prod.map g h)) = h (endOf s xs) := by
  simp only [endOf, List.getLast?_map, Option.map_map]
  cases xs.getLast? <;> rfl

/-- Mapping the states and relabelling the steps of runs is a functor. -/
def mapHom {S' L' : Type*} (h : S → S') (g : L → L') : SeqHom (Run L S) (Run L' S') where
  obj := h
  toFun := map h g
  src_map _ := rfl
  tgt_map r := by
    obtain ⟨s, xs | w⟩ := r
    · exact congrArg some (endOf_map h g s xs)
    · rfl
  map_unit _ := rfl
  map_cat {p q} hpq := by
    obtain ⟨s, xs | w⟩ := p
    · exact Run.ext rfl (Tail.map_append _ _ _)
    · cases hpq

theorem steps_pullback {L₁ L₂ L₃ L₀ S₁ S₂ S₃ S₀ : Type*} {fl : L₁ → L₀} {gl : L₂ → L₀}
    {fl' : L₃ → L₂} {gl' : L₃ → L₁} {fs : S₁ → S₀} {gs : S₂ → S₀} {fs' : S₃ → S₂}
    {gs' : S₃ → S₁} (hl : ∀ a z, fl a = gl z → ∃ q, gl' q = a ∧ fl' q = z)
    (hs : ∀ a z, fs a = gs z → ∃ q, gs' q = a ∧ fs' q = z) :
    ∀ (as : List (L₁ × S₁)) (zs : List (L₂ × S₂)),
      as.map (Prod.map fl fs) = zs.map (Prod.map gl gs) →
        ∃ qs : List (L₃ × S₃), qs.map (Prod.map gl' gs') = as ∧ qs.map (Prod.map fl' fs') = zs
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (l, s) :: as, (k, t) :: zs, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.map_apply, Prod.mk.injEq] at h
    obtain ⟨⟨hlk, hst⟩, h⟩ := h
    obtain ⟨q, rfl, rfl⟩ := hl l k hlk
    obtain ⟨r, rfl, rfl⟩ := hs s t hst
    obtain ⟨qs, rfl, rfl⟩ := steps_pullback hl hs as zs h
    exact ⟨(q, r) :: qs, rfl, rfl⟩

/-- Infinitely many steps lift through a weak pullback at every position at once. -/
theorem stream_pullback {L₁ L₂ L₃ L₀ S₁ S₂ S₃ S₀ : Type*} {fl : L₁ → L₀} {gl : L₂ → L₀}
    {fl' : L₃ → L₂} {gl' : L₃ → L₁} {fs : S₁ → S₀} {gs : S₂ → S₀} {fs' : S₃ → S₂}
    {gs' : S₃ → S₁} (hl : ∀ a z, fl a = gl z → ∃ q, gl' q = a ∧ fl' q = z)
    (hs : ∀ a z, fs a = gs z → ∃ q, gs' q = a ∧ fs' q = z) (as : Stream' (L₁ × S₁))
    (zs : Stream' (L₂ × S₂)) (h : as.map (Prod.map fl fs) = zs.map (Prod.map gl gs)) :
    ∃ qs : Stream' (L₃ × S₃), qs.map (Prod.map gl' gs') = as ∧ qs.map (Prod.map fl' fs') = zs := by
  have hn (n : ℕ) :
      ∃ x : L₃ × S₃, Prod.map gl' gs' x = as.get n ∧ Prod.map fl' fs' x = zs.get n := by
    have e := congrArg (Stream'.get · n) h
    obtain ⟨q, hq, hq'⟩ := hl _ _ (congrArg Prod.fst e)
    obtain ⟨r, hr, hr'⟩ := hs _ _ (congrArg Prod.snd e)
    exact ⟨(q, r), Prod.ext hq hr, Prod.ext hq' hr'⟩
  choose qs hqs using hn
  exact ⟨qs, Stream'.ext fun n => (hqs n).1, Stream'.ext fun n => (hqs n).2⟩

end Run

/-- Runs indexed by their states and labels. -/
abbrev Runs (S L : Type) := Run L S

namespace Run

/-- Runs indexed by their states and labels. -/
instance instIndexedObs : IndexedObs Runs where
  map := mapHom
  obj_map _ _ := rfl
  map_id r := Run.ext rfl (Tail.map_id r.tail)
  map_map _ _ _ _ r := Run.ext rfl (Tail.map_map _ _ r.tail)
  prefixLift h g p q' hq := by
    rw [prefix_iff] at hq
    obtain ⟨s, xs | w⟩ := p <;> obtain ⟨u, ys | w'⟩ := q' <;> obtain ⟨hi, hq⟩ := hq
    · refine ⟨⟨s, .fin (xs.take ys.length)⟩, prefix_iff.mpr ⟨rfl, List.take_prefix _ _⟩,
        Run.ext hi.symm ?_⟩
      change Tail.fin ((xs.take _).map _) = .fin ys
      rw [List.map_take]
      exact congrArg Tail.fin (List.prefix_iff_eq_take.mp hq).symm
    · exact hq.elim
    · refine ⟨⟨s, .fin (w.take ys.length)⟩,
        prefix_iff.mpr ⟨rfl, ⟨_, (Stream'.append_take_drop _ _).symm⟩⟩, Run.ext hi.symm ?_⟩
      change Tail.fin ((w.take _).map _) = .fin ys
      rw [Stream'.map_take]
      exact congrArg Tail.fin (Tail.take_of_eq_append hq.choose_spec)
    · exact ⟨⟨s, .inf w⟩, Prefix.refl _, Run.ext hi.symm (congrArg Tail.inf hq.symm)⟩
  contLift {S S' L L' h g} hh hg p r' hr := by
    rw [prefix_iff] at hr
    have hF : Function.Surjective (Prod.map g h) := hg.prodMap hh
    obtain ⟨s, xs | w⟩ := p <;> obtain ⟨u, ys | w'⟩ := r' <;> obtain ⟨hi, hr⟩ := hr
    · obtain ⟨t', ht'⟩ := hr
      refine ⟨⟨s, .fin (xs ++ t'.map (Function.surjInv hF))⟩,
        prefix_iff.mpr ⟨rfl, List.prefix_append _ _⟩, Run.ext hi ?_⟩
      change Tail.fin ((xs ++ _).map _) = .fin ys
      rw [List.map_append, List.map_map, Function.comp_def]
      simp only [Function.surjInv_eq hF, List.map_id']
      exact congrArg Tail.fin ht'
    · obtain ⟨t', ht'⟩ := hr
      refine ⟨⟨s, .inf (xs ++ₛ t'.map (Function.surjInv hF))⟩,
        prefix_iff.mpr ⟨rfl, ⟨_, rfl⟩⟩, Run.ext hi ?_⟩
      change Tail.inf ((xs ++ₛ _).map _) = .inf w'
      rw [Stream'.map_append_stream, Stream'.map_map,
        show Stream'.map (Prod.map g h ∘ Function.surjInv hF) t' = t' from
          Stream'.ext fun n => Function.surjInv_eq hF _, ← ht']
    · exact hr.elim
    · exact ⟨⟨s, .inf w⟩, Prefix.refl _, Run.ext hi (congrArg Tail.inf hr)⟩
  pullback hs hl a z h := by
    obtain ⟨q, hq, hq'⟩ := hs a.init z.init (congrArg Run.init h)
    have ht := congrArg Run.tail h
    obtain ⟨_, xs | w⟩ := a <;> obtain ⟨_, ys | w'⟩ := z <;>
      simp only [mapHom, map, Tail.map, Tail.fin.injEq, Tail.inf.injEq, reduceCtorEq] at ht
    · obtain ⟨qs, hg, hf⟩ := steps_pullback hl hs xs ys ht
      exact ⟨⟨q, .fin qs⟩, Run.ext hq (congrArg Tail.fin hg), Run.ext hq' (congrArg Tail.fin hf)⟩
    · obtain ⟨qs, hg, hf⟩ := stream_pullback hl hs w w' ht
      exact ⟨⟨q, .inf qs⟩, Run.ext hq (congrArg Tail.inf hg), Run.ext hq' (congrArg Tail.inf hf)⟩
  linear _ _ := instLinearPrefix
  cancel _ _ := instLeftCancel
  prefix_unit {S L p o} h := by
    rw [prefix_iff] at h
    obtain ⟨s, xs | w⟩ := p
    · exact Run.ext h.1 (congrArg Tail.fin (List.prefix_nil.mp h.2))
    · exact h.2.elim
  unit_of_map {S S' L L' h g p o} e := by
    have ht := congrArg Run.tail e
    obtain ⟨s, xs | w⟩ := p
    · exact Run.ext rfl (congrArg Tail.fin (List.map_eq_nil_iff.mp (Tail.fin.inj ht)))
    · cases ht

open Cmd Indexed in
example {S : Type} (c d e : Cmd (Flagged.fails (Runs S Agent))) :
    par (span (Runs S)) (par (span (Runs S)) c d) e =
      par (span (Runs S)) c (par (span (Runs S)) d e) :=
  par_assoc' c d e

variable {L S : Type*}

noncomputable example : RGAlgebra.SeqAlgebra (Cmd (Flagged.fails (Run L S))) := inferInstance

open Cmd in
example (c d e : Cmd (Flagged.fails (Run L S))) : c ⋒ d ⋒ e = c ⋒ (d ⋒ e) :=
  conj_assoc c d e

end Run

end Obs
