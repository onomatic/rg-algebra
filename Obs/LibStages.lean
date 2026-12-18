import Obs.LibRuns

/-!
# Liberation at the first and last states of runs

Liberating a variable `x` makes it arbitrary in every state of a run (`Obs.Cmd.instLiberation`).
Meinicke and Hayes also liberate it in the first state only, `F x`, and in the last state only,
`L x` (`RGAlgebra.LiberationStages`). Over runs, each of the three is a saturation: the runs
equivalent to one of the command's, for an equivalence of flagged runs (`Cmd.sat`).

* `E x`: the same run after forgetting `x` everywhere (`lib_eq_sat`).
* `F x`: the same run with `x` varied in its first state (`firstRel`).
* `L x`: the same run with `x` varied in its last state (`lastRel`). A run that aborts is left
  alone: an abort's observations include every extension of it, which varying its state would
  have to vary too. An infinite run has no last state.

A saturation by an equivalence that respects the order of observations is a closure with the
cylindric law (`Cmd.sat_inf`) and preserves joins (`Cmd.sat_sSup`); two commute when their
relations do (`Cmd.sat_comm`).

`F x` is also a cylindrification, along setting `x` in the first state to a fixed value
(`first_eq_cyl`), so it is modular for `⋒` and `∥` (66). Each law about tests, steps and
the other liberations is a fact about the relations (`firstRel_comm`, `libRel_lastRel_comm`,
`libRel_of_firstRel`, ...). The sequential laws (59) and (60) take a concatenation of runs, each
like one of the two commands' up to `x`, to one of the two commands' runs made to meet at the
junction (`Cmd.seq_le_of_join`).

## Main definitions

* `SatRel`, `Cmd.sat` : saturation of commands by an equivalence respecting the order.
* `Run.reinit`, `Run.withLast` : a run with its first, or last, state replaced.
* `firstRel`, `lastRel`, `libRel` : varying `x` in the first state, the last, or every state.
* `Cmd.first`, `Cmd.last` : liberation at the first and the last state.

## Main results

* `Cmd.sat_inf`, `Cmd.sat_sSup`, `Cmd.sat_comm` : saturations are closures with the cylindric
  law, preserving joins, commuting when their relations do.
* `lib_eq_sat` : liberation over runs is the saturation by forgetting `x`.
* `Cmd.first_test`, `Cmd.last_test`, `Cmd.first_stepCmd`, `Cmd.last_stepCmd`.
* `Cmd.first_conj`, `Cmd.first_par` : (66), through `first_eq_cyl`.
* `Cmd.lib_seq_first`, `Cmd.lib_last_seq` : (59) and (60).
* `Cmd.instLiberationStages` : commands over runs, with named variables, have liberation at the
  first and last states.
-/

namespace Obs

open Set SeqObs

/-! ### Saturation -/

section Sat

variable {α : Type*} [Preorder α] {Z : Set α}

/-- An equivalence of observations whose saturations of commands are commands: below an
equivalent of `b` is an equivalent of what is below `b`, and the immediate failures are kept. -/
structure SatRel (Z : Set α) (R : α → α → Prop) : Prop where
  refl (a : α) : R a a
  symm {a b : α} : R a b → R b a
  trans {a b c : α} : R a b → R b c → R a c
  back {a b b' : α} : a ≤ b → R b b' → ∃ a', R a a' ∧ a' ≤ b'
  bot {a a' : α} : a ∈ lowerClosure Z → R a a' → a' ∈ lowerClosure Z

namespace Cmd

variable {R R' : α → α → Prop}

/-- The observations equivalent to one of the command's. -/
def sat (hR : SatRel Z R) (c : Cmd Z) : Cmd Z :=
  ⟨⟨{a | ∃ b ∈ c.carrier, R a b}, fun _ _ hle ⟨_, hb, hab⟩ =>
    let ⟨a'', h₁, h₂⟩ := hR.back hle hab
    ⟨a'', c.carrier.lower h₂ hb, h₁⟩⟩,
    fun z hz => ⟨z, c.fails hz, hR.refl z⟩⟩

theorem mem_sat {hR : SatRel Z R} {c : Cmd Z} {a : α} :
    a ∈ (sat hR c).carrier ↔ ∃ b ∈ c.carrier, R a b := Iff.rfl

theorem le_sat (hR : SatRel Z R) (c : Cmd Z) : c ≤ sat hR c :=
  fun a ha => ⟨a, ha, hR.refl a⟩

theorem sat_mono (hR : SatRel Z R) {c d : Cmd Z} (h : c ≤ d) : sat hR c ≤ sat hR d :=
  fun _ ⟨b, hb, hab⟩ => ⟨b, h hb, hab⟩

theorem sat_le_sat (hR : SatRel Z R) (hR' : SatRel Z R') (h : ∀ a b, R a b → R' a b)
    (c : Cmd Z) : sat hR c ≤ sat hR' c :=
  fun _ ⟨b, hb, hab⟩ => ⟨b, hb, h _ _ hab⟩

theorem sat_sat (hR : SatRel Z R) (c : Cmd Z) : sat hR (sat hR c) = sat hR c :=
  le_antisymm (fun _ ⟨_, ⟨b, hb, hmb⟩, ham⟩ => ⟨b, hb, hR.trans ham hmb⟩) (le_sat hR _)

/-- The cylindric law. -/
theorem sat_inf (hR : SatRel Z R) (c d : Cmd Z) : sat hR (c ⊓ sat hR d) = sat hR c ⊓ sat hR d :=
  le_antisymm
    (le_inf (sat_mono hR inf_le_left) ((sat_mono hR inf_le_right).trans (sat_sat hR d).le))
    fun _ ⟨⟨b, hb, hab⟩, ⟨e, he, hae⟩⟩ =>
      ⟨b, ⟨hb, e, he, hR.trans (hR.symm hab) hae⟩, hab⟩

theorem sat_sSup (hR : SatRel Z R) (S : Set (Cmd Z)) : sat hR (sSup S) = ⨆ c ∈ S, sat hR c := by
  refine Cmd.ext (SetLike.ext fun a => ?_)
  rw [mem_sat, mem_biSup]
  simp only [sSup_eq_iSup, mem_biSup]
  constructor
  · rintro ⟨b, hb | ⟨c, hc, hbc⟩, hab⟩
    · exact Or.inl (hR.bot hb (hR.symm hab))
    · exact Or.inr ⟨c, hc, b, hbc, hab⟩
  · rintro (ha | ⟨c, hc, b, hbc, hab⟩)
    · exact ⟨a, Or.inl ha, hR.refl a⟩
    · exact ⟨b, Or.inr ⟨c, hc, hbc⟩, hab⟩

/-- Saturations commute when their relations do. -/
theorem sat_comm (hR : SatRel Z R) (hR' : SatRel Z R')
    (h : ∀ a b, (∃ m, R a m ∧ R' m b) → ∃ m, R' a m ∧ R m b) (c : Cmd Z) :
    sat hR (sat hR' c) = sat hR' (sat hR c) := by
  have h' : ∀ a b, (∃ m, R' a m ∧ R m b) → ∃ m, R a m ∧ R' m b := fun a b ⟨m, ham, hmb⟩ =>
    let ⟨m', hbm', hm'a⟩ := h b a ⟨m, hR.symm hmb, hR'.symm ham⟩
    ⟨m', hR.symm hm'a, hR'.symm hbm'⟩
  refine le_antisymm (fun a ha => ?_) fun a ha => ?_
  · obtain ⟨m, hm, ham⟩ := mem_sat.mp ha
    obtain ⟨b, hb, hmb⟩ := mem_sat.mp hm
    obtain ⟨m', ham', hm'b⟩ := h a b ⟨m, ham, hmb⟩
    exact mem_sat.mpr ⟨m', mem_sat.mpr ⟨b, hb, hm'b⟩, ham'⟩
  · obtain ⟨m, hm, ham⟩ := mem_sat.mp ha
    obtain ⟨b, hb, hmb⟩ := mem_sat.mp hm
    obtain ⟨m', ham', hm'b⟩ := h' a b ⟨m, ham, hmb⟩
    exact mem_sat.mpr ⟨m', mem_sat.mpr ⟨b, hb, hm'b⟩, ham'⟩

end Cmd

end Sat

/-! ### States -/

section States

open RGAlgebra (Vars vary mem_vary vary_refl vary_symm vary_trans)

variable {σ : Type} {V : Type*} [Vars σ V]

/-- Varying two variables in turn, in either order. -/
theorem vary_vary_comm {x y : V} {s m t : σ} (h₁ : (s, m) ∈ vary x) (h₂ : (m, t) ∈ vary y) :
    ∃ m', (s, m') ∈ vary y ∧ (m', t) ∈ vary x := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨m, h₁, h₂⟩
  obtain ⟨a, rfl⟩ := mem_vary.mp h₁
  obtain ⟨b, rfl⟩ := mem_vary.mp h₂
  refine ⟨(Vars.lens y).set s b, mem_vary.mpr ⟨b, rfl⟩, mem_vary.mpr ⟨a, ?_⟩⟩
  exact (Vars.set_comm hxy s a b).symm

end States

/-! ### Runs with a state replaced -/

namespace Run

variable {L S : Type*}

/-- The run with its first state replaced. -/
def reinit (r : Run L S) (s : S) : Run L S := ⟨s, r.tail⟩

@[simp] theorem reinit_init (r : Run L S) (s : S) : (r.reinit s).init = s := rfl
@[simp] theorem reinit_tail (r : Run L S) (s : S) : (r.reinit s).tail = r.tail := rfl
@[simp] theorem reinit_self (r : Run L S) : r.reinit r.init = r := rfl
@[simp] theorem reinit_reinit (r : Run L S) (s t : S) : (r.reinit s).reinit t = r.reinit t := rfl

theorem prefix_reinit {p q : Run L S} (h : Prefix p q) (s : S) :
    Prefix (p.reinit s) (q.reinit s) := by
  rw [prefix_iff] at h ⊢
  exact ⟨rfl, h.2⟩

theorem joint_reinit {p q : Run L S} (h : Joint p q) (s : S) :
    Joint (p.reinit s) (q.reinit s) :=
  let ⟨r, hp, hq⟩ := h
  ⟨r.reinit s, prefix_reinit hp s, prefix_reinit hq s⟩

theorem tgt_reinit_eq_none {r : Run L S} {s : S} : tgt (r.reinit s) = none ↔ tgt r = none := by
  obtain ⟨_, _ | _⟩ := r <;> simp [reinit, tgt_fin, tgt_inf]

/-- A list of steps with the state of its last step replaced. -/
def setLast : List (L × S) → S → List (L × S)
  | [], _ => []
  | [(l, _)], s => [(l, s)]
  | p :: q :: xs, s => p :: setLast (q :: xs) s

theorem setLast_length : ∀ (xs : List (L × S)) (s : S), (setLast xs s).length = xs.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: q :: xs, s => congrArg (· + 1) (setLast_length (q :: xs) s)

theorem setLast_setLast : ∀ (xs : List (L × S)) (s t : S),
    setLast (setLast xs s) t = setLast xs t
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p :: q :: xs, s, t => by
    change setLast (p :: setLast (q :: xs) s) t = p :: setLast (q :: xs) t
    obtain ⟨r, ys, e⟩ : ∃ r ys, setLast (q :: xs) s = r :: ys := by
      cases xs <;> exact ⟨_, _, rfl⟩
    rw [e]
    change p :: setLast (r :: ys) t = p :: setLast (q :: xs) t
    rw [← e, setLast_setLast]

theorem endOf_setLast : ∀ (s₀ : S) (xs : List (L × S)) (s : S), xs ≠ [] →
    endOf s₀ (setLast xs s) = s
  | _, [], _, h => absurd rfl h
  | _, [_], _, _ => rfl
  | s₀, p :: q :: xs, s, _ => by
    change endOf s₀ ([p] ++ setLast (q :: xs) s) = s
    rw [endOf_append]
    exact endOf_setLast _ _ _ (List.cons_ne_nil _ _)

theorem setLast_self : ∀ (s₀ : S) (xs : List (L × S)), setLast xs (endOf s₀ xs) = xs
  | _, [] => rfl
  | _, [_] => rfl
  | s₀, p :: q :: xs => by
    change p :: setLast (q :: xs) (endOf s₀ ([p] ++ (q :: xs))) = p :: q :: xs
    rw [endOf_append, setLast_self]

/-- A proper prefix of a list of steps is a prefix of it with its last state replaced. -/
theorem prefix_setLast : ∀ {ys xs : List (L × S)} (s : S), ys <+: xs →
    ys.length < xs.length → ys <+: setLast xs s
  | [], _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, h, _ => absurd h.length_le (by simp)
  | y :: ys, [x], s, h, hl => by simp at hl
  | y :: ys, x :: x' :: xs, s, h, hl => by
    obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.mp h
    exact List.cons_prefix_cons.mpr ⟨rfl, prefix_setLast s h' (by simpa using hl)⟩

/-- The run with its last state replaced, if it has one. -/
def withLast (r : Run L S) (s : S) : Run L S :=
  match r.tail with
  | .fin [] => ⟨s, .fin []⟩
  | .fin xs => ⟨r.init, .fin (setLast xs s)⟩
  | .inf _ => r

theorem withLast_inf (s₀ : S) (w : Stream' (L × S)) (s : S) :
    (⟨s₀, .inf w⟩ : Run L S).withLast s = ⟨s₀, .inf w⟩ := rfl

theorem withLast_unit (s₀ s : S) : (⟨s₀, .fin []⟩ : Run L S).withLast s = ⟨s, .fin []⟩ := rfl

theorem withLast_cons (s₀ : S) (x : L × S) (xs : List (L × S)) (s : S) :
    (⟨s₀, .fin (x :: xs)⟩ : Run L S).withLast s = ⟨s₀, .fin (setLast (x :: xs) s)⟩ := rfl

theorem withLast_of_tgt_none {r : Run L S} (h : tgt r = none) (s : S) : r.withLast s = r := by
  obtain ⟨_, _ | _⟩ := r
  · cases h
  · rfl

theorem tgt_withLast {r : Run L S} {e : S} (h : tgt r = some e) (s : S) :
    tgt (r.withLast s) = some s := by
  obtain ⟨s₀, (_ | ⟨x, xs⟩) | w⟩ := r
  · rfl
  · rw [withLast_cons, tgt_fin, endOf_setLast _ _ _ (List.cons_ne_nil _ _)]
  · cases h

theorem withLast_withLast (r : Run L S) (s t : S) : (r.withLast s).withLast t = r.withLast t := by
  obtain ⟨s₀, (_ | ⟨x, xs⟩) | w⟩ := r
  · rfl
  · rw [withLast_cons, withLast_cons]
    obtain ⟨y, ys, e⟩ : ∃ y ys, setLast (x :: xs) s = y :: ys := by
      cases xs <;> exact ⟨_, _, rfl⟩
    rw [e, withLast_cons, ← e, setLast_setLast]
  · rfl

theorem withLast_tgt {r : Run L S} {e : S} (h : tgt r = some e) : r.withLast e = r := by
  obtain ⟨s₀, (_ | ⟨x, xs⟩) | w⟩ := r
  · exact (congrArg (⟨·, Tail.fin []⟩ : S → Run L S) (Option.some_injective _ h)).symm
  · change some (endOf s₀ (x :: xs)) = some e at h
    rw [withLast_cons, ← Option.some_injective _ h, setLast_self]
  · cases h

/-- A prefix of a run that only begins is the run. -/
theorem eq_of_prefix_unit {p : Run L S} {s : S} (h : Prefix p (⟨s, .fin []⟩ : Run L S)) :
    p = ⟨s, .fin []⟩ := by
  obtain ⟨hi, hp⟩ := prefix_iff.mp h
  obtain ⟨t, ys | w⟩ := p
  · exact Run.ext hi (congrArg Tail.fin (List.prefix_nil.mp hp))
  · exact hp.elim

/-- A prefix of a run is the run, or a prefix of it with its last state replaced. -/
theorem prefix_withLast {p r : Run L S} (h : Prefix p r) (s : S) :
    p = r ∨ Prefix p (r.withLast s) := by
  obtain ⟨s₀, (_ | ⟨x, xs⟩) | w⟩ := r
  · exact Or.inl (eq_of_prefix_unit h)
  · obtain ⟨hi, hp⟩ := prefix_iff.mp h
    obtain ⟨t, ys | w'⟩ := p
    · change ys <+: x :: xs at hp
      rcases hp.length_le.lt_or_eq with hl | hl
      · refine Or.inr (prefix_iff.mpr ⟨hi, ?_⟩)
        rw [withLast_cons]
        exact prefix_setLast s hp hl
      · exact Or.inl (Run.ext hi (congrArg Tail.fin (hp.eq_of_length hl)))
    · exact hp.elim
  · exact Or.inr h

theorem withLast_reinit_of_ne {r : Run L S} (h : r.tail ≠ .fin []) (s t : S) :
    (r.withLast s).reinit t = (r.reinit t).withLast s := by
  obtain ⟨s₀, (_ | ⟨x, xs⟩) | w⟩ := r
  · exact absurd rfl h
  · rfl
  · rfl

theorem withLast_init_of_ne {r : Run L S} (h : r.tail ≠ .fin []) (s : S) :
    (r.withLast s).init = r.init := by
  obtain ⟨s₀, (_ | ⟨x, xs⟩) | w⟩ := r
  · exact absurd rfl h
  · rfl
  · rfl

end Run

namespace Flagged

variable {L S : Type*}

/-- The flagged run with its first state replaced. -/
def reinit (a : Flagged (Run L S)) (s : S) : Flagged (Run L S) := ⟨a.obs.reinit s, a.st⟩

/-- The flagged run with its last state replaced, if it has one. -/
def withLast (a : Flagged (Run L S)) (s : S) : Flagged (Run L S) := ⟨a.obs.withLast s, a.st⟩

@[simp] theorem reinit_obs (a : Flagged (Run L S)) (s : S) : (a.reinit s).obs = a.obs.reinit s :=
  rfl
@[simp] theorem reinit_st (a : Flagged (Run L S)) (s : S) : (a.reinit s).st = a.st := rfl
@[simp] theorem reinit_self (a : Flagged (Run L S)) : a.reinit a.obs.init = a := rfl
@[simp] theorem reinit_reinit (a : Flagged (Run L S)) (s t : S) :
    (a.reinit s).reinit t = a.reinit t := rfl
@[simp] theorem withLast_obs (a : Flagged (Run L S)) (s : S) :
    (a.withLast s).obs = a.obs.withLast s := rfl
@[simp] theorem withLast_st (a : Flagged (Run L S)) (s : S) : (a.withLast s).st = a.st := rfl

theorem init_eq_of_le {a b : Flagged (Run L S)} (h : a ≤ b) : a.obs.init = b.obs.init :=
  src_eq_of_le h

/-- Replacing the first state keeps the order. -/
theorem le_reinit {a b : Flagged (Run L S)} (h : a ≤ b) (s : S) : a.reinit s ≤ b.reinit s := by
  rcases le_iff.mp h with rfl | ⟨hf, hp⟩ | ⟨ha, hp⟩ | ⟨hf, ha, hj⟩ | ⟨e, hi⟩
  · exact le_rfl
  · exact le_of_fail hf (Run.prefix_reinit hp s)
  · exact le_of_abort ha (Run.prefix_reinit hp s)
  · exact le_of_joint hf ha (Run.joint_reinit hj s)
  · exact le_of_tgt_none (by simp [e]) (Run.tgt_reinit_eq_none.mpr hi)

/-- And `⊑`. -/
theorem wle_reinit {a b : Flagged (Run L S)} (h : WLe a b) (s : S) :
    WLe (a.reinit s) (b.reinit s) :=
  h.imp (fun e => by rw [e]) fun ⟨ha, hp⟩ => ⟨ha, Run.prefix_reinit hp s⟩

/-- Below an immediate failure is the immediate failure. -/
theorem eq_of_le_fails {a : Flagged (Run L S)} {o : S} (h : a ≤ ⟨unit o, .fail⟩) :
    a = ⟨unit o, .fail⟩ := by
  rcases le_iff.mp h with e | ⟨hf, hp⟩ | ⟨ha, -⟩ | ⟨-, ha, -⟩ | ⟨e, hi⟩
  · exact e
  · exact Flagged.ext (Run.eq_of_prefix_unit hp) hf
  · cases ha
  · cases ha
  · rw [e] at hi
    cases hi

end Flagged

/-! ### Varying the first and the last state -/

section Rel

open RGAlgebra (Vars vary mem_vary vary_refl vary_symm vary_trans)

variable {σ : Type} {V : Type*} [Vars σ V] {L : Type}

/-- `b` is `a` with `x` varied in its first state. -/
def firstRel (x : V) (a b : Flagged (Run L σ)) : Prop :=
  b = a.reinit b.obs.init ∧ (a.obs.init, b.obs.init) ∈ vary x

/-- `b` is `a` with `x` varied in its last state. A run that aborts, or does not end, is left
alone. -/
def lastRel (x : V) (a b : Flagged (Run L σ)) : Prop :=
  a = b ∨ (a.st ≠ .abort ∧ ∃ e e', tgt a.obs = some e ∧ (e, e') ∈ vary x ∧ b = a.withLast e')

theorem firstRel_satRel (x : V) : SatRel (Flagged.fails (Runs σ L)) (firstRel (L := L) x) where
  refl a := ⟨rfl, vary_refl x _⟩
  symm {a b} h := by
    obtain ⟨hb, hv⟩ := h
    refine ⟨?_, vary_symm hv⟩
    rw [hb, Flagged.reinit_reinit, Flagged.reinit_self]
  trans {a b c} h₁ h₂ := by
    obtain ⟨hb, hv⟩ := h₁
    obtain ⟨hc, hv'⟩ := h₂
    refine ⟨?_, vary_trans hv hv'⟩
    rw [hc, hb, Flagged.reinit_reinit]
    rfl
  back {a b b'} h hb := by
    obtain ⟨hb', hv⟩ := hb
    refine ⟨a.reinit b'.obs.init, ⟨rfl, Flagged.init_eq_of_le h ▸ hv⟩, ?_⟩
    rw [hb']
    exact Flagged.le_reinit h _
  bot {a a'} ha h := by
    obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp ha
    obtain ⟨ha', -⟩ := h
    refine mem_lowerClosure.mpr ⟨⟨unit a'.obs.init, .fail⟩, ⟨_, rfl⟩, ?_⟩
    rw [ha']
    exact Flagged.le_reinit hle _

theorem lastRel_satRel (x : V) : SatRel (Flagged.fails (Runs σ L)) (lastRel (L := L) x) where
  refl a := Or.inl rfl
  symm {a b} h := by
    rcases h with rfl | ⟨hab, e, e', he, hv, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨hab, e', e, Run.tgt_withLast he e', vary_symm hv, ?_⟩
      exact Flagged.ext (by simp [Run.withLast_withLast, Run.withLast_tgt he]) rfl
  trans {a b c} h₁ h₂ := by
    rcases h₁ with rfl | ⟨hab, e, e', he, hv, rfl⟩
    · exact h₂
    rcases h₂ with rfl | ⟨-, f, f', hf, hv', rfl⟩
    · exact Or.inr ⟨hab, e, e', he, hv, rfl⟩
    · have hf' : f = e' := Option.some_injective _ ((hf.symm.trans (Run.tgt_withLast he e')))
      subst hf'
      refine Or.inr ⟨hab, e, f', he, vary_trans hv hv', ?_⟩
      exact Flagged.ext (by simp [Run.withLast_withLast]) rfl
  back {a b b'} h hb := by
    rcases hb with rfl | ⟨hab, e, e', he, hv, rfl⟩
    · exact ⟨a, Or.inl rfl, h⟩
    rcases Flagged.le_iff.mp h with rfl | ⟨hf, hp⟩ | ⟨ha, -⟩ | ⟨-, ha, -⟩ | ⟨ho, hi⟩
    · exact ⟨_, Or.inr ⟨hab, e, e', he, hv, rfl⟩, le_rfl⟩
    · rcases Run.prefix_withLast hp e' with ho | hp'
      · refine ⟨a.withLast e', Or.inr ⟨by rw [hf]; decide, e, e', ho ▸ he, hv, rfl⟩, ?_⟩
        exact Flagged.le_of_fail hf (by rw [Flagged.withLast_obs, ho]; exact Prefix.refl _)
      · exact ⟨a, Or.inl rfl, Flagged.le_of_fail hf hp'⟩
    · exact absurd ha hab
    · exact absurd ha hab
    · rw [ho, he] at hi
      cases hi
  bot {a a'} ha h := by
    obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp ha
    have e := Flagged.eq_of_le_fails hle
    subst e
    rcases h with rfl | ⟨-, e, e', -, -, rfl⟩
    · exact ha
    · exact subset_lowerClosure ⟨e', rfl⟩

end Rel

/-! ### Mapping the states -/

namespace Run

variable {L S S' : Type*}

theorem setLast_map (h : S → S') : ∀ (xs : List (L × S)) (s : S),
    (setLast xs s).map (Prod.map id h) = setLast (xs.map (Prod.map id h)) (h s)
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: xs, s => by
    change Prod.map id h p :: (setLast (q :: xs) s).map (Prod.map id h) =
      Prod.map id h p :: setLast (Prod.map id h q :: xs.map (Prod.map id h)) (h s)
    rw [setLast_map h (q :: xs) s]
    rfl

theorem map_withLast (h : S → S') (r : Run L S) (s : S) :
    (r.withLast s).map h id = (r.map h id).withLast (h s) := by
  obtain ⟨s₀, (_ | ⟨x, xs⟩) | w⟩ := r
  · rfl
  · change (⟨h s₀, .fin ((setLast (x :: xs) s).map (Prod.map id h))⟩ : Run L S') = _
    rw [setLast_map]
    rfl
  · rfl

theorem map_reinit (h : S → S') (r : Run L S) (s : S) :
    (r.reinit s).map h id = (r.map h id).reinit (h s) := rfl

theorem tgt_map (h : S → S') (r : Run L S) : tgt (r.map h id) = (tgt r).map h := by
  obtain ⟨s₀, xs | w⟩ := r
  · exact congrArg some (endOf_map h id s₀ xs)
  · rfl

end Run

/-! ### Liberation everywhere, as a saturation -/

section Lib

open RGAlgebra (Vars vary mem_vary vary_refl vary_symm vary_trans rest_eq_rest)

variable {σ : Type} {V : Type*} [Vars σ V]

/-- Forgetting `x` in every state of a flagged run. -/
abbrev forget (x : V) : Relabel (Flagged.fails (Runs σ Agent))
    (Flagged.fails (Runs (RGAlgebra.Rest (Vars.lens (α := σ) x)) Agent)) :=
  restOf Runs Agent (Vars.lens x)

theorem forget_apply (x : V) (a : Flagged (Run Agent σ)) :
    forget x a = ⟨a.obs.map (RGAlgebra.rest x) id, a.st⟩ := rfl

/-- `b` is `a` after forgetting `x` in every state. -/
def libRel (x : V) (a b : Flagged (Run Agent σ)) : Prop := forget x a = forget x b

theorem libRel_satRel (x : V) : SatRel (Flagged.fails (Runs σ Agent)) (libRel (σ := σ) x) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
  back {a b b'} h hb := by
    obtain ⟨a', ha', e⟩ := (IndexedObs.lifts_restate (P := Runs) (L := Agent)
      (Quotient.mk_surjective (s := RGAlgebra.lensSetoid (Vars.lens x)))).le
      (show forget x a ≤ forget x b' from hb ▸ (forget x).monotone h)
    exact ⟨a', e.symm, ha'⟩
  bot {a a'} ha h := by
    obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp ha
    have e := Flagged.eq_of_le_fails hle
    subst e
    obtain ⟨⟨t, ys | w⟩, st⟩ := a'
    · have ho : Tail.fin ([] : List (Agent × RGAlgebra.Rest (Vars.lens x))) =
          Tail.fin (ys.map (Prod.map id (RGAlgebra.rest x))) := congrArg (fun z => z.obs.tail) h
      have hs : Status.fail = st := congrArg Flagged.st h
      have hy : ys = [] := List.map_eq_nil_iff.mp (Tail.fin.inj ho).symm
      subst hy hs
      exact subset_lowerClosure ⟨t, rfl⟩
    · have ho : Tail.fin ([] : List (Agent × RGAlgebra.Rest (Vars.lens x))) =
          Tail.inf (w.map (Prod.map id (RGAlgebra.rest x))) := congrArg (fun z => z.obs.tail) h
      cases ho

/-- Liberation over runs is the saturation by forgetting `x`. -/
theorem lib_eq_sat [Nonempty σ] (x : V) (c : Cmd (Flagged.fails (Runs σ Agent))) :
    RGAlgebra.Liberation.lib x c = Cmd.sat (libRel_satRel x) c := by
  rw [Cmd.lib_eq_libL]
  refine Cmd.ext (SetLike.ext fun a => ?_)
  change forget x a ∈ Obs.push (forget x) c.carrier ↔ _
  rw [mem_push]
  constructor
  · rintro ⟨b, hb, hab⟩
    obtain ⟨a', ha', e⟩ := (IndexedObs.lifts_restate (P := Runs) (L := Agent)
      (Quotient.mk_surjective (s := RGAlgebra.lensSetoid (Vars.lens x)))).le hab
    exact ⟨a', c.carrier.lower ha' hb, e.symm⟩
  · rintro ⟨b, hb, hab⟩
    exact ⟨b, hb, le_of_eq hab⟩

/-! ### The relations commute -/

theorem forget_reinit (x : V) (a : Flagged (Run Agent σ)) (s : σ) :
    forget x (a.reinit s) = (forget x a).reinit (RGAlgebra.rest x s) := rfl

theorem forget_withLast (x : V) (a : Flagged (Run Agent σ)) (s : σ) :
    forget x (a.withLast s) = (forget x a).withLast (RGAlgebra.rest x s) := by
  rw [forget_apply, forget_apply]
  exact Flagged.ext (Run.map_withLast _ _ _) rfl

/-- Varying the first state of one, after the other. -/
theorem firstRel_comm (x y : V) (a b : Flagged (Run Agent σ))
    (h : ∃ m, firstRel x a m ∧ firstRel y m b) : ∃ m, firstRel y a m ∧ firstRel x m b := by
  obtain ⟨m, ⟨hm, hv⟩, ⟨hb, hv'⟩⟩ := h
  obtain ⟨u, hu, hu'⟩ := vary_vary_comm hv hv'
  refine ⟨a.reinit u, ⟨rfl, hu⟩, ?_, hu'⟩
  rw [hb, hm]
  rfl

theorem lastRel_comm (x y : V) (a b : Flagged (Run Agent σ))
    (h : ∃ m, lastRel x a m ∧ lastRel y m b) : ∃ m, lastRel y a m ∧ lastRel x m b := by
  obtain ⟨m, h₁, h₂⟩ := h
  rcases h₁ with rfl | ⟨ham, e, e', he, hv, rfl⟩
  · exact ⟨b, h₂, Or.inl rfl⟩
  rcases h₂ with rfl | ⟨-, f, f', hf, hv', rfl⟩
  · exact ⟨a, Or.inl rfl, Or.inr ⟨ham, e, e', he, hv, rfl⟩⟩
  have hfe : f = e' := Option.some_injective _ (hf.symm.trans (Run.tgt_withLast he e'))
  subst hfe
  obtain ⟨u, hu, hu'⟩ := vary_vary_comm hv hv'
  refine ⟨a.withLast u, Or.inr ⟨ham, e, u, he, hu, rfl⟩,
    Or.inr ⟨ham, u, f', Run.tgt_withLast he u, hu', ?_⟩⟩
  exact Flagged.ext (by simp [Run.withLast_withLast]) rfl

theorem firstRel_lastRel_comm (x y : V) (a b : Flagged (Run Agent σ))
    (h : ∃ m, firstRel x a m ∧ lastRel y m b) : ∃ m, lastRel y a m ∧ firstRel x m b := by
  obtain ⟨m, ⟨hm, hv⟩, h₂⟩ := h
  rcases h₂ with rfl | ⟨hst, e, e', he, hv', rfl⟩
  · exact ⟨a, Or.inl rfl, hm, hv⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = a.reinit t := ⟨_, hm⟩
  obtain ⟨⟨s₀, (_ | ⟨z, zs⟩) | w⟩, st⟩ := a
  · -- A run that only begins: its first state is its last.
    have het : e = t := (Option.some_injective _ he).symm
    subst het
    obtain ⟨u, hu, hu'⟩ := vary_vary_comm hv hv'
    exact ⟨⟨⟨u, .fin []⟩, st⟩, Or.inr ⟨hst, s₀, u, rfl, hu, rfl⟩, rfl, hu'⟩
  · -- Otherwise the first and last states are different positions.
    refine ⟨⟨⟨s₀, .fin (Run.setLast (z :: zs) e')⟩, st⟩, Or.inr ⟨hst, e, e', he, hv', rfl⟩, rfl, hv⟩
  · cases he

theorem rest_init_of_libRel {x : V} {a b : Flagged (Run Agent σ)} (h : libRel x a b) :
    (a.obs.init, b.obs.init) ∈ vary x :=
  rest_eq_rest.mp (congrArg (fun z => z.obs.init) h)

/-- Forgetting `x` everywhere, then varying `y` in the first state. -/
theorem libRel_firstRel_comm (x y : V) (a b : Flagged (Run Agent σ))
    (h : ∃ m, libRel x a m ∧ firstRel y m b) : ∃ m, firstRel y a m ∧ libRel x m b := by
  obtain ⟨m, ham, hb, hv⟩ := h
  obtain ⟨u, hu, hu'⟩ := vary_vary_comm (rest_init_of_libRel ham) hv
  refine ⟨a.reinit u, ⟨rfl, hu⟩, ?_⟩
  rw [hb]
  change forget x (a.reinit u) = forget x (m.reinit _)
  rw [forget_reinit, forget_reinit, ham, rest_eq_rest.mpr hu']

/-- Forgetting `x` everywhere, then varying `y` in the last state. -/
theorem libRel_lastRel_comm (x y : V) (a b : Flagged (Run Agent σ))
    (h : ∃ m, libRel x a m ∧ lastRel y m b) : ∃ m, lastRel y a m ∧ libRel x m b := by
  obtain ⟨m, ham, hmb⟩ := h
  rcases hmb with rfl | ⟨hst, e, e', he, hv, rfl⟩
  · exact ⟨a, Or.inl rfl, ham⟩
  have hst' : a.st = m.st := by
    have := congrArg Flagged.st (show forget x a = forget x m from ham)
    exact this
  have ht : (tgt a.obs).map (RGAlgebra.rest x) = some (RGAlgebra.rest x e) := by
    rw [← Run.tgt_map, ← Option.map_some, ← he, ← Run.tgt_map]
    exact congrArg (fun z => tgt z.obs) ham
  obtain ⟨ea, hea, hrest⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨u, hu, hu'⟩ := vary_vary_comm (rest_eq_rest.mp hrest) hv
  refine ⟨a.withLast u, Or.inr ⟨hst' ▸ hst, ea, u, hea, hu, rfl⟩, ?_⟩
  change forget x (a.withLast u) = forget x (m.withLast e')
  rw [forget_withLast, forget_withLast, ham, rest_eq_rest.mpr hu']

/-- (37) Varying the first state is among varying every state. -/
theorem libRel_of_firstRel {x : V} {a b : Flagged (Run Agent σ)} (h : firstRel x a b) :
    libRel x a b := by
  obtain ⟨hb, hv⟩ := h
  rw [hb]
  change forget x a = forget x (a.reinit _)
  rw [forget_reinit, ← rest_eq_rest.mpr hv]
  rfl

/-- (38) And so is varying the last. -/
theorem libRel_of_lastRel {x : V} {a b : Flagged (Run Agent σ)} (h : lastRel x a b) :
    libRel x a b := by
  rcases h with rfl | ⟨-, e, e', he, hv, rfl⟩
  · rfl
  change forget x a = forget x (a.withLast e')
  rw [forget_withLast, ← rest_eq_rest.mpr hv]
  refine Flagged.ext (Run.withLast_tgt ?_).symm rfl
  rw [forget_apply, Run.tgt_map, he]
  rfl

/-! ### Liberation at the first and last states -/

namespace Cmd

/-- `c` with `x` made arbitrary in the first state of its runs. -/
def first (x : V) (c : Cmd (Flagged.fails (Runs σ Agent))) : Cmd (Flagged.fails (Runs σ Agent)) :=
  sat (firstRel_satRel x) c

/-- `c` with `x` made arbitrary in the last state of its runs. -/
def last (x : V) (c : Cmd (Flagged.fails (Runs σ Agent))) : Cmd (Flagged.fails (Runs σ Agent)) :=
  sat (lastRel_satRel x) c

end Cmd

end Lib

/-! ### Tests and steps -/

section Leaves

open RGAlgebra (Vars vary mem_vary vary_refl vary_symm vary_trans libS firstR lastR)
open StepObs

variable {σ : Type} {V : Type*} [Vars σ V]

theorem le_done_cases {b : Flagged (Run Agent σ)} {q : Run Agent σ} (h : b ≤ ⟨q, .done⟩)
    (hq : tgt q ≠ none) : b = ⟨q, .done⟩ ∨ (b.st = .fail ∧ Prefix b.obs q) := by
  rcases Flagged.le_iff.mp h with e | hp | ⟨ha, -⟩ | ⟨-, ha, -⟩ | ⟨e, hi⟩
  · exact Or.inl e
  · exact Or.inr hp
  · cases ha
  · cases ha
  · exact absurd (by rw [← show b.obs = q from e]; exact hi) hq

theorem prefix_step_cases {p : Run Agent σ} {s t : σ} {l : Agent}
    (h : Prefix p (⟨s, .fin [(l, t)]⟩ : Run Agent σ)) :
    p = ⟨s, .fin []⟩ ∨ p = ⟨s, .fin [(l, t)]⟩ := by
  obtain ⟨hi, hp⟩ := Run.prefix_iff.mp h
  obtain ⟨u, ys | w⟩ := p
  · change ys <+: [(l, t)] at hp
    change u = s at hi
    subst hi
    rcases List.prefix_cons_iff.mp hp with rfl | ⟨zs, rfl, hz⟩
    · exact Or.inl rfl
    · rw [List.prefix_nil.mp hz]
      exact Or.inr rfl
  · exact hp.elim

namespace Cmd

theorem first_test (x : V) (p : Set σ) :
    first x (test p : Cmd (Flagged.fails (Runs σ Agent))) = test (libS x p) := by
  refine Cmd.ext (SetLike.ext fun a => ?_)
  change (∃ b ∈ (test p : Cmd (Flagged.fails (Runs σ Agent))).carrier, firstRel x a b) ↔ _
  rw [mem_test]
  constructor
  · rintro ⟨b, hb, hab⟩
    rcases mem_test.mp hb with hb | ⟨hp, hb⟩
    · exact Or.inl ((firstRel_satRel x).bot hb ((firstRel_satRel x).symm hab))
    have ha : a = b.reinit a.obs.init := ((firstRel_satRel x).symm hab).1
    refine Or.inr ⟨⟨_, hp, hab.2⟩, ?_⟩
    rw [ha]
    exact Flagged.le_reinit hb _
  · rintro (ha | ⟨⟨t, ht, hv⟩, ha⟩)
    · exact ⟨a, mem_of_mem_bot _ ha, (firstRel_satRel x).refl a⟩
    · refine ⟨a.reinit t, mem_test.mpr (Or.inr ⟨ht, Flagged.le_reinit ha t⟩), rfl, hv⟩

/-- Below a terminated step: the step, failed or not, or the failed unit where it begins. -/
theorem le_step_cases {b : Flagged (Run Agent σ)} {s t : σ} {l : Agent}
    (h : b ≤ ⟨⟨s, .fin [(l, t)]⟩, .done⟩) :
    (b.obs = ⟨s, .fin []⟩ ∧ b.st = .fail) ∨
      (b.obs = ⟨s, .fin [(l, t)]⟩ ∧ (b.st = .done ∨ b.st = .fail)) := by
  rcases le_done_cases h (Option.some_ne_none _) with e | ⟨hf, hp⟩
  · exact Or.inr ⟨congrArg Flagged.obs e, Or.inl (congrArg Flagged.st e)⟩
  · rcases prefix_step_cases hp with h' | h'
    · exact Or.inl ⟨h', hf⟩
    · exact Or.inr ⟨h', Or.inr hf⟩

/-- Below a terminated unit: the unit, failed or not. -/
theorem le_unit_cases {b : Flagged (Run Agent σ)} {s : σ} (h : b ≤ ⟨⟨s, .fin []⟩, .done⟩) :
    b.obs = ⟨s, .fin []⟩ ∧ (b.st = .done ∨ b.st = .fail) := by
  rcases le_done_cases h (Option.some_ne_none _) with e | ⟨hf, hp⟩
  · exact ⟨congrArg Flagged.obs e, Or.inl (congrArg Flagged.st e)⟩
  · exact ⟨Run.eq_of_prefix_unit hp, Or.inr hf⟩

theorem ne_abort_of_cases {st : Status} (h : st = .done ∨ st = .fail) : st ≠ .abort := by
  rcases h with rfl | rfl <;> decide

theorem last_test (x : V) (p : Set σ) :
    last x (test p : Cmd (Flagged.fails (Runs σ Agent))) = test (libS x p) := by
  refine Cmd.ext (SetLike.ext fun a => ?_)
  change (∃ b ∈ (test p : Cmd (Flagged.fails (Runs σ Agent))).carrier, lastRel x a b) ↔ _
  rw [mem_test]
  constructor
  · rintro ⟨b, hb, hab⟩
    rcases mem_test.mp hb with hb | ⟨hp, hb⟩
    · exact Or.inl ((lastRel_satRel x).bot hb ((lastRel_satRel x).symm hab))
    rcases hab with rfl | ⟨hst, e, e', he, hv, rfl⟩
    · exact Or.inr ⟨RGAlgebra.subset_libS x p hp, hb⟩
    obtain ⟨⟨s₀, (_ | ⟨z, zs⟩) | w⟩, ast⟩ := a
    · have he' : s₀ = e := Option.some_injective _ he
      subst he'
      refine Or.inr ⟨⟨e', hp, hv⟩, ?_⟩
      exact Flagged.le_reinit (show (⟨⟨e', .fin []⟩, ast⟩ : Flagged (Run Agent σ)) ≤
        ⟨⟨e', .fin []⟩, .done⟩ from hb) s₀
    · have h := (le_unit_cases hb).1
      have hl := congrArg List.length (Tail.fin.inj (congrArg Run.tail h))
      simp [Run.setLast_length] at hl
    · cases he
  · rintro (ha | ⟨⟨t, ht, hv⟩, ha⟩)
    · exact ⟨a, mem_of_mem_bot _ ha, (lastRel_satRel x).refl a⟩
    obtain ⟨⟨s₀, tl⟩, ast⟩ := a
    obtain ⟨hao, hst⟩ := le_unit_cases ha
    obtain ⟨-, rfl⟩ := Run.mk.inj hao
    refine ⟨⟨⟨t, .fin []⟩, ast⟩, mem_test.mpr (Or.inr ⟨ht, Flagged.le_reinit ha t⟩),
      Or.inr ⟨ne_abort_of_cases hst, _, t, rfl, hv, rfl⟩⟩

theorem first_stepCmd (x : V) (l : Agent) (r : Set (σ × σ)) :
    first x (stepCmd (P := Runs) l r) = stepCmd l (firstR x r) := by
  refine Cmd.ext (SetLike.ext fun a => ?_)
  change (∃ b ∈ (stepCmd (P := Runs) l r).carrier, firstRel x a b) ↔ _
  rw [mem_stepCmd]
  constructor
  · rintro ⟨b, hb, hab⟩
    rcases mem_stepCmd.mp hb with hb | ⟨s, t, hst, hb⟩
    · exact Or.inl ((firstRel_satRel x).bot hb ((firstRel_satRel x).symm hab))
    have ha : a = b.reinit a.obs.init := ((firstRel_satRel x).symm hab).1
    have hs : b.obs.init = s := src_of_le_step hb
    refine Or.inr ⟨a.obs.init, t, ⟨s, hs ▸ hab.2, hst⟩, ?_⟩
    rw [ha]
    exact Flagged.le_reinit hb _
  · rintro (ha | ⟨u, t, ⟨s, hv, hst⟩, ha⟩)
    · exact ⟨a, mem_of_mem_bot _ ha, (firstRel_satRel x).refl a⟩
    have hu : a.obs.init = u := src_of_le_step ha
    subst hu
    exact ⟨a.reinit s, mem_stepCmd.mpr (Or.inr ⟨s, t, hst, Flagged.le_reinit ha s⟩), rfl, hv⟩

theorem last_stepCmd (x : V) (l : Agent) (r : Set (σ × σ)) :
    last x (stepCmd (P := Runs) l r) = stepCmd l (lastR x r) := by
  refine Cmd.ext (SetLike.ext fun a => ?_)
  change (∃ b ∈ (stepCmd (P := Runs) l r).carrier, lastRel x a b) ↔ _
  rw [mem_stepCmd]
  constructor
  · rintro ⟨b, hb, hab⟩
    rcases mem_stepCmd.mp hb with hb | ⟨s, t, hst, hb⟩
    · exact Or.inl ((lastRel_satRel x).bot hb ((lastRel_satRel x).symm hab))
    rcases hab with rfl | ⟨hsa, e, e', he, hv, rfl⟩
    · exact Or.inr ⟨s, t, ⟨t, hst, vary_refl x t⟩, hb⟩
    obtain ⟨⟨s₀, (_ | ⟨⟨k, z⟩, (_ | ⟨z', zs⟩)⟩) | w⟩, ast⟩ := a
    · -- A run that only begins: below a step, it is the failed unit.
      rcases le_step_cases hb with ⟨-, hf⟩ | ⟨h, -⟩
      · have he' : s₀ = e := Option.some_injective _ he
        subst he'
        exact Or.inl (subset_lowerClosure ⟨s₀, Flagged.ext rfl hf.symm⟩)
      · cases congrArg Run.tail h
    · -- One step: its last state is its target.
      have hz : z = e := Option.some_injective _ he
      subst hz
      rcases le_step_cases hb with ⟨h, -⟩ | ⟨h, hd⟩
      · cases congrArg Run.tail h
      · have h' : (⟨s₀, .fin [(k, e')]⟩ : Run Agent σ) = ⟨s, .fin [(l, t)]⟩ := h
        obtain ⟨rfl, h2⟩ := Run.mk.inj h'
        obtain ⟨h3, -⟩ := List.cons.inj (Tail.fin.inj h2)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        refine Or.inr ⟨s₀, z, ⟨e', hst, vary_symm hv⟩, ?_⟩
        rcases hd with hd | hd
        · exact le_of_eq (Flagged.ext rfl hd)
        · exact Flagged.le_of_fail hd (Prefix.refl _)
    · -- Two or more steps are not below one.
      rcases le_step_cases hb with ⟨h, -⟩ | ⟨h, -⟩
      · cases congrArg Run.tail h
      · have hl := congrArg List.length (Tail.fin.inj (congrArg Run.tail h))
        simp [Run.setLast_length] at hl
    · cases he
  · rintro (ha | ⟨u, v, ⟨t, hst, hv⟩, ha⟩)
    · exact ⟨a, mem_of_mem_bot _ ha, (lastRel_satRel x).refl a⟩
    obtain ⟨ao, ast⟩ := a
    rcases le_step_cases ha with ⟨hao, hf⟩ | ⟨hao, hd⟩
    · change ao = _ at hao
      change ast = _ at hf
      subst hao hf
      exact ⟨_, mem_of_mem_bot _ (subset_lowerClosure
        (show _ ∈ Flagged.fails (Runs σ Agent) from ⟨u, rfl⟩)), (lastRel_satRel x).refl _⟩
    · change ao = _ at hao
      subst hao
      refine ⟨⟨⟨u, .fin [(l, t)]⟩, ast⟩, mem_stepCmd.mpr (Or.inr ⟨u, t, hst, ?_⟩),
        Or.inr ⟨ne_abort_of_cases hd, v, t, rfl, vary_symm hv, rfl⟩⟩
      rcases hd with hd | hd
      · exact le_of_eq (Flagged.ext rfl hd)
      · exact Flagged.le_of_fail hd (Prefix.refl _)

end Cmd

end Leaves

/-! ### Sequential composition -/

section Seq

open RGAlgebra (Vars vary mem_vary vary_refl vary_symm vary_trans rest_eq_rest)
open Flagged

variable {σ : Type} {V : Type*} [Vars σ V]

theorem forget_cat (x : V) {p q : Run Agent σ} (h : tgt p = some (src q)) :
    (cat p q).map (RGAlgebra.rest x) id =
      cat (p.map (RGAlgebra.rest x) id) (q.map (RGAlgebra.rest x) id) :=
  (Run.mapHom (L := Agent) (RGAlgebra.rest (α := σ) x) id).map_cat h

/-- Where a run that is like another, up to `x`, ends. -/
theorem tgt_of_forget_eq {x : V} {p p₀ : Run Agent σ} {e : σ}
    (h : p.map (RGAlgebra.rest x) id = p₀.map (RGAlgebra.rest x) id) (he : tgt p = some e) :
    ∃ e₀, tgt p₀ = some e₀ ∧ (e₀, e) ∈ vary x := by
  have ht := congrArg tgt h
  rw [Run.tgt_map, Run.tgt_map, he] at ht
  obtain ⟨e₀, he₀, hr⟩ := Option.map_eq_some_iff.mp ht.symm
  exact ⟨e₀, he₀, rest_eq_rest.mp hr⟩

namespace Cmd

/-- Something to run after: the failed unit where a run begins. -/
theorem failed_mem (c : Cmd (Flagged.fails (Runs σ Agent))) (s : σ) :
    (⟨⟨s, .fin []⟩, .fail⟩ : Flagged (Run Agent σ)) ∈ c.carrier :=
  c.fails ⟨s, rfl⟩

/-- A run of `c` that does not continue is a run of `c ⨾ d`, failed or not. -/
theorem mem_seq_of_fail {c d : Cmd (Flagged.fails (Runs σ Agent))} {a₀ : Flagged (Run Agent σ)}
    (ha : a₀ ∈ c.carrier) : (⟨a₀.obs, .fail⟩ : Flagged (Run Agent σ)) ∈ (c ⨾ d).carrier :=
  mem_seq.mpr ⟨a₀, ha, _, failed_mem d a₀.obs.init,
    Flagged.le_of_fail rfl (prefix_sq a₀ _)⟩

/-- The `≥` half of the sequential laws: a sequence of runs, each like a run of `c` and of `d`
up to `x`, is like a sequence of a run of `c` and one of `d` whose junctions are made to meet,
by `mv` moving the second's first state, or the first's last. -/
theorem seq_le_of_join {x : V} {c d c' d' : Cmd (Flagged.fails (Runs σ Agent))}
    (hc : c ≤ c') (hjoin : ∀ a₀ ∈ c.carrier, ∀ b₀ ∈ d.carrier, a₀.st = .done →
      ∀ e₀, tgt a₀.obs = some e₀ → (e₀, b₀.obs.init) ∈ vary x →
      ∃ y ∈ (c' ⨾ d').carrier, libRel x (sq a₀ (b₀.reinit e₀)) y) :
    sat (libRel_satRel x) c ⨾ sat (libRel_satRel x) d ≤ sat (libRel_satRel x) (c' ⨾ d') := by
  intro w hw
  obtain ⟨a, ⟨a₀, ha₀, haa⟩, b, ⟨b₀, hb₀, hbb⟩, hw⟩ := mem_seq.mp hw
  refine (sat (libRel_satRel x) (c' ⨾ d')).carrier.lower hw ?_
  obtain ⟨p, st⟩ := a
  have hst : a₀.st = st := (congrArg Flagged.st haa).symm
  have hp : p.map (RGAlgebra.rest x) id = a₀.obs.map (RGAlgebra.rest x) id :=
    congrArg Flagged.obs haa
  by_cases hd : st = .done
  swap
  · -- What does not terminate ignores what would follow.
    rw [sq_of_ne_done hd]
    refine ⟨a₀, ?_, haa⟩
    exact mem_seq.mpr ⟨a₀, hc ha₀, _, failed_mem d' a₀.obs.init,
      (sq_of_ne_done (hst ▸ hd) _).ge⟩
  subst hd
  by_cases hj : tgt p = some (src b.obs)
  swap
  · -- Failing at the junction.
    rw [sq_done_neg hj]
    exact ⟨⟨a₀.obs, .fail⟩, mem_seq_of_fail (hc ha₀), Flagged.ext hp rfl⟩
  rw [sq_done_pos hj]
  obtain ⟨e₀, he₀, hv⟩ := tgt_of_forget_eq hp hj
  have hb : (b.obs.init, b₀.obs.init) ∈ vary x := rest_eq_rest.mp (congrArg (·.obs.init) hbb)
  obtain ⟨y, hy, hyr⟩ := hjoin a₀ ha₀ b₀ hb₀ hst e₀ he₀ (vary_trans hv hb)
  refine ⟨y, hy, Eq.trans ?_ hyr⟩
  obtain ⟨q₀, t₀⟩ := a₀
  change t₀ = .done at hst
  subst hst
  rw [sq_done_pos (show tgt q₀ = some (src (b₀.reinit e₀).obs) from he₀)]
  have hbst : b.st = b₀.st := by
    have := congrArg Flagged.st (show forget x b = forget x b₀ from hbb)
    exact this
  refine Flagged.ext ?_ hbst
  change (cat p b.obs).map _ id = (cat q₀ (b₀.obs.reinit e₀)).map _ id
  rw [forget_cat x hj, forget_cat x he₀, hp, Run.map_reinit]
  congr 1
  rw [show RGAlgebra.rest x e₀ = RGAlgebra.rest x b₀.obs.init from
    rest_eq_rest.mpr (vary_trans hv hb)]
  have := congrArg Flagged.obs (show forget x b = forget x b₀ from hbb)
  exact this

theorem first_le_sat_lib (x : V) (c : Cmd (Flagged.fails (Runs σ Agent))) :
    first x c ≤ sat (libRel_satRel x) c :=
  sat_le_sat _ _ (fun _ _ => libRel_of_firstRel) c

theorem last_le_sat_lib (x : V) (c : Cmd (Flagged.fails (Runs σ Agent))) :
    last x c ≤ sat (libRel_satRel x) c :=
  sat_le_sat _ _ (fun _ _ => libRel_of_lastRel) c

theorem lib_first_self [Nonempty σ] (x : V) (c : Cmd (Flagged.fails (Runs σ Agent))) :
    RGAlgebra.Liberation.lib x (first x c) = RGAlgebra.Liberation.lib x c := by
  rw [lib_eq_sat, lib_eq_sat]
  exact le_antisymm ((sat_mono _ (first_le_sat_lib x c)).trans (sat_sat _ c).le)
    (sat_mono _ (le_sat _ c))

theorem lib_last_self [Nonempty σ] (x : V) (c : Cmd (Flagged.fails (Runs σ Agent))) :
    RGAlgebra.Liberation.lib x (last x c) = RGAlgebra.Liberation.lib x c := by
  rw [lib_eq_sat, lib_eq_sat]
  exact le_antisymm ((sat_mono _ (last_le_sat_lib x c)).trans (sat_sat _ c).le)
    (sat_mono _ (le_sat _ c))

/-- (59) Liberating the junction at the start of the second decouples the liberations. -/
theorem lib_seq_first [Nonempty σ] (x : V) (c d : Cmd (Flagged.fails (Runs σ Agent))) :
    RGAlgebra.Liberation.lib x (c ⨾ first x d) =
      RGAlgebra.Liberation.lib x c ⨾ RGAlgebra.Liberation.lib x d := by
  refine le_antisymm ?_ ?_
  · have h := RGAlgebra.LiberationJunction.lib_seq_le (C := Cmd (Flagged.fails (Runs σ Agent)))
      x c (first x d)
    rw [lib_first_self] at h
    exact h
  rw [lib_eq_sat, lib_eq_sat, lib_eq_sat]
  refine seq_le_of_join le_rfl fun a₀ ha₀ b₀ hb₀ _ e₀ _ hv => ⟨_, ?_, rfl⟩
  exact mem_seq.mpr ⟨a₀, ha₀, b₀.reinit e₀, ⟨b₀, hb₀, rfl, hv⟩, le_rfl⟩

/-- (60) Or at the end of the first. -/
theorem lib_last_seq [Nonempty σ] (x : V) (c d : Cmd (Flagged.fails (Runs σ Agent))) :
    RGAlgebra.Liberation.lib x (last x c ⨾ d) =
      RGAlgebra.Liberation.lib x c ⨾ RGAlgebra.Liberation.lib x d := by
  refine le_antisymm ?_ ?_
  · have h := RGAlgebra.LiberationJunction.lib_seq_le (C := Cmd (Flagged.fails (Runs σ Agent)))
      x (last x c) d
    rw [lib_last_self] at h
    exact h
  rw [lib_eq_sat, lib_eq_sat, lib_eq_sat]
  refine seq_le_of_join (le_sat _ c) fun a₀ ha₀ b₀ hb₀ hd e₀ he₀ hv => ?_
  obtain ⟨q₀, t₀⟩ := a₀
  change t₀ = .done at hd
  subst hd
  have hl : tgt (q₀.withLast b₀.obs.init) = some (src b₀.obs) := Run.tgt_withLast he₀ _
  refine ⟨⟨cat (q₀.withLast b₀.obs.init) b₀.obs, b₀.st⟩, mem_seq.mpr
    ⟨⟨q₀.withLast b₀.obs.init, .done⟩, ⟨⟨q₀, .done⟩, ha₀, ?_⟩, b₀, hb₀, (sq_done_pos hl).ge⟩, ?_⟩
  · exact (lastRel_satRel x).symm (Or.inr ⟨(fun h => by cases h), e₀, _, he₀, hv, rfl⟩)
  rw [sq_done_pos (show tgt q₀ = some (src (b₀.reinit e₀).obs) from he₀)]
  refine Flagged.ext ?_ rfl
  change (cat q₀ (b₀.obs.reinit e₀)).map _ id = (cat (q₀.withLast b₀.obs.init) b₀.obs).map _ id
  rw [forget_cat x he₀, forget_cat x hl, Run.map_reinit, Run.map_withLast,
    show RGAlgebra.rest x e₀ = RGAlgebra.rest x b₀.obs.init from rest_eq_rest.mpr hv,
    Run.withLast_tgt (by rw [Run.tgt_map, he₀]; exact congrArg some (rest_eq_rest.mpr hv))]
  rfl

end Cmd

end Seq

/-! ### The first state as a cylindrification

Varying the first state is cylindrification along setting it, in `x`, to a fixed value: a
relabelling onto the runs whose first state has that value. So `F x` has the laws of a
cylindrification: modularity for `⋒` and, through the span of `∥`, for `∥` (66). -/

section Norm

open RGAlgebra (Vars vary mem_vary vary_refl vary_symm vary_trans)
open Flagged

variable {σ : Type} {V : Type*} [Vars σ V] (x : V) (v₀ : Vars.Val (α := σ) x)

/-- `⊑` on a subtype. -/
local instance instWeakLESubtype {α : Type*} [WeakLE α] (p : α → Prop) : WeakLE (Subtype p) :=
  ⟨fun a b => WeakLE.wle a.1 b.1, fun a => WeakLE.wle_refl a.1⟩

/-- Flagged runs whose first state has `x` at `v₀`. -/
abbrev Normed (L : Type) := {a : Flagged (Run L σ) // (Vars.lens x).get a.obs.init = v₀}

/-- Their immediate failures. -/
def normedFails (L : Type) : Set (Normed x v₀ L) := {z | z.1 ∈ Flagged.fails (Runs σ L)}

variable {x v₀}

theorem wle_init_eq {L : Type} {a b : Flagged (Run L σ)} (h : WLe a b) :
    a.obs.init = b.obs.init := by
  rcases h with rfl | ⟨-, hp⟩
  · rfl
  · exact hp.src_eq.symm

variable (x v₀) in
/-- Setting `x` in the first state to `v₀`. -/
def normFirst (L : Type) : Relabel (Flagged.fails (Runs σ L)) (normedFails x v₀ L) where
  toFun a := ⟨a.reinit ((Vars.lens x).set a.obs.init v₀), (Vars.lens x).get_set _ _⟩
  monotone' a b h := by
    change a.reinit _ ≤ b.reinit _
    rw [init_eq_of_le h]
    exact le_reinit h _
  image_fails' := by
    ext z
    constructor
    · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨o, ho⟩
      refine ⟨⟨unit o, .fail⟩, ⟨o, rfl⟩, Subtype.ext ?_⟩
      rw [← ho]
      change (⟨⟨(Vars.lens x).set o v₀, .fin []⟩, .fail⟩ : Flagged (Run L σ)) = ⟨unit o, .fail⟩
      rw [show v₀ = (Vars.lens x).get o from by
        have := z.2
        rw [← ho] at this
        exact this.symm, (Vars.lens x).set_get]
      rfl

theorem normFirst_val {L : Type} (a : Flagged (Run L σ)) :
    (normFirst x v₀ L a).1 = a.reinit ((Vars.lens x).set a.obs.init v₀) := rfl

/-- A normed run, with its first state set to `s`, normalises back when `s` normalises to its
first state. -/
theorem normFirst_reinit {L : Type} (y : Normed x v₀ L) (s : σ)
    (h : y.1.obs.init = (Vars.lens x).set s v₀) : normFirst x v₀ L (y.1.reinit s) = y :=
  Subtype.ext (by
    change y.1.reinit ((Vars.lens x).set s v₀) = y.1
    rw [← h]
    rfl)

theorem normFirst_reinit_init {L : Type} (a : Flagged (Run L σ)) :
    (normFirst x v₀ L a).1.reinit a.obs.init = a := rfl

theorem init_normFirst {L : Type} (a : Flagged (Run L σ)) :
    (normFirst x v₀ L a).1.obs.init = (Vars.lens x).set a.obs.init v₀ := rfl

theorem normFirst_lifts (L : Type) : (normFirst x v₀ L).Lifts where
  le a y h := by
    have hi : y.1.obs.init = (Vars.lens x).set a.obs.init v₀ := init_eq_of_le h
    refine ⟨y.1.reinit a.obs.init, ?_, normFirst_reinit y _ hi⟩
    have := le_reinit (show y.1 ≤ (normFirst x v₀ L a).1 from h) a.obs.init
    rwa [normFirst_reinit_init] at this
  resp a b h := by
    change WLe (a.reinit _) (b.reinit _)
    rw [wle_init_eq h]
    exact wle_reinit h _
  down a y h := by
    have hi : y.1.obs.init = (Vars.lens x).set a.obs.init v₀ := wle_init_eq h
    refine ⟨y.1.reinit a.obs.init, ?_, normFirst_reinit y _ hi⟩
    have := wle_reinit (show WLe y.1 (normFirst x v₀ L a).1 from h) a.obs.init
    rwa [normFirst_reinit_init] at this
  up a y h := by
    have hi : y.1.obs.init = (Vars.lens x).set a.obs.init v₀ := (wle_init_eq h).symm
    refine ⟨y.1.reinit a.obs.init, ?_, normFirst_reinit y _ hi⟩
    have := wle_reinit (show WLe (normFirst x v₀ L a).1 y.1 from h) a.obs.init
    rwa [normFirst_reinit_init] at this

theorem normFirst_wlift (L : Type) : WLift (normFirst x v₀ L) WeakLE.wle WeakLE.wle := by
  intro a y z hy hz
  have hi : y.1.obs.init = (Vars.lens x).set a.obs.init v₀ := (init_eq_of_le hy).symm
  have hi' : z.1.obs.init = (Vars.lens x).set a.obs.init v₀ :=
    (wle_init_eq (show WLe y.1 z.1 from hz)).symm.trans hi
  refine ⟨y.1.reinit a.obs.init, z.1.reinit a.obs.init, ?_, (normFirst_reinit y _ hi).le,
    wle_reinit (show WLe y.1 z.1 from hz) _, (normFirst_reinit z _ hi').le⟩
  have := le_reinit (show (normFirst x v₀ L a).1 ≤ y.1 from hy) a.obs.init
  rwa [normFirst_reinit_init] at this

/-- Varying in the first state is the same as normalising it to `v₀`. -/
theorem firstRel_iff_normFirst {a b : Flagged (Run Agent σ)} :
    (∃ b', b' ≤ b ∧ firstRel x a b') ↔ normFirst x v₀ Agent a ≤ normFirst x v₀ Agent b := by
  have hvar : ∀ s t : σ, (Vars.lens x).set s v₀ = (Vars.lens x).set t v₀ → (s, t) ∈ vary x :=
    fun s t h => by
      change (Vars.lens x).set s ((Vars.lens x).get t) = t
      rw [← (Vars.lens x).set_set s v₀, h, (Vars.lens x).set_set, (Vars.lens x).set_get]
  have hset : ∀ s t : σ, (s, t) ∈ vary x → (Vars.lens x).set s v₀ = (Vars.lens x).set t v₀ :=
    fun s t h => by
      rw [← show (Vars.lens x).set s ((Vars.lens x).get t) = t from h, (Vars.lens x).set_set]
  constructor
  · rintro ⟨b', hb', hb, hv⟩
    refine le_trans (le_of_eq (Subtype.ext ?_)) ((normFirst x v₀ Agent).monotone hb')
    rw [normFirst_val, normFirst_val, hb]
    change a.reinit _ = a.reinit _
    rw [hset _ _ hv]
    rfl
  · intro h
    have hi : (Vars.lens x).set a.obs.init v₀ = (Vars.lens x).set b.obs.init v₀ :=
      init_eq_of_le (show (normFirst x v₀ Agent a).1 ≤ (normFirst x v₀ Agent b).1 from h)
    refine ⟨a.reinit b.obs.init, ?_, rfl, hvar _ _ hi⟩
    have := le_reinit (show (normFirst x v₀ Agent a).1 ≤ (normFirst x v₀ Agent b).1 from h)
      b.obs.init
    rwa [normFirst_val, normFirst_val, reinit_reinit, reinit_reinit, reinit_self] at this

/-- Liberation at the first state is cylindrification along normalising it. -/
theorem first_eq_cyl (c : Cmd (Flagged.fails (Runs σ Agent))) :
    Cmd.first x c = Cmd.cyl (normFirst x v₀ Agent) c := by
  refine Cmd.ext (SetLike.ext fun a => ?_)
  change (∃ b ∈ c.carrier, firstRel x a b) ↔ normFirst x v₀ Agent a ∈ Obs.push _ c.carrier
  rw [mem_push]
  constructor
  · rintro ⟨b, hb, hab⟩
    exact ⟨b, hb, firstRel_iff_normFirst.mp ⟨b, le_rfl, hab⟩⟩
  · rintro ⟨b, hb, hab⟩
    obtain ⟨b', hb', hab'⟩ := firstRel_iff_normFirst.mpr hab
    exact ⟨b', c.carrier.lower hb' hb, hab'⟩

variable (x v₀) in
/-- Relabelling the steps of normed runs keeps them normed. -/
def normRel {L L' : Type} (g : L → L') : Relabel (normedFails x v₀ L) (normedFails x v₀ L') where
  toFun y := ⟨Indexed.rel (P := Runs σ) g y.1, y.2⟩
  monotone' _ _ h := (Indexed.rel (P := Runs σ) g).monotone h
  image_fails' := by
    ext z
    constructor
    · rintro ⟨w, ⟨o, ho⟩, rfl⟩
      refine ⟨o, ?_⟩
      change _ = Indexed.rel (P := Runs σ) g w.1
      rw [← ho]
      rfl
    · rintro ⟨o, ho⟩
      refine ⟨⟨⟨unit o, .fail⟩, ?_⟩, ⟨o, rfl⟩, Subtype.ext ho⟩
      have := z.2
      rw [← ho] at this
      exact this

variable (x v₀) in
/-- The span of `∥` on normed runs. -/
def normSpan : Span (normedFails x v₀ Agent) (normedFails x v₀ Agent2) :=
  ⟨normRel x v₀ Agent2.fst, normRel x v₀ Agent2.snd, normRel x v₀ Agent2.merge⟩

theorem rel_reinit {L L' : Type} (g : L → L') (a : Flagged (Run L σ)) (s : σ) :
    Indexed.rel (P := Runs σ) g (a.reinit s) = (Indexed.rel (P := Runs σ) g a).reinit s := rfl

theorem init_rel {L L' : Type} (g : L → L') (a : Flagged (Run L σ)) :
    (Indexed.rel (P := Runs σ) g a).obs.init = a.obs.init := rfl

/-- Normalising the first state commutes with the legs of the span of `∥`. -/
def normCyl : (Indexed.span (Runs σ)).Cyl (normSpan x v₀) (normFirst x v₀ Agent) where
  pair := normFirst x v₀ Agent2
  fst _ := rfl
  snd _ := rfl
  merge _ := rfl
  bc_fst z a h := by
    have hi : z.1.obs.init = (Vars.lens x).set a.obs.init v₀ :=
      init_eq_of_le (show (normSpan x v₀).fst z ≤ normFirst x v₀ Agent a from h)
    refine ⟨z.1.reinit a.obs.init, ?_, (normFirst_reinit z _ hi).ge⟩
    have := le_reinit (show (Indexed.rel (P := Runs σ) Agent2.fst z.1) ≤
      (normFirst x v₀ Agent a).1 from h) a.obs.init
    rwa [normFirst_reinit_init, ← rel_reinit] at this
  bc_merge z a h := by
    have hi : a.1.obs.init = (Vars.lens x).set z.obs.init v₀ :=
      (init_eq_of_le (show normFirst x v₀ Agent z ≤ (normSpan x v₀).merge a from h)).symm
    refine ⟨a.1.reinit z.obs.init, (normFirst_reinit a _ hi).le, ?_⟩
    have := le_reinit (show (normFirst x v₀ Agent z).1 ≤
      Indexed.rel (P := Runs σ) Agent2.merge a.1 from h) z.obs.init
    rwa [normFirst_reinit_init, ← rel_reinit] at this
  lifts := normFirst_lifts Agent2
  wlift := normFirst_wlift Agent2

namespace Cmd

/-- (66) for `⋒`. -/
theorem first_conj [Nonempty σ] (c d : Cmd (Flagged.fails (Runs σ Agent))) :
    first x (c ⋒ first x d) = first x c ⋒ first x d := by
  have v₀ := (Vars.lens x).get (Classical.arbitrary σ)
  rw [first_eq_cyl (v₀ := v₀), first_eq_cyl (v₀ := v₀), first_eq_cyl (v₀ := v₀)]
  exact cyl_conj (normFirst_lifts Agent) (normFirst_wlift Agent) c d

/-- (66) for `∥`. -/
theorem first_par [Nonempty σ] (c d : Cmd (Flagged.fails (Runs σ Agent))) :
    first x (par (Indexed.span (Runs σ)) c (first x d)) =
      par (Indexed.span (Runs σ)) (first x c) (first x d) := by
  have v₀ := (Vars.lens x).get (Classical.arbitrary σ)
  rw [first_eq_cyl (v₀ := v₀), first_eq_cyl (v₀ := v₀), first_eq_cyl (v₀ := v₀)]
  exact cyl_par normCyl c d

end Cmd

end Norm

end Obs

/-! ### The instance -/

namespace Obs.Cmd

open RGAlgebra (Vars)

variable {σ : Type} {V : Type*} [Vars σ V]

/-- **Commands over runs, with named variables, have liberation at the first and last states.**
So Meinicke and Hayes's stage laws have a model. -/
noncomputable instance instLiberationStages [Nonempty σ] :
    RGAlgebra.LiberationStages (Cmd (Flagged.fails (Runs σ Agent))) σ V where
  toLiberation := (instLiberation (P := Runs) (σ := σ) (V := V)).toLiberation
  first := first
  last := last
  le_first _ c := le_sat _ c
  first_inf _ c d := sat_inf _ c d
  first_comm x y c := sat_comm _ _ (firstRel_comm x y) c
  first_sSup _ S := sat_sSup _ S
  le_last _ c := le_sat _ c
  last_inf _ c d := sat_inf _ c d
  last_comm x y c := sat_comm _ _ (lastRel_comm x y) c
  last_sSup _ S := sat_sSup _ S
  first_le_lib x c := by
    change first x c ≤ RGAlgebra.Liberation.lib x c
    rw [lib_eq_sat]
    exact first_le_sat_lib x c
  last_le_lib x c := by
    change last x c ≤ RGAlgebra.Liberation.lib x c
    rw [lib_eq_sat]
    exact last_le_sat_lib x c
  lib_first x y c := by
    rw [lib_eq_sat, lib_eq_sat]
    exact sat_comm _ _ (libRel_firstRel_comm x y) c
  lib_last x y c := by
    rw [lib_eq_sat, lib_eq_sat]
    exact sat_comm _ _ (libRel_lastRel_comm x y) c
  first_last x y c := sat_comm _ _ (firstRel_lastRel_comm x y) c
  first_test x p := first_test x p
  last_test x p := last_test x p
  first_step x r := first_stepCmd x Agent.prog r
  first_env x r := first_stepCmd x Agent.env r
  last_step x r := last_stepCmd x Agent.prog r
  last_env x r := last_stepCmd x Agent.env r
  first_par x c d := first_par c d
  first_conj x c d := first_conj c d
  lib_seq_first x c d := lib_seq_first x c d
  lib_last_seq x c d := lib_last_seq x c d

end Obs.Cmd
