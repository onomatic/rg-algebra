import RGAlgebra.Sync
import Optics.Lens

/-!
# Liberation

Meinicke and Hayes (*Handling localisation in rely/guarantee concurrency: an algebraic
approach*; the Isabelle theories `General/Liberation.thy`, `General/Sequential_Liberation.thy`,
`AbstractAtomicTest/Test_Liberation.thy` and `AbstractAtomicTest/Sync_Liberation.thy` of the
rg-algebra development, whose equation numbers are used below) axiomatise *liberation*: `E x c`
is `c` with the variable `x` made arbitrary in every state. Local variable blocks are built
from it (`RGAlgebra.LocalVar`).

The state has named variables (`Vars`): a lawful lens for each, those of distinct variables
independent. Liberation of states and relations is then defined, not assumed: a state predicate
is liberated by letting `x` be anything (`libS`), a relation by doing so at both ends (`libR`),
at its first state only (`firstR`) or its last (`lastR`). The variable is unchanged by `idv x`.

Liberation of commands is assumed, in two layers, as in Isabelle's locales.

`Liberation` (`lib_lattice`, `test_liberation`, `sync_liberation`):

* (19) `c ≤ E c`: liberation only adds behaviour;
* (20) `E (c ⊓ E d) = E c ⊓ E d`: the cylindric law;
* (21) liberations commute;
* (22) liberation preserves joins;
* tests, program steps and environment steps are liberated as their predicates and relations;
* (65) `E (c ⊗ E d) = E c ⊗ E d` for `∥` and `⋒`.

`LiberationStages` (`liberation_stages`, `seq_lib`) adds liberation of the first state of a
run only, `F x`, and of the last, `L x`, each with the lattice laws of `E`, and

* (37), (38) `F c ≤ E c` and `L c ≤ E c`;
* (39)–(41) liberations at different stages commute;
* tests are liberated the same way at every stage; steps at their first or last state;
* (66) `F (c ⊗ F d) = F c ⊗ F d` for `∥` and `⋒`;
* (59), (60) the sequential laws `E (c ⨾ F d) = E c ⨾ E d = E (L c ⨾ d)`: liberating the junction
  at either side decouples the two liberations.

The laws for steps replace the abstract liberation of relations in Isabelle's `rg_lib`, since
here steps are primitive. The runs model is an instance (`Obs.Cmd.instLiberation`), computed by
septraction over spans (`Obs.Liberation`).

## Main results

* `lib_bot`, `lib_top`, `lib_idem`, `lib_mono`, `lib_sup`, `lib_iSup`, `lib_nil` : consequences
  of the laws, as in `Liberation.thy` and `Test_Liberation.thy`.
* `lib_par_free`, `lib_conj_free`, `lib_inf_free` : a part free of `x` (`E x d = d`) passes
  through liberation.
* `lib_seq_le` : liberation of a sequence lies within the sequence of liberations.
-/

universe u v

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

/-- A state with named variables: a lawful lens onto each, those of distinct variables
independent. -/
class Vars (α : Type u) (V : Type v) where
  /-- The values of a variable. -/
  Val : V → Type u
  /-- The lens onto a variable. -/
  lens : (x : V) → LawfulLens α (Val x)
  /-- Distinct variables are set independently. -/
  set_comm {x y : V} : x ≠ y → ∀ (s : α) (a : Val x) (b : Val y),
    (lens x).set ((lens y).set s b) a = (lens y).set ((lens x).set s a) b

section Rest

variable {α a : Type u}

/-- Two states have the same rest when the second is the first with the focus set. -/
def lensSetoid (l : LawfulLens α a) : Setoid α where
  r s t := l.set s (l.get t) = t
  iseqv := by
    refine ⟨l.set_get, fun {s t} h => ?_, fun {s t u} h₁ h₂ => ?_⟩
    · rw [← h, l.set_set, l.set_get]
    · rw [← h₂, ← h₁, l.set_set, l.get_set]

/-- The rest of a state: the state up to the focus of a lens. -/
abbrev Rest (l : LawfulLens α a) : Type u := Quotient (lensSetoid l)

theorem rest_eq_iff {l : LawfulLens α a} {s t : α} :
    (Quotient.mk _ s : Rest l) = Quotient.mk _ t ↔ l.set s (l.get t) = t :=
  Quotient.eq

theorem rest_set (l : LawfulLens α a) (s : α) (v : a) :
    (Quotient.mk _ (l.set s v) : Rest l) = Quotient.mk _ s :=
  rest_eq_iff.mpr (by rw [l.set_set, l.set_get])

end Rest

section States

variable {α : Type u} {V : Type v} [Vars α V]

open Vars

/-- Two states that differ at most in `x`: they have the same rest. -/
def vary (x : V) : Set (α × α) := {e | (lens x).set e.1 ((lens x).get e.2) = e.2}

/-- The projection of a state to its rest, up to `x`. -/
abbrev rest (x : V) : α → Rest (lens (α := α) x) := Quotient.mk _

theorem rest_eq_rest {x : V} {s t : α} : rest x s = rest x t ↔ (s, t) ∈ vary x :=
  rest_eq_iff

/-- The steps that leave `x` unchanged: Meinicke and Hayes's `id(x)`. -/
def idv (x : V) : Set (α × α) := {e | (lens x).get e.2 = (lens x).get e.1}

/-- A state predicate with `x` liberated. -/
def libS (x : V) (p : Set α) : Set α := {s | ∃ t ∈ p, (s, t) ∈ vary x}

/-- A relation with `x` liberated at both ends. -/
def libR (x : V) (r : Set (α × α)) : Set (α × α) :=
  {e | ∃ a b, (e.1, a) ∈ vary x ∧ (a, b) ∈ r ∧ (b, e.2) ∈ vary x}

/-- A relation with `x` liberated at its first state. -/
def firstR (x : V) (r : Set (α × α)) : Set (α × α) :=
  {e | ∃ a, (e.1, a) ∈ vary x ∧ (a, e.2) ∈ r}

/-- A relation with `x` liberated at its last state. -/
def lastR (x : V) (r : Set (α × α)) : Set (α × α) :=
  {e | ∃ b, (e.1, b) ∈ r ∧ (b, e.2) ∈ vary x}

theorem mem_vary {x : V} {s t : α} : (s, t) ∈ vary x ↔ ∃ a, t = (lens x).set s a :=
  ⟨fun h => ⟨_, h.symm⟩, fun ⟨a, h⟩ => by
    change (lens x).set s ((lens x).get t) = t
    rw [h, (lens x).get_set]⟩

theorem vary_refl (x : V) (s : α) : (s, s) ∈ vary x := (lens x).set_get s

theorem vary_symm {x : V} {s t : α} (h : (s, t) ∈ vary x) : (t, s) ∈ vary x := by
  change (lens x).set t ((lens x).get s) = s
  rw [← show (lens x).set s ((lens x).get t) = t from h, (lens x).set_set, (lens x).set_get]

theorem vary_trans {x : V} {s m t : α} (h₁ : (s, m) ∈ vary x) (h₂ : (m, t) ∈ vary x) :
    (s, t) ∈ vary x := by
  change (lens x).set s ((lens x).get t) = t
  rw [← show (lens x).set m ((lens x).get t) = t from h₂,
    ← show (lens x).set s ((lens x).get m) = m from h₁, (lens x).set_set, (lens x).get_set]

theorem subset_libS (x : V) (p : Set α) : p ⊆ libS x p := fun s hs => ⟨s, hs, vary_refl x s⟩

theorem subset_libR (x : V) (r : Set (α × α)) : r ⊆ libR x r :=
  fun e he => ⟨e.1, e.2, vary_refl x _, he, vary_refl x _⟩

theorem libS_univ (x : V) : libS x (Set.univ : Set α) = Set.univ :=
  Set.eq_univ_of_forall fun s => subset_libS x _ (Set.mem_univ s)

/-- Liberating `x` at both ends, any change is possible once `x` is left alone. -/
theorem libR_idv (x : V) : libR x (idv x : Set (α × α)) = Set.univ := by
  refine Set.eq_univ_of_forall fun e => ⟨e.1, (lens x).set e.2 ((lens x).get e.1),
    vary_refl x _, ?_, ?_⟩
  · change (lens x).get ((lens x).set e.2 ((lens x).get e.1)) = (lens x).get e.1
    rw [(lens x).get_set]
  · change (lens x).set _ ((lens x).get e.2) = e.2
    rw [(lens x).set_set, (lens x).set_get]

end States

/-- Liberation of commands: Meinicke and Hayes's laws for `E x`. -/
class Liberation (C : Type*) (α : outParam (Type u)) (V : Type v) [RelyGuaranteeAlgebra C]
    [Tests C (Set α)] [SyncSteps C α] [Vars α V] where
  /-- `c` with `x` made arbitrary in every state. -/
  lib : V → C → C
  /-- (19) Liberation only adds behaviour. -/
  le_lib (x : V) (c : C) : c ≤ lib x c
  /-- (20) The cylindric law. -/
  lib_inf (x : V) (c d : C) : lib x (c ⊓ lib x d) = lib x c ⊓ lib x d
  /-- (21) Liberations commute. -/
  lib_comm (x y : V) (c : C) : lib x (lib y c) = lib y (lib x c)
  /-- (22) Liberation preserves joins. -/
  lib_sSup (x : V) (S : Set C) : lib x (sSup S) = ⨆ c ∈ S, lib x c
  /-- A test is liberated as its predicate (`test_lib`). -/
  lib_test (x : V) (p : Set α) : lib x (τ p) = τ (libS x p)
  /-- A program step is liberated as its relation. -/
  lib_step (x : V) (r : Set (α × α)) : lib x (π r) = π (libR x r)
  /-- An environment step is liberated as its relation. -/
  lib_env (x : V) (r : Set (α × α)) : lib x (ε r) = ε (libR x r)
  /-- (65) for `∥`. -/
  lib_par (x : V) (c d : C) : lib x (c ∥ lib x d) = lib x c ∥ lib x d
  /-- (65) for `⋒`. -/
  lib_conj (x : V) (c d : C) : lib x (c ⋒ lib x d) = lib x c ⋒ lib x d

/-- Liberation at the first and last states of a run, and the sequential laws. -/
class LiberationStages (C : Type*) (α : outParam (Type u)) (V : Type v)
    [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α] [Vars α V]
    extends Liberation C α V where
  /-- `c` with `x` made arbitrary in its first state. -/
  first : V → C → C
  /-- `c` with `x` made arbitrary in its last state. -/
  last : V → C → C
  le_first (x : V) (c : C) : c ≤ first x c
  first_inf (x : V) (c d : C) : first x (c ⊓ first x d) = first x c ⊓ first x d
  first_comm (x y : V) (c : C) : first x (first y c) = first y (first x c)
  first_sSup (x : V) (S : Set C) : first x (sSup S) = ⨆ c ∈ S, first x c
  le_last (x : V) (c : C) : c ≤ last x c
  last_inf (x : V) (c d : C) : last x (c ⊓ last x d) = last x c ⊓ last x d
  last_comm (x y : V) (c : C) : last x (last y c) = last y (last x c)
  last_sSup (x : V) (S : Set C) : last x (sSup S) = ⨆ c ∈ S, last x c
  /-- (37) -/
  first_le_lib (x : V) (c : C) : first x c ≤ lib x c
  /-- (38) -/
  last_le_lib (x : V) (c : C) : last x c ≤ lib x c
  /-- (39) -/
  lib_first (x y : V) (c : C) : lib x (first y c) = first y (lib x c)
  /-- (40) -/
  lib_last (x y : V) (c : C) : lib x (last y c) = last y (lib x c)
  /-- (41) -/
  first_last (x y : V) (c : C) : first x (last y c) = last y (first x c)
  /-- A test is liberated the same way at its first state (`test_first`). -/
  first_test (x : V) (p : Set α) : first x (τ p) = τ (libS x p)
  /-- And at its last (`test_last`). -/
  last_test (x : V) (p : Set α) : last x (τ p) = τ (libS x p)
  first_step (x : V) (r : Set (α × α)) : first x (π r) = π (firstR x r)
  first_env (x : V) (r : Set (α × α)) : first x (ε r) = ε (firstR x r)
  last_step (x : V) (r : Set (α × α)) : last x (π r) = π (lastR x r)
  last_env (x : V) (r : Set (α × α)) : last x (ε r) = ε (lastR x r)
  /-- (66) for `∥`. -/
  first_par (x : V) (c d : C) : first x (c ∥ first x d) = first x c ∥ first x d
  /-- (66) for `⋒`. -/
  first_conj (x : V) (c d : C) : first x (c ⋒ first x d) = first x c ⋒ first x d
  /-- (59) Liberating the junction at the start of the second decouples the liberations. -/
  lib_seq_first (x : V) (c d : C) : lib x (c ⨾ first x d) = lib x c ⨾ lib x d
  /-- (60) Or at the end of the first. -/
  lib_last_seq (x : V) (c d : C) : lib x (last x c ⨾ d) = lib x c ⨾ lib x d

/-- The junction law, Meinicke, Hayes and Jones's (27) (*Data reification in a concurrent
rely-guarantee algebra*), relative to a predicate `Q`: liberation commutes with continuing by
steps free of `x`, when each of those steps from a state of `Q` lifts, up to `x`, to a hidden
step into `Q`, and the hidden steps are among them. With it a local variable can be hidden one
block at a time (`RGAlgebra.LocalVar`). It is not among Meinicke and Hayes's laws for
liberation, so it is a class of its own. With it comes the same for runs that abort, which
follows from their stage laws (`lib_seq_top`), and liberating a sequence lies within the
sequence of liberations (`lib_seq_le`), which also follows from them. -/
class LiberationJunction (C : Type*) (α : outParam (Type u)) (V : Type v)
    [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α] [Vars α V]
    extends Liberation C α V where
  /-- The junction law for an iteration of steps. -/
  lib_seq_iter (x : V) (c : C) (Q : Set α) {g r g' r' : Set (α × α)}
    (hgf : libR x g = g) (hrf : libR x r = r) (hg' : g' ⊆ g) (hr' : r' ⊆ r)
    (hg : ∀ s ∈ Q, ∀ t', (s, t') ∈ g → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (s, t') ∈ r → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ r') :
    lib x (c ⨾ τ Q ⨾ iter (atom g' r')) = lib x (c ⨾ τ Q) ⨾ iter (atom g r)
  /-- The junction law for one step, which lifts from a state of `Q` to anywhere. -/
  lib_seq_atom_le (x : V) (c : C) (Q : Set α) {g r g' r' : Set (α × α)}
    (hgf : libR x g = g) (hrf : libR x r = r)
    (hg : ∀ s ∈ Q, ∀ t', (s, t') ∈ g → ∃ t, (t', t) ∈ vary x ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (s, t') ∈ r → ∃ t, (t', t) ∈ vary x ∧ (s, t) ∈ r') :
    lib x (c ⨾ τ Q) ⨾ atom g r ≤ lib x (c ⨾ τ Q ⨾ atom g' r')
  /-- Liberating a sequence lies within the sequence of liberations. With liberation's stages
  it is a theorem (`LiberationStages.lib_seq_le`). -/
  lib_seq_le (x : V) (c d : C) : lib x (c ⨾ d) ≤ lib x c ⨾ lib x d
  /-- Aborting after a liberated run lifts: an abort has no state for `x` to vary in. With
  liberation's stages it is a theorem (`lib_seq_lib` and `lib_top`). -/
  lib_seq_top (x : V) (c : C) : lib x c ⨾ ⊤ ≤ lib x (c ⨾ ⊤)

namespace Liberation

variable {C : Type*} {α : Type u} {V : Type v} [RelyGuaranteeAlgebra C] [Tests C (Set α)]
  [SyncSteps C α] [Vars α V] [Liberation C α V]

/-- `E x`. -/
scoped[RGAlgebra] notation "𝔼" => Liberation.lib

theorem lib_iSup {ι : Sort*} (x : V) (f : ι → C) : lib x (⨆ i, f i) = ⨆ i, lib x (f i) := by
  rw [← sSup_range, lib_sSup, iSup_range]

theorem lib_sup (x : V) (c d : C) : lib x (c ⊔ d) = lib x c ⊔ lib x d := by
  rw [← sSup_pair, lib_sSup, iSup_pair]

@[simp] theorem lib_bot (x : V) : lib x (⊥ : C) = ⊥ := by
  rw [← sSup_empty, lib_sSup]
  simp

@[simp] theorem lib_top (x : V) : lib x (⊤ : C) = ⊤ := top_le_iff.mp (le_lib x ⊤)

@[gcongr] theorem lib_mono (x : V) {c d : C} (h : c ≤ d) : lib x c ≤ lib x d := by
  have e := lib_sup x c d
  rw [sup_eq_right.mpr h] at e
  rw [e]
  exact le_sup_left

theorem lib_idem (x : V) (c : C) : lib x (lib x c) = lib x c := by
  have h := lib_inf x ⊤ c
  rwa [top_inf_eq, lib_top, top_inf_eq] at h

theorem lib_le_iff (x : V) {c d : C} : lib x c ≤ lib x d ↔ c ≤ lib x d :=
  ⟨(le_lib x c).trans, fun h => (lib_mono x h).trans (lib_idem x d).le⟩

/-- `nil` is the test of every state, which liberation keeps (`lib_nil`). -/
@[simp] theorem lib_nil (x : V) : lib x (nil : C) = nil := by
  rw [← test_top, lib_test]
  exact congrArg _ (libS_univ x)

/-- A part free of `x` passes through liberation. -/
theorem lib_inf_free (x : V) (c : C) {d : C} (hd : lib x d = d) :
    lib x (c ⊓ d) = lib x c ⊓ d := by
  rw [← hd, lib_inf, hd]

theorem lib_par_free (x : V) (c : C) {d : C} (hd : lib x d = d) :
    lib x (c ∥ d) = lib x c ∥ d := by
  rw [← hd, lib_par, hd]

theorem lib_conj_free (x : V) (c : C) {d : C} (hd : lib x d = d) :
    lib x (c ⋒ d) = lib x c ⋒ d := by
  rw [← hd, lib_conj, hd]

theorem lib_free_lib (x : V) (c : C) : lib x (lib x c) = lib x c := lib_idem x c

/-- A command is free of `x` when liberating `x` leaves it unchanged. -/
def Free (x : V) (c : C) : Prop := lib x c = c

theorem Free.of_lib (x : V) (c : C) : Free x (lib x c) := lib_idem x c

theorem Free.inf {x : V} {c d : C} (hc : Free x c) (hd : Free x d) : Free x (c ⊓ d) := by
  unfold Free at *
  rw [lib_inf_free x c hd, hc]

theorem Free.par {x : V} {c d : C} (hc : Free x c) (hd : Free x d) : Free x (c ∥ d) := by
  unfold Free at *
  rw [lib_par_free x c hd, hc]

theorem Free.conj {x : V} {c d : C} (hc : Free x c) (hd : Free x d) : Free x (c ⋒ d) := by
  unfold Free at *
  rw [lib_conj_free x c hd, hc]

theorem Free.sup {x : V} {c d : C} (hc : Free x c) (hd : Free x d) : Free x (c ⊔ d) := by
  unfold Free at *
  rw [lib_sup, hc, hd]

theorem Free.lib {x : V} (y : V) {c : C} (hc : Free x c) : Free x (lib y c) := by
  unfold Free at *
  rw [lib_comm, hc]

end Liberation

namespace LiberationStages

open Liberation

variable {C : Type*} {α : Type u} {V : Type v} [RelyGuaranteeAlgebra C] [Tests C (Set α)]
  [SyncSteps C α] [Vars α V] [LiberationStages C α V]

theorem first_sup (x : V) (c d : C) : first x (c ⊔ d) = first x c ⊔ first x d := by
  rw [← sSup_pair, first_sSup, iSup_pair]

theorem last_sup (x : V) (c d : C) : last x (c ⊔ d) = last x c ⊔ last x d := by
  rw [← sSup_pair, last_sSup, iSup_pair]

@[gcongr] theorem first_mono (x : V) {c d : C} (h : c ≤ d) : first x c ≤ first x d := by
  have e := first_sup x c d
  rw [sup_eq_right.mpr h] at e
  rw [e]
  exact le_sup_left

@[gcongr] theorem last_mono (x : V) {c d : C} (h : c ≤ d) : last x c ≤ last x d := by
  have e := last_sup x c d
  rw [sup_eq_right.mpr h] at e
  rw [e]
  exact le_sup_left

/-- Liberating every state absorbs liberating the first. -/
theorem lib_first_self (x : V) (c : C) : lib x (first x c) = lib x c :=
  le_antisymm ((lib_mono x (first_le_lib x c)).trans (lib_idem x c).le)
    (lib_mono x (le_first x c))

theorem lib_last_self (x : V) (c : C) : lib x (last x c) = lib x c :=
  le_antisymm ((lib_mono x (last_le_lib x c)).trans (lib_idem x c).le)
    (lib_mono x (le_last x c))

/-- The sequential laws together: liberating the junction at either side is the same. -/
theorem lib_seq_first_eq_last (x : V) (c d : C) :
    lib x (c ⨾ first x d) = lib x (last x c ⨾ d) := by
  rw [lib_seq_first, lib_last_seq]

/-- Liberation of a sequence lies within the sequence of liberations. -/
theorem lib_seq_le (x : V) (c d : C) : lib x (c ⨾ d) ≤ lib x c ⨾ lib x d := by
  rw [← lib_seq_first]
  exact lib_mono x (seq_mono_right _ (le_first x d))

/-- And so does a sequence with a liberation on the right. -/
theorem lib_seq_lib (x : V) (c d : C) : lib x (c ⨾ lib x d) = lib x c ⨾ lib x d := by
  refine le_antisymm ((lib_seq_le x c (lib x d)).trans (by rw [lib_idem])) ?_
  rw [← lib_seq_first]
  exact lib_mono x (seq_mono_right _ (first_le_lib x d))

theorem lib_lib_seq (x : V) (c d : C) : lib x (lib x c ⨾ d) = lib x c ⨾ lib x d := by
  refine le_antisymm ((lib_seq_le x (lib x c) d).trans (by rw [lib_idem])) ?_
  rw [← lib_last_seq]
  exact lib_mono x (seq_mono_left (last_le_lib x c) _)

/-- Aborting after a liberated run lifts: so the stage laws give the junction class's
`LiberationJunction.lib_seq_top`. -/
theorem lib_seq_top (x : V) (c : C) : lib x c ⨾ ⊤ ≤ lib x (c ⨾ ⊤) := by
  rw [← lib_top x, lib_seq_lib, lib_top]

theorem Free.seq {x : V} {c d : C} (hc : Free x c) (hd : Free x d) : Free x (c ⨾ d) := by
  unfold Free at *
  rw [← hd, lib_seq_lib, hd, hc]

end LiberationStages

end RGAlgebra
