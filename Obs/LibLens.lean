import Obs.Liberation
import Obs.IndexedObs
import Optics.Lens

/-!
# Liberating a variable of any state type

Observations are indexed by states and labels (`Obs.IndexedObs`). States are total: any type `σ`,
with a variable given by a lawful lens `l : σ → a`. The lens
laws split `σ` into the variable and the rest: two states have the same rest when one is the
other with the variable set (`lensSetoid`), and the rest is the quotient (`Rest`). The projection
to the rest is onto, so mapping states along it is a relabelling, and liberation is
cylindrification along it,
`E_x = π* ∃_π` (`Cmd.libL`). It is defined on every command, and its laws are those of the
projection (`Obs.Liberation`).

Equivalently, liberation havocs the variable in each state: a run of `E_x c` is a run of `c`
with the variable set arbitrarily in each state (`Cmd.libL_eq_havoc`), the push and pull along
the span `σ ← σ × a → σ` of a state and a value, with legs the state and the state with the
variable set to the value.

This is the domain-free view of a valuation algebra: everything lives on the top domain, and a
domain is a support. A command is free of `x` when liberating `x` leaves it unchanged
(`Cmd.LFree`). Commands free of `x` are closed under `⋒` and `∥`, by modularity.

Liberations of independent variables, lenses whose sets commute, commute (`Cmd.libL_comm`): both
orders havoc both variables in each state, through the pullback of the two havocs.

## Main results

* `Cmd.libL_eq_havoc` : liberation havocs the variable in each state.
* `Cmd.le_libL`, `Cmd.libL_libL`, `Cmd.libL_top`, `Cmd.libL_bot` : liberation is a closure,
  fixing abort and magic.
* `Cmd.libL_conj`, `Cmd.libL_par` : modularity for `⋒` and `∥`.
* `Cmd.libL_comm` : liberations of independent variables commute.
* `Cmd.LFree.conj`, `Cmd.LFree.par`, `Cmd.LFree.libL` : freedom of a variable is closed under
  `⋒`, `∥`, and liberating an independent variable.
-/

namespace Obs

open Set Optics IndexedObs

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P]
  {L : Type} {σ a b : Type}

/-! ### The rest of a state -/

/-- Two states have the same rest when the second is the first with the variable set. -/
def lensSetoid (l : LawfulLens σ a) : Setoid σ where
  r s t := l.set s (l.get t) = t
  iseqv := by
    refine ⟨l.set_get, fun {s t} h => ?_, fun {s t u} h₁ h₂ => ?_⟩
    · rw [← h, l.set_set, l.set_get]
    · rw [← h₂, ← h₁, l.set_set, l.get_set]

/-- The rest of a state: the state up to the variable. -/
abbrev Rest (l : LawfulLens σ a) : Type := Quotient (lensSetoid l)

theorem rest_eq_iff {l : LawfulLens σ a} {s t : σ} :
    (Quotient.mk _ s : Rest l) = Quotient.mk _ t ↔ l.set s (l.get t) = t :=
  Quotient.eq

theorem rest_set (l : LawfulLens σ a) (s : σ) (v : a) :
    (Quotient.mk _ (l.set s v) : Rest l) = Quotient.mk _ s :=
  rest_eq_iff.mpr (by rw [l.set_set, l.set_get])

theorem set_surjective (l : LawfulLens σ a) :
    Function.Surjective fun p : σ × a => l.set p.1 p.2 :=
  fun s => ⟨(s, l.get s), l.set_get s⟩

variable (P L) in
/-- Projecting observations to the rest. -/
abbrev restOf (l : LawfulLens σ a) :
    Relabel (Flagged.fails (P σ L)) (Flagged.fails (P (Rest l) L)) :=
  restate (Quotient.mk _) Quotient.mk_surjective L

variable (P L) in
/-- The state of a state and a value. -/
abbrev havocSt [Nonempty a] : Relabel (Flagged.fails (P (σ × a) L)) (Flagged.fails (P σ L)) :=
  restate Prod.fst Prod.fst_surjective L

variable (P L) in
/-- The state with the variable set to the value. -/
abbrev havocSet (l : LawfulLens σ a) :
    Relabel (Flagged.fails (P (σ × a) L)) (Flagged.fails (P σ L)) :=
  restate (fun p : σ × a => l.set p.1 p.2) (set_surjective l) L

namespace Cmd

/-- Liberating a variable: cylindrification along the projection to the rest. -/
def libL (l : LawfulLens σ a) (c : Cmd (Flagged.fails (P σ L))) : Cmd (Flagged.fails (P σ L)) :=
  cyl (restOf P L l) c

variable {l : LawfulLens σ a}

/-- Liberation havocs the variable in each state. -/
theorem libL_eq_havoc [Nonempty a] (c : Cmd (Flagged.fails (P σ L))) :
    libL l c = push (havocSet P L l) (pull (havocSt P L) c) :=
  pull_push (restate_restate fun p : σ × a => (rest_set l p.1 p.2).symm)
    (beckChevalley_restate fun s t h => ⟨(s, l.get t), rfl, rest_eq_iff.mp h⟩) c

theorem le_libL (c : Cmd (Flagged.fails (P σ L))) : c ≤ libL l c :=
  (gc_push_pull _).le_u_l c

theorem libL_mono {c d : Cmd (Flagged.fails (P σ L))} (h : c ≤ d) : libL l c ≤ libL l d :=
  (gc_push_pull _).monotone_u ((gc_push_pull _).monotone_l h)

theorem libL_libL (c : Cmd (Flagged.fails (P σ L))) : libL l (libL l c) = libL l c :=
  (gc_push_pull _).u_l_u_eq_u _

theorem libL_top : libL l (⊤ : Cmd (Flagged.fails (P σ L))) = ⊤ :=
  top_unique (le_libL ⊤)

theorem libL_bot : libL l (⊥ : Cmd (Flagged.fails (P σ L))) = ⊥ :=
  cyl_bot (pull_restate_bot _)

/-- Modularity for `⋒`. -/
theorem libL_conj (c d : Cmd (Flagged.fails (P σ L))) :
    libL l (c ⋒ libL l d) = libL l c ⋒ libL l d :=
  cyl_conj (lifts_restate _) (wlift_restate _) c d

end Cmd

theorem restate_rel {S S' L L' : Type} {h : S → S'} {hh : Function.Surjective h} (g : L → L')
    (x : Flagged (P S L)) :
    restate (P := P) h hh L' (Indexed.rel g x) = Indexed.rel g (restate h hh L x) := by
  refine Flagged.ext ?_ rfl
  change IndexedObs.map h id (IndexedObs.map id g x.obs) =
    IndexedObs.map id g (IndexedObs.map h id x.obs)
  rw [map_map, map_map]
  rfl

/-- The projection to the rest, extended to pairs of threads. -/
def lensCylSpan (l : LawfulLens σ a) :
    (Indexed.span (P σ)).Cyl (Indexed.span (P (Rest l))) (restOf P Agent l) where
  pair := restOf P Agent2 l
  fst := restate_rel _
  snd := restate_rel _
  merge := restate_rel _
  bc_fst := beckChevalley_map (fun a _ h => ⟨a, rfl, h⟩) (fun _ z h => ⟨z, h.symm, rfl⟩)
    Quotient.mk_surjective Function.surjective_id
  bc_merge := beckChevalley_map (fun _ z h => ⟨z, h.symm, rfl⟩) (fun a _ h => ⟨a, rfl, h⟩)
    Function.surjective_id (by decide)
  lifts := lifts_restate _
  wlift := wlift_restate _

namespace Cmd

open Indexed

variable {l : LawfulLens σ a}

/-- Modularity for `∥`. -/
theorem libL_par (c d : Cmd (Flagged.fails (P σ Agent))) :
    libL l (par (span (P σ)) c (libL l d)) = par (span (P σ)) (libL l c) (libL l d) :=
  cyl_par (lensCylSpan l) c d

/-! ### Freedom -/

/-- A command is free of a variable when liberating the variable changes nothing: the variable
is outside its support. -/
def LFree (l : LawfulLens σ a) (c : Cmd (Flagged.fails (P σ L))) : Prop :=
  libL l c = c

theorem LFree.of_libL (c : Cmd (Flagged.fails (P σ L))) : LFree l (libL l c) :=
  libL_libL c

theorem LFree.top : LFree l (⊤ : Cmd (Flagged.fails (P σ L))) :=
  libL_top

theorem LFree.conj {c d : Cmd (Flagged.fails (P σ L))} (hc : LFree l c) (hd : LFree l d) :
    LFree l (c ⋒ d) := by
  have h := libL_conj (l := l) c d
  rwa [hd, hc] at h

theorem LFree.par {c d : Cmd (Flagged.fails (P σ Agent))} (hc : LFree l c) (hd : LFree l d) :
    LFree l (par (span (P σ)) c d) := by
  have h := libL_par (l := l) c d
  rwa [hd, hc] at h

/-! ### Independent variables -/

section Comm

/-! A state with values for two variables, the pullback of their havocs. -/

variable (P L) in
/-- Set the second variable, keeping the value for the first. -/
abbrev setSnd (m : LawfulLens σ b) :
    Relabel (Flagged.fails (P (σ × b × a) L)) (Flagged.fails (P (σ × a) L)) :=
  restate (fun p : σ × b × a => (m.set p.1 p.2.1, p.2.2))
    (fun q => ⟨(q.1, m.get q.1, q.2), Prod.ext (m.set_get q.1) rfl⟩) L

variable (P L) in
/-- Set the first variable, keeping the value for the second. -/
abbrev setFst (l : LawfulLens σ a) :
    Relabel (Flagged.fails (P (σ × b × a) L)) (Flagged.fails (P (σ × b) L)) :=
  restate (fun p : σ × b × a => (l.set p.1 p.2.2, p.2.1))
    (fun q => ⟨(q.1, q.2, l.get q.1), Prod.ext (l.set_get q.1) rfl⟩) L

variable (P L) in
/-- Forget the value for the first variable. -/
abbrev dropFst [Nonempty a] :
    Relabel (Flagged.fails (P (σ × b × a) L)) (Flagged.fails (P (σ × b) L)) :=
  restate (fun p : σ × b × a => (p.1, p.2.1)) (fun q => ⟨(q.1, q.2, Classical.arbitrary a), rfl⟩) L

variable (P L) in
/-- Forget the value for the second variable. -/
abbrev dropSnd [Nonempty b] :
    Relabel (Flagged.fails (P (σ × b × a) L)) (Flagged.fails (P (σ × a) L)) :=
  restate (fun p : σ × b × a => (p.1, p.2.2)) (fun q => ⟨(q.1, Classical.arbitrary b, q.2), rfl⟩) L

variable {m : LawfulLens σ b} [Nonempty a] [Nonempty b]

/-- Liberating `m` then `l` havocs both. -/
theorem libL_libL_eq (c : Cmd (Flagged.fails (P σ L))) :
    libL l (libL m c) =
      push ((havocSet P L l).comp (setSnd P L m)) (pull ((havocSt P L).comp (dropFst P L)) c) := by
  rw [libL_eq_havoc, libL_eq_havoc, pull_push (f' := setSnd P L m) (g' := dropFst P L)
    (restate_restate fun _ => rfl)
    (beckChevalley_restate fun p q h => ⟨(p.1, p.2, q.2), rfl, Prod.ext h rfl⟩),
    push_comp, pull_comp]

/-- Liberating `l` then `m` havocs both. -/
theorem libL_libL_eq' (c : Cmd (Flagged.fails (P σ L))) :
    libL m (libL l c) =
      push ((havocSet P L m).comp (setFst P L l)) (pull ((havocSt P L).comp (dropSnd P L)) c) := by
  rw [libL_eq_havoc, libL_eq_havoc, pull_push (f' := setFst P L l) (g' := dropSnd P L)
    (restate_restate fun _ => rfl)
    (beckChevalley_restate fun p q h => ⟨(p.1, q.2, p.2), rfl, Prod.ext h rfl⟩),
    push_comp, pull_comp]

/-- Liberations of independent variables commute. -/
theorem libL_comm (hlm : ∀ s v w, l.set (m.set s w) v = m.set (l.set s v) w)
    (c : Cmd (Flagged.fails (P σ L))) : libL l (libL m c) = libL m (libL l c) := by
  rw [libL_libL_eq, libL_libL_eq',
    push_congr (f := (havocSet P L l).comp (setSnd P L m))
      (g := (havocSet P L m).comp (setFst P L l)) (restate_restate fun p => hlm p.1 p.2.2 p.2.1),
    pull_congr (f := (havocSt P L).comp (dropFst P L)) (g := (havocSt P L).comp (dropSnd P L))
      (restate_restate fun _ => rfl)]
  all_goals first | exact Prod.fst_surjective | exact set_surjective _

/-- Liberating an independent variable keeps a command free. -/
theorem LFree.libL (hlm : ∀ s v w, l.set (m.set s w) v = m.set (l.set s v) w)
    {c : Cmd (Flagged.fails (P σ L))} (hc : LFree l c) : LFree l (libL m c) := by
  rw [LFree, libL_comm hlm, hc]

end Comm

end Cmd

end Obs
