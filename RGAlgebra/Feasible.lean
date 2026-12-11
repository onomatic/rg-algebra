import RGAlgebra.StateMaps
import RGAlgebra.Termination

/-!
# Feasibility: behaviours a command really has

A refinement `d ≤ c` says that `c` allows `d`, which proves nothing about what `c` can do: abort
allows everything, so `d ≤ ⊤` for every `d`. To show that a command can do something, such as
terminate, or run forever, the behaviour must not be one that `c` has only by aborting.

An abort happens after finitely many steps, so whether `c` aborts along `d` is a finite test:
`c` aborts within the first `n` steps of `d` when `d ⋒ (seqPow (atom univ univ) n ⨾ ⊤) ≤ c`,
the first `n` steps of `d` followed by abort, since weak conjunction is abort-strict. The tests
for every `n` at once are one equation, as `c ⋒ d` aborts exactly where `c` aborts along `d`:

* `NoAbortOn c d`, `c ⋒ d ≤ d`: wherever `c` aborts along `d`, `d` aborts too;
* `Genuine c d`, `d ≤ c` and `NoAbortOn c d`: `c` allows `d`, and not by aborting. Equivalently
  `d ≤ c` and `c ⋒ d = d` (`genuine_iff`), the form of `rely r ⋒ envOf E = envOf E`.

`Genuine.conj_le` is the finite test: if `c` aborts wherever `d ⋒ t` does, so does `d`.

Being statements that one command is below another, these are proved by refinement, from rules
that follow the structure of `c` (`Genuine.conj`, `NoAbortOn.sup`, `noAbortOn_rgSpec`, …): a
command below `chaos` aborts nowhere, and a rely aborts only along an environment step outside
it.

## Termination and running forever

* `Feasible c`, `¬ c ≤ c ⨾ ⊥`: `c` can terminate, in a run that no abort of `c` covers, since
  `c ⨾ ⊥` keeps the runs of `c` that do not terminate, aborts included. It is not monotone, as
  `⊤` is not feasible, but transfers along genuine behaviours (`Feasible.of_genuine`): a witness
  `d` that is feasible and genuine in `c`, such as one run, makes `c` feasible
  (`feasible_iff_exists`). To terminate in `q`, `Feasible (c ⨾ τ q)`.
* `FeasibleForever c`: some behaviour `d` of `c` that never aborts is genuine in `c` and is not
  finite, `¬ d ≤ fiter (atom univ univ)`. Finite tests see only prefixes, so this one needs a
  witness, built by coinduction; an infinite run is one (`Obs.Feasible`).

That a single run is feasible, or not finite, is a fact about the model, proved for runs in
`Obs.Feasible`, which also builds runs as commands. In a spatial algebra (`RGAlgebra.Spatial`),
where every command is the join of its points, a feasible command has a feasible point that no
abort or divergence of it covers (`Spatial.exists_point_of_feasible`).

## Main results

* `genuine_iff`, `Genuine.trans`, `Genuine.conj`, `Genuine.inf`, `Genuine.sup_left`.
* `noAbortOn_of_le_chaos`, `seq_le_chaos`, `step_le_chaos`, `NoAbortOn.of_le`,
  `noAbortOn_rgSpec`, `genuine_rgSpec` : what aborts nowhere along `d`; a rely-guarantee
  specification along a witness whose environment steps it relies on.
* `Genuine.conj_le` : the finite test for abort along `d`.
* `conj_seq_bot_le` : `(c ⨾ ⊥) ⋒ d ≤ (c ⋒ d) ⨾ ⊥`.
* `Feasible.of_genuine`, `feasible_iff_exists`, `not_feasible_top`.
* `FeasibleForever.of_genuine`, `not_feasibleForever_of_le_fiter`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

set_option linter.unusedSectionVars false

section Algebra

variable {C : Type*} [RelyGuaranteeAlgebra C] {c c' d e t : C}

/-- Wherever `c` aborts along `d`, `d` aborts too. -/
def NoAbortOn (c d : C) : Prop := c ⋒ d ≤ d

/-- `d` is a genuine behaviour of `c`: `c` allows it, and not by aborting. -/
def Genuine (c d : C) : Prop := d ≤ c ∧ NoAbortOn c d

theorem Genuine.conj_eq (h : Genuine c d) : c ⋒ d = d :=
  le_antisymm h.2 (le_conj h.1 le_rfl)

theorem genuine_iff : Genuine c d ↔ d ≤ c ∧ c ⋒ d = d :=
  ⟨fun h => ⟨h.1, h.conj_eq⟩, fun h => ⟨h.1, h.2.le⟩⟩

/-- Everything a command does is genuine in it. -/
theorem Genuine.refl (c : C) : Genuine c c := ⟨le_rfl, (conj_idem c).le⟩

/-! ### Where a command aborts -/

/-- Less aborts in fewer places. -/
theorem NoAbortOn.anti (h : c ≤ c') (h' : NoAbortOn c' d) : NoAbortOn c d :=
  (conj_mono h le_rfl).trans h'

/-- A command that never aborts aborts along nothing. -/
theorem noAbortOn_of_le_chaos (h : c ≤ chaos) (d : C) : NoAbortOn c d :=
  (conj_mono h le_rfl).trans (chaos_conj d).le

theorem NoAbortOn.sup (h₁ : NoAbortOn c d) (h₂ : NoAbortOn e d) : NoAbortOn (c ⊔ e) d := by
  unfold NoAbortOn
  rw [conj_comm, conj_sup, conj_comm d, conj_comm d]
  exact sup_le h₁ h₂

theorem NoAbortOn.conj (h₁ : NoAbortOn c d) (h₂ : NoAbortOn e d) : NoAbortOn (c ⋒ e) d :=
  calc c ⋒ e ⋒ d = (c ⋒ d) ⋒ (e ⋒ d) := by ac_rfl
    _ ≤ d ⋒ d := conj_mono h₁ h₂
    _ = d := conj_idem d

theorem NoAbortOn.inf_left (h : NoAbortOn c d) (e : C) : NoAbortOn (c ⊓ e) d :=
  h.anti inf_le_left

theorem NoAbortOn.inf_right (h : NoAbortOn e d) (c : C) : NoAbortOn (c ⊓ e) d :=
  h.anti inf_le_right

/-- Along part of a witness that never aborts. -/
theorem NoAbortOn.of_le (h : NoAbortOn c e) (he : e ≤ chaos) (hd : d ≤ e) : NoAbortOn c d :=
  calc c ⋒ d ≤ c ⋒ (e ⋒ d) := conj_mono_right c (le_conj hd le_rfl)
    _ = c ⋒ e ⋒ d := (conj_assoc _ _ _).symm
    _ ≤ e ⋒ d := conj_mono h le_rfl
    _ ≤ chaos ⋒ d := conj_mono he le_rfl
    _ = d := chaos_conj d

/-! ### Genuine behaviours -/

theorem Genuine.of_le (hd : d ≤ c) (hc : c ≤ c') (h : NoAbortOn c' d) : Genuine c d :=
  ⟨hd, h.anti hc⟩

theorem genuine_of_le_chaos (hd : d ≤ c) (hc : c ≤ chaos) : Genuine c d :=
  ⟨hd, noAbortOn_of_le_chaos hc d⟩

/-- A genuine behaviour of a genuine behaviour is genuine. -/
theorem Genuine.trans (h₁ : Genuine c d) (h₂ : Genuine d e) : Genuine c e :=
  ⟨h₂.1.trans h₁.1,
    calc c ⋒ e ≤ c ⋒ (d ⋒ e) := conj_mono_right c (le_conj h₂.1 le_rfl)
      _ = c ⋒ d ⋒ e := (conj_assoc _ _ _).symm
      _ ≤ d ⋒ e := conj_mono h₁.2 le_rfl
      _ ≤ e := h₂.2⟩

theorem Genuine.conj (h₁ : Genuine c d) (h₂ : Genuine e d) : Genuine (c ⋒ e) d :=
  ⟨le_conj h₁.1 h₂.1, h₁.2.conj h₂.2⟩

theorem Genuine.inf (h₁ : Genuine c d) (h₂ : Genuine e d) : Genuine (c ⊓ e) d :=
  ⟨le_inf h₁.1 h₂.1, h₁.2.inf_left e⟩

theorem Genuine.sup_left (h : Genuine c d) (he : NoAbortOn e d) : Genuine (c ⊔ e) d :=
  ⟨le_sup_of_le_left h.1, h.2.sup he⟩

theorem Genuine.sup_right (h : Genuine e d) (hc : NoAbortOn c d) : Genuine (c ⊔ e) d :=
  ⟨le_sup_of_le_right h.1, hc.sup h.2⟩

/-- The finite test for abort: if `c` aborts wherever `d ⋒ t` does, so does `d`. With
`t = seqPow (atom univ univ) n ⨾ ⊤`, `d ⋒ t` is the first `n` steps of `d` followed by abort, so
an abort of `c` within the first `n` steps of a genuine behaviour is one of the behaviour's
own. -/
theorem Genuine.conj_le (h : Genuine c d) (ht : d ⋒ t ≤ c) : d ⋒ t ≤ d :=
  calc d ⋒ t = d ⋒ t ⋒ d := by ac_rfl
    _ ≤ c ⋒ d := conj_mono ht le_rfl
    _ ≤ d := h.2

/-! ### Termination -/

/-- The runs of a conjunction that do not terminate include those where one side does not. -/
theorem conj_seq_bot_le (c d : C) : (c ⨾ ⊥) ⋒ d ≤ (c ⋒ d) ⨾ ⊥ := by
  have hc : c ⨾ ⊥ ⨾ ⊤ = c ⨾ ⊥ := by rw [SeqAlgebra.seq_assoc, magic_seq]
  have htop : ((c ⨾ ⊥) ⋒ d) ⨾ ⊤ ≤ (c ⨾ ⊥) ⋒ d :=
    calc ((c ⨾ ⊥) ⋒ d) ⨾ ⊤ = ((c ⨾ ⊥) ⋒ d) ⨾ (⊤ ⋒ nil) := by rw [abort_conj]
      _ ≤ (c ⨾ ⊥ ⨾ ⊤) ⋒ (d ⨾ nil) := conj_seq_le _ _ _ _
      _ = (c ⨾ ⊥) ⋒ d := by rw [hc, seq_nil]
  rw [← seq_bot_eq_self_of_seq_top_le htop]
  exact seq_mono_left (conj_mono ((seq_mono_right c bot_le).trans (seq_nil c).le) le_rfl) _

/-- `c` can terminate, in a run that no abort of `c` covers. -/
def Feasible (c : C) : Prop := ¬ c ≤ c ⨾ ⊥

/-- A command is feasible if a feasible behaviour is genuine in it. -/
theorem Feasible.of_genuine (h : Genuine c d) (hd : Feasible d) : Feasible c := fun hc => hd <|
  calc d ≤ c ⋒ d := le_conj h.1 le_rfl
    _ ≤ (c ⨾ ⊥) ⋒ d := conj_mono hc le_rfl
    _ ≤ (c ⋒ d) ⨾ ⊥ := conj_seq_bot_le c d
    _ ≤ d ⨾ ⊥ := seq_mono_left h.2 ⊥

theorem feasible_iff_exists : Feasible c ↔ ∃ d, Genuine c d ∧ Feasible d :=
  ⟨fun h => ⟨c, .refl c, h⟩, fun ⟨_, h, hd⟩ => hd.of_genuine h⟩

/-- Abort is not feasible: whatever it allows, it allows by aborting. -/
theorem not_feasible_top : ¬ Feasible (⊤ : C) := fun h => h (by rw [abort_seq])

/-- What only follows an abort is not feasible. -/
theorem not_feasible_seq_top (c : C) : ¬ Feasible (c ⨾ ⊤) := fun h =>
  h (by rw [SeqAlgebra.seq_assoc, abort_seq])

end Algebra

/-! ### Rely-guarantee specifications along a witness -/

section Steps

variable {C α : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α] {c d : C}

/-- Steps of `G` and `E` never abort. -/
theorem iter_atom_le_chaos (G E : Set (α × α)) : (iter (atom G E) : C) ≤ chaos := by
  rw [chaos_eq_iter]
  exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))

include α in
/-- Commands that never abort, in sequence, never abort. -/
theorem seq_le_chaos (h₁ : c ≤ chaos) (h₂ : d ≤ chaos) : c ⨾ d ≤ (chaos : C) := by
  refine (seq_mono h₁ h₂).trans_eq ?_
  rw [chaos_eq_iter (α := α)]
  exact iter_seq_iter _

theorem step_le_chaos (r : Set (α × α)) : (π r : C) ≤ chaos := by
  rw [chaos_eq_iter (α := α)]
  exact (le_sup_left : (π r : C) ≤ atom r Set.univ).trans
    ((atom_mono (Set.subset_univ _) le_rfl).trans (le_iter_self _))

theorem env_le_chaos (r : Set (α × α)) : (ε r : C) ≤ chaos := by
  rw [chaos_eq_iter (α := α)]
  exact (le_sup_right : (ε r : C) ≤ atom Set.univ r).trans
    ((atom_mono le_rfl (Set.subset_univ _)).trans (le_iter_self _))

/-- A rely-guarantee specification aborts only along an environment step outside its rely. -/
theorem noAbortOn_rgSpec {r g E : Set (α × α)} (hE : E ⊆ r) (hd : d ≤ iter (atom Set.univ E)) :
    NoAbortOn (rgSpec r g : C) d := by
  have hc : (rgSpec Set.univ Set.univ : C) = chaos := by
    change guar Set.univ = chaos
    rw [guar_eq_iter, chaos_eq_iter]
  have hn : (rgSpec r g : C) ⋒ iter (atom Set.univ E) ≤ chaos :=
    (rgSpec_conj_iter_le (Set.subset_univ _) fun _ hx => hE hx.2).trans_eq hc
  refine NoAbortOn.of_le ?_ (iter_atom_le_chaos _ _) hd
  calc (rgSpec r g : C) ⋒ iter (atom Set.univ E) =
        rgSpec r g ⋒ iter (atom Set.univ E) ⋒ iter (atom Set.univ E) := by
        rw [conj_assoc, conj_idem]
    _ ≤ chaos ⋒ iter (atom Set.univ E) := conj_mono hn le_rfl
    _ = iter (atom Set.univ E) := chaos_conj _

theorem noAbortOn_rely {r E : Set (α × α)} (hE : E ⊆ r) (hd : d ≤ iter (atom Set.univ E)) :
    NoAbortOn (rely r : C) d :=
  noAbortOn_rgSpec hE hd

/-- Program steps in `g` and environment steps in `r` are genuine in `rgSpec r g`. -/
theorem genuine_rgSpec {r g G E : Set (α × α)} (hG : G ⊆ g) (hE : E ⊆ r)
    (hd : d ≤ iter (atom G E)) : Genuine (rgSpec r g : C) d := by
  refine ⟨?_, noAbortOn_rgSpec hE (hd.trans (iter_mono (atom_mono (Set.subset_univ _) le_rfl)))⟩
  calc d ≤ guar g := hd.trans (by
        rw [guar_eq_iter]
        exact iter_mono (atom_mono hG (Set.subset_univ _)))
    _ ≤ rely r ⋒ guar g := le_rely_conj r _
    _ ≤ rgSpec r g := rely_conj_guar r g

theorem genuine_rely {r E : Set (α × α)} (hE : E ⊆ r) (hd : d ≤ iter (atom Set.univ E)) :
    Genuine (rely r : C) d :=
  genuine_rgSpec subset_rfl hE hd

/-! ### Running forever -/

/-- `c` can run forever: some behaviour of `c` that never aborts is genuine in `c` and is not
finite. -/
def FeasibleForever (c : C) : Prop :=
  ∃ d, d ≤ chaos ∧ Genuine c d ∧ ¬ d ≤ fiter (atom (Set.univ : Set (α × α)) Set.univ)

theorem FeasibleForever.of_genuine (h : Genuine c d) (hd : FeasibleForever d) :
    FeasibleForever c :=
  let ⟨e, he, hde, hinf⟩ := hd
  ⟨e, he, h.trans hde, hinf⟩

/-- Finitely many steps cannot run forever. -/
theorem not_feasibleForever_of_le_fiter (h : c ≤ fiter (atom (Set.univ : Set (α × α)) Set.univ)) :
    ¬ FeasibleForever c := fun ⟨_, _, hd, hinf⟩ => hinf (hd.1.trans h)

end Steps

end RGAlgebra
