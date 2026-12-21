import Obs.ParSpan
import RGAlgebra.Presheaf.CoupledRefPar
import Obs.LabelSync
import Obs.Presheaf

/-!
# Constrained parallel composition, on runs

Parallel composition of commands over runs is the span over runs of two threads
(`Obs.Cmd.instParSpan`), so constraints on the two threads apply to it: a schedule that runs the
left thread's steps first is one, and what holds of `c ∥ d` by refinement holds under it. And a
law of `∥` not derivable from the rely-guarantee axioms holds, through the span: two finite
threads cut where the later finishes (`RGAlgebra.ParSpan.release_cut`).
-/

namespace RGAlgebraTest.ParSpan

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SyncSteps TwoThreadAlgebra ParSpan Obs

/-- Commands over runs of a counter, one thread's view. -/
abbrev K := Obs.Cmd (Obs.Flagged.fails (Obs.Runs ℕ Obs.Agent))

/-- Commands over runs of a counter, two threads. -/
abbrev K₂ := Obs.Cmd (Obs.Flagged.fails (Obs.Runs ℕ Obs.Agent2))

/-- With no constraint, the span is parallel composition. -/
example (c d : K) : (c ∥[(chaos₂ : K₂)] d) = c ∥ d := parWith_chaos c d

/-- Scheduling the left thread first only removes runs. -/
example (c d : K) : (c ∥[leftFirst K₂] d) ≤ c ∥ d := leftFirst_le_par c d

/-- So a rely-guarantee specification met by `c ∥ d` is met under the schedule. -/
example {r g : Set (ℕ × ℕ)} {c d : K} (h : c ∥ d ≤ rgSpec r g) :
    (c ∥[leftFirst K₂] d) ≤ rgSpec r g :=
  parWith_le_of_par_le leftFirst_le_chaos₂ h

/-- Two threads that take finitely many steps, each then idling while the environment acts:
their parallel composition cuts where the later finishes. This is the finite release cut of the
fair-parallel laws, for runs. -/
example (c d : K) (hc : c ⋒ fiter (atom Set.univ Set.univ) = c)
    (hd : d ⋒ fiter (atom Set.univ Set.univ) = d) :
    ((c ⨾ fiter (ε Set.univ)) ∥ (d ⨾ fiter (ε Set.univ))) ⨾ skip = (c ⨾ skip) ∥ (d ⨾ skip) :=
  release_cut hc hd

/-- Runs of `c ∥ d` whose program steps are in `g` and environment steps in `r` are runs of two
threads, each with the other's steps as its environment's. -/
example (g r : Set (ℕ × ℕ)) (c d : K) :
    iter (atom g r) ⋒ (c ∥ d) ≤ (iter (atom g (r ∪ g)) ⋒ c) ∥ (iter (atom g (r ∪ g)) ⋒ d) :=
  iter_atom_conj_par_le (D := K₂) g r c d

end RGAlgebraTest.ParSpan

namespace RGAlgebraTest.ParSpanCoupled

open RGAlgebra RelyGuaranteeAlgebra

/-- Over runs, coupled refinement by a simulation is a congruence for `∥`. -/
example {γ α : Type} {R : Set (γ × α)} {G E : Set ((γ × α) × (γ × α))}
    {c₁ c₂ : Obs.Cmd (Obs.Flagged.fails (Obs.Runs γ Obs.Agent))}
    {a₁ a₂ : Obs.Cmd (Obs.Flagged.fails (Obs.Runs α Obs.Agent))}
    (h₁ : CoupledRefS (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent)))
      R G (E ∪ G) c₁ a₁)
    (h₂ : CoupledRefS (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent)))
      R G (E ∪ G) c₂ a₂) :
    CoupledRefS (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent)))
      R G E (c₁ ∥ c₂) (a₁ ∥ a₂) :=
  h₁.par (D := Obs.Cmd (Obs.Flagged.fails (Obs.Runs (γ × α) Obs.Agent2))) h₂

/-- Over runs, threads known rely-guarantee style refine, each along its rely. -/
example {γ α : Type} {R : Set (γ × α)} {G E : Set ((γ × α) × (γ × α))}
    {r₁ g₁ r₂ g₂ : Set (γ × γ)} {c₁ c₂ : Obs.Cmd (Obs.Flagged.fails (Obs.Runs γ Obs.Agent))}
    {a₁ a₂ : Obs.Cmd (Obs.Flagged.fails (Obs.Runs α Obs.Agent))}
    (hc₁ : c₁ ≤ rgSpec r₁ g₁) (hc₂ : c₂ ≤ rgSpec r₂ g₂)
    (hg₁ : G ∩ relPre Prod.fst g₁ ⊆ relPre Prod.fst r₂)
    (hg₂ : G ∩ relPre Prod.fst g₂ ⊆ relPre Prod.fst r₁)
    (hE₁ : E ⊆ relPre Prod.fst r₁) (hE₂ : E ⊆ relPre Prod.fst r₂)
    (h₁ : CoupledRefS (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent)))
      R (G ∩ relPre Prod.fst g₁) (E ∪ (G ∩ relPre Prod.fst g₂)) c₁ a₁)
    (h₂ : CoupledRefS (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent)))
      R (G ∩ relPre Prod.fst g₂) (E ∪ (G ∩ relPre Prod.fst g₁)) c₂ a₂) :
    CoupledRefS (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent)))
      R G E (c₁ ∥ c₂) (a₁ ∥ a₂) :=
  CoupledRefS.par_rg (D := Obs.Cmd (Obs.Flagged.fails (Obs.Runs (γ × α) Obs.Agent2)))
    hc₁ hc₂ hg₁ hg₂ hE₁ hE₂ h₁ h₂

end RGAlgebraTest.ParSpanCoupled
