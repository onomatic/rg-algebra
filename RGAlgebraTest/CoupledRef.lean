import RGAlgebra

/-!
# Refining a parallel program thread by thread

Two abstract counters `(n₁, n₂)`, each incremented by its own thread, are kept concretely as
twice their values. Each concrete thread adds two to its cell and refines the abstract thread
adding one to its counter, under the coupling `c = 2 · n`. Coupled refinement is a congruence,
so the concrete parallel program refines the abstract one, and so does running each thread
twice in sequence.

The same holds of programs against programs, with no specification between them: a loop of
concrete steps adding two refines a loop of abstract steps adding one, step by step.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

namespace CoupledRefExample

/-- The coupling: each cell holds twice its counter. -/
def R : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {p | p.1.1 = 2 * p.2.1 ∧ p.1.2 = 2 * p.2.2}

/-! ### The threads, concrete and abstract, each touching one component -/

/-- The first component is left alone by others, and only it is changed. -/
def relyFst : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1}
def guarFst : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.2 = x.1.2}
/-- Likewise the second. -/
def relySnd : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.2 = x.1.2}
def guarSnd : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1}

/-- Add `k` to the first component, or the second. -/
def addFst (k : ℕ) : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1 + k}
def addSnd (k : ℕ) : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.2 = x.1.2 + k}

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K] [SubsetMaps K]

/-- Each concrete thread refines its abstract thread. -/
theorem fst_refines :
    CoupledRef R (rgt relyFst guarFst (addFst 2) : K (ℕ × ℕ)) (rgt relyFst guarFst (addFst 1)) :=
  CoupledRef.of_rgt
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, R, relyFst,
      Set.mem_ofPred_eq] at hx ⊢; omega)
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, R, guarFst,
      Set.mem_ofPred_eq] at hx ⊢; omega)
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, R, addFst,
      Set.mem_ofPred_eq] at hx ⊢; omega)

theorem snd_refines :
    CoupledRef R (rgt relySnd guarSnd (addSnd 2) : K (ℕ × ℕ)) (rgt relySnd guarSnd (addSnd 1)) :=
  CoupledRef.of_rgt
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, R, relySnd,
      Set.mem_ofPred_eq] at hx ⊢; omega)
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, R, guarSnd,
      Set.mem_ofPred_eq] at hx ⊢; omega)
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, R, addSnd,
      Set.mem_ofPred_eq] at hx ⊢; omega)

/-- So the parallel program refines the abstract parallel program, thread by thread. -/
theorem par_refines :
    CoupledRef R
      (rgt relyFst guarFst (addFst 2) ∥ rgt relySnd guarSnd (addSnd 2) : K (ℕ × ℕ))
      (rgt relyFst guarFst (addFst 1) ∥ rgt relySnd guarSnd (addSnd 1)) :=
  fst_refines.par snd_refines

/-- And each thread run twice. -/
theorem par_seq_refines :
    CoupledRef R
      ((rgt relyFst guarFst (addFst 2) ⨾ rgt relyFst guarFst (addFst 2)) ∥
        (rgt relySnd guarSnd (addSnd 2) ⨾ rgt relySnd guarSnd (addSnd 2)) : K (ℕ × ℕ))
      ((rgt relyFst guarFst (addFst 1) ⨾ rgt relyFst guarFst (addFst 1)) ∥
        (rgt relySnd guarSnd (addSnd 1) ⨾ rgt relySnd guarSnd (addSnd 1))) :=
  (fst_refines.seq fst_refines).par (snd_refines.seq snd_refines)

/-! ### Programs against programs -/

/-- Each concrete thread loops adding two to its cell; each abstract thread loops adding one to
its counter. Neither restricts its environment. -/
theorem fst_loop_refines :
    CoupledRef R (iter (atom (addFst 2 ∩ guarFst) Set.univ) : K (ℕ × ℕ))
      (iter (atom (addFst 1 ∩ guarFst) Set.univ)) :=
  (CoupledRef.atom (rc := Set.univ) (ra := Set.univ)
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, R, addFst, guarFst,
      Set.mem_ofPred_eq] at hx ⊢; omega)
    (fun _ _ => trivial)).iter

theorem snd_loop_refines :
    CoupledRef R (iter (atom (addSnd 2 ∩ guarSnd) Set.univ) : K (ℕ × ℕ))
      (iter (atom (addSnd 1 ∩ guarSnd) Set.univ)) :=
  (CoupledRef.atom (rc := Set.univ) (ra := Set.univ)
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, R, addSnd, guarSnd,
      Set.mem_ofPred_eq] at hx ⊢; omega)
    (fun _ _ => trivial)).iter

/-- The two loops in parallel refine the two abstract loops in parallel. -/
theorem par_loops_refine :
    CoupledRef R
      (iter (atom (addFst 2 ∩ guarFst) Set.univ) ∥ iter (atom (addSnd 2 ∩ guarSnd) Set.univ) :
        K (ℕ × ℕ))
      (iter (atom (addFst 1 ∩ guarFst) Set.univ) ∥ iter (atom (addSnd 1 ∩ guarSnd) Set.univ)) :=
  fst_loop_refines.par snd_loop_refines

end CoupledRefExample
