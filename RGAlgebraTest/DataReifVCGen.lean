import RGAlgebra

/-!
# `dr_vcgen` on small data structures

Programs over a concrete representation, against specifications over an abstract one, related
by a retrieve function.

* A counter kept as two cells, fully hidden: the program runs alone, and its conditions are
  those of sequential reasoning.
* The same counter's increment run as two threads, one per cell, in parallel inside the block:
  each thread by its own rely-guarantee specification.
* A two-byte counter publishing its count to a cell clients can see and change, relying on them
  not to decrease it.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

namespace DataReifVCGenExample

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K] [∀ σ, InfiniteSync (K σ) σ]

/-! ### A hidden counter in two cells -/

/-- The count the two cells hold. -/
def sum (p : ℕ × ℕ) : ℕ := p.1 + p.2

/-- Fetch-and-increment: read the count, bump the first cell, return what was read. -/
noncomputable def fetchInc : Comp (K (ℕ × ℕ)) ℕ := do
  let n ← Comp.read sum
  Comp.pstep {x : (ℕ × ℕ) × (ℕ × ℕ) | x.2 = (x.1.1 + 1, x.1.2)}
  pure n

/-- Abstract: add one to the count, returning the count before. -/
def fetchIncA (b : ℕ) : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1 ∧ b = x.1}

example : ImplementsC (hiddenLens (ℕ × ℕ)) {p | p = (0, 0)} (fetchInc (K := K))
    (hiddenLens ℕ) {n | n = 0} (Comp.spec fun b => tspec (fetchIncA b)) := by
  dr_vcgen sum with grind [sum, fetchIncA]

/-! ### Two threads inside the block -/

/-- Bump the first cell. -/
noncomputable def incL : Comp (K (ℕ × ℕ)) Unit := Comp.pstep {x | x.2 = (x.1.1 + 1, x.1.2)}

/-- Bump the second cell. -/
noncomputable def incR : Comp (K (ℕ × ℕ)) Unit := Comp.pstep {x | x.2 = (x.1.1, x.1.2 + 1)}

/-- Steps leaving the first cell alone, and the second. -/
def fstFix : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1}
def sndFix : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.2 = x.1.2}

instance : SetRel.IsRefl fstFix := ⟨fun _ => rfl⟩
instance : SetRel.IsTrans fstFix := ⟨fun _ _ _ (h₁ : _ = _) (h₂ : _ = _) => h₂.trans h₁⟩
instance : SetRel.IsRefl sndFix := ⟨fun _ => rfl⟩
instance : SetRel.IsTrans sndFix := ⟨fun _ _ _ (h₁ : _ = _) (h₂ : _ = _) => h₂.trans h₁⟩

omit [StateMaps K] [∀ σ, InfiniteSync (K σ) σ] in
/-- Each thread relies on the other leaving its cell alone, and leaves the other's alone. -/
@[rg_spec] theorem incL_le : (incL : Comp (K (ℕ × ℕ)) Unit) ≤
    Comp.spec fun _ => rgt fstFix sndFix {x | x.2.1 = x.1.1 + 1} := by
  rg_vcgen with grind [incL, fstFix, sndFix]
  case guar => rintro x (hx | (hx : x.2 = _)) <;> simp_all [sndFix]

omit [StateMaps K] [∀ σ, InfiniteSync (K σ) σ] in
@[rg_spec] theorem incR_le : (incR : Comp (K (ℕ × ℕ)) Unit) ≤
    Comp.spec fun _ => rgt sndFix fstFix {x | x.2.2 = x.1.2 + 1} := by
  rg_vcgen with grind [incR, fstFix, sndFix]
  case guar => rintro x (hx | (hx : x.2 = _)) <;> simp_all [fstFix]

/-- Bumping both cells in parallel adds two to the count. -/
example : ImplementsC (hiddenLens (ℕ × ℕ)) {p | p = (0, 0)} (Comp.par incL incR : Comp (K _) _)
    (hiddenLens ℕ) {n | n = 0} (Comp.spec fun _ => tspec {x | x.2 = x.1 + 2}) := by
  dr_vcgen sum with grind [sum, fstFix, sndFix]

/-! ### Publishing to a cell clients can see -/

/-- Two cells holding a count, and a cell clients can see and change. -/
structure Pub where
  a : ℕ
  b : ℕ
  out : ℕ

/-- The abstract count, and the same visible cell. -/
structure Cnt where
  n : ℕ
  out : ℕ

instance : Nonempty Pub := ⟨⟨0, 0, 0⟩⟩
instance : Nonempty Cnt := ⟨⟨0, 0⟩⟩

def outP : LawfulLens Pub ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def outN : LawfulLens Cnt ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The count the cells hold, with the visible cell as it is. -/
def retr (s : Pub) : Cnt := ⟨s.a + s.b, s.out⟩

/-- Bump the first cell and publish the new count. -/
noncomputable def pubInc : Comp (K Pub) Unit :=
  Comp.pstep {x | x.2 = { x.1 with a := x.1.a + 1, out := x.1.a + 1 + x.1.b }}

/-- Clients do not decrease the visible cell. -/
def noDec : Set (Cnt × Cnt) := {x | x.1.out ≤ x.2.out}

instance : SetRel.IsRefl noDec := ⟨fun x => show x.out ≤ x.out from le_refl _⟩
instance : SetRel.IsTrans noDec :=
  ⟨fun a b c (h₁ : a.out ≤ b.out) (h₂ : b.out ≤ c.out) => show a.out ≤ c.out from h₁.trans h₂⟩

/-- Abstract: add one to the count; the visible cell is then at least the count. -/
def incPub : Set (Cnt × Cnt) := {x | x.2.n = x.1.n + 1 ∧ x.2.n ≤ x.2.out}

example : ImplementsC outP {s | s.a = 0 ∧ s.b = 0} (pubInc (K := K))
    outN {s | s.n = 0} (Comp.spec fun _ => rgt noDec Set.univ incPub) := by
  dr_vcgen retr with grind [retr, noDec, incPub, outP]

end DataReifVCGenExample
