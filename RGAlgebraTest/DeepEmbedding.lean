import RGAlgebra

/-!
# A deeply embedded language

Programs of a small imperative language, given as syntax (`Cmd`), mean commands by structural
recursion (`Cmd.denote`). `rg_vcgen` proves concrete programs by unfolding their meaning, as it
does any definition, and threads in parallel by their registered specifications. Programs with
unknown parts, as in rules for every program of the language, are proved from hypotheses
specifying those parts.
-/

namespace DeepEmbedding

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra
open scoped SetRel

set_option linter.unusedSectionVars false

/-- A language over one natural-number variable. -/
inductive Cmd where
  | skip
  | assign (e : ℕ → ℕ)
  | seq (c d : Cmd)
  | ite (b : ℕ → Bool) (c d : Cmd)
  | par (c d : Cmd)

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]
  [InfiniteSync C ℕ]

/-- What a program means: an assignment is one atomic step. -/
noncomputable def Cmd.denote : Cmd → Comp C Unit
  | .skip => pure ()
  | .assign e => Comp.atomic fun s => ((), e s)
  | .seq c d => do c.denote; d.denote
  | .ite b c d => do
    let s ← Comp.read id
    if b s then c.denote else d.denote
  | .par c d => do
    let _ ← Comp.par c.denote d.denote
    pure ()

/-- Add one, then double if even, else add three. -/
def prog : Cmd :=
  .seq (.assign (· + 1)) (.ite (fun s => s % 2 == 0) (.assign (· * 2)) (.assign (· + 3)))

/-- A concrete program: its meaning is unfolded. -/
example : (prog.denote : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 % 2 = 0 ∧ x.1 + 1 ≤ x.2} := by
  rg_vcgen with grind

/-- The variable only goes up. -/
def up : Set (ℕ × ℕ) := {x | x.1 ≤ x.2}

@[grind =] theorem mem_up {x : ℕ × ℕ} : x ∈ up ↔ x.1 ≤ x.2 := Iff.rfl

instance : SetRel.IsRefl up := ⟨fun a => le_refl a⟩
instance : SetRel.IsTrans up := ⟨fun a b c (h₁ : a ≤ b) (h₂ : b ≤ c) => h₁.trans h₂⟩

def bump : Cmd := .assign (· + 1)

@[rg_spec] theorem bump_le : (bump.denote : Comp C Unit) ≤
    Comp.spec fun _ => rgt up up {x | x.1 + 1 ≤ x.2} := by
  rg_vcgen with grind

/-- Threads in parallel, by their registered specifications. -/
example : ((Cmd.par bump bump).denote : Comp C Unit) ≤
    Comp.spec fun _ => rgt up up {x | x.1 + 1 ≤ x.2} := by
  rg_vcgen with grind

/-! ### Programs with unknown parts -/

/-- Sequencing, for any programs: their specifications are hypotheses. -/
example (c d : Cmd) (P Q : Set (ℕ × ℕ))
    (hc : (c.denote : Comp C Unit) ≤ Comp.spec fun _ => atspec P)
    (hd : (d.denote : Comp C Unit) ≤ Comp.spec fun _ => atspec Q) :
    ((Cmd.seq c d).denote : Comp C Unit) ≤ Comp.spec fun _ => atspec (P ○ Q) := by
  rg_vcgen with grind

/-- A conditional, for any branches. -/
example (b : ℕ → Bool) (c d : Cmd) (P : Set (ℕ × ℕ))
    (hc : (c.denote : Comp C Unit) ≤ Comp.spec fun _ => atspec P)
    (hd : (d.denote : Comp C Unit) ≤ Comp.spec fun _ => atspec P) :
    ((Cmd.ite b c d).denote : Comp C Unit) ≤ Comp.spec fun _ => atspec P := by
  rg_vcgen

/-- Parallel composition, for any threads: each by its hypothesis, under the rely-guarantee
rule. -/
example (c d : Cmd) (P Q : Set (ℕ × ℕ))
    (hc : (c.denote : Comp C Unit) ≤ Comp.spec fun _ => rgt up up P)
    (hd : (d.denote : Comp C Unit) ≤ Comp.spec fun _ => rgt up up Q) :
    ((Cmd.par c d).denote : Comp C Unit) ≤ Comp.spec fun _ => rgt up up (P ∩ Q) := by
  rg_vcgen with grind

/-- A hypothesis may be general, its parameters fixed by the program. -/
example (h : ∀ n, ((Cmd.assign (· + n)).denote : Comp C Unit) ≤
      Comp.spec fun _ => atspec {x | x.2 = x.1 + n}) :
    ((Cmd.seq (.assign (· + 2)) (.assign (· + 3))).denote : Comp C Unit) ≤
      Comp.spec fun _ => atspec {x | x.2 = x.1 + 5} := by
  rg_vcgen with grind

/-- A hypothesis with a premise of its own: the premise is asserted before its specification,
and left to the condition. A hypothesis is used wherever it matches, the whole program included,
so this one is about assignments only. -/
example (h : ∀ n, n ≠ 0 → ((Cmd.assign (· + n)).denote : Comp C Unit) ≤
      Comp.spec fun _ => atspec {x | x.1 < x.2}) :
    ((Cmd.seq (.assign (· + 2)) (.assign (· + 3))).denote : Comp C Unit) ≤
      Comp.spec fun _ => atspec {x | x.1 + 2 ≤ x.2} := by
  rg_vcgen with grind

/-- A program chosen by a `match` on a value, each branch by the hypothesis at its argument. -/
example (v : Option Cmd) (P : Set (ℕ × ℕ)) (hP : ∀ s, (s, s) ∈ P)
    (h : ∀ c : Cmd, (c.denote : Comp C Unit) ≤ Comp.spec fun _ => atspec P) :
    (match v with
      | some c => Cmd.denote c
      | none => pure () : Comp C Unit) ≤ Comp.spec fun _ => atspec P := by
  rg_vcgen
  intro s
  cases v <;> simp_all

end DeepEmbedding
