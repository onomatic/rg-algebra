import RGAlgebra.StdWP

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Std.WP
open scoped SetRel

/-!
# Lean's `vcgen` on programs under a rely

The programs of `rg_vcgen`'s showcase, proved by Lean's own `vcgen` through the interpretation
of `RGAlgebra.StdWP`: straight-line code and a `for` loop written once against Lean's state
classes, the loop while others increase the counter, exceptions through `ExceptT`, local state
through `StateT`, and two threads in parallel, each proved on its own.
-/

set_option experimental.vcgen true

namespace StdWPTest

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

abbrev Alone := RGProg C (Set.diagonal ℕ) Set.univ

noncomputable def addFour : Alone (C := C) Unit := do
  RGProg.atomic fun s => ((), s + 2)
  RGProg.atomic fun s => ((), s + 2)

example : ⦃ fun s t => s = t ⦄ (addFour : Alone (C := C) Unit) ⦃ fun _ s t => t = s + 4 ⦄ := by
  vcgen [addFour]
  all_goals grind

end StdWPTest

namespace StdWPTest2

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-- S5's programs, written once against Lean's classes. -/
def addFour {m : Type → Type} [Monad m] [MonadStateOf ℕ m] : m Unit := do
  modify (· + 2)
  modify (· + 2)

def addTwos {m : Type → Type} [Monad m] [MonadStateOf ℕ m] (k : ℕ) : m Unit := do
  for _ in [0:k] do
    modify (· + 2)

example : ⦃ fun s t => s = t ⦄ (addFour : RGProg C (Set.diagonal ℕ) Set.univ Unit)
    ⦃ fun _ s t => t = s + 4 ⦄ := by
  vcgen [addFour]
  all_goals grind

example (k : ℕ) : ⦃ fun s t => s = t ⦄ (addTwos k : RGProg C (Set.diagonal ℕ) Set.univ Unit)
    ⦃ fun _ s t => t = s + 2 * k ⦄ := by
  vcgen [addTwos] invariants
    · fun pref _ _ s t => t = s + 2 * pref.length
  all_goals grind

/-- The counter only goes up. -/
def up : Set (ℕ × ℕ) := {x | x.1 ≤ x.2}

@[grind =] theorem mem_up {x : ℕ × ℕ} : x ∈ up ↔ x.1 ≤ x.2 := Iff.rfl

instance : SetRel.IsRefl up := ⟨fun a => le_refl a⟩
instance : SetRel.IsTrans up := ⟨fun a b c (h₁ : a ≤ b) (h₂ : b ≤ c) => h₁.trans h₂⟩

/-- The same loop while others increase the counter: what `vcgen` cannot state of `StateM`. -/
example (k : ℕ) : ⦃ fun s t => s = t ⦄ (addTwos k : RGProg C up up Unit)
    ⦃ fun _ s t => s + 2 * k ≤ t ⦄ := by
  vcgen [addTwos] invariants
    · fun pref _ _ s t => s + 2 * pref.length ≤ t
  all_goals grind

def withdraw {m : Type → Type} [Monad m] [MonadStateOf ℕ m] [MonadExceptOf String m]
    (amt : ℕ) : m Unit := do
  let b ← get
  if b < amt then throw "insufficient funds"
  set (b - amt)

/-- Exceptions, by Lean's lifting through `ExceptT`. -/
example (amt : ℕ) : ⦃ fun s t => s = t ⦄
    (withdraw amt : ExceptT String (RGProg C (Set.diagonal ℕ) Set.univ) Unit)
    ⦃ fun _ s t => amt ≤ s ∧ t = s - amt; estack⟨fun _ s t => s < amt ∧ t = s⟩ ⦄ := by
  vcgen [withdraw]
  all_goals grind

/-- Local state, by Lean's lifting through `StateT`: a local count, which no rely reaches, then
a step on the shared counter. -/
noncomputable def countUp (k : ℕ) : StateT ℤ (RGProg C up up) Unit := do
  for _ in [0:k] do
    modifyThe ℤ (· + 1)
  modifyThe ℕ (· + 2)

example (k : ℕ) : ⦃ fun (n : ℤ) s t => n = 0 ∧ s = t ⦄ (countUp (C := C) k)
    ⦃ fun _ n s t => n = k ∧ s + 2 ≤ t ⦄ := by
  vcgen [countUp] invariants
    · fun pref _ _ n s t => n = pref.length ∧ s ≤ t
  all_goals grind

end StdWPTest2

namespace StdWPPar

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set (ℕ × ℕ))] [SyncSteps C (ℕ × ℕ)]

set_option linter.unusedSectionVars false

/-- Steps leaving the first counter alone, and the second. -/
def fstFixed : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1}
def sndFixed : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.2 = x.1.2}

@[grind =] theorem mem_fstFixed {x : (ℕ × ℕ) × (ℕ × ℕ)} : x ∈ fstFixed ↔ x.2.1 = x.1.1 := Iff.rfl
@[grind =] theorem mem_sndFixed {x : (ℕ × ℕ) × (ℕ × ℕ)} : x ∈ sndFixed ↔ x.2.2 = x.1.2 := Iff.rfl

instance : SetRel.IsRefl fstFixed := ⟨fun _ => rfl⟩
instance : SetRel.IsTrans fstFixed := ⟨fun _ _ _ (h₁ : _ = _) (h₂ : _ = _) => h₂.trans h₁⟩
instance : SetRel.IsRefl sndFixed := ⟨fun _ => rfl⟩
instance : SetRel.IsTrans sndFixed := ⟨fun _ _ _ (h₁ : _ = _) (h₂ : _ = _) => h₂.trans h₁⟩

/-- Each thread owns its counter: it relies on the other leaving it alone, and leaves the
other's alone. -/
noncomputable def bumpFst : RGProg C fstFixed sndFixed Unit := modify fun p => (p.1 + 1, p.2)
noncomputable def bumpSnd : RGProg C sndFixed fstFixed Unit := modify fun p => (p.1, p.2 + 1)

@[spec] theorem bumpFst_spec : ⦃ fun s t => s = t ⦄ (bumpFst : RGProg C _ _ Unit)
    ⦃ fun _ s t => t.1 = s.1 + 1 ⦄ := by
  vcgen [bumpFst]
  all_goals grind

@[spec] theorem bumpSnd_spec : ⦃ fun s t => s = t ⦄ (bumpSnd : RGProg C _ _ Unit)
    ⦃ fun _ s t => t.2 = s.2 + 1 ⦄ := by
  vcgen [bumpSnd]
  all_goals grind

/-- In parallel, alone: both counters go up by one, each thread proved on its own. -/
example [InfiniteSync C (ℕ × ℕ)] : ⦃ fun s t => s = t ⦄
    (RGProg.parWith (fun _ s t => t.1 = s.1 + 1) (fun _ s t => t.2 = s.2 + 1) bumpFst bumpSnd :
      RGProg C (Set.diagonal (ℕ × ℕ)) Set.univ (Unit × Unit))
    ⦃ fun _ s t => t.1 = s.1 + 1 ∧ t.2 = s.2 + 1 ⦄ := by
  vcgen
  all_goals first | grind | exact ⟨((), ()), (0, 0), (1, 1), rfl, rfl⟩

end StdWPPar
