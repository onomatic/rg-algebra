import RGAlgebra

/-!
# Composing data refinements function by function

The parity bit for a counter again, now encapsulated: the whole state is hidden, and what is
observed is what each function returns. Each side has an increment returning the new parity;
the abstract one is exact, the count up by one. Data refinement composes as `corres` does in
seL4: the refinement of a program built from functions follows from a fact about each function.

* **Each function.** The concrete increment's relation lies within the abstract increment's,
  carried through the coupling (`inc_within`). This is the leaf fact, a statement about the two
  relations only.
* **Composing.** Carried relations compose (`RGAlgebra.transport_comp`), so two concrete
  increments lie within two abstract increments carried (`twice_within`), with no further
  reasoning about the coupling. The program of two increments meets the composed relation by
  ordinary sequencing, and takes a step (`twiceC_le`).
* **The refinement.** For one increment and for two, `ImplementsC.of_transport_stepped_hidden`
  gives the data refinement (`inc_implements`, `twice_implements`).

The same holds for the program itself, an atomic flip (`incR_implements`, `twiceR_implements`):
that it takes a step is proved from its structure rather than assumed. `dr_vcgen rel` does this
given the coupling and the concrete summary, leaving facts about relations.

Each concrete function's specification records that it takes a step before it returns
(`RGAlgebra.stepped`), and stepped specifications compose. Without it the composite fails
(`twice_not_refl`): two flips can end where they started, so a summary that only gives the
relation allows a run with no steps, which no abstract run of two increments matches.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Optics
open scoped SetRel

namespace DataReifComposeExample

/-- The coupling: the bit is the count's parity. -/
def R : Set (Bool × ℕ) := {x | x.1 = decide (x.2 % 2 = 1)}

theorem parity_succ (n : ℕ) : decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]

/-! ### The two increments, written separately -/

/-- Concrete increment returning `b`: flip the bit, and return it. -/
def qcInc (b : Bool) : Set (Bool × Bool) := {x | x.2 = !x.1 ∧ b = x.2}

/-- Abstract increment returning `b`: add exactly one, and return the parity. -/
def qaInc (b : Bool) : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1 ∧ b = decide (x.2 % 2 = 1)}

/-- Abstract: twice, returning `b`. -/
def qaTwo (b : Bool) : Set (ℕ × ℕ) := {x | x.2 = x.1 + 2 ∧ b = decide (x.2 % 2 = 1)}

/-- Concrete: twice, returning `b`. -/
def qcTwo (b : Bool) : Set (Bool × Bool) := {x | ∃ b₁, x ∈ qcInc b₁ ○ qcInc b}

local notation "carry" => transport (hiddenLens Bool) (hiddenLens ℕ) R

/-- **Each function.** The concrete increment lies within the abstract one, carried through
the coupling. -/
theorem inc_within (b : Bool) : qcInc b ⊆ carry (qaInc b) := by
  rintro ⟨p, p'⟩ ⟨hp, hb⟩ n (hn : p = decide (n % 2 = 1)) -
  simp only at hp hb
  refine ⟨n + 1, ?_, rfl, rfl, ?_⟩
  · change p' = decide ((n + 1) % 2 = 1)
    rw [parity_succ, hp, hn]
  · rw [hb, hp, hn, parity_succ]

/-- **Composing.** Two concrete increments lie within two abstract ones, carried: from the leaf
facts, by composing carried relations. -/
theorem twice_within (b : Bool) : qcTwo b ⊆ carry (qaTwo b) := by
  rintro x ⟨b₁, hx⟩
  obtain ⟨m, h₁, h₂⟩ := hx
  refine transport_mono _ _ ?_ (transport_comp _ _ R (qaInc b₁) (qaInc b)
    ⟨m, inc_within b₁ h₁, inc_within b h₂⟩)
  rintro ⟨n, n''⟩ ⟨n', ⟨h₁, -⟩, h₂, hb⟩
  exact ⟨by simp only at h₁ h₂ ⊢; omega, hb⟩

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, InfiniteSync (K σ) σ]

/-- The concrete increment, as its specification: nothing else runs, any step, and it takes a
step before it returns. -/
noncomputable def incC : Comp (K Bool) Bool :=
  Comp.spec fun b => rgt (Set.diagonal Bool) Set.univ (qcInc b) ⋒ stepped (K Bool) Bool

/-- The concrete program: two increments. -/
noncomputable def twiceC : Comp (K Bool) Bool := incC >>= fun _ => incC

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] in
/-- The program of two increments meets the composed relation, and takes a step, by ordinary
sequencing. -/
theorem twiceC_le :
    (twiceC : Comp (K Bool) Bool) ≤
      Comp.spec fun b => rgt (Set.diagonal Bool) Set.univ (qcTwo b) ⋒ stepped (K Bool) Bool :=
  Comp.bind_le_spec le_rfl (fun _ => le_rfl) fun b₁ _ =>
    (rgt_stepped_seq _ _ _ _).trans (conj_mono (rgt_mono fun _ hx => ⟨b₁, hx⟩) le_rfl)

/-- A coupled abstract state for each bit. -/
theorem coupled (c : Bool) : (c, if c then 1 else 0) ∈ R := by
  change c = decide ((if c then 1 else 0) % 2 = 1)
  cases c <;> rfl

/-- **The refinement, for one increment.** The encapsulated bit implements the exact
counter. -/
theorem inc_implements (ra : Set (ℕ × ℕ)) :
    ImplementsC (hiddenLens Bool) Set.univ (incC : Comp (K Bool) Bool) (hiddenLens ℕ) Set.univ
      (Comp.spec fun b => rgt ra Set.univ (qaInc b)) :=
  ImplementsC.of_transport_stepped_hidden R (fun c _ => ⟨_, trivial, coupled c⟩)
    (fun b => spec_rgt_stepped_ret _ _ _ b)
    (fun _ _ _ _ => rfl) (fun _ c' _ _ _ => ⟨_, coupled c'⟩) inc_within

/-- **The refinement, for two increments**, from the leaf facts: the composed relation is within
the carried one (`twice_within`), and the program meets it and takes a step (`twiceC_le`). -/
theorem twice_implements (ra : Set (ℕ × ℕ)) :
    ImplementsC (hiddenLens Bool) Set.univ (twiceC : Comp (K Bool) Bool) (hiddenLens ℕ)
      Set.univ (Comp.spec fun b => rgt ra Set.univ (qaTwo b)) :=
  ImplementsC.of_transport_stepped_hidden R (fun c _ => ⟨_, trivial, coupled c⟩)
    (fun b => ((Comp.le_def.mp twiceC_le).2 b).trans (spec_rgt_stepped_ret _ _ _ b))
    (fun _ _ _ _ => rfl) (fun _ c' _ _ _ => ⟨_, coupled c'⟩) twice_within

/-! ### Real programs

The same refinements, for the program rather than its specification: an atomic flip that
returns the new bit. That it takes a step before it returns is a fact about the program, from
its structure (`RGAlgebra.Comp.stepped_atomic`, `RGAlgebra.Comp.Stepped.bind_left`); with its
triple it gives the stepped summary (`RGAlgebra.Comp.Stepped.ret_le_rgt_conj`). -/

/-- The rely of a closed program: nothing else runs. -/
instance : SetRel.IsRefl (Set.diagonal Bool) := ⟨fun _ => rfl⟩

instance : SetRel.IsTrans (Set.diagonal Bool) := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩

/-- The concrete increment, as a program: flip the bit atomically, returning the new bit. -/
noncomputable def incR : Comp (K Bool) Bool := Comp.atomic fun p => (!p, !p)

/-- The program: two increments. -/
noncomputable def twiceR : Comp (K Bool) Bool := incR >>= fun _ => incR

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] in
/-- The increment's triple. -/
theorem incR_le : (incR : Comp (K Bool) Bool) ≤
    Comp.spec fun b => rgt (Set.diagonal Bool) Set.univ (qcInc b) := by
  unfold incR Comp.atomic
  refine Comp.spec_mono fun b => (pstep_le_rgt_rely (Set.subset_univ _)).trans (rgt_mono ?_)
  rintro ⟨p, p'⟩ ⟨m', ⟨m, (h₁ : p = m), h₂⟩, (h₃ : m' = p')⟩
  subst h₁ h₃
  obtain ⟨hb, hm⟩ := Prod.mk.inj h₂
  exact ⟨hm.symm, hb.symm.trans hm⟩

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] in
/-- Two increments' triple, by ordinary sequencing. -/
theorem twiceR_le : (twiceR : Comp (K Bool) Bool) ≤
    Comp.spec fun b => rgt (Set.diagonal Bool) Set.univ (qcTwo b) :=
  Comp.bind_le_spec incR_le (fun _ => incR_le) fun b₁ _ =>
    (rgt_seq _ _ _ _).trans (rgt_mono fun _ hx => ⟨b₁, hx⟩)

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] in
/-- Two increments take a step: the first does, and the second does not abort. -/
theorem twiceR_stepped : Comp.Stepped Bool (twiceR : Comp (K Bool) Bool) :=
  (Comp.stepped_atomic _).bind_left fun _ => Comp.noAbort_atomic _

/-- **The refinement, for the program of one increment.** -/
theorem incR_implements (ra : Set (ℕ × ℕ)) :
    ImplementsC (hiddenLens Bool) Set.univ (incR : Comp (K Bool) Bool) (hiddenLens ℕ) Set.univ
      (Comp.spec fun b => rgt ra Set.univ (qaInc b)) :=
  ImplementsC.of_transport_stepped_hidden R (fun c _ => ⟨_, trivial, coupled c⟩)
    (Comp.Stepped.ret_le_rgt_conj incR_le (Comp.stepped_atomic _))
    (fun _ _ _ _ => rfl) (fun _ c' _ _ _ => ⟨_, coupled c'⟩) inc_within

/-- **The refinement, for the program of two increments**, from the leaf facts and the
program's structure. -/
theorem twiceR_implements (ra : Set (ℕ × ℕ)) :
    ImplementsC (hiddenLens Bool) Set.univ (twiceR : Comp (K Bool) Bool) (hiddenLens ℕ)
      Set.univ (Comp.spec fun b => rgt ra Set.univ (qaTwo b)) :=
  ImplementsC.of_transport_stepped_hidden R (fun c _ => ⟨_, trivial, coupled c⟩)
    (Comp.Stepped.ret_le_rgt_conj twiceR_le twiceR_stepped)
    (fun _ _ _ _ => rfl) (fun _ c' _ _ _ => ⟨_, coupled c'⟩) twice_within

/-- **The same, by `dr_vcgen rel`.** Given the coupling and the concrete summary, the tactic
hands the program to `rg_vcgen`, proves that it takes a step from its structure, and leaves the
facts about relations. -/
example (ra : Set (ℕ × ℕ)) :
    ImplementsC (hiddenLens Bool) Set.univ (twiceR : Comp (K Bool) Bool) (hiddenLens ℕ)
      Set.univ (Comp.spec fun b => rgt ra Set.univ (qaTwo b)) := by
  dr_vcgen rel R using (Set.diagonal Bool), Set.univ, qcTwo
  case hinit => exact fun c _ => ⟨_, trivial, coupled c⟩
  -- Two flips: the program's triple.
  case vc =>
    intro s a y h₁ a' y' h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    exact ⟨!s, !s, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  case hr => exact fun _ _ _ _ => rfl
  case hgD => exact fun _ c' _ _ _ => ⟨_, coupled c'⟩
  -- The leaf facts, composed.
  case hqc => exact twice_within

/-- **Why the summary must record a step.** The composite's relation can end where it started, two
flips, while the abstract composite cannot, two increments. Without `stepped`, a run of the
concrete summary with no steps at all would have to be matched by an abstract run with no steps,
which cannot add two: the obligation `ImplementsC.of_transport_hidden` asks of such runs fails.
The program of two increments has no such run, and with `stepped` its summary says so. -/
theorem twice_not_refl :
    ¬ ∀ b c n, (c, n) ∈ R → (c, c) ∈ carry (qaTwo b) → (n, n) ∈ qaTwo b := by
  intro h
  have hc : (false, false) ∈ carry (qaTwo false) := by
    intro n (hn : false = decide (n % 2 = 1)) _
    refine ⟨n + 2, ?_, rfl, rfl, ?_⟩
    · change false = decide ((n + 1 + 1) % 2 = 1)
      rw [parity_succ, parity_succ, ← hn]
      rfl
    · change false = decide ((n + 1 + 1) % 2 = 1)
      rw [parity_succ, parity_succ, ← hn]
      rfl
  have := h false false 0 rfl hc
  exact absurd this.1 (by decide)

end DataReifComposeExample
