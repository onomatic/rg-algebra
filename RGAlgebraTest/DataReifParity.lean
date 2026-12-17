import RGAlgebra

/-!
# Data refinement by a relational coupling: a parity bit for a counter

An abstract counter `n` and a concrete bit `p`, each with an output cell `out` that clients can
see. The abstract increment adds one to `n` and writes its parity out; the concrete one flips `p`
and writes it out. Only the parity is ever observed, so the bit implements the counter.

The coupling `p = (n odd)` relates each bit to infinitely many counts: it is a relation, not a
function. `Implements.of_rgt` asks the abstract guarantee of every pair of coupled states across
a concrete step, which fails here: the flip from `p = false` to `p = true` is coupled to
`n = 0 → 3`, which is no increment (`not_every_coupled_step`). `Implements.of_rgt_sim` asks only
for one abstract step per concrete one, the increment, and the abstract postcondition only of
states those steps reach: there the count has gone up, since its parity changed
(`parity_implements`).

With an exact abstract postcondition, one more, reachability is not enough, and the simulation
keeps an invariant relating the start to the current pair (`exact_implements`, by
`Implements.of_rgt_inv`).
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Optics

namespace DataReifParityExample

/-- The concrete state: a bit and the output cell. -/
structure CState where
  p : Bool
  out : Bool

/-- The abstract state: the count and the output cell. -/
structure AState where
  n : ℕ
  out : Bool

instance : Nonempty CState := ⟨⟨false, false⟩⟩
instance : Nonempty AState := ⟨⟨0, false⟩⟩

/-- The observable part of the concrete state. -/
def outC : LawfulLens CState Bool where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The observable part of the abstract state. -/
def outA : LawfulLens AState Bool where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The coupling: the bit is the count's parity. Each bit is coupled to infinitely many
counts. -/
def R : Set (CState × AState) := {x | x.1.p = decide (x.2.n % 2 = 1)}

/-! ### The two specifications, written separately -/

/-- Concrete: each step flips the bit and writes it out; altogether the bit has flipped. -/
def gc : Set (CState × CState) := {x | x.2.p = !x.1.p ∧ x.2.out = x.2.p}
def qc : Set (CState × CState) := {x | x.2.p = !x.1.p}

/-- Abstract: each step adds one and writes the parity out; altogether the count has gone up. -/
def ga : Set (AState × AState) := {x | x.2.n = x.1.n + 1 ∧ x.2.out = decide (x.2.n % 2 = 1)}
def qa : Set (AState × AState) := {x | x.1.n < x.2.n}

theorem parity_succ (n : ℕ) : decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]

/-- Not every coupled step is an increment: the universal obligation of `Implements.of_rgt`
fails for this coupling. -/
theorem not_every_coupled_step :
    ¬ ∀ c a c' a', (c, a) ∈ R → (c', a') ∈ R → outC.get c = outA.get a →
      outC.get c' = outA.get a' → (c, c') ∈ gc → (a, a') ∈ ga := by
  intro h
  have := h ⟨false, false⟩ ⟨0, false⟩ ⟨true, true⟩ ⟨3, true⟩
    (show false = decide (0 % 2 = 1) by decide) (show true = decide (3 % 2 = 1) by decide)
    rfl rfl ⟨rfl, rfl⟩
  exact absurd this.1 (by decide)

/-- Chains of abstract steps and changes to the output never lower the count. -/
theorem le_of_reach {a a' : AState} (h : (a, a') ∈ relRTC (obsOnly outA ∪ ga)) : a.n ≤ a'.n := by
  change Relation.ReflTransGen _ a a' at h
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    rcases hbc with hb | ⟨hb, -⟩
    · obtain ⟨u, hu⟩ := mem_obsOnly.mp hb
      simp only at hu
      rw [hu]
      exact ih
    · simp only at hb
      omega

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, InfiniteSync (K σ) σ]

/-- **The bit implements the counter**, from any start and whatever the abstract rely, by a
forward simulation: each flip is matched by an increment. -/
theorem parity_implements (ra : Set (AState × AState)) :
    Implements outC Set.univ (rgt Set.univ gc qc : K CState)
      outA Set.univ (rgt ra ga qa) := by
  refine Implements.of_rgt_sim outC outA R ?hR ?hinit le_rfl ?hr ?hsim ?hq
  case hR =>
    intro c a u h _
    exact h
  case hinit =>
    intro c _
    refine ⟨⟨if c.p then 1 else 0, c.out⟩, Set.mem_univ _, ?_, rfl⟩
    change c.p = decide ((if c.p then 1 else 0) % 2 = 1)
    cases c.p <;> rfl
  case hr =>
    intro _ _ _ _ _ _
    exact Set.mem_univ _
  case hsim =>
    rintro c a c' hca - ⟨hp, ho⟩
    refine ⟨⟨a.n + 1, c'.out⟩, ?_, rfl, rfl, ?_⟩
    · change c'.p = decide ((a.n + 1) % 2 = 1)
      rw [parity_succ, hp]
      exact congrArg _ hca
    · change c'.out = decide ((a.n + 1) % 2 = 1)
      rw [ho, hp, parity_succ]
      exact congrArg _ hca
  case hq =>
    intro c a c' a' _ _ hca hca' _ _ hqc hreach
    have hle := le_of_reach hreach
    change a.n < a'.n
    refine lt_of_le_of_ne hle fun e => ?_
    have h₁ : c.p = decide (a.n % 2 = 1) := hca
    have h₂ : c'.p = decide (a'.n % 2 = 1) := hca'
    have h₃ : c'.p = !c.p := hqc
    rw [h₂, h₁, ← e] at h₃
    cases decide (a.n % 2 = 1) <;> simp at h₃

/-! ### Exactly one more

Now the abstract specification says nothing of its steps, and its postcondition is exact: the
count has gone up by one. The bit still implements it: from a start `(p₀, n₀)`, keep the witness
at `n₀` while the bit is as it started and at `n₀ + 1` while it is flipped. That choice depends
on where the run began, which reachability cannot see: every coupled end is reachable when any
step is allowed (`not_every_reachable_end`). An invariant relating the start to the current pair
can (`exact_implements`). -/

/-- Abstract, exactly: the count has gone up by one. -/
def qa₁ : Set (AState × AState) := {x | x.2.n = x.1.n + 1}

/-- With any abstract step allowed, not every reachable coupled end is one more: the obligation of
`Implements.of_rgt_sim` fails. -/
theorem not_every_reachable_end :
    ¬ ∀ c a c' a', c ∈ (Set.univ : Set CState) → a ∈ (Set.univ : Set AState) → (c, a) ∈ R →
      (c', a') ∈ R → outC.get c = outA.get a → outC.get c' = outA.get a' → (c, c') ∈ qc →
      (a, a') ∈ relRTC (obsOnly outA ∪ Set.univ) → (a, a') ∈ qa₁ := by
  intro h
  have := h ⟨false, false⟩ ⟨4, false⟩ ⟨true, true⟩ ⟨1, true⟩ trivial trivial
    (show false = decide (4 % 2 = 1) by decide) (show true = decide (1 % 2 = 1) by decide)
    rfl rfl (show true = !false from rfl) (Relation.ReflTransGen.single (Or.inr trivial))
  exact absurd (show (1 : ℕ) = 4 + 1 from this) (by decide)

/-- The invariant: the start was coupled, and the count is the start's while the bit is as it
started, one more while it is flipped. -/
def J (c₀ : CState) (a₀ : AState) (c : CState) (a : AState) : Prop :=
  c₀.p = decide (a₀.n % 2 = 1) ∧ a.n = a₀.n + (if c.p = c₀.p then 0 else 1)

/-- **The bit implements the exact counter**, by a forward simulation keeping the invariant. -/
theorem exact_implements (ra : Set (AState × AState)) :
    Implements outC Set.univ (rgt Set.univ gc qc : K CState)
      outA Set.univ (rgt ra Set.univ qa₁) := by
  refine Implements.of_rgt_inv outC outA R J ?hR ?hinit le_rfl ?hr ?hJ0 ?hJenv ?hsim ?hq
  case hR =>
    intro c a u h _
    exact h
  case hinit =>
    intro c _
    refine ⟨⟨if c.p then 1 else 0, c.out⟩, Set.mem_univ _, ?_, rfl⟩
    change c.p = decide ((if c.p then 1 else 0) % 2 = 1)
    cases c.p <;> rfl
  case hr =>
    intro _ _ _ _ _ _
    exact Set.mem_univ _
  case hJ0 =>
    intro c a _ _ h _
    exact ⟨h, by simp⟩
  case hJenv =>
    intro _ _ _ _ _ hJ _ _
    exact hJ
  case hsim =>
    rintro c₀ a₀ c a c' ⟨h₀, -⟩ - - ⟨-, -⟩
    refine ⟨⟨a₀.n + (if c'.p = c₀.p then 0 else 1), c'.out⟩, ?_, rfl, Set.mem_univ _, h₀, rfl⟩
    change c'.p = decide ((a₀.n + (if c'.p = c₀.p then 0 else 1)) % 2 = 1)
    rcases Nat.mod_two_eq_zero_or_one a₀.n with h | h <;>
      cases hc' : c'.p <;> cases hc₀ : c₀.p <;> simp_all [Nat.add_mod]
  case hq =>
    rintro c₀ a₀ c a - - ⟨-, hn⟩ - - (hqc : c.p = !c₀.p)
    change a.n = a₀.n + 1
    rw [hn, hqc]
    cases c₀.p <;> rfl

end DataReifParityExample
