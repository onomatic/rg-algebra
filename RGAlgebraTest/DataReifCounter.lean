import RGAlgebra

/-!
# Data refinement of an encapsulated counter

An abstract counter `n` and a concrete one in two bytes `hi`, `lo`, each with an output cell
`out` that clients can see and change. The counter itself is hidden: only `out` is observable.
Each side is specified separately over its own state type: an increment that writes the new
count to `out`, and a guarantee that the count never goes down.

The statement proved is `Implements`: everything a client can observe of the concrete counter,
it can observe of the abstract one. It is discharged by `Implements.of_rgt` from obligations
about the two state types only: the coupling `n = 256·hi + lo`, kept when clients change `out`,
holding initially, and taking the concrete guarantee and postcondition to the abstract ones.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Optics

namespace DataReifCounterExample

/-- The concrete state: two bytes and the output cell. -/
structure CState where
  hi : ℕ
  lo : Fin 256
  out : ℕ

/-- The abstract state: the count and the output cell. -/
structure AState where
  n : ℕ
  out : ℕ

instance : Nonempty CState := ⟨⟨0, 0, 0⟩⟩
instance : Nonempty AState := ⟨⟨0, 0⟩⟩

/-- The observable part of the concrete state. -/
def outC : LawfulLens CState ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The observable part of the abstract state. -/
def outA : LawfulLens AState ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The count the bytes hold. -/
def val (s : CState) : ℕ := 256 * s.hi + s.lo

/-- The coupling: the bytes hold the count. -/
def R : Set (CState × AState) := {x | val x.1 = x.2.n}

/-! ### The two specifications, written separately -/

/-- Concrete: clients leave the bytes alone; the count never goes down; the increment adds one
and writes the new count out. -/
def rc : Set (CState × CState) := {x | x.2.hi = x.1.hi ∧ x.2.lo = x.1.lo}
def gc : Set (CState × CState) := {x | val x.1 ≤ val x.2}
def qc : Set (CState × CState) := {x | val x.2 = val x.1 + 1 ∧ x.2.out = val x.2}

/-- Abstract: the count never goes down; the increment adds one and writes it out. -/
def ga : Set (AState × AState) := {x | x.1.n ≤ x.2.n}
def qa : Set (AState × AState) := {x | x.2.n = x.1.n + 1 ∧ x.2.out = x.2.n}

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K] [∀ σ, InfiniteSync (K σ) σ]

/-- Started at zero, the concrete counter implements the abstract one, whatever the abstract
rely. -/
theorem counter_implements (ra : Set (AState × AState)) :
    Implements outC {s | s.hi = 0 ∧ s.lo = 0} (rgt rc gc qc : K CState)
      outA {s | s.n = 0} (rgt ra ga qa) := by
  refine Implements.of_rgt outC outA R ?hR ?hinit le_rfl ?hr ?hgD ?hg ?hq
  case hR =>
    intro c a u h _
    exact h
  case hinit =>
    rintro ⟨hi, lo, out⟩ ⟨rfl, rfl⟩
    exact ⟨⟨0, out⟩, rfl, rfl, rfl⟩
  case hr =>
    intro c a u _ _ _
    exact ⟨rfl, rfl⟩
  case hgD =>
    intro _ c' _ _
    exact ⟨⟨val c', c'.out⟩, rfl, rfl⟩
  case hg =>
    rintro c a c' a' (hca : val c = a.n) (hca' : val c' = a'.n) - - (h : val c ≤ val c')
    change a.n ≤ a'.n
    omega
  case hq =>
    rintro c a c' a' (hca : val c = a.n) (hca' : val c' = a'.n) - (ho : c'.out = a'.out)
      ⟨(h₁ : val c' = val c + 1), (h₂ : c'.out = val c')⟩
    change a'.n = a.n + 1 ∧ a'.out = a'.n
    exact ⟨by omega, by rw [← ho, h₂, hca']⟩

/-! ### Relying on clients

Now clients promise not to decrease `out`, on both sides. Where a client breaks the promise,
both blocks abort: the concrete one because its rely is broken, and the abstract one because
the same change to `out` breaks its rely too. -/

/-- Concrete: clients leave the bytes alone and do not decrease `out`. -/
def rcMono : Set (CState × CState) := {x | x.2.hi = x.1.hi ∧ x.2.lo = x.1.lo ∧ x.1.out ≤ x.2.out}

/-- Abstract: clients do not decrease `out`. -/
def raMono : Set (AState × AState) := {x | x.1.out ≤ x.2.out}

theorem counter_implements_mono :
    Implements outC {s | s.hi = 0 ∧ s.lo = 0} (rgt rcMono gc qc : K CState)
      outA {s | s.n = 0} (rgt raMono ga qa) := by
  refine Implements.of_rgt outC outA R ?hR ?hinit le_rfl ?hr ?hgD ?hg ?hq
  case hR =>
    intro c a u h _
    exact h
  case hinit =>
    rintro ⟨hi, lo, out⟩ ⟨rfl, rfl⟩
    exact ⟨⟨0, out⟩, rfl, rfl, rfl⟩
  case hr =>
    -- The client's change to `out` is the same on both sides, which agree on `out`.
    rintro c a u - (hout : c.out = a.out) (h : a.out ≤ u)
    exact ⟨rfl, rfl, hout ▸ h⟩
  case hgD =>
    intro _ c' _ _
    exact ⟨⟨val c', c'.out⟩, rfl, rfl⟩
  case hg =>
    rintro c a c' a' (hca : val c = a.n) (hca' : val c' = a'.n) - - (h : val c ≤ val c')
    change a.n ≤ a'.n
    omega
  case hq =>
    rintro c a c' a' (hca : val c = a.n) (hca' : val c' = a'.n) - (ho : c'.out = a'.out)
      ⟨(h₁ : val c' = val c + 1), (h₂ : c'.out = val c')⟩
    change a'.n = a.n + 1 ∧ a'.out = a'.n
    exact ⟨by omega, by rw [← ho, h₂, hca']⟩

/-! ### Returning a value

A fetch-and-increment returns the count it read. The returned value is observable alongside
`out`, so the statement is `ImplementsC`, for each returned value. -/

/-- Concrete: add one to the count, returning the count before. -/
def qcRet (b : ℕ) : Set (CState × CState) := {x | val x.2 = val x.1 + 1 ∧ b = val x.1}

/-- Abstract: add one to the count, returning the count before. -/
def qaRet (b : ℕ) : Set (AState × AState) := {x | x.2.n = x.1.n + 1 ∧ b = x.1.n}

theorem fetch_inc_implements (ra : Set (AState × AState)) (mc : Comp (K CState) ℕ)
    (hmc : mc ≤ Comp.spec fun b => rgt rc gc (qcRet b)) :
    ImplementsC outC {s | s.hi = 0 ∧ s.lo = 0} mc
      outA {s | s.n = 0} (Comp.spec fun b => rgt ra ga (qaRet b)) := by
  refine ImplementsC.of_rgt R ?hR ?hinit hmc ?hr ?hgD ?hg ?hq
  case hR =>
    intro c a u h _
    exact h
  case hinit =>
    rintro ⟨hi, lo, out⟩ ⟨rfl, rfl⟩
    exact ⟨⟨0, out⟩, rfl, rfl, rfl⟩
  case hr =>
    intro c a u _ _ _
    exact ⟨rfl, rfl⟩
  case hgD =>
    intro _ c' _ _
    exact ⟨⟨val c', c'.out⟩, rfl, rfl⟩
  case hg =>
    rintro c a c' a' (hca : val c = a.n) (hca' : val c' = a'.n) - - (h : val c ≤ val c')
    change a.n ≤ a'.n
    omega
  case hq =>
    rintro b c a c' a' (hca : val c = a.n) (hca' : val c' = a'.n) - -
      ⟨(h₁ : val c' = val c + 1), (h₂ : b = val c)⟩
    change a'.n = a.n + 1 ∧ b = a.n
    omega

end DataReifCounterExample
