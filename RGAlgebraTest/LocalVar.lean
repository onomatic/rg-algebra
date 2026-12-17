import Obs.LibRuns
import RGAlgebra.LocalRefine

/-!
# Local variables over runs

A state of three cells, each a variable: the observable `z` (cell 0), an abstract
representation `x` (cell 1) and a concrete one `y` (cell 2). Commands over runs of it have
liberation with the junction law (`Obs.Cmd.instLiberation`), so the local variable laws and the
hiding theorem apply to them as stated in the algebra. A doubled counter implements a counter
with every obligation discharged (`doubled_le`).
-/

namespace LocalVarTest

open RGAlgebra RGAlgebra.RelyGuaranteeAlgebra Obs

/-- Three cells of natural numbers. -/
abbrev St := Fin 3 → ℕ

/-- The lens onto one cell. -/
def cell (i : Fin 3) : LawfulLens St ℕ where
  get s := s i
  set s v := Function.update s i v
  get_set s v := Function.update_self i v s
  set_get s := Function.update_eq_self i s
  set_set s a b := Function.update_idem a b s

instance : Vars St (Fin 3) where
  Val _ := ℕ
  lens := cell
  set_comm {i j} h s a b := by
    change Function.update (Function.update s j b) i a =
      Function.update (Function.update s i a) j b
    exact (Function.update_comm h a b s).symm

/-- The abstract representation. -/
abbrev xa : Fin 3 := 1

/-- The concrete representation. -/
abbrev yc : Fin 3 := 2

/-- Commands over runs of the three cells. -/
abbrev K := Cmd (Flagged.fails (Runs St Agent))

/-- Liberating a cell in the demand that it is unchanged gives `chaos`. -/
example : Liberation.lib (C := K) xa (demand (idv xa)) = chaos := lib_demand_idv xa

/-- A local block around a body already free of the cell is the body under the guarantee. -/
example (c : K) : localV K yc (Liberation.lib yc c) = Liberation.lib yc c ⋒ guar (idv yc) :=
  localV_lib yc c

/-- Liberation of the cell is the convolution over its havoc span. -/
example (c : K) : Liberation.lib xa c =
    Cmd.push (havocSet Runs Agent (cell 1)) (Cmd.pull (havocSt Runs Agent) c) :=
  Cmd.lib_eq_havoc xa c

/-- The hiding theorem applies to the concrete cell `y` refining the abstract cell `x`. -/
example {I ic ia : Set St} {mc ma : K} {gD : Set (St × St)}
    (hI : ∀ s ∈ I, ∀ t, (s, t) ∈ idv xa → (s, t) ∈ idv yc → t ∈ I)
    (hinit : ic ⊆ libS xa (I ∩ ic ∩ ia))
    (hshape : τ ic ⨾ (mc ⋒ demand (idv yc)) ≤ iter (atom gD (idv yc)))
    (hgDf : libR xa gD = gD)
    (hgD : ∀ s ∈ I, ∀ t', (s, t') ∈ gD → ∃ t ∈ I, (t', t) ∈ vary xa)
    (hint : coupledV xa yc I (I ∩ ic ∩ ia) gD ⋒
        Liberation.lib xa (τ ic ⨾ (mc ⋒ demand (idv yc))) ≤ τ ia ⨾ (ma ⋒ demand (idv xa)))
    (hfree : Liberation.Free yc (hideV K xa ia ma)) :
    hideV K yc ic mc ≤ hideV K xa ia ma :=
  hideV_le_of_coupling (by decide) hI hinit hshape hgDf hgD hint hfree

/-! ### A doubled counter, discharged

The abstract representation is a counter `x`; the concrete one keeps it doubled in `y`. One
operation increments the counter and publishes it in the observable cell `z`: abstractly one
step adding one to `x` and copying it to `z`, concretely one step adding two to `y` and copying
half of it to `z`. Both rely on the environment leaving their representation and `z` alone.
Every obligation of the rely-guarantee rule (`hideV_le_of_rgt`) is discharged here, so any
concrete program meeting its specification refines the abstract specification's block
(`doubled_le`). -/

/-- The observable cell. -/
abbrev z : Fin 3 := 0

theorem vary_eq {i : Fin 3} {s t : St} (h : (s, t) ∈ vary i) (j : Fin 3) (hj : j ≠ i) :
    t j = s j :=
  get_of_vary (Ne.symm hj) h

/-- A relation that looks only at cells other than `i` ignores `i`. -/
theorem libR_of_eq {i : Fin 3} {r : Set (St × St)}
    (hr : ∀ s s' t t', (∀ j, j ≠ i → s' j = s j) → (∀ j, j ≠ i → t' j = t j) → (s, t) ∈ r →
      (s', t') ∈ r) :
    libR i r = r := by
  refine Set.Subset.antisymm ?_ (subset_libR i r)
  rintro ⟨s, t⟩ ⟨a, b, hsa, hab, hbt⟩
  exact hr a s b t (fun j hj => (vary_eq hsa j hj).symm) (fun j hj => vary_eq hbt j hj) hab

/-- Concrete: add two to `y`, and publish half of it. -/
def incC : Set (St × St) := {e | e.2 yc = e.1 yc + 2 ∧ e.2 z = e.2 yc / 2}

/-- Abstract: add one to `x`, and publish it. -/
def incA : Set (St × St) := {e | e.2 xa = e.1 xa + 1 ∧ e.2 z = e.2 xa}

/-- The coupling: `y` is `x` doubled. -/
def doubled : Set St := {s | s yc = 2 * s xa}

/-- Choosing `x` to be half of `y`. -/
theorem halve_vary (s : St) : (s, Function.update s xa (s yc / 2)) ∈ vary xa := by
  change Function.update s xa (Function.update s xa (s yc / 2) xa) = _
  simp

theorem halve_doubled {s : St} (h : s yc % 2 = 0) :
    Function.update s xa (s yc / 2) ∈ doubled := by
  change Function.update s xa (s yc / 2) yc = 2 * Function.update s xa (s yc / 2) xa
  simp only [Function.update_self, Function.update_of_ne (show yc ≠ xa by decide)]
  omega

/-- **The doubled counter implements the counter**, for any concrete program meeting its
specification. -/
theorem doubled_le {mc : K} (hmc : mc ≤ rgt (idv yc ∩ idv z) incC incC) :
    hideV K yc {s | s yc % 2 = 0} mc ≤ hideV K xa Set.univ (rgt (idv xa ∩ idv z) incA incA) := by
  have hfreeC : ∀ {r : Set (St × St)}, (∀ s s' t t', s' yc = s yc → s' z = s z → t' yc = t yc →
      t' z = t z → (s, t) ∈ r → (s', t') ∈ r) → libR xa r = r := fun h =>
    libR_of_eq fun s s' t t' hs ht => h s s' t t' (hs _ (by decide)) (hs _ (by decide))
      (ht _ (by decide)) (ht _ (by decide))
  have hfreeA : ∀ {r : Set (St × St)}, (∀ s s' t t', s' xa = s xa → s' z = s z → t' xa = t xa →
      t' z = t z → (s, t) ∈ r → (s', t') ∈ r) → libR yc r = r := fun h =>
    libR_of_eq fun s s' t t' hs ht => h s s' t t' (hs _ (by decide)) (hs _ (by decide))
      (ht _ (by decide)) (ht _ (by decide))
  have hinc : libR xa incC = incC := hfreeC fun s s' t t' hsy _ hty htz ⟨h₁, h₂⟩ => by
    change t' yc = s' yc + 2 ∧ t' z = t' yc / 2
    rw [hsy, hty, htz]
    exact ⟨h₁, h₂⟩
  have hincA : libR yc incA = incA := hfreeA fun s s' t t' hsx _ htx htz ⟨h₁, h₂⟩ => by
    change t' xa = s' xa + 1 ∧ t' z = t' xa
    rw [hsx, htx, htz]
    exact ⟨h₁, h₂⟩
  refine hideV_le_of_rgt (I := doubled) (by decide) ?_ ?_ hmc
    (libR_inter (libR_idv_of_ne (by decide)) (libR_idv_of_ne (by decide))) hinc hinc ?_ ?_ ?_
    (libS_univ yc) (libR_inter (libR_idv_of_ne (by decide)) (libR_idv_of_ne (by decide)))
    hincA hincA
  -- The coupling ignores steps that leave both representations alone.
  · intro s hs t (hx : t xa = s xa) (hy : t yc = s yc)
    change t yc = 2 * t xa
    rw [hx, hy]
    exact hs
  -- Each concrete start is coupled by halving `y`.
  · intro s (hs : s yc % 2 = 0)
    refine ⟨_, ⟨⟨halve_doubled hs, ?_⟩, trivial⟩, halve_vary s⟩
    change Function.update s xa (s yc / 2) yc % 2 = 0
    rw [Function.update_of_ne (show yc ≠ xa by decide)]
    exact hs
  -- The concrete rely allows what the abstract rely does.
  · intro s _ t _ hy hra
    exact ⟨hy, hra.2⟩
  -- Each concrete increment is an abstract one, choosing `x` to be half of the new `y`.
  · rintro s (hs : s yc = 2 * s xa) t' ⟨h₁, h₂⟩
    dsimp only at h₁ h₂
    refine ⟨_, halve_doubled (by omega), halve_vary t', ?_, ?_⟩
    · change Function.update t' xa (t' yc / 2) xa = s xa + 1
      rw [Function.update_self]
      omega
    · change Function.update t' xa (t' yc / 2) z = Function.update t' xa (t' yc / 2) xa
      rw [Function.update_self, Function.update_of_ne (show z ≠ xa by decide)]
      exact h₂
  -- Coupled at both ends, adding two to `y` is adding one to `x`.
  · rintro s t (hs : s yc = 2 * s xa) - - (ht : t yc = 2 * t xa) ⟨h₁, h₂⟩ -
    dsimp only at h₁ h₂
    refine ⟨?_, ?_⟩
    · change t xa = s xa + 1
      omega
    · change t z = t xa
      omega

end LocalVarTest
