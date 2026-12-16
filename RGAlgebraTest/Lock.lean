import RGAlgebra.RGVCGen

/-!
# A spinlock: guarantees from where a step is taken

Two threads share a lock and two counters, and each, holding the lock, bumps both. The lock
keeps the counters equal whenever it is free. Each thread relies on the other keeping the
protocol (`LockRely`): nothing changes while it holds the lock, nobody takes the lock for it,
and the invariant stays. It guarantees the same to the other (`LockGuar`).

Its writes keep to that guarantee only while it holds the lock, and its release only where the
counters are equal: not from every state. `rg_vcgen` asks a step to keep to the guarantee from
the states where it can be taken, those the precondition allows after rely steps (Jones's
rule, `RGFamily.le_wp_pstep_guarded`), when it cannot show it from every state. The
specification is partial (`Comp.RGPTriple`): the lock may be held forever, and a thread then
spins forever, keeping to its guarantee.

The critical section can also be proved on its own, with no interference, and placed under the
lock by restricting its rely and guarantee to the states where the thread holds it
(`Comp.RGPTriple.restrict`); or called by that specification inside `rg_vcgen`, from the phase
where the thread holds the lock, which restricts them itself.
-/

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

namespace LockExample

/-- The two threads. -/
inductive Who
  | left
  | right
  deriving DecidableEq

/-- The other thread. -/
def Who.other : Who → Who
  | .left => .right
  | .right => .left

/-- The lock, free or held by a thread, and the counters it protects. -/
structure Shared where
  lock : Option Who
  x : ℕ
  y : ℕ

/-- The lock's invariant: when it is free, the counters are equal. -/
def Inv (s : Shared) : Prop := s.lock = none → s.x = s.y

/-- What thread `w` relies on: while it holds the lock nothing changes, nobody else takes the
lock for it, and the invariant is kept. -/
def LockRely (w : Who) : Set (Shared × Shared) :=
  {p | (p.1.lock = some w → p.2 = p.1) ∧ (p.1.lock ≠ some w → p.2.lock ≠ some w) ∧
    (Inv p.1 → Inv p.2)}

instance (w : Who) : SetRel.IsRefl (LockRely w) := ⟨fun _ => ⟨fun _ => rfl, id, id⟩⟩

instance (w : Who) : SetRel.IsTrans (LockRely w) :=
  ⟨fun _ _ _ ⟨e₁, l₁, i₁⟩ ⟨e₂, l₂, i₂⟩ => by
    dsimp only at *
    refine ⟨fun h => ?_, fun h => l₂ (l₁ h), fun h => i₂ (i₁ h)⟩
    obtain rfl := e₁ h
    exact e₂ h⟩

/-- What thread `w` guarantees: what the other relies on. -/
def LockGuar (w : Who) : Set (Shared × Shared) := LockRely w.other

instance (w : Who) : SetRel.IsRefl (LockGuar w) := inferInstanceAs (SetRel.IsRefl (LockRely _))

@[simp] theorem Who.other_ne (w : Who) : w.other ≠ w := by cases w <;> decide

@[simp] theorem Who.ne_other (w : Who) : w ≠ w.other := (Who.other_ne w).symm

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Shared)] [SyncSteps C Shared]

/-- Take the lock if it is free, in one atomic step (compare-and-swap); say whether it was. -/
noncomputable def tryLock (w : Who) : Comp C Bool :=
  Comp.atomic fun s => if s.lock = none then (true, { s with lock := some w }) else (false, s)

/-- Take the lock, bump both counters, and release it. -/
noncomputable def worker (w : Who) : Comp C Unit := do
  repeat
    if ← tryLock w then break
  let a ← Comp.read Shared.x
  Comp.atomic fun s => ((), { s with x := a + 1 })
  let b ← Comp.read Shared.y
  Comp.atomic fun s => ((), { s with y := b + 1 })
  Comp.atomic fun s => ((), { s with lock := none })

/-- From the invariant, not holding the lock, a thread ends in the same, if it ends. -/
theorem worker_spec (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | Inv s ∧ s.lock ≠ some w}
      (worker w : Comp C Unit) fun _ => {s | Inv s ∧ s.lock ≠ some w} := by
  unfold worker tryLock
  rg_vcgen [fun _ _ => rgp (LockRely w) (LockGuar w)
    {p | Inv p.1 ∧ p.1.lock ≠ some w → p.2.lock = some w ∧ p.2.x = p.2.y}]
  all_goals
    simp only [LockRely, LockGuar, Inv, Set.mem_ofPred_eq, SetRel.mem_comp, Prod.mk.injEq] at *
    grind [Who.other_ne]

/-- Both threads, from the lock free and the counters equal: if both end, the lock is free and
the counters equal. Each relies on the other's guarantee. -/
theorem both_spec :
    Comp.RGPTriple (Set.diagonal Shared) Set.univ {s | s.lock = none ∧ s.x = s.y}
      (Comp.par (worker .left) (worker .right) : Comp C (Unit × Unit))
      fun _ => {s | s.lock = none ∧ s.x = s.y} := by
  have h := Comp.RGPTriple.par (worker_spec (C := C) .left) (worker_spec .right)
    (Set.union_subset (diagonal_subset _) subset_rfl)
    (Set.union_subset (diagonal_subset _) subset_rfl) (Set.subset_univ _)
  refine Comp.STriple.conseq ?_ (fun _ => rgp_mono ?_) h
  · rintro ⟨_ | _, x, y⟩ ⟨hl, hx⟩ <;> simp_all [Inv]
  · rintro ⟨_, ⟨l, x, y⟩⟩ ⟨⟨hi, hl⟩, -, hr⟩
    change l = none → x = y at hi
    change l ≠ some .left at hl
    change l ≠ some .right at hr
    obtain _ | _ | _ := l <;> simp_all

/-! ### The critical section on its own

Holding the lock, the other thread does nothing. So the critical section can be proved with no
interference, as if alone, keeping the lock as it is, and then holds under the protocol: its
runs stay where the thread holds the lock, and from there the protocol's rely is no
interference and its guarantee allows changing the counters (`Comp.RGPTriple.restrict`). -/

/-- Bump both counters. -/
noncomputable def bumpBoth : Comp C Unit := do
  let a ← Comp.read Shared.x
  Comp.atomic fun s => ((), { s with x := a + 1 })
  let b ← Comp.read Shared.y
  Comp.atomic fun s => ((), { s with y := b + 1 })

/-- Steps that leave the lock as it is. -/
def KeepLock : Set (Shared × Shared) := {p | p.2.lock = p.1.lock}

instance : SetRel.IsRefl KeepLock := ⟨fun _ => rfl⟩

/-- Alone, the critical section keeps the counters equal and the lock held. -/
theorem bumpBoth_alone (w : Who) :
    Comp.RGTriple (Set.diagonal Shared) KeepLock {s | s.lock = some w ∧ s.x = s.y}
      (bumpBoth : Comp C Unit) fun _ => {s | s.lock = some w ∧ s.x = s.y} := by
  unfold bumpBoth
  rg_vcgen with rg_auto [KeepLock]

/-- Under the protocol, the same. -/
theorem bumpBoth_locked (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | s.lock = some w ∧ s.x = s.y}
      (bumpBoth : Comp C Unit) fun _ => {s | s.lock = some w ∧ s.x = s.y} := by
  refine (Comp.RGPTriple.of_rgTriple (bumpBoth_alone w)).restrict (S := {s | s.lock = some w})
    (fun _ h => h.1) ?_ ?_ ?_
  · rintro ⟨s, t⟩ (h | (h : t.lock = s.lock)) (hs : s.lock = some w)
    · exact (show s = t from h) ▸ hs
    · exact h.trans hs
  · rintro ⟨s, t⟩ ⟨e, -, -⟩ (hs : s.lock = some w)
    exact (e hs).symm
  · rintro ⟨s, t⟩ (h : t.lock = s.lock) (hs : s.lock = some w)
    simp [LockGuar, LockRely, Inv, h, hs]

/-! ### The critical section by its specification, inside `rg_vcgen`

Called by a specification with no interference, the critical section's rely and guarantee fit
the protocol only where the thread holds the lock. From that phase, a set they keep given as a
hypothesis (`Stable`), `rg_vcgen` asks the lock held before the call, the rely and guarantee to
fit on steps from there, and knows the lock still held after it
(`RGFamily.le_wp_spec_rgt_rgp_phase`): the restriction rule, applied by the tactic. -/

/-- The critical section, relationally: it bumps both counters and keeps the lock, with no
interference. -/
@[rg_spec] theorem bumpBoth_le :
    (bumpBoth : Comp C Unit) ≤ Comp.spec fun _ => rgt (Set.diagonal Shared) KeepLock
      {p | p.2.lock = p.1.lock ∧ p.2.x = p.1.x + 1 ∧ p.2.y = p.1.y + 1} := by
  unfold bumpBoth
  rg_vcgen with rg_auto [KeepLock]

/-- The thread holds the lock. -/
def Held (w : Who) : Set Shared := {s | s.lock = some w}

/-- Changing nothing but the counters keeps the lock held. -/
theorem held_stable (w : Who) : Stable (Held w) (Set.diagonal Shared ∪ KeepLock) := by
  rintro ⟨s, t⟩ (h | h) (hs : s.lock = some w)
  · exact (show s = t from h) ▸ hs
  · exact (show t.lock = s.lock from h).trans hs

/-- A thread calling the critical section. -/
noncomputable def workerCall (w : Who) : Comp C Unit := do
  repeat
    if ← tryLock w then break
  bumpBoth
  Comp.atomic fun s => ((), { s with lock := none })

/-- The thread in one `rg_vcgen` call, the critical section by its specification from where the
thread holds the lock. -/
theorem workerCall_spec (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | Inv s ∧ s.lock ≠ some w}
      (workerCall w : Comp C Unit) fun _ => {s | Inv s ∧ s.lock ≠ some w} := by
  have := held_stable w
  unfold workerCall tryLock
  rg_vcgen [fun _ _ => rgp (LockRely w) (LockGuar w)
    {p | Inv p.1 ∧ p.1.lock ≠ some w → p.2.lock = some w ∧ p.2.x = p.2.y}]
  all_goals
    simp only [LockRely, LockGuar, Inv, Held, KeepLock, Set.mem_ofPred_eq, SetRel.mem_comp,
      Prod.mk.injEq] at *
    grind [Who.other_ne]

end LockExample
