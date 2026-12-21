import RGAlgebra.FamilyTriple

/-!
# Programs of atomic updates and tests, step by step

Rely-guarantee proofs in the style of `HOL-Hoare_Parallel` and its extension `RG_Locks` (AFP):
a program is atomic updates of the state (`Comp.update`), atomic tests that branch or loop on it
(`Comp.check`, `Comp.spinUntil`, `Comp.loopUntil`), and finitely many threads in parallel
(`Comp.parN`); each atomic step is proved from an assertion before it to one after it, each kept
by the rely one step at a time, with an invariant everyone keeps.

The rely need not be reflexive or transitive. Each rule concludes a partial triple under the
reflexive and transitive closure of the rely (`relRTC`), which allows the same environment: an
assertion kept one step at a time is kept along any number of steps (`Stable.relRTC`). A
specification under the rely itself follows by `Comp.RGPTriple.mono_rg`.

## Main results

* `Comp.FTripleS.update`: an atomic update (`rg_basic_inv`), taking a step.
* `Comp.FTripleS.update_lift`: the same under a guarantee lifted to an invariant (`liftGuar`,
  `lift_guar`), and the tactic `rg_step` applying it.
* `Comp.FTripleS.check`, `Comp.RGPTriple.check`: an atomic test (the guard of `IF`), the rely
  keeping its outcome.
* `Comp.FTripleS.check_split`: an atomic test decided where it is read.
* `Comp.RGPTriple.loopUntil`: a loop testing before each iteration (`WHILE ¬ c DO body OD`); each
  iteration takes a step through its test, so it need not exit.
* `Comp.RGPTriple.spinUntil`: a spin loop (`rg_spinloop`).
* `Comp.RGPTriple.parN`: threads `0, …, n - 1` in parallel, each relying on doing nothing and on
  the others' guarantees (`rg_multi_parallel_subgoals`).

The showcase's CLH and MCS locks are proved with these rules.
-/

namespace RGAlgebra

open SeqAlgebra RelyGuaranteeAlgebra

namespace Comp

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]
variable {r g : Set (σ × σ)} {I : Set σ}

/-- An atomic update of the state. -/
noncomputable def update (f : σ → σ) : Comp C Unit := Comp.atomic fun s => ((), f s)

/-- An atomic test of the state, returning its outcome. -/
noncomputable def check (c : σ → Bool) : Comp C Bool := Comp.atomic fun s => (c s, s)

/-- `WHILE ¬ c DO body OD`: test `c`, and run `body` until it holds. -/
noncomputable def loopUntil (c : σ → Bool) (body : Comp C Unit) : Comp C Unit := do
  repeat
    if ← check c then break
    body

/-- Spin until `c` holds. -/
noncomputable def spinUntil (c : σ → Bool) : Comp C Unit := loopUntil c (pure ())

/-- Threads `0, …, n - 1` in parallel. -/
noncomputable def parN (m : ℕ → Comp C Unit) : ℕ → Comp C Unit
  | 0 => pure ()
  | n + 1 => do
    let _ ← Comp.par (m n) (parN m n)
    pure ()

/-- A step taken before, as a plain partial triple. -/
theorem RGPTriple.of_stepping {β : Type} {P : Set σ} {m : Comp C β} {Q : β → Set σ}
    {S : β → Bool} (h : FTripleS rgpFamily false r g P m S Q) : RGPTriple r g P m Q :=
  h.mono_flag fun _ => rfl

/-- Returning, as a partial triple (`SKIP`). -/
theorem RGPTriple.pure_unit {P Q : Set σ} (h : P ⊆ Q) :
    RGPTriple r g P (pure () : Comp C Unit) fun _ => Q :=
  FTriple.pure (F := rgpFamily) h

/-- An atomic update (`rg_basic_inv`): from `P`, which the rely keeps, it lands in `Q`, which the
rely keeps, keeping the invariant and the guarantee. It takes a step. -/
theorem FTripleS.update (hd : Set.diagonal σ ⊆ g) {P Q : Set σ} {f : σ → σ}
    (hP : Stable (P ∩ I) r) (hQ : Stable (Q ∩ I) r) (hinv : ∀ s ∈ P ∩ I, f s ∈ I)
    (hpost : ∀ s ∈ P ∩ I, f s ∈ Q) (hguar : ∀ s ∈ P ∩ I, (s, f s) ∈ g) :
    FTripleS rgpFamily false (relRTC r) g (P ∩ I) (Comp.update f : Comp C Unit) (fun _ => true)
      fun _ => Q ∩ I := by
  refine sTriple_iff_le_wp.mpr ((rgpFamily.test_le _ _ _).trans ((rgpFamily.mono id ?_).trans
    (rgpFamily.le_wp_atomic_guarded (s := true) hd fun _ => {x | x.2 ∈ Q ∩ I})))
  rintro ⟨a, b⟩ ⟨hab, hb⟩
  change b = a at hab
  subst hab
  refine ⟨fun _ y ⟨_, c, ⟨d, hd', hdc⟩, hcy⟩ => ?_, fun y hy => ?_⟩
  · obtain rfl : f d = c := (Prod.mk.inj hdc).2
    have hd'' := hP.relRTC hd' hb
    exact hQ.relRTC (x := (f d, y)) hcy ⟨hpost _ hd'', hinv _ hd''⟩
  · exact hguar _ (hP.relRTC hy hb)

/-- An atomic update, as a plain partial triple. -/
theorem RGPTriple.update (hd : Set.diagonal σ ⊆ g) {P Q : Set σ} {f : σ → σ}
    (hP : Stable (P ∩ I) r) (hQ : Stable (Q ∩ I) r) (hinv : ∀ s ∈ P ∩ I, f s ∈ I)
    (hpost : ∀ s ∈ P ∩ I, f s ∈ Q) (hguar : ∀ s ∈ P ∩ I, (s, f s) ∈ g) :
    RGPTriple (relRTC r) g (P ∩ I) (Comp.update f : Comp C Unit) fun _ => Q ∩ I :=
  RGPTriple.of_stepping (FTripleS.update hd hP hQ hinv hpost hguar)

/-- A guarantee between states of an invariant (`lift_guar`): stuttering, or a step of `g` from
and to the invariant. -/
def liftGuar (I : Set σ) (g : Set (σ × σ)) : Set (σ × σ) :=
  {p | p.2 = p.1 ∨ p.1 ∈ I ∧ p.2 ∈ I ∧ p ∈ g}

theorem diagonal_subset_liftGuar (I : Set σ) (g : Set (σ × σ)) :
    Set.diagonal σ ⊆ liftGuar I g :=
  fun _ h => Or.inl h.symm

/-- An atomic update under a guarantee lifted to an invariant (`method_basic_inv`): it keeps the
invariant, establishes `Q`, and its step is in `g`. -/
theorem FTripleS.update_lift {P Q : Set σ} {f : σ → σ} (hP : Stable (P ∩ I) r)
    (hQ : Stable (Q ∩ I) r) (hinv : ∀ s ∈ P ∩ I, f s ∈ I) (hpost : ∀ s ∈ P ∩ I, f s ∈ Q)
    (hguar : ∀ s ∈ P ∩ I, (s, f s) ∈ g) :
    FTripleS rgpFamily false (relRTC r) (liftGuar I g) (P ∩ I) (Comp.update f : Comp C Unit)
      (fun _ => true) fun _ => Q ∩ I :=
  FTripleS.update (diagonal_subset_liftGuar I g) hP hQ hinv hpost fun s hs =>
    Or.inr ⟨hs.2, hinv s hs, hguar s hs⟩

/-- The same, as a plain partial triple. -/
theorem RGPTriple.update_lift {P Q : Set σ} {f : σ → σ} (hP : Stable (P ∩ I) r)
    (hQ : Stable (Q ∩ I) r) (hinv : ∀ s ∈ P ∩ I, f s ∈ I) (hpost : ∀ s ∈ P ∩ I, f s ∈ Q)
    (hguar : ∀ s ∈ P ∩ I, (s, f s) ∈ g) :
    RGPTriple (relRTC r) (liftGuar I g) (P ∩ I) (Comp.update f : Comp C Unit) fun _ => Q ∩ I :=
  RGPTriple.of_stepping (FTripleS.update_lift hP hQ hinv hpost hguar)

/-- An atomic test (the guard of `IF` or `WHILE`): it reads `c`, and the rely keeps what was
read. It takes a step. -/
theorem FTripleS.check (hd : Set.diagonal σ ⊆ g) {P : Set σ} {c : σ → Bool}
    (hP : ∀ b, Stable (P ∩ {s | c s = b} ∩ I) r) :
    FTripleS rgpFamily false (relRTC r) g (P ∩ I) (Comp.check c : Comp C Bool) (fun _ => true)
      fun b => P ∩ {s | c s = b} ∩ I := by
  unfold Comp.check
  refine sTriple_iff_le_wp.mpr ((rgpFamily.test_le _ _ _).trans ((rgpFamily.mono id ?_).trans
    (rgpFamily.le_wp_atomic_guarded (s := true) hd fun b => {x | x.2 ∈ P ∩ {s | c s = b} ∩ I})))
  rintro ⟨a, b⟩ ⟨hab, hb⟩
  change b = a at hab
  subst hab
  refine ⟨fun v y ⟨_, e, ⟨d, hd', hde⟩, hey⟩ => ?_, fun y _ => hd rfl⟩
  obtain ⟨hv, hed⟩ := Prod.mk.inj hde
  change d = e at hed
  subst hed
  change c d = v at hv
  subst hv
  have hd₁ := (hP (c b)).relRTC (x := (b, d)) hd' ⟨⟨hb.1, rfl⟩, hb.2⟩
  exact (hP (c d)).relRTC (x := (d, y)) hey ⟨⟨hd₁.1.1, rfl⟩, hd₁.2⟩

/-- An atomic test, as a plain partial triple. -/
theorem RGPTriple.check (hd : Set.diagonal σ ⊆ g) {P : Set σ} {c : σ → Bool}
    (hP : ∀ b, Stable (P ∩ {s | c s = b} ∩ I) r) :
    RGPTriple (relRTC r) g (P ∩ I) (Comp.check c : Comp C Bool) fun b => P ∩ {s | c s = b} ∩ I :=
  RGPTriple.of_stepping (FTripleS.check hd hP)

/-- An atomic test decided where it is read: from `P`, which the rely keeps, it lands in `Q`,
which the rely keeps, where the test holds, and stays in `P` where it does not. It takes a
step. -/
theorem FTripleS.check_split (hd : Set.diagonal σ ⊆ g) {P Q : Set σ} {c : σ → Bool}
    (hP : Stable (P ∩ I) r) (hQ : Stable (Q ∩ I) r) (hpost : ∀ s ∈ P ∩ I, c s = true → s ∈ Q) :
    FTripleS rgpFamily false (relRTC r) g (P ∩ I) (Comp.check c : Comp C Bool) (fun _ => true)
      fun b => cond b (Q ∩ I) (P ∩ I) := by
  unfold Comp.check
  refine sTriple_iff_le_wp.mpr ((rgpFamily.test_le _ _ _).trans ((rgpFamily.mono id ?_).trans
    (rgpFamily.le_wp_atomic_guarded (s := true) hd fun b => {x | x.2 ∈ cond b (Q ∩ I) (P ∩ I)})))
  rintro ⟨a, b⟩ ⟨hab, hb⟩
  change b = a at hab
  subst hab
  refine ⟨fun v y ⟨_, e, ⟨d, hd', hde⟩, hey⟩ => ?_, fun y _ => hd rfl⟩
  obtain ⟨hv, hed⟩ := Prod.mk.inj hde
  change d = e at hed
  subst hed
  change c d = v at hv
  subst hv
  have hd₁ := hP.relRTC (x := (b, d)) hd' hb
  change y ∈ cond (c d) (Q ∩ I) (P ∩ I)
  cases hc : c d
  · exact hP.relRTC (x := (d, y)) hey hd₁
  · exact hQ.relRTC (x := (d, y)) hey ⟨hpost d hd₁ hc, hd₁.2⟩

/-- A loop testing before each iteration (`WHILE ¬ c DO body OD`): from `P`, which the rely
keeps, the body lands back in `P`; where the test holds, `P` gives `Q`, which the rely keeps. The
loop need not exit: each iteration takes a step through its test. -/
theorem RGPTriple.loopUntil (hd : Set.diagonal σ ⊆ g) {P Q : Set σ} {c : σ → Bool}
    {body : Comp C Unit} (hP : Stable (P ∩ I) r) (hQ : Stable (Q ∩ I) r)
    (hpost : ∀ s ∈ P ∩ I, c s = true → s ∈ Q)
    (hbody : RGPTriple (relRTC r) g (P ∩ I) body fun _ => P ∩ I) :
    RGPTriple (relRTC r) g (P ∩ I) (Comp.loopUntil c body : Comp C Unit) fun _ => Q ∩ I := by
  unfold Comp.loopUntil
  rw [RGPTriple.iff_fTriple]
  refine FTriple.bind (q₁ := fun _ => Q ∩ I) (FTriple.while_partial (C := C) _
    (I := fun _ => P ∩ I) (fun _ => ?_) ()) fun _ => FTriple.pure subset_rfl
  refine FTripleS.bind (FTripleS.check_split hd hP hQ hpost) fun b => ?_
  cases b
  · exact hbody.bind fun _ => FTriple.pure (F := rgpFamily) subset_rfl
  · exact FTriple.pure (F := rgpFamily) subset_rfl

/-- A spin loop (`rg_spinloop`): from `P`, which the rely keeps, it ends, if it ends, where the
condition read holds, which with `P` gives `Q`, which the rely keeps. -/
theorem RGPTriple.spinUntil (hd : Set.diagonal σ ⊆ g) {P Q : Set σ} {c : σ → Bool}
    (hP : Stable (P ∩ I) r) (hQ : Stable (Q ∩ I) r) (hpost : ∀ s ∈ P ∩ I, c s = true → s ∈ Q) :
    RGPTriple (relRTC r) g (P ∩ I) (Comp.spinUntil c : Comp C Unit) fun _ => Q ∩ I :=
  RGPTriple.loopUntil hd hP hQ hpost (RGPTriple.pure_unit subset_rfl)

/-- What threads `n, …, N - 1`, not yet composed, may do. -/
def parNRely (N : ℕ) (G : ℕ → Set (σ × σ)) (n : ℕ) : Set (σ × σ) :=
  Set.diagonal σ ∪ {x | ∃ k, n ≤ k ∧ k < N ∧ x ∈ G k}

/-- What threads `0, …, n - 1` do. -/
def parNGuar (G : ℕ → Set (σ × σ)) (n : ℕ) : Set (σ × σ) := {x | ∃ k < n, x ∈ G k}

/-- The rely-guarantee rule for finitely many threads (`rg_multi_parallel_subgoals`): threads
`0, …, n - 1`, each relying on doing nothing and on the others' guarantees, together rely on
threads `n, …, N - 1` and guarantee their own. -/
theorem RGPTriple.parN {N : ℕ} {m : ℕ → Comp C Unit} {R G : ℕ → Set (σ × σ)} {P Q : ℕ → Set σ}
    (hm : ∀ i < N, RGPTriple (R i) (G i) (P i) (m i) fun _ => Q i)
    (hd : ∀ i < N, Set.diagonal σ ⊆ R i) (hgr : ∀ j < N, ∀ k < N, j ≠ k → G j ⊆ R k) :
    ∀ n ≤ N, RGPTriple (parNRely N G n) (parNGuar G n) {s | ∀ j < n, s ∈ P j}
      (Comp.parN m n : Comp C Unit) fun _ => {s | ∀ j < n, s ∈ Q j}
  | 0, _ => RGPTriple.pure_unit fun _ _ j hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, hn => by
    have hnN : n < N := hn
    have h := RGPTriple.par (r := parNRely N G (n + 1)) (g := parNGuar G (n + 1))
      (hm n hnN) (RGPTriple.parN hm hd hgr n (Nat.le_of_lt hnN)) ?_ ?_ ?_
    · have hq : Q n ∩ {s | ∀ j < n, s ∈ Q j} ⊆ {s | ∀ j < n + 1, s ∈ Q j} :=
        fun _ ⟨h₁, h₂⟩ j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h₂ j) (· ▸ h₁)
      have hp : {s | ∀ j < n + 1, s ∈ P j} ⊆ P n ∩ {s | ∀ j < n, s ∈ P j} := fun _ hs =>
        ⟨hs n (Nat.lt_succ_self n), fun j hj => hs j (Nat.lt_succ_of_lt hj)⟩
      exact STriple.conseq hp (fun _ => le_rfl) (h.bind fun _ => RGPTriple.pure_unit hq)
    · rintro x ((hx | ⟨k, hk, hkN, hx⟩) | ⟨k, hk, hx⟩)
      · exact hd n hnN hx
      · exact hgr k hkN n hnN (by omega) hx
      · exact hgr k (by omega) n hnN (by omega) hx
    · rintro x ((hx | ⟨k, hk, hkN, hx⟩) | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨k, by omega, hkN, hx⟩
      · exact Or.inr ⟨n, le_rfl, hnN, hx⟩
    · rintro x (hx | ⟨k, hk, hx⟩)
      · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · exact ⟨k, by omega, hx⟩

end Comp

/-- `rg_step hP hQ [defs]`: an atomic update's triple under a lifted guarantee
(`Comp.FTripleS.update_lift`, or `Comp.RGPTriple.update_lift`), from the stability of its
assertions `hP` and `hQ`. It leaves the three obligations, that the update keeps the invariant,
establishes the postcondition and keeps to the guarantee, each with membership and `defs`
unfolded, and updates of functions evaluated. -/
syntax "rg_step " term:max ppSpace term:max (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| rg_step $hP $hQ) => `(tactic|
      first
        | refine Comp.FTripleS.update_lift $hP $hQ ?_ ?_ ?_
        | refine Comp.RGPTriple.update_lift $hP $hQ ?_ ?_ ?_)
  | `(tactic| rg_step $hP $hQ [$ts,*]) => do
    let base : Array (Lean.TSyntax `term) := #[← `(Set.mem_inter_iff), ← `(Set.mem_ofPred_eq),
      ← `(Function.update_apply)]
    let ls ← (base ++ ts.getElems).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    `(tactic| (rg_step $hP $hQ <;> simp (config := { failIfUnchanged := false }) only [$ls,*]))

end RGAlgebra
