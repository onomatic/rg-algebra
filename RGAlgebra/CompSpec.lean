import RGAlgebra.CompLoop
import RGAlgebra.CompPar

/-!
# Specifications of programs

A family of commands `Q : β → C` specifies a program returning `β` (`Comp.spec Q`): its runs
returning `b` are those of `Q b`, and its runs that never return are those of any `Q b` that
never finish. Specifications such as rely-guarantee ones stay commands, built in the algebra; a
family of them is a leaf of a program, which is how a specification with a postcondition on the
result is stated, and how refinement steps from a specification to code pass through programs
whose leaves are still specifications.

A program refines a specification when its runs returning each result are within that result's
command (`Comp.le_spec`), and running a specification runs any of its commands
(`Comp.run_spec`). One specification refines another when each command is within the other's
runs returning that result (`Comp.spec_le_spec`). The program constructors are computed on
specifications result by result: reading is the family of tests for each value
(`Comp.read_eq_spec`), returning `b` refines any family allowing `nil` at `b`
(`Comp.pure_le_spec`), returning a function of a result moves each command to its value
(`Comp.bind_pure_le_spec`), binding two
specifications refines the family of their sequential compositions (`Comp.spec_bind_spec_le`),
running two in parallel refines the family of their parallel compositions
(`Comp.par_spec_le`), and carrying a specification along a map of command algebras maps each
command (`Comp.map_spec`). So laws of the algebra, such as sequential and parallel introduction
for rely-guarantee specifications, apply to each result (`Comp.bind_le_spec`,
`Comp.par_le_spec`). A loop refines a specification family by `Comp.loop_le_of_wf` with
`S b := spec (Q b)`, one iteration proved by these rules.

A constant family is `within` its command (`Comp.spec_const`), and for unit results it is the
command run as a program (`Comp.spec_unit`).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra

namespace Comp

section Seq

variable {C : Type*} [SeqAlgebra C] {β γ : Type}

/-- The program specified by a family of commands: the runs returning `b` are those of `Q b`,
and the runs that never return are those of any `Q b` that never finish. -/
def spec (Q : β → C) : Comp C β where
  div := ⨆ b, Q b ⨾ ⊥
  ret b := Q b ⊔ ⨆ b', Q b' ⨾ ⊥
  div_seq_bot := by simp_rw [seq_iSup_left, SeqAlgebra.seq_assoc, magic_seq]
  ret_seq_bot b := by
    simp_rw [seq_sup_left, seq_iSup_left, SeqAlgebra.seq_assoc, magic_seq]
    exact sup_eq_right.mpr (le_iSup (fun b' => Q b' ⨾ ⊥) b)

theorem spec_div (Q : β → C) : (spec Q).div = ⨆ b, Q b ⨾ ⊥ := rfl

theorem spec_ret (Q : β → C) (b : β) : (spec Q).ret b = Q b ⊔ ⨆ b', Q b' ⨾ ⊥ := rfl

theorem le_spec_ret (Q : β → C) (b : β) : Q b ≤ (spec Q).ret b := le_sup_left

@[gcongr] theorem spec_mono {Q Q' : β → C} (h : ∀ b, Q b ≤ Q' b) : spec Q ≤ spec Q' :=
  le_def.mpr ⟨iSup_mono fun b => seq_mono_left (h b) _, fun b =>
    sup_le_sup (h b) (iSup_mono fun b' => seq_mono_left (h b') _)⟩

/-- A program refines a specification when its runs returning each result are within that
result's command. -/
theorem le_spec [Nonempty β] {m : Comp C β} {Q : β → C} (h : ∀ b, m.ret b ≤ Q b) :
    m ≤ spec Q := by
  obtain ⟨b⟩ := ‹Nonempty β›
  refine le_def.mpr ⟨?_, fun b' => (h b').trans le_sup_left⟩
  rw [← m.ret_seq_bot b]
  exact le_iSup_of_le b (seq_mono_left (h b) _)

/-- Running a specification runs any of its commands. -/
theorem run_spec (Q : β → C) : (spec Q).run = ⨆ b, Q b := by
  rw [run_eq]
  refine le_antisymm (sup_le (iSup_mono fun b => seq_bot_le _) (iSup_le fun b =>
    sup_le (le_iSup Q b) (iSup_mono fun b' => seq_bot_le _))) ?_
  exact le_sup_of_le_right (iSup_mono fun b => le_sup_left)

theorem run_le_of_le_spec {m : Comp C β} {Q : β → C} (h : m ≤ spec Q) : m.run ≤ ⨆ b, Q b :=
  (run_spec Q).symm ▸ run_mono h

/-- A constant family runs its command and returns anything. -/
theorem spec_const [Nonempty β] (c : C) : spec (fun _ : β => c) = within c := by
  refine ext (iSup_const) fun b => ?_
  change c ⊔ ⨆ _ : β, c ⨾ ⊥ = c
  rw [iSup_const]
  exact sup_eq_left.mpr (seq_bot_le c)

/-- For unit results, a specification is its command run as a program. -/
theorem spec_unit (Q : Unit → C) : spec Q = cmd (Q ()) := by
  rw [show Q = fun _ => Q () from funext fun _ => rfl, spec_const]
  rfl

theorem cmd_le_spec {c : C} {Q : Unit → C} (h : c ≤ Q ()) : cmd c ≤ spec Q :=
  spec_unit Q ▸ cmd_mono h

/-- A specification refines another when each command is within the other's runs returning
that result. -/
theorem spec_le_spec {Q R : β → C} (h : ∀ b, Q b ≤ (spec R).ret b) : spec Q ≤ spec R := by
  have hd : (spec Q).div ≤ (spec R).div := iSup_le fun b =>
    (seq_mono_left (h b) _).trans_eq ((spec R).ret_seq_bot b)
  exact le_def.mpr ⟨hd, fun b => sup_le (h b) (hd.trans ((spec R).div_le_ret b))⟩

/-- Returning `b` refines a family allowing `nil` at `b`. -/
theorem pure_le_spec {Q : β → C} {b : β} (h : nil ≤ Q b) : (pure b : Comp C β) ≤ spec Q := by
  refine le_def.mpr ⟨bot_le, fun b' => ?_⟩
  rw [pure_ret]
  by_cases hb : b' = b
  · rw [hb, unit_self]
    exact h.trans le_sup_left
  · rw [unit_of_ne hb]
    exact bot_le

/-- Binding two specifications refines the family of their sequential compositions. -/
theorem spec_bind_spec_le [Nonempty γ] (P : β → C) (Q : β → γ → C) :
    (spec P >>= fun b => spec (Q b)) ≤ spec fun g => ⨆ b, P b ⨾ Q b g := by
  obtain ⟨g₀⟩ := ‹Nonempty γ›
  let R : γ → C := fun g => ⨆ b, P b ⨾ Q b g
  -- The non-returning runs of either part are non-returning runs of the composite.
  have hP : (spec P).div ≤ (spec R).div := iSup_le fun b =>
    calc P b ⨾ ⊥ ≤ P b ⨾ (Q b g₀ ⨾ ⊥) := seq_mono_right _ bot_le
      _ ≤ R g₀ ⨾ ⊥ := by
          rw [← SeqAlgebra.seq_assoc]
          exact seq_mono_left (le_iSup (fun b => P b ⨾ Q b g₀) b) _
      _ ≤ (spec R).div := le_iSup (fun g => R g ⨾ ⊥) g₀
  have hQ : ∀ b, P b ⨾ (spec (Q b)).div ≤ (spec R).div := fun b => by
    rw [spec_div, seq_iSup_right]
    refine iSup_mono fun g => ?_
    rw [← SeqAlgebra.seq_assoc]
    exact seq_mono_left (le_iSup (fun b => P b ⨾ Q b g) b) _
  have hret : ∀ b (x : C), (spec P).ret b ⨾ x = P b ⨾ x ⊔ (spec P).div := fun b x => by
    rw [spec_ret, seq_sup_left, ← spec_div, div_seq]
  refine le_def.mpr ⟨?_, fun g => ?_⟩
  · rw [bind_div]
    refine sup_le hP (iSup_le fun b => ?_)
    rw [hret]
    exact sup_le (hQ b) hP
  · rw [bind_ret]
    refine sup_le (hP.trans ((spec R).div_le_ret g)) (iSup_le fun b => ?_)
    rw [hret, spec_ret (Q b), seq_sup_right, ← spec_div]
    refine sup_le (sup_le ?_ ((hQ b).trans ((spec R).div_le_ret g)))
      (hP.trans ((spec R).div_le_ret g))
    exact (le_iSup (fun b => P b ⨾ Q b g) b).trans (le_spec_ret R g)

/-- A sequence refines a specification when its parts do and their commands compose into it,
result by result. -/
theorem bind_le_spec [Nonempty γ] {m : Comp C β} {k : β → Comp C γ} {P : β → C}
    {Q : β → γ → C} {R : γ → C} (hm : m ≤ spec P) (hk : ∀ b, k b ≤ spec (Q b))
    (h : ∀ b g, P b ⨾ Q b g ≤ R g) : m >>= k ≤ spec R :=
  (bind_mono hm hk).trans ((spec_bind_spec_le P Q).trans (spec_mono fun g => iSup_le (h · g)))

/-- Returning a function of the result refines a specification when each command is within
the specification at the value returned. -/
theorem bind_pure_le_spec {m : Comp C β} {f : β → γ} {P : β → C} {R : γ → C}
    (hm : m ≤ spec P) (h : ∀ b, P b ≤ R (f b)) : (m >>= fun b => pure (f b)) ≤ spec R := by
  have hPR : (spec P).div ≤ (spec R).div := iSup_le fun b =>
    (seq_mono_left (h b) _).trans (le_iSup (fun g => R g ⨾ ⊥) (f b))
  have hd : m.div ≤ (spec R).div := (le_def.mp hm).1.trans hPR
  have hr : ∀ b, m.ret b ≤ (spec R).ret (f b) := fun b => ((le_def.mp hm).2 b).trans
    (sup_le ((h b).trans (le_spec_ret R _)) (hPR.trans ((spec R).div_le_ret _)))
  refine le_def.mpr ⟨?_, fun g => ?_⟩
  · rw [bind_div]
    refine sup_le hd (iSup_le fun b => ?_)
    change m.ret b ⨾ ⊥ ≤ _
    rw [ret_seq_bot]
    exact hd
  · rw [bind_ret]
    refine sup_le (hd.trans ((spec R).div_le_ret g)) (iSup_le fun b => ?_)
    change m.ret b ⨾ unit (f b) g ≤ _
    by_cases hg : g = f b
    · rw [hg, unit_self, seq_nil]
      exact hr b
    · rw [unit_of_ne hg, ret_seq_bot]
      exact hd.trans ((spec R).div_le_ret g)

/-- Reading a value is the family of tests for each value. -/
theorem read_eq_spec {α : Type*} [SeqTests C (Set α)] (f : α → β) :
    (read f : Comp C β) = spec fun b => τ {s | f s = b} := by
  have hd : (⨆ b, τ {s | f s = b} ⨾ ⊥ : C) = ⊥ :=
    le_bot_iff.mp (iSup_le fun _ => test_seq_le _ _)
  refine ext hd.symm fun b => ?_
  change τ {s | f s = b} = τ {s | f s = b} ⊔ ⨆ b', τ {s | f s = b'} ⨾ ⊥
  rw [hd, sup_bot_eq]

/-- Carrying a specification along a map of command algebras maps each command. -/
theorem map_spec {D : Type*} [SeqAlgebra D] (h : SeqHom C D) (Q : β → C) :
    map h (spec Q) = spec fun b => h (Q b) := by
  refine ext ?_ fun b => ?_
  · change h (⨆ b, Q b ⨾ ⊥) = _
    simp_rw [h.map_iSup, h.map_seq, h.map_bot]
    rfl
  · change h (Q b ⊔ ⨆ b', Q b' ⨾ ⊥) = _
    simp_rw [h.map_sup, h.map_iSup, h.map_seq, h.map_bot]
    rfl

end Seq

section Par

variable {C : Type*} [RelyGuaranteeAlgebra C] {β₁ β₂ : Type}

/-- Running two specifications in parallel refines the family of their parallel compositions. -/
theorem par_spec_le [Nonempty β₁] [Nonempty β₂] (P : β₁ → C) (Q : β₂ → C) :
    par (spec P) (spec Q) ≤ spec fun b => P b.1 ∥ Q b.2 := by
  let R : β₁ × β₂ → C := fun b => P b.1 ∥ Q b.2
  have hd : (spec P).div ∥ (spec Q).div ≤ (spec R).div := by
    rw [spec_div, spec_div, iSup_par]
    refine iSup_le fun b₁ => ?_
    rw [par_iSup]
    exact iSup_le fun b₂ => (par_seq_bot (P b₁) (Q b₂)).symm.le.trans
      (le_iSup (fun b => R b ⨾ ⊥) (b₁, b₂))
  refine par_le hd fun b₁ b₂ => ?_
  rw [spec_ret P, spec_ret Q, ← spec_div, ← spec_div, sup_par, par_sup, par_sup]
  have hl : P b₁ ∥ (spec Q).div ≤ (spec R).ret (b₁, b₂) := by
    rw [par_eq_seq_bot_par (spec Q).div_seq_bot]
    exact (RGAlgebra.par_mono (le_iSup (fun b => P b ⨾ ⊥) b₁) le_rfl).trans
      (hd.trans ((spec R).div_le_ret _))
  have hr : (spec P).div ∥ Q b₂ ≤ (spec R).ret (b₁, b₂) := by
    rw [RelyGuaranteeAlgebra.par_comm, par_eq_seq_bot_par (spec P).div_seq_bot,
      RelyGuaranteeAlgebra.par_comm]
    exact (RGAlgebra.par_mono le_rfl (le_iSup (fun b => Q b ⨾ ⊥) b₂)).trans
      (hd.trans ((spec R).div_le_ret _))
  exact sup_le (sup_le (le_spec_ret R (b₁, b₂)) hl)
    (sup_le hr (hd.trans ((spec R).div_le_ret _)))

/-- Two programs in parallel refine a specification when each refines a specification and their
commands in parallel refine it, result by result: parallel introduction applies to each pair of
results. -/
theorem par_le_spec [Nonempty β₁] [Nonempty β₂] {m₁ : Comp C β₁} {m₂ : Comp C β₂} {P : β₁ → C}
    {Q : β₂ → C} {R : β₁ × β₂ → C} (h₁ : m₁ ≤ spec P) (h₂ : m₂ ≤ spec Q)
    (h : ∀ b₁ b₂, P b₁ ∥ Q b₂ ≤ R (b₁, b₂)) : par m₁ m₂ ≤ spec R :=
  (par_mono h₁ h₂).trans ((par_spec_le P Q).trans (spec_mono fun b => h b.1 b.2))

end Par

end Comp

end RGAlgebra
