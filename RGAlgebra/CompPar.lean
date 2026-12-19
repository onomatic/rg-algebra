import RGAlgebra.Comp

/-!
# Parallel composition of programs

Two programs run in parallel return both their results (`Comp.par`, written `m₁ ∥ m₂` with
`Comp` open): the runs returning `(b₁, b₂)` are those of the first returning `b₁` beside those
of the second returning `b₂`.

A parallel composition finishes exactly when both sides do (`par_seq_bot`): beside a thread
that never finishes, abort after the composition is abort after that thread, since abort beside
anything is abort. So the runs of the pair that never return are those of the two sides that
never return, in parallel, and a side that never returns absorbs the other's returns
(`Comp.div_par_ret`). Running the pair is running both (`Comp.run_par`).

Parallel composition of programs is commutative and associative up to rearranging the results
(`Comp.par_comm`, `Comp.par_assoc`), with `skip` as unit (`Comp.skip_par`). Joining two threads
and then running two more in parallel refines running the two sequences in parallel
(`Comp.par_bind_le`), from the exchange law. A pair refines a specification when the sides do,
result by result (`Comp.par_le`), so rules for parallel commands, such as parallel
introduction, apply to each pair of results.
-/

namespace RGAlgebra

open SeqAlgebra RelyGuaranteeAlgebra

variable {C : Type*} [RelyGuaranteeAlgebra C]

theorem sup_par (a b c : C) : (a ⊔ b) ∥ c = a ∥ c ⊔ b ∥ c := by
  rw [par_comm, par_sup, par_comm c, par_comm c]

/-- Beside a thread that never finishes, only the runs of the other side that never finish
matter. -/
theorem par_eq_seq_bot_par {c d : C} (hd : d ⨾ ⊥ = d) : c ∥ d = (c ⨾ ⊥) ∥ d := by
  rw [← par_seq_bot_left, par_comm, par_seq_bot_of_seq_bot hd, par_comm]

namespace Comp

variable {β β₁ β₂ β₃ γ γ₁ γ₂ : Type}

/-! ### Rearranging results -/

theorem map_equiv_div (e : β ≃ γ) (m : Comp C β) : (e <$> m).div = m.div := by
  change m.div ⊔ ⨆ b, m.ret b ⨾ ⊥ = m.div
  simp only [ret_seq_bot]
  exact sup_eq_left.mpr iSup_const_le

theorem map_equiv_ret (e : β ≃ γ) (m : Comp C β) (g : γ) : (e <$> m).ret g = m.ret (e.symm g) := by
  change m.div ⊔ ⨆ b, m.ret b ⨾ unit (e b) g = _
  refine le_antisymm (sup_le (m.div_le_ret _) (iSup_le fun b => ?_))
    (le_sup_of_le_right (le_iSup_of_le (e.symm g) (by rw [e.apply_symm_apply, unit_self,
      seq_nil])))
  by_cases h : e b = g
  · rw [h, unit_self, seq_nil, ← h, e.symm_apply_apply]
  · rw [unit_of_ne (Ne.symm h), ret_seq_bot]
    exact m.div_le_ret _

/-! ### Parallel composition -/

/-- Run two programs in parallel and return both results. -/
def par (m₁ : Comp C β₁) (m₂ : Comp C β₂) : Comp C (β₁ × β₂) where
  div := m₁.div ∥ m₂.div
  ret b := m₁.div ∥ m₂.div ⊔ m₁.ret b.1 ∥ m₂.ret b.2
  div_seq_bot := by rw [par_seq_bot, div_seq_bot, div_seq_bot]
  ret_seq_bot b := by
    rw [seq_sup_left, par_seq_bot, par_seq_bot, div_seq_bot, div_seq_bot, ret_seq_bot,
      ret_seq_bot, sup_idem]

theorem par_div (m₁ : Comp C β₁) (m₂ : Comp C β₂) : (par m₁ m₂).div = m₁.div ∥ m₂.div := rfl

theorem par_ret (m₁ : Comp C β₁) (m₂ : Comp C β₂) (b : β₁ × β₂) :
    (par m₁ m₂).ret b = m₁.div ∥ m₂.div ⊔ m₁.ret b.1 ∥ m₂.ret b.2 := rfl

/-- A side that never returns absorbs the other's returns. -/
theorem div_par_ret (m₁ : Comp C β₁) (m₂ : Comp C β₂) (b : β₂) :
    m₁.div ∥ m₂.ret b = m₁.div ∥ m₂.div := by
  rw [par_comm, par_eq_seq_bot_par m₁.div_seq_bot, ret_seq_bot, par_comm]

theorem ret_par_div (m₁ : Comp C β₁) (m₂ : Comp C β₂) (b : β₁) :
    m₁.ret b ∥ m₂.div = m₁.div ∥ m₂.div := by
  rw [par_eq_seq_bot_par m₂.div_seq_bot, ret_seq_bot]

@[gcongr]
theorem par_mono {m₁ m₁' : Comp C β₁} {m₂ m₂' : Comp C β₂} (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    par m₁ m₂ ≤ par m₁' m₂' :=
  ⟨RGAlgebra.par_mono h₁.1 h₂.1, fun b =>
    sup_le_sup (RGAlgebra.par_mono h₁.1 h₂.1) (RGAlgebra.par_mono (h₁.2 b.1) (h₂.2 b.2))⟩

/-- A pair refines a specification when the sides do, result by result. -/
theorem par_le {m₁ : Comp C β₁} {m₂ : Comp C β₂} {S : Comp C (β₁ × β₂)}
    (hd : m₁.div ∥ m₂.div ≤ S.div) (hr : ∀ b₁ b₂, m₁.ret b₁ ∥ m₂.ret b₂ ≤ S.ret (b₁, b₂)) :
    par m₁ m₂ ≤ S :=
  ⟨hd, fun b => sup_le (hd.trans (S.div_le_ret b)) (hr b.1 b.2)⟩

/-- Running the pair is running both. -/
theorem run_par (m₁ : Comp C β₁) (m₂ : Comp C β₂) : (par m₁ m₂).run = m₁.run ∥ m₂.run := by
  have hR : ∀ {β : Type} (m : Comp C β), (⨆ b, m.ret b) ⨾ ⊥ ≤ m.div := fun m => by
    rw [seq_iSup_left]
    simp only [ret_seq_bot]
    exact iSup_const_le
  rw [run_eq, run_eq, run_eq]
  have hD : m₁.div ∥ m₂.div ≤ (par m₁ m₂).div ⊔ ⨆ b, (par m₁ m₂).ret b := le_sup_left
  refine le_antisymm (sup_le (RGAlgebra.par_mono le_sup_left le_sup_left) (iSup_le fun b =>
    sup_le (RGAlgebra.par_mono le_sup_left le_sup_left) (RGAlgebra.par_mono
      (le_sup_of_le_right (le_iSup _ b.1)) (le_sup_of_le_right (le_iSup _ b.2))))) ?_
  have hsplit : (m₁.div ⊔ ⨆ b, m₁.ret b) ∥ (m₂.div ⊔ ⨆ b, m₂.ret b) =
      (m₁.div ∥ m₂.div ⊔ m₁.div ∥ ⨆ b, m₂.ret b) ⊔
        ((⨆ b, m₁.ret b) ∥ m₂.div ⊔ (⨆ b, m₁.ret b) ∥ ⨆ b, m₂.ret b) := by
    rw [sup_par, par_sup, par_sup]
  rw [hsplit]
  refine sup_le (sup_le hD ?_) (sup_le ?_ ?_)
  · rw [par_comm, par_eq_seq_bot_par m₁.div_seq_bot, par_comm]
    exact hD.trans' (RGAlgebra.par_mono le_rfl (hR m₂))
  · rw [par_eq_seq_bot_par m₂.div_seq_bot]
    exact hD.trans' (RGAlgebra.par_mono (hR m₁) le_rfl)
  · rcases isEmpty_or_nonempty β₂ with h₂ | h₂
    · rw [iSup_of_empty (fun b => m₂.ret b), par_eq_seq_bot_par (magic_seq ⊥)]
      exact hD.trans' (RGAlgebra.par_mono (hR m₁) bot_le)
    rcases isEmpty_or_nonempty β₁ with h₁ | h₁
    · rw [iSup_of_empty (fun b => m₁.ret b), par_comm, par_eq_seq_bot_par (magic_seq ⊥),
        par_comm]
      exact hD.trans' (RGAlgebra.par_mono bot_le (hR m₂))
    rw [iSup, par_comm, par_sSup _ (Set.range_nonempty _), iSup_range]
    refine iSup_le fun b₁ => ?_
    rw [iSup, par_comm, par_sSup _ (Set.range_nonempty _), iSup_range]
    exact iSup_le fun b₂ => le_sup_of_le_right (le_iSup_of_le (b₁, b₂) le_sup_right)

/-! ### Laws -/

/-- Parallel composition is commutative, up to swapping the results. -/
theorem par_comm (m₁ : Comp C β₁) (m₂ : Comp C β₂) :
    par m₂ m₁ = Equiv.prodComm β₁ β₂ <$> par m₁ m₂ := by
  refine ext ?_ fun b => ?_
  · rw [map_equiv_div]
    exact RelyGuaranteeAlgebra.par_comm _ _
  · rw [map_equiv_ret]
    change m₂.div ∥ m₁.div ⊔ m₂.ret b.1 ∥ m₁.ret b.2 = m₁.div ∥ m₂.div ⊔ m₁.ret b.2 ∥ m₂.ret b.1
    rw [RelyGuaranteeAlgebra.par_comm m₂.div, RelyGuaranteeAlgebra.par_comm (m₂.ret _)]

/-- Parallel composition is associative, up to reassociating the results. -/
theorem par_assoc (m₁ : Comp C β₁) (m₂ : Comp C β₂) (m₃ : Comp C β₃) :
    par (par m₁ m₂) m₃ = (Equiv.prodAssoc β₁ β₂ β₃).symm <$> par m₁ (par m₂ m₃) := by
  refine ext ?_ fun b => ?_
  · rw [map_equiv_div]
    exact RelyGuaranteeAlgebra.par_assoc _ _ _
  · rw [map_equiv_ret]
    change (par m₁ m₂).div ∥ m₃.div ⊔ (m₁.div ∥ m₂.div ⊔ m₁.ret b.1.1 ∥ m₂.ret b.1.2) ∥ m₃.ret b.2 =
      m₁.div ∥ (par m₂ m₃).div ⊔ m₁.ret b.1.1 ∥ (m₂.div ∥ m₃.div ⊔ m₂.ret b.1.2 ∥ m₃.ret b.2)
    rw [sup_par, par_sup, ← par_div m₁ m₂, ← par_div m₂ m₃, div_par_ret, ret_par_div, ← sup_assoc,
      ← sup_assoc, sup_idem, sup_idem, par_div, par_div, RelyGuaranteeAlgebra.par_assoc,
      RelyGuaranteeAlgebra.par_assoc]

/-- `skip` beside a program changes nothing. -/
theorem skip_par (m : Comp C β) : par (cmd skip) m = (Equiv.punitProd β).symm <$> m := by
  have hd : (skip ⨾ ⊥ : C) ∥ m.div = m.div := by
    rw [← par_seq_bot_left, RelyGuaranteeAlgebra.skip_par, div_seq_bot]
  refine ext ?_ fun b => ?_
  · rw [map_equiv_div]
    exact hd
  · rw [map_equiv_ret]
    change (skip ⨾ ⊥ : C) ∥ m.div ⊔ skip ∥ m.ret b.2 = m.ret b.2
    rw [hd, RelyGuaranteeAlgebra.skip_par]
    exact sup_eq_right.mpr (m.div_le_ret _)

/-- Joining two threads and then running two more in parallel refines running the two
sequences in parallel. -/
theorem par_bind_le (m₁ : Comp C β₁) (m₂ : Comp C β₂) (f₁ : β₁ → Comp C γ₁)
    (f₂ : β₂ → Comp C γ₂) :
    (par m₁ m₂ >>= fun b => par (f₁ b.1) (f₂ b.2)) ≤ par (m₁ >>= f₁) (m₂ >>= f₂) := by
  have hD : m₁.div ∥ m₂.div ≤ (m₁ >>= f₁).div ∥ (m₂ >>= f₂).div :=
    RGAlgebra.par_mono le_sup_left le_sup_left
  have hx : ∀ b : β₁ × β₂, (m₁.ret b.1 ∥ m₂.ret b.2) ⨾ ((f₁ b.1).div ∥ (f₂ b.2).div) ≤
      (m₁ >>= f₁).div ∥ (m₂ >>= f₂).div := fun b =>
    (seq_par_exchange _ _ _ _).trans (RGAlgebra.par_mono
      (le_sup_of_le_right (le_iSup_of_le b.1 le_rfl))
      (le_sup_of_le_right (le_iSup_of_le b.2 le_rfl)))
  have hstep : ∀ (b : β₁ × β₂) (x : C), (par m₁ m₂).ret b ⨾ x =
      m₁.div ∥ m₂.div ⊔ (m₁.ret b.1 ∥ m₂.ret b.2) ⨾ x := fun b x => by
    rw [par_ret, seq_sup_left, ← par_div, div_seq, par_div]
  refine ⟨?_, fun g => ?_⟩
  · change m₁.div ∥ m₂.div ⊔ ⨆ b, (par m₁ m₂).ret b ⨾ ((f₁ b.1).div ∥ (f₂ b.2).div) ≤ _
    exact sup_le hD (iSup_le fun b => by rw [hstep]; exact sup_le hD (hx b))
  · change m₁.div ∥ m₂.div ⊔ ⨆ b, (par m₁ m₂).ret b ⨾ ((f₁ b.1).div ∥ (f₂ b.2).div ⊔
      (f₁ b.1).ret g.1 ∥ (f₂ b.2).ret g.2) ≤
      (m₁ >>= f₁).div ∥ (m₂ >>= f₂).div ⊔ (m₁ >>= f₁).ret g.1 ∥ (m₂ >>= f₂).ret g.2
    refine sup_le (le_sup_of_le_left hD) (iSup_le fun b => ?_)
    rw [hstep, seq_sup_right]
    refine sup_le (le_sup_of_le_left hD) (sup_le (le_sup_of_le_left (hx b)) ?_)
    exact le_sup_of_le_right ((seq_par_exchange _ _ _ _).trans (RGAlgebra.par_mono
      (le_sup_of_le_right (le_iSup_of_le b.1 le_rfl))
      (le_sup_of_le_right (le_iSup_of_le b.2 le_rfl))))

/-- `m₁ ∥ m₂`, with `Comp` open: `par`. Scoped to `Comp`, so that `∥` on commands elsewhere is
not overloaded. -/
scoped infixl:72 " ∥ " => par

end Comp

end RGAlgebra
