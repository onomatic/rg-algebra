import RGAlgebra.Prog
import RGAlgebra.Hoare
import RGAlgebra.Bracket

/-!
# Programs as commands sorted by outcome

A program returning `β` is given by its behaviours sorted by how they end:

    Comp C β = (div : C) × (ret : β → C)

`ret b` is the runs that end by returning `b`, and `div` the runs that never return. This is
the continuation program `fun k => div ⊔ ⨆ b, ret b ⨾ k b` with the continuation factored out
(`Comp.toProg`); every program built from commands, tests, reads, choice and bind has that form.

Sequential composition does not annihilate on the right, `c ⨾ ⊥ ≠ ⊥` in general: `c ⨾ ⊥` is
the runs of `c` that never finish. So the runs that never return are recorded twice: in `div`,
and as the part of each `ret b` that never finishes. The fields `div_seq_bot` and
`ret_seq_bot` keep these in agreement, and make the representation faithful: a program is
determined by its continuation form (`Comp.toProg_injective`). The monad laws are then those of
the continuation monad (`Comp.instLawfulMonad`).

Unlike a continuation program, a program here takes no commands as input; it only produces
them. So any map of command algebras preserving `⨾`, `nil` and joins (`SeqHom`) carries
programs along it, componentwise, and commutes with bind (`Comp.map_bind`). Such a map is lax
for iteration, and commutes with it when it also preserves meets (`SeqHom.map_iter`). This is how a
program over one state is run over a larger one, or compared with another through a coupling.

Triples `⦃p⦄ m ⦃b, Q b⦄` (`Comp.Triple`) have a postcondition for each result. Runs that never
return satisfy every triple. A program runs within a command `c` exactly when it is below
`Comp.within c`, which runs `c` and returns anything (`Comp.le_within_iff`), and bounds on runs
compose through bind (`Comp.run_bind_le`).

Loops are in `RGAlgebra.CompLoop`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests Steps

section Lemmas

variable {C : Type*} [SeqAlgebra C]

theorem seq_bot_le (c : C) : c ⨾ ⊥ ≤ c :=
  (seq_mono_right c bot_le).trans_eq (seq_nil c)

/-- Sequential composition distributes over a join with at least one argument. -/
theorem seq_sup_iSup_right {ι : Sort*} (c a : C) (f : ι → C) :
    c ⨾ (a ⊔ ⨆ i, f i) = c ⨾ a ⊔ ⨆ i, c ⨾ f i := by
  rw [seq_sup_right]
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [iSup_of_empty, sup_bot_eq]
    exact sup_eq_left.mpr (seq_mono_right c bot_le)
  · rw [seq_iSup_right]

theorem sup_iSup_sup {ι : Sort*} (a : C) (f : ι → C) :
    a ⊔ ⨆ i, (a ⊔ f i) = a ⊔ ⨆ i, f i :=
  le_antisymm (sup_le le_sup_left (iSup_le fun i =>
      sup_le le_sup_left (le_sup_of_le_right (le_iSup f i))))
    (sup_le_sup_left (iSup_mono fun _ => le_sup_right) a)

theorem sup_sup_iSup_sup {ι : Sort*} (a p : C) (f : ι → C) :
    a ⊔ (p ⊔ ⨆ i, (a ⊔ f i)) = a ⊔ (p ⊔ ⨆ i, f i) := by
  rw [← sup_assoc, sup_comm a p, sup_assoc, sup_iSup_sup, ← sup_assoc, sup_comm p a, sup_assoc]

end Lemmas

/-- A map of command algebras: it preserves joins, `⨾` and `nil`. -/
structure SeqHom (C D : Type*) [SeqAlgebra C] [SeqAlgebra D] where
  /-- The underlying map. -/
  toFun : C → D
  map_sSup' (S : Set C) : toFun (sSup S) = ⨆ c ∈ S, toFun c
  map_seq' (a b : C) : toFun (a ⨾ b) = toFun a ⨾ toFun b
  map_nil' : toFun nil = nil

namespace SeqHom

variable {C D : Type*} [SeqAlgebra C] [SeqAlgebra D] (h : SeqHom C D)

instance : CoeFun (SeqHom C D) fun _ => C → D := ⟨SeqHom.toFun⟩

theorem map_seq (a b : C) : h (a ⨾ b) = h a ⨾ h b := h.map_seq' a b

theorem map_nil : h nil = nil := h.map_nil'

theorem map_iSup {ι : Sort*} (f : ι → C) : h (⨆ i, f i) = ⨆ i, h (f i) := by
  change h.toFun (sSup (Set.range f)) = _
  rw [h.map_sSup', iSup_range]

theorem map_bot : h ⊥ = ⊥ := by
  have := h.map_sSup' ∅
  rw [sSup_empty] at this
  simpa using this

theorem map_sup (a b : C) : h (a ⊔ b) = h a ⊔ h b := by
  have := h.map_sSup' {a, b}
  rw [sSup_pair, iSup_pair] at this
  exact this

@[gcongr] theorem map_mono {a b : C} (hab : a ≤ b) : h a ≤ h b := by
  rw [← sup_eq_right.mpr hab, h.map_sup]
  exact le_sup_left

/-- The lift of an iteration is an iteration of the lift. -/
theorem map_iter_le (c : C) : h (iter c) ≤ iter (h c) :=
  le_iter (by rw [← h.map_seq, ← h.map_nil, ← h.map_sup, ← iter_unfold])

/-- A map preserving meets commutes with iteration, infinite iteration included. The least `z`
whose lift is above `iter (h c)` is iterated by `c`. -/
theorem map_iter (hinf : ∀ S : Set C, h (sInf S) = ⨅ c ∈ S, h c) (c : C) :
    h (iter c) = iter (h c) := by
  refine le_antisymm (h.map_iter_le c) ?_
  have hx : iter (h c) ≤ h (sInf {z | iter (h c) ≤ h z}) := by
    rw [hinf]
    exact le_iInf₂ fun _ hz => hz
  have hpost : sInf {z | iter (h c) ≤ h z} ≤ nil ⊔ c ⨾ sInf {z | iter (h c) ≤ h z} := by
    refine sInf_le ?_
    change iter (h c) ≤ h (nil ⊔ c ⨾ sInf _)
    rw [h.map_sup, h.map_nil, h.map_seq]
    conv_lhs => rw [iter_unfold]
    exact sup_le_sup_left (seq_mono_right _ hx) _
  exact hx.trans (h.map_mono (le_iter hpost))

/-- The lift of finitely many iterations is finitely many iterations of the lift. -/
theorem map_fiter (c : C) : h (fiter c) = fiter (h c) := by
  have hpow (n : ℕ) : h (seqPow c n) = seqPow (h c) n := by
    induction n with
    | zero => exact h.map_nil
    | succ n ih => rw [seqPow_succ, h.map_seq, ih, seqPow_succ]
  rw [fiter_eq_iSup, fiter_eq_iSup, h.map_iSup]
  simp only [hpow]

end SeqHom

namespace SeqHom

variable {C D E : Type*} [SeqAlgebra C] [SeqAlgebra D] [SeqAlgebra E]

/-- Maps of command algebras compose: `k.comp h` is `h`, then `k`. -/
def comp (k : SeqHom D E) (h : SeqHom C D) : SeqHom C E where
  toFun := k ∘ h
  map_sSup' S := by
    change k (h (sSup S)) = ⨆ c ∈ S, k (h c)
    rw [h.map_sSup', ← iSup_subtype'', k.map_iSup]
    exact iSup_subtype'' S fun c => k (h c)
  map_seq' a b := by
    change k (h (a ⨾ b)) = k (h a) ⨾ k (h b)
    rw [h.map_seq, k.map_seq]
  map_nil' := by
    change k (h nil) = nil
    rw [h.map_nil, k.map_nil]

@[simp] theorem comp_apply (k : SeqHom D E) (h : SeqHom C D) (c : C) : k.comp h c = k (h c) :=
  rfl

end SeqHom

/-- Programs returning `β`: the runs that never return, and for each result the runs that end
by returning it. -/
structure Comp (C : Type*) [SeqAlgebra C] (β : Type) where
  /-- The runs that never return. -/
  div : C
  /-- The runs that end by returning each result. -/
  ret : β → C
  div_seq_bot : div ⨾ ⊥ = div
  ret_seq_bot (b : β) : ret b ⨾ ⊥ = div

namespace Comp

variable {C : Type*} [SeqAlgebra C] {β γ δ : Type}

theorem ext {m m' : Comp C β} (hd : m.div = m'.div) (hr : ∀ b, m.ret b = m'.ret b) :
    m = m' := by
  obtain ⟨d, r, _, _⟩ := m
  obtain ⟨d', r', _, _⟩ := m'
  obtain rfl : d = d' := hd
  obtain rfl : r = r' := funext hr
  rfl

/-- The runs that never return absorb what follows. -/
theorem div_seq (m : Comp C β) (c : C) : m.div ⨾ c = m.div := by
  calc m.div ⨾ c = (m.div ⨾ ⊥) ⨾ c := by rw [m.div_seq_bot]
    _ = m.div := by rw [SeqAlgebra.seq_assoc, magic_seq, m.div_seq_bot]

theorem div_le_ret (m : Comp C β) (b : β) : m.div ≤ m.ret b :=
  m.ret_seq_bot b ▸ seq_bot_le _

/-- The unit at `b`: `nil` at `b`, and magic elsewhere. -/
def unit (b : β) (b' : β) : C := ⨆ (_ : b' = b), nil

theorem unit_self (b : β) : (unit b b : C) = nil := iSup_pos rfl

theorem unit_of_ne {b b' : β} (h : b' ≠ b) : (unit b b' : C) = ⊥ := iSup_neg h

theorem iSup_ret_seq_unit (m : Comp C β) (b : β) : ⨆ b', m.ret b' ⨾ unit b b' = m.ret b := by
  refine le_antisymm (iSup_le fun b' => ?_) (le_iSup_of_le b (by rw [unit_self, seq_nil]))
  by_cases h : b' = b
  · rw [h, unit_self, seq_nil]
  · rw [unit_of_ne h, m.ret_seq_bot]
    exact m.div_le_ret b

/-! ### Continuation form -/

/-- The program as a continuation program. -/
def toProg (m : Comp C β) : Prog C β := fun k => m.div ⊔ ⨆ b, m.ret b ⨾ k b

theorem toProg_apply (m : Comp C β) (k : β → C) : m.toProg k = m.div ⊔ ⨆ b, m.ret b ⨾ k b :=
  rfl

theorem toProg_bot (m : Comp C β) : m.toProg (fun _ => ⊥) = m.div := by
  simp only [toProg_apply, ret_seq_bot]
  exact sup_eq_left.mpr iSup_const_le

theorem toProg_unit (m : Comp C β) (b : β) : m.toProg (unit b) = m.ret b := by
  rw [toProg_apply, iSup_ret_seq_unit]
  exact sup_eq_right.mpr (m.div_le_ret b)

/-- A program is determined by its continuation form. -/
theorem toProg_injective : Function.Injective (toProg : Comp C β → Prog C β) := by
  intro m m' h
  refine ext ?_ fun b => ?_
  · rw [← toProg_bot, h, toProg_bot]
  · rw [← toProg_unit, h, toProg_unit]

theorem toProg_mono {m m' : Comp C β} (hd : m.div ≤ m'.div) (hr : ∀ b, m.ret b ≤ m'.ret b)
    (k : β → C) : m.toProg k ≤ m'.toProg k :=
  sup_le_sup hd (iSup_mono fun b => seq_mono_left (hr b) _)

/-! ### Refinement -/

instance : PartialOrder (Comp C β) :=
  PartialOrder.lift (fun m => (m.div, m.ret)) fun _ _ h =>
    ext (congrArg Prod.fst h) fun b => congrFun (congrArg Prod.snd h) b

theorem le_def {m m' : Comp C β} : m ≤ m' ↔ m.div ≤ m'.div ∧ ∀ b, m.ret b ≤ m'.ret b :=
  Iff.rfl

/-- Refinement is refinement of the continuation forms. -/
theorem le_iff_toProg {m m' : Comp C β} : m ≤ m' ↔ ∀ k, m.toProg k ≤ m'.toProg k := by
  refine ⟨fun h => toProg_mono h.1 h.2, fun h => ⟨?_, fun b => ?_⟩⟩
  · change m.div ≤ m'.div
    rw [← toProg_bot m, ← toProg_bot m']
    exact h _
  · change m.ret b ≤ m'.ret b
    rw [← toProg_unit m, ← toProg_unit m']
    exact h _

/-! ### The monad -/

/-- Return `b` immediately. -/
protected def pure (b : β) : Comp C β where
  div := ⊥
  ret := unit b
  div_seq_bot := magic_seq _
  ret_seq_bot b' := by simp [unit, seq_iSup_left, SeqAlgebra.nil_seq]

/-- Run `m`, then `f` on its result. The runs that never return are those of `m`, and those of
`f b` after a run of `m` returning `b`. -/
protected def bind (m : Comp C β) (f : β → Comp C γ) : Comp C γ where
  div := m.div ⊔ ⨆ b, m.ret b ⨾ (f b).div
  ret g := m.div ⊔ ⨆ b, m.ret b ⨾ (f b).ret g
  div_seq_bot := by
    rw [seq_sup_left, m.div_seq_bot, seq_iSup_left]
    simp_rw [SeqAlgebra.seq_assoc, div_seq_bot]
  ret_seq_bot g := by
    rw [seq_sup_left, m.div_seq_bot, seq_iSup_left]
    simp_rw [SeqAlgebra.seq_assoc, ret_seq_bot]

instance : Monad (Comp C) where
  pure := Comp.pure
  bind := Comp.bind

theorem pure_div (b : β) : (pure b : Comp C β).div = ⊥ := rfl

theorem pure_ret (b b' : β) : (pure b : Comp C β).ret b' = unit b b' := rfl

theorem bind_div (m : Comp C β) (f : β → Comp C γ) :
    (m >>= f).div = m.div ⊔ ⨆ b, m.ret b ⨾ (f b).div := rfl

theorem bind_ret (m : Comp C β) (f : β → Comp C γ) (g : γ) :
    (m >>= f).ret g = m.div ⊔ ⨆ b, m.ret b ⨾ (f b).ret g := rfl

theorem toProg_pure (b : β) : (pure b : Comp C β).toProg = pure b := by
  funext k
  simp only [toProg_apply, pure_div, pure_ret, unit, seq_iSup_left, nil_seq, bot_sup_eq]
  exact iSup_iSup_eq_left

theorem toProg_bind (m : Comp C β) (f : β → Comp C γ) :
    (m >>= f).toProg = m.toProg >>= fun b => (f b).toProg := by
  funext k
  change (m >>= f).div ⊔ _ = m.div ⊔ ⨆ b, m.ret b ⨾ ((f b).div ⊔ ⨆ g, (f b).ret g ⨾ k g)
  simp only [bind_div, bind_ret, seq_sup_left, div_seq, seq_iSup_left, seq_sup_iSup_right,
    SeqAlgebra.seq_assoc]
  rw [sup_assoc, sup_sup_iSup_sup, iSup_sup_eq, iSup_comm]

instance instLawfulMonad : LawfulMonad (Comp C) := LawfulMonad.mk'
  (id_map := fun m => toProg_injective (by
    change (m >>= fun b => pure b).toProg = m.toProg
    simp only [toProg_bind, toProg_pure]
    rfl))
  (pure_bind := fun b f => toProg_injective (by
    rw [toProg_bind, toProg_pure]
    rfl))
  (bind_assoc := fun m f g => toProg_injective (by
    simp only [toProg_bind]
    rfl))

/-! ### Primitives -/

/-- Run a command. -/
def cmd (c : C) : Comp C Unit where
  div := c ⨾ ⊥
  ret _ := c
  div_seq_bot := by rw [SeqAlgebra.seq_assoc, magic_seq]
  ret_seq_bot _ := rfl

theorem toProg_cmd (c : C) : (cmd c).toProg = Prog.cmd c := by
  funext k
  change c ⨾ ⊥ ⊔ ⨆ u : Unit, c ⨾ k u = c ⨾ k ()
  rw [iSup_unique]
  exact sup_eq_right.mpr (seq_mono_right c bot_le)

/-- Run a test. -/
def test {P : Type*} [CompleteBooleanAlgebra P] [SeqTests C P] (p : P) : Comp C Unit :=
  cmd (τ p)

/-- Run an atomic step. -/
def step {α : Type*} [SeqTests C (Set α)] [Steps C α] (r : Set (α × α)) : Comp C Unit :=
  cmd (π r)

/-- Read a value from the current state: the runs returning `b` are those starting where the
value is `b`. -/
def read {α : Type*} [SeqTests C (Set α)] (f : α → β) : Comp C β where
  div := ⊥
  ret b := τ {s | f s = b}
  div_seq_bot := magic_seq _
  ret_seq_bot _ := le_bot_iff.mp (test_seq_le _ ⊥)

theorem toProg_read {α : Type*} [SeqTests C (Set α)] (f : α → β) :
    (read f : Comp C β).toProg = Prog.read f := by
  funext k
  exact bot_sup_eq _

/-- Nondeterministic choice. -/
def choice (m m' : Comp C β) : Comp C β where
  div := m.div ⊔ m'.div
  ret b := m.ret b ⊔ m'.ret b
  div_seq_bot := by rw [seq_sup_left, div_seq_bot, div_seq_bot]
  ret_seq_bot b := by rw [seq_sup_left, ret_seq_bot, ret_seq_bot]

/-- Nondeterministic choice over a family. -/
def nondet {ι : Type*} (f : ι → Comp C β) : Comp C β where
  div := ⨆ i, (f i).div
  ret b := ⨆ i, (f i).ret b
  div_seq_bot := by simp_rw [seq_iSup_left, div_seq_bot]
  ret_seq_bot b := by simp_rw [seq_iSup_left, ret_seq_bot]

/-- Run a complete program: the runs that end, whatever they return, and those that do not. -/
def run (m : Comp C β) : C := m.toProg fun _ => nil

theorem run_eq (m : Comp C β) : m.run = m.div ⊔ ⨆ b, m.ret b := by
  simp only [run, toProg_apply, seq_nil]

theorem run_unit (m : Comp C Unit) : m.run = m.ret () := by
  rw [run_eq, iSup_unique]
  exact sup_eq_right.mpr (m.div_le_ret ())

@[gcongr] theorem cmd_mono {a b : C} (h : a ≤ b) : cmd a ≤ cmd b :=
  ⟨seq_mono_left h _, fun _ => h⟩

@[gcongr] theorem run_mono {m m' : Comp C β} (h : m ≤ m') : m.run ≤ m'.run :=
  toProg_mono h.1 h.2 _

theorem cmd_run (c : C) : (cmd c).run = c := run_unit _

theorem run_pure (b : β) : (pure b : Comp C β).run = nil := by
  rw [run, toProg_pure]
  rfl

/-- Returning something other than `b` from `pure b` is magic. -/
theorem pure_ret_of_ne {b b' : β} (h : b' ≠ b) :
    (pure b : Comp C β).ret b' = (pure b : Comp C β).div :=
  unit_of_ne h

/-- After `m`, returning something other than `g` from `pure g` never returns: a loop body
continuing with one value returns no other. -/
theorem bind_pure_ret_of_ne (m : Comp C β) {g g' : γ} (h : g' ≠ g) :
    (m >>= fun _ => pure g).ret g' = (m >>= fun _ => pure g).div := by
  simp only [bind_ret, bind_div, pure_ret, pure_div, unit_of_ne h]

/-- A sequence whose continuations never return `g` never returns `g`. -/
theorem bind_ret_eq_div {m : Comp C β} {k : β → Comp C γ} {g : γ}
    (h : ∀ b, (k b).ret g = (k b).div) : (m >>= k).ret g = (m >>= k).div := by
  simp only [bind_ret, bind_div, h]

/-- Bounding the runs of a sequence: each part runs within `c`, and `c` absorbs itself. -/
theorem run_bind_le {c : C} (hc : c ⨾ c ≤ c) {m : Comp C β} {k : β → Comp C γ}
    (hm : m.run ≤ c) (hk : ∀ b, (k b).run ≤ c) : (m >>= k).run ≤ c := by
  have hret : ∀ b, m.ret b ≤ c := fun b => (le_iSup m.ret b).trans
    (le_sup_right.trans ((run_eq m).symm.le.trans hm))
  rw [run, toProg_bind]
  change m.div ⊔ ⨆ b, m.ret b ⨾ (k b).run ≤ c
  exact sup_le (le_sup_left.trans ((run_eq m).symm.le.trans hm))
    (iSup_le fun b => (seq_mono (hret b) (hk b)).trans hc)

/-- The program that runs `c` and returns anything: `m` is below it when its runs are within
`c` (`le_within_iff`). -/
def within (c : C) : Comp C β where
  div := c ⨾ ⊥
  ret _ := c
  div_seq_bot := by rw [SeqAlgebra.seq_assoc, magic_seq]
  ret_seq_bot _ := rfl

theorem le_within_iff {m : Comp C β} {c : C} : m ≤ within c ↔ m.run ≤ c := by
  rw [run_eq]
  constructor
  · intro h
    exact sup_le (h.1.trans (seq_bot_le c)) (iSup_le h.2)
  · intro h
    exact le_def.mpr ⟨m.div_seq_bot.symm.le.trans (seq_mono_left (le_sup_left.trans h) ⊥),
      fun b => (le_iSup m.ret b).trans (le_sup_right.trans h)⟩

/-! ### Carrying programs along maps of command algebras -/

variable {D : Type*} [SeqAlgebra D]

/-- Carry a program along a map of command algebras, componentwise. -/
def map (h : SeqHom C D) (m : Comp C β) : Comp D β where
  div := h m.div
  ret b := h (m.ret b)
  div_seq_bot := by rw [← h.map_bot, ← h.map_seq, m.div_seq_bot]
  ret_seq_bot b := by rw [← h.map_bot, ← h.map_seq, m.ret_seq_bot]

theorem map_pure (h : SeqHom C D) (b : β) : map h (pure b : Comp C β) = pure b :=
  ext h.map_bot fun b' => by
    change h (⨆ _ : b' = b, nil) = ⨆ _ : b' = b, nil
    rw [h.map_iSup, h.map_nil]

theorem map_bind (h : SeqHom C D) (m : Comp C β) (f : β → Comp C γ) :
    map h (m >>= f) = map h m >>= fun b => map h (f b) := by
  refine ext ?_ fun g => ?_
  · change h (m.div ⊔ ⨆ b, m.ret b ⨾ (f b).div) = h m.div ⊔ ⨆ b, h (m.ret b) ⨾ h (f b).div
    rw [h.map_sup, h.map_iSup]
    simp_rw [h.map_seq]
  · change h (m.div ⊔ ⨆ b, m.ret b ⨾ (f b).ret g) = h m.div ⊔ ⨆ b, h (m.ret b) ⨾ h ((f b).ret g)
    rw [h.map_sup, h.map_iSup]
    simp_rw [h.map_seq]

theorem map_cmd (h : SeqHom C D) (c : C) : map h (cmd c) = cmd (h c) :=
  ext (by change h (c ⨾ ⊥) = h c ⨾ ⊥; rw [h.map_seq, h.map_bot]) fun _ => rfl

/-! ### Triples -/

section Triple

variable {P : Type*} [CompleteBooleanAlgebra P] [SeqTests C P]

theorem test_seq_iSup_le {ι : Sort*} (p : P) (x : ι → C) {y : C} (h : ∀ i, τ p ⨾ x i ≤ y) :
    (τ p : C) ⨾ ⨆ i, x i ≤ y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iSup_of_empty]
    exact (test_seq_le p ⊥).trans bot_le
  · rw [seq_iSup_right]
    exact iSup_le h

/-- `{p} m {Q}`: a run of `m` from `p` that returns `b` ends in `Q b`. Runs that never return
satisfy every triple. -/
def Triple (p : P) (m : Comp C β) (Q : β → P) : Prop := ∀ b, HTriple p (m.ret b) (Q b)

theorem htriple_div (m : Comp C β) (p q : P) : HTriple p m.div q :=
  (test_seq_le p _).trans (m.div_seq _).symm.le

theorem Triple.conseq {p p' : P} {Q Q' : β → P} {m : Comp C β} (hp : p' ≤ p)
    (hQ : ∀ b, Q b ≤ Q' b) (h : Triple p m Q) : Triple p' m Q' :=
  fun b => (h b).conseq hp (hQ b)

theorem triple_pure (Q : β → P) (b : β) : Triple (Q b) (pure b : Comp C β) Q := by
  intro b'
  change HTriple (Q b) (unit b b') (Q b')
  by_cases h : b' = b
  · rw [h, unit_self]
    exact HTriple.nil _
  · rw [unit_of_ne h]
    exact HTriple.magic _ _

theorem Triple.bind {p : P} {Q : β → P} {R : γ → P} {m : Comp C β} {f : β → Comp C γ}
    (hm : Triple p m Q) (hf : ∀ b, Triple (Q b) (f b) R) : Triple p (m >>= f) R := by
  intro g
  rw [bind_ret]
  refine (htriple_div m p (R g)).sup ?_
  rw [← sSup_range]
  refine HTriple.choice ?_
  rintro _ ⟨b, rfl⟩
  exact (hm b).seq (hf b g)

theorem triple_cmd {p q : P} {c : C} (h : HTriple p c q) : Triple p (cmd c) fun _ => q :=
  fun _ => h

theorem Triple.choice {p : P} {Q : β → P} {m m' : Comp C β} (h : Triple p m Q)
    (h' : Triple p m' Q) : Triple p (choice m m') Q :=
  fun b => (h b).sup (h' b)

theorem triple_read {α : Type*} [SeqTests C (Set α)] (p : Set α) (f : α → β) :
    Triple p (read f : Comp C β) fun b => p ⊓ {s | f s = b} :=
  fun _ => HTriple.test p _

end Triple

end Comp

open Lean PrettyPrinter

/-- `⦃p⦄ m ⦃b, Q⦄`: a run of `m` from `p` that returns `b` ends in `Q` (`Comp.Triple`). -/
scoped syntax:lead "⦃" term "⦄ " term " ⦃" ident ", " term "⦄" : term

macro_rules | `(⦃$p⦄ $m ⦃$b, $q⦄) => `(Comp.Triple $p $m fun $b => $q)

@[scoped app_unexpander Comp.Triple] meta def unexpandCompTriple : Unexpander
  | `($_ $p $m fun $b:ident => $q) => `(⦃$p⦄ $m ⦃$b, $q⦄)
  | _ => throw ()

/-- A program's runs, `⟦m⟧` (`Comp.run`); the notation is declared with `tspec`'s. -/
@[scoped app_unexpander Comp.run] meta def unexpandRun : Unexpander
  | `($_ $m) => `(⟦$m⟧)
  | _ => throw ()

end RGAlgebra
