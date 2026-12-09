import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Rely-guarantee algebras

A rely-guarantee algebra is a completely distributive lattice of commands with three
operators:

* sequential composition `c ⨾ d`, with unit `nil` (the class `SeqAlgebra`, which is all that
  Hoare triples need);
* parallel composition `c ∥ d`, with unit `skip`;
* weak conjunction `c ⋒ d`, with unit `chaos`,

related by exchange (interchange) laws. Tests are in `RGAlgebra.Tests`. The axioms follow the
rely-guarantee algebra of Hayes, Meinicke and colleagues.

## Orientation

We order commands by sets of behaviours, so that `c ≤ d` means `c` refines `d`:

| here               | meaning                          | Hayes et al.          |
|--------------------|----------------------------------|-----------------------|
| `c ≤ d`            | `c` refines `d`                  | `d ⊑ c`, i.e. `d ≥ c` |
| `c ⊔ d`, `⨆ i, cᵢ` | nondeterministic choice          | `c ⊓ d`, `⨅ i, cᵢ`    |
| `⊤ = abort`        | anything, including failure      | `⊥`                   |
| `⊥ = magic`        | no behaviours (infeasible)       | `⊤`                   |

This is the dual of the usual presentation, chosen so that composition distributes over
suprema, matching the quantales of `SepAlg`: sequential composition makes a weak quantale
(left-distributive over all suprema, right-distributive over nonempty ones).

Mathlib's `CompletelyDistribLattice` provides complete distributivity directly.

Precedence: `⨾` binds tightest, then `⋒`, then `∥`; all bind tighter than `⊓` and `⊔`.
-/

namespace RGAlgebra

/-- A sequential algebra: a completely distributive lattice of commands with sequential
composition, distributing over choice. -/
class SeqAlgebra (C : Type*) extends CompletelyDistribLattice C where
  /-- Sequential composition. -/
  seq : C → C → C
  /-- Unit of sequential composition: terminate immediately. -/
  nil : C
  seq_assoc (a b c : C) : seq (seq a b) c = seq a (seq b c)
  nil_seq (c : C) : seq nil c = c
  seq_nil (c : C) : seq c nil = c
  sSup_seq (S : Set C) (d : C) : seq (sSup S) d = ⨆ c ∈ S, seq c d
  seq_sSup (c : C) {S : Set C} : S.Nonempty → seq c (sSup S) = ⨆ d ∈ S, seq c d

/-- A rely-guarantee algebra: a sequential algebra in which abort is a left annihilator, with
parallel composition, weak conjunction and the exchange laws. -/
class RelyGuaranteeAlgebra (C : Type*) extends SeqAlgebra C where
  /-- Parallel composition. -/
  par : C → C → C
  /-- Weak conjunction. -/
  conj : C → C → C
  /-- Unit of parallel composition: terminate, allowing environment steps. -/
  skip : C
  /-- Unit of weak conjunction: anything except abort. -/
  chaos : C
  abort_seq (c : C) : seq ⊤ c = ⊤
  /-- Parallel composition is abort-strict: abort beside anything, even magic, aborts. -/
  abort_par (c : C) : par ⊤ c = ⊤
  -- parallel composition: a commutative monoid, distributing over nonempty choice
  par_assoc (a b c : C) : par (par a b) c = par a (par b c)
  par_comm (a b : C) : par a b = par b a
  skip_par (c : C) : par skip c = c
  par_sSup (c : C) {S : Set C} : S.Nonempty → par c (sSup S) = ⨆ d ∈ S, par c d
  -- weak conjunction: a commutative idempotent monoid, distributing over nonempty choice,
  -- and aborting if either side aborts
  conj_assoc (a b c : C) : conj (conj a b) c = conj a (conj b c)
  conj_comm (a b : C) : conj a b = conj b a
  conj_idem (c : C) : conj c c = c
  chaos_conj (c : C) : conj chaos c = c
  conj_sSup (c : C) {S : Set C} : S.Nonempty → conj c (sSup S) = ⨆ d ∈ S, conj c d
  conj_abort (c : C) : conj c ⊤ = ⊤
  -- exchange laws
  seq_par_exchange (c₀ c₁ d₀ d₁ : C) :
    seq (par c₀ d₀) (par c₁ d₁) ≤ par (seq c₀ c₁) (seq d₀ d₁)
  seq_conj_exchange (c₀ c₁ d₀ d₁ : C) :
    seq (conj c₀ d₀) (conj c₁ d₁) ≤ conj (seq c₀ c₁) (seq d₀ d₁)
  par_conj_exchange (c₀ c₁ d₀ d₁ : C) :
    par (conj c₀ d₀) (conj c₁ d₁) ≤ conj (par c₀ c₁) (par d₀ d₁)

/-- Abort is a left annihilator of sequential composition: nothing that follows an abort can
recover it. Rely-guarantee algebras have it (`RelyGuaranteeAlgebra.abort_seq`); the relational
model does not (`⊤ ⨾ ⊥ = ⊥` there). Iteration needs it to absorb what follows an infinite
iteration. -/
class AbortSeq (C : Type*) [SeqAlgebra C] : Prop where
  top_seq (c : C) : SeqAlgebra.seq ⊤ c = ⊤

instance (priority := 100) RelyGuaranteeAlgebra.toAbortSeq (C : Type*)
    [RelyGuaranteeAlgebra C] : AbortSeq C :=
  ⟨RelyGuaranteeAlgebra.abort_seq⟩

open SeqAlgebra RelyGuaranteeAlgebra

@[inherit_doc] scoped infixl:76 " ⨾ " => SeqAlgebra.seq
@[inherit_doc] scoped infixl:74 " ⋒ " => RelyGuaranteeAlgebra.conj
@[inherit_doc] scoped infixl:72 " ∥ " => RelyGuaranteeAlgebra.par

section Seq

variable {C : Type*} [SeqAlgebra C] {a b c d : C}

/-- Abort: every behaviour, including failure. -/
abbrev abort : C := ⊤

/-- Magic: no behaviours. -/
abbrev magic : C := ⊥

/-! ### Sequential composition -/

theorem seq_sup_left (a b c : C) : (a ⊔ b) ⨾ c = a ⨾ c ⊔ b ⨾ c := by
  rw [← sSup_pair, sSup_seq, iSup_pair]

theorem seq_sup_right (a b c : C) : a ⨾ (b ⊔ c) = a ⨾ b ⊔ a ⨾ c := by
  rw [← sSup_pair, seq_sSup a (Set.insert_nonempty _ _), iSup_pair]

theorem seq_iSup_left {ι : Sort*} (f : ι → C) (d : C) : (⨆ i, f i) ⨾ d = ⨆ i, f i ⨾ d := by
  rw [iSup, sSup_seq, iSup_range]

theorem seq_iSup_right {ι : Sort*} [Nonempty ι] (c : C) (f : ι → C) :
    c ⨾ (⨆ i, f i) = ⨆ i, c ⨾ f i := by
  rw [iSup, seq_sSup c (Set.range_nonempty f), iSup_range]

@[simp] theorem magic_seq (c : C) : (⊥ : C) ⨾ c = ⊥ := by
  rw [← sSup_empty, sSup_seq]
  simp

@[gcongr] theorem seq_mono_left (h : a ≤ b) (c : C) : a ⨾ c ≤ b ⨾ c := by
  rw [← sup_of_le_right h, seq_sup_left]
  exact le_sup_left

@[gcongr] theorem seq_mono_right (c : C) (h : a ≤ b) : c ⨾ a ≤ c ⨾ b := by
  rw [← sup_of_le_right h, seq_sup_right]
  exact le_sup_left

@[gcongr] theorem seq_mono (h₁ : a ≤ b) (h₂ : c ≤ d) : a ⨾ c ≤ b ⨾ d :=
  (seq_mono_left h₁ c).trans (seq_mono_right b h₂)

/-! ### Runs that never finish -/

section AbortSeq

variable [AbortSeq C]

/-- A command that ignores an abort after it ignores whatever follows it: it never finishes. -/
theorem seq_bot_eq_self_of_seq_top_le (h : c ⨾ ⊤ ≤ c) : c ⨾ ⊥ = c := by
  have hc : c ⨾ ⊤ = c := le_antisymm h ((seq_nil c).symm.le.trans (seq_mono_right c le_top))
  rw [← hc, SeqAlgebra.seq_assoc, AbortSeq.top_seq]

/-- Keeping the runs that never finish preserves meets. Each `c ⨾ ⊥` ignores what follows it,
so their meet ignores a following abort, and so, as abort ignores magic, never finishes. -/
theorem sInf_seq_bot (S : Set C) : sInf S ⨾ ⊥ = ⨅ c ∈ S, c ⨾ ⊥ := by
  refine le_antisymm (le_iInf₂ fun c hc => seq_mono_left (sInf_le hc) _) ?_
  have htop : (⨅ c ∈ S, c ⨾ ⊥) ⨾ ⊤ ≤ ⨅ c ∈ S, c ⨾ ⊥ := le_iInf₂ fun c hc =>
    calc (⨅ c ∈ S, c ⨾ ⊥) ⨾ ⊤ ≤ (c ⨾ ⊥) ⨾ ⊤ := seq_mono_left (iInf₂_le c hc) _
      _ = c ⨾ ⊥ := by rw [SeqAlgebra.seq_assoc, magic_seq]
  have hle : (⨅ c ∈ S, c ⨾ ⊥) ≤ sInf S := le_sInf fun c hc =>
    (iInf₂_le c hc).trans ((seq_mono_right c bot_le).trans (seq_nil c).le)
  calc (⨅ c ∈ S, c ⨾ ⊥) = (⨅ c ∈ S, c ⨾ ⊥) ⨾ ⊥ := (seq_bot_eq_self_of_seq_top_le htop).symm
    _ ≤ sInf S ⨾ ⊥ := seq_mono_left hle _

theorem iInf_seq_bot {ι : Sort*} (f : ι → C) : (⨅ i, f i) ⨾ ⊥ = ⨅ i, f i ⨾ ⊥ := by
  rw [iInf, sInf_seq_bot, iInf_range]

theorem inf_seq_bot (a b : C) : (a ⊓ b) ⨾ ⊥ = a ⨾ ⊥ ⊓ b ⨾ ⊥ := by
  rw [← sInf_pair, sInf_seq_bot, iInf_pair]

end AbortSeq

end Seq

variable {C : Type*} [RelyGuaranteeAlgebra C] {a b c d c₀ c₁ d₀ d₁ : C}

/-! ### Parallel composition -/

@[simp] theorem par_skip (c : C) : c ∥ skip = c := by rw [par_comm, skip_par]

theorem par_sup (a b c : C) : a ∥ (b ⊔ c) = a ∥ b ⊔ a ∥ c := by
  rw [← sSup_pair, par_sSup a (Set.insert_nonempty _ _), iSup_pair]

theorem par_iSup {ι : Sort*} [Nonempty ι] (a : C) (f : ι → C) :
    a ∥ (⨆ i, f i) = ⨆ i, a ∥ f i := by
  rw [iSup, par_sSup a (Set.range_nonempty f), iSup_range]

theorem iSup_par {ι : Sort*} [Nonempty ι] (f : ι → C) (a : C) :
    (⨆ i, f i) ∥ a = ⨆ i, f i ∥ a := by
  rw [par_comm, par_iSup]
  simp only [par_comm a]

@[gcongr] theorem par_mono_right (c : C) (h : a ≤ b) : c ∥ a ≤ c ∥ b := by
  rw [← sup_of_le_right h, par_sup]
  exact le_sup_left

@[gcongr] theorem par_mono (h₁ : a ≤ b) (h₂ : c ≤ d) : a ∥ c ≤ b ∥ d := by
  calc a ∥ c ≤ a ∥ d := par_mono_right a h₂
    _ = d ∥ a := par_comm _ _
    _ ≤ d ∥ b := par_mono_right d h₁
    _ = b ∥ d := par_comm _ _

/-! ### Weak conjunction -/

@[simp] theorem conj_chaos (c : C) : c ⋒ chaos = c := by rw [conj_comm, chaos_conj]

@[simp] theorem abort_conj (c : C) : (⊤ : C) ⋒ c = ⊤ := by rw [conj_comm, conj_abort]

theorem conj_sup (a b c : C) : a ⋒ (b ⊔ c) = a ⋒ b ⊔ a ⋒ c := by
  rw [← sSup_pair, conj_sSup a (Set.insert_nonempty _ _), iSup_pair]

@[gcongr] theorem conj_mono_right (c : C) (h : a ≤ b) : c ⋒ a ≤ c ⋒ b := by
  rw [← sup_of_le_right h, conj_sup]
  exact le_sup_left

@[gcongr] theorem conj_mono (h₁ : a ≤ b) (h₂ : c ≤ d) : a ⋒ c ≤ b ⋒ d := by
  calc a ⋒ c ≤ a ⋒ d := conj_mono_right a h₂
    _ = d ⋒ a := conj_comm _ _
    _ ≤ d ⋒ b := conj_mono_right d h₁
    _ = b ⋒ d := conj_comm _ _

/-- Weak conjunction is idempotent, so it is above anything below both sides. -/
theorem le_conj (ha : c ≤ a) (hb : c ≤ b) : c ≤ a ⋒ b :=
  (conj_idem c).symm.le.trans (conj_mono ha hb)

/-! ### Rearranging

Weak conjunction and parallel composition are associative and commutative with units, and weak
conjunction is idempotent, so `ac_rfl` rearranges them. -/

instance : Std.Associative (conj : C → C → C) := ⟨conj_assoc⟩

instance : Std.Commutative (conj : C → C → C) := ⟨conj_comm⟩

instance : Std.IdempotentOp (conj : C → C → C) := ⟨conj_idem⟩

instance : Std.Associative (par : C → C → C) := ⟨par_assoc⟩

instance : Std.Commutative (par : C → C → C) := ⟨par_comm⟩

/-- `chaos` is the unit of weak conjunction. -/
instance : Std.LawfulIdentity (conj : C → C → C) chaos where
  left_id := chaos_conj
  right_id := conj_chaos

/-- `skip` is the unit of parallel composition. -/
instance : Std.LawfulIdentity (par : C → C → C) skip where
  left_id := skip_par
  right_id := par_skip

example (a b c : C) : a ⋒ (b ⋒ a) ⋒ c = c ⋒ b ⋒ a := by ac_rfl

/-! ### Consequences of the exchange laws -/

/-- Sequential composition refines parallel composition, up to `skip`. -/
theorem seq_le_par (c d : C) : (c ∥ skip) ⨾ (skip ∥ d) ≤ (c ⨾ skip) ∥ (skip ⨾ d) :=
  seq_par_exchange c skip skip d

/-- Weak conjunction distributes over sequential composition, laxly. -/
theorem conj_seq_le (c₀ c₁ d₀ d₁ : C) :
    (c₀ ⋒ d₀) ⨾ (c₁ ⋒ d₁) ≤ (c₀ ⨾ c₁) ⋒ (d₀ ⨾ d₁) :=
  seq_conj_exchange c₀ c₁ d₀ d₁

/-- Conjoining a constraint to both sides of a parallel composition. -/
theorem par_conj_le (c d g : C) : (c ⋒ g) ∥ (d ⋒ g) ≤ (c ∥ d) ⋒ (g ∥ g) :=
  par_conj_exchange c d g g

/-! ### Parallel composition finishes when both sides do -/

/-- Beside a thread that never finishes, a parallel composition never finishes: abort after
it is abort after that thread, as `⊤ ∥ nil = ⊤`. -/
theorem par_seq_bot_of_seq_bot (h : c ⨾ ⊥ = c) (d : C) : (c ∥ d) ⨾ ⊥ = c ∥ d := by
  refine seq_bot_eq_self_of_seq_top_le ?_
  have hc : c ⨾ ⊤ = c := by rw [← h, SeqAlgebra.seq_assoc, magic_seq]
  calc (c ∥ d) ⨾ ⊤ = (c ∥ d) ⨾ (⊤ ∥ nil) := by rw [abort_par]
    _ ≤ (c ⨾ ⊤) ∥ (d ⨾ nil) := seq_par_exchange _ _ _ _
    _ = c ∥ d := by rw [hc, seq_nil]

/-- The runs of a parallel composition that never finish are those where one side never
finishes. -/
theorem par_seq_bot_left (c d : C) : (c ∥ d) ⨾ ⊥ = (c ⨾ ⊥) ∥ d := by
  have hc : c ⨾ ⊥ ⨾ ⊥ = c ⨾ ⊥ := by rw [SeqAlgebra.seq_assoc, magic_seq]
  refine le_antisymm ?_ ?_
  · calc (c ∥ d) ⨾ ⊥ ≤ (c ∥ d) ⨾ (⊥ ∥ nil) := seq_mono_right _ bot_le
      _ ≤ (c ⨾ ⊥) ∥ (d ⨾ nil) := seq_par_exchange _ _ _ _
      _ = (c ⨾ ⊥) ∥ d := by rw [seq_nil]
  · rw [← par_seq_bot_of_seq_bot hc d]
    exact seq_mono_left (par_mono ((seq_mono_right c bot_le).trans (seq_nil c).le) le_rfl) _

theorem par_seq_bot_right (c d : C) : (c ∥ d) ⨾ ⊥ = c ∥ (d ⨾ ⊥) := by
  rw [par_comm, par_seq_bot_left, par_comm]

theorem par_seq_bot (c d : C) : (c ∥ d) ⨾ ⊥ = (c ⨾ ⊥) ∥ (d ⨾ ⊥) := by
  rw [par_seq_bot_left, ← par_seq_bot_right, par_seq_bot_left, SeqAlgebra.seq_assoc, magic_seq]

end RGAlgebra
