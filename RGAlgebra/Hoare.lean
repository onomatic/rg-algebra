import RGAlgebra.Tests
import RGAlgebra.Iteration

/-!
# Hoare triples from tests

In a sequential algebra with tests, the triple `⦃p⦄ c ⦃q⦄` (`HTriple`) is

    τ p ⨾ c ≤ c ⨾ τ q,

the standard formulation of Kleene algebra with tests: running `c` from a `p`-state behaves as
running `c` and then checking `q`. Equivalently `τ p ⨾ c ≤ τ p ⨾ c ⨾ τ q` (`htriple_iff`).

A precondition is just a test: the program runs however it likes. In particular there is no
frame rule here; see `SepRG.TestEmbedding` for a counterexample, and `SepRG.FramedHoare`
for triples with explicit frames.

An invariant of `c` is an invariant of its iterations (`HTriple.pow`, `HTriple.fiter`, and
`HTriple.iter` when abort annihilates).
-/

namespace RGAlgebra

open SeqAlgebra SeqTests

variable {C P : Type*} [SeqAlgebra C] [CompleteBooleanAlgebra P] [SeqTests C P]

/-- The Hoare triple `{p} c {q}`. -/
def HTriple (p : P) (c : C) (q : P) : Prop := (τ p : C) ⨾ c ≤ c ⨾ τ q

@[inherit_doc] scoped notation:lead "⦃" p "⦄ " c " ⦃" q "⦄" => HTriple p c q

variable {p p' q q' r : P} {c d : C}

theorem htriple_iff : HTriple p c q ↔ (τ p : C) ⨾ c ≤ τ p ⨾ c ⨾ τ q := by
  constructor
  · intro h
    calc (τ p : C) ⨾ c = τ p ⨾ (τ p ⨾ c) := by rw [← SeqAlgebra.seq_assoc, test_idem]
      _ ≤ τ p ⨾ (c ⨾ τ q) := seq_mono_right _ h
      _ = τ p ⨾ c ⨾ τ q := (SeqAlgebra.seq_assoc _ _ _).symm
  · intro h
    exact h.trans (seq_mono_left (test_seq_le p c) _)

namespace HTriple

/-- The rule of consequence. -/
theorem conseq (hp : p' ≤ p) (hq : q ≤ q') (h : HTriple p c q) : HTriple p' c q' :=
  calc (τ p' : C) ⨾ c ≤ τ p ⨾ c := seq_mono_left (test_mono hp) c
    _ ≤ c ⨾ τ q := h
    _ ≤ c ⨾ τ q' := seq_mono_right c (test_mono hq)

/-- Sequential composition. -/
theorem seq (h₁ : HTriple p c q) (h₂ : HTriple q d r) : HTriple p (c ⨾ d) r :=
  calc (τ p : C) ⨾ (c ⨾ d) = τ p ⨾ c ⨾ d := (SeqAlgebra.seq_assoc _ _ _).symm
    _ ≤ c ⨾ τ q ⨾ d := seq_mono_left h₁ d
    _ = c ⨾ (τ q ⨾ d) := SeqAlgebra.seq_assoc _ _ _
    _ ≤ c ⨾ (d ⨾ τ r) := seq_mono_right c h₂
    _ = c ⨾ d ⨾ τ r := (SeqAlgebra.seq_assoc _ _ _).symm

/-- `nil` does nothing. -/
theorem nil (p : P) : HTriple p (SeqAlgebra.nil : C) p := by
  unfold HTriple
  rw [seq_nil, nil_seq]

/-- Magic satisfies every triple. -/
theorem magic (p q : P) : HTriple p (⊥ : C) q := by
  unfold HTriple
  rw [magic_seq]
  exact test_seq_le p ⊥

/-- Nondeterministic choice. -/
theorem choice {S : Set C} (h : ∀ c ∈ S, HTriple p c q) : HTriple p (sSup S) q := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [sSup_empty]
    exact magic p q
  · unfold HTriple
    rw [seq_sSup _ hS, sSup_seq]
    exact iSup₂_le fun c hc => (h c hc).trans (le_iSup₂_of_le c hc le_rfl)

theorem sup (h₁ : HTriple p c q) (h₂ : HTriple p d q) : HTriple p (c ⊔ d) q := by
  rw [← sSup_pair]
  exact choice fun e he => by
    rcases he with rfl | rfl
    · exact h₁
    · exact h₂

/-- Disjunction of preconditions. -/
theorem pre_sup (h₁ : HTriple p c q) (h₂ : HTriple p' c q) : HTriple (p ⊔ p') c q := by
  unfold HTriple
  rw [test_sup, seq_sup_left]
  exact sup_le h₁ h₂

/-- Disjunction of arbitrarily many preconditions. -/
theorem pre_iSup {ι : Sort*} {p : ι → P} (h : ∀ i, HTriple (p i) c q) :
    HTriple (⨆ i, p i) c q := by
  unfold HTriple
  rw [iSup, test_sSup, iSup_range]
  calc (⨆ i, (τ (p i) : C)) ⨾ c = ⨆ i, τ (p i) ⨾ c := seq_iSup_left _ c
    _ ≤ c ⨾ τ q := iSup_le h

/-- A test establishes its predicate. -/
theorem test (p b : P) : HTriple p (τ b : C) (p ⊓ b) := by
  unfold HTriple
  rw [test_seq, test_seq, inf_comm b, inf_assoc, inf_idem]

end HTriple

/-! ### Iteration -/

/-- An invariant of `c` is an invariant of `c` run `n` times. -/
theorem HTriple.pow (h : HTriple p c p) (n : ℕ) : HTriple p (seqPow c n) p := by
  induction n with
  | zero => exact HTriple.nil p
  | succ n ih => exact h.seq ih

/-- An invariant of `c` is an invariant of `c` run finitely often. -/
theorem HTriple.fiter (h : HTriple p c p) : HTriple p (RGAlgebra.fiter c) p := by
  unfold HTriple
  rw [fiter_eq_iSup, seq_iSup_right, seq_iSup_left]
  exact iSup_mono fun n => h.pow n

section AbortSeq

variable [AbortSeq C]

/-- An invariant of `c` is an invariant of `c` run any number of times, possibly infinitely
often. -/
theorem HTriple.iter (h : HTriple p c p) : HTriple p (RGAlgebra.iter c) p := by
  unfold HTriple
  refine iter_induct ?_
  conv_lhs => rw [iter_unfold, seq_sup_right, seq_nil, ← SeqAlgebra.seq_assoc]
  exact sup_le_sup_left ((seq_mono_left h _).trans (SeqAlgebra.seq_assoc _ _ _).le) _

/-- Abort satisfies every triple: the triple says nothing about aborting runs. -/
theorem HTriple.abort (p q : P) : HTriple p (⊤ : C) q := by
  unfold HTriple
  rw [AbortSeq.top_seq]
  exact le_top

end AbortSeq

end RGAlgebra
