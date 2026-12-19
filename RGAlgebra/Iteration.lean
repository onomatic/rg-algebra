import RGAlgebra.Basic
import Mathlib.Order.FixedPoints

/-!
# Iteration

Three iterations of a command `c`, following `General/Iteration.thy` and
`General/Distributive_Iteration.thy` of the Isabelle rg-algebra development:

* `iter c`, written `c ^ω`, `c` any number of times, possibly infinitely often: the greatest
  fixpoint of `x ↦ nil ⊔ c ⨾ x` (Hayes's `c^ω`);
* `fiter c`, written `c ^*`, `c` finitely often: the least fixpoint of the same map;
* `infiter c`, written `c ^∞`, `c` infinitely often: the greatest fixpoint of `x ↦ c ⨾ x`.

Commands are ordered by behaviours, so a greatest fixpoint is the one with the most behaviours,
including the infinite ones. (Hayes et al.'s papers order by refinement, where `c^ω` is a least
fixpoint; the Isabelle development uses the order here.)

Reasoning is by induction for `fiter` and coinduction for `iter` and `infiter`. Fixpoint fusion
(`map_gfp_fusion`, `map_lfp_fusion`) relates fixpoints of different maps, and gives isolation,
`iter c = fiter c ⊔ infiter c`, in any sequential algebra.

What follows an infinite iteration never happens, `infiter c ⨾ d = infiter c`, only when abort
is a left annihilator (`AbortSeq`): in the relational model `infiter nil = ⊤` but
`⊤ ⨾ ⊥ = ⊥`. The induction rule for `iter c ⨾ d`, leapfrog and decomposition rest on it.

## Main results

* `iter_isolation` : `iter c = fiter c ⊔ infiter c`.
* `fiter_eq_iSup` : `fiter c = ⨆ n, c ^ n` (`seqPow`).
* `fiter_induct` : `d ⊔ c ⨾ x ≤ x → fiter c ⨾ d ≤ x`.
* `iter_induct` : `x ≤ d ⊔ c ⨾ x → x ≤ iter c ⨾ d`, with `AbortSeq`.
* `iter_leapfrog`, `fiter_leapfrog`, `infiter_leapfrog` : `c ⨾ (d ⨾ c)^ω = (c ⨾ d)^ω ⨾ c`.
* `iter_decomp`, `fiter_decomp` : `(c ⊔ d)^ω = c^ω ⨾ (d ⨾ c^ω)^ω`.
* `infiter_eq_iter_seq_bot` : `infiter c = iter c ⨾ ⊥`, with `AbortSeq`.
-/

/-! ### Fixpoint fusion -/

section Fusion

variable {α : Type*} [CompleteLattice α]

/-- Greatest-fixpoint fusion: a monotone map preserving infima carries the greatest fixpoint of
`G` to that of `H` when `F ∘ G = H ∘ F`. -/
theorem map_gfp_fusion {F : α → α} {G H : α →o α} (hm : Monotone F)
    (hF : ∀ S : Set α, F (sInf S) = ⨅ s ∈ S, F s) (hFG : ∀ x, F (G x) = H (F x)) :
    F (OrderHom.gfp G) = OrderHom.gfp H := by
  refine le_antisymm (OrderHom.le_gfp _ ?_) ?_
  · rw [← hFG, OrderHom.map_gfp]
  -- `u` is the lower adjoint of `F` at `gfp H`
  set u := sInf {y | OrderHom.gfp H ≤ F y}
  have hu : OrderHom.gfp H ≤ F u := by
    rw [hF]
    exact le_iInf₂ fun _ h => h
  refine hu.trans (hm (OrderHom.le_gfp _ (sInf_le ?_)))
  calc OrderHom.gfp H = H (OrderHom.gfp H) := (OrderHom.map_gfp H).symm
    _ ≤ H (F u) := H.monotone hu
    _ = F (G u) := (hFG u).symm

/-- Least-fixpoint fusion: a monotone map preserving suprema carries the least fixpoint of `G`
to that of `H` when `F ∘ G = H ∘ F`. -/
theorem map_lfp_fusion {F : α → α} {G H : α →o α} (hm : Monotone F)
    (hF : ∀ S : Set α, F (sSup S) = ⨆ s ∈ S, F s) (hFG : ∀ x, F (G x) = H (F x)) :
    F (OrderHom.lfp G) = OrderHom.lfp H := by
  refine le_antisymm ?_ (OrderHom.lfp_le _ ?_)
  · -- `u` is the upper adjoint of `F` at `lfp H`
    set u := sSup {y | F y ≤ OrderHom.lfp H}
    have hu : F u ≤ OrderHom.lfp H := by
      rw [hF]
      exact iSup₂_le fun _ h => h
    refine (hm (OrderHom.lfp_le _ (le_sSup ?_))).trans hu
    change F (G u) ≤ OrderHom.lfp H
    rw [hFG]
    exact (H.monotone hu).trans (OrderHom.map_lfp H).le
  · rw [← hFG, OrderHom.map_lfp]

end Fusion

namespace RGAlgebra

open SeqAlgebra

variable {C : Type*} [SeqAlgebra C] {c d x : C}

/-! ### Powers -/

/-- `c` run `n` times in sequence. -/
def seqPow (c : C) : ℕ → C
  | 0 => nil
  | n + 1 => c ⨾ seqPow c n

@[simp] theorem seqPow_zero (c : C) : seqPow c 0 = nil := rfl

theorem seqPow_succ (c : C) (n : ℕ) : seqPow c (n + 1) = c ⨾ seqPow c n := rfl

theorem seqPow_succ' (c : C) (n : ℕ) : seqPow c (n + 1) = seqPow c n ⨾ c := by
  induction n with
  | zero => rw [seqPow_succ, seqPow_zero, seq_nil, nil_seq]
  | succ n ih => conv_lhs => rw [seqPow_succ, ih, ← SeqAlgebra.seq_assoc, ← seqPow_succ]

/-! ### Possibly infinite iteration -/

/-- One unfolding of iteration followed by `d`. -/
def unfoldHom (c d : C) : C →o C :=
  ⟨fun x => d ⊔ c ⨾ x, fun _ _ h => sup_le_sup_left (seq_mono_right c h) _⟩

/-- One unfolding of iteration. -/
def iterHom (c : C) : C →o C := unfoldHom c nil

/-- ω-iteration: `c` any number of times, possibly infinitely often. -/
def iter (c : C) : C := OrderHom.gfp (iterHom c)

@[inherit_doc] scoped notation:80 c:80 " ^ω" => iter c

theorem iter_unfold (c : C) : iter c = nil ⊔ c ⨾ iter c :=
  (OrderHom.map_gfp (iterHom c)).symm

/-- Coinduction. -/
theorem le_iter (h : x ≤ nil ⊔ c ⨾ x) : x ≤ iter c :=
  OrderHom.le_gfp (iterHom c) h

@[gcongr] theorem iter_mono (h : c ≤ d) : iter c ≤ iter d :=
  le_iter (by
    conv_lhs => rw [iter_unfold]
    exact sup_le_sup_left (seq_mono_left h _) _)

theorem nil_le_iter (c : C) : nil ≤ iter c := by
  rw [iter_unfold]
  exact le_sup_left

theorem le_iter_self (c : C) : c ≤ iter c := by
  rw [iter_unfold]
  calc c = c ⨾ nil := (seq_nil c).symm
    _ ≤ c ⨾ iter c := seq_mono_right c (nil_le_iter c)
    _ ≤ nil ⊔ c ⨾ iter c := le_sup_right

theorem seqPow_le_iter (c : C) (n : ℕ) : seqPow c n ≤ iter c := by
  induction n with
  | zero => exact nil_le_iter c
  | succ n ih =>
    rw [seqPow_succ, iter_unfold]
    exact le_sup_of_le_right (seq_mono_right c ih)

theorem le_iter_seq_iter (c : C) : iter c ≤ iter c ⨾ iter c :=
  (seq_nil _).symm.le.trans (seq_mono_right _ (nil_le_iter c))

theorem iter_seq_unfold (c d : C) : iter c ⨾ d = d ⊔ c ⨾ (iter c ⨾ d) := by
  conv_lhs => rw [iter_unfold]
  rw [seq_sup_left, nil_seq, SeqAlgebra.seq_assoc]

@[simp] theorem iter_seq_iter (c : C) : iter c ⨾ iter c = iter c := by
  refine le_antisymm (le_iter ?_) (le_iter_seq_iter c)
  exact (iter_seq_unfold c _).le.trans (sup_le ((iter_unfold c).le.trans
    (sup_le_sup_left (seq_mono_right c (le_iter_seq_iter c)) _)) le_sup_right)

/-- Iterating `nil` aborts: it may stutter forever without a step. -/
@[simp] theorem iter_nil : iter (nil : C) = ⊤ :=
  top_le_iff.mp (le_iter (by rw [nil_seq]; exact le_sup_right))

@[simp] theorem iter_bot : iter (⊥ : C) = nil := by
  rw [iter_unfold, magic_seq, sup_bot_eq]

/-! ### Finite iteration -/

/-- Finite iteration: `c` any finite number of times. -/
def fiter (c : C) : C := OrderHom.lfp (iterHom c)

@[inherit_doc] scoped notation:80 c:80 " ^*" => fiter c

theorem fiter_unfold (c : C) : fiter c = nil ⊔ c ⨾ fiter c :=
  (OrderHom.map_lfp (iterHom c)).symm

/-- Induction. -/
theorem fiter_le (h : nil ⊔ c ⨾ x ≤ x) : fiter c ≤ x :=
  OrderHom.lfp_le (iterHom c) h

theorem nil_le_fiter (c : C) : nil ≤ fiter c := by
  rw [fiter_unfold]
  exact le_sup_left

theorem le_fiter_self (c : C) : c ≤ fiter c := by
  rw [fiter_unfold]
  calc c = c ⨾ nil := (seq_nil c).symm
    _ ≤ c ⨾ fiter c := seq_mono_right c (nil_le_fiter c)
    _ ≤ nil ⊔ c ⨾ fiter c := le_sup_right

theorem seqPow_le_fiter (c : C) (n : ℕ) : seqPow c n ≤ fiter c := by
  induction n with
  | zero => exact nil_le_fiter c
  | succ n ih =>
    rw [seqPow_succ, fiter_unfold]
    exact le_sup_of_le_right (seq_mono_right c ih)

/-- `fiter c ⨾ d` is the least fixpoint of `x ↦ d ⊔ c ⨾ x`. -/
theorem fiter_seq_eq_lfp (c d : C) : fiter c ⨾ d = OrderHom.lfp (unfoldHom c d) :=
  map_lfp_fusion (F := (· ⨾ d)) (fun _ _ h => seq_mono_left h d) (fun S => sSup_seq S d)
    fun x => by
      change (nil ⊔ c ⨾ x) ⨾ d = d ⊔ c ⨾ (x ⨾ d)
      rw [seq_sup_left, nil_seq, SeqAlgebra.seq_assoc]

/-- Induction for `fiter c ⨾ d`. -/
theorem fiter_induct (h : d ⊔ c ⨾ x ≤ x) : fiter c ⨾ d ≤ x := by
  rw [fiter_seq_eq_lfp]
  exact OrderHom.lfp_le _ h

theorem fiter_seq_unfold (c d : C) : fiter c ⨾ d = d ⊔ c ⨾ (fiter c ⨾ d) := by
  conv_lhs => rw [fiter_unfold]
  rw [seq_sup_left, nil_seq, SeqAlgebra.seq_assoc]

@[simp] theorem fiter_seq_fiter (c : C) : fiter c ⨾ fiter c = fiter c :=
  le_antisymm (fiter_induct (sup_le le_rfl (le_sup_right.trans (fiter_unfold c).ge)))
    ((seq_nil _).symm.le.trans (seq_mono_right _ (nil_le_fiter c)))

@[gcongr] theorem fiter_mono (h : c ≤ d) : fiter c ≤ fiter d :=
  fiter_le (sup_le (nil_le_fiter d) ((seq_mono_left (h.trans (le_fiter_self d)) _).trans
    (fiter_seq_fiter d).le))

@[simp] theorem fiter_fiter (c : C) : fiter (fiter c) = fiter c := by
  refine le_antisymm ?_ (le_fiter_self _)
  rw [← seq_nil (fiter (fiter c))]
  exact fiter_induct (sup_le (nil_le_fiter c) (fiter_seq_fiter c).le)

/-- Finite iteration is the choice of all powers. -/
theorem fiter_eq_iSup (c : C) : fiter c = ⨆ n, seqPow c n := by
  refine le_antisymm (fiter_le ?_) (iSup_le (seqPow_le_fiter c))
  rw [seq_iSup_right]
  refine sup_le (le_iSup_of_le 0 le_rfl) (iSup_le fun n => ?_)
  exact le_iSup_of_le (n + 1) le_rfl

theorem fiter_unfold_right (c : C) : fiter c = nil ⊔ fiter c ⨾ c := by
  rw [fiter_eq_iSup, seq_iSup_left]
  simp_rw [← seqPow_succ']
  exact (sup_iSup_nat_succ (seqPow c)).symm

theorem seqPow_leapfrog (c d : C) (n : ℕ) : c ⨾ seqPow (d ⨾ c) n = seqPow (c ⨾ d) n ⨾ c := by
  induction n with
  | zero => rw [seqPow_zero, seqPow_zero, seq_nil, nil_seq]
  | succ n ih =>
    rw [seqPow_succ, seqPow_succ]
    simp only [SeqAlgebra.seq_assoc]
    rw [ih]

theorem fiter_leapfrog (c d : C) : c ⨾ fiter (d ⨾ c) = fiter (c ⨾ d) ⨾ c := by
  rw [fiter_eq_iSup, fiter_eq_iSup, seq_iSup_right, seq_iSup_left]
  exact iSup_congr (seqPow_leapfrog c d)

/-- Finite iteration of a choice. -/
theorem fiter_decomp (c d : C) : fiter (c ⊔ d) = fiter c ⨾ fiter (d ⨾ fiter c) := by
  have hX : fiter c ⨾ fiter (d ⨾ fiter c) =
      nil ⊔ (c ⊔ d) ⨾ (fiter c ⨾ fiter (d ⨾ fiter c)) :=
    calc fiter c ⨾ fiter (d ⨾ fiter c) =
          fiter (d ⨾ fiter c) ⊔ c ⨾ (fiter c ⨾ fiter (d ⨾ fiter c)) := fiter_seq_unfold _ _
      _ = nil ⊔ d ⨾ (fiter c ⨾ fiter (d ⨾ fiter c)) ⊔
          c ⨾ (fiter c ⨾ fiter (d ⨾ fiter c)) := by rw [← SeqAlgebra.seq_assoc d, ← fiter_unfold]
      _ = _ := by rw [seq_sup_left]; ac_rfl
  refine le_antisymm (fiter_le hX.ge) ?_
  · have hc : fiter c ≤ fiter (c ⊔ d) := fiter_mono le_sup_left
    have hd : d ≤ fiter (c ⊔ d) := le_sup_right.trans (le_fiter_self _)
    have h : fiter (d ⨾ fiter c) ≤ fiter (c ⊔ d) := by
      refine fiter_le (sup_le (nil_le_fiter _) ?_)
      calc d ⨾ fiter c ⨾ fiter (c ⊔ d) ≤ fiter (c ⊔ d) ⨾ fiter (c ⊔ d) ⨾ fiter (c ⊔ d) :=
            seq_mono (seq_mono hd hc) le_rfl
        _ = fiter (c ⊔ d) := by rw [fiter_seq_fiter, fiter_seq_fiter]
    exact (seq_mono hc h).trans (fiter_seq_fiter _).le

/-- Finite iteration of a choice with an annihilating alternative: it may happen once, last. -/
theorem fiter_sup_absorb {a e : C} (he : ∀ x, e ⨾ x = e) : fiter (a ⊔ e) = fiter a ⨾ (nil ⊔ e) := by
  rw [fiter_decomp, he, fiter_unfold e, he]

/-! ### Infinite iteration -/

/-- One step of infinite iteration. -/
def infiterHom (c : C) : C →o C := ⟨fun x => c ⨾ x, fun _ _ h => seq_mono_right c h⟩

/-- Infinite iteration: `c` infinitely often. -/
def infiter (c : C) : C := OrderHom.gfp (infiterHom c)

@[inherit_doc] scoped notation:80 c:80 " ^∞" => infiter c

theorem infiter_unfold (c : C) : infiter c = c ⨾ infiter c :=
  (OrderHom.map_gfp (infiterHom c)).symm

/-- Coinduction. -/
theorem le_infiter (h : x ≤ c ⨾ x) : x ≤ infiter c :=
  OrderHom.le_gfp (infiterHom c) h

@[gcongr] theorem infiter_mono (h : c ≤ d) : infiter c ≤ infiter d :=
  le_infiter ((infiter_unfold c).le.trans (seq_mono_left h _))

theorem infiter_eq_seqPow_seq (c : C) (n : ℕ) : infiter c = seqPow c n ⨾ infiter c := by
  induction n with
  | zero => rw [seqPow_zero, nil_seq]
  | succ n ih => rwa [seqPow_succ', SeqAlgebra.seq_assoc, ← infiter_unfold]

theorem infiter_leapfrog (c d : C) : c ⨾ infiter (d ⨾ c) = infiter (c ⨾ d) := by
  have h := OrderHom.map_gfp_comp (infiterHom c) (infiterHom d)
  have e₁ : (infiterHom d).comp (infiterHom c) = infiterHom (d ⨾ c) :=
    OrderHom.ext _ _ (funext fun x => (SeqAlgebra.seq_assoc d c x).symm)
  have e₂ : (infiterHom c).comp (infiterHom d) = infiterHom (c ⨾ d) :=
    OrderHom.ext _ _ (funext fun x => (SeqAlgebra.seq_assoc c d x).symm)
  rw [e₁, e₂] at h
  exact h

/-! ### Combined -/

theorem fiter_le_iter (c : C) : fiter c ≤ iter c :=
  fiter_le (iter_unfold c).ge

theorem infiter_le_iter (c : C) : infiter c ≤ iter c :=
  le_iter ((infiter_unfold c).le.trans le_sup_right)

@[simp] theorem iter_fiter (c : C) : fiter (iter c) = iter c :=
  le_antisymm (fiter_le (sup_le (nil_le_iter c) (iter_seq_iter c).le)) (le_fiter_self _)

@[simp] theorem fiter_seq_iter (c : C) : fiter c ⨾ iter c = iter c :=
  le_antisymm ((seq_mono_left (fiter_le_iter c) _).trans (iter_seq_iter c).le)
    ((nil_seq _).symm.le.trans (seq_mono_left (nil_le_fiter c) _))

theorem fiter_seq_bot_le_infiter (c : C) : fiter c ⨾ ⊥ ≤ infiter c :=
  fiter_induct (by rw [bot_sup_eq, ← infiter_unfold])

/-- Isolation: an iteration either stops after finitely many rounds or runs forever. -/
theorem iter_isolation (c : C) : iter c = fiter c ⊔ infiter c := by
  refine (map_gfp_fusion (F := (fiter c ⊔ ·)) (fun _ _ h => sup_le_sup_left h _)
    (fun S => sup_sInf_eq) fun x => ?_).symm
  change fiter c ⊔ c ⨾ x = nil ⊔ c ⨾ (fiter c ⊔ x)
  rw [seq_sup_right, ← sup_assoc, ← fiter_unfold]

/-- The isolated form of `iter c ⨾ d` (see `iter_isolate`): the greatest fixpoint of
`x ↦ d ⊔ c ⨾ x`. -/
theorem fiter_seq_sup_infiter (c d : C) :
    fiter c ⨾ d ⊔ infiter c = OrderHom.gfp (unfoldHom c d) := by
  refine map_gfp_fusion (F := (fiter c ⨾ d ⊔ ·)) (fun _ _ h => sup_le_sup_left h _)
    (fun S => sup_sInf_eq) fun x => ?_
  change fiter c ⨾ d ⊔ c ⨾ x = d ⊔ c ⨾ (fiter c ⨾ d ⊔ x)
  rw [seq_sup_right, ← sup_assoc, ← fiter_seq_unfold]

/-! ### When abort annihilates -/

section AbortSeq

variable [AbortSeq C]

/-- Nothing follows an infinite iteration. -/
@[simp] theorem infiter_seq (c d : C) : infiter c ⨾ d = infiter c := by
  have htop : infiter c ⨾ ⊤ = infiter c :=
    le_antisymm (le_infiter (by rw [← SeqAlgebra.seq_assoc, ← infiter_unfold]))
      ((seq_nil _).symm.le.trans (seq_mono_right _ le_top))
  rw [← htop, SeqAlgebra.seq_assoc, AbortSeq.top_seq]

theorem iter_isolate (c d : C) : iter c ⨾ d = fiter c ⨾ d ⊔ infiter c := by
  rw [iter_isolation, seq_sup_left, infiter_seq]

/-- `iter c ⨾ d` is the greatest fixpoint of `x ↦ d ⊔ c ⨾ x`. -/
theorem iter_seq_eq_gfp (c d : C) : iter c ⨾ d = OrderHom.gfp (unfoldHom c d) := by
  rw [iter_isolate, fiter_seq_sup_infiter]

/-- Coinduction for `iter c ⨾ d`. -/
theorem iter_induct (h : x ≤ d ⊔ c ⨾ x) : x ≤ iter c ⨾ d := by
  rw [iter_seq_eq_gfp]
  exact OrderHom.le_gfp _ h

/-- An infinite iteration is an iteration that never finishes. -/
theorem infiter_eq_iter_seq_bot (c : C) : infiter c = iter c ⨾ ⊥ := by
  rw [iter_isolate, sup_eq_right.mpr (fiter_seq_bot_le_infiter c)]

theorem iter_leapfrog_le (c d : C) : c ⨾ iter (d ⨾ c) ≤ iter (c ⨾ d) ⨾ c := by
  refine iter_induct (le_of_eq ?_)
  conv_lhs => rw [iter_unfold, seq_sup_right, seq_nil]
  simp only [SeqAlgebra.seq_assoc]

theorem iter_leapfrog (c d : C) : c ⨾ iter (d ⨾ c) = iter (c ⨾ d) ⨾ c := by
  refine le_antisymm (iter_leapfrog_le c d) ?_
  have h : nil ⊔ d ⨾ iter (c ⨾ d) ⨾ c ≤ iter (d ⨾ c) := by
    refine sup_le (nil_le_iter _) ?_
    calc d ⨾ iter (c ⨾ d) ⨾ c ≤ iter (d ⨾ c) ⨾ d ⨾ c := seq_mono_left (iter_leapfrog_le d c) c
      _ = iter (d ⨾ c) ⨾ (d ⨾ c) := SeqAlgebra.seq_assoc _ _ _
      _ ≤ iter (d ⨾ c) ⨾ iter (d ⨾ c) := seq_mono_right _ (le_iter_self _)
      _ = iter (d ⨾ c) := iter_seq_iter _
  calc iter (c ⨾ d) ⨾ c = c ⊔ c ⨾ d ⨾ (iter (c ⨾ d) ⨾ c) := iter_seq_unfold _ _
    _ = c ⨾ (nil ⊔ d ⨾ iter (c ⨾ d) ⨾ c) := by
      rw [seq_sup_right, seq_nil]
      simp only [SeqAlgebra.seq_assoc]
    _ ≤ c ⨾ iter (d ⨾ c) := seq_mono_right c h

/-- Iteration of a choice. -/
theorem iter_decomp (c d : C) : iter (c ⊔ d) = iter c ⨾ iter (d ⨾ iter c) := by
  have ha : iter (c ⊔ d) ≤ iter c ⨾ (nil ⊔ d ⨾ iter (c ⊔ d)) := by
    refine iter_induct ?_
    conv_lhs => rw [iter_unfold, seq_sup_left]
    exact sup_le (le_sup_of_le_left le_sup_left)
      (sup_le le_sup_right (le_sup_of_le_left le_sup_right))
  have hb : nil ⊔ d ⨾ iter (c ⊔ d) ≤ iter (d ⨾ iter c) := by
    refine le_iter (sup_le_sup_left ?_ _)
    rw [SeqAlgebra.seq_assoc]
    exact seq_mono_right d ha
  refine le_antisymm (ha.trans (seq_mono_right _ hb)) (le_iter (le_of_eq ?_))
  calc iter c ⨾ iter (d ⨾ iter c) =
        iter (d ⨾ iter c) ⊔ c ⨾ (iter c ⨾ iter (d ⨾ iter c)) := iter_seq_unfold _ _
    _ = nil ⊔ d ⨾ (iter c ⨾ iter (d ⨾ iter c)) ⊔ c ⨾ (iter c ⨾ iter (d ⨾ iter c)) := by
      rw [← SeqAlgebra.seq_assoc d, ← iter_unfold]
    _ = _ := by rw [seq_sup_left]; ac_rfl

theorem iter_seq_iter_iter (c : C) : iter (c ⨾ iter c) = iter c := by
  rw [iter_unfold (c ⨾ iter c), SeqAlgebra.seq_assoc, ← iter_decomp, sup_idem, ← iter_unfold]

/-- Finitely many rounds of a choice, then any number of `c`s, is any number of `c`s between
finitely many `d`s. -/
theorem fiter_sup_seq_iter (c d : C) : fiter (c ⊔ d) ⨾ iter c = iter c ⨾ fiter (d ⨾ iter c) := by
  have h₁ : fiter (iter c ⨾ d) ⨾ iter c = fiter (fiter c ⨾ d) ⨾ iter c := by
    rw [iter_isolate c d, fiter_sup_absorb (infiter_seq c), SeqAlgebra.seq_assoc, seq_sup_left,
      nil_seq, infiter_seq, sup_eq_left.mpr (infiter_le_iter c)]
  rw [fiter_leapfrog, h₁, fiter_decomp, fiter_leapfrog (fiter c) d, SeqAlgebra.seq_assoc,
    fiter_seq_iter]

/-- Infinite iteration of a choice: infinitely many `d`s, each after finitely or infinitely
many `c`s. -/
theorem infiter_decomp (c d : C) : infiter (c ⊔ d) = infiter (iter c ⨾ d) := by
  rw [infiter_eq_iter_seq_bot, iter_decomp, SeqAlgebra.seq_assoc, ← infiter_eq_iter_seq_bot,
    infiter_leapfrog]

end AbortSeq

end RGAlgebra
