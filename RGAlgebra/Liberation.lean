import RGAlgebra.Sync

/-!
# Liberation from parallel composition and the exchange law

Liberation of a command `c` with respect to a thread `P` (say, one that changes `x`
arbitrarily) is computed in the parallel quantale: remove `P` by septraction, then run `P`
again alongside,

    E c = P ∥ L c,

where `L` is left adjoint to `P ∥ ·`. The adjunction is *relative* to a class `D` of
remainders (say, commands that never take a step of `P`'s kind): `L c` is in `D`, and
`L c ≤ a ↔ c ≤ P ∥ a` for `a` in `D` (`RelAdj`). An unrestricted adjoint is the case where
`D` holds of everything (`RelAdj.of_gc`), but in a trace model it does not exist: a step that
`P` could take might also be the remainder's, so `P ∥ ·` does not preserve meets
(`SepRG.ParLiberation.par_not_inf`). Restricted to `D` it does, which is an algebraic form of
precision. The trace model discharges both hypotheses there (`SepRG.ParLiberation`).

The exchange law `(a ∥ b) ⨾ (c ∥ d) ≤ (a ⨾ c) ∥ (b ⨾ d)` then relates this liberation to the
sequential quantale.

## Main results

* `le_libE`, `libE_mono`, `libE_libE`, `libE_sup` : liberation is a closure operator that
  preserves binary joins (when `D` is closed under them), from the adjunction alone.
* `par_lax` : if `P ⨾ P ≤ P`, then `P ∥ ·` is lax monoidal for `⨾`, by the exchange law.
* `L_oplax` : so its left adjoint is oplax, `L (c ⨾ d) ≤ L c ⨾ L d` (doctrinal adjunction),
  when `D` is closed under `⨾`.
* `libE_seq_le`, `libE_of_seq_le` : both the sequence of liberations and the liberation of
  the sequence lie below liberating each part and running one `P` across the whole,
  `P ∥ (L c ⨾ L d)`. This is the part of the sequential law of liberation that the exchange
  law gives for free.
* `sched_le_libE` : any sequential schedule of a piece of `P` against the remainder of `c` lies
  below the liberation of `c`. In particular the sequential liberation of a step (its remainder
  and a havoc piece, in either order) lies below the parallel one (`seq_lib_le`).
* `libE_pieces` : a step encoded by its pieces, `⨆ v, X v ∥ Y v` (the `x`-piece reading
  `x = v`, the rest-piece using `v`), liberates to `⨆ v, P ∥ Y v`: the `x`-pieces are absorbed
  into `P`. This needs each `X v ≤ P`, each `Y v` a remainder, and *precision* of the
  `x`-pieces: `X v ∥ y ≤ P ∥ z → y ≤ z` on remainders.
* `piece_le_guar` : for `P = guar H`, a piece padded with environment steps,
  `iter (ε e) ⨾ π a ⨾ iter (ε e)` with `a ⊆ H`, is below `P`; and `guar_seq_guar` gives
  `P ⨾ P ≤ P`. So of the hypotheses of `libE_pieces`, only the remainder class and precision
  are left to a model.
-/

namespace RGAlgebra

open SeqAlgebra RelyGuaranteeAlgebra

variable {C : Type*} [RelyGuaranteeAlgebra C] {P : C} {D : C → Prop} {L : C → C}

/-- `L` is left adjoint to `P ∥ ·` relative to the remainders `D`. -/
structure RelAdj (P : C) (D : C → Prop) (L : C → C) : Prop where
  mem (c : C) : D (L c)
  adj (c : C) {a : C} : D a → (L c ≤ a ↔ c ≤ P ∥ a)

/-- An unrestricted left adjoint is a relative one, for every command a remainder. -/
theorem RelAdj.of_gc (hL : GaloisConnection L (P ∥ ·)) : RelAdj P (fun _ => True) L :=
  ⟨fun _ => trivial, fun c a _ => hL c a⟩

/-- Liberation with respect to `P`, given a left adjoint `L` of `P ∥ ·`. -/
def libE (P : C) (L : C → C) (c : C) : C := P ∥ L c

/-! ### A closure operator -/

section Closure

variable (hL : RelAdj P D L)
include hL

theorem le_libE (c : C) : c ≤ libE P L c := (hL.adj c (hL.mem c)).mp le_rfl

theorem L_mono {c d : C} (h : c ≤ d) : L c ≤ L d :=
  (hL.adj c (hL.mem d)).mpr (h.trans (le_libE hL d))

@[gcongr] theorem libE_mono {c d : C} (h : c ≤ d) : libE P L c ≤ libE P L d :=
  par_mono_right P (L_mono hL h)

theorem libE_libE (c : C) : libE P L (libE P L c) = libE P L c :=
  le_antisymm (par_mono_right P ((hL.adj _ (hL.mem c)).mpr le_rfl)) (le_libE hL _)

theorem libE_sup (hD : ∀ a b, D a → D b → D (a ⊔ b)) (c d : C) :
    libE P L (c ⊔ d) = libE P L c ⊔ libE P L d := by
  have hLs : L (c ⊔ d) = L c ⊔ L d := by
    refine le_antisymm ((hL.adj _ (hD _ _ (hL.mem c) (hL.mem d))).mpr ?_)
      (sup_le (L_mono hL le_sup_left) (L_mono hL le_sup_right))
    exact sup_le ((le_libE hL c).trans (par_mono_right P le_sup_left))
      ((le_libE hL d).trans (par_mono_right P le_sup_right))
  rw [libE, hLs, par_sup]
  rfl

end Closure

/-! ### The sequential law, from the exchange law -/

/-- `P ∥ ·` is lax monoidal for sequential composition, when `P ⨾ P ≤ P`. -/
theorem par_lax (hP : P ⨾ P ≤ P) (a b : C) : (P ∥ a) ⨾ (P ∥ b) ≤ P ∥ (a ⨾ b) :=
  (seq_par_exchange P P a b).trans (par_mono hP le_rfl)

/-- So its left adjoint is oplax monoidal, when remainders are closed under `⨾`. -/
theorem L_oplax (hL : RelAdj P D L) (hD : ∀ a b, D a → D b → D (a ⨾ b)) (hP : P ⨾ P ≤ P)
    (c d : C) : L (c ⨾ d) ≤ L c ⨾ L d :=
  (hL.adj _ (hD _ _ (hL.mem c) (hL.mem d))).mpr
    ((seq_mono (le_libE hL c) (le_libE hL d)).trans (par_lax hP _ _))

/-- The sequence of liberations is below liberating each part under one `P`. -/
theorem libE_seq_le (hP : P ⨾ P ≤ P) (c d : C) :
    libE P L c ⨾ libE P L d ≤ P ∥ (L c ⨾ L d) :=
  par_lax hP _ _

/-- So is the liberation of the sequence. -/
theorem libE_of_seq_le (hL : RelAdj P D L) (hD : ∀ a b, D a → D b → D (a ⨾ b))
    (hP : P ⨾ P ≤ P) (c d : C) : libE P L (c ⨾ d) ≤ P ∥ (L c ⨾ L d) :=
  par_mono_right P (L_oplax hL hD hP c d)

/-! ### Sequential liberation is below parallel liberation -/

section Bridge

variable (hL : RelAdj P D L) {X r c : C}
  (hcanc : ∀ y z, D y → D z → X ∥ y ≤ P ∥ z → y ≤ z) (hr : D r) (hc : c = X ∥ r)
include hL hcanc hr hc

/-- When `c` is a thread `X` in parallel with a remainder `r`, and `X` cancels against `P` on
remainders (precision), the remainder lies within the septraction. -/
theorem rem_le_L : r ≤ L c :=
  hcanc r (L c) hr (hL.mem c) (hc ▸ le_libE hL c)

/-- Any sequential schedule of pieces within `P` against pieces of the remainder lies below
the liberation of `c`: the exchange law turns the schedule into a parallel composition. -/
theorem sched_le_libE {h₁ h₂ b₁ b₂ : C} (hh : h₁ ⨾ h₂ ≤ P) (hb : b₁ ⨾ b₂ ≤ r) :
    (h₁ ∥ b₁) ⨾ (h₂ ∥ b₂) ≤ libE P L c :=
  (seq_par_exchange h₁ h₂ b₁ b₂).trans
    (par_mono hh (hb.trans (rem_le_L hL hcanc hr hc)))

/-- The sequential liberation of a step, a havoc piece `h` and the remainder `b` in either
order, lies below its parallel liberation. -/
theorem seq_lib_le {h b : C} (hh₁ : h ⨾ skip ≤ P) (hh₂ : skip ⨾ h ≤ P)
    (hb₁ : skip ⨾ b ≤ r) (hb₂ : b ⨾ skip ≤ r) :
    h ⨾ b ⊔ b ⨾ h ≤ libE P L c := by
  refine sup_le ?_ ?_
  · have := sched_le_libE hL hcanc hr hc hh₁ hb₁
    rwa [par_skip, skip_par] at this
  · have := sched_le_libE hL hcanc hr hc hh₂ hb₂
    rwa [skip_par, par_skip] at this

end Bridge

/-! ### Steps encoded by their pieces -/

section Pieces

variable (hL : RelAdj P D L)
include hL

/-- Liberation is a left adjoint, so it preserves nonempty joins when remainders are closed
under them. -/
theorem L_iSup {ι : Sort*} [Nonempty ι] (hD : ∀ f : ι → C, (∀ i, D (f i)) → D (⨆ i, f i))
    (c : ι → C) : L (⨆ i, c i) = ⨆ i, L (c i) := by
  refine le_antisymm ((hL.adj _ (hD _ fun i => hL.mem (c i))).mpr (iSup_le fun i => ?_))
    (iSup_le fun i => L_mono hL (le_iSup c i))
  exact (le_libE hL (c i)).trans (par_mono_right P (le_iSup (fun i => L (c i)) i))

variable {X Y : C} (hX : X ≤ P) (hY : D Y)
  (hprec : ∀ y z, D y → D z → X ∥ y ≤ P ∥ z → y ≤ z)
include hX hY hprec

/-- Septraction of a precise piece within `P` leaves exactly the remainder. -/
theorem L_piece : L (X ∥ Y) = Y :=
  le_antisymm ((hL.adj _ hY).mpr (par_mono hX le_rfl))
    (hprec Y _ hY (hL.mem _) (le_libE hL _))

/-- So liberation absorbs the piece into `P`. -/
theorem libE_piece : libE P L (X ∥ Y) = P ∥ Y := by
  rw [libE, L_piece hL hX hY hprec]

end Pieces

/-- A step encoded by its pieces liberates to `P` alongside the rest-pieces. -/
theorem libE_pieces (hL : RelAdj P D L) {ι : Sort*} [Nonempty ι]
    (hD : ∀ f : ι → C, (∀ i, D (f i)) → D (⨆ i, f i)) {X Y : ι → C} (hX : ∀ v, X v ≤ P)
    (hY : ∀ v, D (Y v)) (hprec : ∀ v y z, D y → D z → X v ∥ y ≤ P ∥ z → y ≤ z) :
    libE P L (⨆ v, X v ∥ Y v) = ⨆ v, P ∥ Y v := by
  rw [libE, L_iSup hL hD, par_iSup]
  exact iSup_congr fun v => libE_piece hL (hX v) (hY v) (hprec v)

/-! ### Padded pieces lie within the havoc thread -/

section Guar

open Steps SyncSteps

variable {α : Type*} [Tests C (Set α)] [SyncSteps C α] {H a e : Set (α × α)}

/-- The havoc thread is closed under sequencing. -/
theorem guar_seq_guar (H : Set (α × α)) : (guar H : C) ⨾ guar H ≤ guar H := rgSpec_seq _ _

/-- Environment steps of any kind are within a guarantee. -/
theorem iter_env_le_guar (e H : Set (α × α)) : (iter (ε e) : C) ≤ guar H := by
  refine le_rgSpec ?_
  conv_lhs => rw [iter_unfold]
  refine sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_left (le_sup_of_le_right ?_))
  exact seq_mono_left ((env_mono (Set.subset_univ e)).trans le_sup_right) _

/-- A program step within `H` is within `guar H`. -/
theorem step_le_guar (h : a ⊆ H) : (π a : C) ≤ guar H := by
  calc (π a : C) = π a ⨾ nil := (seq_nil _).symm
    _ ≤ atom H Set.univ ⨾ guar H :=
        seq_mono (le_sup_of_le_left (step_mono h)) (nil_le_rgSpec _ _)
    _ ≤ guar H := by
        conv_rhs => rw [guar, rgSpec_unfold]
        exact le_sup_of_le_left le_sup_right

/-- A piece padded with environment steps is within `guar H` when its step is. -/
theorem piece_le_guar (e : Set (α × α)) (h : a ⊆ H) :
    (iter (ε e) ⨾ π a ⨾ iter (ε e) : C) ≤ guar H :=
  (seq_mono (seq_mono (iter_env_le_guar e H) (step_le_guar h)) (iter_env_le_guar e H)).trans
    ((seq_mono_left (guar_seq_guar H) _).trans (guar_seq_guar H))

end Guar

end RGAlgebra
