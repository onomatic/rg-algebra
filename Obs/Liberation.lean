import Obs.Par

/-!
# Liberation from septraction and coimplication

Septraction and coimplication are span constructions like `∥` and `⊛`, with the legs
rearranged. Over relabellings `f`, `g`, `h` out of observations `δ` of a split state, read as a
part, the whole and the rest:

  `P -⊛ X = ∃_h (f* P ⋒ g* X)`

is what is left of `X` once a `P`-part is taken out (`Cmd.sept`). Over a span `s` it is
`s.fst`, `s.merge`, `s.snd`. Coimplication `P ❀∗ ·` is its right adjoint, the largest command
whose `P`-septraction is within `R` (`Cmd.coimp`). It exists when `P -⊛ ·` preserves magic, the
empty join: `⋒` does not, since abort annihilates magic, so `P` must not abort immediately.

Liberation is the closure of the adjunction, `E_P c = P ❀∗ (P -⊛ c)` (`Cmd.lib`): take a
`P`-part out, and put an arbitrary one back. As a closure it is extensive and idempotent, and
abort is fixed.

When `P` pulls back to the unit of `⋒` and the whole is `δ` itself, septraction is `∃_h` and
coimplication `h*`, so liberation is `h* ∃_h` (`Cmd.lib_unit`): cylindrification along `h`
(`Cmd.cyl`). Its laws come from those of the relabelling:

* modularity for `⋒`, `E(c ⋒ E d) = E c ⋒ E d`, from Frobenius and `h*` commuting with `⋒`;
* modularity for `∥`, `E(c ∥ E d) = E c ∥ E d`, from a relabelling of spans
  (`Span.Cyl`), with Beck–Chevalley for the first projection and the merge.

## Main results

* `Cmd.sept_le_iff` : `P -⊛ X ≤ R ↔ X ≤ P ❀∗ R`, when `P -⊛ ⊥ = ⊥`.
* `Cmd.le_lib`, `Cmd.lib_lib`, `Cmd.lib_top` : liberation is a closure, fixing abort.
* `Cmd.lib_unit` : liberation by a unit for `⋒` is cylindrification.
* `Cmd.cyl_conj`, `Cmd.cyl_par` : modularity of cylindrification for `⋒` and `∥`.
* `Cmd.sept_par` : `P -⊛ (P ⊛ R)` is a weak conjunction over two splits of the same whole
  (`Span.Kernel`), for precision.
-/

namespace Obs

open Set WeakLE

variable {α₁ α₂ α₃ δ : Type*} [Preorder α₁] [Preorder α₂] [Preorder α₃] [Preorder δ]
  [WeakLE δ] {Z₁ : Set α₁} {Z₂ : Set α₂} {Z₃ : Set α₃} {Zδ : Set δ}

namespace Cmd

section Sept

variable (f : Relabel Zδ Z₁) (g : Relabel Zδ Z₂) (h : Relabel Zδ Z₃)

/-- Septraction, `P -⊛ X = ∃_h (f* P ⋒ g* X)`: what is left of `X` once a `P`-part is taken
out. -/
def sept (P : Cmd Z₁) (X : Cmd Z₂) : Cmd Z₃ :=
  push h (pull f P ⋒ pull g X)

/-- Coimplication, `P ❀∗ R`: the largest command whose `P`-septraction is within `R`. -/
def coimp (P : Cmd Z₁) (R : Cmd Z₃) : Cmd Z₂ :=
  sSup {X | sept f g h P X ≤ R}

/-- Liberation, `E_P c = P ❀∗ (P -⊛ c)`. -/
def lib (P : Cmd Z₁) (c : Cmd Z₂) : Cmd Z₂ :=
  coimp f g h P (sept f g h P c)

variable {f g h} {P : Cmd Z₁}

theorem sept_mono {X X' : Cmd Z₂} (hX : X ≤ X') : sept f g h P X ≤ sept f g h P X' :=
  (gc_push_pull _).monotone_l (conj_mono le_rfl ((gc_push_pull _).monotone_u hX))

/-- Septraction distributes over nonempty joins. -/
theorem sept_sSup {S : Set (Cmd Z₂)} (hS : S.Nonempty) :
    sept f g h P (sSup S) = sSup (sept f g h P '' S) := by
  rw [sept, pull_sSup _ hS, conj_sSup _ (hS.image _), (gc_push_pull _).l_sSup, iSup_image,
    iSup_image, sSup_image]
  rfl

/-- Coimplication is right adjoint to septraction, when septraction preserves magic. -/
theorem sept_le_iff (hP : sept f g h P ⊥ = ⊥) {X : Cmd Z₂} {R : Cmd Z₃} :
    sept f g h P X ≤ R ↔ X ≤ coimp f g h P R := by
  refine ⟨fun hX => le_sSup hX, fun hX => (sept_mono hX).trans ?_⟩
  rcases {X | sept f g h P X ≤ R}.eq_empty_or_nonempty with he | hne
  · rw [coimp, he, sSup_empty, hP]
    exact bot_le
  · rw [coimp, sept_sSup hne]
    exact sSup_le (forall_mem_image.mpr fun _ hY => hY)

theorem gc_sept_coimp (hP : sept f g h P ⊥ = ⊥) :
    GaloisConnection (sept f g h P) (coimp f g h P) :=
  fun _ _ => sept_le_iff hP

variable (hP : sept f g h P ⊥ = ⊥)
include hP

/-- Liberation is extensive. -/
theorem le_lib (c : Cmd Z₂) : c ≤ lib f g h P c :=
  (gc_sept_coimp hP).le_u_l c

theorem lib_mono {c d : Cmd Z₂} (hcd : c ≤ d) : lib f g h P c ≤ lib f g h P d :=
  (gc_sept_coimp hP).monotone_u (sept_mono hcd)

/-- Liberation is idempotent. -/
theorem lib_lib (c : Cmd Z₂) : lib f g h P (lib f g h P c) = lib f g h P c := by
  rw [lib, lib, (gc_sept_coimp hP).l_u_l_eq_l]

/-- Liberation fixes abort. -/
theorem lib_top : lib f g h P ⊤ = ⊤ :=
  top_unique (le_lib hP ⊤)

end Sept

/-! ### Cylindrification -/

section Cyl

variable {β : Type*} [Preorder β] {Zβ : Set β}

/-- Cylindrification along a relabelling: `π* ∃_π`. -/
def cyl (π : Relabel Zδ Zβ) (c : Cmd Zδ) : Cmd Zδ :=
  pull π (push π c)

/-- Septraction by a part that pulls back to the unit of `⋒`, out of the whole itself, is
`∃_h`. -/
theorem sept_unit {f : Relabel Zδ Z₁} {h : Relabel Zδ Zβ} {P : Cmd Z₁}
    (hU : ∀ Y, pull f P ⋒ Y = Y) (X : Cmd Zδ) : sept f (.id Zδ) h P X = push h X := by
  rw [sept, pull_id, hU]

/-- So its coimplication is `h*`, and liberation is cylindrification along `h`. -/
theorem coimp_unit {f : Relabel Zδ Z₁} {h : Relabel Zδ Zβ} {P : Cmd Z₁}
    (hU : ∀ Y, pull f P ⋒ Y = Y) (R : Cmd Zβ) : coimp f (.id Zδ) h P R = pull h R :=
  le_antisymm
    (sSup_le fun X hX => (gc_push_pull h X R).mp (by rwa [mem_ofPred_eq, sept_unit hU] at hX))
    (le_sSup (by rw [mem_ofPred_eq, sept_unit hU]; exact (gc_push_pull h).l_u_le R))

theorem lib_unit {f : Relabel Zδ Z₁} {h : Relabel Zδ Zβ} {P : Cmd Z₁}
    (hU : ∀ Y, pull f P ⋒ Y = Y) (c : Cmd Zδ) : lib f (.id Zδ) h P c = cyl h c := by
  rw [lib, coimp_unit hU, sept_unit hU, cyl]

theorem sept_unit_bot {f : Relabel Zδ Z₁} {h : Relabel Zδ Zβ} {P : Cmd Z₁}
    (hU : ∀ Y, pull f P ⋒ Y = Y) : sept f (.id Zδ) h P ⊥ = ⊥ := by
  rw [sept_unit hU, (gc_push_pull h).l_bot]

omit [WeakLE δ] in
/-- Cylindrification preserves magic when `π*` does. -/
theorem cyl_bot {π : Relabel Zδ Zβ} (hπ : pull π ⊥ = ⊥) : cyl π ⊥ = ⊥ := by
  rw [cyl, (gc_push_pull π).l_bot, hπ]

variable [WeakLE β] {π : Relabel Zδ Zβ}

/-- Modularity for `⋒`: `E(c ⋒ E d) = E c ⋒ E d`. -/
theorem cyl_conj (hl : π.Lifts) (hc : WLift π wle wle) (c d : Cmd Zδ) :
    cyl π (c ⋒ cyl π d) = cyl π c ⋒ cyl π d := by
  rw [cyl, cyl, cyl, push_conj_pull hl, pull_conj π hl.resp hc]

end Cyl

end Cmd

/-! ### Cylindrification of a span -/

section Span

variable {α α' δ' : Type*} [Preorder α] [Preorder α'] [Preorder δ'] [WeakLE δ']
  {Z : Set α} {Z' : Set α'} {Zδ' : Set δ'}

/-- A relabelling `π` of threads, extended to pairs (`pair`) so that it commutes with the legs
of spans `s` and `s'`. The squares for the first projection and the merge have Beck–Chevalley,
`pair` has the lifting conditions for Frobenius, and `pair*` commutes with `⋒`. -/
structure Span.Cyl (s : Span Z Zδ) (s' : Span Z' Zδ') (π : Relabel Z Z') where
  /-- The relabelling of pairs. -/
  pair : Relabel Zδ Zδ'
  fst (p : δ) : π (s.fst p) = s'.fst (pair p)
  snd (p : δ) : π (s.snd p) = s'.snd (pair p)
  merge (p : δ) : π (s.merge p) = s'.merge (pair p)
  bc_fst : BeckChevalley π s'.fst pair s.fst
  bc_merge : BeckChevalley s'.merge π s.merge pair
  lifts : pair.Lifts
  wlift : WLift pair wle wle

namespace Cmd

variable {s : Span Z Zδ} {s' : Span Z' Zδ'} {π : Relabel Z Z'}

/-- `∃_π (c ∥ π* e) = ∃_π c ∥ e`. -/
theorem push_par (k : s.Cyl s' π) (c : Cmd Z) (e : Cmd Z') :
    push π (par s c (pull π e)) = par s' (push π c) e := by
  rw [par, par, ← push_comp, push_congr (f := π.comp s.merge) (g := s'.merge.comp k.pair)
    k.merge, push_comp, ← pull_comp, pull_congr (f := π.comp s.snd) (g := s'.snd.comp k.pair)
    k.snd, pull_comp, push_conj_pull k.lifts, pull_push k.fst k.bc_fst]

/-- `π* (c ∥ d) = π* c ∥ π* d`. -/
theorem pull_par (k : s.Cyl s' π) (c d : Cmd Z') :
    pull π (par s' c d) = par s (pull π c) (pull π d) := by
  rw [par, par, pull_push (fun p => (k.merge p).symm) k.bc_merge,
    pull_conj _ k.lifts.resp k.wlift, ← pull_comp, ← pull_comp, ← pull_comp, ← pull_comp,
    pull_congr (f := s'.fst.comp k.pair) (g := π.comp s.fst) fun p => (k.fst p).symm,
    pull_congr (f := s'.snd.comp k.pair) (g := π.comp s.snd) fun p => (k.snd p).symm]

/-- Modularity for `∥`: `E(c ∥ E d) = E c ∥ E d`. -/
theorem cyl_par (k : s.Cyl s' π) (c d : Cmd Z) :
    cyl π (par s c (cyl π d)) = par s (cyl π c) (cyl π d) := by
  rw [cyl, cyl, cyl, push_par k, pull_par k]

end Cmd

/-! ### Septraction of a separating conjunction -/

variable {κ : Type*} [Preorder κ] [WeakLE κ] {Zκ : Set κ}

/-- The kernel pair of a span's merge: two pairs of threads with the same merge. The square has
Beck–Chevalley, `left` has the lifting conditions for Frobenius, and `right*` commutes with
`⋒`. -/
structure Span.Kernel (s : Span Z Zδ) (Zκ : Set κ) where
  /-- The first pair. -/
  left : Relabel Zκ Zδ
  /-- The second pair. -/
  right : Relabel Zκ Zδ
  square (p : κ) : s.merge (right p) = s.merge (left p)
  bc : BeckChevalley s.merge s.merge left right
  lifts : left.Lifts
  resp ⦃x y : κ⦄ : wle x y → wle (right x) (right y)
  wlift : WLift right wle wle

namespace Cmd

/-- Taking a `P`-part out of `P ⊛ R` is a weak conjunction over two splits of the same whole:
a `P`-part and an `R`-remainder on the right, a `P`-part on the left, and what is left is the
left remainder. -/
theorem sept_par {s : Span Z Zδ} (k : s.Kernel Zκ) (P R : Cmd Z) :
    sept s.fst s.merge s.snd P (par s P R) = push (s.snd.comp k.left)
      (pull (s.fst.comp k.right) P ⋒ pull (s.snd.comp k.right) R ⋒ pull (s.fst.comp k.left) P) := by
  rw [sept, par, pull_push k.square k.bc, conj_comm, ← push_conj_pull k.lifts, ← push_comp,
    pull_conj _ k.resp k.wlift]
  rfl

end Cmd

end Span

end Obs
