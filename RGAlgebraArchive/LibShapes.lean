import RGAlgebra.GuarPar

/-!
# Liberating presentations

`RGAlgebra.GuarPar` shows that `P ∥ ·` cannot do the blurring that liberation needs: it never
blurs a test, and never forgets whose step a step was. Here liberation is instead computed on
*presentations* of programs, by blurring each step of each run shape, and Hayes's laws are
derived for it from the base algebra, with no axiom about liberation.

A *shape* is a list of atomic steps `atom g r`, each a program and an environment relation,
ending in `nil` (it terminates) or `⊥` (it is stuck). A *presentation* is a family of shapes,
denoting their join. The operators `∥`, `⋒` and `⊓` act on presentations shape by shape: on
shapes of equal length they act step by step, as `par_sync`, `conj_sync` and `inf_sync` say;
otherwise the result is stuck after the shorter one (`nil` synchronises with no step). These
denote the operators on commands (`denF_par`, `denF_conj`, `denF_inf`). The meet needs Hayes's
`AtomicSteps`; the rest needs only `SyncSteps`.

Liberation blurs every relation by cylindrification, `cyl E a`, relating states that `E`
relates to the endpoints of an `a`-step (`E` an equivalence, say "agree except at `x`"). It is
the cylindrification of the cylindric algebra of relations, applied step by step. So the laws
hold shape by shape, and transfer to commands:

* (19) `le_lib` : a presentation is below its liberation;
* (20) `lib_inf` : `E (c ⊓ E d) = E c ⊓ E d`;
* (65) `lib_par`, `lib_conj` : `E (c ⊗ E d) = E c ⊗ E d`;
* `lib_par_blind` : so a thread `X` alongside a remainder `Y` already blind to `x` liberates to
  `blur X ∥ Y`.

(22) is immediate: joins of presentations are unions of families, and liberation acts on each
shape.

Tests are absorbed into the shapes before liberating. A guard after a step splits it into the
part that passes and the part that is stuck (`step_seq_test`). So `x := 3 ; [x = 5]` is
presented as one stuck step and liberates to a blurred stuck step, `π (cyl E a) ⨾ ⊥`
(`lib_guard`). Liberating the guard on its own would instead give `τ (cyl q)`, which passes, and
the program would terminate.

Liberation here is a function of presentations, not of commands. Two presentations of the
same command may liberate differently: compare one shape per run with one per history of `x`,
which keeps data flowing through `x`. Making it a function of commands needs liberation to
respect `≤` between presentations, which is a cancellation property of steps (`ref_tail` in the
downset model). That is not assumed here.

## Main results

* `den_zip` : a step-by-step operator on shapes denotes an operator on commands, given how
  that operator treats `nil` and atomic steps.
* `denF_par`, `denF_conj`, `denF_inf` : presentations compose as their denotations do.
* `le_lib`, `lib_inf`, `lib_par`, `lib_conj`, `lib_par_blind` : Hayes's laws.
* `denF_guard`, `lib_guard` : the guard example.
-/

namespace RGAlgebra.Archive

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

variable {α : Type*}

/-! ### Cylindrification of relations -/

/-- Blur a relation: relate every pair of states related by `E` to the endpoints of a step. -/
def cyl (E : α → α → Prop) (a : Set (α × α)) : Set (α × α) :=
  {p | ∃ q ∈ a, E q.1 p.1 ∧ E q.2 p.2}

section Cyl

variable {E : α → α → Prop} {a b : Set (α × α)}

theorem subset_cyl (hE : Equivalence E) : a ⊆ cyl E a :=
  fun p hp => ⟨p, hp, hE.refl _, hE.refl _⟩

theorem cyl_empty : cyl E ∅ = ∅ := by
  ext p
  simp [cyl]

theorem cyl_union : cyl E (a ∪ b) = cyl E a ∪ cyl E b := by
  ext p
  simp only [cyl, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq | hq, h⟩
    exacts [Or.inl ⟨q, hq, h⟩, Or.inr ⟨q, hq, h⟩]
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    exacts [⟨q, Or.inl hq, h⟩, ⟨q, Or.inr hq, h⟩]

/-- The cylindric-algebra law, for relations. -/
theorem cyl_inter_cyl (hE : Equivalence E) : cyl E (a ∩ cyl E b) = cyl E a ∩ cyl E b := by
  ext p
  constructor
  · rintro ⟨q, ⟨hqa, q', hq'b, h₁', h₂'⟩, h₁, h₂⟩
    exact ⟨⟨q, hqa, h₁, h₂⟩, q', hq'b, hE.trans h₁' h₁, hE.trans h₂' h₂⟩
  · rintro ⟨⟨q, hqa, h₁, h₂⟩, q', hq'b, h₁', h₂'⟩
    exact ⟨q, ⟨hqa, q', hq'b, hE.trans h₁' (hE.symm h₁), hE.trans h₂' (hE.symm h₂)⟩, h₁, h₂⟩

end Cyl

/-! ### Shapes -/

/-- An atomic step: its program and environment relations. -/
abbrev Atom (α : Type*) := Set (α × α) × Set (α × α)

/-- A run shape: a list of atomic steps, then termination (`term = true`) or stuck. -/
structure Shape (α : Type*) where
  steps : List (Atom α)
  term : Bool

/-- Two atomic steps in parallel (`atom_par_atom`). -/
def parA (p q : Atom α) : Atom α := ((p.1 ∩ q.2) ∪ (q.1 ∩ p.2), p.2 ∩ q.2)

/-- Two atomic steps in conjunction, or met (`atom_conj_atom`, `AtomicSteps.atom_inf`). -/
def meetA (p q : Atom α) : Atom α := (p.1 ∩ q.1, p.2 ∩ q.2)

/-- Combine two shapes step by step; stuck after the shorter one, unless both terminate
together. -/
def Shape.zip (f : Atom α → Atom α → Atom α) (s t : Shape α) : Shape α :=
  ⟨List.zipWith f s.steps t.steps, s.term && t.term && decide (s.steps.length = t.steps.length)⟩

/-- The shape that is stuck at once. -/
def Shape.stuck : Shape α := ⟨[], false⟩

/-- Blur every relation of a shape. -/
def Shape.blur (E : α → α → Prop) (s : Shape α) : Shape α :=
  ⟨s.steps.map fun p => (cyl E p.1, cyl E p.2), s.term⟩

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- The command a list of steps denotes, ending in `nil` or `⊥`. -/
def denL : List (Atom α) → Bool → C
  | [], true => nil
  | [], false => ⊥
  | p :: l, b => atom p.1 p.2 ⨾ denL l b

/-- The command a shape denotes. -/
def Shape.den (s : Shape α) : C := denL s.steps s.term

/-- The command a presentation denotes: the join of its shapes. -/
def denF {ι : Type*} (F : ι → Shape α) : C := ⨆ i, (F i).den

theorem bot_eq_atom_seq : (⊥ : C) = atom (∅ : Set (α × α)) ∅ ⨾ ⊥ := by
  rw [atom_empty_empty, magic_seq]

/-- An operator acting step by step on shapes denotes an operator on commands, given that
`nil` synchronises only with `nil`, and steps synchronise by `f`, which keeps `⊥`. -/
theorem den_zip {op : C → C → C} {f : Atom α → Atom α → Atom α}
    (hnn : op nil nil = nil)
    (hna : ∀ g r c, op nil (atom g r ⨾ c) = ⊥) (han : ∀ g r c, op (atom g r ⨾ c) nil = ⊥)
    (hs : ∀ p q c d, op (atom p.1 p.2 ⨾ c) (atom q.1 q.2 ⨾ d) =
      atom (f p q).1 (f p q).2 ⨾ op c d)
    (hl : ∀ q, f (∅, ∅) q = (∅, ∅)) (hr : ∀ p, f p (∅, ∅) = (∅, ∅)) (s t : Shape α) :
    (s.zip f t).den = op (s.den : C) t.den := by
  have hbx : ∀ (g r : Set (α × α)) (c : C), op ⊥ (atom g r ⨾ c) = ⊥ := fun g r c => by
    have := hs (∅, ∅) (g, r) ⊥ c
    rw [hl] at this
    dsimp only at this
    rwa [← bot_eq_atom_seq, atom_empty_empty, magic_seq] at this
  have hxb : ∀ (g r : Set (α × α)) (c : C), op (atom g r ⨾ c) ⊥ = ⊥ := fun g r c => by
    have := hs (g, r) (∅, ∅) c ⊥
    rw [hr] at this
    dsimp only at this
    rwa [← bot_eq_atom_seq, atom_empty_empty, magic_seq] at this
  have hbn : op ⊥ nil = ⊥ := by
    have := han ∅ ∅ (⊥ : C)
    rwa [← bot_eq_atom_seq] at this
  have hnb : op nil ⊥ = ⊥ := by
    have := hna ∅ ∅ (⊥ : C)
    rwa [← bot_eq_atom_seq] at this
  have hbb : op ⊥ ⊥ = ⊥ := by
    have := hbx ∅ ∅ (⊥ : C)
    rwa [← bot_eq_atom_seq] at this
  obtain ⟨l₁, b₁⟩ := s
  obtain ⟨l₂, b₂⟩ := t
  simp only [Shape.zip, Shape.den]
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => cases b₁ <;> cases b₂ <;> simp [denL, hnn, hbn, hnb, hbb]
    | cons q l₂ => cases b₁ <;> simp [denL, hna, hbx]
  | cons p l₁ ih =>
    cases l₂ with
    | nil => cases b₂ <;> simp [denL, han, hxb]
    | cons q l₂ =>
      simp only [List.zipWith_cons_cons, denL, List.length_cons, Nat.add_right_cancel_iff]
      rw [ih, hs]

/-! ### Presentations compose as their denotations do -/

section Zip

variable {op : C → C → C} {f : Atom α → Atom α → Atom α}
  (hden : ∀ s t : Shape α, (s.zip f t).den = op (s.den : C) t.den)
  (hsup : ∀ (a : C) (S : Set C), S.Nonempty → op a (sSup S) = ⨆ d ∈ S, op a d)

include hsup in
theorem op_iSup (a : C) {ν : Type*} [Nonempty ν] (g : ν → C) :
    op a (⨆ k, g k) = ⨆ k, op a (g k) := by
  rw [iSup, hsup a _ (Set.range_nonempty g), iSup_range]

include hden hsup in
/-- Stuck at once, alongside anything, is stuck. -/
theorem op_bot_denF {ν : Type*} (H : ν → Shape α) : op ⊥ (denF H : C) = ⊥ := by
  have hstuck : ∀ t : Shape α, (Shape.stuck.zip f t).den = (⊥ : C) := fun t => by
    simp [Shape.zip, Shape.stuck, Shape.den, denL]
  have hst : (Shape.stuck.den : C) = ⊥ := rfl
  rcases isEmpty_or_nonempty ν with hν | hν
  · rw [denF, iSup_of_empty, ← hst, ← hden, hstuck]
    rfl
  · rw [denF, op_iSup hsup]
    exact iSup_eq_bot.mpr fun k => by rw [← hst, ← hden, hstuck]; rfl

include hden hsup in
/-- A presentation operator built from a step-by-step operator on shapes denotes the
operator on commands, if that operator is commutative and distributes over nonempty joins. -/
theorem denF_zip (hcomm : ∀ a b : C, op a b = op b a) {ι κ : Type*} (F : ι → Shape α)
    (G : κ → Shape α) :
    denF (fun i : ι × κ => (F i.1).zip f (G i.2)) = op (denF F : C) (denF G) := by
  have hF : (denF F : C) = ⨆ i, (F i).den := rfl
  have hG : (denF G : C) = ⨆ k, (G k).den := rfl
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [hF, iSup_of_empty, op_bot_denF hden hsup, denF, iSup_of_empty]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [hG, iSup_of_empty, hcomm, op_bot_denF hden hsup, denF, iSup_of_empty]
  rw [denF, hF, hcomm, op_iSup hsup, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [hcomm, hG, op_iSup hsup]
  exact iSup_congr fun k => hden _ _

end Zip

/-- Presentations in parallel. -/
def parF {ι κ : Type*} (F : ι → Shape α) (G : κ → Shape α) : ι × κ → Shape α :=
  fun i => (F i.1).zip parA (G i.2)

/-- Presentations in conjunction, or met. -/
def meetF {ι κ : Type*} (F : ι → Shape α) (G : κ → Shape α) : ι × κ → Shape α :=
  fun i => (F i.1).zip meetA (G i.2)

theorem parA_empty_left (q : Atom α) : parA (∅, ∅) q = (∅, ∅) := by simp [parA]
theorem parA_empty_right (p : Atom α) : parA p (∅, ∅) = (∅, ∅) := by simp [parA]
theorem meetA_empty_left (q : Atom α) : meetA (∅, ∅) q = (∅, ∅) := by simp [meetA]
theorem meetA_empty_right (p : Atom α) : meetA p (∅, ∅) = (∅, ∅) := by simp [meetA]

theorem den_par (s t : Shape α) : (s.zip parA t).den = (s.den : C) ∥ t.den :=
  den_zip par_nil_nil nil_par_atom (fun g r c => by rw [par_comm, nil_par_atom])
    (fun p q c d => by rw [atom_par_sync, atom_par_atom]; rfl)
    parA_empty_left parA_empty_right s t

theorem den_conj (s t : Shape α) : (s.zip meetA t).den = (s.den : C) ⋒ t.den :=
  den_zip conj_nil_nil nil_conj_atom (fun g r c => by rw [conj_comm, nil_conj_atom])
    (fun p q c d => by rw [atom_conj_sync, atom_conj_atom]; rfl)
    meetA_empty_left meetA_empty_right s t

theorem denF_par {ι κ : Type*} (F : ι → Shape α) (G : κ → Shape α) :
    (denF (parF F G) : C) = denF F ∥ denF G :=
  denF_zip den_par (fun a _ h => par_sSup a h) par_comm F G

theorem denF_conj {ι κ : Type*} (F : ι → Shape α) (G : κ → Shape α) :
    (denF (meetF F G) : C) = denF F ⋒ denF G :=
  denF_zip den_conj (fun a _ h => conj_sSup a h) conj_comm F G

section Meet

variable [AtomicSteps C α]

theorem den_inf (s t : Shape α) : (s.zip meetA t).den = (s.den : C) ⊓ t.den :=
  den_zip (inf_idem _) AtomicSteps.nil_inf_atom
    (fun g r c => by rw [inf_comm, AtomicSteps.nil_inf_atom])
    (fun p q c d => by rw [AtomicSteps.inf_sync, AtomicSteps.atom_inf]; rfl)
    meetA_empty_left meetA_empty_right s t

theorem denF_inf {ι κ : Type*} (F : ι → Shape α) (G : κ → Shape α) :
    (denF (meetF F G) : C) = denF F ⊓ denF G :=
  denF_zip den_inf (fun _ _ _ => inf_sSup_eq) inf_comm F G

end Meet

/-! ### Liberation -/

section Lib

variable {E : α → α → Prop} (hE : Equivalence E)
include hE

/-- (19) A shape is below its blur. -/
theorem den_le_blur (s : Shape α) : (s.den : C) ≤ (s.blur E).den := by
  obtain ⟨l, b⟩ := s
  simp only [Shape.blur, Shape.den]
  induction l with
  | nil => exact le_rfl
  | cons p l ih => exact seq_mono (atom_mono (subset_cyl hE) (subset_cyl hE)) ih

/-- (19) A presentation is below its liberation. -/
theorem le_lib {ι : Type*} (F : ι → Shape α) :
    (denF F : C) ≤ denF (fun i => (F i).blur E) :=
  iSup_mono fun i => den_le_blur hE (F i)

omit hE in
/-- Blurring commutes with a step-by-step operator that commutes with blurring steps. -/
theorem blur_zip {f : Atom α → Atom α → Atom α}
    (hf : ∀ p q : Atom α,
      (cyl E (f p (cyl E q.1, cyl E q.2)).1, cyl E (f p (cyl E q.1, cyl E q.2)).2) =
        f (cyl E p.1, cyl E p.2) (cyl E q.1, cyl E q.2)) (s t : Shape α) :
    (s.zip f (t.blur E)).blur E = (s.blur E).zip f (t.blur E) := by
  obtain ⟨l₁, b₁⟩ := s
  obtain ⟨l₂, b₂⟩ := t
  simp only [Shape.zip, Shape.blur, List.length_map, Shape.mk.injEq, and_true]
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons p l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons q l₂ =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
      exact ⟨hf p q, ih l₂⟩

theorem blur_parA (p q : Atom α) :
    (cyl E (parA p (cyl E q.1, cyl E q.2)).1, cyl E (parA p (cyl E q.1, cyl E q.2)).2) =
      parA (cyl E p.1, cyl E p.2) (cyl E q.1, cyl E q.2) := by
  simp only [parA, cyl_union, cyl_inter_cyl hE, Set.inter_comm _ (cyl E p.2),
    Set.inter_comm (cyl E q.1)]

theorem blur_meetA (p q : Atom α) :
    (cyl E (meetA p (cyl E q.1, cyl E q.2)).1, cyl E (meetA p (cyl E q.1, cyl E q.2)).2) =
      meetA (cyl E p.1, cyl E p.2) (cyl E q.1, cyl E q.2) := by
  simp only [meetA, cyl_inter_cyl hE]

/-- (65) for parallel composition. -/
theorem lib_par {ι κ : Type*} (F : ι → Shape α) (G : κ → Shape α) :
    (denF (fun i => (parF F fun k => (G k).blur E) i |>.blur E) : C) =
      denF (fun i => (F i).blur E) ∥ denF (fun k => (G k).blur E) := by
  rw [← denF_par]
  exact congrArg _ (funext fun i => blur_zip (blur_parA hE) _ _)

/-- (65) for weak conjunction. -/
theorem lib_conj {ι κ : Type*} (F : ι → Shape α) (G : κ → Shape α) :
    (denF (fun i => (meetF F fun k => (G k).blur E) i |>.blur E) : C) =
      denF (fun i => (F i).blur E) ⋒ denF (fun k => (G k).blur E) := by
  rw [← denF_conj]
  exact congrArg _ (funext fun i => blur_zip (blur_meetA hE) _ _)

/-- (20) The cylindric-algebra law. -/
theorem lib_inf [AtomicSteps C α] {ι κ : Type*} (F : ι → Shape α) (G : κ → Shape α) :
    (denF (fun i => (meetF F fun k => (G k).blur E) i |>.blur E) : C) =
      denF (fun i => (F i).blur E) ⊓ denF (fun k => (G k).blur E) := by
  rw [← denF_inf]
  exact congrArg _ (funext fun i => blur_zip (blur_meetA hE) _ _)

/-- A thread alongside a remainder already blind to `x` liberates to the blurred thread
alongside the remainder. -/
theorem lib_par_blind {ι κ : Type*} (F : ι → Shape α) {G : κ → Shape α}
    (hG : ∀ k, (G k).blur E = G k) :
    (denF (fun i => (parF F G i).blur E) : C) = denF (fun i => (F i).blur E) ∥ denF G := by
  have := lib_par (C := C) hE F G
  simp only [hG] at this
  exact this

end Lib

/-! ### A guard after a step -/

/-- A step followed by a guard, presented with the guard absorbed: the part of the step that
passes it terminates, and the rest is stuck. -/
def guardF (a : Set (α × α)) (q : Set α) : Bool → Shape α
  | true => ⟨[({x | x ∈ a ∧ x.2 ∈ q}, ∅)], true⟩
  | false => ⟨[({x | x ∈ a ∧ x.2 ∈ qᶜ}, ∅)], false⟩

theorem denF_guard (a : Set (α × α)) (q : Set α) : (denF (guardF a q) : C) = π a ⨾ τ q := by
  rw [denF, iSup_bool_eq, step_seq_test]
  simp only [guardF, Shape.den, denL, atom_step, seq_nil]

/-- A guard that the step cannot pass leaves a blurred stuck step: liberation does not let
the program complete. -/
theorem lib_guard {E : α → α → Prop} {a : Set (α × α)} {q : Set α} (h : ∀ x ∈ a, x.2 ∉ q) :
    (denF (fun b => (guardF a q b).blur E) : C) = π (cyl E a) ⨾ ⊥ := by
  have hp : {x | x ∈ a ∧ x.2 ∈ q} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => h x hx.1 hx.2
  have hf : {x | x ∈ a ∧ x.2 ∈ qᶜ} = a :=
    Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩
  rw [denF, iSup_bool_eq]
  simp only [guardF, Shape.blur, Shape.den, denL, List.map_cons, List.map_nil, hp, hf,
    cyl_empty, atom_step, seq_nil, step_empty, bot_sup_eq]

end RGAlgebra.Archive
