import RGAlgebra.Wp
import RGAlgebra.CompRepeat
import RGAlgebra.RGSpec

/-!
# Relational weakest preconditions under rely and guarantee

Relations have residuals too: `relResid q t` is what must hold so far for `q` to hold after `t`
(`relResid_comp_subset`). Since `rgt r g` is lax for composition (`rgt_seq`), the relational
residual is a lower bound for the residual of commands: relational predicate transformers are the
command-level ones seen through `rgt`. So each primitive has a rule giving a relational
precondition for a relational postcondition, in the form `rgt r g pre ≤ Comp.wp m post`: a padded
step under a reflexive and transitive rely, residual through `r ○ w ○ r` (`le_wp_pstep`); reading
`f`, the postcondition at the value read (`le_wp_read`); and a checked atomic step
(`le_wp_atomicRelAssert`).

Stability needs no side condition: the rely steps around each step are part of the relation the
postcondition is residuated through. A program meets `spec (fun b => rgt r g (q b))` when the
precondition so computed holds of the identity (`le_spec_of_le_wp_rgt`).

Loops are reduced to a specification of the rest of the loop, for any specifications: with a
variant (`le_wp_loopInv`, `le_wp_loopForIn`), or a variant on the state
(`le_wp_loopForIn_state`), or over a list (`le_wp_forIn`).

The rules for the other constructs, and these again, are stated for any family of relational
specifications with the laws `rg_vcgen` needs (`RGAlgebra.SpecFamily`), so that the tactic
(`RGAlgebra.RGVCGen`) computes through partial specifications as through total ones.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

variable {α : Type*}

/-- What must hold so far for `q` to hold after `t`. -/
def relResid (q t : Set (α × α)) : Set (α × α) := {x | ∀ y, (x.2, y) ∈ t → (x.1, y) ∈ q}

theorem relResid_comp_subset (q t : Set (α × α)) : relResid q t ○ t ⊆ q := by
  rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
  exact hab c hbc

theorem mem_relResid {q t : Set (α × α)} {x : α × α} :
    x ∈ relResid q t ↔ ∀ y, (x.2, y) ∈ t → (x.1, y) ∈ q := Iff.rfl

/-- Residuals compose: what must hold before `a ○ b` is what must hold before `a` for what must
hold before `b`. -/
theorem relResid_comp (q a b : Set (α × α)) : relResid q (a ○ b) = relResid (relResid q b) a := by
  ext ⟨x, y⟩
  simp only [mem_relResid, SetRel.mem_comp]
  constructor
  · intro h z hz w hw
    exact h w ⟨z, hz, hw⟩
  · rintro h w ⟨z, hz, hw⟩
    exact h z hz w hw

/-- Through the identity, nothing changes. -/
theorem relResid_diagonal (q : Set (α × α)) : relResid q (Set.diagonal α) = q := by
  ext ⟨x, y⟩
  simp only [mem_relResid, Set.mem_diagonal_iff]
  exact ⟨fun h => h y rfl, fun h z hz => hz ▸ h⟩

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Forgetting the guarantee. -/
theorem rgt_le_rely_tspec (r g q : Set (α × α)) : (rgt r g q : C) ≤ rely r ⋒ tspec q :=
  (conj_assoc _ _ _).le.trans (guar_conj_le _ _)

/-- The identity and a reflexive relation are within it. -/
theorem diagonal_union_subset_self (t : Set (α × α)) [SetRel.IsRefl t] :
    Set.diagonal α ∪ t ⊆ t :=
  Set.union_subset (diagonal_subset t) subset_rfl

/-- A test relates a state to itself, where it holds. -/
theorem test_le_rgt (p : Set α) (r g : Set (α × α)) :
    (τ p : C) ≤ rgt r g {x | x.2 = x.1 ∧ x.1 ∈ p} := by
  have ht : (τ p : C) ≤ tspec {x : α × α | x.2 = x.1 ∧ x.1 ∈ p} := by
    simpa using test_le_tspec (C := C) {x : α × α | x.2 = x.1 ∧ x.1 ∈ p}
  have hn : (τ p : C) ≤ nil := test_le_nil p
  exact le_conj (le_conj (hn.trans (nil_le_rgSpec _ _)) (hn.trans (nil_le_rgSpec _ _))) ht

namespace Comp

variable {β : Type} {r g : Set (α × α)}

/-- A command below `rgt r g t`: residual through `t`. -/
theorem le_wp_cmd_rgt {d : C} {t : Set (α × α)} (hd : d ≤ rgt r g t) (q : Unit → Set (α × α)) :
    rgt r g (relResid (q ()) t) ≤ wp (cmd d) fun u => rgt r g (q u) :=
  le_wp_cmd ((seq_mono_right _ hd).trans ((rgt_seq _ _ _ _).trans
    (rgt_mono (relResid_comp_subset _ _))))

/-- A padded step, under a reflexive and transitive rely: residual through rely steps, the step,
and rely steps. -/
theorem le_wp_pstep [SetRel.IsRefl r] [SetRel.IsTrans r] {w : Set (α × α)}
    (hg : Set.diagonal α ∪ w ⊆ g) (q : Unit → Set (α × α)) :
    rgt r g (relResid (q ()) (r ○ w ○ r)) ≤
      wp (Comp.pstep (C := C) w) fun u => rgt r g (q u) :=
  le_wp_cmd_rgt (pstep_le_rgt_rely hg) q

/-- One atomic step related by `t a` for its result `a`: a padded step for each result. Where no
step is related, there is no behaviour: what `t` promises is assumed. -/
@[irreducible] noncomputable def atomicRel {γ : Type} (t : γ → Set (α × α)) : Comp C γ :=
  spec fun a => RGAlgebra.pstep (t a)

/-- One atomic step: change the state by `f` and return its value, read in the same step. A
padded step for each result. -/
@[irreducible] noncomputable def atomic {γ : Type} (f : α → γ × α) : Comp C γ :=
  spec fun a => RGAlgebra.pstep {x : α × α | f x.1 = (a, x.2)}

/-- Reading `f`: the postcondition at the value read. -/
theorem le_wp_read [Nonempty β] (f : α → β) (q : β → Set (α × α)) :
    rgt r g {x | x ∈ q (f x.2)} ≤ wp (read (C := C) f) fun b => rgt r g (q b) := by
  rw [read_eq_spec]
  refine le_wp_spec fun b => (seq_mono_right _ (test_le_rgt _ r g)).trans
    ((rgt_seq _ _ _ _).trans (rgt_mono ?_))
  rintro ⟨a, c⟩ ⟨b', hab, hbc, hc⟩
  obtain rfl : c = b' := hbc
  obtain rfl : f c = b := hc
  exact hab

/-- Two threads in parallel, each meeting a relational specification whose rely admits the
environment's and the other's steps, meet the conjunction of their postconditions under the union
of their guarantees. -/
theorem par_le_spec_rgt [InfiniteSync C α] {β₁ β₂ : Type} [Nonempty β₁] [Nonempty β₂]
    {m₁ : Comp C β₁} {m₂ : Comp C β₂} {r₁ r₂ g₁ g₂ : Set (α × α)} {q₁ : β₁ → Set (α × α)}
    {q₂ : β₂ → Set (α × α)} (h₁ : m₁ ≤ spec fun a => rgt r₁ g₁ (q₁ a))
    (h₂ : m₂ ≤ spec fun b => rgt r₂ g₂ (q₂ b)) (hr₁ : r ∪ g₂ ⊆ r₁) (hr₂ : r ∪ g₁ ⊆ r₂) :
    Comp.par m₁ m₂ ≤ spec fun p => rgt r (g₁ ∪ g₂) (q₁ p.1 ∩ q₂ p.2) :=
  par_le_spec h₁ h₂ fun _ _ => (RGAlgebra.par_mono (rgt_mono_rg hr₁ subset_rfl)
    (rgt_mono_rg hr₂ subset_rfl)).trans (rgt_par_rgt_le _ _ _ _ _)

/-- A loop annotated with its specification and a variant. From the start of an iteration at
`b`, the rest of the loop returning `c` meets `S b c`, and every iteration that continues
decreases `v`. The annotation does not change the loop (`loopInv_eq`). -/
def loopInv {γ : Type} (_S : β → γ → C) (_v : β → ℕ) (f : β → Comp C (β ⊕ γ)) (b : β) :
    Comp C γ :=
  loop f b

theorem loopInv_eq {γ : Type} (S : β → γ → C) (v : β → ℕ) (f : β → Comp C (β ⊕ γ)) (b : β) :
    loopInv S v f b = loop f b := rfl

/-- An annotated loop meets its specification when each iteration, followed by the rest of the
loop, does, and the variant decreases. So a precondition for the specification is one for the
loop. -/
theorem le_wp_loopInv {γ : Type} {S : β → γ → C} {v : β → ℕ} {f : β → Comp C (β ⊕ γ)} {b : β}
    {x : C} {Q : γ → C} (hdec : ∀ b b', ¬ v b' < v b → (f b).ret (.inl b') = (f b).div)
    (hbody : ∀ b, f b >>= Sum.elim (fun b => spec (S b)) pure ≤ spec (S b))
    (h : x ≤ wp (spec (S b)) Q) : x ≤ wp (loopInv S v f b) Q :=
  le_wp_of_le_spec (loop_le_of_wf f hbody (measure v).wf hdec b) h

/-- A `for` loop over a list meets a specification family indexed by what is left of the list:
from accumulator `b` with `suf` left, the rest of the loop returning `c` meets `S suf b c`. Each
iteration, at any split of the list, followed by the rest meets it, and so does finishing. No
variant is needed: the list is finite. -/
theorem forIn_le_spec {α γ : Type} {L : List α} {f : α → γ → Comp C (ForInStep γ)}
    {S : List α → γ → γ → C}
    (hstep : ∀ pre a suf b, pre ++ a :: suf = L →
      (f a b >>= fun r => match r with
        | .done b' => pure b'
        | .yield b' => spec (S suf b')) ≤ spec (S (a :: suf) b))
    (hnil : ∀ b, (pure b : Comp C γ) ≤ spec (S [] b)) (b : γ) : forIn L b f ≤ spec (S L b) := by
  suffices h : ∀ pre suf, pre ++ suf = L → ∀ b, forIn suf b f ≤ spec (S suf b) from h [] L rfl b
  intro pre suf
  induction suf generalizing pre with
  | nil =>
    intro _ b
    rw [List.forIn_nil]
    exact hnil b
  | cons a suf ih =>
    intro hL b
    rw [List.forIn_cons]
    refine le_trans (Comp.bind_mono le_rfl fun r => ?_) (hstep pre a suf b hL)
    cases r with
    | done b' => exact le_rfl
    | yield b' => exact ih (pre ++ [a]) (by simp [hL]) b'

/-- So a precondition for the loop's specification is one for the loop. -/
theorem le_wp_forIn {α γ : Type} {L : List α} {f : α → γ → Comp C (ForInStep γ)}
    {S : List α → γ → γ → C} {b : γ} {x : C} {Q : γ → C}
    (hstep : ∀ pre a suf b, pre ++ a :: suf = L →
      (f a b >>= fun r => match r with
        | .done b' => pure b'
        | .yield b' => spec (S suf b')) ≤ spec (S (a :: suf) b))
    (hnil : ∀ b, (pure b : Comp C γ) ≤ spec (S [] b)) (h : x ≤ wp (spec (S L b)) Q) :
    x ≤ wp (forIn L b f) Q :=
  le_wp_of_le_spec (forIn_le_spec hstep hnil b) h

/-- So a precondition for the specification of a `while` or `repeat` loop is one for the loop. -/
theorem le_wp_loopForIn {γ : Type} {f : Unit → γ → Comp C (ForInStep γ)} {S : γ → γ → C}
    {v : γ → ℕ} {b : γ} {x : C} {Q : γ → C}
    (hdec : ∀ b b', ¬ v b' < v b → (f () b).ret (.yield b') = (f () b).div)
    (hstep : ∀ b, (f () b >>= fun r => match r with
        | .done b' => pure b'
        | .yield b' => spec (S b')) ≤ spec (S b))
    (h : x ≤ wp (spec (S b)) Q) : x ≤ wp (forIn Lean.Loop.mk b f) Q :=
  le_wp_of_le_spec (loopForIn_le_spec hdec hstep b) h

/-- A precondition for a larger program is one for the program. -/
theorem le_wp_of_prog_le {γ : Type} {m m' : Comp C γ} (hm : m ≤ m') {x : C} {Q : γ → C}
    (h : x ≤ wp m' Q) : x ≤ wp m Q :=
  h.trans (wp_anti hm Q)

/-! ### Loops with a variant on the state -/

/-- A relational specification whose end states lie in `p` ends in `p`. -/
theorem rgt_seq_test_eq {q : Set (α × α)} {p : Set α} (h : ∀ x ∈ q, x.2 ∈ p) :
    (rgt r g q : C) ⨾ τ p = rgt r g q := by
  have hq : {x | x ∈ q ∧ x.2 ∈ p} = q := Set.ext fun x => ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩
  rw [rgt, ← conj_seq_test, tspec_seq_test, hq]

/-- After a relational specification ending in `p`, asserting `p` changes nothing. -/
theorem rgt_seq_assert {q : Set (α × α)} {p : Set α} (h : ∀ x ∈ q, x.2 ∈ p) :
    (rgt r g q : C) ⨾ assert p = rgt r g q := by
  rw [← rgt_seq_test_eq h, SeqAlgebra.seq_assoc, test_seq_assert, rgt_seq_test_eq h]

/-- One atomic step related by `t a` for its result `a`, once the environment has had its
steps, if `p` holds then; abort if not. The check and the step are one: no environment step
comes between them. -/
@[irreducible] noncomputable def atomicRelAssert {γ : Type} (p : Set α) (t : γ → Set (α × α)) :
    Comp C γ :=
  spec fun a => RGAlgebra.idle ⨾ (assert p ⨾ (π (t a) ⨾ RGAlgebra.idle))

/-- A checked atomic step, under a reflexive and transitive rely: `p` after rely steps, and the
postcondition at each result, residual through rely steps, the step, and rely steps. -/
theorem le_wp_atomicRelAssert {γ : Type} [Nonempty γ] [SetRel.IsRefl r] [SetRel.IsTrans r]
    {p : Set α} {t : γ → Set (α × α)} (hg : ∀ a, Set.diagonal α ∪ t a ⊆ g)
    (q : γ → Set (α × α)) :
    rgt r g {x | (∀ y, (x.2, y) ∈ r → y ∈ p) ∧ ∀ a, x ∈ relResid (q a) (r ○ t a ○ r)} ≤
      wp (atomicRelAssert (C := C) p t) fun a => rgt r g (q a) := by
  unfold atomicRelAssert
  refine le_wp_spec fun a => ?_
  set pre := {x : α × α | (∀ y, (x.2, y) ∈ r → y ∈ p) ∧ ∀ a, x ∈ relResid (q a) (r ○ t a ○ r)}
  have hd : Set.diagonal α ⊆ g := Set.subset_union_left.trans (hg a)
  have h₁ : (rgt r g pre : C) ⨾ RGAlgebra.idle ≤ rgt r g (pre ○ r) :=
    (seq_mono_right _ (idle_le_rgt_rely hd)).trans (rgt_seq _ _ _ _)
  have h₂ : (rgt r g (pre ○ r) : C) ⨾ assert p = rgt r g (pre ○ r) :=
    rgt_seq_assert fun _ ⟨_, hy, hyz⟩ => hy.1 _ hyz
  have h₃ : (π (t a) : C) ⨾ RGAlgebra.idle ≤ rgt r g (r ○ t a ○ r) := by
    refine le_trans ?_ (pstep_le_rgt_rely (hg a))
    calc (π (t a) : C) ⨾ RGAlgebra.idle = nil ⨾ (π (t a) ⨾ RGAlgebra.idle) := (nil_seq _).symm
      _ ≤ RGAlgebra.idle ⨾ (π (t a) ⨾ RGAlgebra.idle) := seq_mono_left nil_le_idle _
      _ = RGAlgebra.pstep (t a) := by rw [RGAlgebra.pstep, SeqAlgebra.seq_assoc]
  calc (rgt r g pre : C) ⨾ (RGAlgebra.idle ⨾ (assert p ⨾ (π (t a) ⨾ RGAlgebra.idle)))
      = ((rgt r g pre : C) ⨾ RGAlgebra.idle) ⨾ assert p ⨾ (π (t a) ⨾ RGAlgebra.idle) := by
        simp only [SeqAlgebra.seq_assoc]
    _ ≤ (rgt r g (pre ○ r) : C) ⨾ assert p ⨾ (π (t a) ⨾ RGAlgebra.idle) :=
        seq_mono_left (seq_mono_left h₁ _) _
    _ ≤ rgt r g (pre ○ r) ⨾ rgt r g (r ○ t a ○ r) := by rw [h₂]; exact seq_mono_right _ h₃
    _ ≤ rgt r g (q a) := (rgt_seq _ _ _ _).trans (rgt_mono ?_)
  rintro ⟨x, z⟩ ⟨y, ⟨y₀, hpre, hy⟩, hz⟩
  obtain ⟨m, ⟨k, hk, hkm⟩, hmz⟩ := hz
  exact hpre.2 a z ⟨m, ⟨k, SetRel.trans (R := r) hy hk, hkm⟩, hmz⟩

theorem seqL_seqL (x y : C) (m : Comp C β) : seqL x (seqL y m) = seqL (x ⨾ y) m :=
  ext (SeqAlgebra.seq_assoc _ _ _).symm fun _ => (SeqAlgebra.seq_assoc _ _ _).symm

/-- A precondition for running `y` first, then `m`. -/
theorem le_wp_seqL {x y : C} {m : Comp C β} {Q : β → C} (h : x ⨾ y ≤ wp m Q) :
    x ≤ wp (seqL y m) Q :=
  le_wp_iff.mpr ((seqL_seqL x y m).trans_le (le_wp_iff.mp h))

/-- Asserting each of a family of predicates covering every state, in turn, asserts nothing. -/
theorem iInf_assert_seq_le {ι : Type*} {p : ι → Set α} (hp : ∀ s, ∃ i, s ∈ p i) (c : C) :
    ⨅ i, assert (p i) ⨾ c ≤ c := by
  have hnil : (nil : C) = ⨆ i, τ (p i) := by
    rw [← test_iSup, show (⨆ i, p i) = ⊤ from
      Set.eq_univ_of_forall fun s => Set.mem_iUnion.mpr (hp s), SeqTests.test_top]
  calc ⨅ i, assert (p i) ⨾ c = nil ⨾ ⨅ i, assert (p i) ⨾ c := (SeqAlgebra.nil_seq _).symm
    _ = ⨆ i, τ (p i) ⨾ ⨅ j, assert (p j) ⨾ c := by rw [hnil, seq_iSup_left]
    _ ≤ ⨆ i, τ (p i) ⨾ (assert (p i) ⨾ c) := iSup_mono fun i => seq_mono_right _ (iInf_le _ i)
    _ = ⨆ i, τ (p i) ⨾ c := by simp_rw [← SeqAlgebra.seq_assoc, test_seq_assert]
    _ ≤ c := iSup_le fun i => (seq_mono_left (test_le_nil _) _).trans_eq (SeqAlgebra.nil_seq _)

theorem iInf_seqL_assert_le {ι : Type*} {p : ι → Set α} (hp : ∀ s, ∃ i, s ∈ p i)
    (m : Comp C β) : ⨅ i, seqL (assert (p i)) m ≤ m :=
  le_def.mpr ⟨(iInf_div _).trans_le (iInf_assert_seq_le hp _),
    fun b => (iInf_ret _ b).trans_le (iInf_assert_seq_le hp _)⟩

/-- A `while` or `repeat` loop whose termination rests on the state: a variant `v` of the
state. From a state where `v` is below `k + 1`, an iteration followed by the rest of the loop
from where `v` is below `k` meets the loop's specification. The rest of the loop is asserted to
start below `k` after the environment's steps too, so the rely must not increase `v`. By
induction on the bound: below `0`, anything goes. -/
theorem loopForIn_le_spec_of_stateVariant {γ : Type} {f : Unit → γ → Comp C (ForInStep γ)}
    {S : γ → γ → C} (v : α → ℕ)
    (hstep : ∀ k b, (f () b >>= fun r => match r with
        | .done b' => pure b'
        | .yield b' => seqL (assert {s | v s < k}) (spec (S b'))) ≤
      seqL (assert {s | v s < k + 1}) (spec (S b)))
    (b : γ) : forIn Lean.Loop.mk b f ≤ spec (S b) := by
  have h : ∀ k b, forIn Lean.Loop.mk b f ≤ seqL (assert {s | v s < k}) (spec (S b)) := by
    intro k
    induction k with
    | zero =>
      intro b
      simp only [Nat.not_lt_zero, Set.ofPred_false, assert_empty]
      refine le_def.mpr ⟨?_, fun _ => ?_⟩ <;>
      · change _ ≤ ⊤ ⨾ _
        rw [AbortSeq.top_seq]
        exact le_top
    | succ k ih =>
      intro b
      rw [forIn_loop_unfold]
      refine (bind_mono le_rfl fun r => ?_).trans (hstep k b)
      cases r with
      | done b' => exact le_rfl
      | yield b' => exact ih b'
  exact (le_iInf fun k => h k b).trans
    (iInf_seqL_assert_le (fun s => ⟨v s + 1, Nat.lt_succ_self (v s)⟩) _)

/-- A variant on the state, for `rg_vcgen`: `⟨v⟩`. -/
structure StateVariant (α : Type*) where
  /-- The variant. -/
  v : α → ℕ

/-- So a precondition for the specification of such a loop is one for the loop. -/
theorem le_wp_loopForIn_state {γ : Type} {f : Unit → γ → Comp C (ForInStep γ)}
    {S : γ → γ → C} {v : α → ℕ} {b : γ} {x : C} {Q : γ → C}
    (hstep : ∀ k b, (f () b >>= fun r => match r with
        | .done b' => pure b'
        | .yield b' => seqL (assert {s | v s < k}) (spec (S b'))) ≤
      seqL (assert {s | v s < k + 1}) (spec (S b)))
    (h : x ≤ wp (spec (S b)) Q) : x ≤ wp (forIn Lean.Loop.mk b f) Q :=
  le_wp_of_le_spec (loopForIn_le_spec_of_stateVariant v hstep b) h

/-! ### Loops with a bound kept as ghost state -/

/-- Asserting each of a family is asserting their union. -/
theorem iInf_assert_seq_le_iUnion {ι : Sort*} (p : ι → Set α) (c : C) :
    ⨅ i, assert (p i) ⨾ c ≤ assert (⋃ i, p i) ⨾ c := by
  rw [le_assert_seq_iff]
  calc τ (⋃ i, p i) ⨾ ⨅ i, assert (p i) ⨾ c = ⨆ i, τ (p i) ⨾ ⨅ j, assert (p j) ⨾ c := by
        rw [show (⋃ i, p i) = ⨆ i, p i from rfl, test_iSup, seq_iSup_left]
    _ ≤ ⨆ i, τ (p i) ⨾ (assert (p i) ⨾ c) := iSup_mono fun i => seq_mono_right _ (iInf_le _ i)
    _ = ⨆ i, τ (p i) ⨾ c := by simp_rw [← SeqAlgebra.seq_assoc, test_seq_assert]
    _ ≤ c := iSup_le fun i => (seq_mono_left (test_le_nil _) _).trans_eq (SeqAlgebra.nil_seq _)

theorem iInf_seqL_assert_le_iUnion {ι : Sort*} (p : ι → Set α) (m : Comp C β) :
    ⨅ i, seqL (assert (p i)) m ≤ seqL (assert (⋃ i, p i)) m :=
  le_def.mpr ⟨(iInf_div _).trans_le (iInf_assert_seq_le_iUnion p _),
    fun b => (iInf_ret _ b).trans_le (iInf_assert_seq_le_iUnion p _)⟩

/-- A program meeting a specification under a hypothesis meets it once the hypothesis is
asserted: where it fails, anything goes. -/
theorem le_seqL_assert_of_imp {φ : Prop} {m m' : Comp C β}
    (h : φ → m ≤ m') : m ≤ seqL (assert {_s : α | φ}) m' := by
  by_cases hφ : φ
  · simp only [hφ, Set.ofPred_true, assert_univ]
    exact (h hφ).trans (le_def.mpr ⟨(SeqAlgebra.nil_seq _).ge, fun _ => (SeqAlgebra.nil_seq _).ge⟩)
  · simp only [hφ, Set.ofPred_false, assert_empty]
    exact le_def.mpr ⟨by change _ ≤ ⊤ ⨾ _; rw [AbortSeq.top_seq]; exact le_top,
      fun _ => by change _ ≤ ⊤ ⨾ _; rw [AbortSeq.top_seq]; exact le_top⟩

/-- So a program meeting a specification under a hypothesis can be replaced by the
specification with the hypothesis asserted first. -/
theorem le_wp_of_imp_le_spec {x : C} {φ : Prop} {m : Comp C β}
    {P Q : β → C} (h : φ → m ≤ spec P) (hP : x ≤ wp (seqL (assert {_s : α | φ}) (spec P)) Q) :
    x ≤ wp m Q :=
  hP.trans (wp_anti (le_seqL_assert_of_imp h) Q)

/-- A `while` or `repeat` loop whose termination rests on a bound kept as ghost state: `J k b`,
the states at bound `k` with loop value `b`. From a state at bound `k`, an iteration followed by
the rest of the loop from a state at a smaller bound meets the loop's specification; so from a
state at any bound, the loop meets it. The bound need not be a function of the state, as a
variant (`loopForIn_le_spec_of_stateVariant`) is. By strong induction on the bound. -/
theorem loopForIn_le_spec_of_bound {γ : Type} {f : Unit → γ → Comp C (ForInStep γ)}
    {S : γ → γ → C} (J : ℕ → γ → Set α)
    (hstep : ∀ k b, (f () b >>= fun r => match r with
        | .done b' => pure b'
        | .yield b' => seqL (assert (⋃ n, ⋃ (_ : n < k), J n b')) (spec (S b'))) ≤
      seqL (assert (J k b)) (spec (S b)))
    (b : γ) : forIn Lean.Loop.mk b f ≤ seqL (assert (⋃ k, J k b)) (spec (S b)) := by
  have h : ∀ k b, forIn Lean.Loop.mk b f ≤ seqL (assert (J k b)) (spec (S b)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro b
      rw [forIn_loop_unfold]
      refine (bind_mono le_rfl fun r => ?_).trans (hstep k b)
      cases r with
      | done b' => exact le_rfl
      | yield b' =>
        refine le_trans (le_iInf fun n => ?_) (iInf_seqL_assert_le_iUnion _ _)
        exact le_trans (le_iInf fun hn => ih n hn b') (iInf_seqL_assert_le_iUnion _ _)
  exact (le_iInf fun k => h k b).trans (iInf_seqL_assert_le_iUnion _ _)

/-- A bound kept as ghost state, for `rg_vcgen`: `⟨J⟩`, with `J k b` the states at bound `k`
with loop value `b`. -/
structure GhostBound (γ α : Type*) where
  /-- The states at each bound, for each loop value. -/
  inv : ℕ → γ → Set α

/-- So a precondition for the specification of such a loop, from a state at some bound, is one
for the loop. -/
theorem le_wp_loopForIn_bound {γ : Type} {f : Unit → γ → Comp C (ForInStep γ)}
    {S : γ → γ → C} {J : ℕ → γ → Set α} {b : γ} {x : C} {Q : γ → C}
    (hstep : ∀ k b, (f () b >>= fun r => match r with
        | .done b' => pure b'
        | .yield b' => seqL (assert (⋃ n, ⋃ (_ : n < k), J n b')) (spec (S b'))) ≤
      seqL (assert (J k b)) (spec (S b)))
    (h : x ≤ wp (seqL (assert (⋃ k, J k b)) (spec (S b))) Q) :
    x ≤ wp (forIn Lean.Loop.mk b f) Q :=
  h.trans (wp_anti (loopForIn_le_spec_of_bound J hstep b) Q)

/-- A program meets relational specifications when its relational weakest precondition holds of
the identity. -/
theorem le_spec_of_le_wp_rgt {m : Comp C β} {Q : β → C} {pre : Set (α × α)}
    (h : rgt r g pre ≤ wp m Q) (hpre : ∀ s, (s, s) ∈ pre) : m ≤ spec Q :=
  le_spec_of_le_wp h (nil_le_rgt hpre)

/-! ### Triples -/

/-- A rely-guarantee triple, encoded with a test: from a state in `p`, under rely `r`, `m` keeps
to `g`, terminates, and ends in `q b` of its result `b`. Running the test and then `m` meets the
specification. -/
def RGTriple (r g : Set (α × α)) (p : Set α) (m : Comp C β) (q : β → Set α) : Prop :=
  seqL (τ p) m ≤ spec fun b => rgt r g {x | x.2 ∈ q b}

variable {p : Set α} {m : Comp C β} {q : β → Set α}

/-- A triple is a test below the weakest precondition. -/
theorem rgTriple_iff_le_wp :
    RGTriple r g p m q ↔ τ p ≤ wp m fun b => rgt r g {x | x.2 ∈ q b} :=
  le_wp_iff.symm

/-- Equivalently, the program meets the specification once the precondition is asserted:
outside `p`, anything may happen. -/
theorem rgTriple_iff_le_assert :
    RGTriple r g p m q ↔ m ≤ seqL (assert p) (spec fun b => rgt r g {x | x.2 ∈ q b}) := by
  rw [RGTriple, le_def, le_def]
  exact ⟨fun ⟨hd, hr⟩ => ⟨le_assert_seq_iff.mpr hd, fun b => le_assert_seq_iff.mpr (hr b)⟩,
    fun ⟨hd, hr⟩ => ⟨le_assert_seq_iff.mp hd, fun b => le_assert_seq_iff.mp (hr b)⟩⟩

/-- Meeting the relational specification with the precondition folded in gives the triple. The
converse fails: the relational form also constrains what happens outside `p`. -/
theorem rgTriple_of_le_spec [Nonempty β]
    (h : m ≤ spec fun b => rgt r g {x | x.1 ∈ p → x.2 ∈ q b}) : RGTriple r g p m q :=
  rgTriple_iff_le_wp.mpr (le_wp_of_le_spec h (le_wp_spec fun _ =>
    (test_seq_rgt _ _ _ _).trans (rgt_mono fun _ hx => hx.1 hx.2)))

end Comp

end RGAlgebra
