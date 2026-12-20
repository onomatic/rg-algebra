import RGAlgebra.Comp

/-!
# Loops as iteration of matrices of programs

When abort annihilates (`AbortSeq`), programs returning `β` form a completely distributive
lattice, componentwise (`Comp.instCompletelyDistribLattice`): keeping the runs that never finish
preserves meets (`sInf_seq_bot`), so the meet of programs is again one.

A `KEnd C ι` is a program from each index to the indices, a matrix of commands whose rows are
programs. With Kleisli composition as `⨾` and `pure` as `nil` they form a sequential algebra
(`KEnd.instSeqAlgebra`) in which abort annihilates: the monad laws are the monoid laws, and
bind distributes over choice. Plain matrices of commands would not do, as their identity
fails on the right: its zero entries are magic, and `c ⨾ ⊥ ≠ ⊥`. A family of predicates, one
for each index, is a test, the diagonal matrix of tests (`KEnd.instSeqTests`), and a Hoare
triple there is a family of triples of programs (`KEnd.htriple_iff`).

A loop `Comp.loop f b`, with body `f : β → Comp C (β ⊕ γ)` that continues with a new value or
exits with a result, iterates the matrix `Comp.body f` over `β ⊕ γ`, which runs `f` from a value
and nothing from a result, and keeps the runs that exit (`Comp.exits`):

    loop f b = iter (body f) (inl b) >>= exits.

The value carried between iterations is an index, not part of the state. So the loop is the
ω-iteration of the algebra, and its rules come from those of `iter`:

* unfolding (`Comp.loop_unfold`), from `iter_unfold`;
* refinement (`Comp.loop_le`): a loop refines a family `S` indexed by the carried value when
  one iteration followed by `S` refines `S`, by `fiter_induct`, and `S` allows the infinitely
  iterating runs, the `infiter` part of `iter_isolate`;
* a variant (`Comp.loop_le_of_wf`, `Comp.loop_div_eq_bot_of_wf`): when every iteration that
  continues does so with a smaller value, the infinitely iterating runs diverge within an
  iteration, so the side condition goes, and a loop whose body always returns always exits;
* invariants (`Comp.triple_loop`): a family of invariants, one for each carried value, is an
  invariant of the matrix, so of its iteration (`HTriple.iter`). Runs that never return satisfy
  every triple, so no variant is needed;
* bounds on runs (`Comp.loop_run_le_of_wf`): with a variant, a loop runs within any command that
  absorbs itself, includes stopping, and bounds each iteration, such as `terminate`.

Lean's `while` and `repeat` over programs are these loops (`Comp.instForInLoop`, with
`Comp.forIn_loop_unfold`): the greatest solution of their unfolding (`Comp.le_loop`), where
Lean's own definition, for any monad, is only some solution, chosen without saying which. Code
written for any monad has Lean's own loops built in; over programs they unfold
(`Comp.instMonadTail`), so they are below the loops of programs (`Comp.leanLoop_le`), and meet
whatever those meet. Loops under transformers are in `RGAlgebra.GreatestLoop`.

A map of command algebras carries matrices along it, row by row (`Comp.KEnd.mapHom`), so
carrying a loop along it gives at most the loop of the carried body (`Comp.map_loop_le`,
`Comp.map_forIn_le`), and exactly that when the map preserves meets (`Comp.map_loop`), from
`SeqHom.map_iter`.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests

set_option linter.unusedSectionVars false

namespace Comp

variable {C : Type*} [SeqAlgebra C] {β γ : Type}

@[gcongr]
theorem bind_mono {m m' : Comp C β} (hm : m ≤ m') {k k' : β → Comp C γ} (hk : ∀ b, k b ≤ k' b) :
    m >>= k ≤ m' >>= k' :=
  ⟨sup_le_sup hm.1 (iSup_mono fun b => seq_mono (hm.2 b) (hk b).1),
    fun g => sup_le_sup hm.1 (iSup_mono fun b => seq_mono (hm.2 b) ((hk b).2 g))⟩

theorem cmd_bind_div (c : C) (k : Unit → Comp C γ) : (cmd c >>= k).div = c ⨾ (k ()).div := by
  change c ⨾ ⊥ ⊔ ⨆ u : Unit, c ⨾ (k u).div = _
  rw [iSup_unique]
  exact sup_eq_right.mpr (seq_mono_right c bot_le)

theorem cmd_bind_ret (c : C) (k : Unit → Comp C γ) (g : γ) :
    (cmd c >>= k).ret g = c ⨾ (k ()).ret g := by
  change c ⨾ ⊥ ⊔ ⨆ u : Unit, c ⨾ (k u).ret g = _
  rw [iSup_unique]
  exact sup_eq_right.mpr (seq_mono_right c bot_le)

theorem cmd_bind_cmd (c d : C) : (cmd c >>= fun _ => cmd d) = cmd (c ⨾ d) :=
  ext (by rw [cmd_bind_div]; exact (SeqAlgebra.seq_assoc c d ⊥).symm) fun _ => cmd_bind_ret _ _ _

theorem cmd_nil : cmd (nil : C) = pure () :=
  ext (nil_seq _) fun u => by
    cases u
    exact (unit_self ()).symm

/-- When `m` and each `k b` always return, so does `m >>= k`. -/
theorem bind_div_eq_bot {m : Comp C β} {k : β → Comp C γ} (hm : m.div = ⊥)
    (hk : ∀ b, (k b).div = ⊥) : (m >>= k).div = ⊥ := by
  rw [bind_div, hm]
  simp only [hk, ret_seq_bot, hm, iSup_bot, sup_bot_eq]

/-! ### The lattice of programs -/

section Lattice

variable [AbortSeq C]

instance : Max (Comp C β) := ⟨choice⟩

instance : Min (Comp C β) where
  min m m' :=
    { div := m.div ⊓ m'.div
      ret := fun b => m.ret b ⊓ m'.ret b
      div_seq_bot := by rw [inf_seq_bot, div_seq_bot, div_seq_bot]
      ret_seq_bot := fun b => by rw [inf_seq_bot, ret_seq_bot, ret_seq_bot] }

instance : SupSet (Comp C β) where
  sSup S :=
    { div := ⨆ m ∈ S, m.div
      ret := fun b => ⨆ m ∈ S, m.ret b
      div_seq_bot := by simp_rw [seq_iSup_left, div_seq_bot]
      ret_seq_bot := fun b => by simp_rw [seq_iSup_left, ret_seq_bot] }

instance : InfSet (Comp C β) where
  sInf S :=
    { div := ⨅ m ∈ S, m.div
      ret := fun b => ⨅ m ∈ S, m.ret b
      div_seq_bot := by simp_rw [iInf_seq_bot, div_seq_bot]
      ret_seq_bot := fun b => by simp_rw [iInf_seq_bot, ret_seq_bot] }

instance : Top (Comp C β) := ⟨⟨⊤, fun _ => ⊤, AbortSeq.top_seq _, fun _ => AbortSeq.top_seq _⟩⟩

instance : Bot (Comp C β) := ⟨⟨⊥, fun _ => ⊥, magic_seq _, fun _ => magic_seq _⟩⟩

/-- The components of a program. -/
def toPair (m : Comp C β) : C × (β → C) := (m.div, m.ret)

theorem toPair_injective : Function.Injective (toPair : Comp C β → C × (β → C)) :=
  fun _ _ h => ext (congrArg Prod.fst h) fun b => congrFun (congrArg Prod.snd h) b

instance : CompleteLattice (Comp C β) :=
  toPair_injective.completeLattice toPair Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun S => by ext <;> simp [toPair, Prod.fst_iSup, Prod.snd_iSup, iSup_apply] <;> rfl)
    (fun S => by ext <;> simp [toPair, Prod.fst_iInf, Prod.snd_iInf, iInf_apply] <;> rfl) rfl rfl

theorem sup_div (m m' : Comp C β) : (m ⊔ m').div = m.div ⊔ m'.div := rfl

theorem sup_ret (m m' : Comp C β) (b : β) : (m ⊔ m').ret b = m.ret b ⊔ m'.ret b := rfl

theorem bot_div : (⊥ : Comp C β).div = ⊥ := rfl

theorem bot_ret (b : β) : (⊥ : Comp C β).ret b = ⊥ := rfl

theorem top_div : (⊤ : Comp C β).div = ⊤ := rfl

theorem top_ret (b : β) : (⊤ : Comp C β).ret b = ⊤ := rfl

theorem iSup_div {ι : Sort*} (m : ι → Comp C β) : (⨆ i, m i).div = ⨆ i, (m i).div := by
  change ⨆ x ∈ Set.range m, x.div = _
  rw [iSup_range]

theorem iSup_ret {ι : Sort*} (m : ι → Comp C β) (b : β) :
    (⨆ i, m i).ret b = ⨆ i, (m i).ret b := by
  change ⨆ x ∈ Set.range m, x.ret b = _
  rw [iSup_range]

theorem iInf_div {ι : Sort*} (m : ι → Comp C β) : (⨅ i, m i).div = ⨅ i, (m i).div := by
  change ⨅ x ∈ Set.range m, x.div = _
  rw [iInf_range]

theorem iInf_ret {ι : Sort*} (m : ι → Comp C β) (b : β) :
    (⨅ i, m i).ret b = ⨅ i, (m i).ret b := by
  change ⨅ x ∈ Set.range m, x.ret b = _
  rw [iInf_range]

instance instCompletelyDistribLattice : CompletelyDistribLattice (Comp C β) :=
  .ofMinimalAxioms
    { iInf_iSup_eq := fun g => ext (by simp only [iInf_div, iSup_div]; exact iInf_iSup_eq)
        fun b => by simp only [iInf_ret, iSup_ret]; exact iInf_iSup_eq }

theorem iSup_bind {ι : Sort*} (m : ι → Comp C β) (f : β → Comp C γ) :
    (⨆ i, m i) >>= f = ⨆ i, (m i >>= f) := by
  refine ext ?_ fun g => ?_
  · simp only [bind_div, iSup_div, iSup_ret, seq_iSup_left]
    rw [iSup_sup_eq, iSup_comm (ι := β)]
  · simp only [bind_ret, iSup_div, iSup_ret, seq_iSup_left]
    rw [iSup_sup_eq, iSup_comm (ι := β)]

theorem sup_bind (m m' : Comp C β) (f : β → Comp C γ) :
    (m ⊔ m') >>= f = (m >>= f) ⊔ (m' >>= f) := by
  refine ext ?_ fun g => ?_
  · simp only [bind_div, sup_div, sup_ret, seq_sup_left, iSup_sup_eq]
    ac_rfl
  · simp only [bind_ret, sup_div, sup_ret, seq_sup_left, iSup_sup_eq]
    ac_rfl

theorem bind_iSup {ι : Sort*} [Nonempty ι] (m : Comp C β) (k : ι → β → Comp C γ) :
    (m >>= fun b => ⨆ i : ι, k i b) = ⨆ i : ι, (m >>= k i) := by
  refine ext ?_ fun g => ?_
  · simp only [bind_div, iSup_div, seq_iSup_right]
    rw [iSup_comm (ι := β), sup_iSup]
  · simp only [bind_ret, iSup_ret, seq_iSup_right]
    rw [iSup_comm (ι := β), sup_iSup]

/-- Joins of functions into programs are taken pointwise. -/
theorem biSup_apply {α ι : Type*} (S : Set α) (g : α → ι → Comp C β) (i : ι) :
    (⨆ x ∈ S, g x) i = ⨆ x ∈ S, g x i := by
  simp only [iSup_apply]

theorem biInf_apply {α ι : Type*} (S : Set α) (g : α → ι → Comp C β) (i : ι) :
    (⨅ x ∈ S, g x) i = ⨅ x ∈ S, g x i := by
  simp only [iInf_apply]

theorem sSup_apply_bind {ι : Type*} (S : Set (ι → Comp C β)) (i : ι) (f : β → Comp C γ) :
    (sSup S) i >>= f = ⨆ x ∈ S, (x i >>= f) := by
  rw [sSup_apply, iSup_bind, iSup_subtype']

theorem bind_sSup (m : Comp C β) {S : Set (β → Comp C γ)} (hS : S.Nonempty) :
    m >>= sSup S = ⨆ k ∈ S, (m >>= k) := by
  have : Nonempty S := hS.to_subtype
  have h : sSup S = fun b => ⨆ k : S, (k : β → Comp C γ) b := funext fun _ => sSup_apply
  rw [h, bind_iSup (k := fun (k : S) => (k : β → Comp C γ)), iSup_subtype']

theorem bot_bind (f : β → Comp C γ) : (⊥ : Comp C β) >>= f = ⊥ :=
  ext (by simp [bind_div, bot_div, bot_ret]) fun _ => by simp [bind_ret, bot_div, bot_ret]

theorem top_bind (f : β → Comp C γ) : (⊤ : Comp C β) >>= f = ⊤ :=
  ext (top_sup_eq _) fun _ => top_sup_eq _

/-- The runs returning anything, after `m`, followed by magic: the runs of `m` that never
return. -/
theorem bind_bot_ret (m : Comp C β) (g : γ) : (m >>= fun _ => (⊥ : Comp C γ)).ret g = m.div := by
  rw [bind_ret]
  simp only [bot_ret, ret_seq_bot]
  exact sup_eq_left.mpr iSup_const_le

theorem cmd_iSup {ι : Sort*} (c : ι → C) : cmd (⨆ i, c i) = ⨆ i, cmd (c i) :=
  ext ((seq_iSup_left _ _).trans (iSup_div fun i => cmd (c i)).symm) fun u =>
    (iSup_ret (fun i => cmd (c i)) u).symm

/-- The program returning anything, and always returning. -/
def halts : Comp C β where
  div := ⊥
  ret _ := sSup {c : C | c ⨾ ⊥ = ⊥}
  div_seq_bot := magic_seq _
  ret_seq_bot _ := by
    rw [sSup_seq]
    exact iSup₂_eq_bot.mpr fun _ hc => hc

theorem le_halts {m : Comp C β} (hm : m.div = ⊥) : m ≤ halts :=
  ⟨hm.le, fun b => le_sSup ((m.ret_seq_bot b).trans hm)⟩

end Lattice

end Comp

/-! ### Matrices of programs -/

/-- A program from each index to the indices: a matrix of commands whose rows are programs. -/
abbrev KEnd (C : Type*) [SeqAlgebra C] (ι : Type) : Type _ := ι → Comp C ι

namespace KEnd

open Comp

variable {C : Type*} [SeqAlgebra C] [AbortSeq C] {ι : Type}

/-- Matrices of programs under Kleisli composition. -/
instance instSeqAlgebra : SeqAlgebra (KEnd C ι) where
  toCompletelyDistribLattice := inferInstanceAs (CompletelyDistribLattice (ι → Comp C ι))
  seq x y i := x i >>= y
  nil := pure
  seq_assoc x y z := funext fun i => bind_assoc (x i) y z
  nil_seq x := funext fun i => pure_bind i x
  seq_nil x := funext fun i => bind_pure (x i)
  sSup_seq S y := funext fun i =>
    (sSup_apply_bind S i y).trans (biSup_apply S (fun x j => x j >>= y) i).symm
  seq_sSup x S hS := funext fun i =>
    (bind_sSup (x i) hS).trans (biSup_apply S (fun y j => x j >>= y) i).symm

instance : AbortSeq (KEnd C ι) := ⟨fun x => funext fun _ => top_bind x⟩

theorem seq_apply (x y : KEnd C ι) (i : ι) : (x ⨾ y) i = x i >>= y := rfl

theorem nil_apply (i : ι) : (nil : KEnd C ι) i = pure i := rfl

theorem sup_apply (x y : KEnd C ι) (i : ι) : (x ⊔ y) i = x i ⊔ y i := rfl

theorem bot_apply (i : ι) : (⊥ : KEnd C ι) i = ⊥ := rfl

theorem le_iff {x y : KEnd C ι} : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl

/-! ### Families of predicates as tests -/

section Tests

variable {P : Type*} [CompleteBooleanAlgebra P] [SeqTests C P]

theorem test_iSup {ι' : Sort*} (p : ι' → P) : (τ (⨆ j, p j) : C) = ⨆ j, τ (p j) := by
  rw [iSup, test_sSup, iSup_range]

/-- The test of a predicate for each index: the diagonal matrix of tests. -/
def testK (Q : ι → P) : KEnd C ι := fun i => cmd (τ (Q i)) >>= fun _ => pure i

instance instSeqTests : SeqTests (KEnd C ι) (ι → P) where
  test := testK
  test_sSup S := funext fun i => by
    refine Eq.trans ?_ (biSup_apply S testK i).symm
    change cmd (τ ((sSup S : ι → P) i)) >>= (fun _ => pure i) = _
    rw [sSup_apply, test_iSup, cmd_iSup, iSup_bind, iSup_subtype']
    rfl
  test_top := funext fun i => by
    change cmd (τ (⊤ : P)) >>= (fun _ => pure i) = pure i
    rw [test_top, cmd_nil, pure_bind]
  test_seq Q R := funext fun i => by
    change (cmd (τ (Q i)) >>= fun _ => pure i) >>= testK R = cmd (τ (Q i ⊓ R i)) >>= _
    rw [← test_seq, ← cmd_bind_cmd, bind_assoc, bind_assoc]
    simp only [pure_bind]
    rfl

theorem test_seq_apply (I : ι → P) (Y : KEnd C ι) (i : ι) :
    ((τ I : KEnd C ι) ⨾ Y) i = cmd (τ (I i)) >>= fun _ => Y i := by
  change (cmd (τ (I i)) >>= fun _ => pure i) >>= Y = _
  rw [bind_assoc]
  simp only [pure_bind]

theorem test_ret (J : ι → P) (k j : ι) : ((τ J : KEnd C ι) k).ret j = τ (J k) ⨾ unit k j :=
  cmd_bind_ret _ _ _

theorem test_div (J : ι → P) (k : ι) : ((τ J : KEnd C ι) k).div = ⊥ := by
  change (cmd (τ (J k)) >>= fun _ => pure k).div = ⊥
  rw [cmd_bind_div]
  exact le_bot_iff.mp (test_seq_le _ _)

/-- A triple of matrices is a family of triples of programs, one from each index. -/
theorem htriple_iff {I J : ι → P} {Y : KEnd C ι} :
    HTriple I Y J ↔ ∀ i, Triple (I i) (Y i) J := by
  have hR : ∀ i j, ((Y ⨾ (τ J : KEnd C ι)) i).ret j =
      (Y i).div ⊔ ⨆ k, (Y i).ret k ⨾ (τ (J k) ⨾ unit k j) := fun i j => by
    rw [seq_apply, bind_ret]
    simp only [test_ret]
  constructor
  · intro h i j
    have hj := (le_def.mp (le_iff.mp h i)).2 j
    rw [test_seq_apply, cmd_bind_ret, hR] at hj
    refine hj.trans (sup_le ?_ (iSup_le fun k => ?_))
    · rw [← (Y i).div_seq (τ (J j))]
      exact seq_mono_left ((Y i).div_le_ret j) _
    · by_cases hk : j = k
      · subst hk
        rw [unit_self, seq_nil]
      · rw [unit_of_ne hk]
        calc (Y i).ret k ⨾ (τ (J k) ⨾ ⊥) ≤ (Y i).ret k ⨾ ⊥ :=
              seq_mono_right _ (test_seq_le _ _)
          _ = (Y i).div := (Y i).ret_seq_bot k
          _ = (Y i).div ⨾ τ (J j) := ((Y i).div_seq _).symm
          _ ≤ (Y i).ret j ⨾ τ (J j) := seq_mono_left ((Y i).div_le_ret j) _
  · intro h
    refine le_iff.mpr fun i => ⟨?_, fun j => ?_⟩
    · change ((τ I ⨾ Y : KEnd C ι) i).div ≤ ((Y ⨾ τ J : KEnd C ι) i).div
      rw [test_seq_apply, cmd_bind_div, seq_apply, bind_div]
      exact (test_seq_le _ _).trans le_sup_left
    · change ((τ I ⨾ Y : KEnd C ι) i).ret j ≤ ((Y ⨾ τ J : KEnd C ι) i).ret j
      rw [test_seq_apply, cmd_bind_ret, hR]
      refine (h i j).trans (le_sup_of_le_right (le_iSup_of_le j ?_))
      rw [unit_self, seq_nil]

end Tests

end KEnd

/-! ### Loops -/

namespace Comp

variable {C : Type*} [SeqAlgebra C] [AbortSeq C] {β γ : Type}

section Loop

variable (f : β → Comp C (β ⊕ γ))

/-- The body as a matrix over values and results: from a value it runs `f`, and nothing runs
from a result. -/
def body : KEnd C (β ⊕ γ) := Sum.elim f fun _ => ⊥

/-- Keep the runs that exit. -/
def exits : β ⊕ γ → Comp C γ := Sum.elim (fun _ => ⊥) pure

/-- Iterate `f` from `b` until it exits. -/
def loop (b : β) : Comp C γ := iter (body f) (.inl b) >>= exits

/-- Once exited, a loop stays where it is. -/
theorem iter_body_inr (g : γ) : iter (body f) (.inr g) = pure (.inr g) := by
  rw [iter_unfold]
  change pure (.inr g) ⊔ ((⊥ : Comp C (β ⊕ γ)) >>= iter (body f)) = _
  rw [bot_bind, sup_bot_eq]

/-- Nothing iterates forever from an exit. -/
theorem infiter_body_inr (g : γ) : infiter (body f) (.inr g) = ⊥ := by
  rw [infiter_unfold]
  exact bot_bind _

/-- The infinitely iterating runs never return. -/
theorem infiter_body_ret (r r' : β ⊕ γ) :
    (infiter (body f) r).ret r' = (infiter (body f) r).div := by
  have h := congrFun (infiter_seq (C := KEnd C (β ⊕ γ)) (body f) ⊥) r
  calc (infiter (body f) r).ret r' = ((infiter (body f) ⨾ ⊥ : KEnd C (β ⊕ γ)) r).ret r' := by
        rw [h]
    _ = (infiter (body f) r).div := bind_bot_ret (C := C) (infiter (body f) r) r'

/-- A loop runs its body, then either loops again or exits. -/
theorem loop_unfold (b : β) : loop f b = f b >>= Sum.elim (loop f) pure := by
  change iter (body f) (.inl b) >>= exits = _
  rw [iter_unfold]
  change (pure (.inl b) ⊔ (f b >>= iter (body f))) >>= exits = _
  rw [sup_bind, pure_bind, bind_assoc]
  change (⊥ : Comp C γ) ⊔ _ = _
  rw [bot_sup_eq]
  congr 1
  funext r
  cases r with
  | inl b' => rfl
  | inr g =>
    rw [iter_body_inr]
    exact pure_bind _ _

/-- **Coinduction**: a family that one iteration, followed by the family or exiting, allows is
below the loop, the greatest solution of its unfolding. -/
theorem le_loop {S : β → Comp C γ} (hS : ∀ b, S b ≤ f b >>= Sum.elim S pure) (b : β) :
    S b ≤ loop f b := by
  let inr' : γ → Comp C (β ⊕ γ) := fun g => pure (.inr g)
  let X : KEnd C (β ⊕ γ) := Sum.elim (fun b => S b >>= inr') inr'
  have hX : X ≤ iter (body f) := le_iter (KEnd.le_iff.mpr fun r => ?_)
  · calc S b = (S b >>= inr') >>= exits := by
          rw [bind_assoc]
          simp only [inr', pure_bind]
          exact (bind_pure _).symm
      _ ≤ iter (body f) (.inl b) >>= exits := bind_mono (KEnd.le_iff.mp hX (.inl b)) fun _ => le_rfl
  cases r with
  | inl b =>
    change S b >>= inr' ≤ pure (.inl b) ⊔ (f b >>= X)
    refine le_sup_of_le_right ((bind_mono (hS b) fun _ => le_rfl).trans_eq ?_)
    rw [bind_assoc]
    congr 1
    funext r
    cases r with
    | inl b' => rfl
    | inr g => exact pure_bind _ _
  | inr g =>
    change inr' g ≤ pure (.inr g) ⊔ ((⊥ : Comp C (β ⊕ γ)) >>= X)
    exact le_sup_left

/-- Exiting from the first iteration is a run of the loop. -/
theorem exit_le_loop (b : β) (g : γ) : (f b).ret (.inr g) ≤ (loop f b).ret g := by
  rw [loop_unfold f b, bind_ret, iSup_sum]
  refine le_sup_of_le_right (le_sup_of_le_right (le_iSup_of_le g ?_))
  change _ ≤ _ ⨾ unit g g
  rw [unit_self, seq_nil]

/-- An iteration continuing with `b'`, then the loop from `b'`, is a run of the loop. -/
theorem cont_seq_loop_le (b b' : β) (g : γ) :
    (f b).ret (.inl b') ⨾ (loop f b').ret g ≤ (loop f b).ret g := by
  conv_rhs => rw [loop_unfold f b, bind_ret, iSup_sum]
  exact le_sup_of_le_right (le_sup_of_le_left (le_iSup_of_le b' le_rfl))

/-- A loop refines a family `S` when one iteration followed by `S`, or exiting, refines `S`,
and `S` allows the runs that iterate forever. -/
theorem loop_le {S : β → Comp C γ} (hS : ∀ b, f b >>= Sum.elim S pure ≤ S b)
    (hinf : ∀ b, (infiter (body f) (.inl b)).div ≤ (S b).div) (b : β) : loop f b ≤ S b := by
  let inr' : γ → Comp C (β ⊕ γ) := fun g => pure (.inr g)
  let X : KEnd C (β ⊕ γ) := Sum.elim (fun _ => ⊥) inr'
  let T : KEnd C (β ⊕ γ) := Sum.elim (fun b => S b >>= inr') inr'
  have hT : (T : β ⊕ γ → Comp C (β ⊕ γ)) = fun r => Sum.elim S pure r >>= inr' := by
    funext r
    cases r with
    | inl b => rfl
    | inr g => exact (pure_bind g inr').symm
  have hexit : ∀ m : Comp C γ, (m >>= inr') >>= exits = m := fun m => by
    rw [bind_assoc]
    simp only [inr', pure_bind]
    exact bind_pure m
  have hloop : loop f b = (iter (body f) ⨾ X) (.inl b) >>= exits := by
    change iter (body f) (.inl b) >>= exits = (iter (body f) (.inl b) >>= X) >>= exits
    rw [bind_assoc]
    congr 1
    funext r
    cases r with
    | inl b' => exact (bot_bind _).symm
    | inr g => exact (pure_bind _ _).symm
  have hiter : iter (body f) ⨾ X ≤ T := by
    rw [iter_isolate]
    refine sup_le (fiter_induct (KEnd.le_iff.mpr fun r => ?_)) (KEnd.le_iff.mpr fun r => ?_)
    · cases r with
      | inl b =>
        change (⊥ : Comp C (β ⊕ γ)) ⊔ (f b >>= T) ≤ S b >>= inr'
        rw [bot_sup_eq, hT, ← bind_assoc]
        exact bind_mono (hS b) fun _ => le_rfl
      | inr g =>
        change inr' g ⊔ ((⊥ : Comp C (β ⊕ γ)) >>= T) ≤ inr' g
        rw [bot_bind, sup_bot_eq]
    · cases r with
      | inl b =>
        have hd : (infiter (body f) (.inl b)).div ≤ (S b >>= inr').div :=
          (hinf b).trans le_sup_left
        exact le_def.mpr ⟨hd, fun r' => by
          rw [infiter_body_ret]
          exact hd.trans ((S b >>= inr').div_le_ret r')⟩
      | inr g =>
        rw [infiter_body_inr]
        exact bot_le
  rw [hloop, ← hexit (S b)]
  exact bind_mono (KEnd.le_iff.mp hiter (.inl b)) fun _ => le_rfl

/-- When every iteration continues with a smaller value, or diverges, the infinitely iterating
runs diverge within an iteration of any family that one iteration steps to. -/
theorem infiter_body_div_le_of_wf {S : β → Comp C γ} (hS : ∀ b, f b >>= Sum.elim S pure ≤ S b)
    {r : β → β → Prop} (hr : WellFounded r)
    (hdec : ∀ b b', ¬ r b' b → (f b).ret (.inl b') = (f b).div) (b : β) :
    (infiter (body f) (.inl b)).div ≤ (S b).div := by
  refine WellFounded.induction hr
    (C := fun b => (infiter (body f) (.inl b)).div ≤ (S b).div) b fun b ih => ?_
  have hb := (le_def.mp (hS b)).1
  rw [bind_div] at hb
  rw [infiter_unfold]
  change (f b >>= infiter (body f)).div ≤ _
  rw [bind_div]
  refine sup_le (le_sup_left.trans hb) (iSup_le fun x => ?_)
  cases x with
  | inl b' =>
    by_cases h : r b' b
    · exact (seq_mono_right _ (ih b' h)).trans
        ((le_sup_of_le_right (le_iSup_of_le (Sum.inl b') le_rfl)).trans hb)
    · rw [hdec b b' h, div_seq]
      exact le_sup_left.trans hb
  | inr g =>
    rw [infiter_body_inr, bot_div, ret_seq_bot]
    exact le_sup_left.trans hb

/-- With a variant, a loop refines a family that one iteration steps to. -/
theorem loop_le_of_wf {S : β → Comp C γ} (hS : ∀ b, f b >>= Sum.elim S pure ≤ S b)
    {r : β → β → Prop} (hr : WellFounded r)
    (hdec : ∀ b b', ¬ r b' b → (f b).ret (.inl b') = (f b).div) (b : β) : loop f b ≤ S b :=
  loop_le f hS (infiter_body_div_le_of_wf f hS hr hdec) b

/-- With a variant, a loop whose body always returns always exits. -/
theorem loop_div_eq_bot_of_wf (hf : ∀ b, (f b).div = ⊥) {r : β → β → Prop}
    (hr : WellFounded r) (hdec : ∀ b b', ¬ r b' b → (f b).ret (.inl b') = (f b).div)
    (b : β) : (loop f b).div = ⊥ := by
  have hS : ∀ b, f b >>= Sum.elim (fun _ => halts) pure ≤ (halts : Comp C γ) := fun b =>
    le_halts (bind_div_eq_bot (hf b) fun x => by cases x <;> rfl)
  exact le_bot_iff.mp (loop_le_of_wf f hS hr hdec b).1

/-- With a variant, a loop runs within any `c` that absorbs itself, includes stopping at once,
and bounds every iteration: for `terminate`, a loop of terminating iterations terminates. -/
theorem loop_run_le_of_wf {c : C} (hc : c ⨾ c ≤ c) (hn : nil ≤ c) (hf : ∀ b, (f b).run ≤ c)
    {r : β → β → Prop} (hr : WellFounded r)
    (hdec : ∀ b b', ¬ r b' b → (f b).ret (.inl b') = (f b).div) (b : β) : (loop f b).run ≤ c := by
  refine le_within_iff.mp (loop_le_of_wf f (S := fun _ => within c) (fun b => ?_) hr hdec b)
  refine le_within_iff.mpr (run_bind_le hc (hf b) fun x => ?_)
  cases x with
  | inl _ => exact le_within_iff.mp le_rfl
  | inr _ => exact (run_pure _).trans_le hn

/-- A loop of a larger body is larger. -/
theorem loop_mono {f f' : β → Comp C (β ⊕ γ)} (h : ∀ b, f b ≤ f' b) (b : β) :
    loop f b ≤ loop f' b := by
  have hb : body f ≤ body f' := KEnd.le_iff.mpr fun r => by
    cases r with
    | inl b => exact h b
    | inr _ => exact le_rfl
  have hi : iter (body f) ≤ iter (body f') := iter_mono hb
  exact bind_mono (KEnd.le_iff.mp hi (.inl b)) fun _ => le_rfl

end Loop

/-! ### Lean's `while` and `repeat` -/

section LeanLoop

/-- A step of `forIn` as a step of `Comp.loop`: continue with the new value, or exit with the
result. -/
def stepSum : ForInStep γ → γ ⊕ γ
  | .done c => .inr c
  | .yield b => .inl b

/-- The body of `Comp.loop` from the body of a `while` or `repeat` loop. -/
def loopBody (f : Unit → γ → Comp C (ForInStep γ)) (b : γ) : Comp C (γ ⊕ γ) :=
  f () b >>= fun s => pure (stepSum s)

/-- Code for `forInLoop`: programs are not run, but definitions using loops compile. -/
def forInLoopImpl {D : Type*} [SeqAlgebra D] [AbortSeq D] {δ : Type} (l : Lean.Loop) (b : δ)
    (f : Unit → δ → Comp D (ForInStep δ)) : Comp D δ :=
  Lean.Loop.forIn l b f

/-- A `while` or `repeat` loop: `Comp.loop`. -/
@[implemented_by forInLoopImpl]
def forInLoop {D : Type*} [SeqAlgebra D] [AbortSeq D] {δ : Type} (_ : Lean.Loop) (b : δ)
    (f : Unit → δ → Comp D (ForInStep δ)) : Comp D δ :=
  loop (loopBody f) b

/-- Lean's `while` and `repeat` loops over programs are `Comp.loop`, the greatest solution of
their unfolding, keeping the runs that iterate forever. Lean's own `Lean.Loop.forIn`, for any
monad, is only some solution, chosen without saying which. -/
instance (priority := high) instForInLoop : ForIn (Comp C) Lean.Loop Unit where
  forIn := forInLoop

theorem forIn_loop_eq (f : Unit → γ → Comp C (ForInStep γ)) (b : γ) :
    forIn Lean.Loop.mk b f = loop (loopBody f) b :=
  rfl

/-- A `while` or `repeat` loop runs its body, then exits or loops again. -/
theorem forIn_loop_unfold (f : Unit → γ → Comp C (ForInStep γ)) (b : γ) :
    forIn Lean.Loop.mk b f = f () b >>= fun s => match s with
      | .done c => pure c
      | .yield b' => forIn Lean.Loop.mk b' f := by
  rw [forIn_loop_eq, loop_unfold, loopBody, bind_assoc]
  congr 1
  funext s
  cases s <;> exact pure_bind _ _

/-- A `while` or `repeat` loop of a larger body is larger. -/
theorem forIn_loop_mono {f f' : Unit → γ → Comp C (ForInStep γ)} (h : ∀ u b, f u b ≤ f' u b)
    (b : γ) : forIn Lean.Loop.mk b f ≤ forIn Lean.Loop.mk b f' := by
  rw [forIn_loop_eq, forIn_loop_eq]
  exact loop_mono (fun b => bind_mono (h () b) fun _ => le_rfl) b

end LeanLoop

/-! ### Lean's own loop, for any monad -/

section LeanOwnLoop

/-- Programs ordered by refinement, for Lean's order theory: every set of them has a join. -/
instance instCCPO : Lean.Order.CCPO (Comp C β) where
  rel := (· ≤ ·)
  rel_refl := le_rfl
  rel_trans := le_trans
  rel_antisymm := le_antisymm
  has_csup {c} _ := ⟨sSup {x | c x}, fun _ => ⟨fun h _ hz => (le_sSup hz).trans h, sSup_le⟩⟩

/-- So Lean's own loop, for any monad, unfolds over programs (`Lean.Loop.forIn_eq_of_monadTail`):
bind is monotone in what follows. -/
instance instMonadTail : Lean.Order.MonadTail (Comp C) where
  instCCPO _ _ := instCCPO
  bind_mono_right h := bind_mono le_rfl h

/-- **Lean's own loop is below the loop of programs**: it is some solution of the unfolding,
and the loop of programs is the greatest. So code written for any monad, whose `while` and
`repeat` loops are Lean's own, refines the same code with the loops of programs, and whatever
that meets, it meets. -/
theorem leanLoop_le (l : Lean.Loop) (b : γ) (f : Unit → γ → Comp C (ForInStep γ)) :
    Lean.Loop.forIn l b f ≤ forIn Lean.Loop.mk b f := by
  rw [forIn_loop_eq]
  refine le_loop (loopBody f) (S := fun b => Lean.Loop.forIn l b f) (fun b => ?_) b
  rw [Lean.Loop.forIn_eq_of_monadTail, loopBody, bind_assoc]
  refine le_of_eq (congrArg _ (funext fun s => ?_))
  cases s <;> (rw [pure_bind]; rfl)

end LeanOwnLoop

/-! ### Carrying loops along maps of command algebras -/

section Map

variable {D : Type*} [SeqAlgebra D] [AbortSeq D] (h : SeqHom C D)

theorem map_bot : map h (⊥ : Comp C β) = ⊥ :=
  ext h.map_bot fun _ => h.map_bot

theorem map_iSup {ι : Sort*} (m : ι → Comp C β) : map h (⨆ i, m i) = ⨆ i, map h (m i) := by
  refine ext ?_ fun b => ?_
  · change h (⨆ i, m i).div = _
    rw [iSup_div, iSup_div]
    exact h.map_iSup _
  · change h ((⨆ i, m i).ret b) = _
    rw [iSup_ret, iSup_ret]
    exact h.map_iSup _

theorem map_iInf (hinf : ∀ S : Set C, h (sInf S) = ⨅ c ∈ S, h c) {ι : Sort*}
    (m : ι → Comp C β) : map h (⨅ i, m i) = ⨅ i, map h (m i) := by
  have hi : ∀ f : ι → C, h (⨅ i, f i) = ⨅ i, h (f i) := fun f => by
    rw [iInf, hinf, iInf_range]
  refine ext ?_ fun b => ?_
  · change h (⨅ i, m i).div = _
    rw [iInf_div, iInf_div]
    exact hi _
  · change h ((⨅ i, m i).ret b) = _
    rw [iInf_ret, iInf_ret]
    exact hi _

/-- Carrying matrices along a map of command algebras, row by row. -/
def KEnd.mapHom {ι : Type} : SeqHom (KEnd C ι) (KEnd D ι) where
  toFun x i := map h (x i)
  map_sSup' S := funext fun i => by
    refine Eq.trans ?_ (biSup_apply S (fun x j => map h (x j)) i).symm
    change map h ((sSup S : ι → Comp C ι) i) = _
    rw [sSup_apply, map_iSup, iSup_subtype']
  map_seq' x y := funext fun i => map_bind h (x i) y
  map_nil' := funext fun i => map_pure h i

theorem KEnd.mapHom_sInf (hinf : ∀ S : Set C, h (sInf S) = ⨅ c ∈ S, h c) {ι : Type}
    (S : Set (KEnd C ι)) : KEnd.mapHom h (sInf S) = ⨅ x ∈ S, KEnd.mapHom h x := funext fun i => by
  refine Eq.trans ?_ (biInf_apply S (fun x j => map h (x j)) i).symm
  change map h ((sInf S : ι → Comp C ι) i) = _
  rw [sInf_apply, map_iInf h hinf, iInf_subtype']

variable (f : β → Comp C (β ⊕ γ))

theorem mapHom_body : KEnd.mapHom h (body f) = body fun b => map h (f b) := by
  funext r
  cases r with
  | inl _ => rfl
  | inr _ => exact map_bot h

theorem map_loop_eq (b : β) :
    map h (loop f b) = KEnd.mapHom h (iter (body f)) (.inl b) >>= exits := by
  change map h (iter (body f) (.inl b) >>= exits) = _
  rw [map_bind]
  congr 1
  funext r
  cases r with
  | inl _ => exact map_bot h
  | inr g => exact map_pure h g

/-- The lift of a loop is a loop of the lifted body. -/
theorem map_loop_le (b : β) : map h (loop f b) ≤ loop (fun b => map h (f b)) b := by
  rw [map_loop_eq]
  change _ ≤ iter (body fun b => map h (f b)) (.inl b) >>= exits
  rw [← mapHom_body]
  exact bind_mono (KEnd.le_iff.mp ((KEnd.mapHom h).map_iter_le (body f)) (.inl b))
    fun _ => le_rfl

/-- The lift of a `while` or `repeat` loop is at most the loop of the lifted body. -/
theorem map_forIn_le (f : Unit → γ → Comp C (ForInStep γ)) (b : γ) :
    map h (forIn Lean.Loop.mk b f) ≤ forIn Lean.Loop.mk b fun u c => map h (f u c) := by
  rw [forIn_loop_eq, forIn_loop_eq]
  refine (map_loop_le h _ b).trans (le_of_eq (congrArg (loop · b) (funext fun c => ?_)))
  rw [loopBody, map_bind, loopBody]
  simp only [map_pure]

/-! The lift of a program is at most a program built alike from bounds on the lifts of its
parts: the steps of `comp_map_le`. -/

theorem map_bind_le_of {m : Comp C β} {k : β → Comp C γ} {m' : Comp D β} {k' : β → Comp D γ}
    (hm : map h m ≤ m') (hk : ∀ b, map h (k b) ≤ k' b) : map h (m >>= k) ≤ m' >>= k' := by
  rw [map_bind]
  exact bind_mono hm hk

theorem map_pure_le (b : β) : map h (pure b : Comp C β) ≤ pure b :=
  (map_pure h b).le

theorem map_ite_le {c : Prop} [Decidable c] {m m' : Comp C β} {n n' : Comp D β}
    (hm : c → map h m ≤ n) (hm' : ¬c → map h m' ≤ n') :
    map h (if c then m else m') ≤ if c then n else n' := by
  split
  · exact hm ‹_›
  · exact hm' ‹_›

theorem map_forIn_le_of {f : Unit → γ → Comp C (ForInStep γ)}
    {f' : Unit → γ → Comp D (ForInStep γ)} (hf : ∀ u c, map h (f u c) ≤ f' u c) (b : γ) :
    map h (forIn Lean.Loop.mk b f) ≤ forIn Lean.Loop.mk b f' :=
  (map_forIn_le h f b).trans (forIn_loop_mono hf b)

/-- A map of command algebras preserving meets commutes with loops. -/
theorem map_loop (hinf : ∀ S : Set C, h (sInf S) = ⨅ c ∈ S, h c) (b : β) :
    map h (loop f b) = loop (fun b => map h (f b)) b := by
  rw [map_loop_eq, (KEnd.mapHom h).map_iter (KEnd.mapHom_sInf h hinf), mapHom_body]
  rfl

end Map

/-! ### Invariants -/

variable {P : Type*} [CompleteBooleanAlgebra P] [SeqTests C P]

/-- A family of invariants, one for each value carried between iterations: if an iteration
from `I b` continues with `b'` in `I b'` or exits with `g` in `Q g`, then the loop from `I b`
exits in `Q`. -/
theorem triple_loop (f : β → Comp C (β ⊕ γ)) (I : β → P) {Q : γ → P}
    (hf : ∀ b, Triple (I b) (f b) (Sum.elim I Q)) (b : β) : Triple (I b) (loop f b) Q := by
  have hA : HTriple (Sum.elim I Q) (body f) (Sum.elim I Q) := KEnd.htriple_iff.mpr fun
    | .inl b => hf b
    | .inr _ => fun _ => HTriple.magic _ _
  refine (KEnd.htriple_iff.mp hA.iter (.inl b)).bind fun x => ?_
  cases x with
  | inl _ => exact fun _ => HTriple.magic _ _
  | inr g => exact triple_pure Q g

end Comp

/-- `comp_map_le`: carry a lift `Comp.map h` through a program's binds, returns, conditionals
and `while` or `repeat` loops, against a program of the same shape, leaving a goal for each pair
of parts it cannot see into, such as steps. -/
macro "comp_map_le" : tactic => `(tactic| repeat' (first
  | exact le_rfl
  | (dsimp only)
  | exact Comp.map_pure_le _ _
  | (refine Comp.map_forIn_le_of _ (fun _ _ => ?_) _)
  | (refine Comp.map_ite_le _ (fun _ => ?_) (fun _ => ?_))
  | (refine Comp.map_bind_le_of _ ?_ fun _ => ?_)))

end RGAlgebra
