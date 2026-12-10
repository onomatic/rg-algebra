import RGAlgebra.DataReif
import RGAlgebra.RelyClose

/-!
# Data refinement with an explicit environment

A block (`RGAlgebra.DataReif`) uses its lens for two things: what is observed, and what the
environment may change, which is the observable part alone (`obsOnly`). That is the setting of an
encapsulated data structure, whose hidden part is its own. A block that runs inside a larger
system is different: a device may change hidden state on its own, and a caller may promise to
leave some of the observable state alone. Here the environment is a relation `E` on the
representation, given separately from the lens (`blockE`), and `block` is the case
`E = obsOnly v` (`block_eq_blockE`).

The refinement statement (`ImplementsE`) then compares the concrete block under its environment
with the abstract block under its own. The proof method is the same as for `Implements`: a
coupling kept at every step (`ImplementsE.of_coupling`), with one new obligation, that each step
of the concrete environment from coupled states is matched by a step of the abstract environment
that keeps the coupling. For a retrieve function, pushing the concrete block forward along it is
enough (`ImplementsE.of_push`, `ImplementsE.of_pull`).

## Main definitions

* `envOf E` : an environment whose steps are in `E`.
* `blockE v E init c` : what can be observed of `c` through `v`, under the environment `E`.
* `ImplementsE`, and `blockCE`, `ImplementsCE` for programs returning values.

## Main results

* `block_eq_blockE`, `implements_iff_implementsE` : blocks are the case `E = obsOnly v`.
* `ImplementsE.env_mono` : a smaller concrete or larger abstract environment keeps it.
* `ImplementsE.of_push`, `ImplementsE.of_pull` : for a retrieve function.
* `ImplementsE.of_coupling` : a coupling kept by both programs and both environments.
* `blockE_le_of_rely_conj`, `blockCE_le_of_rely_conj` : a refinement under the rely of the
  block's environment holds inside the block (`rely_conj_envOf`).
* `blockE_erase_assert` : an assertion the code before it establishes under that rely is erased.
-/

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps StateMaps Optics

universe u

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K]

section Block

variable {σ U : Type}

variable (K) in
/-- An environment whose steps are in `E`. -/
def envOf (E : Set (σ × σ)) : K σ := iter (atom Set.univ E)

omit [StateMaps K] in
theorem envOf_mono {E E' : Set (σ × σ)} (h : E ⊆ E') : (envOf K E : K σ) ≤ envOf K E' :=
  iter_mono (atom_mono subset_rfl h)

omit [StateMaps K] in
theorem hideEnv_eq_envOf (v : LawfulLens σ U) : hideEnv K v = envOf K (obsOnly v) := rfl

/-- What can be observed of `c`, run from `init` beside an environment whose steps are in `E`,
through `v`. -/
def blockE [Nonempty σ] (v : LawfulLens σ U) (E : Set (σ × σ)) (init : Set σ) (c : K σ) : K U :=
  push v.get (get_surjective v) (τ init ⨾ (c ⋒ envOf K E))

/-- A block is the case of an environment changing only the observable part. -/
theorem block_eq_blockE [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) (c : K σ) :
    block v init c = blockE v (obsOnly v) init c := rfl

@[gcongr]
theorem blockE_mono [Nonempty σ] (v : LawfulLens σ U) (E : Set (σ × σ)) (init : Set σ)
    {c d : K σ} (h : c ≤ d) : blockE v E init c ≤ blockE v E init d :=
  push_mono _ _ (seq_mono_right _ (conj_mono h le_rfl))

/-- More environment steps, more behaviours. -/
theorem blockE_env_mono [Nonempty σ] (v : LawfulLens σ U) {E E' : Set (σ × σ)} (h : E ⊆ E')
    (init : Set σ) (c : K σ) : blockE v E init c ≤ blockE v E' init c :=
  push_mono _ _ (seq_mono_right _ (conj_mono le_rfl (envOf_mono h)))

/-! ### Refinement under the environment's rely

Inside a block the environment keeps to `E`, so relying on any `r ⊇ E` constrains nothing
there (`rely_conj_envOf`): a refinement that holds once closed under the rely holds inside the
block (`blockE_le_of_rely_conj`). Code under interference rarely satisfies a Hoare triple on
its own, since the environment may act anywhere, but it may once closed under the rely
(`RGAlgebra.RelyClose`); so an assertion that the code before it establishes there is erased
from the block (`blockE_erase_assert`). -/

omit [StateMaps K] in
/-- An environment never aborts. -/
theorem envOf_le_chaos (E : Set (σ × σ)) : (envOf K E : K σ) ≤ chaos := by
  rw [envOf, chaos_eq_iter]
  exact iter_mono (atom_mono (Set.subset_univ _) (Set.subset_univ _))

omit [StateMaps K] in
/-- An environment within a rely clips the rely's abort: relying on what the environment keeps
to constrains nothing. -/
theorem rely_conj_envOf {r E : Set (σ × σ)} (h : E ⊆ r) :
    (rely r : K σ) ⋒ envOf K E = envOf K E := by
  have hc : (rgSpec Set.univ Set.univ : K σ) = chaos := by
    change guar Set.univ = chaos
    rw [guar_eq_iter, chaos_eq_iter]
  have hn : (rely r : K σ) ⋒ envOf K E ≤ chaos :=
    (rgSpec_conj_iter_le (Set.subset_univ _) fun _ hx => h hx.2).trans_eq hc
  refine le_antisymm ?_ (le_rely_conj r _)
  calc (rely r : K σ) ⋒ envOf K E = (rely r ⋒ envOf K E) ⋒ envOf K E := by
        rw [conj_assoc, conj_idem]
    _ ≤ chaos ⋒ envOf K E := conj_mono hn le_rfl
    _ = envOf K E := chaos_conj _

/-- A refinement under the rely of the block's environment holds inside the block. -/
theorem blockE_le_of_rely_conj [Nonempty σ] (v : LawfulLens σ U) {r E : Set (σ × σ)}
    (hE : E ⊆ r) (init : Set σ) {c d : K σ} (h : τ init ⨾ c ≤ rely r ⋒ (τ init ⨾ d)) :
    blockE v E init c ≤ blockE v E init d := by
  refine push_mono _ _ ?_
  have hd := conj_bot_of_le_chaos (envOf_le_chaos (K := K) E)
  have move (c : K σ) : (τ init ⨾ c) ⋒ envOf K E = τ init ⨾ (c ⋒ envOf K E) := by
    rw [conj_comm, conj_test_seq hd, conj_comm]
  rw [← move, ← move]
  calc (τ init ⨾ c) ⋒ envOf K E ≤ (rely r ⋒ (τ init ⨾ d)) ⋒ envOf K E := conj_mono h le_rfl
    _ = (τ init ⨾ d) ⋒ (rely r ⋒ envOf K E) := by rw [conj_comm (rely r), conj_assoc]
    _ = (τ init ⨾ d) ⋒ envOf K E := by rw [rely_conj_envOf hE]

/-- An assertion that the code before it establishes, under the rely of the block's
environment, is erased from the block. -/
theorem blockE_erase_assert [Nonempty σ] (v : LawfulLens σ U) {r E : Set (σ × σ)}
    (hE : E ⊆ r) {init q : Set σ} {c d : K σ} (h : HTriple init (rely r ⋒ c) q) :
    blockE v E init (c ⨾ (assert q ⨾ d)) ≤ blockE v E init (c ⨾ d) := by
  refine blockE_le_of_rely_conj v hE init ?_
  have hpost : (τ init : K σ) ⨾ (rely r ⋒ c) = τ init ⨾ (rely r ⋒ c) ⨾ τ q :=
    le_antisymm (htriple_iff.mp h)
      (by simpa only [seq_nil] using seq_mono_right (τ init ⨾ (rely r ⋒ c)) (test_le_nil q))
  calc (τ init : K σ) ⨾ (c ⨾ (assert q ⨾ d))
      ≤ τ init ⨾ ((rely r ⋒ c) ⨾ (assert q ⨾ d)) :=
        seq_mono_right _ (seq_mono_left (le_rely_conj r c) _)
    _ = (τ init ⨾ (rely r ⋒ c) ⨾ τ q) ⨾ (assert q ⨾ d) := by
        rw [← hpost, SeqAlgebra.seq_assoc]
    _ ≤ τ init ⨾ ((rely r ⋒ c) ⨾ (rely r ⋒ d)) := by
        simp only [SeqAlgebra.seq_assoc]
        rw [← SeqAlgebra.seq_assoc (τ q) (assert q), test_seq_assert]
        refine seq_mono_right _ (seq_mono_right _ ?_)
        exact (seq_mono_left (test_le_nil q) d).trans ((nil_seq d).le.trans (le_rely_conj r d))
    _ ≤ τ init ⨾ (rely r ⋒ (c ⨾ d)) := seq_mono_right _ (rely_conj_seq_le r c d)
    _ = rely r ⋒ (τ init ⨾ (c ⨾ d)) := (rely_conj_test_seq r init _).symm

end Block

section Implements

variable {γ α β U : Type} [Nonempty γ] [Nonempty α] [Nonempty β]

/-- The concrete data structure implements the abstract one, each under its environment: every
observable behaviour of the concrete block is one of the abstract block. -/
def ImplementsE (vc : LawfulLens γ U) (Ec : Set (γ × γ)) (ic : Set γ) (mc : K γ)
    (va : LawfulLens α U) (Ea : Set (α × α)) (ia : Set α) (ma : K α) : Prop :=
  blockE vc Ec ic mc ≤ blockE va Ea ia ma

variable {vc : LawfulLens γ U} {Ec Ec' : Set (γ × γ)} {ic : Set γ} {mc mc' : K γ}
  {va : LawfulLens α U} {Ea Ea' : Set (α × α)} {ia : Set α} {ma ma' : K α}

theorem implements_iff_implementsE :
    Implements vc ic mc va ia ma ↔ ImplementsE vc (obsOnly vc) ic mc va (obsOnly va) ia ma :=
  Iff.rfl

theorem ImplementsE.trans {vb : LawfulLens β U} {Eb : Set (β × β)} {ib : Set β} {mb : K β}
    (h₁ : ImplementsE vc Ec ic mc vb Eb ib mb) (h₂ : ImplementsE vb Eb ib mb va Ea ia ma) :
    ImplementsE vc Ec ic mc va Ea ia ma :=
  le_trans h₁ h₂

theorem ImplementsE.of_le (hc : mc' ≤ mc) (h : ImplementsE vc Ec ic mc va Ea ia ma) :
    ImplementsE vc Ec ic mc' va Ea ia ma :=
  (blockE_mono vc Ec ic hc).trans h

theorem ImplementsE.le (h : ImplementsE vc Ec ic mc va Ea ia ma) (ha : ma ≤ ma') :
    ImplementsE vc Ec ic mc va Ea ia ma' :=
  h.trans (blockE_mono va Ea ia ha)

/-- A smaller concrete environment, or a larger abstract one, keeps the refinement. -/
theorem ImplementsE.env_mono (h : ImplementsE vc Ec ic mc va Ea ia ma) (hc : Ec' ⊆ Ec)
    (ha : Ea ⊆ Ea') : ImplementsE vc Ec' ic mc va Ea' ia ma :=
  (blockE_env_mono vc hc ic mc).trans (h.trans (blockE_env_mono va ha ia ma))

/-- **Data refinement by a retrieve function.** If the abstract state is a function `f` of the
concrete one, observed alike, it is enough that the concrete runs, pushed forward along `f`, are
abstract runs. -/
theorem ImplementsE.of_push (f : γ → α) (hf : Function.Surjective f)
    (hget : va.get ∘ f = vc.get)
    (h : push f hf (τ ic ⨾ (mc ⋒ envOf K Ec)) ≤ τ ia ⨾ (ma ⋒ envOf K Ea)) :
    ImplementsE vc Ec ic mc va Ea ia ma := by
  unfold ImplementsE blockE
  rw [push_congr hget.symm (get_surjective vc) ((get_surjective va).comp hf),
    push_comp f va.get hf (get_surjective va)]
  exact push_mono _ _ h

/-- The same, with the abstract runs pulled back along `f`: each concrete run, read through
`f`, is an abstract run. -/
theorem ImplementsE.of_pull (f : γ → α) (hf : Function.Surjective f)
    (hget : va.get ∘ f = vc.get)
    (h : τ ic ⨾ (mc ⋒ envOf K Ec) ≤ pull f hf (τ ia ⨾ (ma ⋒ envOf K Ea))) :
    ImplementsE vc Ec ic mc va Ea ia ma :=
  ImplementsE.of_push f hf hget ((gc f hf _ _).mpr h)

end Implements

/-! ### Coupling the two representations -/

section Coupled

variable {γ α U : Type} (vc : LawfulLens γ U) (va : LawfulLens α U)

/-- Coupled runs from `Q`: steps between coupled states, the environment's ones the abstract
environment `Ea` allows; after an environment step that is one of `B` on the concrete side,
anything may happen. -/
def coupledRunE (R : Set (γ × α)) (Ea : Set (α × α)) (B : Set (γ × γ)) (Q : Set (U × γ × α)) :
    K (U × γ × α) :=
  τ Q ⨾ iter (atom (relOn (cpl vc va R)) (relOn (cpl vc va R) ∩ relPre (aOf va) Ea) ⊔
    ε (relOn (cpl vc va R) ∩ relPre (aOf va) Ea ∩ relPre (cOf vc) B) ⨾ ⊤)

/-- **Data refinement by a coupling, each side under its environment.** Suppose:

* `hE` : from coupled states with the same observable part, a step of the concrete environment
  is matched by a step of the abstract environment that keeps them coupled;
* `hinit` : each concrete start is coupled to an abstract one;
* `hshape` : the concrete block takes program steps of `gD`, which keep the concrete state
  coupled (`hgD`), and aborts only after an environment step of `B`, a step of the concrete
  environment (`hB`);
* `hint` : pulled up to coupled states and kept coupled at every step, the environment's steps
  allowed by the abstract environment, the concrete block is the abstract block pulled up.

Then the concrete data structure implements the abstract one. With `Ec = obsOnly vc` and
`Ea = obsOnly va`, `hE` is `Implements.of_coupling`'s `hR`. -/
theorem ImplementsE.of_coupling [Nonempty γ] [Nonempty α] (R : Set (γ × α))
    {Ec : Set (γ × γ)} {Ea : Set (α × α)} {ic : Set γ} {ia : Set α} {mc : K γ} {ma : K α}
    {gD B : Set (γ × γ)}
    (hE : ∀ c a c', (c, a) ∈ R → vc.get c = va.get a → (c, c') ∈ Ec →
      ∃ a', (a, a') ∈ Ea ∧ (c', a') ∈ R ∧ vc.get c' = va.get a')
    (hinit : ∀ c ∈ ic, ∃ a ∈ ia, (c, a) ∈ R ∧ vc.get c = va.get a) (hB : B ⊆ Ec)
    (hshape : τ ic ⨾ (mc ⋒ envOf K Ec) ≤ iter (atom gD Ec ⊔ ε B ⨾ ⊤))
    (hgD : ∀ c c', (c, c') ∈ gD → c ∈ domC vc va R → c' ∈ domC vc va R)
    (hint : pull (cOf vc) (cOf_surjective vc) (τ ic ⨾ (mc ⋒ envOf K Ec)) ⋒
        coupledRunE vc va R Ea B (cpl vc va R ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia) ≤
      pull (aOf va) (aOf_surjective va) (τ ia ⨾ (ma ⋒ envOf K Ea))) :
    ImplementsE vc Ec ic mc va Ea ia ma := by
  set Rp := cpl vc va R
  set Q0 := Rp ∩ cOf vc ⁻¹' ic ∩ aOf va ⁻¹' ia
  set X : K γ := τ ic ⨾ (mc ⋒ envOf K Ec)
  set W : K (U × γ × α) := coupledRunE vc va R Ea B Q0
  have hpc := cOf_surjective (α := α) vc
  have hpa := aOf_surjective (γ := γ) va
  -- Coupled states share their observable part.
  have hRp : ∀ p ∈ Rp, vc.get (cOf vc p) = va.get (aOf va p) := fun p _ => by
    change vc.get (vc.set p.2.1 p.1) = va.get (va.set p.2.2 p.1)
    rw [vc.get_set, va.get_set]
  -- A coupled state for a concrete and an abstract state with the same observable part.
  have hmk : ∀ c a, (c, a) ∈ R → vc.get c = va.get a →
      ((vc.get c, c, a) : U × γ × α) ∈ Rp ∧ cOf vc (vc.get c, c, a) = c ∧
        aOf va (vc.get c, c, a) = a := by
    intro c a hca hg
    have hc : cOf vc ((vc.get c, c, a) : U × γ × α) = c := vc.set_get c
    have ha : aOf va ((vc.get c, c, a) : U × γ × α) = a := by
      change va.set a (vc.get c) = a
      rw [hg, va.set_get]
    refine ⟨?_, hc, ha⟩
    change (cOf vc _, aOf va _) ∈ R
    rw [hc, ha]
    exact hca
  -- A step of the concrete environment lifts to one the abstract environment allows.
  have hlift_env : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ Ec →
      ∃ p' ∈ Rp, cOf vc p' = y ∧ (p, p') ∈ relOn Rp ∩ relPre (aOf va) Ea := by
    intro p hp y hy
    obtain ⟨a', ha', hya', hg'⟩ := hE _ _ _ hp (hRp p hp) hy
    obtain ⟨hp', hc', haa'⟩ := hmk y a' hya' hg'
    refine ⟨_, hp', hc', ⟨hp, hp'⟩, ?_⟩
    change (aOf va p, aOf va _) ∈ Ea
    rw [haa']
    exact ha'
  -- So does one after which the concrete block aborts.
  have hlift_ab : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ B →
      ∃ p', cOf vc p' = y ∧ (p, p') ∈ relOn Rp ∩ relPre (aOf va) Ea ∩ relPre (cOf vc) B := by
    intro p hp y hy
    obtain ⟨p', -, hp'y, hpp'⟩ := hlift_env p hp y (hB hy)
    refine ⟨p', hp'y, hpp', ?_⟩
    change (cOf vc p, cOf vc p') ∈ B
    rw [hp'y]
    exact hy
  -- A program step from a coupled state to a coupled concrete state lifts.
  have hlift_prog : ∀ p ∈ Rp, ∀ y, (cOf vc p, y) ∈ gD →
      ∃ p' ∈ Rp, cOf vc p' = y ∧ (p, p') ∈ relOn Rp := by
    intro p hp y hy
    obtain ⟨a, hya, hyg⟩ := hgD _ _ hy ⟨aOf va p, hp, hRp p hp⟩
    obtain ⟨hp', hc', -⟩ := hmk y a hya hyg
    exact ⟨_, hp', hc', hp, hp'⟩
  have htQ : (τ Q0 ⨾ τ Rp : K (U × γ × α)) = τ Q0 := by
    rw [test_seq, inf_eq_left.mpr fun p hp => hp.1.1]
  -- 1. The concrete block lifts to coupled runs.
  have hstart : (τ ic : K γ) ≤ push (cOf vc) hpc (τ Q0) := by
    refine (test_mono fun c hc => ?_).trans (test_image_le _ hpc Q0)
    obtain ⟨a, ha, hca, hg⟩ := hinit c hc
    obtain ⟨hp, hc', ha'⟩ := hmk c a hca hg
    refine ⟨_, ⟨⟨hp, ?_⟩, ?_⟩, hc'⟩
    · change cOf vc _ ∈ ic
      rw [hc']
      exact hc
    · change aOf va _ ∈ ia
      rw [ha']
      exact ha
  have hlift : X ≤ push (cOf vc) hpc W := by
    have h := push_seq_iter_abort_le (cOf vc) hpc Rp hlift_prog hlift_env hlift_ab
      (τ Q0 : K (U × γ × α))
    rw [htQ] at h
    calc X = τ ic ⨾ X := by rw [← SeqAlgebra.seq_assoc, test_seq, inf_idem]
      _ ≤ push (cOf vc) hpc (τ Q0) ⨾ iter (atom gD Ec ⊔ ε B ⨾ ⊤) := seq_mono hstart hshape
      _ ≤ push (cOf vc) hpc W := h
  -- 2. The coupled runs of the concrete block are the abstract block's.
  have hfrob : X ≤ push (cOf vc) hpc (W ⋒ pull (cOf vc) hpc X) := by
    rw [push_conj_pull]
    calc X = X ⋒ X := (conj_idem X).symm
      _ ≤ _ := conj_mono hlift le_rfl
  have hint' : push (aOf va) hpa (W ⋒ pull (cOf vc) hpc X) ≤ τ ia ⨾ (ma ⋒ envOf K Ea) := by
    rw [gc, conj_comm]
    exact hint
  -- 3. Pushed down to the observable part along either projection.
  calc blockE vc Ec ic mc = push vc.get (get_surjective vc) X := rfl
    _ ≤ push vc.get (get_surjective vc) (push (cOf vc) hpc (W ⋒ pull (cOf vc) hpc X)) :=
        push_mono _ _ hfrob
    _ = push Prod.fst Prod.fst_surjective (W ⋒ pull (cOf vc) hpc X) := by
        rw [← push_comp, push_congr (get_comp_cOf vc)]
    _ = push va.get (get_surjective va) (push (aOf va) hpa (W ⋒ pull (cOf vc) hpc X)) := by
        rw [← push_comp, push_congr (get_comp_aOf va)]
    _ ≤ blockE va Ea ia ma := push_mono _ _ hint'

end Coupled

/-! ### Return values -/

section Ret

variable {σ γ α β U : Type}

/-- What can be observed of a program under the environment `E`: for each value, the block of
the runs returning it. -/
def blockCE [Nonempty σ] (v : LawfulLens σ U) (E : Set (σ × σ)) (init : Set σ)
    (m : Comp (K σ) β) : Comp (K U) β :=
  Comp.spec fun b => blockE v E init (m.ret b)

theorem blockC_eq_blockCE [Nonempty σ] (v : LawfulLens σ U) (init : Set σ) (m : Comp (K σ) β) :
    blockC v init m = blockCE v (obsOnly v) init m := rfl

@[gcongr] theorem blockCE_mono [Nonempty σ] (v : LawfulLens σ U) (E : Set (σ × σ))
    (init : Set σ) {m m' : Comp (K σ) β} (h : m ≤ m') :
    blockCE v E init m ≤ blockCE v E init m' :=
  Comp.spec_mono fun b => blockE_mono v E init ((Comp.le_def.mp h).2 b)

theorem blockCE_env_mono [Nonempty σ] (v : LawfulLens σ U) {E E' : Set (σ × σ)} (h : E ⊆ E')
    (init : Set σ) (m : Comp (K σ) β) : blockCE v E init m ≤ blockCE v E' init m :=
  Comp.spec_mono fun b => blockE_env_mono v h init (m.ret b)

/-- A refinement under the rely of the block's environment, result by result, holds inside the
block. -/
theorem blockCE_le_of_rely_conj [Nonempty σ] (v : LawfulLens σ U) {r E : Set (σ × σ)}
    (hE : E ⊆ r) (init : Set σ) {m m' : Comp (K σ) β}
    (h : ∀ b, τ init ⨾ m.ret b ≤ rely r ⋒ (τ init ⨾ m'.ret b)) :
    blockCE v E init m ≤ blockCE v E init m' :=
  Comp.spec_mono fun b => blockE_le_of_rely_conj v hE init (h b)

variable [Nonempty γ] [Nonempty α]

/-- The concrete program implements the abstract one, each under its environment, returning
values: every observable behaviour of the concrete block returning a value is one of the
abstract block returning it. -/
def ImplementsCE (vc : LawfulLens γ U) (Ec : Set (γ × γ)) (ic : Set γ) (mc : Comp (K γ) β)
    (va : LawfulLens α U) (Ea : Set (α × α)) (ia : Set α) (ma : Comp (K α) β) : Prop :=
  blockCE vc Ec ic mc ≤ blockCE va Ea ia ma

variable {vc : LawfulLens γ U} {Ec Ec' : Set (γ × γ)} {ic : Set γ} {mc mc' : Comp (K γ) β}
  {va : LawfulLens α U} {Ea Ea' : Set (α × α)} {ia : Set α} {ma ma' : Comp (K α) β}

theorem implementsC_iff_implementsCE :
    ImplementsC vc ic mc va ia ma ↔ ImplementsCE vc (obsOnly vc) ic mc va (obsOnly va) ia ma :=
  Iff.rfl

/-- Implementing for each returned value. -/
theorem ImplementsCE.of_ret (h : ∀ b, ImplementsE vc Ec ic (mc.ret b) va Ea ia (ma.ret b)) :
    ImplementsCE vc Ec ic mc va Ea ia ma :=
  Comp.spec_mono h

theorem ImplementsCE.trans {σ' : Type} [Nonempty σ'] {vb : LawfulLens σ' U}
    {Eb : Set (σ' × σ')} {ib : Set σ'} {mb : Comp (K σ') β}
    (h₁ : ImplementsCE vc Ec ic mc vb Eb ib mb) (h₂ : ImplementsCE vb Eb ib mb va Ea ia ma) :
    ImplementsCE vc Ec ic mc va Ea ia ma :=
  le_trans h₁ h₂

theorem ImplementsCE.of_le (hc : mc' ≤ mc) (h : ImplementsCE vc Ec ic mc va Ea ia ma) :
    ImplementsCE vc Ec ic mc' va Ea ia ma :=
  (blockCE_mono vc Ec ic hc).trans h

theorem ImplementsCE.le (h : ImplementsCE vc Ec ic mc va Ea ia ma) (ha : ma ≤ ma') :
    ImplementsCE vc Ec ic mc va Ea ia ma' :=
  h.trans (blockCE_mono va Ea ia ha)

theorem ImplementsCE.env_mono (h : ImplementsCE vc Ec ic mc va Ea ia ma) (hc : Ec' ⊆ Ec)
    (ha : Ea ⊆ Ea') : ImplementsCE vc Ec' ic mc va Ea' ia ma :=
  (blockCE_env_mono vc hc ic mc).trans (h.trans (blockCE_env_mono va ha ia ma))

/-- **Data refinement of a program by a retrieve function.** Each concrete run returning a
value, read through `f`, is an abstract run returning it. -/
theorem ImplementsCE.of_pull (f : γ → α) (hf : Function.Surjective f)
    (hget : va.get ∘ f = vc.get)
    (h : ∀ b, τ ic ⨾ (mc.ret b ⋒ envOf K Ec) ≤ pull f hf (τ ia ⨾ (ma.ret b ⋒ envOf K Ea))) :
    ImplementsCE vc Ec ic mc va Ea ia ma :=
  ImplementsCE.of_ret fun b => ImplementsE.of_pull f hf hget (h b)

end Ret

end RGAlgebra
