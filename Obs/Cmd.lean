import Obs.Conv

/-!
# Commands

A command is a lower set of observations containing every immediate failure `Z`: a test, then
failure, one for each state. So every command is above magic, `↓Z`, failing immediately on
every state. The Isabelle `downset` type is the case of a single least observation.

Commands form a complete lattice (`Cmd.instCompleteLattice`). Meets and nonempty joins are
those of lower sets. The least command is magic, `↓Z`, not the empty set.

Weak conjunction needs no operation on observations, only its order `⊑` (`WeakLE`): an abort
is below the observations passing through it. On commands, `c ⋒ d` is `Obs.wconj` for `⊑`
(`Cmd.conj`): what both allow, and the aborts of one that the other passes through. It has the
laws `RelyGuaranteeAlgebra` asks of `conj`, in the same form: distribution over nonempty joins
only, and abort annihilating every command. Associativity is not automatic (`WeakAssoc`).

A relabelling (`Relabel`) takes immediate failures onto immediate failures, so `f*` and `∃_f`
act on commands, still adjoint. `∃_f` preserves all joins, magic included. `f*` preserves only
nonempty ones, since `f* ↓Zβ` can be more than `↓Zα`.

## Main results

* `Cmd.instCompleteLattice`, `Cmd.carrier_sSup_of_nonempty` : commands form a complete
  lattice, with nonempty joins taken as lower sets.
* `Cmd.conj_comm`, `Cmd.conj_idem` : `⋒` is commutative and idempotent.
* `Cmd.conj_assoc` : `⋒` is associative, given `WeakAssoc`.
* `Cmd.conj_sSup`, `Cmd.conj_sup` : `⋒` distributes over nonempty joins.
* `Cmd.top_conj` : abort annihilates every command, magic included.
* `Cmd.inf_le_conj` : `c ⊓ d ≤ c ⋒ d`.
* `Cmd.gc_push_pull`, `Cmd.pull_sSup` : `∃_f ⊣ f*` on commands, and `f*` preserves nonempty
  joins.
* `Cmd.push_conj` : an involution respecting `⊑` commutes with `⋒`.
* `Cmd.push_conj_pull` : Frobenius for `⋒` on commands, `∃_f (c ⋒ f* d) = ∃_f c ⋒ d`, given
  the lifting conditions `Relabel.Lifts`.
* `Cmd.pull_push` : Beck–Chevalley on commands, `g* ∃_f = ∃_f' g'*`.
* `Cmd.pull_conj` : `f* (c ⋒ d) = f* c ⋒ f* d`, given `WLift`.
-/

namespace Obs

open Set

variable {α : Type*} [Preorder α]

/-- A command: a lower set of observations containing every immediate failure. -/
@[ext]
structure Cmd (Z : Set α) where
  /-- The observations of the command. -/
  carrier : LowerSet α
  /-- Every command fails immediately on every state. -/
  fails : Z ⊆ carrier

namespace Cmd

variable {Z : Set α}

theorem carrier_injective : Function.Injective (carrier : Cmd Z → LowerSet α) :=
  fun _ _ => Cmd.ext

instance : LE (Cmd Z) := ⟨fun c d => c.carrier ≤ d.carrier⟩
instance : LT (Cmd Z) := ⟨fun c d => c.carrier < d.carrier⟩

instance : Max (Cmd Z) :=
  ⟨fun c d => ⟨c.carrier ⊔ d.carrier, subset_union_of_subset_left c.fails _⟩⟩

instance : Min (Cmd Z) :=
  ⟨fun c d => ⟨c.carrier ⊓ d.carrier, subset_inter c.fails d.fails⟩⟩

instance : Lattice (Cmd Z) :=
  carrier_injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def {c d : Cmd Z} : c ≤ d ↔ c.carrier ≤ d.carrier := Iff.rfl

@[simp] theorem carrier_sup (c d : Cmd Z) : (c ⊔ d).carrier = c.carrier ⊔ d.carrier := rfl
@[simp] theorem carrier_inf (c d : Cmd Z) : (c ⊓ d).carrier = c.carrier ⊓ d.carrier := rfl

/-- Joins add magic, so that the empty join is magic. Meets are those of lower sets. -/
instance instCompleteLattice : CompleteLattice (Cmd Z) where
  top := ⟨⊤, subset_univ _⟩
  bot := ⟨lowerClosure Z, subset_lowerClosure⟩
  sSup S := ⟨lowerClosure Z ⊔ ⨆ c ∈ S, c.carrier, subset_union_of_subset_left subset_lowerClosure _⟩
  sInf S := ⟨⨅ c ∈ S, c.carrier, by
    rw [LowerSet.coe_iInf₂]
    exact subset_iInter₂ fun c _ => c.fails⟩
  isLUB_sSup S := ⟨fun c hc => (le_sup_of_le_right (le_iSup₂_of_le c hc le_rfl) :
      c.carrier ≤ lowerClosure Z ⊔ ⨆ c ∈ S, c.carrier),
    fun d hd => (sup_le (lowerClosure_le.mpr d.fails) (iSup₂_le fun c hc => hd hc) :
      lowerClosure Z ⊔ ⨆ c ∈ S, c.carrier ≤ d.carrier)⟩
  isGLB_sInf S := ⟨fun c hc => (iInf₂_le c hc : ⨅ c ∈ S, c.carrier ≤ c.carrier),
    fun d hd => (le_iInf₂ fun c hc => hd hc : d.carrier ≤ ⨅ c ∈ S, c.carrier)⟩
  le_top c := (le_top : c.carrier ≤ ⊤)
  bot_le c := lowerClosure_le.mpr c.fails

@[simp] theorem carrier_top : (⊤ : Cmd Z).carrier = ⊤ := rfl
@[simp] theorem carrier_bot : (⊥ : Cmd Z).carrier = lowerClosure Z := rfl

theorem carrier_sSup (S : Set (Cmd Z)) :
    (sSup S).carrier = lowerClosure Z ⊔ ⨆ c ∈ S, c.carrier := rfl

theorem carrier_sInf (S : Set (Cmd Z)) : (sInf S).carrier = ⨅ c ∈ S, c.carrier := rfl

/-- A nonempty join is the join of lower sets. -/
theorem carrier_sSup_of_nonempty {S : Set (Cmd Z)} (hS : S.Nonempty) :
    (sSup S).carrier = ⨆ c ∈ S, c.carrier :=
  let ⟨c, hc⟩ := hS
  sup_eq_right.mpr ((lowerClosure_le.mpr c.fails).trans
    (le_iSup₂_of_le (f := fun c (_ : c ∈ S) => c.carrier) c hc le_rfl))

end Cmd

/-! ### Weak conjunction -/

/-- The order of weak conjunction on observations, `⊑`: an abort is below the observations
passing through it. -/
class WeakLE (α : Type*) where
  /-- `x ⊑ y`. -/
  wle : α → α → Prop
  wle_refl (x : α) : wle x x

/-- Weak conjunction is associative on lower sets. -/
class WeakAssoc (α : Type*) [Preorder α] [WeakLE α] : Prop where
  wconj_assoc (A B C : LowerSet α) : wconj WeakLE.wle (wconj WeakLE.wle A B) C =
    wconj WeakLE.wle A (wconj WeakLE.wle B C)

namespace Cmd

open WeakLE

variable {Z : Set α} [WeakLE α]

/-- Weak conjunction of commands: what both allow, and the aborts of one that the other passes
through. -/
def conj (c d : Cmd Z) : Cmd Z :=
  ⟨wconj wle c.carrier d.carrier, fun _ hz => inf_le_wconj wle_refl _ _ ⟨c.fails hz, d.fails hz⟩⟩

@[inherit_doc] scoped infixl:74 " ⋒ " => Cmd.conj

@[simp] theorem carrier_conj (c d : Cmd Z) : (c ⋒ d).carrier = wconj wle c.carrier d.carrier :=
  rfl

theorem conj_comm (c d : Cmd Z) : c ⋒ d = d ⋒ c :=
  Cmd.ext (wconj_comm _ _ _)

theorem conj_assoc [WeakAssoc α] (c d e : Cmd Z) : c ⋒ d ⋒ e = c ⋒ (d ⋒ e) :=
  Cmd.ext (WeakAssoc.wconj_assoc _ _ _)

theorem conj_idem (c : Cmd Z) : c ⋒ c = c :=
  Cmd.ext (wconj_idem wle_refl _)

theorem inf_le_conj (c d : Cmd Z) : c ⊓ d ≤ c ⋒ d :=
  inf_le_wconj wle_refl _ _

@[gcongr] theorem conj_mono {c c' d d' : Cmd Z} (hc : c ≤ c') (hd : d ≤ d') : c ⋒ d ≤ c' ⋒ d' :=
  wconj_mono hc hd

theorem conj_sup (c d e : Cmd Z) : c ⋒ (d ⊔ e) = c ⋒ d ⊔ c ⋒ e :=
  Cmd.ext (wconj_sup _ _ _)

/-- The middle-four interchange of `⋒`. -/
theorem conj_conj_conj_comm [WeakAssoc α] (a b c d : Cmd Z) :
    a ⋒ b ⋒ (c ⋒ d) = a ⋒ c ⋒ (b ⋒ d) := by
  rw [conj_assoc, ← conj_assoc b c d, conj_comm b c, conj_assoc c b d, ← conj_assoc a c]

/-- `⋒` distributes over nonempty joins. Not over the empty join: that is magic, and
`c ⋒ ⊥` need not be magic. -/
theorem conj_sSup (c : Cmd Z) {S : Set (Cmd Z)} (hS : S.Nonempty) :
    c ⋒ sSup S = sSup ((c ⋒ ·) '' S) := by
  ext1
  rw [carrier_conj, carrier_sSup_of_nonempty hS, carrier_sSup_of_nonempty (hS.image _),
    iSup_image]
  simp only [wconj_iSup, carrier_conj]

/-- Abort annihilates every command, magic included (Isabelle's `aborting`), when every
observation is below one `⊑`-below an immediate failure. -/
theorem top_conj (hab : ∀ x : α, ∃ y, x ≤ y ∧ ∃ z ∈ Z, wle y z) (c : Cmd Z) : ⊤ ⋒ c = ⊤ :=
  Cmd.ext (top_wconj hab c.fails)

end Cmd

/-! ### Relabelling commands -/

variable {β γ : Type*} [Preorder β] [Preorder γ]

/-- A relabelling of observations: monotone, and taking the immediate failures onto the
immediate failures. Relabelling changes labels, not states, and an immediate failure has no
labels. -/
structure Relabel (Zα : Set α) (Zβ : Set β) where
  /-- The relabelling of observations. -/
  toFun : α → β
  monotone' : Monotone toFun
  image_fails' : toFun '' Zα = Zβ

namespace Relabel

variable {Z : Set α} {Zα : Set α} {Zβ : Set β} {Zγ : Set γ}

instance : CoeFun (Relabel Zα Zβ) fun _ => α → β := ⟨toFun⟩

theorem monotone (f : Relabel Zα Zβ) : Monotone f := f.monotone'

theorem image_fails (f : Relabel Zα Zβ) : f '' Zα = Zβ := f.image_fails'

/-- The identity relabelling. -/
protected def id (Z : Set α) : Relabel Z Z := ⟨id, monotone_id, image_id Z⟩

/-- Composition of relabellings. -/
def comp (g : Relabel Zβ Zγ) (f : Relabel Zα Zβ) : Relabel Zα Zγ :=
  ⟨g ∘ f, g.monotone.comp f.monotone, by rw [image_comp, f.image_fails, g.image_fails]⟩

@[simp] theorem coe_id : ⇑(Relabel.id Z) = id := rfl

@[simp] theorem coe_comp (g : Relabel Zβ Zγ) (f : Relabel Zα Zβ) : ⇑(g.comp f) = g ∘ f := rfl

variable [WeakLE α] [WeakLE β]

/-- The conditions on a relabelling for Frobenius for `⋒`: the back condition for `≤`, and
respecting `⊑` and lifting it downwards (factorisation lifting) and upwards (continuation
lifting). -/
structure Lifts (f : Relabel Zα Zβ) : Prop where
  le : Relation.Fibration (· ≤ ·) (· ≤ ·) f
  resp ⦃x y : α⦄ : WeakLE.wle x y → WeakLE.wle (f x) (f y)
  down : Relation.Fibration (WeakLE.wle : α → α → Prop) WeakLE.wle f
  up : Relation.Fibration (flip (WeakLE.wle : α → α → Prop)) (flip WeakLE.wle) f

end Relabel

namespace Cmd

open WeakLE

variable {Z : Set α} {Zα : Set α} {Zβ : Set β} {Zγ : Set γ}

/-- Pull a command back along a relabelling: `f*`. -/
def pull (f : Relabel Zα Zβ) (d : Cmd Zβ) : Cmd Zα :=
  ⟨Obs.pull f f.monotone d.carrier,
    subset_pull f.monotone (fun _ hx => f.image_fails.subset (mem_image_of_mem f hx)) d.fails⟩

/-- Push a command forward along a relabelling: `∃_f`. -/
def push (f : Relabel Zα Zβ) (c : Cmd Zα) : Cmd Zβ :=
  ⟨Obs.push f c.carrier, subset_push f.image_fails.symm.subset c.fails⟩

@[simp] theorem carrier_pull (f : Relabel Zα Zβ) (d : Cmd Zβ) :
    (pull f d).carrier = Obs.pull f f.monotone d.carrier := rfl

@[simp] theorem carrier_push (f : Relabel Zα Zβ) (c : Cmd Zα) :
    (push f c).carrier = Obs.push f c.carrier := rfl

/-- `∃_f ⊣ f*` on commands. So `∃_f` preserves all joins, magic included, and `f*` all meets. -/
theorem gc_push_pull (f : Relabel Zα Zβ) : GaloisConnection (push f) (pull f) :=
  fun c d => Obs.gc_push_pull f.monotone c.carrier d.carrier

theorem pull_sup (f : Relabel Zα Zβ) (c d : Cmd Zβ) : pull f (c ⊔ d) = pull f c ⊔ pull f d :=
  rfl

/-- `f*` preserves nonempty joins. Not magic: `f* ↓Zβ` can be more than `↓Zα`. -/
theorem pull_sSup (f : Relabel Zα Zβ) {S : Set (Cmd Zβ)} (hS : S.Nonempty) :
    pull f (sSup S) = sSup (pull f '' S) := by
  ext1
  rw [carrier_pull, carrier_sSup_of_nonempty hS, carrier_sSup_of_nonempty (hS.image _),
    iSup_image]
  ext x
  simp [Obs.pull]

@[simp] theorem pull_id (c : Cmd Z) : pull (.id Z) c = c := rfl

@[simp] theorem push_id (c : Cmd Z) : push (.id Z) c = c :=
  Cmd.ext (by simp [Obs.push])

theorem pull_comp (g : Relabel Zβ Zγ) (f : Relabel Zα Zβ) (c : Cmd Zγ) :
    pull (g.comp f) c = pull f (pull g c) := rfl

theorem push_comp (g : Relabel Zβ Zγ) (f : Relabel Zα Zβ) (c : Cmd Zα) :
    push (g.comp f) c = push g (push f c) :=
  Cmd.ext (Obs.push_comp g.monotone _)

theorem pull_congr {f g : Relabel Zα Zβ} (h : ∀ x, f x = g x) (c : Cmd Zβ) :
    pull f c = pull g c :=
  Cmd.ext (SetLike.ext fun x => show f x ∈ c.carrier ↔ g x ∈ c.carrier by rw [h])

theorem push_congr {f g : Relabel Zα Zβ} (h : ∀ x, f x = g x) (c : Cmd Zα) :
    push f c = push g c :=
  Cmd.ext (congrArg (Obs.push · c.carrier) (funext h))

/-- Along an involution, pushing is pulling. -/
theorem push_eq_pull {σ : Relabel Z Z} (hσ : ∀ x, σ (σ x) = x) (c : Cmd Z) :
    push σ c = pull σ c :=
  Cmd.ext <| SetLike.ext fun z => mem_push.trans
    ⟨fun ⟨a, ha, hz⟩ => c.carrier.lower ((σ.monotone hz).trans (hσ a).le) ha,
      fun h => ⟨σ z, h, (hσ z).ge⟩⟩

/-- Beck–Chevalley on commands: round a commuting square with the Beck–Chevalley condition,
`g* ∃_f = ∃_f' g'*`. -/
theorem pull_push {ρ : Type*} [Preorder ρ] {Zρ : Set ρ} {f : Relabel Zα Zβ}
    {g : Relabel Zγ Zβ} {f' : Relabel Zρ Zγ} {g' : Relabel Zρ Zα} (hsq : ∀ p, f (g' p) = g (f' p))
    (hbc : BeckChevalley f g f' g') (c : Cmd Zα) : pull g (push f c) = push f' (pull g' c) :=
  Cmd.ext ((pull_push_iff g.monotone g'.monotone hsq).mpr hbc _)

variable [WeakLE α] [WeakLE β]

/-- `f*` commutes with `⋒`, when `f` respects `⊑` and has `WLift`. -/
theorem pull_conj (f : Relabel Zα Zβ) (hr : ∀ ⦃x y : α⦄, wle x y → wle (f x) (f y))
    (hl : WLift f wle wle) (c d : Cmd Zβ) : pull f (c ⋒ d) = pull f c ⋒ pull f d :=
  Cmd.ext (pull_wconj f.monotone hr hl _ _)

/-- `∃_f` is at most a homomorphism for `⋒`, when `f` respects `⊑`. -/
theorem push_conj_le (f : Relabel Zα Zβ) (hr : ∀ ⦃x y : α⦄, wle x y → wle (f x) (f y))
    (c d : Cmd Zα) : push f (c ⋒ d) ≤ push f c ⋒ push f d :=
  push_wconj_le f.monotone hr _ _

/-- An involution respecting `⊑` commutes with `⋒`. -/
theorem push_conj {σ : Relabel Z Z} (hσ : ∀ x, σ (σ x) = x)
    (hr : ∀ ⦃x y : α⦄, wle x y → wle (σ x) (σ y)) (c d : Cmd Z) :
    push σ (c ⋒ d) = push σ c ⋒ push σ d := by
  rw [push_eq_pull hσ, push_eq_pull hσ, push_eq_pull hσ,
    pull_conj σ hr (wlift_of_involutive hσ σ.monotone hr)]

/-- Frobenius for `⋒` on commands. -/
theorem push_conj_pull {f : Relabel Zα Zβ} (hf : f.Lifts) (c : Cmd Zα) (d : Cmd Zβ) :
    push f (c ⋒ pull f d) = push f c ⋒ d :=
  Cmd.ext (push_wconj_pull f.monotone hf.le hf.resp hf.down hf.up _ _)

end Cmd

end Obs
