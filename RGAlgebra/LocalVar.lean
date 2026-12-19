import RGAlgebra.Liberation
import RGAlgebra.Idle

/-!
# Local variables

Meinicke and Hayes (the Isabelle theory `AbstractAtomicTest/Local.thy`) build local variable
blocks from liberation. Inside `local x . c`, written `local x, c` here, the environment may not
change `x` (a demand), and outside it `x` is liberated, so its value is invisible; the block
itself leaves `x` alone (a guarantee):

    local x, c = 𝔼 x (demand id(x) ⋒ c) ⋒ guar id(x)          (`localV`)
    var x, c   = idle ⨾ (local x, c) ⨾ idle                      (`varV`)

The demand is the dual of a rely: the environment's steps are in `r`, and there is no behaviour
otherwise (`demand`). Liberating the demand and the guarantee for `id(x)` gives `chaos`
(`lib_demand_idv`, `lib_guar_idv`): any run is a liberation of one where `x` never changes.
Neither follows from Meinicke and Hayes's laws for liberation alone; both follow from the
junction law (`RGAlgebra.LiberationJunction`), which is how this file uses it.

## Main results

* `lib_demand_idv`, `lib_guar_idv` : liberating `x` in the demand or guarantee that `x` is
  unchanged gives `chaos`.
* `localV_lib` : a block whose body is already liberated is the body under the guarantee,
  `local x . E x c = E x c ⋒ guar id(x)`; so `introduce_local` and `introduce_local_le`.
* `localV_conj_free` : a part free of `x` moves into the block.
* `introduce_var`, `introduce_var_le` : introducing a variable block around a command that
  leaves `x` alone and is closed under idling.
-/

universe u v

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Liberation

variable {C : Type*} {α : Type u} {V : Type v} [RelyGuaranteeAlgebra C] [Tests C (Set α)]
  [SyncSteps C α] [Vars α V]

/-- The demand: the environment's steps are in `r`, and there is no behaviour otherwise. -/
def demand (r : Set (α × α)) : C := iter (atom Set.univ r)

theorem libR_univ (x : V) : libR x (Set.univ : Set (α × α)) = Set.univ :=
  Set.eq_univ_of_forall fun e => subset_libR x _ (Set.mem_univ e)

theorem vary_set_get (x : V) (s t : α) :
    (t, (Vars.lens x).set t ((Vars.lens x).get s)) ∈ vary x :=
  mem_vary.mpr ⟨_, rfl⟩

theorem set_get_mem_idv (x : V) (s t : α) :
    (s, (Vars.lens x).set t ((Vars.lens x).get s)) ∈ idv x :=
  (Vars.lens x).get_set _ _


section Blocks

variable [Liberation C α V]

variable (C) in
/-- `local x . c`: the environment may not change `x` inside, the block does not change it, and
outside its value is liberated. -/
def localV (x : V) (c : C) : C := lib x (demand (idv x) ⋒ c) ⋒ guar (idv x)

/-- `var x . c`: a local block, idling before and after. -/
def varV (x : V) (c : C) : C := idle ⨾ localV C x c ⨾ idle

@[inherit_doc localV] scoped syntax:51 "local " term:max ", " term:51 : term
@[inherit_doc varV] scoped syntax:51 "var " term:max ", " term:51 : term

macro_rules
  | `(local $x, $c) => `(localV _ $x $c)
  | `(var $x, $c) => `(varV $x $c)

@[scoped app_unexpander localV] meta def unexpandLocalV : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $x $c) => `(local $x, $c)
  | _ => throw ()

@[scoped app_unexpander varV] meta def unexpandVarV : Lean.PrettyPrinter.Unexpander
  | `($_ $x $c) => `(var $x, $c)
  | _ => throw ()

@[gcongr] theorem localV_mono (x : V) {c d : C} (h : c ≤ d) : localV C x c ≤ localV C x d :=
  conj_mono (lib_mono x (conj_mono le_rfl h)) le_rfl

@[gcongr] theorem varV_mono (x : V) {c d : C} (h : c ≤ d) : varV x c ≤ varV x d :=
  seq_mono (seq_mono le_rfl (localV_mono x h)) le_rfl

/-- The block guarantees not to change `x` (`local_default_guar`). -/
theorem localV_conj_guar (x : V) (c : C) : localV C x c ⋒ guar (idv x) = localV C x c := by
  rw [localV, conj_assoc, conj_idem]

/-- A part free of `x` moves into the block (`local_distribute`). -/
theorem localV_conj_free (x : V) (c : C) {d : C} (hd : Free x d) :
    localV C x c ⋒ d = localV C x (c ⋒ d) := by
  rw [localV, localV, ← conj_assoc (demand (idv x)), lib_conj_free x _ hd, conj_assoc,
    conj_assoc, conj_comm (guar (idv x)) d]

end Blocks

section Junction

variable [LiberationJunction C α V]

/-- Liberating an iteration of steps whose program steps leave `x` alone, or whose environment
steps do, gives every step: any run is the liberation of one where `x` never changes. -/
theorem lib_iter_atom_idv (x : V) {g r : Set (α × α)}
    (hg : ∀ s t', ∃ t, (t', t) ∈ vary x ∧ (s, t) ∈ g)
    (hr : ∀ s t', ∃ t, (t', t) ∈ vary x ∧ (s, t) ∈ r) :
    lib x (iter (atom g r) : C) = chaos := by
  have h := LiberationJunction.lib_seq_iter (C := C) x nil Set.univ (libR_univ x) (libR_univ x)
    (Set.subset_univ g) (Set.subset_univ r)
    (fun s _ t' _ => let ⟨t, h₁, h₂⟩ := hg s t'; ⟨t, Set.mem_univ t, h₁, h₂⟩)
    (fun s _ t' _ => let ⟨t, h₁, h₂⟩ := hr s t'; ⟨t, Set.mem_univ t, h₁, h₂⟩)
  rwa [show (τ Set.univ : C) = nil from test_top, nil_seq, nil_seq, lib_nil, nil_seq,
    ← chaos_eq_iter] at h

/-- Liberating the demand that `x` is unchanged gives `chaos`. -/
theorem lib_demand_idv (x : V) : lib x (demand (idv x) : C) = chaos :=
  lib_iter_atom_idv x (fun _ t' => ⟨t', vary_refl x t', Set.mem_univ _⟩)
    (fun s t' => ⟨_, vary_set_get x s t', set_get_mem_idv x s t'⟩)

/-- And the guarantee. -/
theorem lib_guar_idv (x : V) : lib x (guar (idv x) : C) = chaos := by
  rw [guar_eq_iter]
  exact lib_iter_atom_idv x (fun s t' => ⟨_, vary_set_get x s t', set_get_mem_idv x s t'⟩)
    (fun _ t' => ⟨t', vary_refl x t', Set.mem_univ _⟩)


/-- A block whose body is already liberated is the body under the guarantee. -/
theorem localV_lib (x : V) (c : C) : localV C x (lib x c) = lib x c ⋒ guar (idv x) := by
  rw [localV, lib_conj, lib_demand_idv, chaos_conj]

/-- `introduce_local`. -/
theorem introduce_local {x : V} {c : C} (h : c = lib x c ⋒ guar (idv x)) :
    c = localV C x (lib x c) := by
  rw [localV_lib, ← h]

/-- `introduce_local_refine`, in this library's order. -/
theorem introduce_local_le {x : V} {c : C} (h : lib x c ⋒ guar (idv x) ≤ c) :
    localV C x (lib x c) ≤ c := by
  rwa [localV_lib]

/-- `introduce_var`. -/
theorem introduce_var {x : V} {c : C} (hi : c = idle ⨾ c ⨾ idle)
    (h : c = lib x c ⋒ guar (idv x)) : c = varV x (lib x c) := by
  rw [varV, ← introduce_local h, ← hi]

/-- `introduce_var_refine`, in this library's order. -/
theorem introduce_var_le {x : V} {c : C} (hi : idle ⨾ c ⨾ idle ≤ c)
    (h : lib x c ⋒ guar (idv x) ≤ c) : varV x (lib x c) ≤ c :=
  (seq_mono (seq_mono le_rfl (introduce_local_le h)) le_rfl).trans hi

/-- Liberating `x` in a block gives the liberated body: the guarantee is liberated away. -/
theorem lib_localV (x : V) (c : C) : lib x (localV C x c) = lib x (demand (idv x) ⋒ c) := by
  rw [localV, conj_comm, lib_conj, lib_guar_idv, chaos_conj]

end Junction

end RGAlgebra
