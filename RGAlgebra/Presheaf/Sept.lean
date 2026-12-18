import RGAlgebra.Presheaf.Liberation

/-!
# Convolution over spans of states: separation, septraction, liberation

Over a span of state types with legs `f : ι → α`, `g : ι → β` and `h : ι → γ`, the convolution of
two commands pulls them back to the apex, conjoins them weakly, and pushes forward:

    conv f g h c d = h_! (f* c ⋒ g* d)          (`Presheaf.conv`).

It is the shape of four constructions:

* weak conjunction, over the identity span (`conv_id`);
* separating conjunction `⊛`, over the span of splits of a state into two parts, the legs the
  two parts and their merge;
* septraction `P -⊛ X`, the same span with its legs rearranged: the part, the whole, and what is
  left (`Presheaf.sept`), whose right adjoint is coimplication `P ❀∗ R` (`Presheaf.coimp`);
* parallel composition, over the span of two threads' labels instead of states
  (`RGAlgebra.Labelled.par`).

Liberation is the closure of septraction and coimplication: take a `P`-part out, and put an
arbitrary one back, `E_P c = P ❀∗ (P -⊛ c)` (`Presheaf.lib`). When `P` is the unit of `⋒` and the
whole is the apex itself, septraction is pushing forward and coimplication pulling back
(`lib_unit`), so liberating a variable is liberation over the span that forgets it
(`cyl_eq_lib`). Nothing here asks more of the presheaf than its laws.

## Main definitions

* `Presheaf.conv`, `Presheaf.sept`, `Presheaf.coimp`, `Presheaf.lib`.

## Main results

* `conv_id` : over the identity span, convolution is weak conjunction.
* `sept_le_iff` : coimplication is right adjoint to septraction, when it keeps magic.
* `le_lib`, `lib_lib`, `lib_top` : liberation is a closure fixing abort.
* `lib_unit`, `cyl_eq_lib` : liberating a variable is septraction and coimplication by the unit
  of `⋒`, over the span forgetting it.
-/

universe u

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

namespace Presheaf

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

section Conv

variable {ι α β γ : Type} (f : ι → α) (g : ι → β) (h : ι → γ)

/-- Convolution over a span: pull back to the apex, conjoin weakly, push forward. -/
def conv (c : K α) (d : K β) : K γ := push h (pull f c ⋒ pull g d)

variable {f g h}

theorem conv_mono {c c' : K α} {d d' : K β} (hc : c ≤ c') (hd : d ≤ d') :
    conv f g h c d ≤ conv f g h c' d' :=
  (gc' h).monotone_l (conj_mono ((pull f).map_mono hc) ((pull g).map_mono hd))

/-- Convolution distributes over nonempty joins on the right. -/
theorem conv_sSup (c : K α) {S : Set (K β)} (hS : S.Nonempty) :
    conv f g h c (sSup S) = ⨆ d ∈ S, conv f g h c d := by
  rw [conv, (pull g).map_sSup' S, ← sSup_image, conj_sSup _ (hS.image _), (gc' h).l_iSup₂,
    iSup_image]
  rfl

omit [Presheaf K] in
/-- Over the identity span, convolution is weak conjunction. -/
theorem conv_id [Presheaf K] {σ : Type} (c d : K σ) : conv id id id c d = c ⋒ d := by
  rw [conv, pull_id, pull_id, push_id]

end Conv

/-! ### Septraction and coimplication -/

section Sept

variable {ι α β γ : Type} (f : ι → α) (g : ι → β) (h : ι → γ)

/-- Septraction, `P -⊛ X`: what is left of `X` once a `P`-part is taken out, over a span whose
legs are the part `f`, the whole `g` and the rest `h`. -/
abbrev sept (P : K α) (X : K β) : K γ := conv f g h P X

/-- Coimplication, `P ❀∗ R`: the largest command whose `P`-septraction is within `R`. -/
def coimp (P : K α) (R : K γ) : K β := sSup {X | sept f g h P X ≤ R}

/-- Liberation by `P`, `E_P c = P ❀∗ (P -⊛ c)`: take a `P`-part out, put an arbitrary one back. -/
def lib (P : K α) (c : K β) : K β := coimp f g h P (sept f g h P c)

variable {f g h} {P : K α}

/-- Coimplication is right adjoint to septraction, when septraction keeps magic. -/
theorem sept_le_iff (hP : sept f g h P ⊥ = ⊥) {X : K β} {R : K γ} :
    sept f g h P X ≤ R ↔ X ≤ coimp f g h P R := by
  refine ⟨fun hX => le_sSup hX, fun hX => (conv_mono le_rfl hX).trans ?_⟩
  rcases {X | sept f g h P X ≤ R}.eq_empty_or_nonempty with he | hne
  · rw [coimp, he, sSup_empty]
    exact (le_of_eq hP).trans bot_le
  · rw [coimp, conv_sSup _ hne]
    exact iSup₂_le fun _ hY => hY

theorem gc_sept_coimp (hP : sept f g h P ⊥ = ⊥) :
    GaloisConnection (sept f g h P) (coimp f g h P) :=
  fun _ _ => sept_le_iff hP

variable (hP : sept f g h P ⊥ = ⊥)
include hP

/-- Liberation is extensive. -/
theorem le_lib (c : K β) : c ≤ lib f g h P c := (gc_sept_coimp hP).le_u_l c

/-- And idempotent. -/
theorem lib_lib (c : K β) : lib f g h P (lib f g h P c) = lib f g h P c := by
  rw [lib, lib, (gc_sept_coimp hP).l_u_l_eq_l]

/-- And fixes abort. -/
theorem lib_top : lib f g h P (⊤ : K β) = ⊤ := top_unique (le_lib hP ⊤)

end Sept

/-! ### Liberation by the unit of `⋒` -/

section Unit

variable {ι α γ : Type} {f : ι → α} {h : ι → γ} {P : K α}

/-- Septraction by a part that pulls back to the unit of `⋒`, out of the whole itself, is
pushing forward. -/
theorem sept_unit (hU : ∀ Y, pull f P ⋒ Y = Y) (X : K ι) : sept f id h P X = push h X := by
  rw [sept, conv, pull_id, hU]

/-- So its coimplication is pulling back. -/
theorem coimp_unit (hU : ∀ Y, pull f P ⋒ Y = Y) (R : K γ) : coimp f id h P R = pull h R :=
  le_antisymm
    (sSup_le fun X hX => (gc h X R).mp (by rwa [Set.mem_ofPred_eq, sept_unit hU] at hX))
    (le_sSup (by rw [Set.mem_ofPred_eq, sept_unit hU]; exact (gc' h).l_u_le R))

/-- **Liberation by the unit of `⋒` is pulling back after pushing forward.** -/
theorem lib_unit (hU : ∀ Y, pull f P ⋒ Y = Y) (c : K ι) :
    lib f id h P c = pull h (push h c) := by
  rw [lib, coimp_unit hU, sept_unit hU]

variable {σ : Type} {V : Type*} [Vars σ V]

/-- **Liberating a variable is septraction and coimplication**: take out the unit of `⋒` over
the span that forgets the variable, and put an arbitrary one back. -/
theorem cyl_eq_lib (x : V) (c : K σ) :
    cyl x c = lib (id : σ → σ) id (rest x) (chaos : K σ) c := by
  rw [lib_unit (fun Y => by rw [pull_id, chaos_conj]), cyl]

end Unit

end Presheaf

end RGAlgebra
