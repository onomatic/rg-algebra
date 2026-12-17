import RGAlgebra.Presheaf.Basic
import RGAlgebra.Liberation
import RGAlgebra.AtomicSteps

/-!
# Liberation in the presheaf layer

A variable `x` of a state splits it into `x` and the rest (`RGAlgebra.Rest`). Projecting to the
rest is onto, and liberating `x` is pulling back after pushing forward along it,

    E x c = rest* ∃_rest c          (`Presheaf.cyl`),

the cylindrification of a valuation algebra in its domain-free form: push `c` onto the rest,
forgetting `x`, and pull it back, letting `x` be anything. It stays over the one state type.

Pushing forward along a map onto preserves tests and steps, taking their predicates and
relations to their images (`push_test`, `push_step`, `push_env`), from the lifting laws; pulling
back preserves them by preimage. So tests and steps are liberated as their predicates and
relations, `⋒` is modular by Frobenius (`push_conj_pull`), and liberation is a closure, all from
the presheaf laws. The rest of Meinicke and Hayes's laws ask for more of the maps to the rests
(`CylLaws`): Frobenius for `⊓` and `∥`, pulling back preserving joins, and the liberations of
two variables commuting. Given these, `Presheaf.liberation` makes the commands over each state
type an instance of `RGAlgebra.Liberation`. The runs model satisfies them
(`Obs.Cmd.cylLaws`).

## Main results

* `push_test`, `push_step`, `push_env` : along a map onto, pushing forward takes tests and steps
  to the images of their predicates and relations.
* `cyl_test`, `cyl_step`, `cyl_env`, `cyl_conj`, `le_cyl`, `cyl_cyl` : laws of liberation that
  hold in any presheaf.
* `Presheaf.liberation` : with `CylLaws`, liberation along the rests is an instance of
  `RGAlgebra.Liberation`.
-/

universe u v

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps

namespace Presheaf

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

section Onto

variable {σ ρ : Type} (h : σ → ρ) (hh : Function.Surjective h)

theorem pull_inf (c d : K ρ) : pull h (c ⊓ d) = pull h c ⊓ pull h d := by
  rw [← sInf_pair, pull_sInf, iInf_pair]

theorem push_sSup (S : Set (K σ)) : push h (sSup S) = ⨆ c ∈ S, push h c :=
  (gc' h).l_sSup

include hh in
/-- Along a map onto, pushing a test forward takes the image of its predicate. -/
theorem push_test (p : Set σ) : push h (τ p : K σ) = τ (h '' p) := by
  refine le_antisymm ((gc h _ _).mpr ?_) (test_image_le h hh p)
  rw [pull_test]
  exact test_mono (Set.subset_preimage_image h p)

/-- The image of a relation along a map of states. -/
def relImg (r : Set (σ × σ)) : Set (ρ × ρ) := Prod.map h h '' r

theorem relImg_eq_sSup (r : Set (σ × σ)) :
    relImg h r = sSup ((fun e : σ × σ => ({(h e.1, h e.2)} : Set (ρ × ρ))) '' r) := by
  ext q
  simp only [relImg, Set.mem_image, Prod.map, Set.sSup_eq_sUnion, Set.mem_sUnion,
    exists_exists_and_eq_and, Set.mem_singleton_iff]
  exact ⟨fun ⟨e, he, hq⟩ => ⟨e, he, hq.symm⟩, fun ⟨e, he, hq⟩ => ⟨e, he, hq.symm⟩⟩

theorem subset_relPre_relImg (r : Set (σ × σ)) : r ⊆ relPre h (relImg h r) :=
  fun e he => ⟨e, he, rfl⟩

include hh in
/-- One step lifts, from its first state to its last: `τ {h a} ⨾ atom g r` with `g` and `r`
the image of one pair or empty, below the push of the same from `a`. -/
theorem single_le_push {a b : σ} {g r : Set (ρ × ρ)} {g' r' : Set (σ × σ)}
    (hg : ∀ t', (h a, t') ∈ g → t' = h b ∧ (a, b) ∈ g')
    (hr : ∀ t', (h a, t') ∈ r → t' = h b ∧ (a, b) ∈ r') :
    (τ {h a} ⨾ atom g r : K ρ) ≤ push h (τ {a} ⨾ atom g' r') := by
  have hτ : (τ {h a} : K ρ) ≤ push h (nil ⨾ τ {a}) := by
    rw [nil_seq, push_test h hh, Set.image_singleton]
  refine (seq_mono_left hτ _).trans ?_
  have hl := push_seq_atom_le h hh {a} g r g' r'
    (fun s hs t' ht' => by
      rw [Set.mem_singleton_iff.mp hs] at ht' ⊢
      obtain ⟨rfl, hab⟩ := hg t' ht'
      exact ⟨b, rfl, hab⟩)
    (fun s hs t' ht' => by
      rw [Set.mem_singleton_iff.mp hs] at ht' ⊢
      obtain ⟨rfl, hab⟩ := hr t' ht'
      exact ⟨b, rfl, hab⟩) (nil : K σ)
  simpa only [nil_seq] using hl

omit [Presheaf K] in
theorem test_seq_step_single (p : σ × σ) : (τ {p.1} ⨾ π {p} : K σ) = π {p} := by
  rw [test_step]
  congr 1
  ext q
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun hq => hq.1, fun hq => ⟨hq, by rw [hq]⟩⟩

omit [Presheaf K] in
theorem test_seq_env_single (p : σ × σ) : (τ {p.1} ⨾ ε {p} : K σ) = ε {p} := by
  rw [test_env]
  congr 1
  ext q
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun hq => hq.1, fun hq => ⟨hq, by rw [hq]⟩⟩

include hh in
/-- Along a map onto, pushing a program step forward takes the image of its relation. -/
theorem push_step (r : Set (σ × σ)) : push h (π r : K σ) = π (relImg h r) := by
  refine le_antisymm ((gc h _ _).mpr ?_) ?_
  · rw [pull_step]
    exact step_mono (subset_relPre_relImg h r)
  · rw [relImg_eq_sSup, step_sSup]
    refine iSup₂_le ?_
    rintro _ ⟨e, he, rfl⟩
    have hl := single_le_push (K := K) h hh (a := e.1) (b := e.2) (g := {(h e.1, h e.2)})
      (r := ∅) (g' := {e}) (r' := ∅)
      (fun t' ht' => ⟨(Prod.mk.inj (Set.mem_singleton_iff.mp ht')).2, rfl⟩)
      (fun _ ht' => ht'.elim)
    rw [atom_step, atom_step, test_seq_step_single (h e.1, h e.2)] at hl
    refine hl.trans ((gc' h).monotone_l ?_)
    rw [test_seq_step_single e]
    exact step_mono (Set.singleton_subset_iff.mpr he)

include hh in
/-- And an environment step. -/
theorem push_env (r : Set (σ × σ)) : push h (ε r : K σ) = ε (relImg h r) := by
  refine le_antisymm ((gc h _ _).mpr ?_) ?_
  · rw [pull_env]
    exact env_mono (subset_relPre_relImg h r)
  · rw [relImg_eq_sSup, env_sSup]
    refine iSup₂_le ?_
    rintro _ ⟨e, he, rfl⟩
    have hl := single_le_push (K := K) h hh (a := e.1) (b := e.2) (g := ∅)
      (r := {(h e.1, h e.2)}) (g' := ∅) (r' := {e}) (fun _ ht' => ht'.elim)
      (fun t' ht' => ⟨(Prod.mk.inj (Set.mem_singleton_iff.mp ht')).2, rfl⟩)
    rw [atom_empty, atom_empty, test_seq_env_single (h e.1, h e.2)] at hl
    refine hl.trans ((gc' h).monotone_l ?_)
    rw [test_seq_env_single e]
    exact env_mono (Set.singleton_subset_iff.mpr he)

end Onto

section Cyl

variable {σ : Type} {V : Type v} [Vars σ V]

/-- Liberating `x`: push onto the rest, forgetting `x`, and pull back, letting it be anything. -/
def cyl (x : V) (c : K σ) : K σ := pull (rest x) (push (rest x) c)

theorem rest_surjective (x : V) : Function.Surjective (rest x : σ → Rest (Vars.lens x)) :=
  Quotient.mk_surjective

theorem le_cyl (x : V) (c : K σ) : c ≤ cyl x c := le_pull_push _ c

theorem cyl_cyl (x : V) (c : K σ) : cyl x (cyl x c) = cyl x c :=
  (gc' (rest x)).u_l_u_eq_u _

theorem relPre_rest_relImg (x : V) (r : Set (σ × σ)) :
    relPre (rest x) (relImg (rest x) r) = libR x r := by
  ext e
  simp only [mem_relPre, relImg, Set.mem_image, Prod.map, Prod.mk.injEq, libR, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, ha, hb⟩
    exact ⟨a, b, vary_symm (rest_eq_rest.mp ha), hab, rest_eq_rest.mp hb⟩
  · rintro ⟨a, b, ha, hab, hb⟩
    exact ⟨⟨a, b⟩, hab, rest_eq_rest.mpr (vary_symm ha), rest_eq_rest.mpr hb⟩

theorem cyl_test (x : V) (p : Set σ) : cyl x (τ p : K σ) = τ (libS x p) := by
  rw [cyl, push_test _ (rest_surjective x), pull_test]
  congr 1
  ext s
  simp only [Set.mem_preimage, Set.mem_image, libS, Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, vary_symm (rest_eq_rest.mp e)⟩,
    fun ⟨t, ht, e⟩ => ⟨t, ht, rest_eq_rest.mpr (vary_symm e)⟩⟩

theorem cyl_step (x : V) (r : Set (σ × σ)) : cyl x (π r : K σ) = π (libR x r) := by
  rw [cyl, push_step _ (rest_surjective x), pull_step, relPre_rest_relImg]

theorem cyl_env (x : V) (r : Set (σ × σ)) : cyl x (ε r : K σ) = ε (libR x r) := by
  rw [cyl, push_env _ (rest_surjective x), pull_env, relPre_rest_relImg]

/-- Modularity for `⋒`, by Frobenius. -/
theorem cyl_conj (x : V) (c d : K σ) : cyl x (c ⋒ cyl x d) = cyl x c ⋒ cyl x d := by
  rw [cyl, cyl, cyl, push_conj_pull _ (rest_surjective x), pull_conj _ (rest_surjective x)]

variable (K σ V) in
/-- What liberation along the rests needs beyond the presheaf laws. -/
structure CylLaws : Prop where
  /-- Frobenius for `⊓`. -/
  push_inf_pull (x : V) (c : K σ) (d : K (Rest (Vars.lens (α := σ) x))) :
    push (rest x) (c ⊓ pull (rest x) d) = push (rest x) c ⊓ d
  /-- Frobenius for `∥`. -/
  push_par_pull (x : V) (c : K σ) (d : K (Rest (Vars.lens (α := σ) x))) :
    push (rest x) (c ∥ pull (rest x) d) = push (rest x) c ∥ d
  /-- Liberations of two variables commute. -/
  cyl_comm (x y : V) (c : K σ) : cyl x (cyl y c) = cyl y (cyl x c)

/-- Liberation along the rests, given `CylLaws`. -/
@[reducible] def liberation (hK : CylLaws K σ V) : Liberation (K σ) σ V where
  lib := cyl
  le_lib := le_cyl
  lib_inf x c d := by rw [cyl, cyl, cyl, hK.push_inf_pull, pull_inf]
  lib_comm := hK.cyl_comm
  lib_sSup x S := by
    rw [cyl, push_sSup, ← sSup_image, (pull (rest x)).map_sSup', iSup_image]
    rfl
  lib_test := cyl_test
  lib_step := cyl_step
  lib_env := cyl_env
  lib_par x c d := by rw [cyl, cyl, cyl, hK.push_par_pull, pull_par]
  lib_conj := cyl_conj

theorem lift_rest {x : V} {Q : Set σ} {g g' : Set (σ × σ)} (hgf : libR x g = g)
    (hg : ∀ s ∈ Q, ∀ t', (s, t') ∈ g → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ g') :
    ∀ s ∈ Q, ∀ t', (rest x s, t') ∈ relImg (rest x) g → ∃ t ∈ Q, rest x t = t' ∧ (s, t) ∈ g' := by
  rintro s hs _ ⟨⟨a, b⟩, hab, e⟩
  simp only [Prod.map, Prod.mk.injEq] at e
  obtain ⟨ha, rfl⟩ := e
  have hsb : (s, b) ∈ g := hgf ▸ ⟨a, b, vary_symm (rest_eq_rest.mp ha), hab, vary_refl x b⟩
  obtain ⟨t, htQ, hbt, hst⟩ := hg s hs b hsb
  exact ⟨t, htQ, (rest_eq_rest.mpr hbt).symm, hst⟩

theorem lift_rest_atom {x : V} {Q : Set σ} {g g' : Set (σ × σ)} (hgf : libR x g = g)
    (hg : ∀ s ∈ Q, ∀ t', (s, t') ∈ g → ∃ t, (t', t) ∈ vary x ∧ (s, t) ∈ g') :
    ∀ s ∈ Q, ∀ t', (rest x s, t') ∈ relImg (rest x) g → ∃ t, rest x t = t' ∧ (s, t) ∈ g' := by
  rintro s hs _ ⟨⟨a, b⟩, hab, e⟩
  simp only [Prod.map, Prod.mk.injEq] at e
  obtain ⟨ha, rfl⟩ := e
  have hsb : (s, b) ∈ g := hgf ▸ ⟨a, b, vary_symm (rest_eq_rest.mp ha), hab, vary_refl x b⟩
  obtain ⟨t, hbt, hst⟩ := hg s hs b hsb
  exact ⟨t, (rest_eq_rest.mpr hbt).symm, hst⟩

theorem pull_rest_atom (x : V) {g r : Set (σ × σ)} (hgf : libR x g = g) (hrf : libR x r = r) :
    pull (rest x) (atom (relImg (rest x) g) (relImg (rest x) r) : K (Rest (Vars.lens x))) =
      atom g r := by
  rw [pull_atom, relPre_rest_relImg, relPre_rest_relImg, hgf, hrf]

/-- The junction law, from the presheaf's. -/
theorem cyl_seq_iter (x : V) (c : K σ) (Q : Set σ) {g r g' r' : Set (σ × σ)}
    (hgf : libR x g = g) (hrf : libR x r = r) (hg' : g' ⊆ g) (hr' : r' ⊆ r)
    (hg : ∀ s ∈ Q, ∀ t', (s, t') ∈ g → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (s, t') ∈ r → ∃ t ∈ Q, (t', t) ∈ vary x ∧ (s, t) ∈ r') :
    cyl x (c ⨾ τ Q ⨾ iter (atom g' r')) = cyl x (c ⨾ τ Q) ⨾ iter (atom g r) := by
  rw [cyl, push_seq_iter (rest x) (rest_surjective x) Q (lift_rest hgf hg) (lift_rest hrf hr)
    (by rw [relPre_rest_relImg, hgf]; exact hg') (by rw [relPre_rest_relImg, hrf]; exact hr'),
    (pull (rest x)).map_seq, pull_iter, pull_rest_atom x hgf hrf]
  rfl

/-- The junction law for one step, from the presheaf's. -/
theorem cyl_seq_atom_le (x : V) (c : K σ) (Q : Set σ) {g r g' r' : Set (σ × σ)}
    (hgf : libR x g = g) (hrf : libR x r = r)
    (hg : ∀ s ∈ Q, ∀ t', (s, t') ∈ g → ∃ t, (t', t) ∈ vary x ∧ (s, t) ∈ g')
    (hr : ∀ s ∈ Q, ∀ t', (s, t') ∈ r → ∃ t, (t', t) ∈ vary x ∧ (s, t) ∈ r') :
    cyl x (c ⨾ τ Q) ⨾ atom g r ≤ cyl x (c ⨾ τ Q ⨾ atom g' r') := by
  rw [cyl, cyl, ← pull_rest_atom x hgf hrf, ← (pull (rest x)).map_seq]
  exact (pull (rest x)).map_mono (push_seq_atom_le (rest x) (rest_surjective x) Q _ _ g' r'
    (lift_rest_atom hgf hg) (lift_rest_atom hrf hr) c)

/-- Liberating a sequence lies within the sequence of liberations: pushing forward is lax. -/
theorem cyl_seq_le (x : V) (c d : K σ) : cyl x (c ⨾ d) ≤ cyl x c ⨾ cyl x d := by
  rw [cyl, cyl, cyl, ← (pull (rest x)).map_seq]
  exact (pull (rest x)).map_mono (push_seq_le (rest x) c d)

/-- Aborting after a liberated run lifts, from the presheaf's. -/
theorem cyl_seq_top (x : V) (c : K σ) : cyl x c ⨾ ⊤ ≤ cyl x (c ⨾ ⊤) := by
  calc cyl x c ⨾ ⊤ = pull (rest x) (push (rest x) c ⨾ ⊤) := by
        rw [cyl, (pull (rest x)).map_seq, pull_top]
    _ ≤ cyl x (c ⨾ ⊤) := (pull (rest x)).map_mono (push_seq_top (rest x) (rest_surjective x) c)

/-- With the junction law, from the presheaf's. -/
@[reducible] def liberationJunction (hK : CylLaws K σ V) : LiberationJunction (K σ) σ V where
  toLiberation := liberation hK
  lib_seq_iter := cyl_seq_iter
  lib_seq_atom_le := cyl_seq_atom_le
  lib_seq_le := cyl_seq_le
  lib_seq_top := cyl_seq_top

end Cyl

end Presheaf

end RGAlgebra
