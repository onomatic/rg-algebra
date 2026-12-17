import RGAlgebra.LocalVar
import RGAlgebra.RGSpec
import RGAlgebra.Within

/-!
# Commands free of a variable

A command is free of `x` when liberating `x` leaves it as it is (`Liberation.Free`). With the
junction class, liberating a sequence lies within the sequence of liberations, so commands free
of `x` are closed under sequencing and both iterations, as well as under the lattice and
concurrency operators. Tests and steps whose predicates and relations ignore `x` are free of
it, and so are the specifications built from them: liberating `x` in a rely-guarantee
specification that does not mention `x` changes nothing (`free_rgt`). Data refinement with
local variables uses this for the concrete specification (`RGAlgebra.hideV_of_rgt`).

## Main results

* `Liberation.Free.seq`, `free_iter`, `free_fiter`.
* `free_test`, `free_step`, `free_env`, `free_atom`, `free_assert`, `free_chaos`, `free_skip`.
* `free_rgSpec`, `free_pspec`, `free_tspec`, `free_rgt`.
-/

universe u v

namespace RGAlgebra

open SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps Liberation

section Relations

variable {α : Type u} {V : Type v} [Vars α V] {x : V}

theorem libR_empty (x : V) : libR x (∅ : Set (α × α)) = ∅ :=
  Set.subset_empty_iff.mp fun _ ⟨_, _, _, h, _⟩ => absurd h (Set.notMem_empty _)

/-- A relation that ignores `x` does so in its complement. -/
theorem libR_compl {r : Set (α × α)} (hr : libR x r = r) : libR x rᶜ = rᶜ := by
  refine Set.Subset.antisymm ?_ (subset_libR x _)
  rintro e ⟨a, b, hea, hab, hbe⟩ he
  exact hab (hr ▸ (⟨e.1, e.2, vary_symm hea, he, vary_symm hbe⟩ : (a, b) ∈ libR x r))

/-- A predicate that ignores `x` does so in its complement. -/
theorem libS_compl {p : Set α} (hp : libS x p = p) : libS x pᶜ = pᶜ := by
  refine Set.Subset.antisymm ?_ (subset_libS x _)
  rintro s ⟨t, ht, hst⟩ hs
  exact ht (hp ▸ (⟨s, hs, vary_symm hst⟩ : t ∈ libS x p))

/-- And in an intersection with another. -/
theorem libR_inter {r s : Set (α × α)} (hr : libR x r = r) (hs : libR x s = s) :
    libR x (r ∩ s) = r ∩ s := by
  refine Set.Subset.antisymm ?_ (subset_libR x _)
  rintro e ⟨a, b, hea, ⟨hr', hs'⟩, hbe⟩
  exact ⟨hr ▸ (⟨a, b, hea, hr', hbe⟩ : e ∈ libR x r), hs ▸ (⟨a, b, hea, hs', hbe⟩ : e ∈ libR x s)⟩

end Relations

variable {C : Type*} {α : Type u} {V : Type v} [RelyGuaranteeAlgebra C] [Tests C (Set α)]
  [SyncSteps C α] [Vars α V] [LiberationJunction C α V] {x : V}

/-- Commands free of `x` are closed under sequencing. -/
theorem Liberation.Free.seq {c d : C} (hc : Free x c) (hd : Free x d) : Free x (c ⨾ d) := by
  unfold Free at *
  refine le_antisymm ((LiberationJunction.lib_seq_le x c d).trans ?_) (le_lib x _)
  rw [hc, hd]

/-- And under iteration. -/
theorem free_iter {c : C} (hc : Free x c) : Free x (iter c) := by
  unfold Free at *
  refine le_antisymm ?_ (le_lib x _)
  have h : lib x (iter c) ≤ nil ⊔ c ⨾ lib x (iter c) := by
    conv_lhs => rw [iter_unfold]
    rw [lib_sup, lib_nil]
    refine sup_le_sup le_rfl ((LiberationJunction.lib_seq_le x c (iter c)).trans ?_)
    rw [hc]
  exact (iter_induct h).trans (seq_nil _).le

/-- And under finite iteration: the commands whose liberation lies within `fiter c` are closed
under `c` in front. -/
theorem free_fiter {c : C} (hc : Free x c) : Free x (fiter c) := by
  unfold Free at *
  refine le_antisymm ?_ (le_lib x _)
  set Y : C := sSup {z | lib x z ≤ fiter c}
  have hY : lib x Y ≤ fiter c := by
    rw [lib_sSup]
    exact iSup₂_le fun z hz => hz
  have hnil : (nil : C) ≤ Y := le_sSup (show lib x (nil : C) ≤ fiter c by
    rw [lib_nil, fiter_unfold]
    exact le_sup_left)
  have hcY : c ⨾ Y ≤ Y := le_sSup (show lib x (c ⨾ Y) ≤ fiter c by
    refine (LiberationJunction.lib_seq_le x c Y).trans ?_
    rw [hc, fiter_unfold c]
    exact le_sup_of_le_right (seq_mono_right _ hY))
  have h := fiter_induct (d := (nil : C)) (sup_le hnil hcY)
  rw [seq_nil] at h
  exact (lib_mono x h).trans hY

theorem free_test {p : Set α} (hp : libS x p = p) : Free x (τ p : C) := by
  unfold Free
  rw [lib_test, hp]

theorem free_step {r : Set (α × α)} (hr : libR x r = r) : Free x (π r : C) := by
  unfold Free
  rw [lib_step, hr]

theorem free_env {r : Set (α × α)} (hr : libR x r = r) : Free x (ε r : C) := by
  unfold Free
  rw [lib_env, hr]

theorem free_atom {g r : Set (α × α)} (hg : libR x g = g) (hr : libR x r = r) :
    Free x (atom g r : C) :=
  (free_step hg).sup (free_env hr)

theorem free_top : Free x (⊤ : C) := lib_top x

/-- An assertion of a predicate that ignores `x`. -/
theorem free_assert {p : Set α} (hp : libS x p = p) : Free x (assert p : C) :=
  (free_test hp).sup ((free_test (libS_compl hp)).seq free_top)

theorem free_chaos : Free x (chaos : C) := by
  rw [chaos_eq_iter]
  exact free_iter (free_atom (libR_univ x) (libR_univ x))

theorem free_skip : Free x (skip : C) := by
  rw [skip_eq (C := C) (α := α)]
  exact free_iter (free_env (libR_univ x))

/-- A rely-guarantee specification whose relations ignore `x`. -/
theorem free_rgSpec {r g : Set (α × α)} (hr : libR x r = r) (hg : libR x g = g) :
    Free x (rgSpec r g : C) := by
  rw [rgSpec_eq_iter_abort]
  exact free_iter ((free_atom hg hr).sup ((free_env (libR_compl hr)).seq free_top))

theorem free_guar {g : Set (α × α)} (hg : libR x g = g) : Free x (guar g : C) :=
  free_rgSpec (libR_univ x) hg

theorem free_rely {r : Set (α × α)} (hr : libR x r = r) : Free x (rely r : C) :=
  free_rgSpec hr (libR_univ x)

/-- Partial correctness for a relation that ignores `x`: liberated, a run from a state related
to `s` up to `x` ends related to it up to `x`, which `q` does not see. -/
theorem free_pspec {q : Set (α × α)} (hq : libR x q = q) : Free x (pspec q : C) := by
  unfold Free
  refine le_antisymm ?_ (le_lib x _)
  rw [pspec]
  conv_lhs => rw [relSpec, lib_iSup]
  refine iSup_le fun s => ?_
  set T : Set α := libS x (relImage q s)
  have hlib : lib x (τ {s} ⨾ chaos ⨾ τ (relImage q s) : C) ≤ τ (libS x {s}) ⨾ chaos ⨾ τ T := by
    refine (LiberationJunction.lib_seq_le x _ _).trans (seq_mono ?_ ?_)
    · refine (LiberationJunction.lib_seq_le x _ _).trans ?_
      rw [lib_test, free_chaos]
    · rw [lib_test]
  refine hlib.trans (le_relSpec ((seq_mono_left (test_seq_le _ _) _).trans ?_) fun u => ?_)
  · calc (chaos ⨾ τ T : C) ≤ chaos ⨾ skip := seq_mono_right _ (test_le_skip T)
      _ ≤ chaos ⨾ chaos := by
          refine seq_mono_right _ ?_
          rw [skip_eq (C := C) (α := α), chaos_eq_iter]
          exact iter_mono le_sup_right
      _ = chaos := chaos_seq_chaos α
  by_cases hu : u ∈ libS x {s}
  · -- From a state related to `s` up to `x`, the end is related by `q`.
    have hT : T ⊆ relImage q u := by
      rintro t ⟨t₀, ht₀, htt₀⟩
      obtain ⟨s', rfl, hus⟩ := hu
      exact hq ▸ (⟨s', t₀, hus, ht₀, vary_symm htt₀⟩ : (u, t) ∈ libR x q)
    calc (τ {u} ⨾ (τ (libS x {s}) ⨾ chaos ⨾ τ T) : C) ≤ τ (libS x {s}) ⨾ chaos ⨾ τ T :=
          test_seq_le _ _
      _ = τ (libS x {s}) ⨾ chaos ⨾ τ T ⨾ τ (relImage q u) := by
          rw [SeqAlgebra.seq_assoc _ (τ T), test_seq, inf_eq_left.mpr hT]
  · have he : ({u} : Set α) ⊓ libS x {s} = ⊥ :=
      Set.eq_empty_of_forall_notMem fun v ⟨hv, hv'⟩ => hu (Set.mem_singleton_iff.mp hv ▸ hv')
    rw [HTriple, ← SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc, test_seq, he, test_bot,
      magic_seq, magic_seq]
    exact bot_le

theorem free_terminate : Free x (terminate : C) := by
  unfold terminate
  exact (free_fiter (free_atom (libR_univ x) (libR_univ x))).seq free_skip

theorem free_tspec {q : Set (α × α)} (hq : libR x q = q) : Free x (tspec q : C) :=
  (free_pspec hq).conj free_terminate

/-- **A rely-guarantee specification that does not mention `x` is free of it.** -/
theorem free_rgt {r g q : Set (α × α)} (hr : libR x r = r) (hg : libR x g = g)
    (hq : libR x q = q) : Free x (rgt r g q : C) :=
  ((free_guar hg).conj (free_rely hr)).conj (free_tspec hq)

end RGAlgebra
