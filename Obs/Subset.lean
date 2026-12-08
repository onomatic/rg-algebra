import Obs.StateMaps
import Obs.Atomic
import RGAlgebra.Invariant

/-!
# Commands along inclusions of subsets of states

Commands over observations indexed by states are an instance of `RGAlgebra.SubsetMaps`
(`Cmd.instSubsetMaps`): along the inclusion of a subset `R`, restricting is pulling back
(`Cmd.pullMapHom`) and extending is pushing forward with magic added outside `R`
(`Cmd.pushMap`). Most fields hold along any map of states and were proved as such: pulling back
preserves `⨾`, `nil`, steps and tests (`Cmd.pullMap_seq`, `IndexedObs.pullMap_map_nil`,
`Cmd.pullMap_stepCmd`, `Cmd.pullMap_test`) and `∥` (`Cmd.pullMap_par`), and Frobenius for `⋒`
holds under a leading test for the image (`Cmd.pushMap_conj_pullMap_test_seq`).

What is particular to inclusions is that a run staying in `R` lifts to a run of the subset
(`Cmd.within_le_pushMap_chaos`). Map the states by a retraction onto `R`: back in `σ`, the run
is unchanged. A run of finitely many steps by induction on them (`Cmd.map_eq_self_of_fin`), and
any run because it is determined by its finite prefixes (`Cmd.map_eq_self`). That every state
of a run in `within R` is in `R` (`Cmd.staysIn_of_mem_iter`) is shown for finite prefixes, by
induction against the observations that stay in `R` (`Cmd.stayCmd`).

## Main results

* `Cmd.pullMapHom` : pulling back along any map of states and labels is a map of command
  algebras.
* `Cmd.within_le_pushMap_chaos` : a run staying in `R` lifts to a run of `R`.
* `Cmd.instSubsetMaps` : commands along inclusions of subsets of states.
-/

namespace Obs

open Set SeqObs Flagged IndexedObs StepObs
open RGAlgebra (relOn SubsetMaps)

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]

namespace Cmd

variable {S L : Type}

theorem carrier_pullMap {O O' P₁ P₂ : Type*} [SeqObs O P₁] [SeqObs O' P₂] (F : SeqHom P₁ P₂)
    (d : Cmd (Flagged.fails P₂)) :
    (pullMap F d).carrier = Obs.pull (Flagged.map F) (map_mono F) d.carrier :=
  rfl

omit [StepObs P] in
/-- Pulling back along a map of states and labels preserves nonempty joins. -/
theorem pullMap_sSup {S' L' : Type} (h : S → S') (g : L → L')
    {T : Set (Cmd (Flagged.fails (P S' L')))} (hT : T.Nonempty) :
    pullMap (map (P := P) h g) (sSup T) = sSup (pullMap (map h g) '' T) := by
  ext1
  rw [carrier_pullMap, carrier_sSup_of_nonempty hT, carrier_sSup_of_nonempty (hT.image _),
    iSup_image]
  ext x
  simp [Obs.pull, carrier_pullMap]

omit [StepObs P] in
/-- Pulling back along any map of states and labels, as a map of command algebras. -/
noncomputable def pullMapHom {S' L' : Type} (h : S → S') (g : L → L') :
    RGAlgebra.SeqHom (Cmd (Flagged.fails (P S' L'))) (Cmd (Flagged.fails (P S L))) where
  toFun := pullMap (map h g)
  map_sSup' T := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [sSup_empty, pullMap_map_bot]
      simp
    · rw [pullMap_sSup h g hT, sSup_image]
  map_seq' := pullMap_seq (prefixLift h g)
  map_nil' := pullMap_map_nil h g

/-! ### Runs staying in a subset lift to it -/

section Lift

variable {σ : Type} (R : Set σ)

/-- Once it starts in `R`, every state the observation reaches is in `R`. -/
def StaysIn (p : P σ L) : Prop := src p ∈ R → ∀ q o, Prefix q p → tgt q = some o → o ∈ R

variable {R}

omit [IndexedObs P] [StepObs P] in
theorem StaysIn.of_prefix {p p' : P σ L} (h : Prefix p p') (hs : StaysIn R p') :
    StaysIn R p :=
  fun hp q o hq ho => hs (by rw [h.src_eq]; exact hp) q o (hq.trans h) ho

omit [StepObs P] in
theorem StaysIn.unit (o : σ) : StaysIn R (unit o : P σ L) := fun hp q o' hq ho => by
  rw [prefix_unit hq, tgt_unit] at ho
  rw [src_unit] at hp
  exact Option.some_injective _ ho ▸ hp

/-- A step into `R` keeps an observation in `R`. -/
theorem StaysIn.cat_step {s t : σ} {l : L} {q : P σ L} (hq : src q = t) (ht : t ∈ R)
    (h : StaysIn R q) : StaysIn R (cat (step s l t) q) := by
  intro hp q' o hq' ho
  rw [src_cat (tgt_step_eq hq), src_step] at hp
  rcases StepObs.cases q' with hu | ⟨l', t', q'', hq'', he⟩
  · have hs : src q' = s := by rw [← hq'.src_eq, src_cat (tgt_step_eq hq), src_step]
    rw [hu, tgt_unit, hs] at ho
    exact Option.some_injective _ ho ▸ hp
  · rw [he] at hq' ho
    obtain ⟨-, -, -, hpre⟩ := (prefix_cat_step_iff hq'' hq).mp hq'
    rw [tgt_cat (tgt_step_eq hq'')] at ho
    exact h (by rw [hq]; exact ht) q'' o hpre ho

variable (R)

/-- The observations that stay in `R` once they start there, and do not abort. -/
def stayCmd : Cmd (Flagged.fails (P σ L)) :=
  ⟨lowerClosure {y | StaysIn R y.obs ∧ (y.st ≠ .abort ∨ tgt y.obs = none)}, by
    rintro _ ⟨o, rfl⟩
    exact subset_lowerClosure ⟨StaysIn.unit o, Or.inl (by intro h; cases h)⟩⟩

variable {R}

omit [StepObs P] in
theorem staysIn_of_mem_stayCmd {x : Flagged (P σ L)} (hx : x ∈ (stayCmd R).carrier) :
    StaysIn R x.obs := by
  obtain ⟨y, ⟨hy, hya⟩, hxy⟩ := mem_lowerClosure.mp hx
  refine StaysIn.of_prefix ?_ hy
  rcases le_iff.mp hxy with e | ⟨-, h⟩ | ⟨ha, h⟩ | ⟨-, ha, r, hxr, hyr⟩ | ⟨e, -⟩
  · rw [e]
    exact Prefix.refl _
  · exact h
  · rw [h.eq_of_tgt_none (hya.resolve_left (not_not.mpr ha))]
    exact Prefix.refl _
  · rw [hyr.eq_of_tgt_none (hya.resolve_left (not_not.mpr ha))]
    exact hxr
  · rw [e]
    exact Prefix.refl _

/-- The observations staying in `R` are closed under steps into `R`. -/
theorem nil_sup_stepsCmd_seq_stayCmd_le {T : Set (σ × L × σ)}
    (hT : ∀ s l t, (s, l, t) ∈ T → t ∈ R) :
    (nil : Cmd (Flagged.fails (P σ L))) ⊔ stepsCmd T ⨾ stayCmd R ≤ stayCmd R := by
  refine sup_le (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨hu, hs⟩ := mem_nil.mp hx
    refine subset_lowerClosure ⟨?_, Or.inl hs⟩
    rw [hu]
    exact StaysIn.unit _
  · rcases mem_stepsCmd_seq.mp hx with hb | ⟨s, l, t, q, st, hsT, hq, hc, hle⟩
    · exact mem_of_mem_bot _ hb
    obtain ⟨y, ⟨hy, hya⟩, hqy⟩ := mem_lowerClosure.mp hc
    have hyt : src y.obs = t := (src_eq_of_le hqy).symm.trans hq
    refine (stayCmd R).carrier.lower (hle.trans ((cat_step_le_iff hq hyt).mpr ⟨rfl, rfl, rfl, hqy⟩))
      (subset_lowerClosure ⟨StaysIn.cat_step hyt (hT s l t hsT) hy, ?_⟩)
    change y.st ≠ .abort ∨ tgt (cat (step s l t) y.obs) = none
    rw [tgt_cat (tgt_step_eq hyt)]
    exact hya

variable [CompleteSteps P]

/-- Iterated steps into `R` stay in `R`. -/
theorem staysIn_of_mem_iter {T : Set (σ × L × σ)} (hT : ∀ s l t, (s, l, t) ∈ T → t ∈ R)
    {x : Flagged (P σ L)} (hx : x ∈ (RGAlgebra.iter (stepsCmd T)).carrier) :
    StaysIn R x.obs := by
  intro hp q o hq ho
  have hqx : (⟨q, .fail⟩ : Flagged (P σ L)) ∈ (RGAlgebra.iter (stepsCmd T)).carrier :=
    (RGAlgebra.iter (stepsCmd T)).carrier.lower (le_of_fail rfl hq) hx
  have hq' := le_of_guarded_fin (RGAlgebra.iter_unfold _).le
    (nil_sup_stepsCmd_seq_stayCmd_le hT) hqx (CompleteSteps.finSteps_of_tgt ho)
  exact staysIn_of_mem_stayCmd hq' (by rw [← hq.src_eq]; exact hp) q o (Prefix.refl q) ho

variable (R)

omit [CompleteSteps P] in
/-- A map of states fixing `R` fixes a run of finitely many steps staying in `R`. -/
theorem map_eq_self_of_fin (f : σ → σ) (hf : ∀ s ∈ R, f s = s) {p : P σ L} (hp : FinSteps p)
    (hs : ∀ q o, Prefix q p → tgt q = some o → o ∈ R) : map f id p = p := by
  revert hs
  induction hp with
  | unit o =>
    intro hs
    rw [(map f id).map_unit, obj_map, hf o (hs _ o (Prefix.refl _) (tgt_unit o))]
  | @cons s l t q hq _ ih =>
    intro hs
    have hst : tgt (step (P := P) s l t) = some (src q) := tgt_step_eq hq
    have hsR : s ∈ R := hs _ s (by
      have := unit_prefix (cat (step (P := P) s l t) q)
      rwa [src_cat hst, src_step] at this) (tgt_unit s)
    have htR : t ∈ R := hs _ t (prefix_cat hst) (tgt_step s l t)
    rw [(map f id).map_cat hst, map_step, hf s hsR, hf t htR, ih fun q' o hq' ho => ?_]
    · rfl
    have hst' : tgt (step (P := P) s l t) = some (src q') := by rw [← hq'.src_eq]; exact hst
    exact hs _ o (Prefix.cat_left hst' hq') (by rw [tgt_cat hst']; exact ho)

/-- A map of states fixing `R` fixes a run staying in `R`: it is determined by its finite
prefixes. -/
theorem map_eq_self (f : σ → σ) (hf : ∀ s ∈ R, f s = s) {p : P σ L}
    (hs : ∀ q o, Prefix q p → tgt q = some o → o ∈ R) : map f id p = p := by
  refine CompleteSteps.ext fun q hq => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := prefixLift f id h
    have hfin : FinSteps q₀ := by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hq.tgt_isSome
      rw [(map f id).tgt_map] at ho
      obtain ⟨o₀, ho₀, -⟩ := Option.map_eq_some_iff.mp ho
      exact CompleteSteps.finSteps_of_tgt ho₀
    rw [map_eq_self_of_fin R f hf hfin fun q' o hq' ho => hs q' o (hq'.trans hq₀) ho]
    exact hq₀
  · have := (map f id).map_prefix h
    rwa [map_eq_self_of_fin R f hf hq fun q' o hq' ho => hs q' o (hq'.trans h) ho] at this

/-- A run staying in `R` lifts to a run of `R`. -/
theorem within_le_pushMap_chaos :
    (RGAlgebra.within R : Cmd (Flagged.fails (P σ Agent))) ≤
      pushMap (map (P := P) (Subtype.val : R → σ) id) chaos := by
  intro x hx
  have hwc : (RGAlgebra.within R : Cmd (Flagged.fails (P σ Agent))) ≤
      RGAlgebra.RelyGuaranteeAlgebra.chaos := by
    refine (RGAlgebra.within_le_iter R).trans ?_
    rw [RGAlgebra.chaos_eq_iter (α := σ)]
    exact RGAlgebra.iter_mono (RGAlgebra.atom_mono (subset_univ _) (subset_univ _))
  have hc : x ∈ (chaos : Cmd (Flagged.fails (P σ Agent))).carrier := hwc hx
  change x ∈ (test R ⨾ RGAlgebra.iter (RGAlgebra.atom (relOn R) (relOn R) :
    Cmd (Flagged.fails (P σ Agent)))).carrier at hx
  rw [atom_eq_stepsCmd] at hx
  rcases mem_test_seq.mp hx with hb | ⟨hi, hsrc⟩
  · exact mem_pushMap.mpr (Or.inr hb)
  have hall := staysIn_of_mem_iter (fun s l t h => by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h.2) hi hsrc
  classical
  let r : σ → R := fun s => if hs : s ∈ R then ⟨s, hs⟩ else ⟨src x.obs, hsrc⟩
  have he : map (Subtype.val ∘ r) id x.obs = x.obs :=
    map_eq_self R _ (fun s hs => by simp [r, hs]) hall
  refine mem_pushMap.mpr (Or.inl ⟨⟨map r id x.obs, x.st⟩, ?_, le_of_eq (Flagged.ext ?_ rfl)⟩)
  · change x.st ≠ .abort ∨ tgt (map r id x.obs) = none
    rw [(map r id).tgt_map_none]
    exact hc
  · change x.obs = map Subtype.val id (map r id x.obs)
    rw [map_map]
    exact he.symm

end Lift

/-- Commands over observations indexed by states, along inclusions of subsets of states:
restrict and extend. -/
noncomputable instance instSubsetMaps [CompleteSteps P] :
    SubsetMaps (fun σ => Cmd (Flagged.fails (P σ Agent))) where
  restrict R := pullMapHom (Subtype.val : R → _) id
  extend R := pushMap (map (P := P) (Subtype.val : R → _) id)
  gc _ c d := gc_pushMap_pullMap _ c d
  restrict_step _ r := pullMap_stepCmd Subtype.val Agent.prog r
  restrict_env _ r := pullMap_stepCmd Subtype.val Agent.env r
  restrict_test _ p := pullMap_test Subtype.val p
  restrict_par _ c d := pullMap_par Subtype.val c d
  extend_conj_restrict R c d :=
    pushMap_conj_pullMap_test_seq (prefixLift _ _) (range_incl (P := P) R Agent).ge c d
  within_le_extend R := within_le_pushMap_chaos R

end Cmd

noncomputable example : SubsetMaps (fun σ => Cmd (Flagged.fails (Runs σ Agent))) :=
  inferInstance

end Obs
