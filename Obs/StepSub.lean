import Obs.ConjCut
import Obs.Subsystem
import Obs.RGA
import RGAlgebra.Presheaf.Subsystems

/-!
# Guarantees as images of subsystems

A set of steps `E` is a transition system inside the one of all steps. Its runs, those every
finite prefix of which is a path of steps of `E` (`StepSub.AllSteps`), contain the units and are
closed under concatenation and under factors: they are a subsystem of all runs
(`StepSub.allSteps`, an `Obs.Subsystem`). So they are observations in their own right
(`StepSub.Sub`), and including them among all runs (`StepSub.incl`) changes no state and lifts
prefixes.

Everything a run inside `E` does without aborting, pushed forward, is a command on all runs
(`StepSub.subImage`). As the image of a subsystem it distributes over `⨾`
(`StepSub.subImage_conj_seq`, from `Obs.Subsystem.image_conj_seq`): conjoining it is restricting
to `E` and including back, and both preserve `⨾`. Steps are used only to show that the runs
inside `E` form a subsystem.

Steps enter only to say which command this is: the iterated steps of `E`
(`StepSub.subImage_eq_iter`). A run inside `E` is a step of `E` and then a run inside `E`, so the
image is below the iteration by coinduction; finitely many steps of `E` stay inside `E`, by
induction, and an observation all of whose finite prefixes do is inside `E`, by completeness.

A guarantee is the image of the subsystem whose program steps are in `g`
(`StepSub.guar_eq_subImage`). So runs have the mixin `RGAlgebra.GuarSeq` (`Cmd.instGuarSeq`): a
guarantee constrains every step of the program, so it is the image of the system with only
those steps, and images split.

## Main results

* `StepSub.allSteps` : the runs inside a set of steps are a subsystem of all runs.
* `StepSub.Sub`, `StepSub.incl` : the runs inside a set of steps, and their inclusion.
* `StepSub.subImage_conj_seq` : the image of what they do distributes over `⨾`.
* `StepSub.subImage_eq_iter` : it is the iterated steps of the set.
* `StepSub.guar_eq_subImage` : a guarantee is such an image.
* `Cmd.instGuarSeq` : runs have the mixin `RGAlgebra.GuarSeq`.
* `Cmd.instSubsystems` : runs have the subsystems of `RGAlgebra.Subsystems`.
-/

namespace Obs

namespace StepSub

open Set SeqObs StepObs Flagged Cmd

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  {S L : Type} (E : Set (S × L × S))

/-- Finitely many steps, each in `E`. -/
inductive EPath : P S L → Prop
  | unit (o : S) : EPath (unit o)
  | cons {s : S} {l : L} {t : S} {q : P S L} :
      (s, l, t) ∈ E → src q = t → EPath q → EPath (cat (step s l t) q)

variable {E}

theorem EPath.append {p q : P S L} (hp : EPath E p) (h : tgt p = some (src q))
    (hq : EPath E q) : EPath E (cat p q) := by
  induction hp generalizing q with
  | unit o =>
    rw [tgt_unit] at h
    rw [Option.some_injective _ h, unit_cat]
    exact hq
  | @cons s l t q' hE hq' _ ih =>
    have h' : tgt q' = some (src q) := by rwa [tgt_cat (tgt_step_eq hq')] at h
    rw [cat_assoc (tgt_step_eq hq') h']
    exact EPath.cons hE ((src_cat h').trans hq') (ih h' hq)

theorem EPath.of_cat_step {s : S} {l : L} {t : S} {q : P S L} (hq : src q = t)
    (h : EPath E (cat (step s l t) q)) : (s, l, t) ∈ E ∧ EPath E q := by
  generalize hp : cat (step s l t) q = p at h
  cases h with
  | unit o => exact absurd hp (cat_step_ne_unit hq o)
  | cons hE hq' h' =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := cat_step_inj hq' hq hp.symm
    exact ⟨hE, h'⟩

/-- What follows a finite part of a path of `E` is a path of `E`. -/
theorem EPath.of_append {p m : P S L} (hp : FinSteps p) (h : tgt p = some (src m))
    (hpm : EPath E (cat p m)) : EPath E m := by
  induction hp generalizing m with
  | unit o =>
    rw [tgt_unit] at h
    rwa [Option.some_injective _ h, unit_cat] at hpm
  | @cons s l t q' hq' _ ih =>
    have h' : tgt q' = some (src m) := by rwa [tgt_cat (tgt_step_eq hq')] at h
    rw [cat_assoc (tgt_step_eq hq') h'] at hpm
    exact ih h' (EPath.of_cat_step ((src_cat h').trans hq') hpm).2

variable (E) in
/-- A run inside `E`: every finite prefix is a path of steps of `E`. -/
def AllSteps (p : P S L) : Prop := ∀ q, Prefix q p → tgt q ≠ none → EPath E q

theorem allSteps_of_prefix {p q : P S L} (h : Prefix q p) (hp : AllSteps E p) :
    AllSteps E q := fun m hm hf => hp m (hm.trans h) hf

theorem allSteps_unit (o : S) : AllSteps E (unit o : P S L) := fun q hq _ => by
  rw [IndexedObs.prefix_unit hq]; exact EPath.unit o

theorem allSteps_cat {p q : P S L} (h : tgt p = some (src q)) (hp : AllSteps E p)
    (hq : AllSteps E q) : AllSteps E (cat p q) := fun m hm hf => by
  rcases LinearPrefix.prefix_total hm (prefix_cat h) with hmp | hpm
  · exact hp m hmp hf
  · obtain ⟨r, hr, rfl⟩ := hpm.exists_cat h
    have hrq : Prefix r q := prefix_of_prefix_cat hr h hm
    have hrf : tgt r ≠ none := by rwa [tgt_cat hr] at hf
    exact (hp p (Prefix.refl p) (by rw [h]; exact Option.some_ne_none _)).append hr
      (hq r hrq hrf)

theorem allSteps_of_cat [CompleteSteps P] {p q : P S L} (h : tgt p = some (src q))
    (hpq : AllSteps E (cat p q)) : AllSteps E q := fun m hm hf => by
  have hpm : tgt p = some (src m) := by rw [h, hm.src_eq]
  have hf' : tgt (cat p m) ≠ none := by rwa [tgt_cat hpm]
  exact EPath.of_append (CompleteSteps.finSteps_of_tgt h) hpm
    (hpq _ (Prefix.cat_left hpm hm) hf')

theorem allSteps_cons {s : S} {l : L} {t : S} {q : P S L} (hE : (s, l, t) ∈ E)
    (hq : src q = t) (hA : AllSteps E q) : AllSteps E (cat (step s l t) q) := fun m hm hf => by
  rcases StepObs.cases m with hu | ⟨l', t', m', hm', he⟩
  · rw [hu]; exact EPath.unit _
  · have hs : src m = s := by rw [← hm.src_eq, src_cat (tgt_step_eq hq), src_step]
    rw [he, hs] at hm ⊢
    obtain ⟨-, rfl, rfl, hpre⟩ := (prefix_cat_step_iff hm' hq).mp hm
    have hf' : tgt m' ≠ none := by rwa [he, tgt_cat (tgt_step_eq hm')] at hf
    exact EPath.cons hE hm' (hA m' hpre hf')

theorem allSteps_head [CompleteSteps P] {s : S} {l : L} {t : S} {q : P S L} (hq : src q = t)
    (hA : AllSteps E (cat (step s l t) q)) : (s, l, t) ∈ E ∧ AllSteps E q := by
  have hpre : Prefix (cat (step s l t) (unit t : P S L)) (cat (step s l t) q) :=
    Prefix.cat_left (tgt_step_eq (src_unit t)) (hq ▸ unit_prefix q)
  have hf : tgt (cat (step s l t) (unit t : P S L)) ≠ none := by
    rw [tgt_cat (tgt_step_eq (src_unit t)), tgt_unit]; exact Option.some_ne_none _
  exact ⟨(EPath.of_cat_step (src_unit t) (hA _ hpre hf)).1,
    allSteps_of_cat (tgt_step_eq hq) hA⟩

/-! ### The runs inside `E`, as a subsystem -/

variable (E) in
/-- The runs inside `E` are a subsystem of all runs: they contain the units, and are closed
under concatenation and under factors. -/
def allSteps [CompleteSteps P] : Subsystem S (P S L) where
  mem := AllSteps E
  unit_mem := allSteps_unit
  cat_mem h hp hq := allSteps_cat h hp hq
  of_cat h hpq := ⟨allSteps_of_prefix (prefix_cat h) hpq, allSteps_of_cat h hpq⟩

variable (E) in
/-- The runs inside `E`. -/
abbrev Sub [CompleteSteps P] : Type _ := (allSteps (P := P) E).Sub

variable (E) in
/-- Including the runs inside `E` among all runs. -/
noncomputable abbrev incl [CompleteSteps P] : SeqHom (Sub (P := P) E) (P S L) :=
  (allSteps E).incl

/-- A prefix of a run inside `E` is inside `E`, and so is what follows it. -/
theorem incl_prefixLift [CompleteSteps P] : (incl (P := P) E).PrefixLift :=
  (allSteps E).incl_prefixLift

/-! ### The image of the subsystem -/

variable (E) in
/-- Everything a run inside `E` does without aborting, among all runs. -/
noncomputable def subImage [CompleteSteps P] : Cmd (Flagged.fails (P S L)) :=
  (allSteps (P := P) E).image

/-- It distributes over `⨾`: restricting to `E` and including back each preserve `⨾`. -/
theorem subImage_conj_seq [CompleteSteps P] (c d : Cmd (Flagged.fails (P S L))) :
    subImage (P := P) E ⋒ (c ⨾ d) = (subImage E ⋒ c) ⨾ (subImage E ⋒ d) :=
  (allSteps E).image_conj_seq c d

theorem mem_subImage [CompleteSteps P] {x : Flagged (P S L)} :
    x ∈ (subImage (P := P) E).carrier ↔ ∃ h : AllSteps E x.obs,
      (⟨⟨x.obs, h⟩, x.st⟩ : Flagged (Sub (P := P) E)) ∈
        (chaos : Cmd (Flagged.fails (Sub (P := P) E))).carrier :=
  (allSteps E).mem_image

/-- By coinduction: a run inside `E` is a step of `E` and then a run inside `E`. -/
theorem subImage_le_iter [CompleteSteps P] :
    subImage (P := P) E ≤ RGAlgebra.iter (stepsCmd E) := by
  refine RGAlgebra.le_iter fun x hx => ?_
  obtain ⟨hA, hc⟩ := mem_subImage.mp hx
  change x.st ≠ .abort ∨ tgt x.obs = none at hc
  rcases StepObs.cases x.obs with hu | ⟨l, t, q, hq, he⟩
  · exact LowerSet.mem_sup_iff.mpr (Or.inl (mem_nil.mpr ⟨hu,
      hc.resolve_right (by rw [hu, tgt_unit]; exact Option.some_ne_none _)⟩))
  · refine LowerSet.mem_sup_iff.mpr (Or.inr ?_)
    rw [he] at hA
    obtain ⟨hE, hqA⟩ := allSteps_head hq hA
    have hxe : x = ⟨cat (step (src x.obs) l t) q, x.st⟩ := Flagged.ext he rfl
    rw [hxe]
    refine mem_stepsCmd_seq_of hE hq (mem_subImage.mpr ⟨hqA, ?_⟩)
    change x.st ≠ .abort ∨ tgt q = none
    exact (mem_chaos_cat_step (s := src x.obs) (l := l) hq).mp (hxe ▸ hc)

/-- By induction: finitely many steps of `E` stay inside `E`. -/
theorem fiter_le_subImage [CompleteSteps P] :
    RGAlgebra.fiter (stepsCmd E) ≤ subImage (P := P) E := by
  refine RGAlgebra.fiter_le (sup_le (fun x hx => ?_) (fun x hx => ?_))
  · obtain ⟨hu, hst⟩ := mem_nil.mp hx
    exact mem_subImage.mpr ⟨by rw [hu]; exact allSteps_unit _, Or.inl hst⟩
  · rcases mem_stepsCmd_seq.mp hx with h | ⟨s, l, t, q, st, hE, hq, hqI, hle⟩
    · exact mem_of_mem_bot _ h
    obtain ⟨hqA, hqc⟩ := mem_subImage.mp hqI
    refine (subImage (P := P) E).carrier.lower hle
      (mem_subImage.mpr ⟨allSteps_cons hE hq hqA, ?_⟩)
    change st ≠ .abort ∨ tgt (cat (step s l t) q) = none
    exact (mem_chaos_cat_step hq).mpr hqc

/-- By completeness: iterated steps of `E` are inside `E`, every finite prefix being finitely
many. -/
theorem iter_le_subImage [CompleteSteps P] :
    RGAlgebra.iter (stepsCmd E) ≤ subImage (P := P) E := fun x hx => by
  have hA : AllSteps E x.obs := fun m hm hf => by
    have hmx : (⟨m, .fail⟩ : Flagged (P S L)) ∈
        (RGAlgebra.iter (stepsCmd (P := P) E)).carrier :=
      (RGAlgebra.iter (stepsCmd (P := P) E)).carrier.lower (le_of_fail rfl hm) hx
    obtain ⟨hmA, -⟩ := mem_subImage.mp (fiter_le_subImage (mem_fiter_of_mem_iter hmx hf))
    exact hmA m (Prefix.refl m) hf
  exact mem_subImage.mpr ⟨hA, iter_stepsCmd_le_chaos E hx⟩

/-- The image of a subsystem is the iterated steps of it. -/
theorem subImage_eq_iter [CompleteSteps P] :
    subImage (P := P) E = RGAlgebra.iter (stepsCmd E) :=
  le_antisymm subImage_le_iter iter_le_subImage

/-- A guarantee is the image of the subsystem whose program steps are in `g`. -/
theorem guar_eq_subImage [CompleteSteps P] (g : Set (S × S)) :
    (RGAlgebra.guar g : Cmd (Flagged.fails (P S Agent))) =
      subImage (P := P) (labelled Agent.prog g ∪ labelled Agent.env univ) := by
  rw [subImage_eq_iter, RGAlgebra.guar_eq_iter, ← atom_eq]
  rfl

end StepSub

/-! ### Runs have the subsystems -/

namespace StepSub

open Set SeqObs StepObs Flagged Cmd

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  {S L : Type} {E : Set (S × L × S)}

variable [CompleteSteps P]

theorem incl_surjective : Function.Surjective (incl (P := P) E).obj :=
  (allSteps E).incl_surjective

/-- Restricting to the runs inside `E`, as a map of command algebras: only units are prefixes of
units. -/
noncomputable def resHom (E : Set (S × L × S)) :
    RGAlgebra.SeqHom (Cmd (Flagged.fails (P S L))) (Cmd (Flagged.fails (Sub (P := P) E))) :=
  (allSteps E).resHom IndexedObs.prefix_unit

end StepSub

namespace Cmd

open Set StepSub

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  [CompleteSteps P] {S : Type}

/-- Runs have the subsystems: the commands of a subsystem are those over the runs inside its
steps. -/
noncomputable instance instSubsystems :
    RGAlgebra.Subsystems (Cmd (Flagged.fails (P S Agent))) S where
  Sub g r := Cmd (Flagged.fails (StepSub.Sub (P := P) (labelled Agent.prog g ∪
    labelled Agent.env r)))
  instSub _ _ := Cmd.instSeqAlgebra
  res _ _ := resHom _
  ext _ _ := Cmd.push (Flagged.relabel (incl _) incl_surjective)
  gc _ _ c d := gc_push_pull _ c d
  ext_seq _ _ c d := Cmd.push_seq _ (fun _ _ h => h) c d
  ext_res g r c := by
    change Cmd.push _ (Cmd.pull _ c) = _
    rw [push_pull_eq_image_conj _ (incl_prefixLift (P := P)), show Cmd.push _ chaos =
      subImage (P := P) (labelled Agent.prog g ∪ labelled Agent.env r) from rfl,
      subImage_eq_iter, ← atom_eq]
    rfl

end Cmd

namespace Cmd

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P] [StepObs P]
  [CompleteSteps P] {S : Type}

/-- Runs have the mixin: a guarantee is the image of a subsystem, and images split. -/
instance instGuarSeq : RGAlgebra.GuarSeq (Cmd (Flagged.fails (P S Agent))) S :=
  ⟨fun g c d => by rw [StepSub.guar_eq_subImage]; exact (StepSub.subImage_conj_seq c d).le⟩

end Cmd

end Obs
