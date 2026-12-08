import Obs.Indexed

/-!
# Observations indexed by states and labels

Observations form a family `P S L` indexed by their states `S`, which are where they begin and
end, and by the labels `L` of their steps (`IndexedObs`). A map of states and labels is a
functor of observations, so a relabelling of flagged observations, moving the places along the
map of states. The family is functorial, and satisfies, for all maps of states and labels:

* prefix lifting, and continuation lifting when both maps are surjective;
* a square that is a weak pullback in both states and labels is one of observations;
* the prefixes of an observation are linearly ordered, and concatenation cancels on the left;
* a unit has no prefix but itself, and only units map to units.

Fixing the states gives observations indexed by labels (`IndexedObs.instIndexed`). Mapping the
states alone (`IndexedObs.restate`) is what liberation cylindrifies along (`Obs.LibLens`).

## Main results

* `IndexedObs.instIndexed` : fixing the states gives observations indexed by labels.
* `IndexedObs.lifts_restate`, `IndexedObs.wlift_restate` : mapping states along a surjection
  has the lifting conditions, and `h*` commutes with `⋒`.
* `IndexedObs.beckChevalley_restate`, `IndexedObs.beckChevalley_map` : weak pullbacks of
  states, or of states and labels together, have Beck–Chevalley.
* `IndexedObs.pull_map_bot` : mapping states and labels takes magic back to magic.
-/

namespace Obs

open Set SeqObs

/-- Observations indexed by their states and the labels of their steps: a category of pure
observations over the states for each, functorial in both. -/
class IndexedObs (P : Type → Type → Type*) [∀ S L, SeqObs S (P S L)] where
  /-- Mapping the states and relabelling the steps of observations. -/
  map {S S' L L' : Type} (h : S → S') (g : L → L') : SeqHom (P S L) (P S' L')
  obj_map {S S' L L' : Type} (h : S → S') (g : L → L') : (map h g).obj = h
  map_id {S L : Type} (p : P S L) : map id id p = p
  map_map {S S' S'' L L' L'' : Type} (h' : S' → S'') (g' : L' → L'') (h : S → S') (g : L → L')
    (p : P S L) : map h' g' (map h g p) = map (h' ∘ h) (g' ∘ g) p
  prefixLift {S S' L L' : Type} (h : S → S') (g : L → L') : (map h g).PrefixLift
  contLift {S S' L L' : Type} {h : S → S'} {g : L → L'} :
    Function.Surjective h → Function.Surjective g → (map h g).ContLift
  pullback {S S₁ S₂ S₃ L L₁ L₂ L₃ : Type} {fs : S₁ → S} {gs : S₂ → S} {fs' : S₃ → S₂}
    {gs' : S₃ → S₁} {fl : L₁ → L} {gl : L₂ → L} {fl' : L₃ → L₂} {gl' : L₃ → L₁} :
    (∀ a z, fs a = gs z → ∃ q, gs' q = a ∧ fs' q = z) →
      (∀ a z, fl a = gl z → ∃ q, gl' q = a ∧ fl' q = z) →
        ∀ a z, map fs fl a = map gs gl z → ∃ p, map gs' gl' p = a ∧ map fs' fl' p = z
  linear (S L : Type) : LinearPrefix (P S L)
  cancel (S L : Type) : LeftCancel (P S L)
  prefix_unit {S L : Type} {p : P S L} {o : S} : Prefix p (unit o) → p = unit o
  unit_of_map {S S' L L' : Type} {h : S → S'} {g : L → L'} {p : P S L} {o : S'} :
    map h g p = unit o → p = unit (src p)

namespace IndexedObs

variable {P : Type → Type → Type*} [∀ S L, SeqObs S (P S L)] [IndexedObs P]

theorem id_pullback {L : Type} : ∀ a z : L, id a = id z → ∃ q, id q = a ∧ id q = z :=
  fun a _ h => ⟨a, rfl, h⟩

/-- Fixing the states gives observations indexed by labels. -/
instance instIndexed (S : Type) : Indexed S (P S) where
  map g := map id g
  obj_map g := obj_map id g
  map_id := map_id
  map_map f g p := map_map id f id g p
  prefixLift g := prefixLift id g
  contLift hg := contLift Function.surjective_id hg
  pullback hpb := pullback id_pullback hpb
  linear L := linear S L

instance instLinearPrefix (S L : Type) : LinearPrefix (P S L) := linear S L

instance instLeftCancel (S L : Type) : LeftCancel (P S L) := cancel S L

variable {S S' S'' S₁ L : Type}

theorem obj_surjective {h : S → S'} (hh : Function.Surjective h) (L : Type) :
    Function.Surjective (map (P := P) h (id : L → L)).obj := by
  rw [obj_map]
  exact hh

/-- Mapping the states of flagged observations along a surjection. -/
def restate (h : S → S') (hh : Function.Surjective h) (L : Type) :
    Relabel (Flagged.fails (P S L)) (Flagged.fails (P S' L)) :=
  Flagged.relabel (map h id) (obj_surjective hh L)

theorem restate_restate {f : S' → S''} {g : S → S'} {f' : S₁ → S''} {g' : S → S₁}
    {hf : Function.Surjective f} {hg : Function.Surjective g} {hf' : Function.Surjective f'}
    {hg' : Function.Surjective g'} (h : ∀ s, f (g s) = f' (g' s))
    (x : Flagged (P S L)) :
    restate (P := P) f hf L (restate g hg L x) = restate f' hf' L (restate g' hg' L x) := by
  refine Flagged.ext ?_ rfl
  change map f id (map g id x.obs) = map f' id (map g' id x.obs)
  rw [map_map, map_map, show f ∘ g = f' ∘ g' from funext h]

theorem restate_restate_of {f : S' → S''} {g : S → S'} {k : S → S''}
    {hf : Function.Surjective f} {hg : Function.Surjective g} {hk : Function.Surjective k}
    (h : ∀ s, f (g s) = k s) (x : Flagged (P S L)) :
    restate (P := P) f hf L (restate g hg L x) = restate k hk L x := by
  refine Flagged.ext ?_ rfl
  change map f id (map g id x.obs) = map k id x.obs
  rw [map_map, show f ∘ g = k from funext h]
  rfl

theorem restate_involutive {σ : S → S} {hσ : Function.Surjective σ} (h : ∀ s, σ (σ s) = s)
    (x : Flagged (P S L)) : restate (P := P) σ hσ L (restate σ hσ L x) = x := by
  refine Flagged.ext ?_ rfl
  change map σ id (map σ id x.obs) = x.obs
  rw [map_map, show σ ∘ σ = id from funext h]
  exact map_id _

theorem resp_restate {h : S → S'} (hh : Function.Surjective h) ⦃x y : Flagged (P S L)⦄
    (hxy : WeakLE.wle x y) : WeakLE.wle (restate h hh L x) (restate h hh L y) :=
  Flagged.resp _ hxy

theorem lifts_restate {h : S → S'} (hh : Function.Surjective h) :
    (restate (P := P) h hh L).Lifts :=
  Flagged.lifts _ (prefixLift h id) (contLift hh Function.surjective_id)

theorem wlift_restate {h : S → S'} (hh : Function.Surjective h) :
    WLift (restate (P := P) h hh L) WeakLE.wle WeakLE.wle :=
  Flagged.wlift (prefixLift h id) (contLift hh Function.surjective_id)

/-- A weak pullback of states, with the leg `f'` onto, has Beck–Chevalley. -/
theorem beckChevalley_restate {S₂ S₃ : Type} {f : S₁ → S} {g : S₂ → S} {f' : S₃ → S₂}
    {g' : S₃ → S₁} {hf : Function.Surjective f} {hg : Function.Surjective g}
    {hf' : Function.Surjective f'} {hg' : Function.Surjective g'}
    (hpb : ∀ a z, f a = g z → ∃ q, g' q = a ∧ f' q = z) :
    BeckChevalley (restate (P := P) f hf L) (restate g hg L) (restate f' hf' L)
      (restate g' hg' L) :=
  Flagged.beckChevalley (pullback hpb id_pullback) (prefixLift f id) (prefixLift g id)
    (contLift hf' Function.surjective_id)

/-- A square of observations that is a weak pullback in both states and labels, with the leg
`f'` onto in both, has Beck–Chevalley. -/
theorem beckChevalley_map {S₂ S₃ L' L₁ L₂ L₃ : Type} {fs : S₁ → S} {gs : S₂ → S}
    {fs' : S₃ → S₂} {gs' : S₃ → S₁} {fl : L₁ → L'} {gl : L₂ → L'} {fl' : L₃ → L₂}
    {gl' : L₃ → L₁} (hs : ∀ a z, fs a = gs z → ∃ q, gs' q = a ∧ fs' q = z)
    (hl : ∀ a z, fl a = gl z → ∃ q, gl' q = a ∧ fl' q = z) (hfs : Function.Surjective fs')
    (hfl : Function.Surjective fl') :
    BeckChevalley (Flagged.map (map (P := P) fs fl)) (Flagged.map (map gs gl))
      (Flagged.map (map fs' fl')) (Flagged.map (map gs' gl')) :=
  Flagged.beckChevalley (pullback hs hl) (prefixLift fs fl) (prefixLift gs gl)
    (contLift hfs hfl)

/-- Mapping states and labels takes magic back to magic. -/
theorem pullMap_map_bot {L' : Type} (h : S → S') (g : L → L') :
    Cmd.pullMap (map (P := P) h g) ⊥ = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp
    (show Flagged.map (map h g) x ∈ lowerClosure (Flagged.fails (P S' L')) from hx)
  have hx' : x.st = .fail ∧ map h g x.obs = unit o := by
    rcases Flagged.le_iff.mp hle with e | ⟨hs, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
    · exact ⟨congrArg Flagged.st e, congrArg Flagged.obs e⟩
    · exact ⟨hs, prefix_unit hp⟩
    · cases e
    · cases e
    · rw [e] at hi
      simp [tgt_unit] at hi
  have hu : x.obs = unit (src x.obs) := unit_of_map hx'.2
  refine mem_lowerClosure.mpr ⟨⟨(unit (src x.obs) : P S L), .fail⟩, ⟨src x.obs, rfl⟩, ?_⟩
  refine Flagged.le_of_fail hx'.1 ?_
  change Prefix x.obs (unit (src x.obs))
  rw [← hu]
  exact Prefix.refl _

/-- Mapping states and labels takes magic back to magic. -/
theorem pull_map_bot {L' : Type} (h : S → S') (g : L → L')
    (hh : Function.Surjective (map (P := P) h g).obj) :
    Cmd.pull (Flagged.relabel (map (P := P) h g) hh) ⊥ = ⊥ :=
  pullMap_map_bot h g

/-- Mapping states and labels takes `nil` back to `nil`: only units map to units. -/
theorem pullMap_map_nil {L' : Type} (h : S → S') (g : L → L') :
    Cmd.pullMap (map (P := P) h g) Cmd.nil = Cmd.nil := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp
      (show Flagged.map (map h g) x ∈ lowerClosure
        (range fun o => (⟨unit o, .done⟩ : Flagged (P S' L'))) from hx)
    refine mem_lowerClosure.mpr ⟨⟨unit (src x.obs), .done⟩, ⟨src x.obs, rfl⟩, ?_⟩
    rcases Flagged.le_iff.mp hle with e | ⟨hs, hp⟩ | ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨e, hi⟩
    · exact le_of_eq (Flagged.ext (unit_of_map (congrArg Flagged.obs e))
        (show x.st = .done from congrArg Flagged.st e))
    · have hu : x.obs = unit (src x.obs) := unit_of_map (prefix_unit hp)
      refine Flagged.le_of_fail hs ?_
      change Prefix x.obs (unit (src x.obs))
      rw [← hu]
      exact Prefix.refl _
    · cases e
    · cases e
    · rw [e] at hi
      simp [tgt_unit] at hi
  · obtain ⟨_, ⟨o, rfl⟩, hle⟩ := mem_lowerClosure.mp hx
    refine mem_lowerClosure.mpr ⟨⟨unit ((map (P := P) h g).obj o), .done⟩, ⟨_, rfl⟩, ?_⟩
    exact (Flagged.map_mono _ hle).trans (le_of_eq (Flagged.ext ((map h g).map_unit o) rfl))

/-- Mapping states and labels takes `nil` back to `nil`: only units map to units. -/
theorem pull_map_nil {L' : Type} (h : S → S') (g : L → L')
    (hh : Function.Surjective (map (P := P) h g).obj) :
    Cmd.pull (Flagged.relabel (map (P := P) h g) hh) Cmd.nil = Cmd.nil :=
  pullMap_map_nil h g

/-- Mapping states and labels commutes with `⨾` backwards: a run whose image splits splits where
its image does. The map of states need not be injective. -/
theorem pull_map_seq {L' : Type} (h : S → S') (g : L → L')
    (hh : Function.Surjective (map (P := P) h g).obj) (c d : Cmd (Flagged.fails (P S' L'))) :
    Cmd.pull (Flagged.relabel (map (P := P) h g) hh) (Cmd.seq c d) =
      Cmd.seq (Cmd.pull (Flagged.relabel (map (P := P) h g) hh) c)
        (Cmd.pull (Flagged.relabel (map (P := P) h g) hh) d) :=
  Cmd.pull_seq hh (prefixLift h g) c d

/-- Mapping states takes magic back to magic. -/
theorem pull_restate_bot {h : S → S'} (hh : Function.Surjective h) :
    Cmd.pull (restate (P := P) h hh L) ⊥ = ⊥ :=
  pull_map_bot h id _

end IndexedObs

end Obs
