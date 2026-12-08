import RGAlgebra.Steps
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# The relational model

Commands as binary relations on states, `RelCmd α = Set (α × α)`, with relational composition
as sequential composition and the diagonal as `nil`. Tests are restrictions of the diagonal.
Atomic steps are the relations themselves (`Steps`).
This is a model of the sequential part (`SeqAlgebra`, `SeqTests`, `Steps`) only: abort is not a left
annihilator here (`⊤ ⨾ ⊥ = ⊥`), and there is no parallel composition.
-/

namespace RGAlgebra

/-- Commands as relations between initial and final states. -/
def RelCmd (α : Type*) : Type _ := Set (α × α)

namespace RelCmd

variable {α : Type*}

instance : CompletelyDistribLattice (RelCmd α) :=
  inferInstanceAs (CompletelyDistribLattice (Set (α × α)))

instance : Membership (α × α) (RelCmd α) := inferInstanceAs (Membership (α × α) (Set (α × α)))

@[ext] theorem ext {R S : RelCmd α} (h : ∀ p, p ∈ R ↔ p ∈ S) : R = S := Set.ext h

theorem le_iff {R S : RelCmd α} : R ≤ S ↔ ∀ p, p ∈ R → p ∈ S := Iff.rfl

theorem mem_sSup {S : Set (RelCmd α)} {p : α × α} : p ∈ sSup S ↔ ∃ R ∈ S, p ∈ R :=
  Set.mem_sUnion

theorem mem_iSup {ι : Sort*} {f : ι → RelCmd α} {p : α × α} : p ∈ ⨆ i, f i ↔ ∃ i, p ∈ f i :=
  Set.mem_iUnion

/-- Relational composition. -/
def comp (R S : RelCmd α) : RelCmd α := {p | ∃ b, (p.1, b) ∈ R ∧ (b, p.2) ∈ S}

/-- The diagonal. -/
def diag : RelCmd α := {p | p.1 = p.2}

theorem mem_comp {R S : RelCmd α} {a c : α} : (a, c) ∈ comp R S ↔ ∃ b, (a, b) ∈ R ∧ (b, c) ∈ S :=
  Iff.rfl

theorem mem_diag {a c : α} : (a, c) ∈ (diag : RelCmd α) ↔ a = c := Iff.rfl

instance : SeqAlgebra (RelCmd α) where
  seq := comp
  nil := diag
  seq_assoc R S T := by
    ext ⟨a, d⟩
    simp only [mem_comp]
    constructor
    · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩
      exact ⟨b, hab, c, hbc, hcd⟩
    · rintro ⟨b, hab, c, hbc, hcd⟩
      exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩
  nil_seq R := by
    ext ⟨a, c⟩
    simp only [mem_comp, mem_diag]
    exact ⟨fun ⟨_, h, hb⟩ => h ▸ hb, fun h => ⟨a, rfl, h⟩⟩
  seq_nil R := by
    ext ⟨a, c⟩
    simp only [mem_comp, mem_diag]
    exact ⟨fun ⟨_, hb, h⟩ => h ▸ hb, fun h => ⟨c, h, rfl⟩⟩
  sSup_seq S T := by
    ext ⟨a, c⟩
    simp only [mem_comp, mem_sSup, mem_iSup]
    constructor
    · rintro ⟨b, ⟨R, hR, hab⟩, hbc⟩
      exact ⟨R, hR, b, hab, hbc⟩
    · rintro ⟨R, hR, b, hab, hbc⟩
      exact ⟨b, ⟨R, hR, hab⟩, hbc⟩
  seq_sSup R S _ := by
    ext ⟨a, c⟩
    simp only [mem_comp, mem_sSup, mem_iSup]
    constructor
    · rintro ⟨b, hab, ⟨T, hT, hbc⟩⟩
      exact ⟨T, hT, b, hab, hbc⟩
    · rintro ⟨T, hT, b, hab, hbc⟩
      exact ⟨b, hab, ⟨T, hT, hbc⟩⟩

theorem mem_seq {R S : RelCmd α} {a c : α} :
    (a, c) ∈ SeqAlgebra.seq R S ↔ ∃ b, (a, b) ∈ R ∧ (b, c) ∈ S := Iff.rfl

/-- The test for a set of states: the diagonal restricted to it. -/
def testRel (p : Set α) : RelCmd α := {q | q.1 = q.2 ∧ q.1 ∈ p}

theorem mem_testRel {p : Set α} {a c : α} : (a, c) ∈ testRel p ↔ a = c ∧ a ∈ p := Iff.rfl

instance : SeqTests (RelCmd α) (Set α) where
  test := testRel
  test_sSup S := by
    ext ⟨a, c⟩
    simp only [mem_testRel, mem_iSup]
    constructor
    · rintro ⟨rfl, p, hp, ha⟩
      exact ⟨p, hp, rfl, ha⟩
    · rintro ⟨p, hp, rfl, ha⟩
      exact ⟨rfl, p, hp, ha⟩
  test_top := by
    ext ⟨a, c⟩
    simp only [mem_testRel, Set.top_eq_univ, Set.mem_univ, and_true]
    exact Iff.rfl
  test_seq p q := by
    ext ⟨a, c⟩
    simp only [mem_seq, mem_testRel, Set.inf_eq_inter, Set.mem_inter_iff]
    constructor
    · rintro ⟨b, ⟨rfl, hp⟩, rfl, hq⟩
      exact ⟨rfl, hp, hq⟩
    · rintro ⟨rfl, hp, hq⟩
      exact ⟨a, ⟨rfl, hp⟩, rfl, hq⟩

/-- Atomic steps are the relations themselves. -/
instance : Steps (RelCmd α) α where
  step r := r
  step_sSup S := by
    change sSup S = (⨆ r ∈ S, r : Set (α × α))
    exact sSup_eq_iSup
  test_step p r := by
    ext ⟨a, c⟩
    change (∃ b, (a, b) ∈ testRel p ∧ (b, c) ∈ r) ↔ ((a, c) ∈ r ∧ a ∈ p)
    constructor
    · rintro ⟨b, hab, hbc⟩
      obtain ⟨rfl, ha⟩ := mem_testRel.mp hab
      exact ⟨hbc, ha⟩
    · rintro ⟨h, ha⟩
      exact ⟨a, mem_testRel.mpr ⟨rfl, ha⟩, h⟩
  step_test r q := by
    ext ⟨a, c⟩
    change (∃ b, ((a, b) ∈ r ∧ b ∈ q) ∧ (b, c) ∈ testRel q) ↔ ((a, c) ∈ r ∧ c ∈ q)
    constructor
    · rintro ⟨b, hab, hbc⟩
      obtain ⟨rfl, -⟩ := mem_testRel.mp hbc
      exact hab
    · rintro ⟨h, hc⟩
      exact ⟨c, ⟨h, hc⟩, mem_testRel.mpr ⟨rfl, hc⟩⟩

/-- The graph of a function, as a command. -/
def graph (f : α → α) : RelCmd α := {q | q.2 = f q.1}

theorem mem_graph {f : α → α} {a c : α} : (a, c) ∈ graph f ↔ c = f a := Iff.rfl

/-- The graph of a composite is the relational composite of the graphs. -/
theorem graph_comp (f g : α → α) : graph (g ∘ f) = SeqAlgebra.seq (graph f) (graph g) := by
  ext ⟨a, c⟩
  rw [mem_seq, mem_graph]
  constructor
  · intro h
    exact ⟨f a, mem_graph.mpr rfl, mem_graph.mpr h⟩
  · rintro ⟨b, hb, hc⟩
    rw [mem_graph.mp hc, mem_graph.mp hb]
    rfl

/-- In the relational model, a triple says that related pairs from `p`-states end in
`q`-states. -/
theorem htriple_iff_mem {p q : Set α} {R : RelCmd α} :
    HTriple p R q ↔ ∀ a c, (a, c) ∈ R → a ∈ p → c ∈ q := by
  constructor
  · intro h a c hac ha
    obtain ⟨b, hab, hbc⟩ := mem_seq.mp (h (mem_seq.mpr ⟨a, mem_testRel.mpr ⟨rfl, ha⟩, hac⟩))
    obtain ⟨rfl, hb⟩ := mem_testRel.mp hbc
    exact hb
  · rintro h ⟨a, c⟩ hac
    obtain ⟨b, hab, hbc⟩ := mem_seq.mp hac
    obtain ⟨rfl, ha⟩ := mem_testRel.mp hab
    exact mem_seq.mpr ⟨c, hbc, mem_testRel.mpr ⟨rfl, h a c hbc ha⟩⟩

/-- For a function, a triple says exactly that `p`-states are mapped to `q`-states. -/
theorem htriple_graph_iff {p q : Set α} {f : α → α} :
    HTriple p (graph f) q ↔ ∀ s ∈ p, f s ∈ q := by
  constructor
  · intro h s hs
    have h₁ : (s, f s) ∈ SeqAlgebra.seq (testRel p) (graph f) :=
      mem_seq.mpr ⟨s, mem_testRel.mpr ⟨rfl, hs⟩, mem_graph.mpr rfl⟩
    obtain ⟨b, hb, hq⟩ := mem_seq.mp (h h₁)
    exact mem_graph.mp hb ▸ (mem_testRel.mp hq).2
  · rintro h ⟨a, c⟩ hac
    obtain ⟨b, hab, hbc⟩ := mem_seq.mp hac
    obtain ⟨rfl, ha⟩ := mem_testRel.mp hab
    have hc : c = f a := mem_graph.mp hbc
    exact mem_seq.mpr ⟨c, mem_graph.mpr hc, mem_testRel.mpr ⟨rfl, hc ▸ h a ha⟩⟩

end RelCmd

end RGAlgebra
