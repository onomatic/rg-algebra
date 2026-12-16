import Lean

/-!
# Registered specifications

`@[rg_spec]` marks a lemma specifying a program `m` as the specification used wherever `m` is
called, or run as a thread of a parallel composition, by `rg_vcgen`: relational
specifications `m ≤ Comp.spec P`, and separation-logic ones, families of triples over frames
(`∀ R, Comp.RGTriple … (embed (P * R)) m …`, the module `SepRG.SLTriple`). Its relational
engine uses the latter through a bridge, and its engine for assertions the former through the
adjunction of `embed` and `pull`: one registry, in the same algebra.
-/

/-- A lemma specifying a program: `m ≤ Comp.spec P`, or a family of triples over frames,
`∀ R, Comp.RGTriple r g (embed (P * R)) m fun b => embed (Q b * R)`. -/
register_label_attr rg_spec

/-- A phase: a lemma `Stable S T`, a set of states `S` kept by the steps `T`. Where a callee's rely
and guarantee do not fit the caller's from every state, `rg_vcgen` uses its specification from
a phase its rely and guarantee keep, asking them to fit only on steps from there, and the state
to be in the phase before the call. A lock held by the thread, say. -/
register_label_attr rg_phase

/-- Rewrites taking a program in a monad over `Comp` down to `Comp`: the `run` lemmas of the
monad transformers, and lifts. `rg_vcgen` applies them to a program it does not otherwise
recognise. -/
register_simp_attr rg_unfold

/-- An equation `prim args = Cls.method args`, by `rfl`, at a concrete monad: `rg_generalize`
rewrites the primitive into the method before generalising, so that code calling the primitive
directly can be generalised over the class. -/
register_label_attr rg_prim

/-- Rewrites of verification conditions, applied after `rg_vcgen` computes them: what must hold
before a step of a given shape, say substitution for a write through a lens. -/
register_simp_attr rg_vc
