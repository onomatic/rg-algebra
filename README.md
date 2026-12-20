# rg-algebra

A rely-guarantee algebra for concurrent programs, a program monad over it, and a trace model, in
Lean 4 with Mathlib.

| Library | What it holds |
| --- | --- |
| `RGAlgebra` | Hayes-style rely-guarantee algebra; the `Comp` program monad; total and partial specifications, triples and weakest preconditions over families of specifications; the `rg_vcgen` tactic, which checks a step against the guarantee from where it is taken and makes a call from a phase its specification's rely and guarantee keep, as a critical section under a lock; `grw_in`, rewriting at a pattern in a monotone or antitone context, with the algebra's monotonicity registered for `gcongr` and `grw`; contracts and nondeterminism inside programs (`assert`, `assume`, methods with `requires`/`ensures`, contracts as programs, choice); Lean's `while` and `repeat` over programs, and under `StateT`, `ReaderT`, `ExceptT` and `OptionT`, as the greatest solution of their unfolding; `∥` over any family of threads, replication, and any finite number of copies of a thread (`parStar`); guarantees distributing over `⨾`, as Jones's rules assume; an interpretation for Lean's own `vcgen` (prototype); liberation of variables, after Meinicke and Hayes, with the junction law and local variable blocks. Commands over different state types, related along maps of states, are a layer above the algebra (`RGAlgebra/Presheaf/`): data refinement, coupled refinement thread by thread, state invariants as images of subsets, running a program on a larger state with its steps kept within a relation, and subsystems of steps; liberation as pulling back after pushing forward along the projection to the rest |
| `Obs` | A trace model of the algebra: commands as lower sets of observations, with finite and infinite runs. A step-free core needs observations only to concatenate, with linear prefixes, cancellation and relabelling, and gives commands, their operations, maps between them, and subsystems whose images split over `⨾`; a step layer builds observations from single steps, as runs are, and gives atoms, iteration and the algebra's steps. Liberation is a spatial convolution there: septraction and coimplication over spans, an instance of the algebra's liberation |
| `RGAlgebraTest` | Examples and regression tests |
| `RGAlgebraArchive` | Earlier approaches to liberation, kept compiling for reference |

`rg_vcgen` works on plain relational specifications here. Its separation-logic reasoning is added
by [`sep-rg`](https://github.com/onomatic/sep-rg), which registers it when imported.

## Building

Lean `v4.36.0-rc2`, Mathlib `v4.36.0-rc2`, and [`lean-optics`](https://github.com/fraware/lean-optics)
(for lenses on states, in data refinement):

```sh
lake exe cache get
lake build
```

Everything builds with no `sorry`s; `RGAlgebraTest/Axioms.lean` checks, as it builds, that every
declaration uses no axioms beyond Lean's own.

## Documents

Start with `docs/Map.md`: the layers, which class each model satisfies, which tactic takes which
goal, and which data refinement theorem fits which situation. It is kept current.

The rest are design notes, written as the work went; each says at the top how much of it is
built.

- `docs/Liberation.md`: liberation in the algebra, the runs model and the presheaf layer; local
  variable blocks; the two routes to data refinement.
- `docs/DataRefinement.md`: data refinement, from a coupling to `rg_vcgen`.
- `docs/InfiniteObservations.md`: infinite runs in the trace model, and the repair that gave
  `terminate < chaos`.

## Related repositories

- [`sep-alg`](https://github.com/onomatic/sep-alg): separation algebras and separation logic for
  any state type, independent of this one.
- [`sep-rg`](https://github.com/onomatic/sep-rg): separation logic on concurrent programs, built
  on this repository and `sep-alg`.
- [`sep-rg-showcase`](https://github.com/onomatic/sep-rg-showcase): worked examples of all three.
