# A map of rg-algebra

Where to start, and what to reach for. The other documents are design notes written as the
work went. This one is kept current.

## Layers

| Layer | Directory | What it is |
| --- | --- | --- |
| The algebra | `RGAlgebra/` | Commands as a lattice with `⨾`, `∥`, weak conjunction `⋒`, tests and steps, and the laws on them. Everything is proved from the laws, so it holds in every model. |
| Programs | `RGAlgebra/Comp*.lean`, `RGWp.lean`, `RGVCGen.lean` | `Comp`, a monad of programs over the algebra. Specifications, triples, weakest preconditions, and `rg_vcgen`. |
| Across state types | `RGAlgebra/Presheaf/` | One algebra for each state type, related by pulling back and pushing forward along maps of states. Data refinement lives here. |
| The model | `Obs/` | Commands over runs, as lower sets of observations. Each class of the algebra has an instance here, so its laws are consistent. |

`RGAlgebraTest/` has an example for most results. `RGAlgebraTest/Axioms.lean` checks that
nothing uses an axiom beyond Lean's own.

## Notation

Open `RGAlgebra` for all of these. Each prints back the way it is written, so goals read the
same as statements.

| Written | Means | Defined with |
| --- | --- | --- |
| `c ^ω`, `c ^*`, `c ^∞` | `c` iterated: any number of times, possibly infinitely often; finitely often; infinitely often | `iter`, `fiter`, `infiter` (`Iteration.lean`) |
| `⦃p⦄ c ⦃q⦄` | the Hoare triple `τ p ⨾ c ≤ c ⨾ τ q` | `HTriple` (`Hoare.lean`) |
| `⦃p⦄ m ⦃b, Q⦄` | a program's triple: a run from `p` returning `b` ends in `Q` | `Comp.Triple` (`Comp.lean`) |
| `⟦m⟧` | a program's runs, as a command | `Comp.run` (`Bracket.lean`) |
| `⟦q⟧` | terminate, the end related to the start by `q` (Hayes's `[q]`). `guar g ⋒ rely r ⋒ ⟦q⟧` is `rgt r g q` by definition. | `tspec` (`Bracket.lean`) |
| `m₁ ∥ m₂`, with `Comp` open | two programs in parallel | `Comp.par` (`CompPar.lean`) |
| `c ⊩ guar g` | every step `c` takes before it aborts is in `g` | `Guarantees` (`ImmAbort.lean`) |
| `𝔼 x c` | `c` with `x` liberated | `Liberation.lib` (`Liberation.lean`) |
| `local x, c`, `var x, c` | Meinicke and Hayes's local blocks | `localV`, `varV` (`LocalVar.lean`) |
| `hide y ∈ init, c` | a data structure with `y` hidden, started in `init` | `hideV` (`LocalRefine.lean`) |
| `c ≤ᵥ[I] a` | coupled refinement over one state, under the invariant `I` | `CoupledRefV` (`LocalRefineSplit.lean`) |
| `c ≤[R] a`, `c ≤[R; G, E] a` | coupled refinement across state types, step by step, or along a simulation | `CoupledRef`, `CoupledRefS` (`Presheaf/`) |
| `⟪init ▸ c⟫ v` | the block of `c` started in `init`, observed through `v` | `block`, `blockC` (`Presheaf/DataReif.lean`) |
| `⟪ic ▸ c⟫ vc ≤ ⟪ia ▸ a⟫ va` | the concrete data structure implements the abstract one | `Implements`, `ImplementsC` (`Presheaf/DataReif.lean`) |

Refinement keeps the library's orientation, concrete on the left (`c ≤ d`, where Hayes writes
`d ⊑ c`). A set-builder in `⟦q⟧` is elaborated once the algebra is known, so it needs no type
ascription. A program whose command type is an implicit variable needs one: `(⟦m⟧ : K σ)`.
`ImplementsE`, `ImplementsCE` and `rgt` have no notation and keep their names.

## Classes and their models

Each class is a set of laws, and its instance over runs shows the laws are consistent. A class
is a new assumption, so adding one, or a law to one, is a decision of its own. Derived results
are theorems.

| Class | What it adds | Instance over runs |
| --- | --- | --- |
| `SeqAlgebra`, `RelyGuaranteeAlgebra` (`Basic.lean`) | `⨾`, `∥`, `⋒`, abort, magic; commands are completely distributive, so bi-Heyting | `Obs/Seq.lean`, `Obs/RGA.lean` |
| `SeqTests`, `Tests` (`Tests.lean`) | tests `τ p` for state predicates | `Obs/Tests.lean` |
| `Steps`, `SyncSteps` (`Steps.lean`, `Sync.lean`) | program steps `π r`, environment steps `ε r`, atoms | `Obs/Steps.lean`, `Obs/Sync.lean` |
| `InfiniteSync`, `AtomicSteps` | iterations of steps synchronise; steps are atomic | `Obs/Atomic.lean` |
| `GuarSeq`, `Swap` (`GuarSeq.lean`) | guarantees distribute over `⨾`, as Jones's rules assume | `Obs/StepSub.lean`, `Obs/Swap.lean` |
| `Subsystems` (`Presheaf/Subsystems.lean`) | conjoining an iterated atom splits over `⨾` | `Obs/StepSub.lean` |
| `ImmediateAborts` (`ImmAbort.lean`) | `c ⋒ ⊥` has no boundary: where a command aborts at once is a set of states | `Obs/ImmAbort.lean` |
| `TwoThreadAlgebra`, `ParSpan`, `ParSpanLaws` (`ParSpan.lean`) | `∥` as a span over two threads, so constraints split between the threads; theorems of `Labelled` (`Presheaf/LabelSpan.lean`). `TwoThreads C α` bundles the three for statements, with no further law | `Obs/ParSpan.lean` |
| `ConjAlgebra`, `Labelled`, `LabelledSteps` (`Presheaf/Labels.lean`, `Presheaf/LabelSteps.lean`) | commands over label types, relabelled along maps of labels; `∥` defined as the span over two threads' labels, and every law of `∥` derived (`Labelled.rga`, `Labelled.syncSteps`) | `Obs/Labels.lean` |
| `WeakComplete` (`WeakMeet.lean`) | every set of commands has a weak meet, a greatest lower bound in the order `⋒` is the meet of, monotone in `≤` | `Obs/WeakMeet.lean` (prefixes linear and well-founded) |
| `LabelledComplete` (`Presheaf/LabelFamily.lean`) | pulling back along a map of labels onto preserves weak meets of sets | `Obs/WeakMeet.lean` |
| `Spatial` (`Spatial.lean`) | a separating conjunction of commands | `Obs/Spatial.lean` |
| `Presheaf` (`Presheaf/Basic.lean`) | pulling back and pushing forward along maps of states | `Obs/Presheaf.lean` |
| `Liberation`, `LiberationJunction` (`Liberation.lean`) | making a variable arbitrary, Meinicke and Hayes's laws, and the junction law | `Obs/LibRuns.lean` |
| `LiberationStages` (`Liberation.lean`) | liberation at the first or the last state only | `Obs/LibStages.lean` |

**Spans.** Several operators are one construction, pull back to a span's apex, conjoin weakly,
push forward: `∥` over the labels of two threads (`Labelled.par`), `⋒` over the identity,
separation over a split of states, and septraction, coimplication and liberation over states
(`Presheaf/Sept.lean`: `conv`, `sept`, `coimp`, `lib`, `cyl_eq_lib`). The showcase's S12 sets them
side by side.

**Families of threads** (`WeakMeet.lean`, `Presheaf/LabelFamily.lean`). `⋒` is the meet of
the weak order, `x ⋒ c = x`, which is stated with `⋒` alone. `WeakComplete` asks every set to
have a greatest lower bound there, its weak meet `sConj`, and adds no operator. With it the span
of `∥` works for any family of threads, finite or not (`Labelled.bigPar`), over the labels
`Option I`: over `Bool` it is `∥`, over one thread the thread, one thread aborting aborts it, and
with `LabelledComplete` the threads of `I ⊕ J` are those of `I` beside those of `J`
(`bigPar_sum`). Renaming the threads changes nothing (`bigPar_equiv`). Replication,
infinitely many copies of a thread (`Labelled.rep`), is the recursive `∥` that recursion cannot
give: `X = c ∥ X` is unguarded, its greatest fixed point is abort and its least has no
behaviours for `c` that cannot abort, but `rep c = c ∥ rep c` (`rep_unfold`). Runs have both
laws (`Obs/WeakMeet.lean`). For finitely many threads `bigPar` is the fold of `∥`
(`Presheaf/LabelFamilyFinite.lean`: `bigPar_eq_parBig`), and for none `skip`, the unit of `∥`
(`bigPar_empty`), so the finite rely-guarantee rule
applies with no further law. For infinitely many there is no such rule without an infinitary
law, and they cannot terminate when each thread must act; programs spawn finitely many threads
in any one run, and any finite number of copies is `parStar` (`RGSpec.lean`), the least fixed
point of `X ↦ skip ⊔ c ∥ X`, with its own rule (`rgt_introduce_parStar`). For finitely many threads in the
rely-guarantee algebra, `parBig` folds `∥`.

## Tactics by goal

| Goal | Tactic | Defined in |
| --- | --- | --- |
| `prog ≤ Comp.spec fun b => rgt r g (q b)`, `rgp …`, triples `RGTriple`, `RGPTriple` | `rg_vcgen [loop specs] with tac` | `RGVCGen.lean` |
| What `rg_vcgen` leaves about relations | `rg_auto [defs]`, `rel_grind` | `RGVCGen.lean`, `RelSpec.lean` |
| A rewrite at a pattern under monotone operators | `grw_in` | `GrwIn.lean` |
| `Implements` or `ImplementsC` with a retrieve function `f` | `dr_vcgen f [loop specs] with tac` | `Presheaf/DataReifVCGen.lean` |
| `ImplementsC` with a relational coupling and the concrete summary | `dr_vcgen rel R using rc, gc, qc` | `Presheaf/DataReifVCGen.lean` |
| `Implements` or `ImplementsE` along a simulation, program against program; `ImplementsC`, `ImplementsCE` for programs returning nothing | `dr_vcgen sim R using G2, gD with tac` | `Presheaf/CoupledVCGen.lean` |
| `c ≤[R] a`, `c ≤[R; G, E] a`, `c ≤ᵥ[I] a`, commands or programs' runs | `coupled_vcgen with tac` | `Presheaf/CoupledVCGen.lean` |
| Route A's hiding theorem, `hide y ∈ ic, mc ≤ 𝔼 y (hide x ∈ ia, ma)`, program against program | `dr_vcgen local I using gD with tac` | `Presheaf/CoupledVCGen.lean` |
| A program's runs as a command, `repeat` loops included | the rewrites `Comp.run_*` | `CompRun.lean` |
| The runs of atomic updates, tests and spin loops | `Comp.run_update`, `Comp.check_eq`, `Comp.run_spinUntil_le` | `AtomicRun.lean` |
| `c ⊩ guar g` | `guar_vcgen` | `Presheaf/CoupledVCGen.lean` |
| `Comp.Stepped`, `Comp.NoAbort` | `comp_stepped`, `comp_noabort` | `Presheaf/DataReifVCGen.lean` |

Separation-logic goals go to the same `rg_vcgen` once `sep-rg` is imported. Entailments between
assertions go to `sep-alg`'s `sep_cancel`, `sep_mp`, `sep_pull` and `sep_auto`.

## Data refinement: which theorem

What is proved is always about the two programs. `⟪ic ▸ mc⟫ vc ≤ ⟪ia ▸ ma⟫ va` (`Implements`)
says that what clients see of the concrete block is something they see of the abstract one. The coupling
is how it is proved, not part of the statement. `ImplementsE` is the same with an explicit
environment on each side, for a block inside a larger system. `ImplementsC` and `ImplementsCE`
are the versions for programs that return values.

| Situation | Reach for |
| --- | --- |
| The abstract state is a function of the concrete one | `dr_vcgen f`, through `Implements.of_retrieve_relPre`, `of_tspec_relPre` |
| A rely-guarantee specification, a coupling that is a function | `Implements.of_rgt` |
| The same, a relational coupling | `Implements.of_rgt_sim`, with an invariant `of_rgt_inv`, or a stepping concrete program `of_rgt_stepped` |
| Composing data refinements function by function (`corres` style) | `transport`, `Implements.of_transport`, `dr_vcgen rel` |
| Program against program, a function-like coupling | `CoupledRef` (thread by thread, `coupled_vcgen`), then `Implements.of_coupledRef` |
| Program against program, a relational coupling | `CoupledRefS` along a simulation, then `Implements.of_coupledRefS`, or `dr_vcgen sim` |
| Threads with assertions in parallel | the `_guar` variants: `of_coupledRef_guar`, `of_coupledRefS_guar` (`ImmediateAborts`) |
| Threads on separate pieces of the state | `CoupledRefS.par_pieces`; the frame rule `CoupledRefS.keep` |
| Threads known rely-guarantee style, each refined along its rely | `CoupledRefS.par_rg` (`TwoThreadSync`) |
| A concrete program taking more steps than the abstract one | padded steps: `CoupledRef.pstep`, `pstep_idle` |
| A refinement that needs a fact true only part of the time | `CoupledRefS.phase` |
| A block inside a larger system: a device, a caller that promises to leave state alone | `ImplementsE.of_pull`, `of_coupling`, `of_sim`, `of_coupledRefS(_guar)`, `of_rgt`; `dr_vcgen sim` |
| A closed system known by its rely and guarantee, beside an environment within the rely | `ImplementsE.of_coupledRefS_rg` |
| One state with named variables, Meinicke–Hayes–Jones style (route A) | `hideV_of_coupling`, `hideV_of_sim`, `hideV_of_rgt`, local blocks (`LocalVar.lean`, `LocalRefine*.lean`) |
| Route A, program against program, threads with assertions | `CoupledRefV` (thread by thread, `coupled_vcgen`), then `hideV_of_coupledRefV_guar`, or `dr_vcgen local` |
| How the routes relate: a route-A block is the pullback of the route-B block | `hideV_eq_pull_block`, `implements_iff_hideV` (`Presheaf/RouteBridge.lean`) |
| A new kind of environment | the generic cores below |

**The generic cores.** Each bridge is a special case of a core that takes the environment of
the coupled runs as a parameter, `Ecpl`, with a hypothesis that the concrete environment's steps
lift into it:

- `of_simG` and `of_rgt_simG`, in `Presheaf/DataReif.lean`;
- `of_liftG` and the `CoupledLiftG` lemmas, in `Presheaf/DataReifSplit.lean`;
- `of_coupledRefS_liftG`, in `Presheaf/CoupledRefSim.lean`.

For blocks, `Ecpl` is the coupled steps that fix the hidden parts (`lift_obsOnly`). Under
explicit environments, it is the coupled steps of both environments (`lift_envCpl`).

**What each obligation means.** The bridges ask the same things, named the same way:

- `hR` or `hE`: the environment keeps the coupling;
- `hinit`: each concrete start is coupled to an abstract one;
- `hsim`: each concrete program step is matched by an abstract one, chosen by the simulation;
- `hg`, `hsplit`: what the concrete program does before it aborts;
- `h`: the programs, related step by step.

## Where each piece is explained

| Document | Covers |
| --- | --- |
| `docs/DataRefinement.md` | data refinement in order of construction: retrieve functions, couplings, simulations, explicit environments, the frame rule, threads with assertions, the tactics |
| `docs/Liberation.md` | liberation in the algebra, over runs, in the presheaf layer; local variables; the two routes to data refinement and how they relate |
| `docs/InfiniteObservations.md` | infinite runs in the model, and what remains open there (recursion under `∥`, fairness) |
| `sep-rg/docs/FutureWork.md` | the separation-logic side across all three repositories |

## Open

- Spawning without end (`X = step ⨾ (c ∥ X)`): its infinitary law, and fairness.
- Splits that change during a run (`⊛`).
- Backward simulation, and history ghosts beyond the start.
- Threads refining on separate cells. Couplings as separation-logic assertions, simulated locally
  and combined by ownership, are built (`sep-rg`: `SepRG.SLCoupling`); the parallel rule that
  would use them, with shared cells under `frameRely`, is not.
