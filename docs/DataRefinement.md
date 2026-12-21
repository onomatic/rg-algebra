# Data refinement: design note

Draft for review. Option B below is built, in the `sep-rg` repository (`SepRG/DataRef.lean`, the
two-byte counter in `SepRGTest/DataRefCounter.lean`). The design since agreed is the last
section, *Route 2*; its phase 1 is built (`RGAlgebra/Presheaf/`, `Obs/Restate.lean`,
`Obs/Presheaf.lean`, `RGAlgebraTest/DataRefMaps.lean`).

Since written, the classes `StateMaps` (maps of states onto) and `SubsetMaps` (inclusions of
subsets) named below have been merged into one, `RGAlgebra.Presheaf`, along every map of states,
with its laws grouped by the maps they hold along; pulling back and pushing forward no longer
take a proof that the map is onto. The `Obs` instance is `Obs.Cmd.instPresheaf`.

Liberation is now an axiomatic structure of the algebra, and data refinement has two routes:
local variable blocks over one state, and pull and push across state types (this note's route
2). `docs/Liberation.md` compares them. Option A below became the first route.

## Goal

A concrete program over concrete state refines an abstract one over abstract state, under a
coupling relation between the two. The user should state the coupling and *where* the abstract
steps happen, and get the rest from the existing tactics: no hand-built product state, no
hand-proved erasure.

## Where the library stands

- **One state type per algebra.** `RGAlgebra`'s commands are over one state type
  (`Tests C (Set α)`, `SyncSteps C α`). Maps between command algebras exist abstractly
  (`SeqHom`, `Comp.map`), but maps *between state types* exist only in the `Obs` model
  (`pullHom`, pulling commands back along a map of states, injective or not).
- **Ghost state** (`SepAlg/Ghost.lean`): a state `β` containing the physical `α` through a lens;
  `Refines π c' c` for single functions; `Triple.erase` projects a triple on `β` to one on
  `α`. Only for functions, not commands.
- **Liberation** (`RGAlgebra/Liberation.lean`, `SepAlg/Liberation.lean`): making a variable
  arbitrary, `E_x`, relative to a thread `P` that changes `x`; on single steps it is
  cylindrification. This is the algebra's way of hiding a variable.
- **Rely closure and padding** (`RGAlgebra/RelyClose.lean`): equality up to stuttering under a
  rely, used to absorb environment steps between the instructions of a machine-level program.

## Proposed shape

**One state, two views.** Both programs run over one state `S`, with a lens onto each view:
`cL : LawfulLens S Cc` (concrete) and `aL : LawfulLens S A` (abstract), independent. Usually
`S = Cc × A` with `fstLens`/`sndLens`; or the concrete state with the abstract one as ghost
state (`Ghost.lean`). This is RGA's product of states, and every tool we have (`rg_vcgen`,
`rg_vcgen`, lenses, splitting) already works over `S`.

**The coupling** is a state predicate `R : Set S`, relating the two views
(`{s | (cL.get s, aL.get s) ∈ Rel}`).

**The user writes the concrete program, annotated.** Each concrete step either:

- leaves the abstract view alone: a *stutter* (the default, nothing to write); or
- also takes an abstract step, atomically with it: a *linearisation point*,
  `Comp.withAbs cstep astep`, whose relation on `S` is the concrete step on `cL` and the abstract
  step on `aL` together.

Erasing the annotations gives the concrete program back, by definition: `withAbs` erases to
`cstep`.

**Obligations, all by the existing vcgen over `S`:**

1. *The coupling is kept*: each stutter and each linearisation point preserves `R`, and the
   rely does (`R` stable). This is an invariant over the annotated program: `rg_vcgen` or
   `rg_vcgen` with `R` in the pre and post.
2. *The abstract steps are the abstract program's*: projecting the annotated program onto `aL`
   gives steps of the abstract program, with stutters as its idling. For an abstract
   *specification* (`rgt` on `A`), this is just the annotated program meeting the spec lifted
   through `aL`, which is again vcgen.

**Conclusion, by erasure:** the concrete program meets every specification of the concrete view
that the abstract program's specification gives through the coupling. This is the step that
needs new theory (below).

## The open question: erasing the abstract view

The annotated program `m'` and the concrete program `mc` differ only in what they do to `aL`,
and `mc` never reads `aL`. A specification `Sc` mentioning only `cL` does not constrain `aL`. We
need: `m' ≤ Sc` implies `mc ≤ Sc`. Three ways:

- **(A) Cylindrification in the algebra.** An operator `E_a` on commands that makes `aL`
  arbitrary at every step: a closure operator, commuting with `⨾`, `⊔`, iteration and `∥`, and
  `E_a (π r) = π (cyl_a r)` on steps. Then `E_a m' = E_a mc` step by step, specifications of the
  concrete view are fixed by it, and `mc ≤ E_a mc = E_a m' ≤ E_a Sc = Sc`. This is liberation
  specialised to a lens, stated as a structure on the algebra (like `SyncSteps`), with the
  `Obs` model as its instance (pull back and push forward along `cL`). The most work, and the
  most reusable: it is also how local variables and auxiliary variables are hidden.
- **(B) Keep the abstract view.** The annotated program *is* the program; the abstract view is
  logical state never compiled, removed only at execution (`World`/`IO`, where ghost state is
  dropped). Proofs are entirely over `S`. Cheap, and enough to start, but the specification
  proved mentions `S`, not just the concrete state.
- **(C) Erasure in the model only.** Prove erasure in `Obs` via `pullHom`, and state data
  refinement only there. Concrete, but ties data refinement to one model.

My recommendation: (B) first, to get the presentation, annotations and obligations working with
tests; then (A), which then turns the conclusion into a theorem about the concrete program alone.

## Refinement of abstract *programs*

When the abstract side is a program rather than a specification, obligation 2 becomes a
simulation: each linearisation point's abstract step is the abstract program's next step. With
both programs over `S`, this is ordinary refinement over `S` after erasure, so it belongs with
the refinement patterns (below), not with data refinement proper.

## Refinement patterns, to catalogue alongside

Not a lockstep walk; each a law with tactic support:

- regrouping under a test: `τ p ⨾ c₁ ⨾ c₂ ≤ τ p ⨾ c`;
- stuttering and padding absorbed by the rely closure (`RelyClose`);
- atomicity refinement: fine-grained steps refine an atomic one when the rely cannot see the
  intermediate states (Lipton's movers);
- loops: unrolling, and loop-to-loop under a strengthened invariant;
- introducing parallelism: a specification refined by threads;
- the data-refinement steps above: introducing a coupling, annotating, erasing.

Sources to mine: the Isabelle concurrent refinement algebra developments (AFP), and our tests.

## First tests

- A counter kept as two cells (`hi`, `lo`) refining an abstract counter `n = 256·hi + lo`.
- A set kept as a bitmap refining an abstract `Finset`.
- Both sequential first, then under a rely (another thread adding), then in parallel.

## Questions for review

1. Erasure: (A), (B), or (C), and in which order?
2. Abstract side: specifications first (as proposed), or programs from the start?
3. Annotations: a combinator in the program (`Comp.withAbs`), or a separate annotation given to
   the tactic, like loop invariants are (`rg_vcgen [...]`), keeping the program text unchanged?

## Route 2: programs in isolation, related across state types

Agreed after reviewing B and A. The concrete and abstract programs are written separately,
each over its own state type, possibly by someone else; a data refinement statement relates
them. Maps of commands along maps of states are added to the algebra, as `Obs` justifies:
liberation there is already built from state relabelling, so nothing is new at that level.

**What was learnt on the way.**

- Erasing an annotated program by push alone fails under interference: a rely that protects the
  abstract view aborts when the environment breaks it, and the push of that run is a legitimate
  concrete run followed by abort. Ghost state must be local (a demand, not a rely) and inert
  (never read).
- Ghost variables are needed exactly when the abstract state is not a function of the concrete
  one (Abadi and Lamport: history variables for forward simulation, prophecy for backward).
- Comparing pulled-up programs, `pull_C mc ⋒ R ≤ pull_A ma ⋒ R`, quantifies abstract
  trajectories universally: too strong for a relational `R` (a parity bit `p` refining a counter
  `n` under `p = n mod 2` admits the abstract step `4 → 1`). The abstract trajectory must be
  existential: pushed down, or liberated.
- The coupling holds at every step. Coupling only where the environment can act is refinement
  relative to one observer. Programs that break the coupling between steps are regrouped first
  (atomicity refinement), or carry the local information in state outside the coupled values.
- Composing existential witnesses across `⨾` needs the abstract value at the junction kept
  visible: liberation of interior states with the endpoints kept, or equivalently first- and
  last-state actions of state relations (Meinicke and Hayes's first-state law
  `E (c ⨾ E^first d) = E c ⨾ E d`). Runs with no steps share their only state, so the laws for
  these split off `c ⊓ nil`.

**The structure.** Command algebras indexed by state types, `Cmd σ`, each a rely-guarantee
algebra with tests and steps over `σ`, with, for each map `h : σ → τ`:

- `pull h : Cmd τ → Cmd σ`, a map of command algebras (`SeqHom`), with
  `pull h (π r) = π (preimage of r)` and likewise for environment steps and tests;
- `push h : Cmd σ → Cmd τ`, its left adjoint (`push h c ≤ d ↔ c ≤ pull h d`);
- functoriality, and Beck–Chevalley for the squares of lenses that liberation's modularity uses.

`Obs` is the instance: `pullHom`, `Cmd.push`, `gc_push_pull`, `pull_push`.

**Derived, not primitive.**

- Liberation of `A` in `S = C × A` is `pull fst ∘ push fst`: cylindrification along the
  projection, as `Obs.libL` is defined.
- "Free of `A`" is being in the image of `pull fst`. The abstract program pulled up,
  `pull snd ma`, is free of `C` automatically; no zooming of its steps is needed.

**The statement.** For `mc : Comp (Cmd C) β`, `ma : Comp (Cmd A) β`, and `R ⊆ C × A`:

    mc ⊑[R] ma   :=   mc ≤ push fst (pull snd ma ⋒ R̂)

with `R̂` the per-state constraint on `S` and the maps carried to programs by `Comp.map`. Pull the
abstract program up along its leg, constrain by `R` at every state, push down the concrete leg:
the span picture, landing back in the concrete algebra. Since `pull fst` reflects order (the
projection is onto), this is the same as `pull fst mc ≤ E_A (pull snd ma ⋒ R̂)` on `S`.

When `R` is the graph of a function `α`, Beck–Chevalley gives
`push fst (pull snd ma ⋒ R̂) = pull α ma`, so the statement is `mc ≤ pull α ma`: approach 1, the
abstract specification pulled back along `α`, provable by `rg_vcgen` with no simulation.

**Proof method.** Per-step forward simulation: from any coupled state, each concrete step is
matched by an abstract step or a stutter keeping the coupling. Composing it needs the endpoint
action. In `Obs` that is a relabelling changing only the first state of a run, not one of the
uniform state relabellings above, so it is the one construction new to the model.

**Phases.**

1. The indexed structure with pull and push, its `Obs` instance, `⊑[R]`, and the functional
   case (`mc ⊑[graph α] ma ↔ mc ≤ pull α ma`), with the counter written as two programs.
   **Done.** As built:
   - `RGAlgebra.StateMaps K`: pull (a `SeqHom`) and push along maps of states onto, with the
     laws for steps, tests, `⋒`, `skip`, Frobenius, and one lifting law (runs lift into any set
     of states covering the target). Pullback of `rgt`, `rgp`, guarantees, relies and the
     specification commands is derived.
   - `liftSpec R a := push fst (pull snd a ⋒ within R)`, with `within R` the runs staying in
     `R`; `DataRef R mc Q := mc ≤ spec (liftSpec R ∘ Q)`.
   - The functional case one way, `DataRef.of_graph`: meeting the abstract `rgt` with its
     relations pulled back along `f` gives data refinement under the graph of `f`. So the
     concrete program is proved by `rg_vcgen` alone (the counter, `DataRefMaps.inc_refines`).
   - `Obs.Cmd.instStateMaps`: the model satisfies every law. Pulling back steps and tests along
     a state map is by the step decomposition of observations; the lifting law is by
     coinduction, lifting a run through a section of the map, infinite runs included.
2. Revised, see *Phase 2 as agreed* below.

3. Ghost variables as further liberated state, for couplings needing history; refinement
   patterns (regrouping, atomicity) alongside.

## Phase 2 as agreed

**A flaw in `liftSpec` for relational couplings.** `push fst` makes the abstract witness
existential over the whole abstract run, environment steps included. With a relational coupling
the witness can choose an abstract environment step that keeps the coupling but breaks the
abstract rely, after which the abstract specification is `⊤`, and so is the lift. Parity: any
concrete run with a stutter `p → p` is matched by `n → n + 2`, breaking the rely "the
environment leaves `n` alone". Graph couplings are immune (one witness per state), so phase 1
stands. The cause: through the lift the abstract state is hidden, a local of the lifted
specification, yet guarded by a rely as if it were shared. Locals are guarded by a demand.

**The design adopted** follows Meinicke, Hayes and Jones, *Data reification in a concurrent
rely-guarantee algebra* (arXiv:2405.05546, 2024):

- the data structure is encapsulated: both representations are hidden, and the environment of
  the block cannot touch either (a demand, `guarε id`), only the observable part;
- the coupling is an invariant on every step, program and environment (`inv I`, our `within`),
  conjoined with both sides: `c ⪰_I d := inv I ⋒ c ⪰ inv I ⋒ d`. No existential witness
  inside the proof, so it is monotone in every operator, `∥` included;
- hiding happens once, at the boundary, by their law (27), the junction law.

Their coupling is in practice functional (a retrieve function); ambiguous couplings need ghost
state (phase 3).

**Statement and proof are separate layers.** The library must not intrude on modelling
choices, and a reader must be able to see that a refinement means what they expect.

- *What the user writes:* the two programs over their own state types, the coupling as a
  predicate, and the observable part through lenses (`Unit` when fully encapsulated, the
  identity when the concrete state is visible). Ghost updates, when needed, are annotations
  given to the tactic, never program text.
- *What the user reads:* one statement, unfolding in one step to `≤` between the two programs
  pushed onto the observable part; next to it, sanity theorems (identity coupling is
  refinement, a function coupling is the pulled-back specification, transitivity, monotonicity)
  and negative tests (wrong implementations that must fail, the rely exploit above).
- *Where the labour goes:* pull frames each program onto the product (their independence and
  framing side conditions hold by construction, and pulled specifications are again
  specifications); `within` is their invariant; their componentwise laws become a tactic.

**The junction law: done.** `StateMaps.push_seq_iter_le` (a field) and the equation
`StateMaps.push_seq_iter`:

    push h (c ⨾ τ Q ⨾ iter (atom g' r')) = push h (c ⨾ τ Q) ⨾ iter (atom g r)

when every `g` or `r` step from `h s`, `s ∈ Q`, lifts to a `g'` or `r'` step from `s` into `Q`,
and the hidden steps map into the visible ones. This is their (27) relative to `Q`; their side
condition `L_v a = E_v a` is the per-step lifting. One direction holds in any instance (`push` is
lax for `⨾`). In `Obs` (`Obs.Cmd.push_seq_iter_le`) the other is by lifting runs step by step
from where the lift of `c` ended: by induction for finite runs, and for infinite ones as the
limit of a chain of lifted prefixes chosen one step at a time.

**The statement: done** (`RGAlgebra/DataReif.lean`). `block v init c` is what can be observed
of a data structure: started in `init`, running `c`, its environment changing only the part
seen through the lens `v`, the rest hidden by pushing onto that part.
`Implements vc ic mc va ia ma` is `block vc ic mc ≤ block va ia ma`. Sanity:
`implements_id_iff` (nothing hidden: refinement), `Implements.trans`, `.of_le`, `.le`.

**The hiding theorem: done** (`Implements.of_coupling`, their Theorem 1). The coupled state is
`U × γ × α`, the observable part held once, so both projections agree on it everywhere, and an
environment step of a coupled state changes only `U`. The concrete block lifts to coupled runs
by the junction law; the internal obligation is their (69).

**The rely-guarantee rule: done** (`Implements.of_rgt`, their Lemma 4 with Theorem 1). From the
concrete program meeting `rgt rc gc qc`, it gives `Implements … (rgt ra ga qa)`, given
obligations over the two state types only: the coupling kept by changes to the observable part
and holding initially, a change to the observable part that the abstract rely allows being one
the concrete rely allows, the concrete guarantee keeping the coupled domain, and the guarantee
and postcondition carried across. Tested on the two-byte counter with an observable output cell
(`RGAlgebraTest/DataReifCounter.lean`), once with a concrete rely that allows every change to
the output (any abstract rely then works) and once with both relies saying clients do not
decrease it. It needs `InfiniteSync`, which `Obs` has.

`StateMaps` gained `pull_id`, `pull_comp` (so `push_id`, `push_comp`), test lifting and abort
lifting (`push_seq_top`), all proved in `Obs`.

**Aborting blocks: done.** A concrete block aborts when the environment changes the observable
part in a way its rely does not allow. Its shape is now `iter (atom gD (obsOnly vc) ⊔ ε B ⨾ ⊤)`,
the abort inside the iteration (an abort tail `iter … ⨾ ⊤` would be `⊤`, since `iter` includes
no step). The coupled runs abort after the matching coupled steps. Lifting needs the junction
law for one step (`StateMaps.push_seq_atom_le`, a field, proved in `Obs` with the iterated law
through one lemma for any continuation whose observations lift one at a time,
`Obs.Cmd.push_seq_lift_le`); the aborting junction law `StateMaps.push_seq_iter_abort_le` is
derived from the two. For the rely-guarantee rule, the abstract side must abort wherever the
concrete does, which is the obligation `hr`; the proof matches aborting runs against the
abstract rely beside its demand (`iter_abort_le_rgSpec_conj_iter`, by `InfiniteSync`).

**Return values: done.** `blockC v init m` is the specification whose runs returning `b` are the
block of `m`'s runs returning `b`; `ImplementsC` is `≤` between two of them. Sanity:
`implementsC_id_iff` (nothing hidden: refinement of `Comp`), `.trans`, `.of_le`, `.le`.
`ImplementsC.of_ret` reduces it to `Implements` per value, and `ImplementsC.of_rgt` is the
rely-guarantee rule with a postcondition per value: the runs of `rgt` that never end are those
of any postcondition (`rgt_seq_bot_le`), so a family of `rgt` returns `b` exactly by its `b`th
member. Tested on a fetch-and-increment returning the count it read.

**Ergonomics: retrieve functions, sequential refinement, `dr_vcgen`: done.**

- `Implements.of_retrieve`: with the coupling the graph of a retrieve function `f` that commutes
  with changing the observable part, the witnesses disappear; the obligations are that `f` maps
  initial states to initial states, a client change the abstract rely allows the concrete rely
  allows, and the guarantee and postcondition map across.
- `Implements.of_retrieve_relPre`: the concrete specification is the abstract one seen through
  `f`, its rely also restricted to client steps that set the observable part. Only the concrete
  program is left to verify.
- Without concurrency, `Implements.of_tspec`: the concrete program relies only on what the block
  ensures (`obsOnly`), and the abstract specification is a plain `tspec`. The obligations are
  those of sequential data refinement (VDM's retrieve, initialisation and operation
  conditions). With the whole state hidden (`hiddenLens`, `obsOnly_hiddenLens`) the concrete
  rely is the identity: the program runs alone.
- `ImplementsC` versions of each.
- `dr_vcgen f [S…] with tac` (`RGAlgebra/DataReifVCGen.lean`) applies these, tries `rfl` on the
  commuting condition, splits the concrete rely into the user's own terms (`mem_relPre`,
  `mem_obsOnly`), and hands the program to `rg_vcgen`.

Tested in `RGAlgebraTest/DataReifVCGen.lean`, each by one `dr_vcgen` call: a fully hidden counter
in two cells (sequential), the same counter bumped by two threads in parallel inside the block,
each with its own rely-guarantee specification, and a counter publishing to a cell clients can
see, relying on them not to decrease it.

**Threads inside a block.** These go through the rely-guarantee route: `rg_vcgen`'s parallel rule
proves the concrete program against the abstract specification seen through `f`, and the
hiding theorem does the rest. Their (43), distributing the coupling over `∥` so that a concrete
parallel program refines an abstract *parallel program* thread by thread, is `CoupledRef`
(`RGAlgebra.CoupledRef`): `(τ R ⨾ fst* mc) ⋒ within R ≤ snd* ma` on the coupled state. It is a
congruence for `⨾`, `∥` and iteration (`CoupledRef.seq`, `CoupledRef.par`, `CoupledRef.iter`),
with base rules for rely-guarantee specifications (`CoupledRef.of_rgt`) and, for programs
against programs with no specification between them, steps and tests (`CoupledRef.atom`,
`CoupledRef.test`). Program-to-program refinement pairs each concrete step with one abstract
step, since traces are not closed under stuttering or mumbling: a concrete step that leaves the
abstract state alone needs the abstract program to allow a step that changes nothing (a
reflexive guarantee, `idle`, `pstep`), and one concrete step matches several abstract ones when
the abstract program offers their composition as one step (`step r ⨾ step s ⊔ step (r ∘ s)`).
Both closures are choices made in the abstract program rather than built into the model; for
concurrency, closing a specification under mumbling would let it run the whole program as one
atomic step, so it is rarely wanted. `RGAlgebraTest/CoupledRef.lean` refines two counters, kept doubled,
thread by thread, as specifications and as loops. The abstract trajectory is any coupled one, so this
suits retrieve functions and ghost state, not relational couplings. It rests on two model laws.

- `pull` commutes with `∥`: now a `StateMaps` field (`pull_par`). In `Obs` it holds along every
  map of states, onto or not (`Obs.Cmd.pullMap_par`): `∥` is a span convolution, and the square
  of the state map with the merge has Beck–Chevalley.
- Conjoining a state invariant distributes into `⨾` and `∥`, from a state of the invariant:
  derived, not assumed (`Subsystems.test_seq_seq_conj_within_le`). `SubsetMaps` relates command algebras along
  inclusions of subsets, restricting and extending, with the fields of `StateMaps` that make
  sense there. `within R` is the image of every run inside `R`, conjoining with it after a test
  is restricting then extending, and extending splits over `⨾` and `∥` because restricting
  preserves them. Frobenius for `⋒` along an inclusion holds in `Obs` exactly when the other
  command does not abort immediately outside the subset, hence the test
  (`Obs.Cmd.pushMap_conj_pullMap_iff`). `Obs` is an instance (`Obs.Cmd.instSubsetMaps`):
  pulling back preserves `⨾`, steps and tests along any map of states, and a run staying in `R`
  lifts to `R` because a retraction onto `R` leaves it unchanged.

**Environments and assertions.** A block's lens did two jobs: what is observed, and what the
environment may change (`obsOnly`, the observable part alone). That suits an encapsulated data
structure, whose hidden part is its own, but not code running inside a machine, where a device
changes hidden state on its own and the caller promises to leave observed state alone: the NES
experiment's palette upload checked both mismatches. `RGAlgebra.DataReifEnv` gives the block an
environment relation of its own, `blockE v E init c`, with `block` the case `E = obsOnly v`.
`ImplementsE` compares the two blocks under their environments. Its proof methods are a retrieve
function (`ImplementsE.of_pull`) and a coupling (`ImplementsE.of_coupling`), whose new obligation
`hE` matches each concrete environment step from coupled states with an abstract one keeping the
coupling. `blockCE` and `ImplementsCE` do the same for programs returning values. A coupled
refinement discharges an assertion the coupling guarantees (`CoupledRef.assert`).

The simulation bridges carry over (`RGAlgebra/Presheaf/DataReifEnvSim.lean`). In each of them,
`hE` takes the place of "changing the observable part keeps the coupling". The coupled runs'
environment steps are then the coupled steps whose concrete part is in `Ec` and whose abstract
part is in `Ea` (`envCpl`), rather than the steps fixing the hidden parts. Seen as pairs, these
are `envPairE Ec Ea`, the environment of coupled refinement in the bridges. The bridges are:

- `ImplementsE.of_sim`;
- the lifts `coupledLiftE_of_guar` and `coupledLiftE_of_split`;
- coupled refinement of the programs, `ImplementsE.of_coupledRefS(_guar)` and
  `ImplementsE.of_coupledRef(_guar)`;
- the rely-guarantee rule, `ImplementsE.of_rgt_sim`, `ImplementsE.of_rgt` and
  `ImplementsCE.of_rgt`. There, `hr` asks of each coupled step of both environments that if the
  abstract rely allows it, so does the concrete one, and the abstract reachability in `hq` is by
  `Ea` and the abstract guarantee.

With the blocks' environments, `hE` follows from `hR` (`envMatch_of_obsOnly`). `dr_vcgen sim`
takes `ImplementsE` goals too, and leaves `hE` beside the start and the simulation. Tests are in
`RGAlgebraTest/DataReifEnvSim.lean`: threads with capacity checks beside a hidden device, and
waiting for the device as a rely-guarantee specification with an observable cell. The
`Implements` versions are kept as they are, not restated as special cases: their coupled
environment fixes the hidden parts exactly, which is finer than `envPairE` at the blocks'
environments.

Assertions leave a block by the rely of its environment, following the NES experiment's
discharge of its palette domains. Inside the block the environment keeps to `E`, so relying on
any `r ⊇ E` constrains nothing there (`rely_conj_envOf`), and a refinement that holds once
closed under that rely holds in the block (`blockE_le_of_rely_conj`, `blockCE_le_of_rely_conj`).
Code padded with the environment's steps rarely satisfies a Hoare triple, but closed under the
rely it keeps its instruction's triple between guards the rely keeps
(`rely_conj_rawPadded_htriple`); so an assertion the code before it establishes there is erased
(`blockE_erase_assert`). Weak conjunction with the environment need not split over `⨾`.

**Relational couplings: forward simulation (done).** The statement handled relational
couplings from the start: a block hides its state by pushing forward, so the abstract witness is
existential. The proof rules did not. `Implements.of_coupling` asked every coupled run to be an
abstract run, and `Implements.of_rgt` asked the abstract guarantee and postcondition of every
pair of coupled states. With a function as the coupling there is one witness, so this costs
nothing; with a relation it asks too much. A parity bit coupled to a counter by `p = (n odd)` is
the test (`RGAlgebraTest/DataReifParity.lean`): the flip `false → true` is coupled to `0 → 3`,
which is no increment (`not_every_coupled_step`).

The fix uses no new law. The presheaf's junction law already lifts a run a step at a time,
choosing each witness. `Implements.of_sim` names the abstract steps the coupled runs may take
(`coupledRunS`), so lifting is forward simulation: from coupled states, each concrete step is
matched by some abstract step to a state coupled to the new concrete one. Only the runs so chosen
must be abstract runs. `Implements.of_rgt_sim` is the rely-guarantee rule: the guarantee
obligation is the simulation, and the postcondition is asked only of abstract states reached by
abstract guarantee steps and changes to the observable part (`iter_atom_le_pspec`,
`tspec_conj_run_le`). `of_coupling` and `of_rgt` are now its special cases for functions. The
parity bit implements the counter by it (`parity_implements`): the count has gone up, since its
parity changed.

Reachability alone is coarse. With an exact abstract postcondition, the count up by exactly
one, and an abstract guarantee that allows any step, every coupled end is reachable, so the
obligation fails (`not_every_reachable_end`), though the refinement holds: from a start
`(p₀, n₀)`, keep the witness at `n₀` while the bit is as it started and at `n₀ + 1` while it is
flipped. That choice depends on the start. `Implements.of_rgt_inv` takes an invariant
`J c₀ a₀ c a` relating the coupled pair where the run started to the one it is at: it holds at
the start, the simulation and changes to the observable part keep it, and at the end it gives
the abstract postcondition with the concrete one. It is proved by splitting the block over its
initial states (`block_le_of_points`) and, from each, using `R` with `J` for that start as the
coupling of `Implements.of_rgt_sim`, whose postcondition obligation now knows the run's start.
Fixing the start is a history variable that never changes, so the statement mentions none of it
(`exact_implements`).

**Composing function by function (done).** seL4 refines function by function (`corres`), and
the composite follows from the parts. The analogue here carries an abstract relation to the
concrete state through the coupling (`transport`): from any abstract state coupled to where the
concrete one starts, an abstract step of the relation reaches a state coupled to where it ends.
Carried relations compose (`transport_comp`), so the leaf facts, each concrete function within
its abstract one carried, give the composite's with no further reasoning about the coupling, and
the concrete program meets the composed relation by ordinary sequencing.

A summary must record that the program takes a step. The composite of two flips can end where it
started, so a summary that only gives its relation allows a run with no steps, which no abstract
run of two increments matches (`twice_not_refl`): runs are compared step by step, and a run that
does nothing is not a run that does something invisible. The program never ends without a step,
and its summary says so by weak conjunction with `stepped` (`RGAlgebra/Stepped.lean`): the runs
that take a program step. Its aborts pass through the weak conjunction, and stepped
specifications compose (`rgt_stepped_seq`). The rule for such summaries
(`Implements.of_rgt_stepped`) asks the abstract postcondition only of ends reached through a
simulation step; to state it, the simulation's steps are steps of coupled pairs (`coupledRunS`
takes a relation on pairs), so that each can re-establish an invariant. For encapsulated code
returning values, `ImplementsC.of_transport_stepped_hidden` needs only a coupled start, the
coupling kept, and the leaf fact `qc b ⊆ transport R (qa b)`. Two increments of the parity bit
implement two exact increments from the leaf facts alone (`twice_implements`,
`RGAlgebraTest/DataReifCompose.lean`).

For a specification, taking a step is part of its definition; for a program it is a fact about
the program, proved from its structure (`RGAlgebra/CompStepped.lean`). A program is *stepped*
when every run, returning or not, is a stepped run, and does not abort when every run is one of
`chaos`. An atomic step is stepped, returning at once does not abort, and sequencing a stepped
program with one that does not abort, either way round, is stepped (`stepped_atomic`,
`noAbort_pure`, `Stepped.bind_left`, `Stepped.bind_right`). A program's ordinary triple and its
stepping then give the stepped summary by idempotence of weak conjunction: each run that returns
is within both (`Comp.Stepped.ret_le_rgt_conj`). So the rule applies to programs with no
specification written for them: an atomic flip and two of them implement one and two exact
increments, from the leaf facts, their triples and their structure (`incR_implements`,
`twiceR_implements`).

Whether a refinement may drop steps is thus a property of the specifications, not the model. An
abstract specification that allows its hidden work to be skipped says so in its relation, adding
"do nothing" where that is indistinguishable later; one that does not, requires the concrete
program to take a step.

Forward simulation is not complete alone. Where the abstract program commits to a choice before
the concrete one does, as with linearisation points that depend on the future, backward
simulation or prophecy variables are needed. Neither is built; a model of runs with infinite
runs as observations of their own would need a finiteness condition and König's lemma for
backward simulation.

**Assertions, and coupled refinement of blocks (done).** The rules above let the concrete block
abort only after an environment step its rely does not allow, and their coupled runs abort there
whatever the concrete program does, so the abstract block must abort there too. That suits a
rely, which is the same everywhere, but not an assertion, which fails at one point of the
program. Bounding where the concrete block may abort by a set of states would ask the abstract
block to abort at those states wherever it reaches them.

Instead the concrete block is split (`RGAlgebra/AbortSplit.lean`) into what it does without
aborting and the runs after which it aborts, both behaviours of it: `c ≤ n ⊔ a ⨾ ⊤`, `n ≤ c`,
`a ⨾ ⊤ ≤ c`. Splits follow program structure: an assertion splits into its test and the test's
complement, and splits compose by `⨾`, `⊔` and iteration; conjoining the block's environment
keeps a split, since it distributes over `⨾` (`Subsystems`). Both parts lift to coupled runs
that never abort on their own, and the abort after the second is carried along by weak
conjunction, strict for abort: `(c ⋒ d) ⨾ ⊤ ≤ c ⋒ (d ⨾ ⊤)`, from the exchange law
(`le_push_of_split`). So the abstract block need abort only where the concrete one does
(`Implements.of_split`, `RGAlgebra/Presheaf/DataReifSplit.lean`).

With it, coupled refinement of the programs gives data refinement of the blocks
(`Implements.of_coupledRef`): the concrete program splits into steps that keep the coupling,
and `CoupledRef` holds under the coupling restricted to states with the same observable part.
`CoupledRef` is a congruence, so the programs are compared thread by thread and step by step,
and assertions by assertions failing where they do (`CoupledRef.assert_le`). A doubled counter
with a bounds check implements a counter with its bounds check, both aborting once the count
reaches the bound (`RGAlgebraTest/DataReifAssert.lean`). No new law: the split, the exchange
law and `Subsystems` were all there.

**Simulation, program against program, and the tactic (done).** `CoupledRef` asks every coupled
abstract trajectory to be an abstract run, too strong for a relation. `CoupledRefS R G E`
(`RGAlgebra/Presheaf/CoupledRefSim.lean`) asks it only of the coupled runs whose program steps,
as steps of pairs, are in `G` and whose environment steps are in `E`: those a forward simulation
chooses. It is a congruence for `⨾` and iteration (conjoining an iterated atom distributes over
`⨾`, `Subsystems`), compares steps with steps and assertions with assertions, and gives data
refinement of blocks with `E` the block's environment (`Implements.of_coupledRefS`). It is also a
congruence for `∥` (`CoupledRefS.par`), splitting the simulation's steps between the threads,
each thread's environment including the other's program steps. That split is not a
rely-guarantee law but a property of `∥` as a span over two threads (`RGAlgebra/ParSpan.lean`):
with the pullback along forgetting which thread acted (`mergeView`) and Frobenius for it, a
constraint on `c ∥ d` splits between the threads whenever what becomes a run of it, seen on
the two threads, lies within each thread's view of its share (`ParSpan.conj_par_le`); conjoined
iterated atoms are an instance (`ParSpan.iter_atom_conj_par_le`), guarantees among them. Runs
satisfy these laws (`Obs.Cmd.instParSpanLaws`, from `Cmd.push_conj_pull`). The showcase's
sequence numbers implementing an append-only log use `CoupledRefS`
(`Showcase/S6_DataRefinement.lean`).

**The frame rule, and refining piece by piece (done).** A piece refined on its own states
carries over to whole states that map onto them, each side run with its steps kept to what it
owns (`keep`): `CoupledRefS.keep` (`RGAlgebra/Presheaf/CoupledRefFrame.lean`) gives the
refinement under any coupling of the whole whose pieces are coupled, whatever it says of the
rest, when the simulation's steps where the concrete side keeps its rest keep the abstract rest
too and are the piece's simulation steps. Nothing is asked of the frame's coupling: whether the
rest stays coupled is the bridge's concern (`Implements.of_coupledRefS`). With `CoupledRefS.par`,
threads on separate components are refined one component at a time, each under its own coupling
(`CoupledRefS.par_pieces`); two doubled counters are in `RGAlgebraTest/CoupledRefFrame.lean`.
Pieces fixed in advance need no separating conjunction of commands; dynamic splits (ownership
transfer) would, through a spatial span with its own Frobenius law, and are not done.

**More concrete steps than abstract ones, phases, and threads rely-guarantee style (done).**
A concrete program that takes more steps than the abstract one refines it only where the abstract
one idles. Padded steps (`pstep r = idle ⨾ π r ⨾ idle`) idle around their step, so under a
coupling that is a function of the concrete state a padded step refines a padded step, or idling
when it leaves the abstraction alone (`CoupledRef.pstep`, `pstep_idle`,
`RGAlgebra/Presheaf/CoupledRefIdle.lean`). A refinement that holds only while some fact of the
concrete state holds, such as a spinning thread being queued, holds under the coupling alone from
a state of the fact, when the program's guarantee and the environment keep it
(`CoupledRefS.phase`, `RGAlgebra/Presheaf/CoupledRefPhase.lean`). And `CoupledRefS.par` puts the
whole simulation in each thread's environment, steps of the thread's own shape included; for
threads known rely-guarantee style, `CoupledRefS.par_rg` gives each its part of the simulation and
the other's part as environment, the parts within each other's relies
(`RGAlgebra/Presheaf/CoupledRefPar.lean`). That nobody breaks a rely in the merged runs is
synchronising the two threads' views step by step (`TwoThreadSync`,
`RGAlgebra/Presheaf/LabelSync.lean`), a theorem of the labelled two-thread model
(`Labelled.twoThreadSync`), not a new law, and so of runs (`Obs.Cmd.instTwoThreadSync`). The CLH lock refining the abstract queue lock, for any
number of threads, uses all three (`Showcase/S18_CLHRefines.lean`). To reach data refinement,
such a system needs no abort split: beside an environment within its rely, its steps are its
guarantee's, so those are the steps the simulation must match (`ImplementsE.of_coupledRefS_rg`).

Route A has the same (`RGAlgebra/LocalRefineSplit.lean`): the hiding theorem for split blocks
(`hideV_of_split`), coupled refinement over one state (`CoupledRefV`, a congruence for `⨾`,
iteration, `⊔`, and `∥` where `∥` is a span over two threads), and the bridge
(`hideV_of_coupledRefV`), or through a guarantee for threads with assertions
(`hideV_of_coupledRefV_guar`, by `le_lib_of_guar`: the immediate aborts of a block free of `x`
are free of it, and their complement, liberated, stays disjoint from them by Frobenius for `⊓`).
`dr_vcgen local I using gD` applies them. A bounded counter with its bounds check, alone and two
in parallel, is in `RGAlgebraTest/LocalVar.lean` (`bound_le`, `bound_par_le`). A route-A block
is the pullback of the route-B block (`RGAlgebra/Presheaf/RouteBridge.lean`), so the two routes
refine blocks alike (`implements_iff_hideV`).

`dr_vcgen rel R using rc, gc, qc` handles relational couplings function by function: with the
whole state hidden it applies `ImplementsC.of_transport_stepped_hidden`, hands the program's
triple to `rg_vcgen`, proves that it takes a step from its structure (`comp_stepped`), and
leaves the facts about relations, the leaf fact `qc b ⊆ transport R (qa b)` among them.

**Threads with assertions (done).** Where `c₁ ∥ c₂` aborts does not split thread by thread:
the runs before an abort are one thread's beside the other's cut short, which is not an
operation of the algebra. So the bridges also take a guarantee instead of a split: every step
the concrete program takes before it aborts is in `gD` (`Guarantees gD mc`, that is
`mc ≤ guar gD ⋒ mc`, in `RGAlgebra/ImmAbort.lean`), which `⊔`, `⨾` and `∥` keep and splits give.
Beside the coupled runs weak conjunction carries the concrete aborts along, except that an abort
at once shows nowhere which state it happened at. The law `ImmediateAborts` says it is a set of
states: `c ⋒ ⊥` has no boundary in the bi-Heyting algebra of commands, `(c ⋒ ⊥) ⊓ ￢(c ⋒ ⊥) = ⊥`,
so it is complemented, and a complemented command moves to any state over the one it happens at
(`le_push_test_seq_pull_of_isCompl`). Runs satisfy it (`Obs.Cmd.instImmediateAborts`). The
bridges `Implements.of_coupledRef_guar` and `Implements.of_coupledRefS_guar` use it; the
showcase's two concurrent issuers keep their capacity checks
(`Showcase/S6_DataRefinement.lean`).

**Program against program, by tactic (done).** `RGAlgebra/Presheaf/CoupledVCGen.lean`:

- `coupled_vcgen with tac` reduces `CoupledRefS R G E c a`, or `CoupledRef R c a`, by walking the
  two programs in step and unfolding the user's definitions on either side. It pairs `iter` with
  `iter`, `⨾` with `⨾`, `∥` with `∥` (the span over two threads comes from the instances, since
  `D` is an out-parameter of `ParSpan`), `⊔` with `⊔`, atoms with atoms (conditions `step`,
  `env`), and assertions and tests with their like (`cond`). Pairs of different shapes are left
  as goals tagged `coupled`. The frame rule (`keep`) is applied by hand, because it needs the
  pieces' couplings.
- `guar_vcgen` proves `Guarantees g c` from the structure of `c`. A loop goes through its split:
  `iter b ≤ guar g` holds when `b` takes a step in `g` first (`iter_le_guar`, by
  `iter (c ⨾ iter c) = iter c`). A loop whose body may not step first is left as a `guar` goal,
  since `iter (iter x) = ⊤`.
- `dr_vcgen sim R using G2, gD with tac` reduces `Implements` through
  `Implements.of_coupledRefS_guar`, or through `Implements.of_coupledRefS` when there is no
  `ImmediateAborts`, and runs both tactics above. Only the start `hinit` and the simulation
  `hsim` are left; those choose abstract states. `ImplementsC` and `ImplementsCE`, for programs
  returning nothing, are reduced to their runs (`ImplementsC.of_run`).
- Programs (`Comp`) are reduced to the commands they are, their runs, before either walk
  (`RGAlgebra/CompRun.lean`): commands in sequence become `⨾`, choice `⊔`, `Comp.par` `∥`, and a
  Lean `repeat` loop carrying nothing becomes `iter` of an iteration that continues, then one
  that exits (`Comp.run_forIn_unit`). A loop that never exits ends in `⊥`, which pairs with `⊥`
  (`CoupledRefS.bot`). Loops carrying values, and reads of the state (`Comp.read`), are not
  reduced: their runs are joins over the values.
- A rule that fails for want of an instance says so, rather than leaving its goal silently.

Every condition is stated over states, with membership in the library's relations unfolded
(`mem_relOn`, `mem_cplObs`, `mem_relPre`). Tests are in `RGAlgebraTest/CoupledVCGen.lean`: a
doubled counter with a capacity, alone, in parallel, as blocks, and as programs with `repeat`.
The showcase's S13 is a bounded buffer, producer and consumer, implementing a queue. The showcase's issuer proofs
are a `dr_vcgen sim` call each, plus the start and the simulation.

**Limitations and what remains.**

- Negative tests need the `Obs` model (a wrong implementation must fail there).
- Still to do: `dr_vcgen rel` for blocks with an observable part beyond the transport rule's conditions,
  history ghosts beyond the start (`of_rgt_inv` covers invariants over the initial state),
  and backward simulation.
