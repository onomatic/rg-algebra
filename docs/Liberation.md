# Liberation, local variables and the two routes to data refinement

Status, 18 December 2026: sections 1–5 are built, both routes to data refinement included, and
every class has a model in runs. Section 6 lists what is left.

Liberation was first explored several ways: from `∥` with a relative adjoint, on presentations,
by septraction in separation logic, and in an older trace model. That work is in the archive
libraries `RGAlgebraArchive`, `SepRGArchive` and `SepAlgArchive`. They still compile, but the
main libraries no longer import them. This note describes what replaced them.

## 1. In the algebra: Meinicke and Hayes's axioms

`RGAlgebra/Liberation.lean`.

**Variables.** A state has named variables (`Vars α V`): a lawful lens for each, and the lenses
of distinct variables are independent. Liberation of states and relations is *defined* from the
lenses, not assumed:

- `vary x`: two states that differ at most in `x`;
- `libS x p`: `p` with `x` arbitrary;
- `libR x r`, `firstR x r`, `lastR x r`: `r` with `x` arbitrary at both ends, at the first state
  only, or at the last state only;
- `idv x`: steps that leave `x` unchanged, Meinicke and Hayes's `id(x)`.

**`Liberation`** assumes `E x` (written `𝔼 x` in Lean) on commands, following Isabelle's `lib_lattice`,
`test_liberation` and `sync_liberation`:

- (19) `c ≤ E c`;
- (20) `E(c ⊓ E d) = E c ⊓ E d`;
- (21) liberations of different variables commute;
- (22) `E` preserves joins;
- tests and steps are liberated as their predicates and relations;
- (65) `E(c ⊗ E d) = E c ⊗ E d` for `∥` and `⋒`.

**`LiberationStages`** adds liberation of only the first state, `F`, and of only the last
state, `L`, following `liberation_stages` and `seq_lib`:

- `F` and `L` satisfy the lattice laws;
- (37)–(41);
- (66);
- the sequential laws (59) and (60), `E(c ⨾ F d) = E c ⨾ E d = E(L c ⨾ d)`.

From these, `E(c ⨾ d) ≤ E c ⨾ E d`, and freedom of a variable is closed under `⨾`.

**`LiberationJunction`** is the junction law, Meinicke, Hayes and Jones's (27), relative to a
predicate `Q`:

```
E(c ⨾ τ Q ⨾ iter(atom g' r')) = E(c ⨾ τ Q) ⨾ iter(atom g r)
```

It holds for `g` and `r` free of `x`, `g' ⊆ g` and `r' ⊆ r`, when every `g` or `r` step from a
state of `Q` lifts, up to `x`, to a `g'` or `r'` step into `Q`. There is also a version for one
step. It is a class of its own because it is not among Meinicke and Hayes's laws.

Local variables need it. Neither of the following follows from the Meinicke–Hayes laws alone:

- `E x (demand id(x)) = chaos`;
- `E x (guar id(x)) = chaos`.

Isabelle's proofs of them go through lemmas about tests (`test_lib`, `lib_sigma`) and look
spurious. Both follow from the junction law.

## 2. In the runs model: a spatial convolution

`Obs/LibRuns.lean` makes commands over runs, with named variables, an instance of
`LiberationJunction` (`Obs.Cmd.instLiberation`). The same liberation has three readings:

- cylindrification along the projection to the rest, `π* ∃_π` (`lib_eq_libL`);
- septraction by the unit of `⋒` followed by its coimplication, `E_P c = P ❀∗ (P -⊛ c)`
  (`lib_eq_sept`). Septraction and coimplication are span constructions like `∥` and `⊛`, with
  the legs rearranged (`Obs/Liberation.lean`);
- the convolution over the havoc span `σ ← σ × a → σ`: forget the value of `x`, then set `x`
  (`lib_eq_havoc`).

### Liberation at the first and last states

`Obs/LibStages.lean` makes commands over runs an instance of `LiberationStages`
(`Obs.Cmd.instLiberationStages`), so Meinicke and Hayes's stage laws have a model. Changing one
end of a run is not a relabelling of states, so the construction is a different one. Over runs,
each of `E`, `F` and `L` is a saturation: the runs that are equivalent to one of the command's.
The equivalences are:

- for `E`, the same run after forgetting `x` (`lib_eq_sat`);
- for `F`, the same run with `x` varied in its first state;
- for `L`, the same run with `x` varied in its last state.

A saturation by an equivalence that respects the order of observations is a closure with the
cylindric law, preserves joins, and commutes with another when their relations commute. So the
lattice laws, (21) for `F` and `L`, and (37)–(41) are facts about relations on runs.

- (66) comes from presenting `F` also as a cylindrification, along setting `x` in the first
  state to a fixed value. The relabelling lands in the runs whose first state has that value.
- The `≤` halves of the sequential laws (59) and (60) come from `lib_seq_le`, which the runs
  model already has.
- For the `≥` halves, two runs that are each like one of the commands' runs up to `x` are
  joined. Moving the first state of the second run, or the last state of the first, makes them
  meet at the junction.

`L` leaves a run that aborts alone. An abort's observations include every extension of it, and
varying its last state would have to vary those extensions too. So in the model, an immediate
abort's state is liberated by `F` and `E` but not by `L`. All the laws hold this way, and the
choice is not visible in them.

## 3. In the presheaf layer: pull after push

`RGAlgebra/Presheaf/Liberation.lean`. For any presheaf of command algebras, liberating `x` is
pulling back after pushing forward along the projection to the rest (`Presheaf.cyl`).

**From the presheaf laws alone:**

- the closure laws;
- tests and steps, since pushing forward along a map onto takes tests and steps to images
  (`push_test`, `push_step`, `push_env`);
- (65) for `⋒`, by Frobenius;
- the junction law, by the presheaf's own junction law `push_seq_iter`.

**Asked for, `CylLaws`:**

- Frobenius for `⊓`;
- Frobenius for `∥`;
- liberations of two variables commute.

From these, `Presheaf.liberationJunction` builds the instance. The runs model discharges each:

- Frobenius for `⊓`, by the back condition;
- Frobenius for `∥`, by the cylinder of the span of `∥`;
- commutation, by `libL_comm`.

**Septraction and coimplication, in any presheaf.** `RGAlgebra/Presheaf/Sept.lean` gives
convolution over a span of state maps, `conv f g h c d = h_! (f* c ⋒ g* d)`, and septraction
(the legs the part, the whole and the rest) with coimplication, its right adjoint where it keeps
magic. Liberation by `P` is their closure. With `P` the unit of `⋒` and the whole the apex itself,
it is pull after push, so liberating a variable is septraction and coimplication over the span
forgetting it (`Presheaf.cyl_eq_lib`), from the presheaf laws alone. This is the presheaf-level
form of the runs model's `lib_eq_sept`. Parallel composition is the same shape over thread
labels instead of states (`RGAlgebra.Labelled.par`).

## 4. Local variable blocks

`RGAlgebra/LocalVar.lean`, after Isabelle's `Local.thy`:

```
local x, c = 𝔼 x (demand id(x) ⋒ c) ⋒ guar id(x)          (`localV`)
var x, c   = idle ⨾ (local x, c) ⨾ idle                      (`varV`)
```

Meinicke and Hayes write `local x . c`, `E x` and `var x . c`; the notation follows Lean's
binders.

Built:

- `lib_demand_idv` and `lib_guar_idv`, from the junction law;
- `local x, 𝔼 x c = 𝔼 x c ⋒ guar id(x)`;
- `introduce_local`, `introduce_var`, and their versions as refinements;
- the block keeps its guarantee;
- a part free of `x` moves into the block.

## 5. Two routes to data refinement

### A. In one algebra, with local blocks

This is Meinicke, Hayes and Jones's route. Both representations are variables of one state:
the abstract `x` and the concrete `y`, beside the observable `z`.

- A coupling invariant `I` relates them, and is conjoined on every step (`within I`).
- Coupled refinement is `τ I ⨾ (within I ⋒ c) ≤ τ I ⨾ (within I ⋒ d)`. It is a congruence, and
  it is what `CoupledRef` does over a product of states.
- The hiding theorem then gives `var y, frame c ≤ var x, frame d`. Frames say which
  variables each body may change.

Everything stays over one state type, and the coupling is a predicate on it. Liberation hides
the representations.

**Built** (`RGAlgebra/LocalRefine.lean`): the hiding theorem, proved from the axioms with no
further assumption. In Isabelle it is `CouplingInvariants.dataref`, which is `sorry` there.

- A data structure with `y` hidden is `hide y ∈ init, c = 𝔼 y (τ init ⨾ (c ⋒ demand id(y)))`
  (`hideV`), a local block without its guarantee.
- `hideV_of_coupling`: the concrete block refines the abstract block with both representations
  hidden, given:
  - a coupling `I` that depends only on `x` and `y`, and that each concrete start reaches by
    choosing `x`;
  - concrete program steps free of `x`, after which `x` can again be chosen to couple;
  - their (69): beside coupled runs, the concrete block with `x` liberated is the abstract block.
- When the abstract block does not mention `y`, that is the abstract block itself
  (`hideV_le_of_coupling`).
- With frames, the local blocks compare: `(local y, c) ⋒ guar id(x) ≤ (local x, a) ⋒ guar id(y)`
  (`localV_of_coupling`).

The proof is the presheaf proof (`Implements.of_coupling`) with liberation in place of pushing
forward:

1. lifting the concrete block to coupled runs is the junction law;
2. Frobenius is modularity of `⋒`, law (65);
3. composing the two pushes is commuting the two liberations, law (21).

**Also built:** aborting blocks, simulation and a rely-guarantee rule, as in route B.

- `lib_seq_iter_abort_le`: the junction law for runs that may abort after an environment step,
  from the junction laws for steps.
- `hideV_of_sim`: the hiding theorem for blocks that may abort, where only the coupled runs a
  forward simulation chooses need be abstract runs. `hideV_of_coupling` is its special case.
- `hideV_of_rgt`, `hideV_le_of_rgt`: the rely-guarantee rule. It asks only facts about
  relations: the coupling is reachable and ignores steps that leave both representations alone,
  the concrete rely allows what the abstract one does, each concrete guarantee step is matched by
  an abstract one, and the postconditions agree at coupled ends.
- `free_rgt` (`RGAlgebra/LibFree.lean`): a rely-guarantee specification that does not mention
  `x` is free of it. The rule uses this for the concrete specification.

These need two more laws in the junction class, both theorems under Meinicke and Hayes's stage
laws and both proved in the presheaf instance:

- `lib_seq_le`: liberating a sequence lies within the sequence of liberations (pushing forward
  is lax);
- `lib_seq_top`: aborting after a liberated run lifts (the presheaf's `push_seq_top`).

`RGAlgebraTest/LocalVar.lean` checks that commands over runs of three cells get all of this. A
doubled counter implements a counter, with every obligation discharged (`doubled_le`).

### B. Across state types, in the presheaf layer

The concrete and abstract programs are written over their own state types. Pull and push relate
them (`RGAlgebra/Presheaf/`):

- `block` pushes a program onto the observable part;
- `Implements` compares two blocks, with the hiding theorem `Implements.of_coupling`;
- the rely-guarantee rule `Implements.of_rgt`;
- `dr_vcgen`;
- `CoupledRef`, thread by thread.

`docs/DataRefinement.md` has the details. Everything here is built.

### How they relate

Each block hides a representation, and the two do it the same way.

- In route A, hiding is `E y`, liberating the concrete variable over one state.
- In route B, hiding is pushing forward onto the observable part.
- Section 3 shows that liberation is pulling back after pushing forward along the projection to
  the rest.

So a route-A block is the pullback of the route-B block (`RGAlgebra/Presheaf/RouteBridge.lean`).
When the variable `y` is exactly what a lens `v` hides (`Hides v y`: states observed alike
differ only in `y`, and setting what is observed leaves `y` alone), the rest of `y` and what `v`
observes differ by a bijection, the environment leaving `y` alone is the one changing only what
is observed, and

    hide y ∈ init, c = v.get* ⟪init ▸ c⟫ v          (`hideV_eq_pull_block`).

Pulling back along an observation, which takes every value, reflects refinement
(`push_pull_of_surjective`), so the two routes refine blocks alike: `⟪ic ▸ c⟫ v ≤ ⟪ia ▸ a⟫ v`
holds exactly when `hide y ∈ ic, c ≤ hide y ∈ ia, a` (`implements_iff_hideV`). The runs model is an
instance (`RGAlgebraTest/RouteBridge.lean`). The junction law of each route comes from the
presheaf's.

Use B when the programs already exist over their own types. Use A when everything is written
over one state with lenses, or when the result must hold in any model of the algebra.

## 6. What is left

Nothing in the liberation story. The bridge between the routes is proved for any presheaf with
the laws liberation along the rests needs (`CylLaws`), the runs model among them.
