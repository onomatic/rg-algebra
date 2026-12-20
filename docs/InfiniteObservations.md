# Infinite observations: analysis and repair

**Status: repaired.** Observations may be infinite, steps have no length, and over runs
`terminate < chaos` (`Run.terminate_lt_chaos`, `Obs/Divergence.lean`). What follows is the
analysis as it was found, then what was built.

## The problem

The observation framework (`Obs`) had finite observations only. It is not just the runs
instance: the framework itself forces it in two places.

1. **Pure observations form a category** (`SeqObs`, since f14c905). Every observation has a
   target `tgt : P → O` and a right unit (`cat_unit`), and can be followed by anything starting
   at its target. An infinite run has no last state, so there is no arrow for it. Encoding one
   as an arrow that absorbs what follows (`cat p q = p`) contradicts `tgt_cat` unless nothing
   leaves `tgt p`, and contradicts `LeftCancel`. Non-termination is only a flag
   (`Status.abort`, `Status.fail`), always on a finite observation.

   The first version (7c10212) let an observation ignore what follows, which left room for
   infinite observations. Moving non-termination into flags on arrows of a category removed
   that room.

2. **`StepObs.len : P S L → ℕ`** with `len_cat_step` makes every observation a finite sequence
   of steps: observations are an initial algebra (lists), not a final coalgebra (colists).

### Consequence: guarded fixpoints are unique, so `terminate = chaos`

`Cmd.le_of_guarded` (strong induction on `len`) shows that a step-headed unfolding has at most
one fixpoint, so `iter c = fiter c` for every step command `c`. With `chaos = iter atom` this
gives

    terminate = fiter atom ⨾ skip = chaos

in the model, checked in Lean (scratch file, below). So `tspec q = pspec q`: **the model cannot
tell total from partial correctness**, and `infiter` of steps contains no infinite runs, only
their failed prefixes.

```lean
example : (terminate : Cmd (Flagged.fails (P S Agent))) = RelyGuaranteeAlgebra.chaos := by
  refine le_antisymm terminate_le_chaos ?_
  have hatom : (atom Set.univ Set.univ : Cmd (Flagged.fails (P S Agent))) =
      Cmd.stepsCmd (Cmd.labelled Agent.prog Set.univ ∪ Cmd.labelled Agent.env Set.univ) := by
    change Cmd.stepCmd Agent.prog Set.univ ⊔ Cmd.stepCmd Agent.env Set.univ = _
    exact Cmd.atom_eq _ _
  have h : (iter (atom Set.univ Set.univ) : Cmd (Flagged.fails (P S Agent))) ≤
      fiter (atom Set.univ Set.univ) := by
    rw [hatom]
    exact Cmd.le_of_guarded (iter_unfold _).le (fiter_unfold _).ge
  calc (RelyGuaranteeAlgebra.chaos : Cmd (Flagged.fails (P S Agent)))
      = iter (atom Set.univ Set.univ) := SyncSteps.chaos_eq
    _ ≤ fiter (atom Set.univ Set.univ) := h
    _ = fiter (atom Set.univ Set.univ) ⨾ nil := (seq_nil _).symm
    _ ≤ terminate := seq_mono_right _ (nil_le_skip (α := S))
```

## What is affected, and what is not

**Not affected: everything proved from axioms.** `RGAlgebra` (iteration, termination,
trading, parallel introduction, `rgt`, `parBig`), the `Comp` layer, and the sieve and findP
proofs use only the class axioms. Those are Hayes et al.'s (`skip = ε^ω`, `chaos = Atomic^ω`,
`InfiniteSync`, abort strictness, the exchange laws), which hold in their model with possibly
infinite Aczel traces. Nothing in them uses finiteness. `SepAlg` and `SepRG` are separate.

**Weakened: corollaries in the model.** `Sieve.sieve_runs` and `FindP.findP_runs` are stated
for commands over runs. They are true, but in that model they only say partial correctness.

**To redo: three proofs that induct on length**, all in `Obs/Sync.lean`. Each is correct for
finite observations. With infinite ones:

| Proof | With infinite observations |
|---|---|
| `skip_eq_iter` (`skip = iter ε`) | True. `skip ≤ iter`: coinduction (`skip ≤ nil ⊔ ε ⨾ skip`), no length. `iter ≤ skip`: length induction for finite observations; for infinite ones, build the env-only preimage by corecursion. |
| `le_of_guarded` | **False.** The least fixpoint of `x ↦ T ⨾ x` has only failed prefixes; the greatest has the infinite runs. Delete it, or restrict it to commands with only finite observations. |
| `chaos_eq_iter` | True. `chaos ≤ iter`: coinduction. `iter ≤ chaos`: an abort is finite, so length induction shows `iter` has none. |
| `instInfiniteSync` | True, but it needs a new proof: build the pair observation of an infinite merged run by corecursion, one step at a time from `stepsCmd_seq_par`, then show its projections lie in each `infiter` by coinduction. |

**To revisit: the generic layer.** `tgt` appears in `Seq` (32 uses), `Functor` (25), `Sync`
(15), `FlagConj` (7), `Steps`, `Run`, `Atomic` and `Tests`. `Par`, `Frobenius`, `Indexed`,
`IndexedObs`, `Liberation`, `LibLens`, `Sep`, `PullHom` and `RGA` work with the lifting
conditions and the push/pull adjunctions, and do not touch targets. Their statements should
survive if the lemmas they use keep their statements. No law of the generic layer is expected
to become false: they are all laws of Hayes's infinite model.

## Repair plan

### 1. Observations without a right unit (the original idea)

Generalise `SeqObs` so that an infinite observation is one with no target, so no right unit:

- `tgt : P → Option O`. Concatenation `cat p q` is constrained only when
  `tgt p = some (src q)`.
- `cat_unit` only for finite `p`. `unit_cat` stays for all `p`.
- `Prefix p q := p = q ∨ ∃ s, tgt p = some (src s) ∧ cat p s = q`. An infinite observation is
  maximal.
- `LeftCancel` and `LinearPrefix` keep their statements.

Algebraically this is a category acting on the left of a set of infinite arrows (an
ω-semigroup, or Wilke algebra, with many objects). A single type with an optional target
retrofits more easily than two types (finite, infinite) with an action, since `Flagged` and
every case split on it stay as they are.

`Flagged`: an infinite observation that ends `done` is divergence. `sq` keeps it, since nothing
can follow:

```lean
| ⟨p, .done⟩, y => match tgt p with
    | some o => if o = src y.obs then ⟨cat p y.obs, y.st⟩ else ⟨p, .fail⟩
    | none => ⟨p, .done⟩
```

Abort and fail happen at a point, so on an infinite observation they mean nothing. As built
(step 1, done), the order gets one more clause: flaggings of the same infinite observation are
equivalent (`Flagged.le_of_tgt_none`). That quotients out the junk without changing the type
`Flagged`, which a finiteness field would have done at about 140 constructor sites. `sq` keeps
its definition: an infinite observation followed by anything is that observation flagged failed,
which is equivalent to it. `chaos` becomes the observations that do not abort or are infinite.

`SeqHom` (`Functor`): `tgt_map` becomes `tgt (F p) = (tgt p).map obj`, so functors preserve
finiteness. `PrefixLift` and `ContLift` keep their statements; for runs, continuation lifting
now includes infinite continuations.

Commands stay *all* lower sets, not limit-closed ones. A command may contain every failed
prefix of an infinite run without the run itself. That is what lets `terminate` differ from
`chaos`, and lets fairness be expressed (by `⋒` with a fairness command, as in Hayes et al.).

### 2. Steps without a length, completed by ω-chains

`StepObs` no longer has a length. Its only use outside the fixpoint proofs was that a
step-headed observation is not a unit, now a disjointness field (`cat_step_ne_unit`). Finite
observations are an inductive predicate, `FinSteps` (a unit, or a step in front of one), so
induction on them needs no length and no axiom.

The laws about greatest fixpoints need more than `StepObs`. Junk models show it:

- **Transfinite runs.** A run of length `ω + 1` (infinitely many steps, then one more, to a
  limit state and on) has a target, so it is "finite" in the sense of `SeqObs`, and it satisfies
  every `StepObs` axiom. Flagged aborted, it unfolds into steps forever, so it lies in
  `iter atom`, the greatest fixpoint, but not in `chaos`. Command-level induction does not reach
  it: `fiter c = ⨆ n, c ^ n` (`fiter_eq_iSup`) gives induction for least fixpoints, and this run
  is in no `atom ^ n`.
- **Two infinite observations with the same unfolding**, only one of them the relabelling of
  something over `Unit`. The other lies in `iter ε` but not in `skip`.
- **Missing infinite observations.** If some infinite pair runs do not exist, `InfiniteSync`
  fails.

So the step layer gets a class, `CompleteSteps`, saying that observations are the completion of
the finite ones by ω-chains, with no representation imposed:

- `finSteps_of_tgt`: an observation with a target has finitely many steps (no transfinite runs);
- `ext`: an observation is determined by its finite prefixes;
- `complete`: every nonempty chain of finite observations, closed under prefixes, is the set of
  finite prefixes of an observation.

Positions come from the chain of an observation's finite prefixes, not from `ℕ → Option`, so
the formulation is functorial: a functor sends factorisations to factorisations, which index
positions would not survive under a change of granularity.

The proofs (`Obs/Sync.lean`, `Obs/Atomic.lean`):

| Law | Proof |
|---|---|
| `skip ≤ iter ε`, `chaos ≤ iter atom` | Coinduction. No completeness needed. |
| `iter (stepsCmd T) ≤ chaos` | An observation with a target is `FinSteps`, and induction on it (`le_of_guarded_fin`) shows it does not abort. One without a target is in `chaos` whatever its flag. |
| `le_push_of_guarded` | The core: pushing forward along a relabelling commutes with greatest fixpoints of step-headed unfoldings. Finite observations by `FinSteps` induction. An infinite one: choose, by dependent choice, one step at a time, a step that relabels into the observation's next step. The chosen finite observations form a chain, `complete` gives its limit, `ext` shows the limit relabels to the observation, and coinduction puts the limit in the fixpoint. |
| `iter ε ≤ skip` | `le_push_of_guarded` along `envOnly`, then `iter ≤ chaos` over `Unit`. |
| `InfiniteSync` | For `⋒` and `⊓`, monotonicity: the steps are common to both sides. For `∥`, `le_push_of_guarded` along `merge`, then `infiter ≤ pull (infiter)` for each thread, by coinduction and the push-pull adjunction. |

`le_of_guarded` (unique fixpoints for all observations) is gone: it is false once observations
may be infinite.

### 3. The runs instance

`Run L S`: a start state and a tail that is a list of steps (`Tail.fin`) or a stream of them
(`Tail.inf`, Mathlib's `Stream'`). Concatenation appends, maps are pointwise, and weak pullbacks
of infinite runs choose a witness at every position at once (`Run.stream_pullback`).
`CompleteSteps`: an ω-chain of finite runs with a longest member is that member; without one,
its limit is the stream whose `n`-th step is that of any member longer than `n`.

### 4. Acceptance test

`Run.terminate_lt_chaos`: over runs with a nonempty state type, termination is strictly below
chaos. The witness is a run of program steps forever. It is in `chaos`, but every terminating
run eventually leaves every step to the environment (`Run.terminate_le_evCmd`, by `fiter`
induction). So `sieve_runs` and `findP_runs` now mean total correctness.

### Still open

- **Recursion under `∥`**, as in `X = recv ⨾ (handle ∥ X)`: `Comp` has no general fixpoint, and a
  lifting lemma like `le_push_of_guarded` for arbitrary guarded functionals is not written. Two
  cases without the step before `∥` are built: infinitely many copies of a thread
  (`Labelled.rep`, `rep c = c ∥ rep c`) and any finite number of them (`parStar`, the least
  solution of `X = skip ⊔ c ∥ X`); see `docs/Map.md`.
- **Fairness** is now expressible (commands need not be limit-closed) but nothing uses it.
