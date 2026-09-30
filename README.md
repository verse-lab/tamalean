# Tamalean

A Lean 4 formalization of Tamarin-style protocol verification with **certified backward search**.
The backward search emits a refutation plan that the Lean kernel checks: when every branch of the plan closes, the kernel has verified that the security property holds for all valid protocol traces.
A model can declare redundancy criteria, classes of attacker derivations the proof search may rule out because an equivalent derivation always remains. They never affect what a lemma stated over every trace means; a statement written by hand over the model's non-redundant traces refers to the criteria it declares ([Current limitations](LIMITATIONS.md), §8).

See [Current limitations](LIMITATIONS.md) for the active `TamaleanCore` stack
and the boundary between representability, plan checking, and plan search.

The trace semantics is Tamarin's, with two deliberate differences, both about fresh
names ([LIMITATIONS §3.1](LIMITATIONS.md#31-deliberate-differences-from-tamarin-fr-logs-an-action-and-freshness-is-stated-on-it)):
the attacker's `fr` rule logs a built-in action, `[] --[Fresh(~x)]-> [Fr(~x)]`, where
Tamarin's Fresh rule logs none, and the assumption that a name is generated at most once
is stated on that label, where Tamarin states it on rule instances (its constraint rule
DG4). Refinement proofs need both on the observable trace. On every model that passes
the registry check `frFromFreshB` the two readings of freshness coincide
(`GRuleRegistry.freshUnique_iff_freshInstanceUnique`), so a lemma that does not mention
the built-in action means what it means in Tamarin. Every registry built from the default
attacker rules and protocol-role rules passes the check
(`GRuleRegistry.frFromFresh_of_default`), and that is how the `tamarin_theory` command
builds every model; a hand-built attacker rule that logs the built-in action can fail it. The
built-in action has no spelling in the property DSL or a `.spthy` file, where `Fresh(…)`
is a protocol action, as in Tamarin.

Built on Lean 4 (v4.34.1). `TamaleanCore` depends on nothing outside Lean but
ProofWidgets; the other libraries use Mathlib.

## Building

```bash
lake build
```

`TamaleanCore` is compiled to native code (`precompileModules`), so the plan
search that `certify` runs is native wherever the library is loaded: `lake build`,
`lake lean` and the editor. Plain `lake env lean` does not load it and interprets
the search instead.

## Codebase Map

`lakefile.toml` defines eight libraries, all built by `lake build`:

| Library | Contents |
|---------|----------|
| `TamaleanCore/` | The prover. Terms, patterns and rules (`Term.lean`, `Pattern.lean`, `Registry.lean`) and their semantics modulo an equational theory (`Semantics.lean`, `Theory.lean`, `ModuloTheory.lean`); redundancy criteria, the non-redundant traces they keep and the checker over those (`Redundancy.lean`, `RedundancyChecker.lean`); the normalizer specification and the certified AC/rewrite engine (`NormalizationSpec.lean`, `ACNormalize*.lean`, `RTheory.lean`); the attacker rules (`Attacker.lean`); source analysis (`Sources.lean`, `DerivedSources.lean`, …); refutation plans, their verified checker, the untrusted search, the reports of its dead ends and the tactics (`Refutation*.lean`, `SearchGoals.lean`); the property DSL (`DSL.lean`) and the `tamarin_theory` / `tamarin_theory_file` frontends (`TamarinFrontend.lean`, `TamarinFile.lean`). Imports nothing outside Lean but ProofWidgets. |
| `TamaleanTheories/` | Certified equational theories for the frontend's builtins: the DH exponent-commutation fragment (`DH`), Tamarin's full DH theory (`DHGroup`, built on its `inv`-free fragment, the DH monoid `DHMonoid`), xor (`Xor`), multiset union (`Multiset`), with the AC-with-unit layer shared by xor and the DH monoid (`ACU`); `MathlibBridge.lean` relates core's collections to Mathlib's. |
| `TamaleanMinimalExample/` | The MinimalPSK protocol (`minimal.spthy`) in the `tamarin_theory` frontend (`MinimalPSK.lean`): its trace lemmas proved by `certify` (`CertifiedProofs.lean`; all its lemmas are collected in `SpthyLemmas.lean`), statements over non-redundant traces and a user-supplied redundancy criterion (`NonRedundantTraces.lean`), hand-written plans (`RefutationPlans.lean`), source refinements, and further demos, among them a DH model over the exponent-commutation fragment (`DhTranslated.lean`, `DhProperties.lean`). |
| `TamaleanDHExample/` | `dh.spthy` (signed Diffie–Hellman) over Tamarin's full DH theory: all seven lemmas (`Lemmas.lean`). |
| `TamaleanXorExample/` | `LAK06.spthy` over Tamarin's xor theory: its four lemmas, settled as Tamarin settles them (`Lemmas.lean`). |
| `TamaleanSpthy/` | `tamarin_theory_file` on `.spthy` files: `minimal.spthy` read as written (`MinimalSpthy.lean`), the reader's fixtures in `spthy/` (`SpthyReader.lean`), and the attacker's deconstruction rules checked against Tamarin's (`DeepDestructors.lean`). |
| `Tamalean/` | Legacy: a minimal model of Tamarin's terms, facts, rules and steps. |
| `TamaleanMinimal/` | Legacy: the first backward and forward solvers, for MinimalPSK. |

The design of the active stack is summarised in [architecture-summary.md](architecture-summary.md). The two legacy libraries are described below.

### `Tamalean/` — Foundational Model

A minimal formalization of Tamarin's term/fact/rule/step model.

| File | Purpose |
|------|---------|
| `Term.lean` | `Term` (Const, Var, Hash), ground-term predicate, instantiation |
| `Fact.lean` | `TamarinFact` (name + term), instantiation over multisets |
| `Steps.lean` | `Rule`, `Step` (single rule application), `Steps` (trace of steps) |
| `BuiltIn.lean` | Intruder rules (Fresh, Coerce, Pub, ISend, IRecv, ...) |
| `Examples.lean` | Small worked proofs of reachability and unreachability |

### `TamaleanMinimal/` — Legacy Solver Library

A richer model with symmetric encryption, pairs, persistent facts, and both forward and backward solvers for the MinimalPSK protocol.

| File | Purpose |
|------|---------|
| `Term.lean` | `Term` (Fresh, Const, Hash, SEnc, Pair) with decidable equality |
| `Fact.lean` | `TamarinFact` (In, Out, Fr, KD, KU, Psk, protocol states), `ActionFact` (Fresh, Running, Commit, Secret, ...), persistent vs linear classification |
| `Rule.lean` | `MinimalProtocolRule` — 8 rules for PSK-based authentication |
| `BuiltIn.lean` | Protocol-generic infrastructure: `Step`, `Steps`, `Traces`, `atIdx`, `Valid`, `DetailedTrace`, Fr linearity proofs (see [Core Concepts](#core-concepts)) |
| `BackwardSolverGeneric.lean` | Protocol-generic backward search: `BackwardSearchState`, `StepResult`, `FactSourceEnumeration`, `replayToProof` (see [Soundness Chain](#the-soundness-chain)) |
| `BackwardSolver.lean` | MinimalPSK-specific fact source enumerations and the worked example `runningImpliesFresh_contradicted` |
| `BackwardSolverTests.lean` | Regression tests for the backward solver |
| `BackwardSearchServer.lean` | REPL server for interactive backward search (init, step, back, dot, lean) |
| `SolverGeneric.lean` | Protocol-generic forward solver with `solveAndCheck_sound` |
| `Solver.lean` | MinimalPSK-specific forward search enumerators |
| `TamarinDSL.lean` | Tamarin-style syntax macros for lemma goals |
| `Examples.lean` | Forward reachability proofs (`reveal_executable`, `finish_executable`) |
| `Tactic.lean` | `tamarin_backward`, a stub tactic that only logs the goal |
| `ExamplesTactic.lean` | Lemmas stated in the DSL, among them the library's one `sorry` (`running_implies_fresh_theorem`) |
| `HelperLemmata.lean` | Placeholder for additional helper lemmas |

### Supporting Files

| File | Purpose |
|------|---------|
| `server.py` | Python web server for the legacy interactive backward search UI |
| `minimal.spthy` | Reference Tamarin specification of MinimalPSK |
| `scripts/guards/` | A regression fingerprint of the built tree (`Fingerprint.lean`) and a script comparing two runs (`compare.py`) |

## Core Concepts

This section and the ones after it describe the legacy `TamaleanMinimal` library. All definitions below are in `TamaleanMinimal/BuiltIn.lean` unless noted otherwise.

**Terms** (`TamaleanMinimal/Term.lean`): Cryptographic messages — `Fresh n`, `Const s`, `Hash t`, `SEnc m k`, `Pair a b`.

**Facts** (`TamaleanMinimal/Fact.lean`): Protocol state elements. Linear facts (`In`, `Out`, `Fr`) are consumed on use (multiset semantics). Persistent facts (`KD`, `KU`, `Psk`) are never consumed (set semantics).

**Action facts** (`TamaleanMinimal/Fact.lean`): Trace labels emitted by rules — `Fresh t`, `Running role1 role2 data`, `Commit ...`, `Secret ...`, etc.

**Protocol typeclass** (`BuiltIn.lean`): Any `Protocol` instance provides `ProtocolRule` and proofs that protocol rules never produce `Fr` facts or `Fresh` actions (only the built-in `fr` rule can).

**Step / Steps** (`BuiltIn.lean`): `Step s r s'` witnesses a single rule application transforming state `s` to `s'`. `Steps initialState tr n s'` witnesses a sequence of `n` steps producing trace `tr`.

**Traces** (`BuiltIn.lean`): `Traces tr` asserts that trace `tr` is reachable from the initial state via some sequence of rule applications.

**atIdx** (`BuiltIn.lean`): `atIdx Proto tr f i` means action fact `f` occurs at index `i` in a valid trace `tr`.

**Valid** (`BuiltIn.lean`): `Valid tr` requires that fresh values generated at different trace indices are distinct (Fr linearity).

**Security properties** use two macros:
- `forallTraces Proto P` expands to `∀ tr, Traces tr → Valid tr → P tr` (all-traces properties)
- `existsTrace Proto P` expands to `∃ tr, Traces tr ∧ Valid tr ∧ P tr` (reachability/attack existence)

## The Soundness Chain

This is the key contribution: how does the backward solver's output constitute a Lean-verified proof that a security property holds?

### 1. Stating the Property

A security lemma like "Running implies Fresh" is an all-traces property:

> For all valid traces, if `Running(R, I, ⟨⟨I,R⟩, n⟩)` occurs at index `i`, then `Fresh(n)` occurs at some index `j`.

This is expressed using the `forallTraces` macro, which expands to:
```lean
∀ tr, Traces tr → Valid tr → (Running(...) @ i → ∃ j, Fresh(n) @ j)
```

where `Traces tr` means the trace is reachable, `Valid tr` means fresh values are unique, and `f @ i` is `atIdx Proto tr f i`.

### 2. Negation as a Search State

The backward solver works by contradiction. It encodes the **negation** of the property as a `BackwardSearchState` (`BackwardSolverGeneric.lean:701`):

```
BackwardSearchState :=
  constraints  -- opaque predicate: "¬∃ j, Fresh(n) @ j ∧ Running(...) @ i"
  goals        -- open subgoals to resolve (fact patterns at index variables)
  indexConstraints    -- ordering between index meta-variables
  actionConstraints  -- which action facts must/must-not exist
```

For a standard lemma of the form `ante @ i → ∃ j, cons @ j`, the initial state is constructed with:
- **constraints**: `(¬∃ j, cons @ j) ∧ ante @ i` (the negation)
- **goals**: `[actionGoal ante_pattern (concrete i)]` — a single goal matching the antecedent
- **actionConstraints**: `[notExists cons_pattern]`

The `TamarinDSL.lean` macro generates this encoding automatically from Tamarin-style syntax.

The key definition is **`BackwardSearchState.contradicts`** (`BackwardSolverGeneric.lean:741`):

```lean
def contradicts (s : BackwardSearchState) : DetailedTrace Proto → Prop :=
  fun dt => DetailedTraces dt → DetailedValid dt →
    ∀ tv : TermValuation, s.constraints dt tv →
      ∀ v : IndexValuation,
        (∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v) →
        ∃ g ∈ s.goals, ¬(g.toProp dt v tv)
```

This says: for every valid detailed trace, under any valuation satisfying the constraints and index ordering, at least one goal is unsatisfiable.

Note that `contradicts` operates on `DetailedTrace` (which records full rule applications), not `Trace` (which records only action labels). Conversion lemmas in `BuiltIn.lean` bridge between the two representations:
- `Traces_has_DetailedTrace`: every `Trace` has a corresponding `DetailedTrace`
- `detailedAtIdx_to_atIdx` / `atIdx_to_detailedAtIdx`: action facts transfer between levels
- `Valid_to_DetailedValid`: validity lifts to detailed traces

### 2a. From `contradicts` Back to the Security Property

The bridge from `∀ dt, s.contradicts dt` back to the original `forallTraces` property is provided by **`standard_lemma_soundness`** (`BackwardSolverGeneric.lean`):

```lean
theorem standard_lemma_soundness
    (ante cons : ActionFact) (i : Nat)
    (afp : ActionFactPattern)
    (h_afp : ∀ tv, afp.eval tv = ante)    -- actionGoal uses concrete terms
    (s : BackwardSearchState)
    (h_constraints : s.constraints = fun dt _tv =>
      (¬∃ j, detailedAtIdx dt cons j) ∧ detailedAtIdx dt ante i)
    (h_goals : s.goals = [.actionGoal afp (.concrete i)])
    (h_ic : s.indexConstraints = [])
    (hcontradicts : ∀ dt, s.contradicts dt) :
    ∀ tr, Traces tr → Valid tr → atIdx Proto tr ante i → ∃ j, atIdx Proto tr cons j
```

This theorem says: if the backward search proves `contradicts` for a state encoding the negation of `ante @ i → ∃ j, cons @ j`, then the security property holds on all valid traces.

The proof works in three steps:
1. **Goal matches constraint**: The single `actionGoal` with concrete `TermVar`s evaluates to `detailedAtIdx dt ante i`, which is directly asserted by the constraint. So `contradicts` gives `constraint → ¬(detailedAtIdx dt ante i)`, which combined with the constraint yields `constraint → False`.
2. **Negation is unsatisfiable**: Since `(¬∃ j, cons @ j) ∧ ante @ i → False`, we get `ante @ i → ∃ j, cons @ j` on `DetailedTrace`.
3. **Lift to `Trace`**: `detailed_implication_implies_traces_implication` (`BuiltIn.lean`) uses the conversion lemmas to lift the result to `∀ tr, Traces tr → Valid tr → atIdx tr ante i → ∃ j, atIdx tr cons j`.

A more general bridge is also available: **`contradicts_implies_constraints_unsat`** (`BackwardSolverGeneric.lean`) shows that `contradicts` implies constraint unsatisfiability for any state where the goals are implied by the constraints.

### 3. Each Search Step is Sound

A backward search step resolves one goal by enumerating all rules that could produce the required fact. Each rule becomes a successor state with new subgoals (the rule's premises). This is captured by **`StepResult`** (`BackwardSolverGeneric.lean:805`):

```lean
structure StepResult (s : BackwardSearchState) where
  successors : List BackwardSearchState
  soundness :
    s.wf →
    (∀ succ ∈ successors, ∀ dt, succ.contradicts dt) →
    ∀ dt, s.contradicts dt
```

The `soundness` field is a proof: if all successor states contradict all traces, then the original state does too.

Completeness of rule enumeration is guaranteed by **`FactSourceEnumeration`** (`BackwardSolverGeneric.lean`), which lists all rules that can produce a given fact pattern and carries a proof that no other rule can.

### 4. Proof Replay Validates the Full Tree

Once the search explores all branches and finds contradictions (via `hasActionContradiction` — detecting that an action fact is required to both exist and not exist), the result is a `ProofReplay` tree recording which goal/source was chosen at each step.

The central theorem is **`replayToProof`** (`BackwardSolverGeneric.lean:2293`):

```lean
theorem replayToProof
    (s : BackwardSearchState)
    (fseLookup : FactPattern → Option (FactSourceEnumeration fp))
    (replay : ProofReplay)
    (hInv : ActionConstraintInvariant s)
    (hSC : s.skolemConsistentAll)
    (hwf : s.wf)
    (hValid : validateReplay s fseLookup hwf replay = true)
    : ∀ dt, s.contradicts dt
```

This theorem says: given a replay tree that validates (`validateReplay = true`, checked by kernel reduction), plus the required invariants (action constraints are semantically implied by the opaque constraints, skolem variables are consistent, state is well-formed), then the initial state contradicts all valid traces — i.e., the security property holds.

The proof proceeds by induction on the replay tree:
- At **`.contradiction`** leaves: `actionContradiction_implies_unsat` shows the constraints are unsatisfiable.
- At **`.step goalIdx cont`** nodes: extracts the `StepResult` from `performStep`, applies `StepResult.soundness`, and recurses.

### 5. Concrete Example

In `BackwardSolver.lean`, the "Running implies Fresh" property for MinimalPSK is fully verified:

1. **Initial state** (`BackwardSolver.lean:1019`): `runningImpliesFreshState I R n i` encodes the negation — assumes `Running(R, I, ⟨⟨I,R⟩, n⟩) @ i` and `¬∃ j, Fresh(n) @ j`, with open goals for `Setup_I` and `Fr(n)`.

2. **Proof replay** (`BackwardSolver.lean:1071`): `runningImpliesFreshReplay1` resolves the goal `Fr(n)` via the `fr` rule (which produces a `Fresh(n)` action), contradicting the `¬∃ Fresh(n)` constraint. (`runningImpliesFreshReplay2` resolves every goal in turn to its unique source rule, ending in the same contradiction.)

3. **Main theorem** (`BackwardSolver.lean:1115`):
   ```lean
   theorem runningImpliesFresh_contradicted (I R n : Term) (i : Nat) :
       ∀ dt, (runningImpliesFreshState I R n i).contradicts dt :=
     replayToProof ... (runningImpliesFresh_replay_valid1 I R n i)
   ```
   `runningImpliesFresh_replay_valid1` discharges `validateReplay ... = true` by `dsimp` and `rfl`, i.e. by kernel computation — the Lean kernel itself checks that the replay is valid.

### Summary Diagram

```
Security Property (all-traces)                              BuiltIn.lean
  "∀ tr, Traces tr → Valid tr →
    Running(...) @ i → ∃ j, Fresh(n) @ j"
        │                                        ▲
        │ encode negation                        │ standard_lemma_soundness
        ▼                                        │ (BackwardSolverGeneric.lean)
Negate into BackwardSearchState                  │
  constraints: Running @ i ∧ ¬∃ j, Fresh(n) @ j │
  goals: [actionGoal Running (concrete i)]       │
        │                                        │
        ▼                                        │
Backward search resolves goals                   │
  Each step: StepResult with soundness proof     │
  "if all successors contradict, parent does too"│
        │                                        │
        ▼                                        │
All branches end in action constraint contradiction
  Fresh(n) must-exist ∧ Fresh(n) must-not-exist  │
        │                                        │
        ▼                                        │
replayToProof assembles the full proof ──────────┘
  validateReplay = true (checked by Lean kernel)
  → ∀ dt, initialState.contradicts dt
```

## Forward Solver

For **reachability** (finding attacks / proving existential properties), `SolverGeneric.lean` provides a forward search with a soundness lemma:

```lean
lemma solveAndCheck_sound (Proto : Protocol) [ProtocolEnumerator Proto]
    (config : SearchConfig) (P : Trace → Prop) [DecidablePred P]
    (h : solveAndCheck Proto config P = true) :
    ∃ tr, Traces tr ∧ Valid tr ∧ P tr
```

If the solver finds a witness, it is a valid trace satisfying the property. Used in `Examples.lean` to prove `reveal_executable` and `finish_executable` via `native_decide`.

## Tamarin DSL

`TamaleanMinimal/TamarinDSL.lean` provides Tamarin-style syntax for specifying lemma goals:

```
tamarinLemma running_implies_fresh :
  All I R n #i.
  Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==>
  Ex #j. Fresh(n) @ #j
```

Supports structured terms (`⟨a, b⟩`, `h(t)`, `senc(m, k)`), action facts, and quantifiers.

## Interactive Backward Search

`BackwardSearchServer.lean` provides a REPL for interactively exploring the backward search tree. Commands: `init`, `choices`, `step <goal> <source>`, `back`, `path`, `dot` (GraphViz), `lean` (proof code generation), `reset`, `quit`.

`server.py` wraps this as a web server with a UI for visualizing and navigating proof trees.
