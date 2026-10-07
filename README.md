# Tamalean

A Lean 4 formalization of Tamarin-style protocol verification with **certified backward search**.
The backward search emits a refutation plan that the Lean kernel checks: when every branch of the plan closes, the kernel has verified that the security property holds for all valid protocol traces.
A model can declare redundancy criteria, classes of attacker derivations the proof search may rule out because an equivalent derivation always remains. They never affect what a lemma stated over every trace means; a statement written by hand over the model's non-redundant traces refers to the criteria it declares ([Current limitations](LIMITATIONS.md), §8).
The search tactic `certify` works over the non-redundant traces: it takes a lemma stated over every trace there through a bridge theorem, and refuses one the bridge does not apply to, such as a lemma that mentions the attacker's knowledge action `KU`. Such a lemma is stated over non-redundant traces, which is Tamarin's reading of it, or proved over every trace by `certify_all_traces`.

See [Current limitations](LIMITATIONS.md) for the active stack (`Tamalean.Engine`, `Tamalean.Core`)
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

Built on Lean 4 (v4.34.1) and Mathlib. `Tamalean.Engine`, the library of everything that runs,
depends on nothing outside Lean but ProofWidgets; the proof library `Tamalean.Core` and the
other libraries use Mathlib.

## Building

```bash
lake build    # the libraries
lake test     # the tests
```

`lake build` builds the libraries and `lake test` the test library `Tamalean.Test`, as in Mathlib
and Batteries: a test passes when its module compiles, its `#guard_msgs` included.  The CI
workflow runs both.

`Tamalean.Engine`, the library of everything the plan search, the checker and the tactics
run, is compiled to native code (`precompileModules`), so the plan search that `certify`
runs is native wherever the library is loaded: `lake build`, `lake lean` and the editor.
Plain `lake env lean` does not load it and interprets the search instead.

## Codebase Map

Everything is under one folder, `Tamalean/`, and one name is a library's name, its root
module and its namespace, and, as a path, its folder: the library `Tamalean.Core` is the
folder `Tamalean/Core/`, with the root module `Tamalean/Core.lean`, and its declarations are
in namespace `Tamalean.Core`. The one exception is the engine, whose declarations are in
`Tamalean.Core` too: the engine and the proof library are one namespace, split into two
libraries by what runs.

```
Tamalean/
├── Engine/        the engine, compiled to native code
├── Core/          the proof library
├── Theories/      the certified equational theories
├── Examples/
│   ├── Minimal/   MinimalPSK
│   ├── DH/        dh.spthy
│   └── Xor/       LAK06.spthy
└── Test/          the tests
```

`lakefile.toml` defines seven libraries, one per folder: `lake build` builds all but the test
library `Tamalean.Test`, which `lake test` builds, and `lake build Tamalean.Core` builds one of
them.

| Folder | Contents |
|--------|----------|
| `Tamalean/Engine/` | Everything the plan search, the checker and the tactics run, compiled to native code and built on Lean alone (and ProofWidgets, for the visualizer's panel): the syntax of protocols and formulas, the normalizers' code and the carrier and registry types, the checker's and the source analyses' computations, the plan search, the tactics and the Tamarin frontend. It never imports `Tamalean.Core`: the CI workflow checks that it imports nothing outside Lean, ProofWidgets and itself. |
| `Tamalean/Core/` | What a theorem means and why the engine is right: the semantics modulo an equational theory and over normalized and non-redundant traces, the bridges between them, the normalizer certificates, and the soundness of the checker and of every source analysis, with the few data definitions that take a proof (the carrier constructors, some source bundles), which a model runs once. It imports the engine, so `import Tamalean.Core` loads both, and Mathlib: trace states are Mathlib's `Multiset`, `Finset` and `Set`, and the proofs use Mathlib's lemmas and tactics. It is not compiled to native code, so nothing compiles Mathlib to native code either. |
| `Tamalean/Theories/` | Certified equational theories for the frontend's builtins, one per builtin (see below). |
| `Tamalean/Examples/Minimal/` | The MinimalPSK protocol (`minimal.spthy`) in the `tamarin_theory` frontend (`MinimalPSK.lean`): its trace lemmas proved by `certify` over the sources the frontend derives from its registry, and three lemmas on `KU` proved over every trace by `certify_all_traces` (`CertifiedProofs.lean`; all its lemmas are collected in `SpthyLemmas.lean`, with the exists-trace lemma `executable`, which `certify` proves by a trace it builds), the statements of nonce secrecy (`Properties.lean`), its happy path written out (`ExampleTraces.lean`), and a tutorial of the tactics: automatic and guided proofs, `visualize` and `steps?` (`TacticShowcase.lean`). |
| `Tamalean/Examples/DH/` | `dh.spthy` (signed Diffie–Hellman) over Tamarin's full DH theory: all seven lemmas (`Lemmas.lean`). |
| `Tamalean/Examples/Xor/` | `LAK06.spthy` over Tamarin's xor theory: its four lemmas, settled as Tamarin settles them (`Lemmas.lean`). |
| `Tamalean/Test/` | The tests: everything that pins Tamalean's behaviour down and that nothing else imports, one folder per thing tested (see below). `lake test` builds them; `lake build` does not. |

The design of the active stack is summarised in [architecture-summary.md](architecture-summary.md).

### `Tamalean/Engine/` and `Tamalean/Core/`, one folder per layer

A lemma is stated over every trace of the protocol, with terms taken modulo the equational theory E. That is layer 1. Proofs run on two lower layers: layer 2 is the traces over normal forms, and layer 3 is the non-redundant traces among them. A bridge theorem joins each lower layer to the one above it (the one from layer 3 under a side condition on the formula: no `KU` action, every time point guarded by an action, closed), so a proof on a lower layer proves the statement above. `certify` and the tactics that work by hand search and check on layer 3 only; `certify_all_traces` proves a lemma on layers 1 and 2 without the bridge from layer 3, and a lemma can be stated on layer 3 directly.

Both libraries use the same folders, listed here in import order: a module imports only modules of its own folder and of the folders above it in this table, in either library, and an engine module imports only engine modules.

A module whose definitions the plan search, the checker or the tactics run is in `Tamalean/Engine/`, with the few theorems its definitions need. Its other theorems are in a companion module of the same folder of `Tamalean/Core/`, `<Module>Sound.lean` (`Tamalean/Engine/Proof/Checker/RefutationChecker.lean` and `Tamalean/Core/Proof/Checker/RefutationCheckerSound.lean`). A module the search runs nothing of (the semantics, the bridges, most certificates) is in `Tamalean/Core/` alone. The tables name a module by its base name, which is unique across both libraries, and such a pair by its engine module.

| Folder | Contents |
|---|---|
| `Syntax/` | The syntax, with no semantics: terms (`Term`), signatures (`Signature`), patterns (`Pattern`), protocol rules (`Rule`), destructor rewrite rules (`Rewrite`), the attacker's rules (`Attacker`) and trace formulas (`Formula`). |
| `ModuloE/` | Layer 1, what a lemma means. `Equations` defines equality modulo a list of equations E. `QuotientSemantics` defines traces whose terms are E-classes, and `HoldsE`/`SatE` over them. |
| `Theory/` | Normalizers and their certificates.<br>• `NormalizationSpec`: what a normalizer must satisfy to decide equality modulo E.<br>• `Theory`: `GTheory`, the interface the semantics uses.<br>• The certified AC engine (`ACNormalize*`, `Spine*`, `SortedInsert`, …).<br>• Rewriting modulo AC (`RTheory*`).<br>• Destructor and ground-equation layers (`Destructor*`, `GroundLayer`).<br>• What a normalizer can bring to the root (`LayerAtoms`, `RootHeads`).<br>• `UnionNormalForm`: the normal form of a union, an associative-commutative symbol without a further equation (its elements are those of its parts' normal forms; no other constructor's application normalizes to one), which a layer of destructor equations and a layer of ground equations keep.<br>• Clash tests (`Clash*`). |
| `Normalized/` | Layer 2.<br>• `Registry`: registries, which are rules plus a normalizer, and the check that every rule of a registry is constructor-only (`constructorOnlyB`), which rule validity asks of protocol rules alone and the destructor-freeness of traces rests on; a registry records it in a flag with its proof (`constructorOnly`, `constructorOnly_sound`), which a generated model sets once and the checker's gates read.<br>• `Semantics`: steps and traces over normal forms.<br>• `TraceFormula`: formula evaluation, with `Holds`/`Sat`.<br>• `ConstraintLanguage`: the constraints of a plan's contexts, what they mean on a trace, and when a trace realizes a context (`CtxRealized`).<br>• Lemmas about every trace (freshness, origination, linearity, destructor-freeness, well-formedness, the fact positions that always hold a fresh name (`FreshPositions`), …), and `TraceReplay`, which checks a concrete trace by evaluation.<br>• `TraceEval`: an evaluator of formulas on the labels of a concrete trace, which decides guarded quantifiers from the trace's actions.<br>• `Witness`: witness traces, lists of rule instances, and the check, by evaluation, that one is a valid trace satisfying a formula (`sat_of_check`).<br>• `UnionDeconstruction`: the steps of the attacker's union deconstruction, which are every instance of Tamarin's `d_union` modulo the equations.<br>• The bridge to layer 1: `QuotientTransfer`, and the `ModuloTheory` class, which links a registry to its E. |
| `NonRedundant/` | Layer 3.<br>• `Redundancy`: redundancy criteria, the non-redundant traces they keep, `HoldsNonRedundant`/`SatNonRedundant` over them, and the bridge to layer 2, for all criteria.<br>• `GuardedInvariance`: the bridge's side condition (`bridgeableB`), and Tamarin's Lemma 19, on which the bridge rests: a formula that meets it reads a trace only through its labels without `KU` actions (`kuFreeLabels`).<br>• `TraceSurgery`: the lemmas redundancy eliminations are proved with (rewriting, removing, inserting and replacing steps, the labels an elimination keeps, and what each kind of pass keeps of a criterion).<br>• `Merges`: the merges, Tamarin's normal-form conditions N5↑ and N5↓ (no step derives a `KU` or a `KD` fact an earlier step concluded), their redundancy elimination, which drops the repeated derivations, and what they give the checker: on a non-redundant trace two steps logging one `KU`, or concluding one `KD`, are one step.<br>• `DeconstructionFirst`: deconstruction before construction, Tamarin's normal-form condition N6 (no step concludes `KD t` after a step concluding `KU t`, and a `KU t` after a `KD t` is a `coerce` unless `t` is transparent), its redundancy elimination (deconstruction after construction dropped, with the destructions that read it rebased onto the deconstruction rule further down their equation; construction after deconstruction turned into `coerce`), the requirements on a registry (`DeconstructionFirst.Requirements`, with the walk down every equation), and what it gives the checker: on a non-redundant trace a step concluding `KD u` comes before a step logging `KU u`, which is a `coerce` unless `u` is transparent. |
| `Proof/` | The proof machinery: plans, their verified checkers, and the lemmas the checkers rest on. Its sub-folders are listed below. |
| `Search/` | Untrusted code, whose output the kernel checks.<br>• `RefutationSearch`: the plan search, which identifies two steps that take one fresh name before any other move, and equates their rule instances, as Tamarin's simplifier does; where it has no other move, it takes the moves a leaf still needs to be a trace (an equation on its substituted sides, an action observed at a step that is none of its instance's, a negated ordering left open, an occurrence of a fact that no step supplies).<br>• `SearchGoals`: its goal table and dead-end reports.<br>• `RefutationGraph`: the constraint graph that the reports and the visualizer draw.<br>• `MatchModulo`: matching a guard modulo the theory.<br>• `PlanEncoding`: how a plan the compiled search found reaches the tactics.<br>• `SolvedForm`: attack extraction. A trace built from an open leaf of a failed search (`SolvedForm.build`: the rule instances and source cases recovered from the leaf's path, fresh names for the variables the leaf leaves open, the recorded derivations assembled so that each message is derived once), which is an attack only once the witness check has passed; the built-in redundancy criteria decided on a witness (`Witness.nonRedundantB`, sound by `Builtin.nonRedundant_of_nonRedundantB`); and what `certify` asks the search (`certifyData`).<br>• `WitnessDiagnosis`: why a witness fails the check, for the messages of `witness` and of attack extraction. |
| `Tactics/` | • `RefutationTactic`: entering a goal over non-redundant traces, through the bridges, or refusing it where they do not apply, and `check`/`check_open`.<br>• `RefutationInteractive`: `certify` and the step tactics, which work over non-redundant traces, and `certify_all_traces`, which proves a lemma over every trace and only proves. When its search fails, `certify` reports an attack it built from an open leaf and the kernel checked, and it proves an exists-trace lemma or the negation of a lemma by such a trace, over every trace or over non-redundant traces.<br>• `WitnessTactic`: `witness`, which proves an exists-trace lemma or an attack by a witness trace written out by hand.<br>• `RefutationVisualize`: the infoview visualizer. |
| `Frontend/` | • `DSL`: the property DSL.<br>• `TamarinFrontend`: `tamarin_theory`, which also registers the model's default sources: for a model without an equational builtin the derived ones, with their two certificates (`CertifiedSources`, `ExactSources`); for a model over multiset union those of the exposure analysis, whose table it computes and emits as data, with their covering certificate (`CertifiedSources`).<br>• `TamarinFile`: `tamarin_theory_file` and its `.spthy` reader. |

Three files sit outside the folders: the library roots `Tamalean/Engine.lean` and `Tamalean/Core.lean` (which also registers the display-only tactics `steps?` and `visualize` with Mathlib's unused-tactic linter), and `Tamalean/Core/EngineNames.lean`, which checks the names by which the tactics and the frontend refer to the soundness theorems, the semantics and the certificates they build proofs with.

The sub-folders of `Proof/`, also in import order:

| Sub-folder | Contents |
|---|---|
| `Matching/` | • Matching rule patterns against queries and recovering valuations (`Match*`, `Determinacy`, `Unify`, `ValuationsBridge`).<br>• `CertCheck`: the gates that say when syntactic matching is complete.<br>• `ReplayCert`: source enumeration by rule index, with certificates. |
| `Constraints/` | The ceilings of a context, from which reductions take fresh slots and metas (`Constraint`), and the closers that refute a branch: contradictory equations, terms that cannot have the required shape, equations that distinct fresh names cannot satisfy, actions before a time the property rules out, and a cycle among the orderings of time points or a negated equality of two that the context identifies (`ClashCloser`, `OpenEquality`, `SortedClash`, `AtomDistinct`, `TimeGuard`, `SlotClasses`), and the occurs check on its equations (`OccursCheck`); `AtomPartition` splits an equation over nonces on the ways to identify them. |
| `Sources/` | Where a fact can come from.<br>• `SourceSets`: the sources that cover every producer of a fact, and the refinements of them, as data with separate certificates: over every trace (`Sources.Sound`, `SourceRefinement.Sound`, the class `CertifiedSources`), which every tactic takes, or over the traces a model's redundancy criteria keep (`…SoundOn`, the class `CertifiedSourcesOn`), which `certify` and the tactics that work by hand take and `certify_all_traces` refuses. A model registers the first as its `DefaultSources` and the second as its `DefaultSourcesUnderCriteria`.<br>• `RawSources`: an untrusted check, from the registry alone, of whether the attacker's deduction sources ground.<br>• The refinements: derived, atomic, constructor and theory sources, anchoring and key tracking (`*Sources`, `Anchoring`, `KeyedExtraction`, …).<br>• `TheoryExtraction`: the cases of a name extracted from the outputs of the step that generated it, through a symbol of the equational theory too, with their derivations; they go in front of a covering source's cases (`SourceRefinement.withCases`).<br>• `RegistrySources`: a model's default sources, derived from its registry, which the frontend registers. |
| `Invariants/` | Facts proved by induction over the trace.<br>• Attacker knowledge (`Knowledge*`, `KuLog`).<br>• Where a fresh name can reach the attacker (`FreshOrigin`, `KeyedOrigin`, `ExposureCover`, `TheoryExposure`, `ACLayerAtoms`); the exposure analysis follows a name through every rule, through a union by the converse of the carrier's exposure law there (`Exposure.UnionExposure`, proved for a union of the carrier in `ACLayerAtoms`).<br>• Forward invariants checked once per model (`InvariantCover`). |
| `Uniqueness/` | Uniqueness of linear facts along a chain (`Lineage*`), and the collision of two actions that consume the top of such a chain (`LinearCollision`). |
| `Checker/` | • Refutation plans (`Refutation`).<br>• Reusing proved lemmas (`Instantiate`, `LemmaReuse`).<br>• The verified plan checkers and their soundness, over every trace (`RefutationChecker`, which `certify_all_traces` uses) and over non-redundant traces (`RedundancyChecker`, which every other tactic uses, with the evidence of the reductions sound only there, `ReductionEvidence`, its certificate `ReductionEvidenceSound`, the data the checker reads from the criteria, `CriteriaData`, eager splitting of pairs and of unions, the merges of two slots that log one `KU` or conclude one `KD`, and the ordering of a deconstruction before a construction of one term, each on terms read after the context's definitions where the context records them under different patterns).<br>• `RedundancyPatterns`: forbidden patterns, the contexts no non-redundant trace realizes, which the checker over non-redundant traces closes, for criteria on single steps, on facts and on ordered pairs of steps, and for a step or a fact read after the context's definitions.<br>• `RedundancyPairing`: the pairing criterion, Tamarin's normal-form condition N2, for transparent constructors such as `pair` (no `coerce` of a transparent application), its redundancy elimination, the forbidden pattern `illegalCoerce` (a `coerce` of a pair, also of a variable the context's equations make one), and what the evidence for eager splitting is proved from (`SplitFacts`: a normalizer that brings no argument-wise head to the root).<br>• `RedundancyNormal`: the normal-construction criterion of a theory whose constructions can cancel to a pair (Diffie-Hellman, xor: no construction at a symbol of the theory concludes a pair or another layer atom of its premises), its redundancy elimination (the theory's deconstruction rules replay the constructions back to a coerced term, then `coerce`; or the step is dropped when the layer atom is known by construction), and the requirements on a registry (`NormalConstruction.Requirements`, with the theory's layer-atom law), and the evidence for eager splitting it gives (`transparentSplit_normal`).<br>• `RedundancyFresh`: the fresh-names criterion, Tamarin's forbidden-`KD` condition (no step concludes `KD` of a term without a fresh name), its redundancy elimination (the construction of such a coerced term from public names, and the removal of the steps that read or conclude such a `KD`), the requirements on a registry (`FreshNames.Requirements`), and the forbidden pattern `kdFresh` (`KD` of a term no instance of which has a fresh name: one without fresh names over public variables only).<br>• `RedundancyBuiltin`: the built-in criteria every model declares (`Builtin.criteria`: normal construction for a model over Diffie-Hellman or xor, then pairing, then fresh names for a model that passes their requirements, then the merges, then deconstruction before construction for a model that passes its requirements), and the checker's evidence for them (`Builtin.evidence`, `Builtin.mergeEvidence`, with their certificates `Builtin.evidence_sound`, `Builtin.mergeEvidence_sound`).<br>• `RedundancyUnion`: union elements, the criterion of a union symbol such as multiset union, Tamarin's condition on the `KU` of a union (`ElementsFirst`: a step that logs `KU` of a union comes after steps that log the `KU` of each of its elements), its redundancy elimination (the `coerce` of a union is preceded by the derivation of its elements' `KU`, and the merges run again), the requirements on a registry (`UnionElements.Requirements`, with the carrier's law for the union), the criteria of a model over a union (`Builtin.unionCriteria`: pairing, the merges, union elements), and the checker's evidence for them (`Builtin.unionEvidence`, with its certificate `Builtin.unionEvidence_sound`): eager splitting of a union into its elements. |
| `Derivations/` | The derivations that source cases record, which read the criteria data and the built-in criteria of `Checker/`.<br>• `Derivation`: the derivation a source case records, run on an instance: the attacker's steps from the case's facts to the queried fact, as witness steps; an extraction path may cross a symbol of the equational theory by a step of the theory's deconstruction rule (the shapes modulo the equations, which the certificates exclude). Its companion `DerivationSound` proves that the steps run: what a derivation run is (`Derivation.Run`: each step fires, derives one attacker fact the knowledge lacked, and meets pairing and fresh names), the theorem for each shape of derivation (`DerivationShape.run_sound`), the certificate of a case (`FactSourceCase.DerivationSound`), and the certificate of a list of sources whose every case records a derivation (`SourceRefinement.Exact`, the class `ExactSources`).<br>• `RegistrySourcesExact`: the derived default sources are exact. |

### `Tamalean/Theories/`, certified equational theories

Each builtin has its own theory:

| Folder | Theory |
|---|---|
| `DHGroup/` | Tamarin's full Diffie–Hellman theory (`builtins: diffie-hellman`): Lankford's 13 rules modulo AC of `*`. |
| `DHMonoid/` | Its `inv`-free fragment, on which `DHGroup` is built. |
| `Xor/` | xor (`builtins: xor`). |
| `Multiset/` | Multiset union (`builtins: multiset`): the AC carrier of one symbol (`Theory.lean`), the attacker's rules for the union, with the proof that its one deconstruction rule takes every non-empty proper sub-multiset out of a union, as Tamarin's `d_union` does modulo AC (`Attacker.lean`), what the builtin's redundancy criterion, union elements, reads of the theory's normal forms: the union symbol is a union of its carrier (`NormalForm.lean`), and the two laws of the carrier by which the exposure analysis gives a multiset model its default sources (`Exposure.lean`). |

The other three folders have the same core files:
- `Normalize`: the normalizer;
- `NormalizeSpec`: its certificate for the theory's equations;
- `Theory`: the carrier the frontend installs.

The other files prove the laws and source refinements that the proof machinery needs for the theory (`Sources`, `Exposure`, `Atoms`, `FreshSubterm`, `Composable`, …).

Next to the folders and their umbrella modules (`DHGroup.lean`, …), `ACU.lean` sits at the top of
the library: the AC-with-unit layer used by xor and the DH monoid.

### `Tamalean/Test/`, the tests

| Folder | Tests of |
|---|---|
| `Frontend/` | The `tamarin_theory` frontend: one model per equational builtin (`Builtins`), ground equations (`GroundEquations`), signatures and their rejections (`Signature`), and what it generates for MinimalPSK, `dh.spthy` and `LAK06.spthy` (`MinimalPSKSmoke`; `DHModel`, with the equations the DH statements are modulo; `XorModel`, with what the property DSL makes of two LAK06 lemmas). |
| `Spthy/` | `tamarin_theory_file` on `.spthy` files: `minimal.spthy` read as written, its all-traces lemmas proved by bare `certify` over the sources the frontend derives from the registry and its exists-trace lemma by a trace `certify` builds (`MinimalSpthy`), the reader's fixtures in `spthy/` (`SpthyReader`), and the attacker's deconstruction rules checked against Tamarin's (`DeepDestructors`). |
| `Semantics/` | Patterns and the `fr` step (`Patterns`, `FrStep`), the built-in `Fresh` label (`FreshLabel`, `FreshLabelDH`), normalization at every semantic boundary (`DHNormalization`), the invariance behind the bridge to non-redundant traces on concrete traces (`GuardedInvariance`), witness traces and the tests of their check (`WitnessChecks`), the lineage induction (`Lineage`), and why destructor-freeness needs a law about the normalizer (`CollapseCounterexample`). |
| `Theories/` | Sanity checks and tripwires of the carriers and theories (`AlienHeadSanity`: a core law for every composable builtin; `DestructorConservative`, `RTheoryFresh`, `NormalizationSpec`, `XorTheory`, `DHGroupFreshSubterm`), the ground layer of `dh.spthy` (`DHGroundLayer`), its two roles' keys, raw and modulo DH (`DHGroupKeys`), and what matching modulo the theory gives up (`DHObstacles`). |
| `Checker/` | The plan-taking tactics on small plans: `check`, `check_open`, `check_open_partial` and the step tactics (`CheckVsCheckOpen`); the checker's propositional reductions and its resolution of source refinements over MinimalPSK's registry (`MinimalPSKChecks`); the closers on small signatures and on MinimalPSK's theory (`ClashCloser`, `OpenEquality`, `TimeGuard`, `SlotClasses`, `OccursCheck`), the checker's computations and tripwires (`RefutationChecker`), the reductions for a leaf that is not yet a trace, each where the checker accepts it and where it must refuse (`LeafReductions`: the producer of a fact at a slot, two instances of one rule at one step, the split of a negated ordering, an equation on its substituted sides), and why two of its closers are gated (`ClosureRegression`). |
| `Sources/` | MinimalPSK's derived sources and the registry checks they rest on, computed (`MinimalPSKDerived`), the derivations their cases record, run on instances and replayed (`Derivations`), the derivations through xor run on instances, the cases extracted from the outputs of a name's own step, and the two xor models' sources that have them (`DerivationsXor`), and the derivation certificates (`DerivationCertificates`): the derived sources' `ExactSources` instances, a list without one, the certificate at instances of MinimalPSK's cases, and three derivations in turn as one run. A source certified only under a model's redundancy criteria (`SourcesUnderCriteria`): its certificate, the trace on which it fails over every trace, the lemma `certify` proves with it and not without, and `certify_all_traces` refusing it. The default sources of a model over multiset union (`MultisetSources`): the exposure analysis's, with two secrecy lemmas that `certify` proves and one that it does not, against Tamarin's verdicts. |
| `Search/` | The failure reports of `certify`, `certify_all_traces` and the step tactics (`DeadEnds`, `DeadEndsXor`), the plan search's leaf test and, on small contexts, its collisions of fresh values (`RefutationSearch`), and attack extraction (`AttackExtraction`): the attacks `certify` prints, the negations of lemmas and the exists-trace lemmas it proves, over every trace and over non-redundant traces, what it says when no non-redundant trace exists, the leaves in which two steps take one fresh name, which the search identifies (nonce secrecy without its escape, `executable`), and the instances of one step, which the construction makes agree; and the moves for a leaf that is not yet a trace (`LeafMoves`): on small models, a lemma whose search needs each, and the one that does not converge. |
| `Tactics/` | The step tactics against `check`, and `certify` on consequents of every shape (`InteractiveRefutation`), `certify_all_traces` on a lemma that mentions `KU` and on the goals it refuses (`CertifyAllTraces`), the native-check mode (`NativeCheck`), and which parser wins a keyword that Mathlib, Aesop or Batteries also define (`Priority/`). |
| `Reuse/` | `certify … with lemmas` and the reuse steps, over MinimalPSK, DH and xor (`Lemmas`, `Checker`, `LemmasDH`, `CheckerDH`, `LemmasXor`). |
| `DSL/` | Equality in the property DSL (`Equalities`). |
| `Redundancy/` | Non-redundant traces: how the tactics enter a goal over them and what they say where the bridge does not apply, and a user-supplied criterion (`NonRedundantTraces`), a criterion whose elimination changes traces (`NoIEquality`), the built-in criteria end to end, each with a lemma on `KU` proved in Tamarin's reading (`Pairing`, `NormalConstruction`, `FreshNames`, `Merges`, `DeconstructionFirst`, and `UnionElements` for a model over multiset union, with Tamarin's verdicts on the `KU` of a union), and the criteria decided on a witness (`NonRedundantWitness`). |
| `Attacker/` | Tamarin's attack on a pair under xor, which needs the attacker's `d_xor` rule and which `certify` finds (`XorGap`), and its attack on an element of a multiset union, which needs the attacker's `d_union` rule, with the attacker rules of a multiset model pinned against Tamarin's, rule for rule, and `certify`'s report on the false lemma (`UnionGap`); without that rule the lemma Tamarin falsifies is a theorem, proved by hand (`UnionGapBefore`). |

### Supporting Files

| File | Purpose |
|------|---------|
| `minimal.spthy` | Reference Tamarin specification of MinimalPSK |
| `scripts/guards/` | A regression fingerprint of the built tree, the tests included (`Fingerprint.lean`) and a script comparing two runs (`compare.py`) |
| `scripts/restructure/` | The generator of the move into layer folders, of the move under `Tamalean/` and of the move of the tests into `Tamalean/Test/` (`move.py`), with its tables of old and new module names (`module-map.tsv`, `engine-map.tsv`), of old and new library names (`root-map.tsv`) and of the tests' old and new names (`test-map.tsv`) |
