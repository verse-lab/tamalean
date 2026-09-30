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

`lakefile.toml` defines seven libraries, all built by `lake build`:

| Library | Contents |
|---------|----------|
| `TamaleanCore/` | The prover. Terms, patterns, rules and registries (`Term.lean`, `Pattern.lean`, `Rule.lean`, `Registry.lean`) and their semantics modulo an equational theory (`Semantics.lean`, `Theory.lean`, `ModuloTheory.lean`); redundancy criteria, the non-redundant traces they keep and the checker over those (`Redundancy.lean`, `RedundancyChecker.lean`); the normalizer specification and the certified AC/rewrite engine (`NormalizationSpec.lean`, `ACNormalize*.lean`, `RTheory.lean`); the attacker rules (`Attacker.lean`); source analysis (`SourceSets.lean`, `DerivedSources.lean`, …); refutation plans, their verified checker, the untrusted search, the reports of its dead ends and the tactics (`Refutation*.lean`, `SearchGoals.lean`); the property DSL (`DSL.lean`) and the `tamarin_theory` / `tamarin_theory_file` frontends (`TamarinFrontend.lean`, `TamarinFile.lean`). Imports nothing outside Lean but ProofWidgets. |
| `TamaleanTheories/` | Certified equational theories for the frontend's builtins: the DH exponent-commutation fragment (`DH`), Tamarin's full DH theory (`DHGroup`, built on its `inv`-free fragment, the DH monoid `DHMonoid`), xor (`Xor`), multiset union (`Multiset`), with the AC-with-unit layer shared by xor and the DH monoid (`ACU`); `MathlibBridge.lean` relates core's collections to Mathlib's. |
| `TamaleanMinimalExample/` | The MinimalPSK protocol (`minimal.spthy`) in the `tamarin_theory` frontend (`MinimalPSK.lean`): its trace lemmas proved by `certify` (`CertifiedProofs.lean`; all its lemmas are collected in `SpthyLemmas.lean`), statements over non-redundant traces and a user-supplied redundancy criterion (`NonRedundantTraces.lean`), hand-written plans (`RefutationPlans.lean`), source refinements, and further demos, among them a DH model over the exponent-commutation fragment (`DhTranslated.lean`, `DhProperties.lean`). |
| `TamaleanDHExample/` | `dh.spthy` (signed Diffie–Hellman) over Tamarin's full DH theory: all seven lemmas (`Lemmas.lean`). |
| `TamaleanXorExample/` | `LAK06.spthy` over Tamarin's xor theory: its four lemmas, settled as Tamarin settles them (`Lemmas.lean`). |
| `TamaleanSpthy/` | `tamarin_theory_file` on `.spthy` files: `minimal.spthy` read as written (`MinimalSpthy.lean`), the reader's fixtures in `spthy/` (`SpthyReader.lean`), and the attacker's deconstruction rules checked against Tamarin's (`DeepDestructors.lean`). |
| `Tamalean/` | Legacy: a minimal model of Tamarin's terms, facts, rules and steps. |

The design of the active stack is summarised in [architecture-summary.md](architecture-summary.md). The legacy `Tamalean/` library is described below.

### `Tamalean/` — Foundational Model

A minimal formalization of Tamarin's term/fact/rule/step model.

| File | Purpose |
|------|---------|
| `Term.lean` | `Term` (Const, Var, Hash), ground-term predicate, instantiation |
| `Fact.lean` | `TamarinFact` (name + term), instantiation over multisets |
| `Steps.lean` | `Rule`, `Step` (single rule application), `Steps` (trace of steps) |
| `BuiltIn.lean` | Intruder rules (Fresh, Coerce, Pub, ISend, IRecv, ...) |
| `Examples.lean` | Small worked proofs of reachability and unreachability |

### Supporting Files

| File | Purpose |
|------|---------|
| `minimal.spthy` | Reference Tamarin specification of MinimalPSK |
| `scripts/guards/` | A regression fingerprint of the built tree (`Fingerprint.lean`) and a script comparing two runs (`compare.py`) |
