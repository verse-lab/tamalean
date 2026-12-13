module

public import Tamalean.Spec.Syntax
public import Tamalean.Spec.EqModE
public import Tamalean.Spec.Traces
public import Tamalean.Spec.Model

/-!
# The trusted specification

The definitions a reader checks by hand to trust a theorem of Tamalean: what a protocol, the
textbook attacker, a trace modulo the equations and a lemma's statement are.  Everything else (the
search, the split attacker and its registries, the certificates, the checkers, the soundness
proofs) is checked by Lean's kernel against these definitions, and need not be read.  So are the
files under `Tamalean/Spec/Proofs/` and `Tamalean/Spec/Syntax/Proofs/`: they hold proofs only.

A lemma will be stated over a model, as `model.Holds φ` or `model.Sat ψ`.  The model is here:
its data in `Tamalean/Spec/Syntax/Model.lean`, its traces and statements in
`Tamalean/Spec/Model.lean`.

**Ground terms and patterns.**  A term, a fact and an action are each one inductive type,
parametric in the type `V` of their variables: `GTerm TSig V`, `GFact Sig V` and `GAction Sig V`
(`Tamalean/Spec/Syntax/Term.lean`, `Tamalean/Spec/Syntax/Signature.lean`).  Without the argument
`V` is `Empty`: `GTerm TSig`, `GFact Sig` and `GAction Sig` have no variables, and a trace is made
of them, so that no trace contains a variable, by its type alone.  Rules and formulas are written
with patterns, whose variables are metavariables (`V` is `TermMetaId`): `GTermPattern`,
`GFactPattern` and `GActionPattern` (`Tamalean/Spec/Syntax/Pattern.lean`).  One function replaces
the variables (`eval`): at a valuation it gives a pattern's ground value, at patterns a
substitution (`subst`).

Two libraries, one folder: `Tamalean.Spec.Syntax` (`Tamalean/Spec/Syntax/`, what the semantics is
about, without Mathlib) and this one (the semantics, over Mathlib's multisets and sets).  Neither
imports the engine, the proof library or the theories (the CI workflow checks).

The definitions move here from the engine and the proof library, unchanged and under the same
names; the files they leave import them back, so no other file changes.  This module doc will then
say what to read, in which order, and how to print what a lemma states.
-/
