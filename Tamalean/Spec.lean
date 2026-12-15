module

public import Tamalean.Spec.Model
public import Tamalean.Spec.Traces
public import Tamalean.Spec.Statements

/-!
# The trusted specification

The definitions a reader checks by hand to trust a theorem of Tamalean: what a protocol, the
textbook attacker, a trace modulo the equations and a lemma's statement are.  Everything else (the
search, the split attacker and its registries, the certificates, the checkers, the soundness
proofs) is checked by Lean's kernel against these definitions, and need not be read.  So are the
files under `Tamalean/Spec/Model/Proofs/`: they hold proofs only.

A lemma will be stated over a model, as `model.Holds φ` or `model.Sat ψ`.  The model is here:
its data in `Tamalean/Spec/Model.lean`, its traces and statements in
`Tamalean/Spec/Statements.lean`.

Two libraries, one folder: `Tamalean.Spec.Model` (`Tamalean/Spec/Model/`, what the semantics is
about, without Mathlib) and this one (the semantics, over Mathlib's multisets and sets).  Neither
imports the engine, the proof library or the theories (the CI workflow checks).  The folder
`Tamalean/Spec/Model/` adds no namespace: its names are below `Tamalean.Spec`, like the rest of the
specification's.
-/
