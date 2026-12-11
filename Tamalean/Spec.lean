module

public import Tamalean.Spec.Syntax

/-!
# The trusted specification

The definitions a reader checks by hand to trust a theorem of Tamalean: what a protocol, a
registry, a trace modulo the equations and a lemma's statement are.  Everything else (the
search, the certificates, the checkers, the soundness proofs) is checked by Lean's kernel against
these definitions, and need not be read.

Two libraries, one folder: `Tamalean.Spec.Syntax` (`Tamalean/Spec/Syntax/`, what the semantics is
about, without Mathlib) and this one (the semantics, over Mathlib's multisets and sets).  Neither
imports the engine, the proof library or the theories (the CI workflow checks).

It is empty for now.  The definitions move here from the engine and the proof library, unchanged
and under the same names; the files they leave import them back, so no other file changes.  This
module doc will then say what to read, in which order, and how to print what a lemma states.
-/
