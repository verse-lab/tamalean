module

public import Tamalean.Spec.Syntax.Term
public import Tamalean.Spec.Syntax.Signature
public import Tamalean.Spec.Syntax.Pattern
public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Formula
public import Tamalean.Spec.Syntax.Attacker
public import Tamalean.Spec.Syntax.Equations
public import Tamalean.Spec.Syntax.Theories.Spine
public import Tamalean.Spec.Syntax.Theories.AC
public import Tamalean.Spec.Syntax.Theories.Xor
public import Tamalean.Spec.Syntax.Theories.DHMonoid
public import Tamalean.Spec.Syntax.Theories.DHGroup
public import Tamalean.Spec.Syntax.Theories.ExpRing
public import Tamalean.Spec.Syntax.Theories.DHRing
public import Tamalean.Spec.Syntax.Theories.DHModule
public import Tamalean.Spec.Syntax.TextbookApply
public import Tamalean.Spec.Syntax.Textbook
public import Tamalean.Spec.Syntax.Model

/-!
# The trusted specification: what the semantics is about

The root of the library `Tamalean.Spec.Syntax`: signatures, terms, facts and actions (each one
type for ground terms and patterns, parametric in the type of variables), patterns and their
instantiation, rules and their validity, trace formulas, equations, the textbook
attacker's rules and a model's data.  It imports nothing outside Lean, so the engine, which is
compiled to native code, imports it and it is compiled with the engine (`lakefile.toml`).  The
files under `Tamalean/Spec/Syntax/Proofs/` hold proofs only and need not be read.

It is empty for now.  The definitions move here from the engine, unchanged and under the same
names; the files they leave import them back, so no other file changes.
-/
