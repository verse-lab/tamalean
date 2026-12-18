module

public import Tamalean.Examples.UserTheory.Model
meta import Tamalean.Examples.UserTheory.Model

/-!
# A theory the model supplies: `with_theories`

`with_theories [T]` puts `T`, a `NormalizedEquationalTheory` instance, among the builtins of the
model, whose file declares `T`'s symbols as free functions.  This file checks, with the
associative and commutative `comb` of `Tamalean/Examples/UserTheory/Model.lean`:

* `restating` on a `KU` lemma of such a model: its statement over the registry, proved by a trace
  that needs `comb`'s commutativity (`comb_ku.spthy`);
* the inline command with the clause, whose carrier has the theory, with the bridge from the
  textbook attacker, also over ground equations;
* the errors: a constant that is no such instance, or not the one Lean finds, two theories, a
  symbol the model does not declare, the theory with an equational builtin.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.WithTheories

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Examples.UserTheory (Comb.Symbols Comb.normalized Comb.theory)

/-! ## `restating` on a `KU` lemma -/

/--
info: tamarin_theory: `registry` is over a theory the model supplies (`with_theories`), for which no redundancy criteria are proved: it is declared without criteria, so `certify` refuses its all-traces lemmas, and `certify_all_traces` proves them over every trace, with the sources of the exposure analysis.
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/comb_ku.spthy" with_theories [Comb.normalized] restating [seen]

example : ∃ φ, CombKU.Lemmas.seen = ModuloTheory.Sat CombKU.registry φ := ⟨_, rfl⟩

/-- The attacker receives `comb(~b, ~a)`, which is `comb(~a, ~b)`. -/
theorem seen : CombKU.Lemmas.seen := by
  certify

/-! ## The inline command -/

/--
info: tamarin_theory: `registry` is over a theory the model supplies (`with_theories`), for which no redundancy criteria are proved: it is declared without criteria, so `certify` refuses its all-traces lemmas, and `certify_all_traces` proves them over every trace, with the sources of the exposure analysis.
-/
#guard_msgs in
tamarin_theory CombInline with_theories [Comb.normalized]
functions: comb/2
rule A: [Fr(~x), Fr(~y)] --> [Out(comb(~x, ~y))]
end

open CombInline in
/-- `comb` is commutative in the model's carrier. -/
example : registry.theory.normTerm (.func .comb [.fresh 0, .fresh 1]) =
    registry.theory.normTerm (.func .comb [.fresh 1, .fresh 0]) := by decide +kernel

/-- The bridge from the textbook attacker: its requirements, from the theory's laws. -/
example : TextbookRequirements CombInline.registry := inferInstance

/-! ## With ground equations

`signing`'s equation is ground: the swap law of the layer with it is
`NormalizedEquationalTheory.destructorNormal_addGround`. -/

/--
info: tamarin_theory: `registry` is over a theory the model supplies (`with_theories`), for which no redundancy criteria are proved: it is declared without criteria, so `certify` refuses its all-traces lemmas, and `certify_all_traces` proves them over every trace, with the sources of the exposure analysis.
-/
#guard_msgs in
tamarin_theory CombSigned with_theories [Comb.normalized]
builtins: signing
functions: comb/2
rule A: [Fr(~x), Fr(~y)] --> [Out(sign(comb(~x, ~y), ~x))]
end

example : TextbookRequirements CombSigned.registry := inferInstance

/-! ## Rejections -/

/--
error: tamarin_theory: `Tamalean.Examples.UserTheory.Comb.theory` is no `Tamalean.Metatheory.Theories.NormalizedEquationalTheory` instance, which `with_theories` names
-/
#guard_msgs in
tamarin_theory CombErrData with_theories [Comb.theory]
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

/-- Not an instance: generated code would reach `Comb.normalized` instead. -/
abbrev notTheInstance : Theories.NormalizedEquationalTheory Comb.Symbols := Comb.normalized

/--
error: tamarin_theory: `Tamalean.Test.Frontend.WithTheories.notTheInstance` is not the instance of `Tamalean.Metatheory.Theories.NormalizedEquationalTheory Tamalean.Examples.UserTheory.Comb.Symbols` that Lean finds: declare it with `instance`, as the one for `Tamalean.Examples.UserTheory.Comb.Symbols`
-/
#guard_msgs in
tamarin_theory CombErrNotInstance with_theories [notTheInstance]
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: a second theory the model supplies: at most one equational theory per model (combining their certificates is future work)
-/
#guard_msgs in
tamarin_theory CombErrTwo with_theories [Comb.normalized, Comb.normalized]
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: `Tamalean.Examples.UserTheory.Comb.normalized` has the symbol `comb`, which the model does not declare (`functions: comb/…`)
-/
#guard_msgs in
tamarin_theory CombErrUndeclared with_theories [Comb.normalized]
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: builtin `xor` cannot be combined with the theory the model supplies, `Tamalean.Examples.UserTheory.Comb.normalized`: at most one equational builtin per theory (combining their certificates is future work)
-/
#guard_msgs in
tamarin_theory CombErrBuiltin with_theories [Comb.normalized]
builtins: xor
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

end Tamalean.Test.Frontend.WithTheories
