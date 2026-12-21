module

public import Tamalean.Examples.UserTheory.Model
public import Tamalean.Test.Theories.PerSymbolNonCancelling
meta import Tamalean.Examples.UserTheory.Model
meta import Tamalean.Test.Theories.PerSymbolNonCancelling

/-!
# A theory the model supplies: `with_theories`

`with_theories [T]` puts the theory `T` among the model's theories; the frontend finds its engine
implementation and normalizer by instance.  This file checks, with the associative and commutative
`comb` of `Tamalean/Examples/UserTheory/Model.lean`:

* `restating` on a `KU` lemma of such a model: its statement over the registry, proved by a trace
  that needs `comb`'s commutativity (`comb_ku.spthy`);
* the inline command with the clause, whose carrier has the theory, with the bridge from the
  textbook attacker, also over ground equations;
* the built-in criteria, which the comb's models get, since it cancels at most to an argument
  (`Comb.nonCancelling`), also over ground equations;
* a model that does not declare `comb` itself, and the theory named twice;
* the errors: a constant that is no theory, a theory without an engine implementation, two
  theories or the theory with xor where its normalizer is no table, the theory with
  Diffie–Hellman or multiset.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.WithTheories

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Examples.UserTheory (Comb.normalized Comb.theory)

/-! ## `restating` on a `KU` lemma -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/comb_ku.spthy" with_theories [Comb.theory] restating [seen]

example : ∃ φ, CombKU.Lemmas.seen = ModuloTheory.Sat CombKU.registry φ := ⟨_, rfl⟩

/-- The comb cancels at most to an argument (`Comb.nonCancelling`), so the model gets the built-in
criteria. -/
example : HasRedundancyCriteria CombKU.registry := inferInstance

/-- The attacker receives `comb(~b, ~a)`, which is `comb(~a, ~b)`. -/
theorem seen : CombKU.Lemmas.seen := by
  certify

/-! ## The inline command -/

#guard_msgs in
tamarin_theory CombInline with_theories [Comb.theory]
functions: comb/2
rule A: [Fr(~x), Fr(~y)] --> [Out(comb(~x, ~y))]
end

open CombInline in
/-- `comb` is commutative in the model's carrier. -/
example : registry.theory.normTerm (.func Fun.comb [.fresh 0, .fresh 1]) =
    registry.theory.normTerm (.func Fun.comb [.fresh 1, .fresh 0]) := by decide +kernel

/-- The bridge from the textbook attacker: its requirements, from the theory's laws. -/
example : TextbookRequirements CombInline.registry := inferInstance

/-! ## With ground equations

`signing`'s equation is ground: the swap law of the layer with it is
`NormalizedEquationalTheory.destructorNormal_addGround`. -/

#guard_msgs in
tamarin_theory CombSigned with_theories [Comb.theory]
builtins: signing
functions: comb/2
rule A: [Fr(~x), Fr(~y)] --> [Out(sign(comb(~x, ~y), ~x))]
end

example : TextbookRequirements CombSigned.registry := inferInstance

example : HasRedundancyCriteria CombSigned.registry := inferInstance

/-! ## The theory's own declarations

The theory declares `comb`, so the model need not; a theory named twice is one theory. -/

#guard_msgs in
tamarin_theory CombUndeclared with_theories [Comb.theory, Comb.theory]
rule A: [Fr(~x), Fr(~y)] --> [Out(comb(~x, ~y))]
end

example : CombUndeclared.theories.length = 2 := rfl

/-! ## Rejections -/

/--
error: tamarin_theory: `Tamalean.Examples.UserTheory.Comb.normalized` is not a theory: `with_theories` takes constants of type `Tamalean.Spec.Theory`
-/
#guard_msgs in
tamarin_theory CombErrData with_theories [Comb.normalized]
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

/-- `Comb.theory` under another name, which no instance links to an implementation. -/
def combCopy : Theory := Comb.theory

/--
error: tamarin_theory: `Tamalean.Test.Frontend.WithTheories.combCopy` has no engine implementation: declare an instance of `Tamalean.Engine.TheoryImpl Tamalean.Test.Frontend.WithTheories.combCopy S`, as the builtins have (`Tamalean/Engine/Theory/Builtins.lean`)
-/
#guard_msgs in
tamarin_theory CombErrNoImpl with_theories [combCopy]
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: the theories the model supplies unite as one table (`Tamalean.Metatheory.Theories.PerSymbolTheory.Union`), so each normalizer must be a table, a `Tamalean.Metatheory.Theories.PerSymbolTheory` instance, which `Tamalean.Examples.UserTheory.Comb.theory`'s is not
-/
#guard_msgs in
tamarin_theory CombErrTwo
  with_theories [Comb.theory, Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.theory]
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: the theory the model supplies and `builtins: xor` unite as one table (`Tamalean.Metatheory.Theories.PerSymbolTheory.Union`), so each normalizer must be a table, a `Tamalean.Metatheory.Theories.PerSymbolTheory` instance, which `Tamalean.Examples.UserTheory.Comb.theory`'s is not
-/
#guard_msgs in
tamarin_theory CombErrBuiltin with_theories [Comb.theory]
builtins: xor
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: builtin `diffie-hellman` cannot be combined with the theory `Tamalean.Examples.UserTheory.Comb.theory`: the frontend unites theories as one table of primitives (`Tamalean.Metatheory.Theories.PerSymbolTheory.Union`), and `diffie-hellman`'s table normalizes `exp` by a function, which is none
-/
#guard_msgs in
tamarin_theory CombErrDH with_theories [Comb.theory]
builtins: diffie-hellman
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: builtin `multiset` cannot be combined with the theory `Tamalean.Examples.UserTheory.Comb.theory`: multiset union is a union symbol, which a theory the model supplies may not have yet
-/
#guard_msgs in
tamarin_theory CombErrMultiset with_theories [Comb.theory]
builtins: multiset
rule A: [Fr(~x)] --> [Out(~x)]
end

end Tamalean.Test.Frontend.WithTheories
