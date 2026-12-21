module

public import Tamalean.Examples.UserTheory.Model
meta import Tamalean.Examples.UserTheory.Model

/-!
# A theory the model supplies: `with_theories`

`with_theories [T]` puts `T`, a `NormalizedEquationalTheory` instance whose normalizer is a table,
among the builtins of the model, whose file declares `T`'s symbols as free functions.  This file checks, with the
associative and commutative `comb` of `Tamalean/Examples/UserTheory/Model.lean`:

* `restating` on a `KU` lemma of such a model: its statement over the registry, proved by a trace
  that needs `comb`'s commutativity (`comb_ku.spthy`);
* the inline command with the clause, whose carrier has the theory, with the bridge from the
  textbook attacker, also over ground equations;
* the built-in criteria, which the comb's models get, since its table passes the non-cancelling
  check (`Comb.table`), also over ground equations and next to xor, whose table the comb's unites
  with;
* the errors: a constant that is no such instance, or not the one Lean finds, a theory whose
  normalizer is no table, two theories that share a symbol, a symbol the model does not declare,
  the theory with Diffie–Hellman or multiset.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.WithTheories

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Examples.UserTheory (Comb.Symbols Comb.normalized Comb.theory)

/-! ## `restating` on a `KU` lemma -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/comb_ku.spthy" with_theories [Comb.normalized] restating [seen]

example : ∃ φ, CombKU.Lemmas.seen = ModuloTheory.Sat CombKU.registry φ := ⟨_, rfl⟩

/-- The comb's table passes the non-cancelling check (`Comb.table`), so the model gets the
built-in criteria. -/
example : HasRedundancyCriteria CombKU.registry := inferInstance

/-- The attacker receives `comb(~b, ~a)`, which is `comb(~a, ~b)`. -/
theorem seen : CombKU.Lemmas.seen := by
  certify

/-! ## The inline command -/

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

#guard_msgs in
tamarin_theory CombSigned with_theories [Comb.normalized]
builtins: signing
functions: comb/2
rule A: [Fr(~x), Fr(~y)] --> [Out(sign(comb(~x, ~y), ~x))]
end

example : TextbookRequirements CombSigned.registry := inferInstance

example : HasRedundancyCriteria CombSigned.registry := inferInstance

/-! ## Next to xor

The comb's table and xor's unite as one table, so the model gets each one's slice. -/

#guard_msgs in
tamarin_theory CombXor with_theories [Comb.normalized]
builtins: xor
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

example : CombXor.registrySlices.order.isSome := rfl

example : HasRedundancyCriteria CombXor.registry := inferInstance

/-! ## Rejections -/

/--
error: tamarin_theory: `Tamalean.Examples.UserTheory.Comb.theory` is no `Tamalean.Metatheory.Theories.NormalizedEquationalTheory` instance, which `with_theories` names
-/
#guard_msgs in
tamarin_theory CombErrData with_theories [Comb.theory]
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

/-- The comb's symbols, for a theory whose normalizer is no table. -/
structure NoTable.Symbols (TSig : GTermSignature) where
  /-- the associative and commutative symbol -/
  comb : TSig.FunSym
  /-- the arity of `comb` -/
  arities : [comb].map TSig.funArity = [2]

/-- The comb's symbols, as `Comb`'s. -/
def NoTable.Symbols.comb' {TSig : GTermSignature} (S : NoTable.Symbols TSig) :
    Comb.Symbols TSig :=
  ⟨S.comb, S.arities⟩

/-- **A theory whose normalizer is no table**: the comb's normalizer, with no `PerSymbolTheory`
instance. -/
instance NoTable.normalized : Theories.NormalizedEquationalTheory NoTable.Symbols where
  symbols S := [S.comb]
  equations S := Theories.AC.equations S.comb
  rtheory S := Comb.normalized.rtheory S.comb'
  rtheory_equations S := Comb.normalized.rtheory_equations S.comb'
  composable S := Comb.normalized.composable S.comb'
  layerAtomsClosed S := Comb.normalized.layerAtomsClosed S.comb'
  swapAtEach S := Comb.normalized.swapAtEach S.comb'

/--
error: tamarin_theory: a theory the model supplies is given by its table: `Tamalean.Test.Frontend.WithTheories.NoTable.normalized`'s normalizer must be a table, a `Tamalean.Metatheory.Theories.PerSymbolTheory` instance, which it is not
-/
#guard_msgs in
tamarin_theory CombErrNoTable with_theories [NoTable.normalized]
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
error: tamarin_theory: the theories `Tamalean.Examples.UserTheory.Comb.normalized`, `Tamalean.Examples.UserTheory.Comb.normalized` do not unite as one table (`Tamalean.Metatheory.Theories.PerSymbolTheory.Union`): two of them share a symbol, or one's table normalizes by a symbol it has no entry for (`PerSymbol.closedB`)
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
error: tamarin_theory: builtin `diffie-hellman` cannot be combined with the theory the model supplies, `Tamalean.Examples.UserTheory.Comb.normalized`: the frontend unites theories as one table (`Tamalean.Metatheory.Theories.PerSymbolTheory.Union`), and `diffie-hellman`'s normalizer is no table it unites yet
-/
#guard_msgs in
tamarin_theory CombErrDH with_theories [Comb.normalized]
builtins: diffie-hellman
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: builtin `multiset` cannot be combined with the theory the model supplies, `Tamalean.Examples.UserTheory.Comb.normalized`: multiset union is a union symbol, which a theory the model supplies may not have yet
-/
#guard_msgs in
tamarin_theory CombErrMultiset with_theories [Comb.normalized]
builtins: multiset
functions: comb/2
rule A: [Fr(~x)] --> [Out(~x)]
end

end Tamalean.Test.Frontend.WithTheories
