module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of multisets

The symbol of the theory, multiset union (`Theories.Multiset.Symbols`), and its equations
(`Theories.Multiset.eqs`): union is associative and commutative, and nothing else.
-/

@[expose] public section

namespace Tamalean.Spec.Syntax.Theories.Multiset

/-- The symbol of the multiset theory, the union `mun`, and its arity (`by rfl` at a concrete
signature).  Called `Symbols` as every theory's (`DHGroup.Symbols`), though this theory has one.
The attacker takes a union apart (`TextbookAttacker.takeApart`, the builtin's attacker rule,
`Model.Builtin.attackerRules`); no equation can say that a symbol is a union, so the theory names
it. -/
structure Symbols (TSig : GTermSignature) where
  /-- the union -/
  mun : TSig.FunSym
  /-- the union has its arity in Tamarin's builtin `multiset` -/
  arities : [mun].map TSig.funArity = [2]

/-- **The multiset theory**: AC for the union. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.mun

end Tamalean.Spec.Syntax.Theories.Multiset
