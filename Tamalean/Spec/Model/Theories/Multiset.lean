module

public import Tamalean.Spec.Model.Theories.AC
public import Tamalean.Spec.Model.BuiltinTheory
public import Tamalean.Spec.Model.Proofs.Theories.Multiset

/-!
# The equations of multisets

The symbol of the theory, multiset union (`Theories.Multiset.Symbols`), and its equations
(`Theories.Multiset.eqs`): union is associative and commutative, and nothing else.  As a builtin
(`BuiltinTheory`), it brings one attacker rule, which takes a union apart (`takeApart`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Multiset

open GTermPattern (x y x_id y_id)

/-- The symbol of the multiset theory, the union `mun`, and its arity (`by rfl` at a concrete
signature).  Called `Symbols` as every theory's (`DHGroup.Symbols`), though this theory has one.
The attacker takes a union apart (`takeApart`, the builtin's attacker rule); no equation can say
that a symbol is a union, so the theory names it. -/
structure Symbols (TSig : GTermSignature) where
  /-- the union -/
  mun : TSig.FunSym
  /-- the arity of `mun` -/
  arities : [mun].map TSig.funArity = [2]

/-- **The multiset theory**: AC for the union. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.mun

/-- `[K(x ++ y)] --> [K(x)]`: the rule that takes a multiset union apart.
Commutativity ensures that the attacker also learns `y`. Since this operation
can only be expressed as a rule and not as an equation, the multiset builtin
brings this rule as its own attacker rule (`builtinTheory`). -/
def takeApart (Sig : GProtocolSignature) (S : Symbols Sig.toGTermSignature) :
    GLawfulProtocolRule Sig where
  rule :=
    { name := s!"take_apart_{Sig.funName S.mun}"
      params := [x_id, y_id]
      premises := [.K (.func S.mun [x, y])]
      actions := []
      conclusions := [.K x] }
  role := .attacker
  valid := takeApart_valid Sig S.mun (by simpa using S.arities)

/-- **The multiset builtin**: its symbol, its equations, and the rule that takes a union apart. -/
instance builtinTheory : BuiltinTheory Symbols where
  symbols S := [S.mun]
  equations := eqs
  attackerRules S := [takeApart _ S]

end Tamalean.Spec.Theories.Multiset
