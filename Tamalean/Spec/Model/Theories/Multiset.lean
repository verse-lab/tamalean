module

public import Tamalean.Spec.Model.Theories.AC
public import Tamalean.Spec.Model.Builtin
public import Tamalean.Spec.Model.Proofs.Theories.Multiset

/-!
# The equations of multisets

The symbol of the theory, multiset union (`Theories.Multiset.Symbols`), and its equations
(`Theories.Multiset.builtinTheory`): union is associative and commutative, and nothing else.
Taking a union apart is stated as an attacker rule (`takeApart`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Multiset

open GTermPattern (x y x_id y_id)

/-- The symbol of the multiset theory, the union `mun`, and its arity (`by rfl` at a concrete
signature).  Called `Symbols` as every theory's (`DHGroup.Symbols`), though this theory has one.
The attacker takes a union apart (`takeApart`, the builtin's attacker rule). -/
structure Symbols (TSig : GTermSignature) where
  /-- the union -/
  mun : TSig.FunSym
  /-- the arity of `mun` -/
  arities : [mun].map TSig.funArity = [2]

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

/-- **The multiset builtin**: its symbol, its equations, and the rule that takes a union apart,
whose symbol is a union symbol. -/
instance builtinTheory : EquationalTheory Symbols where
  symbols S := [S.mun]
  -- (x ++ y) ++ z = (x ++ z) ++ y and x ++ y = y ++ x (`AC.equations`)
  equations S := AC.equations S.mun
  attackerRules S := [takeApart _ S]
  unionSymbols S := [S.mun]

end Tamalean.Spec.Theories.Multiset
