module

public import Tamalean.Spec.Model.Theories.AC
public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Proofs.Theories.Multiset

/-!
# The equations of multisets

The theory of multiset union (`Theories.Multiset.theory`): union is associative and commutative,
and nothing else.  Taking a union apart is stated as an attacker rule (`takeApart`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Multiset

open GTermPattern (x y x_id y_id)

/-- `[K(x ++ y)] --> [K(x)]`: the rule that takes a union `mun` (binary) apart.
Commutativity ensures that the attacker also learns `y`. Since this operation
can only be expressed as a rule and not as an equation, the multiset builtin
brings this rule as its own attacker rule (`theory`). -/
def takeApart (Sig : GProtocolSignature) (mun : Sig.FunSym) (h : Sig.funArity mun = 2) :
    GLawfulProtocolRule Sig where
  rule :=
    { name := s!"take_apart_{Sig.funName mun}"
      params := [x_id, y_id]
      premises := [.K (.func mun [x, y])]
      actions := []
      conclusions := [.K x] }
  role := .attacker
  valid := takeApart_valid Sig mun h

/-- **The multiset builtin**: the union `mun` (binary, associative and commutative), its
equations (`AC.equations`), and the rule that takes a union apart. -/
def theory {Sig : GProtocolSignature} (mun : Sig.FunSym) (h : Sig.funArity mun = 2 := by decide) :
    Theory Sig where
  symbols := [mun]
  -- (x ++ y) ++ z = (x ++ z) ++ y and x ++ y = y ++ x (`AC.equations`)
  equations := AC.equations mun
  attackerRules := [takeApart Sig mun h]

end Tamalean.Spec.Theories.Multiset
