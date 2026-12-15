module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Equations

/-!
# What a builtin brings

The theory of each equational builtin implements `BuiltinTheory` on its symbols: it lists them,
and gives the equations that a model with the builtin has and the attacker rules the builtin
brings.  The
builtins a model can name are in `Tamalean/Spec/Model/Builtin.lean`.
-/

@[expose] public section

namespace Tamalean.Spec

/-- **What an equational builtin brings to a model**, implemented by the symbols of its theory:
its symbols, its equations and its attacker rules.  Like Tamarin, certain builtins cannot be
expressed by equations alone and, thus, a builtin can also contribute attacker rules
(see `Theories.Multiset.takeApart`). -/
class BuiltinTheory (Symbols : GTermSignature → Type) where
  /-- the builtin's symbols -/
  symbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym
  /-- the builtin's equations -/
  equations {TSig : GTermSignature} : Symbols TSig → Equations TSig
  /-- the attacker rules the builtin brings -/
  attackerRules {Sig : GProtocolSignature} :
    Symbols Sig.toGTermSignature → List (GLawfulProtocolRule Sig)

end Tamalean.Spec
