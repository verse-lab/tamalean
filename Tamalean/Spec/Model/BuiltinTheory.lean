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
its symbols, its equations and its attacker rules.  Like Tamarin, each builtin brings its own attacker rules.
Only multiset union needs one for the textbook attacker, because taking a union apart is a rule
and not an equation (`Theories.Multiset.takeApart`; Tamarin's `d_union`,
`[KD(x ++ y)] --> [KD(x)]`, `multisetIntruderRules` in
`lib/theory/src/Theory/Tools/IntruderRules.hs`).  The other builtins' intruder rules in Tamarin
exist for its split of the attacker's knowledge into `KU` and `KD`; applying the function symbols
modulo the equations gives the textbook attacker the same knowledge. -/
class BuiltinTheory (Symbols : GTermSignature → Type) where
  /-- the builtin's symbols -/
  symbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym
  /-- the builtin's equations -/
  equations {TSig : GTermSignature} : Symbols TSig → Equations TSig
  /-- the attacker rules the builtin brings -/
  attackerRules {Sig : GProtocolSignature} :
    Symbols Sig.toGTermSignature → List (GLawfulProtocolRule Sig)

end Tamalean.Spec
