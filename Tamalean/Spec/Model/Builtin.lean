module

public import Tamalean.Spec.Model.Theories.Multiset
public import Tamalean.Spec.Model.Theories.Xor
public import Tamalean.Spec.Model.Theories.DHGroup
public import Tamalean.Spec.Model.Theories.DHModule

/-!
# The equational builtins

A model names a set of equational builtins (Diffie–Hellman, its additive form,
xor, multiset), each at most once, like Tamarin's `builtins:`.  The subterm-convergent
builtins (`hashing`, `signing`, …) are not builtins here: the reader expands them into symbols
and equations, as Tamarin does.

A builtin has its symbols, and its theory says what the builtin brings to a model
(`BuiltinTheory`): its symbols (`Model.Builtin.symbols`), its equations
(`Model.Builtin.equations`) and its attacker rules (`Model.Builtin.attackerRules`).
-/

@[expose] public section

namespace Tamalean.Spec

/-- The kinds of equational builtin; a model names each at most once. -/
inductive Model.BuiltinKind where
  | diffieHellman
  | diffieHellmanAdditive
  | xor
  | multiset
  deriving DecidableEq

/-- **The equational builtins**, with their symbols: Diffie–Hellman exponentiation
(`diffie-hellman`), its additive form (`diffie-hellman-additive`), xor and multiset union. -/
inductive Model.Builtin (TSig : GTermSignature) where
  | diffieHellman (S : Theories.DHGroup.Symbols TSig)
  | diffieHellmanAdditive (S : Theories.DHModule.Symbols TSig)
  | xor (S : Theories.Xor.Symbols TSig)
  | multiset (S : Theories.Multiset.Symbols TSig)

namespace Model.Builtin

/-- The builtin's kind. -/
def kind {TSig : GTermSignature} : Model.Builtin TSig → Model.BuiltinKind
  | .diffieHellman _ => .diffieHellman
  | .diffieHellmanAdditive _ => .diffieHellmanAdditive
  | .xor _ => .xor
  | .multiset _ => .multiset

/-- **The builtin's symbols**, as its theory lists them. -/
def symbols {TSig : GTermSignature} : Model.Builtin TSig → List TSig.FunSym
  | .diffieHellman S => BuiltinTheory.symbols S
  | .diffieHellmanAdditive S => BuiltinTheory.symbols S
  | .xor S => BuiltinTheory.symbols S
  | .multiset S => BuiltinTheory.symbols S

/-- **The builtin's equations**, those of its theory. -/
def equations {TSig : GTermSignature} : Model.Builtin TSig → Equations TSig
  | .diffieHellman S => BuiltinTheory.equations S
  | .diffieHellmanAdditive S => BuiltinTheory.equations S
  | .xor S => BuiltinTheory.equations S
  | .multiset S => BuiltinTheory.equations S

/-- **The builtin's attacker rules**, those its theory brings. -/
def attackerRules {Sig : GProtocolSignature} :
    Model.Builtin Sig.toGTermSignature → List (GLawfulProtocolRule Sig)
  | .diffieHellman S => BuiltinTheory.attackerRules S
  | .diffieHellmanAdditive S => BuiltinTheory.attackerRules S
  | .xor S => BuiltinTheory.attackerRules S
  | .multiset S => BuiltinTheory.attackerRules S

end Model.Builtin

end Tamalean.Spec
