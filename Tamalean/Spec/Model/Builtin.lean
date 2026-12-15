module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Equations

/-!
# The equational builtins

A model names a set of equational builtins (Diffie–Hellman, its additive form,
xor, multiset), each at most once, like Tamarin's `builtins:`.  The subterm-convergent
builtins (`hashing`, `signing`, …) are not builtins here: the reader expands them into symbols
and equations, as Tamarin does.

A builtin is represented by a `BuiltinTheory` instance that stores a builtin's
symbols, equations, and attacker rules.  Each builtin's theory implements it in its own file,
under `Tamalean/Spec/Model/Theories/`; a model names a builtin by its symbols (`Model.Builtin`).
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

/-- **What an equational builtin brings to a model**, implemented by the symbols of its theory:
its symbols, its equations and its attacker rules.  Like Tamarin, certain builtins cannot be
expressed by equations alone and, thus, a builtin can also contribute attacker rules
(see `Theories.Multiset.takeApart`). -/
class BuiltinTheory (Symbols : GTermSignature → Type) where
  /-- the builtin's kind -/
  kind : Model.BuiltinKind
  /-- the builtin's symbols -/
  symbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym
  /-- the builtin's equations -/
  equations {TSig : GTermSignature} : Symbols TSig → Equations TSig
  /-- the attacker rules the builtin brings -/
  attackerRules {Sig : GProtocolSignature} :
    Symbols Sig.toGTermSignature → List (GLawfulProtocolRule Sig)

/-- **A builtin of a model**, by its symbols: those of a theory that implements `BuiltinTheory`
(Diffie–Hellman exponentiation, `diffie-hellman`; its additive form, `diffie-hellman-additive`;
xor; multiset union).  What the builtin brings is the theory's: `b.theory.kind`,
`b.theory.symbols b.S`, `b.theory.equations b.S` and `b.theory.attackerRules b.S`. -/
structure Model.Builtin (TSig : GTermSignature) where
  /-- the type of the theory's symbols -/
  {Symbols : GTermSignature → Type}
  /-- the theory -/
  [theory : BuiltinTheory Symbols]
  /-- the builtin's symbols -/
  S : Symbols TSig

end Tamalean.Spec
