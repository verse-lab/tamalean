module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Equations

/-!
# The builtins

A model names a set of builtins, each at most once, like Tamarin's `builtins:`: the equational
ones (Diffie–Hellman, its additive form, xor, multiset), the subterm-convergent ones (`hashing`,
`symmetric-encryption`, `asymmetric-encryption`, `signing`, `revealing-signing`) and pairing.
Some builtins share a symbol (`pk`, `true`), as in Tamarin: a model with `signing` and
`asymmetric-encryption` has one `pk` (`BuiltinTheory.sharedSymbols`).

A builtin is represented by a `BuiltinTheory` instance that stores a builtin's
symbols, equations, and attacker rules.  Each builtin's theory implements it in its own file,
under `Tamalean/Spec/Model/Theories/`; a model names a builtin by its symbols (`Model.Builtin`).
-/

@[expose] public section

namespace Tamalean.Spec

/-- The kinds of builtin; a model names each at most once. -/
inductive Model.BuiltinKind where
  | diffieHellman
  | diffieHellmanAdditive
  | xor
  | multiset
  | hashing
  | symmetricEncryption
  | asymmetricEncryption
  | signing
  | revealingSigning
  | pairing
  deriving DecidableEq

/-- **What a builtin brings to a model**, implemented by the symbols of its theory:
its symbols, its equations and its attacker rules.  Like Tamarin, certain builtins cannot be
expressed by equations alone and, thus, a builtin can also contribute attacker rules
(see `Theories.Multiset.takeApart`). -/
class BuiltinTheory (Symbols : GTermSignature → Type) where
  /-- the builtin's kind -/
  kind : Model.BuiltinKind
  /-- the builtin's own symbols -/
  symbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym
  /-- the symbols the builtin may share with other builtins (`pk`, `true`); none by default -/
  sharedSymbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym := fun _ => []
  /-- the builtin's equations -/
  equations {TSig : GTermSignature} : Symbols TSig → Equations TSig
  /-- the attacker rules the builtin brings -/
  attackerRules {Sig : GProtocolSignature} :
    Symbols Sig.toGTermSignature → List (GLawfulProtocolRule Sig)

/-- **A builtin of a model**, by its symbols: those of a theory that implements `BuiltinTheory`
(Diffie–Hellman exponentiation, `diffie-hellman`; its additive form, `diffie-hellman-additive`;
xor; multiset union; hashing, the encryptions, the signings and pairing).  What the builtin
brings is the theory's: `b.theory.kind`, `b.theory.symbols b.S`, `b.theory.equations b.S` and
`b.theory.attackerRules b.S`. -/
structure Model.Builtin (TSig : GTermSignature) where
  /-- the type of the theory's symbols -/
  {Symbols : GTermSignature → Type}
  /-- the theory -/
  [theory : BuiltinTheory Symbols]
  /-- the builtin's symbols -/
  S : Symbols TSig

end Tamalean.Spec
