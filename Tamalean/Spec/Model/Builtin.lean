module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Equations

/-!
# The builtins

A model names a set of builtins, each at most once, like Tamarin's `builtins:`: the equational
ones (Diffie–Hellman, its additive form, xor, multiset), the subterm-convergent ones (`hashing`,
`symmetric-encryption`, `asymmetric-encryption`, `signing`, `revealing-signing`) and pairing.
Some builtins share a symbol (`pk`, `true`), as in Tamarin: a model with `signing` and
`asymmetric-encryption` has one `pk` (`EquationalTheory.sharedSymbols`).

A builtin is represented by a `BuiltinTheory` instance: an equational theory
(`EquationalTheory`: its symbols, equations and attacker rules) and its kind.  Each builtin's
theory implements it in its own file, under `Tamalean/Spec/Model/Theories/`; a model names a
builtin by its symbols (`Model.Builtin`).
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

/-- **What a theory brings to a model**, implemented by the symbols of the theory:
its symbols, its equations and its attacker rules.  Like Tamarin, certain theories cannot be
expressed by equations alone and, thus, a theory can also contribute attacker rules
(see `Theories.Multiset.takeApart`). -/
class EquationalTheory (Symbols : GTermSignature → Type) where
  /-- the theory's own symbols -/
  symbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym
  /-- the symbols the theory may share with other theories; none by default -/
  sharedSymbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym := fun _ => []
  /-- the theory's equations -/
  equations {TSig : GTermSignature} : Symbols TSig → Equations TSig
  /-- the attacker rules the theory brings; none by default -/
  attackerRules {Sig : GProtocolSignature} :
    Symbols Sig.toGTermSignature → List (GLawfulProtocolRule Sig) := fun _ => []

/-- **A builtin's theory**: an equational theory and the builtin's kind. -/
class BuiltinTheory (Symbols : GTermSignature → Type) extends EquationalTheory Symbols where
  /-- the builtin's kind -/
  kind : Model.BuiltinKind

/-- **A builtin of a model**: maps the symbols of a builtin theory to the model's function
symbols (`S`). The builtin theory (`theory`) then provides meaning for these symbols. -/
structure Model.Builtin (TSig : GTermSignature) where
  /-- the type of the theory's symbols -/
  {Symbols : GTermSignature → Type}
  /-- the theory -/
  [theory : BuiltinTheory Symbols]
  /-- the builtin's symbols -/
  S : Symbols TSig

end Tamalean.Spec
