module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Equations

/-!
# The builtins

A model names a set of builtins, like Tamarin's `builtins:`: the equational
ones (Diffie–Hellman, its additive form, xor, multiset, additively homomorphic encryption), the
subterm-convergent ones (`hashing`, `symmetric-encryption`, `asymmetric-encryption`, `signing`,
`revealing-signing`) and pairing.
Some builtins share a symbol (`pk`, `true`), as in Tamarin: a model with `signing` and
`asymmetric-encryption` has one `pk` (`EquationalTheory.sharedSymbols`).

A builtin is represented by an `EquationalTheory` instance that stores a builtin's
symbols, equations, and attacker rules.  Each builtin's theory implements it in its own file,
under `Tamalean/Spec/Model/Theories/`; a model names a builtin by its symbols (`Model.Builtin`).
-/

@[expose] public section

namespace Tamalean.Spec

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
  /-- the theory's own symbols that the attacker takes apart, by the theory's attacker rules,
  rather than deconstructs; none by default -/
  unionSymbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym := fun _ => []

/-- **A builtin of a model**: maps the symbols of a builtin theory to the model's function
symbols (`S`). The builtin theory (`theory`) then provides meaning for these symbols. -/
structure Model.Builtin (TSig : GTermSignature) where
  /-- the type of the theory's symbols -/
  {Symbols : GTermSignature → Type}
  /-- the theory -/
  [theory : EquationalTheory Symbols]
  /-- the builtin's symbols -/
  S : Symbols TSig

end Tamalean.Spec
