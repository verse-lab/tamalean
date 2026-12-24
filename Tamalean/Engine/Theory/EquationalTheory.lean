module

public import Tamalean.Spec.Model

/-!
# A theory over a structure of symbols

The engine and its proofs name a theory's symbols by a structure with their arities and read the
theory through the class `EquationalTheory`, one instance per structure.  A model holds the
specification's theory (`Tamalean.Spec.Theory`); at a structure's symbols it is
`EquationalTheory.theory`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

/-- **A theory over a structure of symbols**: its symbols, its equations and its attacker rules,
at each value of the structure. -/
class EquationalTheory (Symbols : GTermSignature → Type) where
  /-- the symbols the theory states equations about -/
  symbols {TSig : GTermSignature} : Symbols TSig → List TSig.FunSym
  /-- the theory's equations -/
  equations {TSig : GTermSignature} : Symbols TSig → Equations TSig
  /-- the attacker rules the theory brings; none by default -/
  attackerRules {Sig : GProtocolSignature} :
    Symbols Sig.toGTermSignature → List (GLawfulProtocolRule Sig) := fun _ => []

/-- **The specification's theory** at the symbols `S`. -/
def EquationalTheory.theory {Symbols : GTermSignature → Type} [EquationalTheory Symbols]
    {Sig : GProtocolSignature} (S : Symbols Sig.toGTermSignature) : Theory Sig where
  symbols := EquationalTheory.symbols S
  equations := EquationalTheory.equations S
  attackerRules := EquationalTheory.attackerRules S

end Tamalean.Engine
