module

public import Tamalean.Engine.Proof.Sources.TheoryExtraction

/-!
# The moves through xor

A summand of a sum is reached by cancelling the others: `(a ⊕ b) ⊕ b = a`, since `⊕` is
nilpotent with unit `zero`.  The attacker does it with one step of the theory's deconstruction
rule `d_xor_0`, `[KD x, KU y] --> [KD x ⊕ y]` (`AttackerRules.kdTheoryRule`), which is Tamarin's
`[KD(x ⊕ y), KU(y)] --> [KD(x)]`: the sum for `x`, and the sibling, which he must know, for `y`.
`cancelMoves` says so as data, for the cases of a graph source that extract a name through xor
(`TheoryExtraction.ownOutputGraphCases`).
-/

@[expose] public section

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.TheoryExtraction

variable {Sig : GProtocolSignature}

/-- **The moves through `xr`**: either argument of `xr(?0, ?1)` is reached with the other as the
key, by a step of `d_xor_0`.  A sum of three is two applications, and two moves. -/
def cancelMoves (xr : Sig.FunSym) : List (TheoryMove Sig) :=
  [⟨xr, 2, 0, AttackerRules.kdTheoryRule Sig xr 0, [.metaVar ⟨1⟩]⟩,
   ⟨xr, 2, 1, AttackerRules.kdTheoryRule Sig xr 0, [.metaVar ⟨0⟩]⟩]

end Tamalean.Theories.Xor
