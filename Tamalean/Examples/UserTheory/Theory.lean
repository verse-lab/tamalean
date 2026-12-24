module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# The theory of one associative and commutative symbol

The theory's value in the specification (`Comb.theory`), which the model `Model.lean` reads holds;
its normalizer and laws are in `Model.lean`.
-/

@[expose] public section

namespace Tamalean.Examples.UserTheory.Comb

open Tamalean.Spec

/-- **The theory**: one symbol, associative and commutative (`AC.equations`), with no attacker
rule. -/
def theory {Sig : GProtocolSignature} (comb : Sig.FunSym) : Theory Sig where
  symbols := [comb]
  equations := Theories.AC.equations comb

end Tamalean.Examples.UserTheory.Comb
