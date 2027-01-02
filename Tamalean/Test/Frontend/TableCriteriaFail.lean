module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# A model over xor whose table criteria fail keeps normal construction

`peel(g(x), f(…(f(x))…)) = x` has 33 applications of `f`.  The bridge's check of the equation
walks down the first argument that holds `x`, one level (`DestructorConstructions.topWalkB`).
Normal deduction's check of the rules that read `KD` walks down the second argument too, past its
bound (`DeconstructionFirst.walkFuel`).  So xor's table criteria fail, and the model is declared
without criteria, with an info.  It keeps normal construction, as a model whose theory's own
criteria fail does, so it still gets the bridge from the textbook attacker, which reads normal
construction.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.TableCriteriaFail

open Tamalean.Metatheory Tamalean.Engine

/--
info: tamarin_theory: `registry` is over `xor` whose table's slices give the model no redundancy criteria: it is declared without criteria, so `certify` refuses its all-traces lemmas, and `certify_all_traces` proves them over every trace, with the sources of the exposure analysis.
-/
#guard_msgs in
tamarin_theory Peel
builtins: xor
functions: f/1, g/1, peel/2
equations: peel(g(x), f(f(f(f(f(f(f(f(f(f(f(f(f(f(f(f(f(
  f(f(f(f(f(f(f(f(f(f(f(f(f(f(f(f(x)))))))))))))))))))))))))))))))))) = x
rule A: [Fr(~x)] --> [Out(~x)]
end

namespace Peel

/-- Normal deduction's check at xor's symbols fails at one rule: `peel`'s rule down the second
argument. -/
example : (registry.rules.filter fun lr => !NormalDeduction.readerOkB registry
    (Theories.Xor.xorSymbols Fun.xor Fun.zero) lr).map (·.rule.name) = ["kd_1_peel"] := by
  decide +kernel

/-- The model keeps normal construction, and has the bridge from the textbook attacker. -/
example : NormalConstruction.Requirements registry := registryNormalConstruction

example : TextbookRequirements registry := registryTextbook

end Peel

end Tamalean.Test.Frontend.TableCriteriaFail
