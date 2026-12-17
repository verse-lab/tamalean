module

public import Tamalean.Metatheory.Theories.Xor.Theory
import Tamalean.Engine.Theory.RTheoryFresh
import Tamalean.Metatheory

/-!
# Xor: the freshness test is not vacuous

Xor's unit and nilpotence rules fail the freshness test (`Tamalean/Metatheory/Theories/Xor/Theory.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.XorTheory

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.Xor
  Tamalean.Engine.Theories.Xor

/-- Not vacuous: xor's unit and nilpotence rules are rejected by the freshness test
`Equations.noFreshCollapse` (`Tamalean/Engine/Theory/RTheoryFresh.lean`), so `rtheory` keeps the weak
freshness law and `GTheory.ofRTheory`. -/
example {TSig : GTermSignature} (xr zr : TSig.FunSym) :
    (rtheory xr zr).rules.noFreshCollapse = false := rfl

end Tamalean.Test.Theories.XorTheory
