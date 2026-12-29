module

import all Tamalean.Examples.HEncMonoid.Model
import all Tamalean.Test.Redundancy.TheoryParts

/-!
# A theory's table parts, proved once and cited

A model's table parts and their checks are its base theory's where the theory has them proved once
(`TableParts`): the homomorphic tally's model cites them (`TableParts.okOf`, `TableParts.keepsOf`)
from `HEnc.tableParts`.  A theory without them gets its table's parts checked for the model, as
the sum next to the tally does (`TheoryParts.lean`).  The module's parts are one theory with no
check, proved once in `Metatheory/Theories/Builtins.lean`; its info, pinned in
`ModuleBuiltin.lean`, says so.
-/

namespace Tamalean.Test.Frontend.TablePartsCited

open Lean Elab Command

/-- Whether the proof of `n` reads the constant `c`. -/
meta def reads (n c : Name) : CommandElabM Bool := do
  let env := (← getEnv).setExporting false
  return ((env.find? n).bind (·.value? (allowOpaque := true))).any (·.getUsedConstants.contains c)

#eval show CommandElabM Unit from do
  let tally := `Tamalean.Examples.HEncMonoid.HEncTally
  unless (← reads (tally ++ `registryTablePartsOk) ``Tamalean.Metatheory.Theories.TableParts.okOf)
      && (← reads (tally ++ `registryKeeps) ``Tamalean.Metatheory.Theories.TableParts.keepsOf) do
    throwError "the tally's table parts are not the theory's"
  let sum := `Tamalean.Test.Redundancy.TheoryParts.SumTallyParts.registryTablePartsOk
  unless ((← getEnv).setExporting false).contains sum
      && !(← reads sum ``Tamalean.Metatheory.Theories.TableParts.okOf) do
    throwError "the sum's table parts are not checked for the model"

end Tamalean.Test.Frontend.TablePartsCited
