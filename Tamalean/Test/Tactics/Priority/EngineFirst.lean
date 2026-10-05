import Tamalean.Test.Tactics.Priority.Check
import Tamalean.Engine.Tactics.RefutationInteractive
import Aesop

/-! The engine's `saturate` wins when Aesop is imported after it (see `Check.lean`). -/

run_cmd Tamalean.Test.Tactics.Priority.checkSaturate
