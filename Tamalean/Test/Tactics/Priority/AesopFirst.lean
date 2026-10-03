import Tamalean.Test.Tactics.Priority.Check
import Aesop
import Tamalean.Engine.Tactics.RefutationInteractive

/-! The engine's `saturate` wins when Aesop is imported first (see `Check.lean`). -/

run_cmd Tamalean.Test.Tactics.Priority.checkSaturate
