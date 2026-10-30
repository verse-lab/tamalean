module

public import Tamalean.Test.Tactics.Priority.Check
public import Aesop
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Tactics.Priority.Check
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-! The engine's `saturate` wins when Aesop is imported first (see `Check.lean`). -/

@[expose] public section

run_cmd Tamalean.Test.Tactics.Priority.checkSaturate
