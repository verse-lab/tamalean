import TamaleanMinimalExample.TacticPriority.Check
import TamaleanEngine.Tactics.RefutationInteractive
import TamaleanCore.Prelude.PortedTactics
import Aesop
import Batteries.Tactic.Init
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-! `TamaleanCore`'s tactics win when Aesop, Batteries and Mathlib are imported after it
(see `TacticPriority.Check`). -/

run_cmd TamaleanMinimalExample.TacticPriority.checkTamaleanTactics
