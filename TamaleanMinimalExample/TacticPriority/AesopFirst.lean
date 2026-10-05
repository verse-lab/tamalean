import TamaleanMinimalExample.TacticPriority.Check
import Aesop
import Batteries.Tactic.Init
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import TamaleanEngine.Tactics.RefutationInteractive
import TamaleanCore.Prelude.PortedTactics

/-! `TamaleanCore`'s tactics win when Aesop, Batteries and Mathlib are imported first
(see `TacticPriority.Check`). -/

run_cmd TamaleanMinimalExample.TacticPriority.checkTamaleanTactics
