module

public import Tamalean.Engine.Proof.Checker.LeafPlanChecker
public import Tamalean.Engine.Proof.Checker.Framed
meta import Tamalean.Engine.Tactics.KernelForm

/-!
# The kernel form of the plan checker

The copies of `checkLeafPlanFrom`, `checkLeafPlan`, the checker with a frame `checkFramedFrom`
(`Framed.lean`) and of every definition they reach, as the kernel evaluates them fastest
(`kernel_form`, `Tactics/KernelForm.lean`), and the equation of each of the three with its copy,
by `rfl`.  The tactics state the kernel's check of a plan on the copy
(`tamalean.kernelForm`) and turn the result into the checker's by the equation.
-/

@[expose] public section

open Tamalean.Engine.Refutation.Checker

kernel_form checkLeafPlanFrom checkLeafPlan checkFramedFrom
