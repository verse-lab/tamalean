module

public import Tamalean.Engine.Proof.Checker.LeafPlanChecker
public import Tamalean.Engine.Proof.Checker.Framed
public import Tamalean.Engine.Proof.Checker.KernelTwins
public import Tamalean.Engine.Proof.Checker.KernelLists
public import Tamalean.Engine.Proof.Checker.KernelEq
public import Tamalean.Engine.Proof.Checker.KernelMentions
meta import Tamalean.Engine.Tactics.KernelFormUsing

/-!
# The kernel form of the plan checker, with twins

The copies of `checkLeafPlanFrom`, `checkLeafPlan`, `checkFramedFrom` (`Framed.lean`) and of
every definition they reach, partially evaluated and calling the twins written for the kernel
(`kernel_form … using`, `Tactics/KernelFormUsing.lean`): the loops of the core library by the
recursor (`KernelLists.lean`), substitution, variables and equality of patterns and of
identifiers (`KernelTwins.lean`), the equality of actions, facts, formulas, nodes and constraints
(`KernelEq.lean`), and the occurrence of a metavariable in a constraint (`KernelMentions.lean`).
With the equation of each of the three with its copy, which the command proves from the twins'
theorems.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Engine.Refutation.Checker Tamalean

kernel_form checkLeafPlanFrom checkLeafPlan checkFramedFrom using
  K.append_eq K.map_eq K.elem_eq K.contains_eq K.any_eq K.all_eq K.filter_eq K.filterMap_eq
  K.foldr_eq K.flatten_eq K.flatMap_eq K.find?_eq K.length_eq K.get?_eq K.cond_eq K.ite_eq
  K.optGetD_eq K.natMax_eq GTerm.evalK_eqc GTerm.evalListK_eqc GTerm.metasK_eqc GTerm.metasListK_eqc
  GTermPattern.decEqK_eqc TermMetaId.decEqK_eqc TimeMetaId.decEqK_eqc
  KernelEq.actionDecEqK_eqc KernelEq.factDecEqK_eqc KernelEq.condDecEqK_eqc KernelEq.atomDecEqK_eqc
  KernelEq.nnfDecEqK_eqc KernelEq.nodeDecEqK_eqc KernelEq.constraintDecEqK_eqc KernelEq.cmentionsK_eqc
