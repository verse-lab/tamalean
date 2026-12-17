module

public import Tamalean.Engine.Proof.Sources.GraphSources
public import Tamalean.Engine.Proof.Checker.LeafPlanKernelFormUsing
meta import Tamalean.Engine.Tactics.KernelFormMore

/-!
# The kernel form of a table's case data

A model's tables are registered with the data of their cases written out
(`source_case_data`, `SourceTables.lean`): `T_data`, and `T_data_eq : T_data = SourceEntry.caseDataOf
T cases`, which the kernel checks once by evaluating the right-hand side; a table with seeds also
has `T_cases_eq : T.map SourceEntry.cases = T_cases`.  On WireGuard the kernel took 7.5 s and
6.3 million unfoldings for `registry_sourceTable_data_eq` alone, most of it `metaCeil` over every
metavariable of every case (`CaseData.ofKept`) and the derived equality of constraints
(`CaseData.of`'s `goal.contains`).

Here are the copies of `SourceEntry.caseDataOf` and `SourceEntry.cases`, and of what they reach
that the checker's kernel form (`LeafPlanKernelFormUsing.lean`) has not copied, calling the
checker's copies and the twins (`kernel_form_more`, `Tactics/KernelFormMore.lean`), with a twin of
`metaCeil` by the recursor and `Nat.ble`.  The commands prove the equations through them
(`kernelFormOf`); each copy's equation is a theorem the kernel checks.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Engine.Refutation.Checker

namespace Tamalean.Engine.K

/-- `metaCeil` by the recursor, `Nat.ble` and `Nat.succ`: the `max` of `metaCeil` goes through
the instance and its projection at every metavariable. -/
noncomputable def metaCeil (ms : List TermMetaId) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun m _ acc => Bool.rec (motive := fun _ => Nat) (Nat.succ m.val) acc
      (Nat.ble (Nat.succ m.val) acc)) ms

theorem metaCeil_eq : @metaCeil = @Tamalean.Engine.metaCeil := by
  funext ms
  induction ms with
  | nil => rfl
  | cons m t ih =>
    show Bool.rec (motive := fun _ => Nat) (Nat.succ m.val) (metaCeil t)
        (Nat.ble (Nat.succ m.val) (metaCeil t)) = max (m.val + 1) (Tamalean.Engine.metaCeil t)
    rw [ih]
    by_cases h : m.val + 1 ≤ Tamalean.Engine.metaCeil t
    · rw [Nat.ble_eq_true_of_le h, Nat.max_eq_right h]
    · rw [Bool.eq_false_iff.mpr fun hb => h (Nat.le_of_ble_eq_true hb), Nat.max_eq_left (by omega)]

end Tamalean.Engine.K

open Tamalean

kernel_form_more SourceEntry.caseDataOf SourceEntry.cases using
  K.append_eq K.map_eq K.elem_eq K.contains_eq K.any_eq K.all_eq K.filter_eq K.filterMap_eq
  K.foldr_eq K.flatten_eq K.flatMap_eq K.find?_eq K.length_eq K.get?_eq K.cond_eq K.ite_eq
  K.optGetD_eq K.natMax_eq K.metaCeil_eq GTerm.evalK_eqc GTerm.evalListK_eqc GTerm.metasK_eqc
  GTerm.metasListK_eqc GTermPattern.decEqK_eqc TermMetaId.decEqK_eqc TimeMetaId.decEqK_eqc
  KernelEq.actionDecEqK_eqc KernelEq.factDecEqK_eqc KernelEq.condDecEqK_eqc KernelEq.atomDecEqK_eqc
  KernelEq.nnfDecEqK_eqc KernelEq.nodeDecEqK_eqc KernelEq.constraintDecEqK_eqc KernelEq.cmentionsK_eqc
