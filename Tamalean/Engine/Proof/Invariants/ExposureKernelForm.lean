module

public import Tamalean.Engine.Proof.Invariants.ExposureData
public import Tamalean.Engine.Proof.Sources.CaseDataKernelForm
public meta import Tamalean.Engine.Tactics.KernelFormMore

/-!
# The kernel form of the exposure analysis's checks

The frontend emits each exposure table with the theorem that the table is the analysis's
(`<registry>_<kind>Table_valid`), from `Exposure.tableValidAt … = true`, and the data of the
tables' cases with `N_data_eq : N_data = Exposure.theoryNameData …` (or `theoryHeadData`).  The
kernel evaluated both on the analysis's own definitions: on WireGuard 1.9 s and 2.5 s for the two
checks, 1.6 s for the data of the table of names.

Here are the copies of `Exposure.tableValidAt`, `Exposure.theoryNameData` and
`Exposure.theoryHeadData`, and of what they reach that has no copy yet, calling the checker's
copies and the twins (`kernel_form_more`).  The checks are proved by `kernel_form_decide`, the
data by `source_case_data`'s evaluation of the copy (`SourceTables.lean`); every copy's equation is
a theorem the kernel checks.  On WireGuard the checks take 1.2 s and 1.4 s, the data 0.7 s.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Engine.Refutation.Checker Tamalean

kernel_form_more Exposure.tableValidAt Exposure.theoryNameData Exposure.theoryHeadData using
  K.append_eq K.map_eq K.elem_eq K.contains_eq K.any_eq K.all_eq K.filter_eq K.filterMap_eq
  K.foldr_eq K.flatten_eq K.flatMap_eq K.find?_eq K.length_eq K.get?_eq K.cond_eq K.ite_eq
  K.optGetD_eq K.natMax_eq K.metaCeil_eq GTerm.evalK_eqc GTerm.evalListK_eqc GTerm.metasK_eqc
  GTerm.metasListK_eqc GTermPattern.decEqK_eqc TermMetaId.decEqK_eqc TimeMetaId.decEqK_eqc
  KernelEq.actionDecEqK_eqc KernelEq.factDecEqK_eqc KernelEq.condDecEqK_eqc KernelEq.atomDecEqK_eqc
  KernelEq.nnfDecEqK_eqc KernelEq.nodeDecEqK_eqc KernelEq.constraintDecEqK_eqc KernelEq.cmentionsK_eqc
