module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `tamalean.kernelPrecompute false`: the kernel evaluates the checker itself

With `tamalean.kernelPrecompute`, on by default, the kernel evaluates the kernel forms of the
checker's definitions (the copies, `Tamalean.Engine.KFU.…`, which call the twins,
`Tamalean.Engine.K.…`) and the literal of the model's registry (`registry.kernelLit`) where it
checks a plan, a table's entries, a table's case data and an exposure table, and the proofs reach
them through their equations.  With `false` the kernel evaluates the checker's own definitions on
the model's own registry; the copies and the literal are made all the same.

Here the model of `minimal.spthy` is read with the option off, so that the frontend's tables
(`source_table`, under the criteria and over every trace, with their premise tables), their case
data (`source_case_data`) and the checks of the exposure tables (`kernel_form_decide`, which then
runs `decide +kernel`) are proved so, and one lemma is proved under `tamalean.check "framed"` (the
default, with the frames of `tamalean.settle "slice"`) and under `"kernel"`.  None of these proofs
reaches a copy, a twin or the registry's literal; the same lemma proved with the option on reaches
the copy of the framed checker and the literal.
-/

open Lean Meta

namespace Tamalean.Test.Tactics.KernelPrecompute

/-- A copy of the checker's kernel form, a twin, the registry's literal or its equation. -/
meta def precomputed (n : Name) : Bool :=
  (`Tamalean.Engine.KFU).isPrefixOf n || (`Tamalean.Engine.K).isPrefixOf n ||
    match n with
    | .str _ s => s == "kernelLit" || s == "kernelLit_eq"
    | _ => false

/-- **What the declaration `n` reaches** through the declarations of this file (their types and
values, auxiliary theorems included): whether a copy or a twin, and whether the registry's literal
or its equation. -/
meta def reaches (n : Name) : CoreM (Bool × Bool) := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[n]
  let mut copy := false
  let mut lit := false
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if precomputed c then
      if (`Tamalean.Engine.KFU).isPrefixOf c || (`Tamalean.Engine.K).isPrefixOf c then copy := true
      else lit := true
      continue
    -- the declarations of this file only
    if (env.getModuleIdxFor? c).isSome then continue
    let some ci := env.find? c | throwError "no declaration {c}"
    todo := todo ++ ci.type.getUsedConstants ++
      ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  return (copy, lit)

/-- `reaches`, for each of `ns`, as lines. -/
meta def report (ns : List Name) : CoreM Unit := do
  for n in ns do
    let (copy, lit) ← reaches (`Tamalean.Test.Tactics.KernelPrecompute ++ n)
    logInfo m!"{n}: a copy or a twin {copy}, the registry's literal {lit}"

end Tamalean.Test.Tactics.KernelPrecompute

@[expose] public section

namespace Tamalean.Test.Tactics.KernelPrecompute

section Off
set_option tamalean.kernelPrecompute false

tamarin_theory_file "../../../minimal.spthy"

/-- `nonce_secrecy`, the plan checked with frames. -/
theorem nonce_secrecy_framed : MinimalExample.Lemmas.nonce_secrecy := by
  certify

set_option tamalean.check "kernel" in
/-- `nonce_secrecy`, the plan checked without frames. -/
theorem nonce_secrecy_kernel : MinimalExample.Lemmas.nonce_secrecy := by
  certify

end Off

/-- `nonce_secrecy`, with the option on, its default. -/
theorem nonce_secrecy_precomputed : MinimalExample.Lemmas.nonce_secrecy := by
  certify

/--
info: MinimalExample.registry_sourceTable.checks0: a copy or a twin false, the registry's literal false
---
info: MinimalExample.registry_sourceTableAll.checks0: a copy or a twin false, the registry's literal false
---
info: MinimalExample.registry_premiseTable.checks0: a copy or a twin false, the registry's literal false
---
info: MinimalExample.registry_sourceTable_data_eq: a copy or a twin false, the registry's literal false
---
info: MinimalExample.registry_sourceTableAll_data_eq: a copy or a twin false, the registry's literal false
---
info: MinimalExample.registry_exposureTable_valid: a copy or a twin false, the registry's literal false
---
info: MinimalExample.registry_headTable_valid: a copy or a twin false, the registry's literal false
---
info: nonce_secrecy_framed: a copy or a twin false, the registry's literal false
---
info: nonce_secrecy_kernel: a copy or a twin false, the registry's literal false
---
info: nonce_secrecy_precomputed: a copy or a twin true, the registry's literal true
-/
#guard_msgs in
run_meta do
  report [`MinimalExample.registry_sourceTable.checks0,
    `MinimalExample.registry_sourceTableAll.checks0, `MinimalExample.registry_premiseTable.checks0,
    `MinimalExample.registry_sourceTable_data_eq, `MinimalExample.registry_sourceTableAll_data_eq,
    `MinimalExample.registry_exposureTable_valid, `MinimalExample.registry_headTable_valid,
    `nonce_secrecy_framed, `nonce_secrecy_kernel, `nonce_secrecy_precomputed]

end Tamalean.Test.Tactics.KernelPrecompute
