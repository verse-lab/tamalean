module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# A model edited in the file of its goals

The language server keeps a file's process across edits: an edit above a goal elaborates the
commands below it again, in the same process, from the environment before the edit.  What the
tactics keep for the rest of the process must not outlive the declarations it was computed from.
Two caches did, keyed by a term that names a model's constants: the settling compiled for a model
(`settlerCache`) and the findings of `tamalean.searchCompiled`'s walk (`walkMemo`).  Elaborated
again after an edit, a goal got the first model's settling, and its proof failed; the walk found
no interpreted code in a function edited into interpreted code.

Here each edit is simulated in one command: the same commands elaborated several times, each time
from the environment before them (`elabFresh`), as the server elaborates them after an edit.  The
model `Edited` is `spthy/edited_v1.spthy`, then `spthy/edited_v2.spthy` (the same two rules in the
other order), then the first again, each with a goal over it.

* `record_registry` compiles the model's settling where the model is registered
  (`recordSettler`), as part of the environment, which an edit rolls back with the model: every
  goal is proved.
* Where registration declares no settling (here the file has taken its name first, so
  `recordSettler` leaves it), the goal compiles the settling once per process (`settlerCache`),
  and an entry is taken only while the declarations of the file it reaches are unchanged: the
  edited model's goal compiles its own.
* The walk's findings below a function of this file follow its edits (`walkMemo`).
-/

open Lean Elab Command

namespace Tamalean.Test.Tactics.EditedModel

/-- The model `spthy/{v}.spthy`, elaborated from the environment as it is now, under the options
`opts` (a `set_option … in` prefix), with a goal over it, after the commands `before`; whether the
goal was proved. -/
meta def modelAndGoal (v : String) (opts : String := "") (before : List String := []) :
    CommandElabM Unit := do
  let env ← getEnv
  let saved := (← get).messages
  modify fun s => { s with messages := {} }
  let mut proved := false
  try
    for c in before ++ [s!"{opts}tamarin_theory_file \"../Spthy/spthy/{v}.spthy\"",
        s!"{opts}theorem Edited.secret_proved : Edited.Lemmas.secret := by certify"] do
      match Parser.runParserCategory (← getEnv) `command c with
      | .ok stx => elabCommand stx
      | .error e => throwError e
    proved := (← getEnv).contains `Edited.secret_proved && !(← get).messages.hasErrors
  finally
    setEnv env
    modify fun s => { s with messages := saved ++ s.messages }
  logInfo m!"{v}: {if proved then "proved" else "not proved"}"


end Tamalean.Test.Tactics.EditedModel

@[expose] public section

open Tamalean.Test.Tactics.EditedModel

/--
info: edited_v1: proved
---
info: edited_v2: proved
---
info: edited_v1: proved
-/
#guard_msgs in
set_option Elab.async false in
run_cmd do
  for v in ["edited_v1", "edited_v2", "edited_v1"] do
    modelAndGoal v

/-! Each goal takes the settling compiled where its model is registered, the model's own. -/

/--
trace: [tamalean.settler] the settling compiled where the model is registered: registry.sliceSettler
---
info: edited_v1: proved
---
trace: [tamalean.settler] the settling compiled where the model is registered: registry.sliceSettler
---
info: edited_v2: proved
-/
#guard_msgs in
set_option Elab.async false in
run_cmd do
  for v in ["edited_v1", "edited_v2"] do
    modelAndGoal v "set_option trace.tamalean.settler true in "

/-! Where the model's registration declares no settling, here because the file has a theorem of
its name, `Edited.registry.sliceSettler`, before the model, each goal compiles it, once per process
while the model is unchanged. -/

/--
trace: [tamalean.settler] no declaration Edited.registry.sliceSettler
[tamalean.settler] the settling compiled now
---
info: edited_v1: proved
---
trace: [tamalean.settler] no declaration Edited.registry.sliceSettler
[tamalean.settler] the settling compiled earlier in this process is out of date: a declaration it reaches has changed
[tamalean.settler] the settling compiled now
---
info: edited_v2: proved
---
trace: [tamalean.settler] no declaration Edited.registry.sliceSettler
[tamalean.settler] the settling compiled earlier in this process is out of date: a declaration it reaches has changed
[tamalean.settler] the settling compiled now
---
info: edited_v1: proved
-/
#guard_msgs in
set_option Elab.async false in
run_cmd do
  for v in ["edited_v1", "edited_v2", "edited_v1"] do
    modelAndGoal v "set_option trace.tamalean.settler true in "
      ["theorem Edited.registry.sliceSettler : True := trivial"]

/-! The walk of `tamalean.searchCompiled` (`interpretedSearch`) over a search given the function
`Edited.step` of this file, declared three times from the same environment: as native code
(`Nat.succ`), then as a lambda of this file, which Lean interprets, then as native code again. -/

/--
info: Edited.step := Nat.succ: 0 interpreted functions
---
info: Edited.step := fun n => Nat.succ n: 1 interpreted functions
---
info: Edited.step := Nat.succ: 0 interpreted functions
-/
#guard_msgs in
open Meta in
run_meta do
  let natTo ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let e := mkApp2 (mkConst ``Option.some [0]) natTo (mkConst `Edited.step)
  let lam := Expr.lam `n (mkConst ``Nat) (mkApp (mkConst ``Nat.succ) (.bvar 0)) .default
  for (v, val) in [("Nat.succ", mkConst ``Nat.succ), ("fun n => Nat.succ n", lam),
      ("Nat.succ", mkConst ``Nat.succ)] do
    let d : DefinitionVal :=
      { name := `Edited.step, levelParams := [], type := natTo, value := val,
        hints := .abbrev, safety := .safe }
    let found ← withoutModifyingEnv do
      addAndCompile (.defnDecl d)
      Tamalean.Engine.SearchCompiled.interpretedSearch e
    logInfo m!"Edited.step := {v}: {found.size} interpreted functions"

end
