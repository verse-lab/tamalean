module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Lemmas on `KU` and `KD`: the clauses `restating_non_redundant` and `restating`

Tamarin evaluates `KU(t) @ i` over its normal dependency graphs only, whose conditions restrict the
attacker's deductions: for example, each `KU` fact is deduced once (N5↑,
`lib/theory/src/Theory/Constraint/Solver/Simplify.hs:92–143`).  So the `.spthy` reader states no
lemma on `KU` or `KD` against the textbook attacker.  Such a lemma is an error, unless a clause of
the command names the layer it is stated on: `restating_non_redundant [l]`, the model's
non-redundant traces, Tamarin's reading, or `restating [l]`, every trace of the registry's attacker.
The error suggests both, as rewrites of the command.  This file checks:

* the error on `dh.spthy` read without a clause, with its two suggestions;
* that each suggestion applies: the command the editor's code action writes elaborates without an
  error (`#apply_suggestions`);
* one suggestion for several lemmas, and a clause the command has, extended;
* the errors on the clauses: a name that is no lemma, a lemma on neither `KU` nor `KD`, a lemma
  named twice or in both clauses, a second clause of one kind;
* the statements on each layer, all-traces and exists-trace, under restrictions; `KD(t) @ #i`
  read as `F`; a restated lemma in no `[reuse]` list;
* lemmas proved, or refuted, as they are stated;
* an exists-trace lemma no clause names, read under a restriction on `KU`: still an error.

Through `tamarin-prover` 1.12.0, all wellformedness checks succeed on these files:
- `err_exists_ku.spthy`: `twice` is falsified (no trace found), and over every trace two `pub`
  steps for one constant witness it;
- `err_exists_ku_restriction.spthy`: `sent` is verified;
- `ku_all_traces.spthy`: `once` is verified, and over every trace the same two steps falsify it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.Restating

open Tamalean.Metatheory Tamalean.Engine

open Lean Elab Command in
/-- `#apply_suggestions cmd` — elaborate the command `cmd`, which must fail with suggestions,
then apply each suggestion's edit to the text of `cmd`, as the editor's code action applies it
(the `TryThisInfo` that the suggestion leaves in the info tree), and elaborate the command that
results.  Reports each rewritten command and whether it elaborates without an error.  Nothing
`cmd` or a rewritten command declares is kept. -/
elab "#apply_suggestions " cmd:command : command => do
  let src := (← getFileMap).source
  let some r := cmd.raw.getRange? | throwError "#apply_suggestions: the command has no position"
  let saved ← get
  -- the command, with an info tree, its messages kept apart
  modify fun s => { s with messages := {}, infoState := { enabled := true } }
  withoutModifyingEnv do
    try elabCommand cmd catch _ => pure ()
  let trees := (← get).infoState.trees
  let failed := (← get).messages.hasErrors
  set { (← get) with messages := saved.messages, infoState := saved.infoState }
  unless failed do throwError "#apply_suggestions: the command elaborates without an error"
  let infos := trees.foldl (init := #[]) fun acc t => t.foldInfo (init := acc) fun _ i acc =>
    match i with
    | .ofCustomInfo ci =>
        match ci.value.get? Lean.Meta.Tactic.TryThis.TryThisInfo with
        | some tti => acc.push tti
        | none => acc
    | _ => acc
  if infos.isEmpty then throwError "#apply_suggestions: no suggestion"
  for tti in infos do
    let er := (← getFileMap).lspRangeToUtf8Range tti.edit.range
    unless r.start ≤ er.start && er.stop ≤ r.stop do
      throwError "#apply_suggestions: a suggestion edits outside the command"
    let text := String.Pos.Raw.extract src r.start er.start ++ tti.edit.newText ++
      String.Pos.Raw.extract src er.stop r.stop
    let stx ← match Parser.runParserCategory (← getEnv) `command text (← getFileName) with
      | .ok stx => pure stx
      | .error e => throwError "#apply_suggestions: the rewritten command does not parse: {e}"
    let saved ← get
    modify fun s => { s with messages := {} }
    withoutModifyingEnv do
      try elabCommand stx catch _ => pure ()
    let errors := (← get).messages.toList.filter (·.severity == .error)
    set { (← get) with messages := saved.messages }
    let verdict ← if errors.isEmpty then pure m!"elaborates without an error"
      else pure m!"fails:{MessageData.joinSep (← errors.mapM fun m => do
        pure m!"\n  {← m.data.toString}") ""}"
    logInfo m!"{text}\n  {verdict}"

/-! ## A lemma on `KU` that no clause names

`dh.spthy`'s sources lemma `types` mentions `KU`.  Read without a clause, the command is an error
that names it, with a suggestion per clause; the editor offers each as a code action that rewrites
the command. -/

/--
error: ../../Examples/DH/dh.spthy: tamarin_theory_file: a lemma mentions the attacker's facts `KU` or `KD`, which Tamarin evaluates over its normal dependency graphs, and no clause of the command names it:
  ../../Examples/DH/dh.spthy:129:7: `types`
The reader states no lemma on `KU` or `KD` against the textbook attacker.  `restating_non_redundant [l]` states `l` over the model's non-redundant traces (its built-in criteria), Tamarin's reading of `KU`; `restating [l]` states it over every trace of the registry's attacker, redundant ones included.

Hint: name it in a clause:
  [apply] tamarin_theory_file "../../Examples/DH/dh.spthy" restating_non_redundant [types]  -- over the model's non-redundant traces (its built-in criteria), Tamarin's reading of `KU`
  [apply] tamarin_theory_file "../../Examples/DH/dh.spthy" restating [types]  -- over every trace of the registry's attacker, redundant ones included
-/
#guard_msgs in
tamarin_theory_file "../../Examples/DH/dh.spthy"

/-! Each suggestion applies: the rewritten command elaborates without an error. -/

/--
info: tamarin_theory_file "../Spthy/spthy/err_exists_ku.spthy" restating_non_redundant [twice]
  elaborates without an error
---
info: tamarin_theory_file "../Spthy/spthy/err_exists_ku.spthy" restating [twice]
  elaborates without an error
-/
#guard_msgs in
#apply_suggestions tamarin_theory_file "../Spthy/spthy/err_exists_ku.spthy"

/-! ## Several lemmas, one suggestion each, and a clause extended -/

/--
error: ../Spthy/spthy/ku_restated.spthy: tamarin_theory_file: these lemmas mention the attacker's facts `KU` or `KD`, which Tamarin evaluates over its normal dependency graphs, and no clause of the command names them:
  ../Spthy/spthy/ku_restated.spthy:8:7: `learnt`
  ../Spthy/spthy/ku_restated.spthy:9:7: `no_kd`
The reader states no lemma on `KU` or `KD` against the textbook attacker.  `restating_non_redundant [l]` states `l` over the model's non-redundant traces (its built-in criteria), Tamarin's reading of `KU`; `restating [l]` states it over every trace of the registry's attacker, redundant ones included.

Hint: name them in one clause:
  [apply] tamarin_theory_file "../Spthy/spthy/ku_restated.spthy" restating_non_redundant [learnt, no_kd]  -- over the model's non-redundant traces (its built-in criteria), Tamarin's reading of `KU`
  [apply] tamarin_theory_file "../Spthy/spthy/ku_restated.spthy" restating [learnt, no_kd]  -- over every trace of the registry's attacker, redundant ones included
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/ku_restated.spthy"

/--
info: tamarin_theory_file "../Spthy/spthy/ku_restated.spthy" restating [learnt] restating_non_redundant [no_kd]
  elaborates without an error
---
info: tamarin_theory_file "../Spthy/spthy/ku_restated.spthy" restating [learnt, no_kd]
  elaborates without an error
-/
#guard_msgs in
#apply_suggestions tamarin_theory_file "../Spthy/spthy/ku_restated.spthy" restating [learnt]

/-! ## Wrong names -/

/--
error: tamarin_theory_file: `../Spthy/spthy/ku_restated.spthy` has no lemma `nonexistent`
---
error: tamarin_theory_file: the lemma `sec_again` (../Spthy/spthy/ku_restated.spthy:10:7) mentions neither `KU` nor `KD`, so it is stated against the textbook attacker: a clause names lemmas on `KU` or `KD` only
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/ku_restated.spthy"
  restating [learnt, nonexistent] restating_non_redundant [no_kd, sec_again]

/--
error: tamarin_theory_file: the lemma `no_kd` is named twice, in `restating` and in `restating_non_redundant`: it is stated on one layer
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/ku_restated.spthy"
  restating [learnt, no_kd] restating_non_redundant [no_kd]

/--
error: tamarin_theory_file: a second `restating` clause; name its lemmas in the first
---
error: ../Spthy/spthy/ku_restated.spthy: tamarin_theory_file: a lemma mentions the attacker's facts `KU` or `KD`, which Tamarin evaluates over its normal dependency graphs, and no clause of the command names it:
  ../Spthy/spthy/ku_restated.spthy:9:7: `no_kd`
The reader states no lemma on `KU` or `KD` against the textbook attacker.  `restating_non_redundant [l]` states `l` over the model's non-redundant traces (its built-in criteria), Tamarin's reading of `KU`; `restating [l]` states it over every trace of the registry's attacker, redundant ones included.

Hint: name it in a clause:
  [apply] tamarin_theory_file "../Spthy/spthy/ku_restated.spthy" restating [learnt] restating_non_redundant [no_kd]  -- over the model's non-redundant traces (its built-in criteria), Tamarin's reading of `KU`
  [apply] tamarin_theory_file "../Spthy/spthy/ku_restated.spthy" restating [learnt, no_kd]  -- over every trace of the registry's attacker, redundant ones included
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/ku_restated.spthy"
  restating [learnt] restating [no_kd]

/-! ## The statements, on each layer

`ku_restated.spthy` has a restriction, so each lemma is stated under it.  The clauses come in
either order. -/

/--
info: ../Spthy/spthy/ku_restated.spthy:9:7: tamarin_theory_file: the lemma `no_kd` names `KD`, which no rule logs as an action, as in Tamarin, so that no trace has it: it is read with `F` in place of its atoms
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/ku_restated.spthy"
  restating_non_redundant [no_kd] restating [learnt]

namespace KURestated

/-- The exists-trace lemma on `KU`, over every trace, under the restriction. -/
example : Lemmas.learnt = TraceFormula.Sat registry (TraceFormula.admitted restrictions
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
      (.and (.action (.ProtoAction .Sec [.metaVar ⟨0⟩]) ⟨0⟩)
        (.action (.KU (.metaVar ⟨0⟩)) ⟨1⟩)))))) := rfl

/-! The all-traces lemma on `KD`, over the non-redundant traces, under the restriction: with `F`
for `KD(s) @ #j`, its formula is `T`. -/

/--
info: @[reducible, expose] def Tamalean.Test.Frontend.Restating.KURestated.Lemmas.no_kd : Prop :=
ModuloTheory.HoldsNonRedundantUnder registry restrictions TraceFormula.tt
-/
#guard_msgs in
#print Lemmas.no_kd

/-! The documentation of a restated lemma says its layer and why it is restated. -/

/--
info: `../Spthy/spthy/ku_restated.spthy`, lemma `learnt` (exists-trace), restated over every trace of the registry's attacker, redundant ones included (`restating`), since it mentions `KU`, the attacker's facts as Tamarin's solver splits its knowledge, which no lemma against the textbook attacker mentions, under the restrictions `secret_once`:

Ex s #i #j. Sec(s) @ i & KU(s) @ j
---
info: `../Spthy/spthy/ku_restated.spthy`, lemma `no_kd` (all-traces), restated over the model's non-redundant traces (its built-in criteria), Tamarin's reading of `KU` (`restating_non_redundant`), since it mentions `KD`, the attacker's facts as Tamarin's solver splits its knowledge, which no lemma against the textbook attacker mentions, under the restrictions `secret_once`:

All s #i. Sec(s) @ i ==> not (Ex #j. KD(s) @ j)
-/
#guard_msgs in
open Lean in
run_meta do
  for n in [``Lemmas.learnt, ``Lemmas.no_kd] do
    logInfo m!"{(← findDocString? (← getEnv) n).getD "none"}"

/-- The lemmas against the textbook attacker are the model's statements; the list of `sec_again` has the
`[reuse]` lemma before it, that of `sec_logged` is empty, and the restated lemmas are in no
`.reused` list and have none. -/
example : Lemmas.sec_again.reused = [Lemmas.sec_logged] := rfl
example : Lemmas.sec_logged.reused = [] := rfl
example : ∃ φ, Lemmas.sec_again = model.Holds φ := ⟨_, rfl⟩

open Lean in
run_meta do
  for n in [`Tamalean.Test.Frontend.Restating.KURestated.Lemmas.learnt.reused,
      `Tamalean.Test.Frontend.Restating.KURestated.Lemmas.no_kd.reused] do
    if (← getEnv).contains n then throwError "{n} is declared"

/-- Proved on its layer: a trace of the registry's attacker. -/
theorem learnt : Lemmas.learnt := by
  certify

/-- No trace has the action `KD`. -/
theorem no_kd : Lemmas.no_kd := by
  certify

end KURestated

/-! ## The same lemma on each layer

`err_exists_ku.spthy`'s `twice` is an exists-trace lemma that Tamarin falsifies: its normal
dependency graphs deduce each `KU` fact once.  Over every trace, two `pub` steps for one constant
witness it. -/

namespace EveryTrace

tamarin_theory_file "../Spthy/spthy/err_exists_ku.spthy" restating [twice]

example : ∃ φ, ExistsKU.Lemmas.twice = TraceFormula.Sat ExistsKU.registry φ := ⟨_, rfl⟩

theorem twice : ExistsKU.Lemmas.twice := by
  witness Witness.ofNamed ExistsKU.registry [("pub", [.const "a"]), ("pub", [.const "a"])]

end EveryTrace

namespace NonRedundant

tamarin_theory_file "../Spthy/spthy/err_exists_ku.spthy" restating_non_redundant [twice]

example : ∃ φ, ExistsKU.Lemmas.twice = ModuloTheory.SatNonRedundant ExistsKU.registry φ :=
  ⟨_, rfl⟩

end NonRedundant

/-! `ku_all_traces.spthy`'s `once` is the all-traces counterpart, which Tamarin verifies.  Over the
non-redundant traces it holds, and over every trace the same two steps refute it. -/

namespace EveryTrace

tamarin_theory_file "../Spthy/spthy/ku_all_traces.spthy" restating [once]

theorem not_once : ¬ KUAllTraces.Lemmas.once := by
  witness Witness.ofNamed KUAllTraces.registry [("pub", [.const "a"]), ("pub", [.const "a"])]

end EveryTrace

namespace NonRedundant

tamarin_theory_file "../Spthy/spthy/ku_all_traces.spthy" restating_non_redundant [once]

theorem once : KUAllTraces.Lemmas.once := by
  certify

end NonRedundant

/-! ## A restriction on `KU`

An exists-trace lemma that no clause names, read under a restriction that mentions `KU`, is still
an error: over every trace a trace that is not normal could witness it.  `sent` mentions no `KU`, so
no clause can name it. -/

/--
error: ../Spthy/spthy/err_exists_ku_restriction.spthy:6:7: tamarin_theory_file: the exists-trace lemma `sent` is read under the restriction `once`, which mentions `KU`: Tamarin evaluates `KU` over its normal dependency graphs only, and the statement here is over every trace, so a trace that is not normal could witness it.  State the restriction without `KU`, or the lemma for all traces
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_exists_ku_restriction.spthy"

/-! ## `model.Holds`

The model's statement is against the textbook attacker, so the tactics refuse one on `KU`, and say
where such a lemma is stated; `KD` is no action. -/

namespace Property

tamarin_theory_file "../Spthy/spthy/ku_all_traces.spthy" restating [once]

open KUAllTraces

/--
error: certify: the bridge from the model `Tamalean.Test.Frontend.Restating.Property.KUAllTraces.model` to the traces the tactics refute (`Tamalean.Test.Frontend.Restating.Property.KUAllTraces.model_holds_iff`) does not take this lemma: its formula mentions `KU`.
State the lemma over the model's split attacker: over its non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over every trace (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : model.Holds (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  certify

/--
error: `KD` is no action: no rule logs it, as in Tamarin, so `KD(t) @ #i` holds at no position; write the formula without it
-/
#guard_msgs in
example : Prop := model.Holds (tamarinFormula All x #i #j. Sec(x) @ #i & KD(x) @ #j ==> #i = #j)

/-- Written out, the formula from `tamarinFormula` is the lemma the reader restates. -/
example : Lemmas.once = TraceFormula.Holds registry
    (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := rfl

end Property

end Tamalean.Test.Frontend.Restating
