module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory

/-!
# `tamalean.timing`: the outcome and the time of each command

With `set_option tamalean.timing "text"`, `tamarin_theory_file`, `certify`, `certify_all_traces`
and `source_table` each log one line when they are done: what they worked on, the outcome and the
milliseconds; with `"json"` the line is one JSON object.  The model is
`spthy/theory_commands.spthy`, whose lemmas Tamarin verifies or falsifies as `certify` does here:

* `tamarin_theory_file`: `read`, or `rejected` with the reader's error;
* `certify`: `proved`; `attack found` for an all-traces lemma with an attack; `no trace` for an
  exists-trace lemma no trace satisfies; `no verdict` for any other failure (here, out of fuel);
  each failure with the first line of its error; the outcome is read off the error's text, which
  is compared with the verdicts' texts (`failureOutcome`, tested on its own below);
* `certify_all_traces`: `proved`;
* `source_table`: `made`, or `failed` with its error; `source_table with [...]` gives the table it
  made as `declaration`;
* a line in JSON, and an unknown form, which is an error;
* `tamalean.timingFile`: each line is appended to a file at once, with a line when the command
  starts, under the same `name`.

The milliseconds change from run to run, so the tests check each line up to them
(`substring := true`), and the file's lines with the milliseconds hidden.
-/

@[expose] public section

namespace Tamalean.Test.Spthy.Timing

set_option tamalean.timing "text"

/--
info: tamarin_theory_file: `spthy/theory_commands.spthy`: read in
-/
#guard_msgs (substring := true) in
tamarin_theory_file "spthy/theory_commands.spthy"

/--
info: tamarin_theory_file: `spthy/err_predicate.spthy`: rejected in
-/
#guard_msgs (substring := true) in
tamarin_theory_file "spthy/err_predicate.spthy"

/-- The lines of the file `path`, with the milliseconds hidden, and the file removed. -/
def linesOf (path : String) : IO (Array String) := do
  let ls ← IO.FS.lines path
  IO.FS.removeFile path
  return ls.map fun l => match l.splitOn "\"ms\":" with
    | [a, b] => a ++ "\"ms\":_" ++ String.ofList (b.toList.dropWhile Char.isDigit)
    | _ => l

namespace TheoryCommands

/--
info: certify: `Tamalean.Test.Spthy.Timing.TheoryCommands.loop_started`: proved in
-/
#guard_msgs (substring := true) in
theorem loop_started : Lemmas.loop_started := by certify by_induction

run_cmd do
  try IO.FS.removeFile ".lake/timing-test.jsonl" catch _ => pure ()

set_option tamalean.timing "" in
set_option tamalean.timingFile ".lake/timing-test.jsonl" in
#guard_msgs in
source_table with [loop_started]

/--
info: {"command":"source_table","event":"start","name":"the refined table"}
{"command":"source_table","declaration":"Tamalean.Test.Spthy.Timing.TheoryCommands.registry_refinedTable","ms":_,"name":"the refined table","outcome":"made"}
-/
#guard_msgs in
#eval show IO Unit from do
  for l in ← linesOf ".lake/timing-test.jsonl" do IO.println l

#guard Tamalean.Engine.Timing.Line.text
    { command := "source_table", name := "the refined table", declaration? := some "T",
      outcome := "made", ms := 1 } ==
  "source_table: `the refined table` (declaration `T`): made in 1 ms"

-- A second table under the same name fails.
/--
info: source_table: `the refined table`: failed in
-/
#guard_msgs (substring := true) in
source_table with [loop_started]

/--
info: certify: `Tamalean.Test.Spthy.Timing.TheoryCommands._example`: attack found in
-/
#guard_msgs (substring := true) in
example : Lemmas.never_stops := by certify

/--
info: certify: `Tamalean.Test.Spthy.Timing.TheoryCommands._example`: no trace in
-/
#guard_msgs (substring := true) in
example : Lemmas.started_twice := by certify

/--
info: certify: `Tamalean.Test.Spthy.Timing.TheoryCommands._example`: no verdict in
-/
#guard_msgs (substring := true) in
example : Lemmas.stop_started := by certify 1

/--
info: certify_all_traces: `Tamalean.Test.Spthy.Timing.TheoryCommands.stop_started_all_traces`: proved in
-/
#guard_msgs (substring := true) in
theorem stop_started_all_traces : Lemmas.stop_started := by
  certify_all_traces with [Lemmas.loop_started]

/--
info: {"command":"certify","lemma":"stop_started","ms":
-/
#guard_msgs (substring := true) in
set_option tamalean.timing "json" in
theorem stop_started : Lemmas.stop_started := by certify with [Lemmas.loop_started]

/--
error: tamalean.timing: no form "xml"; the forms are "text" (for a person) and "json" (for a script)
-/
#guard_msgs in
set_option tamalean.timing "xml" in
example : Lemmas.stop_possible := by certify

/-! **The outcome of an error** (`failureOutcome`): after the lines that name a part and the
tactic's name, the error is compared with the texts of `certify`'s verdicts, exactly.  The
message "no non-redundant trace satisfies the formula: … That says nothing about every trace …"
starts as a verdict's and goes on: it is no verdict. -/

section
open Tamalean.Engine.Refutation.Interactive

#guard failureOutcome s!"certify: {Verdicts.noNonRedundantTraceSatisfies}" == "no trace"

#guard failureOutcome s!"certify: {Verdicts.noNonRedundantTraceSatisfies}.  That says nothing \
  about every trace: the bridge to non-redundant traces does not apply (a reason), so a redundant \
  trace may still satisfy the formula.  A trace can be supplied with `witness w`." == "no verdict"

#guard failureOutcome s!"certify: conjunct 2 of 2:\ncertify: {Verdicts.lemmaHolds}" == "no trace"

#guard failureOutcome s!"certify by_induction: step case 1 of 2:\ncertify_all_traces: \
  {Verdicts.lemmaFalse} the kernel checked that it is a trace of the model that violates the \
  lemma\nattack trace (1 steps; ~n is a fresh name, $c a public name):\n  0. …" == "attack found"

end

/-! **The file.**  Each line is appended at once, in JSON where `tamalean.timing` is not set, and
so is a line when a command starts. -/

run_cmd do
  try IO.FS.removeFile ".lake/timing-test.jsonl" catch _ => pure ()

set_option tamalean.timing "" in
set_option tamalean.timingFile ".lake/timing-test.jsonl" in
#guard_msgs in
theorem stop_possible : Lemmas.stop_possible := by certify with [Lemmas.loop_started]

/--
info: {"command":"certify","event":"start","lemma":"stop_possible","name":"Tamalean.Test.Spthy.Timing.TheoryCommands.stop_possible"}
{"command":"certify","lemma":"stop_possible","ms":_,"name":"Tamalean.Test.Spthy.Timing.TheoryCommands.stop_possible","outcome":"proved"}
-/
#guard_msgs in
#eval show IO Unit from do
  for l in ← linesOf ".lake/timing-test.jsonl" do IO.println l

end TheoryCommands

end Tamalean.Test.Spthy.Timing
