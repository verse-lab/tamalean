module

public import Tamalean.Core
meta import Tamalean.Core

/-!
# `certify_theory`: the lemmas of a `.spthy` file, proved as Tamarin proves the file

`spthy/theory_commands.spthy` has a `[sources]` lemma that Tamarin proves by induction and
reuses (`loop_started`), a lemma that needs it (`stop_started`), an exists-trace lemma with a
trace, a lemma with an attack and an exists-trace lemma with no trace.  `tamarin-prover --prove`
verifies the first three and falsifies the last two.

`certify_theory` offers the commands it elaborates as "Try this", and elaborates exactly those:
the `[sources]` lemma by induction, the table it refines, then the other lemmas in the order of
the file, each with the lemmas Tamarin reuses written out.

* `only [l]` proves `l` and what it needs that no theorem proves yet: the lemmas it reuses, and
  the `[sources]` lemmas with their table;
* a second selection finds the `[sources]` lemma proved and the table there;
* the whole file, with a fuel: each false lemma is reported with its outcome and `certify`'s
  error, and has no theorem;
* in a model with restrictions the `[sources]` lemma, stated under them, refines a table under
  them;
* a theory or a lemma that is not there is an error.
-/

@[expose] public section

namespace Tamalean.Test.Spthy.CertifyTheory

tamarin_theory_file "spthy/theory_commands.spthy"

/--
info: Try this:
  [apply] namespace TheoryCommands.Proofs
  theorem loop_started : Lemmas.loop_started := by
    certify by_induction
  source_table with [loop_started]
  theorem stop_started : Lemmas.stop_started := by
    certify with [Lemmas.loop_started]
  end TheoryCommands.Proofs
-/
#guard_msgs in
certify_theory TheoryCommands only [stop_started]

/-- The commands are elaborated: the theorems are there, without `sorry`. -/
example : TheoryCommands.Lemmas.stop_started := TheoryCommands.Proofs.stop_started

/--
info: 'Tamalean.Test.Spthy.CertifyTheory.TheoryCommands.Proofs.stop_started' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TheoryCommands.Proofs.stop_started

-- A second selection: the `[sources]` lemma has its theorem, and the table is there.
/--
info: Try this:
  [apply] namespace TheoryCommands.Proofs
  -- the table the `[sources]` lemmas refine is there already: `TheoryCommands.registry_refinedTable`
  theorem stop_possible : Lemmas.stop_possible := by
    certify with [Lemmas.loop_started]
  end TheoryCommands.Proofs
-/
#guard_msgs in
certify_theory TheoryCommands only [stop_possible]

namespace Whole

tamarin_theory_file "spthy/theory_commands.spthy"

-- The whole file, with the fuel `50` for every `certify`: the lemma with an attack and the
-- exists-trace lemma with no trace are not proved, and each is reported with its outcome and
-- `certify`'s error.
/--
info: Try this:
  [apply] namespace TheoryCommands.Proofs
  theorem loop_started : Lemmas.loop_started := by
    certify by_induction 50
  source_table with [loop_started]
  theorem stop_started : Lemmas.stop_started := by
    certify 50 with [Lemmas.loop_started]
  theorem stop_possible : Lemmas.stop_possible := by
    certify 50 with [Lemmas.loop_started]
  theorem never_stops : Lemmas.never_stops := by
    certify 50 with [Lemmas.loop_started]
  theorem started_twice : Lemmas.started_twice := by
    certify 50 with [Lemmas.loop_started]
  end TheoryCommands.Proofs
---
error: certify_theory: `never_stops` is not proved (attack found), and no theorem is declared for it:
certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. Start: [Fr(~2)] --[Start(~2)]-> [Loop(~2)]
  2. Stop: [Loop(~2)] --[Stop(~2)]-> [Out(~2)]
---
error: certify_theory: `started_twice` is not proved (no trace), and no theorem is declared for it:
certify: no trace of the textbook attacker satisfies the formula: the search found a proof of its negation against the registry's attacker, which the bridge from the textbook attacker carries over
-/
#guard_msgs in
certify_theory TheoryCommands 50

/-- The lemmas proved have their theorems. -/
example : TheoryCommands.Lemmas.stop_possible := TheoryCommands.Proofs.stop_possible

-- The lemmas not proved have none.
run_cmd do
  for l in [`never_stops, `started_twice] do
    let n := `Tamalean.Test.Spthy.CertifyTheory.Whole.TheoryCommands.Proofs ++ l
    if (← Lean.getEnv).contains n then throwError "`{n}` is declared"

end Whole

/-! A model with restrictions: the `[sources]` lemma is stated under them, and the table it
refines is under them too. -/

tamarin_theory_file "spthy/theory_commands_restricted.spthy"

/--
info: Try this:
  [apply] namespace TheoryCommandsRestricted.Proofs
  theorem loop_started : Lemmas.loop_started := by
    certify by_induction
  source_table with [loop_started]
  theorem stop_started : Lemmas.stop_started := by
    certify with [Lemmas.loop_started]
  end TheoryCommandsRestricted.Proofs
-/
#guard_msgs in
certify_theory TheoryCommandsRestricted

/-- The table is under the model's restrictions. -/
example : TheoryCommandsRestricted.registry_refinedTable.restrictions =
    TheoryCommandsRestricted.restrictions := rfl

/-! Errors: a theory no `tamarin_theory_file` read, and a lemma the theory does not have. -/

/--
error: certify_theory: no theory `Missing` that `tamarin_theory_file` read (here or in an imported module); the theories read: `Tamalean.Test.Spthy.CertifyTheory.TheoryCommandsRestricted`, `Tamalean.Test.Spthy.CertifyTheory.TheoryCommands`, `Tamalean.Test.Spthy.CertifyTheory.Whole.TheoryCommands`
-/
#guard_msgs in
certify_theory Missing

/--
error: certify_theory: the theory `Tamalean.Test.Spthy.CertifyTheory.TheoryCommands` has no lemma `stop_finished`; its lemmas: `loop_started`, `stop_started`, `stop_possible`, `never_stops`, `started_twice`
-/
#guard_msgs in
certify_theory TheoryCommands only [stop_finished]

end Tamalean.Test.Spthy.CertifyTheory
