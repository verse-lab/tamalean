module

public import Lean.Meta.Native
public import Lean.Meta.Sorry
public import Lean.Meta.Tactic.Util
public meta import Lean.Meta.Native
public meta import Lean.Meta.Sorry
public meta import Lean.Meta.Tactic.Util

/-!
# `tamalean.check`: who checks what untrusted code computed

The search and the unfolding of a source table run compiled and are not trusted: what they hand
up, a plan, a trace or a table, comes with a check whose soundness is proved.  The option
`tamalean.check` says who runs that check: the kernel, compiled code, or nobody.  It is declared
here, below the tactics (`RefutationInteractive.lean`), the commands that emit source tables
(`SourceTables.lean`) and the front ends (`TamarinFrontend.lean`), which all read it.
-/

public meta section

/-- **Who checks the search's answer and the tables**: `"kernel"` (the default), `"native"` or
`"none"`.  It applies where a goal is closed by what the search found: `certify` (with
`by_induction`, with `with [...]`, and the trace of an exists-trace lemma), `certify_all_traces`,
`certify_leaf`, and the plans of `close_suffix`, `saturate`, `refute`, `chase` when it closes the
leaf, and `rclose`.  It applies too to the checks of the tables that untrusted code computes and
that `source_table` and the front ends (`tamarin_theory`, `tamarin_theory_file`) emit: each
entry's plan check (`T.entry<k>_checks`), the cases a table with seeds writes out (`T_cases_eq`),
and the checks of a model's exposure tables (`<registry>_exposureTable_valid`,
`<registry>_headTable_valid`, `<registry>_headTable_argwise`).  A table's statements are the same
in every mode; only their proofs differ.  The option is read where the command runs, so
`set_option tamalean.check "native" in tamarin_theory_file …` and a `set_option` for the whole
file both reach the tables the command emits.  The search is the same in every mode; the modes are
there to measure each part of the work by changing one option (`tamalean.timePhases` logs the
time of each), and `"native"` to prove what the kernel takes too long to check.

* `"kernel"`: the search settles its plan (`CriteriaData.settle`), and the kernel checks it, in
  pieces where it is large (`tamalean.kernelPieceNodes`), and checks a trace by evaluation.  The
  kernel evaluates a table's checks.
  Trusted: Lean's kernel, with the axioms `propext`, `Classical.choice` and `Quot.sound`.
* `"native"`: the search hands up its plan as it found it, not settled, and compiled code checks
  the whole plan at once, as `native_decide` does (`Lean.Meta.nativeEqTrue`): the proof is the
  same soundness theorem applied to the checker's result, which an axiom records.  A trace is
  checked so too, and so is each check of a table.  Trusted besides: Lean's compiler, and the
  axiom `native_decide` adds for each use (`…._native.native_decide.ax_…`, the counterpart of
  `Lean.ofReduceBool` in earlier Lean).  It logs no warning: setting the option says that the
  user trusts the compiler, and `#print axioms` shows the axiom.
* `"none"`: the search runs, its plan neither settled nor encoded, and where it finds a plan or a
  trace the goal is closed with `sorry`, so Lean warns that the declaration uses `sorry`.  Each
  check of a table is proved by `sorry` too, with the same warning.  It proves nothing.

`"native"` is used under `Tamalean/Examples/Native/` only, the folder of every proof that rests
on the compiler: its examples on MinimalPSK, and every proof and table of the WireGuard example
(`Examples/Native/WireGuard/`), since the kernel's check of `forward_secrecy`'s plan alone takes
about an hour.  Only that folder's declarations may depend on the axioms it adds
(`scripts/guards/AxiomGate.lean`); `"none"` is used only in its test
(`Test/Tactics/CheckModes.lean`).  CI rejects either option elsewhere.
`check <plan>`, `check_open`, `refute_enter` and a step tactic's single reduction are checked by
the kernel in every mode; a leaf closed in Lean's context, of a plan or of a table's entry, is a
theorem the kernel checks; and so are the front ends' checks of a model's theory, rules and
criteria. -/
register_option tamalean.check : String := {
  defValue := "kernel"
  descr := "who checks the search's answer and the tables' checks: \"kernel\" (default; trusts \
    the kernel), \"native\" (compiled code, as native_decide; trusts the compiler too; the plan \
    is not settled) or \"none\" (no check: the goal, or the table's check, is closed with \
    sorry); for measurements"
}

namespace Tamalean.Core.Refutation.Interactive

open Lean Lean.Meta

/-- **Who checks the search's answer** (`tamalean.check`). -/
inductive CheckMode where
  /-- `"kernel"`: the plan is settled, and the kernel checks it. -/
  | kernel
  /-- `"native"`: the plan is not settled, and compiled code checks it whole. -/
  | native
  /-- `"none"`: nothing is checked, and the goal is closed with `sorry`. -/
  | unchecked
  deriving BEq, Inhabited

/-- The mode `tamalean.check` names; an error for any other value. -/
def checkMode : CoreM CheckMode := do
  match tamalean.check.get (← getOptions) with
  | "kernel" => return .kernel
  | "native" => return .native
  | "none" => return .unchecked
  | other => throwError "tamalean.check: no mode \"{other}\"; the modes are \"kernel\" (the \
      default), \"native\" and \"none\""

/-- **The proof by `sorry` of the goal `g`** (`tamalean.check "none"`): a `sorry` Lean reports, so
that the declaration warns that it uses `sorry`. -/
def admitUnchecked (g : MVarId) : MetaM Unit := do
  g.assign (← mkLabeledSorry (← g.getType) (synthetic := false) (unique := true))

/-- **The proof of `chk = true` under `tamalean.check "native"`**, for `chk` a closed Boolean,
the check of what the search found (`what`: the check of a plan, `checkLeafPlan … = some leaves`
decided, of a trace, or of a table): compiled code evaluates `chk`, as `native_decide` does
(`Lean.Meta.nativeEqTrue`), and the axiom it adds records the result. -/
def nativeTrue (what : String) (chk : Expr) : MetaM Expr := do
  match ← nativeEqTrue `native_decide chk with
  | .success prf => return prf
  | .notTrue =>
      throwError "tamalean.check \"native\": compiled code rejects {what}; this is a bug of the \
        untrusted code that computed it: the kernel would reject it too"

end Tamalean.Core.Refutation.Interactive
