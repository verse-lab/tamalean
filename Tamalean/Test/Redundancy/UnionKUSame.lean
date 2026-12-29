module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.Multiset
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.Multiset
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# A false `[reuse]` lemma on unions: the model of tamarin-prover #1009 and tamarin-rs #59

`spthy/union_ku_same.spthy` has no protocol rules, only the attacker, under `builtins: multiset`,
and five lemmas on `KU`, in this order:

    C_before: All #i. KU('x' ++ 'y' ++ 'z') @ #i ==> Ex #j. KU('x' ++ 'y') @ #j & #j < #i
    B_before: Ex #i. KU('x' ++ 'y' ++ 'z') @ #i & not (Ex #j. KU('x' ++ 'y') @ #j & #j < #i)
    A [reuse]: All x y #i. KU(x ++ y) @ #i ==> Ex #j. KU(x) @ #j & #j < #i
    C_after:  the formula of C_before
    B_after:  the formula of B_before

`C_before` and `C_after` are false and `B_before` and `B_after` are satisfied: the attacker can
build `'x' ++ 'y' ++ 'z'` without ever building `'x' ++ 'y'`, from `'x'`, `'y'` and `'z'`, as
`'x' ++ ('y' ++ 'z')`.  `A` is false: `x` ranges over all messages, unions included, and at
`x = 'x' ++ 'y'`, `y = 'z'` it says what `C_before` says, so it fails on the same trace.

The lemmas mention `KU`, so the command names their layer: the non-redundant traces
(`restating_non_redundant`), Tamarin's reading.  What is checked here:

* the statements: `C_after` is `C_before`, and `B_after` is `B_before`;
* the verdicts, proved by hand: one trace, `built`, which the model's criteria keep (decided by
  evaluation), refutes `C_before` and `A` and satisfies `B_before`;
* what `certify` does on each lemma: it gives no verdict.  On `C_before` its search splits the
  `KU` of the union into the `KU` of its elements, `'x'`, `'y'` and `'z'`, and stops at a leaf
  whose trace, read off its graph, builds the union as it is written, `('x' ++ 'y') ++ 'z'`, from
  a `KU('x' ++ 'y')` the leaf does not have; it builds no attack, since its check of a trace does
  not decide union elements.  It refuses `B_before` before any search, for the same reason.  On
  `A` it warns that the lemma is outside the completeness statements, and stops at a leaf with no
  move.  The same holds for `C_after` and `B_after`;
* the whole file, with `certify_theory`: every lemma is a failed theorem.  The reader restates the
  five lemmas, and a restated lemma reuses nothing, so `C_after` and `B_after` are run without
  `A`.  With the failed `A` seeded by hand (`with_nonredundant`), `certify` proves `C_after`, and
  the theorem depends on `sorryAx` through `A`; `B_after` is refused before any search, with `A`
  as without it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy

tamarin_theory_file "../Spthy/spthy/union_ku_same.spthy"
  restating_non_redundant [C_before, B_before, A, C_after, B_after]

namespace UnionKUSame

open Tamalean.Metatheory Tamalean.Engine

abbrev S := protocolSig
abbrev Term := S.GTerm

/-! ## The statements -/

/-- The formula of `C_before` and `C_after`. -/
def cFormula : TraceFormula S :=
  .allT ⟨0⟩ (.imp
    (.action (.KU (.func Fun.mun [.func Fun.mun [.const "x", .const "y"], .const "z"])) ⟨0⟩)
    (.exT ⟨1⟩ (.and
      (.action (.KU (.func Fun.mun [.const "x", .const "y"])) ⟨1⟩)
      (.tLt ⟨1⟩ ⟨0⟩))))

/-- The formula of `B_before` and `B_after`. -/
def bFormula : TraceFormula S :=
  .exT ⟨0⟩ (.and
    (.action (.KU (.func Fun.mun [.func Fun.mun [.const "x", .const "y"], .const "z"])) ⟨0⟩)
    (.neg (.exT ⟨1⟩ (.and
      (.action (.KU (.func Fun.mun [.const "x", .const "y"])) ⟨1⟩)
      (.tLt ⟨1⟩ ⟨0⟩)))))

/-- The formula of `A`. -/
def aFormula : TraceFormula S :=
  tamarinFormula All x y #i. KU(mun(x, y)) @ #i ==> Ex #j. KU(x) @ #j & #j < #i

example : Lemmas.C_before = ModuloTheory.HoldsNonRedundant registry cFormula := rfl
example : Lemmas.B_before = ModuloTheory.SatNonRedundant registry bFormula := rfl
example : Lemmas.A = ModuloTheory.HoldsNonRedundant registry aFormula := rfl

/-- The lemmas after `A` are those before it. -/
example : Lemmas.C_after = Lemmas.C_before := rfl
example : Lemmas.B_after = Lemmas.B_before := rfl

/-! ## The trace -/

def un (x y : Term) : Term := .func Fun.mun [x, y]

/-- **The attacker builds `'x' ++ 'y' ++ 'z'` as `'x' ++ ('y' ++ 'z')`**, and never
`'x' ++ 'y'`. -/
def built : List (Witness.StepD S) := Witness.ofNamed registry
  [("pub", [.const "x"]), ("pub", [.const "y"]), ("pub", [.const "z"]),
   ("ku_mun", [.const "y", .const "z"]),
   ("ku_mun", [.const "x", un (.const "y") (.const "z")])]

def dtBuilt : GDetailedTrace S := Witness.traceOfD registry built

example : dtBuilt.map (·.lawfulRule.rule.name) = ["pub", "pub", "pub", "ku_mun", "ku_mun"] := by
  decide +kernel

/-- The model's criteria: pairing, the merges, one element out, union elements and fresh
names. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- A trace none of whose steps coerces a pair meets the pairing criterion. -/
private theorem pairing_of_all {dt : GDetailedTrace S}
    (h : dt.all (fun st => !transparentCoerce registry [registryPairingHead] st) = true) :
    pairingCriterion registry [registryPairingHead] dt :=
  fun st hst => noTransparentCoerce_of_kept registry _
    (by simpa using List.all_eq_true.mp h st hst)

/-- **The criteria keep the trace**: it coerces no pair, derives every fact once, and builds
each union after the `KU` of its elements. -/
theorem built_nonRedundant : criteria.NonRedundant dtBuilt :=
  Builtin.nonRedundant_iff_unionFresh.mpr
    ⟨pairing_of_all (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-! ## `C_before` and `C_after`: false

`certify` gives no verdict: the trace it reads off the leaf builds `('x' ++ 'y') ++ 'z'` from a
`KU('x' ++ 'y')` the leaf does not have, and it builds no attack, since its check of a trace does
not decide union elements. -/

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (the trace: the trace read off the leaf's graph is none: step 3 (ku_mun) cannot fire: its premise KU(mun($x, $y)) is not in the state)
-/
#guard_msgs (substring := true) in
example : Lemmas.C_before := by certify

/-- **`C_before` is false**: `built` knows `'x' ++ 'y' ++ 'z'` and never `'x' ++ 'y'`. -/
theorem C_before_false : ¬ Lemmas.C_before :=
  Witness.not_holdsNonRedundant_of_check (by decide +kernel) built_nonRedundant

theorem C_after_false : ¬ Lemmas.C_after := C_before_false

/-! ## `B_before` and `B_after`: satisfied

`certify` refuses the goal before any search: it proves a statement over non-redundant traces by
a trace only with a proof that the criteria keep the trace, which it does not have for union
elements. -/

/--
error: certify: a trace proves a statement over non-redundant traces only with a proof that the criteria keep it, and `certify` has one for the built-in criteria on a model without theory symbols alone (`Builtin.nonRedundant_of_nonRedundantB`): these criteria include union elements (a model over multiset union), which that check does not decide.
-/
#guard_msgs (substring := true) in
example : Lemmas.B_before := by certify

/-- **`B_before` is satisfied**, by `built`. -/
theorem B_before_sat : Lemmas.B_before :=
  Witness.satNonRedundant_of_check (by decide +kernel) built_nonRedundant

theorem B_after_sat : Lemmas.B_after := B_before_sat

/-! ## `A`: false

`certify` warns that the lemma is outside the completeness statements (the witness evaluator
reads no guard of `x`, which occurs only below the union) and stops at a leaf with no move. -/

/--
warning: certify: the lemma `A` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?0` in `∃ ?0 ?1 #0. KU(mun(?0, ?1)) @ #0 ∧ (∀ #1. ¬KU(?0) @ #1 ∨ #1 ≮ #0)`.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (the trace: the trace read off the leaf's graph is none: step 0 (ku_mun) cannot fire: its premise KU(~0) is not in the state)
-/
#guard_msgs (substring := true) in
example : Lemmas.A := by certify

/-- `A` has `C_before` as its instance at `x = 'x' ++ 'y'`, `y = 'z'`, on every trace. -/
private theorem c_of_a {dt : GDetailedTrace S}
    (h : aFormula.evalT registry.theory dt (TraceFormula.dummyTV S) TraceFormula.dummyIV) :
    cFormula.evalT registry.theory dt (TraceFormula.dummyTV S) TraceFormula.dummyIV := by
  simp only [aFormula, cFormula, TraceFormula.evalT] at h ⊢
  intro k hk
  obtain ⟨k₁, h₁, h₂⟩ := h (un (.const "x") (.const "y")) trivial (.const "z") trivial k
    (by convert hk using 1; decide +kernel)
  exact ⟨k₁, by convert h₁ using 1; decide +kernel, h₂⟩

/-- **`A` is false**: its instance `C_before` is. -/
theorem A_false : ¬ Lemmas.A := fun h =>
  C_before_false fun dt hv hn => c_of_a (h dt hv hn)

/--
info: 'Tamalean.Test.Redundancy.UnionKUSame.A_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms A_false

/--
info: 'Tamalean.Test.Redundancy.UnionKUSame.B_before_sat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms B_before_sat

end UnionKUSame

/-! ## The whole file

`certify_theory` runs `certify` on each lemma in the order of the file.  Every lemma is a failed
theorem, with `certify`'s error and Lean's `sorry`.  The reader restates the five lemmas, and a
restated lemma reuses nothing (it is in no `Lemmas.l.reused` list), so `C_after` and `B_after` run
without `A` and fail as `C_before` and `B_before` do.

Then, by hand, the failed `A` seeded into `C_after` (`with_nonredundant`), as Tamarin reuses a
`[reuse]` lemma whatever the outcome of its proof: `certify` warns that the reused lemma's universal
binds `x` and `y` below the union, and proves `C_after` with it.  The theorem has no `sorry` of its
own and depends on `sorryAx` through `A`.  `B_after` is refused before any search, with `A` as
without it.  The command runs in a `run_cmd` that checks this and then sets the environment back,
so that no `sorry` stays for the axiom gate. -/

/--
info: Try this:
  [apply] namespace UnionKUSame.Proofs
  theorem C_before : Lemmas.C_before := by
    certify
  theorem B_before : Lemmas.B_before := by
    certify
  theorem A : Lemmas.A := by
    certify
  theorem C_after : Lemmas.C_after := by
    certify
  theorem B_after : Lemmas.B_after := by
    certify
  end UnionKUSame.Proofs
---
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (the trace: the trace read off the leaf's graph is none: step 3 (ku_mun) cannot fire: its premise KU(mun($x, $y)) is not in the state)
  the conditions on the leaf's constraints hold, and the trace read off its graph is none: a case the conditions do not cover
  outside the scope the solved check is designed for: the model has an equational builtin; the criteria are not the four built-in ones
the search stopped here, at the first leaf with no move left: no plan closes the goal then, and the search does not explore the cases after this leaf
no attack is built: the kernel's check of a trace does not decide these criteria (these criteria include union elements (a model over multiset union), which that check does not decide), and the bridge, which would take a trace of the model to the traces they keep, does not apply (its formula mentions `KU`)
path from the goal (1 step):
  1. split KU(mun(mun($x, $y), $z)) at #0 into its components' KU, earlier
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #2  KU($x)
    ⤷ before #0
■ #3  KU($y)
    ⤷ before #0
■ #4  KU($z)
    ⤷ before #0
■ #0  KU(mun(mun($x, $y), $z))
constraints: (∀#1. (¬KU(mun($x, $y)) @ #1 ∨ #1 ≮ #0))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
---
error: certify: a trace proves a statement over non-redundant traces only with a proof that the criteria keep it, and `certify` has one for the built-in criteria on a model without theory symbols alone (`Builtin.nonRedundant_of_nonRedundantB`): these criteria include union elements (a model over multiset union), which that check does not decide.  Nor does the bridge to the traces any criteria keep apply, which needs no such proof: its formula mentions `KU`.
Over every trace a trace suffices (`ModuloTheory.Sat registry φ`, `¬ ModuloTheory.Holds registry φ`); or prove in Lean that the criteria keep the trace (`Witness.satNonRedundant_of_check`, `Witness.not_holdsNonRedundant_of_check`).
---
warning: certify: the lemma `A` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?0` in `∃ ?0 ?1 #0. KU(mun(?0, ?1)) @ #0 ∧ (∀ #1. ¬KU(?0) @ #1 ∨ #1 ≮ #0)`.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (the trace: the trace read off the leaf's graph is none: step 0 (ku_mun) cannot fire: its premise KU(~0) is not in the state)
  the conditions on the leaf's constraints hold, and the trace read off its graph is none: a case the conditions do not cover
  outside the scope the solved check is designed for: the model has an equational builtin; the criteria are not the four built-in ones
the search stopped here, at the first leaf with no move left: no plan closes the goal then, and the search does not explore the cases after this leaf
no attack is built: the kernel's check of a trace does not decide these criteria (these criteria include union elements (a model over multiset union), which that check does not decide), and the bridge, which would take a trace of the model to the traces they keep, does not apply (its formula mentions `KU`)
the lemma `A` is outside the completeness statements, as the warning before the search says: the witness evaluator does not decide its negation: it reads no guard of `?0` in `∃ ?0 ?1 #0. KU(mun(?0, ?1)) @ #0 ∧ (∀ #1. ¬KU(?0) @ #1 ∨ #1 ≮ #0)`
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  KU(mun(?0, ?1))
constraints: (∀#1. (¬KU(?0) @ #1 ∨ #1 ≮ #0))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
---
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (the trace: the trace read off the leaf's graph is none: step 3 (ku_mun) cannot fire: its premise KU(mun($x, $y)) is not in the state)
  the conditions on the leaf's constraints hold, and the trace read off its graph is none: a case the conditions do not cover
  outside the scope the solved check is designed for: the model has an equational builtin; the criteria are not the four built-in ones
the search stopped here, at the first leaf with no move left: no plan closes the goal then, and the search does not explore the cases after this leaf
no attack is built: the kernel's check of a trace does not decide these criteria (these criteria include union elements (a model over multiset union), which that check does not decide), and the bridge, which would take a trace of the model to the traces they keep, does not apply (its formula mentions `KU`)
path from the goal (1 step):
  1. split KU(mun(mun($x, $y), $z)) at #0 into its components' KU, earlier
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #2  KU($x)
    ⤷ before #0
■ #3  KU($y)
    ⤷ before #0
■ #4  KU($z)
    ⤷ before #0
■ #0  KU(mun(mun($x, $y), $z))
constraints: (∀#1. (¬KU(mun($x, $y)) @ #1 ∨ #1 ≮ #0))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
---
error: certify: a trace proves a statement over non-redundant traces only with a proof that the criteria keep it, and `certify` has one for the built-in criteria on a model without theory symbols alone (`Builtin.nonRedundant_of_nonRedundantB`): these criteria include union elements (a model over multiset union), which that check does not decide.  Nor does the bridge to the traces any criteria keep apply, which needs no such proof: its formula mentions `KU`.
Over every trace a trace suffices (`ModuloTheory.Sat registry φ`, `¬ ModuloTheory.Holds registry φ`); or prove in Lean that the criteria keep the trace (`Witness.satNonRedundant_of_check`, `Witness.not_holdsNonRedundant_of_check`).
---
warning: certify: the lemma `C_after` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator reads no guard of `?0` in the universal `∀ ?0 ?1 #2. ¬KU(mun(?0, ?1)) @ #2 ∨ (∃ #3. KU(?0) @ #3 ∧ #3 < #2)` of a reused lemma: it needs an action in which `?0` occurs below no symbol at which the theory is not argument-wise, or an equation whose other side is fixed further out.
- the universal `∀ ?0 ?1 #2. ¬KU(mun(?0, ?1)) @ #2 ∨ (∃ #3. KU(?0) @ #3 ∧ #3 < #2)` of a reused lemma binds `?0` and `?1` below multiset union `mun` in `KU(mun(?0, ?1))`, the first of its guards that mentions them: the search matches a universal's guards one at a time, in this order, and a match below multiset union `mun` can bind `?0` and `?1` to other values than a later guard needs.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: a trace proves a statement over non-redundant traces only with a proof that the criteria keep it, and `certify` has one for the built-in criteria on a model without theory symbols alone (`Builtin.nonRedundant_of_nonRedundantB`): these criteria include union elements (a model over multiset union), which that check does not decide.  Nor does the bridge to the traces any criteria keep apply, which needs no such proof: its formula mentions `KU`.
Over every trace a trace suffices (`ModuloTheory.Sat registry φ`, `¬ ModuloTheory.Holds registry φ`); or prove in Lean that the criteria keep the trace (`Witness.satNonRedundant_of_check`, `Witness.not_holdsNonRedundant_of_check`).
-/
#guard_msgs in
run_cmd do
  let env ← Lean.getEnv
  Lean.Elab.Command.elabCommand (← `(command| certify_theory $(Lean.mkIdent `UnionKUSame)))
  let proofs := `Tamalean.Test.Redundancy.UnionKUSame.Proofs
  for l in [`C_before, `B_before, `A, `C_after, `B_after] do
    let some c := (← Lean.getEnv).find? (proofs ++ l) | throwError "`{l}` has no theorem"
    unless (c.value? (allowOpaque := true)).any (·.hasSyntheticSorry) do
      throwError "`{l}` is proved"
  let info := Lean.SourceInfo.fromRef (← Lean.getRef)
  for cmd in ["theorem UnionKUSame.Proofs.C_after_with_A : UnionKUSame.Lemmas.C_after := by\n  \
      certify with_nonredundant \
      [Tamalean.Engine.ReusableLemma.ofHoldsNonRedundant UnionKUSame.Proofs.A]",
    "theorem UnionKUSame.Proofs.B_after_with_A : UnionKUSame.Lemmas.B_after := by\n  \
      certify with_nonredundant \
      [Tamalean.Engine.ReusableLemma.ofHoldsNonRedundant UnionKUSame.Proofs.A]"] do
    match Lean.Parser.runParserCategory (← Lean.getEnv) `command cmd with
    | .error e => throwError "could not read the command\n{cmd}\nerror: {e}"
    | .ok stx =>
      try Lean.Elab.Command.elabCommand (Tamalean.Engine.Frontend.Spthy.withInfo info stx)
      catch e => Lean.logError e.toMessageData
  let thm := proofs ++ `C_after_with_A
  let some c := (← Lean.getEnv).find? thm | throwError "`C_after_with_A` has no theorem"
  if (c.value? (allowOpaque := true)).any (·.hasSyntheticSorry) then
    throwError "`C_after_with_A` is not proved"
  unless (← Lean.collectAxioms thm (onUnresolved := .interactive)).contains ``sorryAx do
    throwError "`C_after_with_A` does not use `A`"
  let some c := (← Lean.getEnv).find? (proofs ++ `B_after_with_A)
    | throwError "`B_after_with_A` has no theorem"
  unless (c.value? (allowOpaque := true)).any (·.hasSyntheticSorry) do
    throwError "`B_after_with_A` is proved"
  Lean.setEnv env

end Tamalean.Test.Redundancy
