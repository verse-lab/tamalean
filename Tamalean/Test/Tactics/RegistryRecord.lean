module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The record of a registry

The `tamarin_theory` frontend records the symbol tables of every registry it defines and the
facts every leaf over its criteria gets (`record_registry`, `RegistryRecord`), so that `certify`
does not evaluate them again for each goal.  These tests check:

* that the frontend records each registry it defines, and that each recorded table is the
  registry's own table, entry by entry, as the kernel decides it;
* that a record is found only under the name of the registry it was made for: two models get
  different records, a registry written by hand gets none until `record_registry` records it, and
  a registry that is no constant gets none;
* that the recorded facts are the facts the leaf tactics compute without the record, and that a
  file that overrides an instance they are read from does not get them;
* that `certify` proves a lemma over a recorded registry.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.RegistryRecordTest

tamarin_theory_file "../Spthy/spthy/two_fresh.spthy"
tamarin_theory_file "../Spthy/spthy/dh_exponent.spthy"

open Lean Meta Elab Command
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive

/-- The record of the registry `e` in one line: the number of entries of each of its tables, and
whether each table is, by the kernel, the list of the recorded entries; or that it has none. -/
meta def describeRecord (e : Expr) : MetaM MessageData := do
  let some r ← registryRecord? e | return m!"{e}: no record"
  let (sig, inst) ← Refutation.Checker.registrySigInst e
  let mut parts : Array MessageData := #[]
  for tables in r.tables, tag in [0:r.tables.size] do
    let some entries := tables | parts := parts.push m!"table {tag} not evaluated"; continue
    let table := symbolTableE sig inst e (← Refutation.Checker.carrierE e) tag
    let ty ← instantiateMVars (← inferType table)
    let lit ← mkListLit ty.appArg! entries.toList
    let same := (Kernel.isDefEq (← getEnv) (← getLCtx) lit table).toOption == some true
    parts := parts.push m!"{entries.size} entries{if same then "" else " (differ)"}"
  return m!"{e}: {MessageData.joinSep parts.toList ", "}; {r.facts.size} facts"

/--
info: TwoFresh.registry: 3 entries, 0 entries, 1 entries, 10 entries; 7 facts
---
info: DHExponent.registry: 8 entries, 1 entries, 3 entries, 22 entries; 16 facts
---
info: TwoFresh.registry.withDestructorConstructions: no record
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo (← describeRecord (mkConst ``TwoFresh.registry))
  logInfo (← describeRecord (mkConst ``DHExponent.registry))
  logInfo (← describeRecord (← mkAppM ``GRuleRegistry.withDestructorConstructions
    #[mkConst ``TwoFresh.registry]))

/-! A registry written by hand gets a record only from `record_registry`, and the record of
another registry is not its: this one has `TwoFresh`'s rules but the last, the protocol's one
rule, so that its tables have one rule fewer and no action. -/

/-- `TwoFresh`'s registry without its last rule. -/
def fewerRules : GRuleRegistry TwoFresh.protocolSig where
  rules := TwoFresh.registry.rules.dropLast

instance : RegistryCarrier fewerRules := .free fewerRules

/--
info: fewerRules: no record
-/
#guard_msgs in
#eval show MetaM Unit from do logInfo (← describeRecord (mkConst ``fewerRules))

record_registry fewerRules

/--
info: fewerRules: 3 entries, 0 entries, 0 entries, 9 entries; 0 facts
-/
#guard_msgs in
#eval show MetaM Unit from do logInfo (← describeRecord (mkConst ``fewerRules))

/-! `record_registry` also declares and compiles the registry's default settling
(`recordSettler`), here with the checks evaluated where they are read (`RegistryEvidence.ofChecks`).
A registry whose settling cannot be compiled, here because its carrier is not, is recorded all the
same, without a settling: its goals compile the settling as they do without one. -/

/-- info: fewerRules.sliceSettler declared: true -/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"fewerRules.sliceSettler declared: {(← getEnv).contains ``fewerRules.sliceSettler}"

/-- `fewerRules` again, with a carrier that is not compiled. -/
def fewerRulesNC : GRuleRegistry TwoFresh.protocolSig where
  rules := TwoFresh.registry.rules.dropLast

noncomputable instance fewerRulesNCCarrier : RegistryCarrier fewerRulesNC := .free fewerRulesNC

/--
trace: [tamalean.settler] Tamalean.Test.Tactics.RegistryRecordTest.fewerRulesNC.sliceSettler is not declared: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'fewerRulesNCCarrier', which is 'noncomputable'
-/
#guard_msgs in
set_option trace.tamalean.settler true in
record_registry fewerRulesNC

/--
info: fewerRulesNC: 3 entries, 0 entries, 0 entries, 9 entries; 0 facts
---
info: fewerRulesNC.sliceSettler declared: false
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo (← describeRecord (mkConst ``fewerRulesNC))
  logInfo m!"fewerRulesNC.sliceSettler declared: \
    {(← getEnv).contains (``fewerRulesNC ++ `sliceSettler)}"

/-! The recorded facts are those `Leaf.registryFacts` and `Leaf.theoryFacts` compute for the model's
criteria, in the same order. -/

/-- info: the recorded facts are the computed ones: true -/
#guard_msgs in
#eval show MetaM Unit from do
  let reg := mkConst ``DHExponent.registry
  let sig := (← Tamalean.Engine.Refutation.Checker.registrySigInst reg).1
  let some r ← registryRecord? reg | throwError "no record"
  let some R ← Tamalean.Engine.Refutation.Checker.modelCriteria? reg | throwError "no criteria"
  let (tfacts, attrs, groupAttrs) ← Tamalean.Engine.Refutation.Leaf.theoryFacts sig reg
  let facts := (← Tamalean.Engine.Refutation.Leaf.registryFacts sig reg (some R)) ++ tfacts
  let same := r.factsKey == (← factsKey reg R) && r.attrs == attrs && r.groupAttrs == groupAttrs &&
    r.facts.size == facts.size &&
    (r.facts.zip facts).all fun ((n, ty, _), (n', ty', _)) => n == n' && ty == ty'
  logInfo m!"the recorded facts are the computed ones: {same}"

/-! A file that overrides one of the instances the facts are read from does not get the record's
facts: here a lemma set that states nothing replaces the theory's, and the leaves' cache starts
empty, so that the leaves compute their facts from the instance in scope. -/

section
local instance (priority := high) noLemmaSet :
    Tamalean.Metatheory.Refutation.Leaf.LeafTheory DHExponent.registry where
  fact := True
  proof := trivial
  attrs := []

/-- info: the leaves start with the record's facts: false -/
#guard_msgs in
#eval show MetaM Unit from do
  let reg := mkConst ``DHExponent.registry
  let some R ← Tamalean.Engine.Refutation.Checker.modelCriteria? reg | throwError "no criteria"
  let cache ← leafCacheFor reg (some R)
  logInfo m!"the leaves start with the record's facts: {(← cache.facts.get).isSome}"
end

/-- info: the leaves start with the record's facts: true -/
#guard_msgs in
#eval show MetaM Unit from do
  let reg := mkConst ``DHExponent.registry
  let some R ← Tamalean.Engine.Refutation.Checker.modelCriteria? reg | throwError "no criteria"
  let cache ← leafCacheFor reg (some R)
  logInfo m!"the leaves start with the record's facts: {(← cache.facts.get).isSome}"

/-! `certify` reads the record, and the kernel checks its proof as before. -/

theorem secret : TwoFresh.Lemmas.secret := by
  certify

end Tamalean.Test.Tactics.RegistryRecordTest
