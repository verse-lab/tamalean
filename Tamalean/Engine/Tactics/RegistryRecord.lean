module

public import Tamalean.Engine.Tactics.LeafAutomation
public import Tamalean.Engine.Search.PlanEncoding
public meta import Tamalean.Engine.Tactics.LeafAutomation
public meta import Tamalean.Engine.Search.PlanEncoding

/-!
# What `certify` evaluates once per model

`certify` turns the search's answers into terms.  The search names a symbol by its position in one
of four tables of the registry: the function symbols of its signature, its fact symbols
(`factSyms`), its action symbols (`actionSyms`) and its rules.  The tactic turns the position into
the table's entry, which the kernel evaluates (`Interactive.symAt`).  Every leaf that Lean's
automation closes also gets the same facts about the registry (`Leaf.registryFacts`,
`Leaf.theoryFacts`), which the kernel evaluates too.  Each lemma of a model asks for the same
entries and the same facts, and the kernel evaluation of a table costs some tens of milliseconds
on the Diffie–Hellman model: a third of what `certify` spends building the proof of a small lemma.

**The record.**  `recordRegistry` evaluates the four tables and the facts once, and
`record_registry r` stores them in the environment extension `registryRecordExt`, under the name
of the registry `r`.  The `tamarin_theory` frontend records every registry it defines, so a lemma
about a model finds the record in the file that imports the model, and the first `certify` call
in a file is as fast as the later ones.

**Why a record cannot be stale or wrong.**
* A record is found only for a registry that is a constant, and only under that constant's name.
  A constant cannot be redefined in an environment, so the record describes the registry the goal
  names.
* The records live in the environment, not in a cache of the process.  A file that is elaborated
  again starts from an environment in which the registry's definition and its record were made
  together, and a module that changes gets a new record when it is built again.
* The facts depend on the criteria the leaf was entered over and on the instances they are read
  from (`RegistryEvidence`, `ReductionEvidence` and its soundness, `Leaf.LeafTheory`), which a file
  can override with a local instance.  The record keeps the criteria and the instances it
  computed the facts with (`factsKey`), and a goal whose criteria or instances differ computes its
  facts as before.

The record holds terms the kernel computed, and the tactics put them into the proof as they put
the kernel's answers in without the record.  The kernel checks the proof in either case, so a
record can make a tactic fail but never make a proof wrong.
-/

public meta section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Interactive

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open Tamalean.Engine Tamalean.Engine.Refutation.Checker

private unsafe def evalStringsImpl (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) e

/-- Evaluate a `List String` term with the compiled code, for data the frontend and the commands
read back (the names of rules, of a criteria's forbidden patterns). -/
@[implemented_by evalStringsImpl]
opaque evalStrings (e : Expr) : MetaM (List String)

/-- The term of the symbol table `tag` of `registry` over the signature `sig` and its destructors
`inst` (`registrySigInst`), with `carrier` the registry's normalizer (`carrierE`): `0` the function
symbols of the signature, `1` the fact symbols (`factSyms`), `2` the action symbols
(`actionSyms`), `3` the rules.  `symAt` names the tables by these tags. -/
def symbolTableE (sig inst registry carrier : Expr) (tag : Nat) : Expr :=
  let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature)
    (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
  match tag with
  | 0 => mkApp (mkConst ``GTermSignature.funSymbols) tsig
  | 1 => mkAppN (mkConst ``Checker.factSyms) #[sig, inst, registry, carrier]
  | 2 => mkAppN (mkConst ``Checker.actionSyms) #[sig, inst, registry, carrier]
  | _ => mkApp3 (mkConst ``GRuleRegistry.rules) sig inst registry

/-- What the tactics need to know about one registry, evaluated once (`recordRegistry`). -/
structure RegistryRecord where
  /-- The name of the registry, a constant. -/
  registry : Name
  /-- For each tag of `symbolTableE`, the entries of the table as the kernel evaluates them, in
  order; `none` if the kernel's evaluation of the table gets stuck. -/
  tables : Array (Option (Array Expr))
  /-- The criteria of the registry's `HasRedundancyCriteria` instance (`modelCriteria?`) and the
  instances `facts` were computed with (`factsKey`); empty if the registry has no criteria, and
  then `facts` is empty. -/
  factsKey : Array (Option Expr)
  /-- The facts every leaf over these criteria gets (`Leaf.registryFacts`, then
  `Leaf.theoryFacts`): name, statement, proof. -/
  facts : Array (Name × Expr × Expr)
  /-- The `grind` attributes of the registry's theory, and those of its lemmas on degrees
  (`Leaf.theoryFacts`). -/
  attrs : Array String
  groupAttrs : Array String
  deriving Inhabited

/-- The records of the registries, by the registry's name.  An entry is added when a module
records a registry, and an imported module's entries are read with it. -/
initialize registryRecordExt :
    SimplePersistentEnvExtension RegistryRecord (NameMap RegistryRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m r => m.insert r.registry r
    addImportedFn := fun mods =>
      mods.foldl (fun m rs => rs.foldl (fun m r => m.insert r.registry r) m) {}
  }

/-- The record of `registry`, if `registry` is a constant that has one, or the split registry of a
model, `SplitAttacker.registry model`, that a recorded constant abbreviates: a generated model's
`registry` is `abbrev registry := SplitAttacker.registry model`, which the tactics may unfold. -/
def registryRecord? (registry : Expr) : CoreM (Option RegistryRecord) := do
  let records := registryRecordExt.getState (← getEnv)
  match registry with
  | .const n _ => return records.find? n
  | _ =>
    -- `@SplitAttacker.registry sig inst model`, `inst` the destructors of `sig`
    unless registry.isAppOfArity `Tamalean.Metatheory.SplitAttacker.registry 3 do return none
    let env ← getEnv
    return records.foldl (init := none) fun found n r =>
      found <|> (if (env.find? n).bind (·.value?) == some registry then some r else none)

/-- **What the facts of a leaf over `registry` and the criteria `R` are computed from**: `R`, and
the instances `Leaf.registryFacts` and `Leaf.theoryFacts` read (`RegistryEvidence`,
`ReductionEvidence` and `ReductionEvidenceSound` for `R`, and `Leaf.LeafTheory`), each `none` where
instance search finds none.  Two goals with the same key get the same facts. -/
def factsKey (registry R : Expr) : MetaM (Array (Option Expr)) := do
  let (sig, dInst) ← registrySigInst registry
  let inst? := fun (cls : Expr) => do
    try synthInstance? cls catch _ => pure none
  let E ← inst? (← mkAppMI ``RegistryEvidence #[registry])
  let ev ← inst? (← mkAppM `Tamalean.Metatheory.Refutation.Checker.ReductionEvidence #[R])
  let evs ← match ev with
    | some ev => inst? (← mkAppOptM `Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound
        #[none, none, none, none, some R, some ev])
    | none => pure none
  let leafTheory := `Tamalean.Metatheory.Refutation.Leaf.LeafTheory
  let lt ← if (← getEnv).contains leafTheory then
      inst? (mkApp4 (mkConst leafTheory) sig dInst registry (← carrierE registry))
    else pure none
  return #[some (← instantiateMVars R), E, ev, evs, lt]

/-- The entries of the table `e`, evaluated by the kernel, or `none` if its evaluation gets
stuck. -/
private def tableEntries? (e : Expr) : MetaM (Option (Array Expr)) := do
  try return some (← peelList e) catch _ => return none

/-- **Evaluate what the tactics need to know about the registry `registry`**: its four symbol
tables, and the facts every leaf over its model criteria gets, with the `grind` attributes of its
theory.  The facts are computed as `Leaf.realizeLeaf` computes them for a leaf over these
criteria, in the same order, so that a leaf gets the same hypotheses with or without the record.
A table whose evaluation gets stuck, and facts that cannot be computed, are left out of the
record, so that recording never makes a model fail. -/
def recordRegistry (registry : Name) : MetaM RegistryRecord := do
  let regE := mkConst registry
  let ty ← whnfR (← inferType regE)
  unless ty.isAppOfArity ``GRuleRegistry 2 do
    throwError "record_registry: `{registry}` is no `GRuleRegistry`, it has type{indentExpr ty}"
  let (sig, inst) := (ty.appFn!.appArg!, ty.appArg!)
  let carrier ← carrierE regE
  let tables ← (List.range 4).toArray.mapM fun tag =>
    tableEntries? (symbolTableE sig inst regE carrier tag)
  -- the facts, for the model's criteria; a registry whose facts cannot be computed gets a record
  -- without them, and its leaves compute them as before
  let facts? ← try
      match ← modelCriteria? regE with
      | some R =>
          let (tfacts, attrs, groupAttrs) ← Leaf.theoryFacts sig regE
          let facts := (← Leaf.registryFacts sig regE (some R)) ++ tfacts
          pure (some (← factsKey regE R, facts, attrs, groupAttrs))
      | none => pure none
    catch _ => pure none
  match facts? with
  | some (factsKey, facts, attrs, groupAttrs) =>
      return { registry, tables, factsKey, facts, attrs, groupAttrs }
  | none => return { registry, tables, factsKey := #[], facts := #[], attrs := #[], groupAttrs := #[] }

/-- A cache for the leaf tactics on leaves over `registry` and the criteria `R?` (`none`: over
every trace).  It starts with the record's facts when the registry has a record whose facts were
computed for these criteria and with the instances found now (`factsKey`), and empty otherwise. -/
def leafCacheFor (registry : Expr) (R? : Option Expr) : MetaM Leaf.Cache := do
  let cache ← Leaf.Cache.new
  let some r ← registryRecord? registry | return cache
  let some R := R? | return cache
  if !r.factsKey.isEmpty && r.factsKey == (← factsKey registry R) then
    cache.facts.set (some r.facts)
    cache.attrs.set r.attrs
    cache.groupAttrs.set r.groupAttrs
  return cache

/-- `record_registry r` — evaluate the symbol tables of the registry `r` and the facts every leaf
over its criteria gets, and store them in the environment, so that `certify` and the step
tactics do not evaluate them again for each goal about `r` (`recordRegistry`).  The
`tamarin_theory` frontend records every registry it defines; a registry written by hand can be
recorded with this command, after its instances (`HasRedundancyCriteria`, `RegistryEvidence`,
`Leaf.LeafTheory`).  A registry that is recorded again gets the new record. -/
syntax (name := recordRegistryStx) "record_registry " ident : command

elab_rules : command
  | `(command| record_registry $id:ident) => do
      let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let r ← liftTermElabM <| recordRegistry n
      modifyEnv (registryRecordExt.addEntry · r)

end Tamalean.Engine.Refutation.Interactive
