module

public import Tamalean.Core
public import Tamalean.Examples.Xor.ExposureLaw
public import Tamalean.Examples.DH.PossibilityLaw
public import Tamalean.Test.Sources.MultisetSources
meta import Tamalean.Core
meta import Tamalean.Examples.Xor.ExposureLaw
meta import Tamalean.Examples.DH.PossibilityLaw
meta import Tamalean.Test.Sources.MultisetSources
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The sources an invariant proves, as graph sources

* **The exposure analysis** on LAK06 (`Examples/Xor`): at the reader's challenge `~r0`, logged as
  `KU` at a slot without a node in a context with the step of `initiatereader` that drew it, the
  graph source gives the extraction from that step's own output in front (a `coerce`, a step of
  `initiatereader` that takes the name, the `fr` that generated it, and the receipt of the
  output), and then its own two cases: the step at the `KU`'s slot a `coerce` or a construction
  of `⊕` (whose application can be `~r0`), each with the witness, a step of `initiatereader`
  before it with the name at the site the rule pins fresh.  A term the context pins as no honest
  name, and a slot with a node, get none.
* **The keyed origin** on `dh.spthy`'s base model (`Examples/DH`): `KU(sign(?0, ?1))` has the
  construction of `sign` at the goal, and for each other step that can log it (a `coerce`, a
  construction of `exp`, `mult` or `inv`) the step of each rule that sends a signature
  (`Alice_recvAndSend`, `Bob_recvAndSend`) and a construction before it.
* **The possibility analysis** of Diffie–Hellman keys keeps the invariant of the completeness
  statements, whatever the model, since it gives no case (`keyGraphSource_keepsInvariant`); on
  `dh.spthy`'s base model, in the form `certify` reads, the scope admits it as a graph source
  (`GraphScope`) with its certificate over the traces the model's criteria keep
  (`SourcesCertified`).
* **For the criteria's traces**, which `certify` reads (`DefaultGraphSourcesUnderCriteria`): the
  same sources without the constructions at the theory's symbols at the goal, which normal
  construction rules out there: on LAK06 no case of `⊕`, on `dh.spthy` none of `exp`, `mult` and
  `inv`.  Their certificates follow from those over every trace
  (`GraphSource.ExtendsOn.of_union`), the model checking that the constructions left out are at
  the theory's symbols (`stepsAreTheoryConstructions`).
* **A step without actions in a case**: on `dh.spthy`, the exposure analysis's witness for a name
  `Alice_send` took is a step of `Alice_send`, which logs no action and has no edge or chain from
  its slot.  It neither reads nor concludes a `KD`, so the invariant asks nothing of it
  (`Invariant.followed`).
* **The exposure analysis keeps the invariant of the completeness statements**
  (`Exposure.graphSource_keepsInvariant`), on LAK06 and on `dh.spthy`'s base model, in the form
  `certify` reads and over every trace, and on a model over multiset union that the frontend reads
  (`multiset_secrecy.spthy`): each case, with the goal behind it, is built of parts that fit
  (`CasePart`), on registries whose rules pass the shape tests, whose tables are the analysis's,
  and whose witnesses log an action or read no `KD` (`Exposure.witnessesFollowedB`).  On the
  multiset model the scope admits it as a graph source, with its certificate.
* **With the extraction from a name's own outputs in front**, LAK06's graph sources keep the
  invariant too (`TheoryExtraction.withOwnOutputs_keepsInvariant`): each case in front is built
  of parts that fit, the edge from the output into its receipt and the chain from the receipt
  into the `coerce` among them; the scope admits them in the form `certify` reads.
* **The keyed origin keeps the invariant** on `dh.spthy`'s base model
  (`KeyedOrigin.graphSource_keepsInvariant`): its keyed term passes the shape tests, its senders
  log actions (`KeyedOrigin.sendersFollowedB`), and its receipt's edge joins identical facts
  (`KeyedOrigin.directEdgesJoinB`).  So the scope admits all three of the model's graph sources
  in the form `certify` reads, with the certificate `certify` reads, and all three keep the
  invariant over every trace.
* The certificates' axioms, and those of the sources keeping the invariant.
-/

public section

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

namespace Tamalean.Test.Sources.InvariantGraphSources

/-! ## The exposure analysis on LAK06 -/

section Xor

open Tamalean.Examples.Xor Tamalean.Examples.Xor.LAK06

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- A step of `initiatereader` at `#0`, which draws `~r0` (`?1`), and `KU(?1)` logged at `#1`,
before it. -/
private def ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst initiatereader fun x => .metaVar x),
   Constraint.observed (.KU (mv 1)) ⟨1⟩]

/-- The cases the model's graph sources give at `KU(?1)` logged at `#1`. -/
private def cases? : Option (List (Supply × Ctx S)) :=
  graphActionCases? registry ExposureLaw.graphSources (Supply.ofCtx ctx) ctx ⟨1⟩ (.KU (mv 1))

/-- The rules of the nodes of a case, in order. -/
private def nodeRules (c : Ctx S) : List String :=
  c.filterMap fun d => match d with
    | .node _ n => some n.rule.rule.name
    | _ => none

-- Three cases: the extraction from the name's own output; a `coerce` at the `KU`'s slot, or a
-- construction of `⊕`, each with the witness, the step of `initiatereader` that output the name,
-- and the `fr` its `Fr` premise is exploited to.
#guard (cases?.map fun cs => cs.map fun c => nodeRules (c.2.take (c.2.length - ctx.length))) ==
  some [["coerce", "initiatereader", "fr", "irecv"], ["coerce", "initiatereader", "fr"],
    ["ku_xor", "initiatereader", "fr"]]

-- The step at the `KU`'s slot is at `#1`, the other steps at new slots above the context's.
#guard (cases?.map fun cs => cs.map fun c =>
    (c.2.take (c.2.length - ctx.length)).filterMap fun d => match d with
      | .node s _ => some s.val
      | _ => none) ==
  some [[1, 2, 6, 3], [1, 2, 5], [1, 2, 5]]

-- The `coerce`'s instance is the name.
#guard (cases?.bind fun cs => cs.head?.map fun c => (c.2.filterMap fun d => match d with
    | .node _ n => if n.rule.rule.name == "coerce" then some n.inst else none
    | _ => none)) == some [[mv 1]]

-- A term the context does not pin as an honest name gets no case: the source declines.
#guard (graphActionCases? registry ExposureLaw.graphSources (Supply.ofCtx ctx) ctx ⟨1⟩
  (.KU (mv 0))).isNone

-- At a slot with a node the graph sources read nothing.
#guard (graphActionCases? registry ExposureLaw.graphSources (Supply.ofCtx ctx) ctx ⟨0⟩
  (.KU (mv 1))).isNone

/-- The model registers the analysis as its graph source, with its certificate. -/
example : DefaultGraphSources.sources (registry := registry) = ExposureLaw.graphSources := rfl

example : CertifiedGraphSources registry ExposureLaw.graphSources := inferInstance

/-- The cases for the criteria's traces at the same goal. -/
private def casesUnder? : Option (List (Supply × Ctx S)) :=
  graphActionCases? registry ExposureLaw.graphSourcesUnderCriteria (Supply.ofCtx ctx) ctx ⟨1⟩
    (.KU (mv 1))

-- For the criteria's traces, no construction of `⊕` at the `KU`'s slot: the extraction, and the
-- `coerce` with the witness.
#guard (casesUnder?.map fun cs => cs.map fun c =>
    nodeRules (c.2.take (c.2.length - ctx.length))) ==
  some [["coerce", "initiatereader", "fr", "irecv"], ["coerce", "initiatereader", "fr"]]

/-- The model registers them for its criteria, with their certificate over the traces the criteria
keep. -/
example : DefaultGraphSourcesUnderCriteria.sources (registry := registry) =
    ExposureLaw.graphSourcesUnderCriteria := rfl

example : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant
    ExposureLaw.graphSourcesUnderCriteria :=
  inferInstance

-- The construction of `⊕` is at a symbol of the theory, which normal construction knows.
#guard stepsAreTheoryConstructions registry
  (Exposure.collapseStep fun f => !registry.theory.argwise f) registryNormalConstruction.inT

/-! ### The exposure analysis keeps the invariant -/

/-- LAK06's rules pass the shape tests of the scope: no destructor, every application at its
arity, no public name with a prime, side conditions that are sort conditions on variables. -/
private theorem xorRulesPass : Search.RulesPass ShapeTest.scope registry :=
  Search.rulesPass_scope ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel)

-- The witnesses, `initiatereader` and `tag1`, log actions, so they are followed wherever they
-- stand.
#guard Exposure.witnessesFollowedB ExposureLaw.table

/-- **The exposure analysis keeps the invariant of the completeness statements on LAK06**
(`GraphSource.KeepsInvariant`), in the form `certify` reads (a `coerce` at the goal) and over
every trace (also a construction of `⊕`, with the equation of the name with `?a ⊕ ?b`): its table
is the analysis's, its witnesses log actions, and the registry has the attacker's rules, sort
conditions on variables as side conditions, and evidence that logs every `KU` premise. -/
example :
    (Exposure.graphSource registry (fun _ => false) ExposureLaw.table).KeepsInvariant registry ∧
      (Exposure.graphSource registry (fun f => !registry.theory.argwise f)
        ExposureLaw.table).KeepsInvariant registry :=
  ⟨Exposure.graphSource_keepsInvariant registry xorRulesPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) _ ExposureLaw.table_valid (by decide),
    Exposure.graphSource_keepsInvariant registry xorRulesPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) _ ExposureLaw.table_valid (by decide)⟩

/-! ### With the extraction from a name's own outputs in front -/

-- The case in front at `KU(~r0)` above: a `coerce` at `#0`, the step of `initiatereader` at `#1`,
-- its `Fr` premise exploited by an `fr`, the receipt of its output at `#2`, the edge `#1 → #2`
-- from the output (`initiatereader`'s conclusion 1) into the receipt, and the chain `#2 → #0`
-- from the receipt's `KD` into the `coerce`'s `KD` premise.  At the use these slots are `#1`,
-- `#2` and `#3`, and the `fr` is at `#6`, with the edge into `initiatereader`'s premise 1.
#guard (cases?.bind fun cs => cs.head?.map fun c =>
    (c.2.take (c.2.length - ctx.length)).filterMap fun d => match d with
      | .edge s k t l => some (s.val, k, t.val, l, "edge")
      | .chain s k t l => some (s.val, k, t.val, l, "chain")
      | _ => none) ==
  some [(6, 0, 2, 1, "edge"), (2, 1, 3, 0, "edge"), (3, 0, 1, 0, "chain")]

/-- **LAK06's graph sources keep the invariant of the completeness statements**, over every
trace and for the criteria's traces: the exposure analysis with the extraction from the name's
own outputs in front (`TheoryExtraction.withOwnOutputs_keepsInvariant`), whose cases are built of
parts that fit, the edge from the output into the receipt and the chain from the receipt into
the `coerce` among them. -/
theorem lak06Sources_keepsInvariant :
    (∀ g ∈ ExposureLaw.graphSources, g.KeepsInvariant registry) ∧
      ∀ g ∈ ExposureLaw.graphSourcesUnderCriteria, g.KeepsInvariant registry := by
  simp only [ExposureLaw.graphSources, ExposureLaw.graphSourcesUnderCriteria, List.mem_singleton,
    forall_eq]
  exact ⟨TheoryExtraction.withOwnOutputs_keepsInvariant registry xorRulesPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) _ _ (Exposure.graphSource_keepsInvariant registry
        xorRulesPass (by decide +kernel) (by decide +kernel) (by decide +kernel) _
        ExposureLaw.table_valid (by decide)) rfl,
    TheoryExtraction.withOwnOutputs_keepsInvariant registry xorRulesPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) _ _ (Exposure.graphSource_keepsInvariant registry
        xorRulesPass (by decide +kernel) (by decide +kernel) (by decide +kernel) _
        ExposureLaw.table_valid (by decide)) rfl⟩

/-- The data of LAK06's criteria, with its graph sources for the criteria's traces. -/
private abbrev lak06Data : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources
    ExposureLaw.graphSourcesUnderCriteria

/-- **So the completeness statements' scope admits LAK06's graph sources in the form `certify`
reads** (`GraphScope`), with the certificate `certify` reads over the traces the criteria keep
(`SourcesCertified`, from `CertifiedGraphSourcesOn`). -/
example : Search.GraphScope registry lak06Data [] ∧
    Search.SourcesCertified registry lak06Data []
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  ⟨⟨fun g hg => .inr (lak06Sources_keepsInvariant.2 g hg)⟩,
    ⟨fun g hg => .inr ((inferInstance : CertifiedGraphSourcesOn registry
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant
      ExposureLaw.graphSourcesUnderCriteria).extendsOn g hg)⟩⟩

end Xor

/-! ## The keyed origin on `dh.spthy`'s base model -/

section DH

open Tamalean.Examples.DH Tamalean.Examples.DH.DH

/-- The rules of the nodes of each case of the signature source, in order. -/
private def keyedRules : List (List String) :=
  (KeyedOrigin.keyedGraphCases baseRegistry SignatureCheck.view true).map fun c =>
    c.filterMap fun d => match d with
      | .node _ n => some n.rule.rule.name
      | _ => none

-- For each step that can log `KU(sign(m, k))` at the goal, the step of each rule that sends a
-- signature, its premises exploited, and the construction of the signature before it; and the
-- construction at the goal.  In front, for the `coerce`, the receipt of an honest output that
-- supplies its `KD` premise by an edge.
#guard keyedRules ==
  [["coerce", "irecv"],
   ["coerce", "Alice_recvAndSend", "isend"], ["coerce", "Bob_recvAndSend", "fr", "isend"],
   ["coerce", "ku_sign"],
   ["ku_exp", "Alice_recvAndSend", "isend"], ["ku_exp", "Bob_recvAndSend", "fr", "isend"],
   ["ku_exp", "ku_sign"],
   ["ku_mult", "Alice_recvAndSend", "isend"], ["ku_mult", "Bob_recvAndSend", "fr", "isend"],
   ["ku_mult", "ku_sign"],
   ["ku_inv", "Alice_recvAndSend", "isend"], ["ku_inv", "Bob_recvAndSend", "fr", "isend"],
   ["ku_inv", "ku_sign"],
   ["ku_sign"]]

/-- The model registers its three sources as graph sources, with their certificate. -/
example : DefaultGraphSources.sources (registry := baseRegistry) = PossibilityLaw.graphSources :=
  rfl

example : CertifiedGraphSources baseRegistry PossibilityLaw.graphSources := inferInstance

-- For the criteria's traces, no construction of `exp`, `mult` or `inv` at the goal.
#guard ((KeyedOrigin.keyedGraphCases baseRegistry SignatureCheck.view false).map fun c =>
    c.filterMap fun d => match d with
      | .node _ n => some n.rule.rule.name
      | _ => none) ==
  [["coerce", "irecv"],
   ["coerce", "Alice_recvAndSend", "isend"], ["coerce", "Bob_recvAndSend", "fr", "isend"],
   ["coerce", "ku_sign"], ["ku_sign"]]

/-- The model registers them for its criteria, with their certificate over the traces the criteria
keep. -/
example : DefaultGraphSourcesUnderCriteria.sources (registry := baseRegistry) =
    PossibilityLaw.graphSourcesUnderCriteria := rfl

example : CertifiedGraphSourcesOn baseRegistry
    (HasRedundancyCriteria.criteria (registry := baseRegistry)).NonRedundant
    PossibilityLaw.graphSourcesUnderCriteria :=
  inferInstance

-- The constructions left out are at the theory's symbols, which do not have `sign`.
#guard stepsAreTheoryConstructions baseRegistry
  (Exposure.collapseStep fun f => !baseRegistry.theory.argwise f)
  baseRegistryDeductionOrder.deduction.normal.inT
#guard stepsAreTheoryConstructions baseRegistry (KeyedOrigin.keyedCollapseStep SignatureCheck.view)
  baseRegistryDeductionOrder.deduction.normal.inT
#guard !baseRegistryDeductionOrder.deduction.normal.inT SignatureCheck.view.sym

/-! ### The exposure analysis's witness: a step without actions, with nothing after it -/

/-- A step of `Alice_send` at `#0`, which draws `~x` (`?5`), and `KU(?5)` logged at `#1`. -/
private def aliceCtx : Ctx protocolSig :=
  [.node ⟨0⟩ (Node.ofSubst Alice_send fun x => .metaVar x),
   Constraint.observed (.KU (.metaVar ⟨5⟩)) ⟨1⟩]

/-- The constraints each case for the criteria's traces adds at `KU(?5)` logged at `#1`. -/
private def aliceCases : List (Ctx protocolSig) :=
  ((graphActionCases? baseRegistry PossibilityLaw.graphSourcesUnderCriteria
      (Supply.ofCtx aliceCtx) aliceCtx ⟨1⟩ (.KU (.metaVar ⟨5⟩))).getD []).map fun c =>
    c.2.take (c.2.length - aliceCtx.length)

/-- The rules of the nodes of `c` that log no action, and, where `kd`, read or conclude a `KD`,
with no edge and no chain from their slot. -/
private def unfollowed (kd : Bool) (c : Ctx protocolSig) : List String :=
  c.filterMap fun d => match d with
    | .node s n =>
        if n.rule.rule.actions.isEmpty &&
            (!kd || DeconstructionFirst.readsKD n.rule.rule ||
              DeconstructionFirst.concludesKD n.rule.rule) &&
            !(c.any fun d => match d with
              | .edge s' .. | .chain s' .. => s' == s
              | _ => false) then
          some n.rule.rule.name
        else none
    | _ => none

-- Two cases, a `coerce` at the `KU`'s slot with a witness before it, a step that outputs the name
-- at a terminal site of the analysis's table: `Alice_send`, which takes it, with the `fr` its `Fr`
-- premise is exploited to; or `Alice_recvAndSend`, with the `isend` its `In` premise is
-- exploited to.
#guard aliceCases.map (fun c => c.filterMap fun d => match d with
    | .node _ n => some n.rule.rule.name
    | _ => none) == [["coerce", "Alice_send", "fr"], ["coerce", "Alice_recvAndSend", "isend"]]

-- The witness `Alice_send` logs no action and has no edge from its slot: every step without
-- actions would need one, but only a step that reads or concludes a `KD` does, and `Alice_send`
-- does neither.
#guard aliceCases.map (unfollowed false) == [["Alice_send"], []]
#guard aliceCases.map (unfollowed true) == [[], []]

-- No case of the keyed origin has such a step: the sender of a signed output is a protocol step,
-- which neither reads nor concludes a `KD`, and the receipt in front supplies the `coerce`'s `KD`
-- premise by an edge.
#guard ((KeyedOrigin.keyedGraphCases baseRegistry SignatureCheck.view false).map
  (unfollowed true)).all (·.isEmpty)

/-- So a step of `Alice_send` is followed in every context. -/
example (C : Ctx protocolSig) (s : TimeMetaId) (θ : TermMetaId → protocolSig.GTermPattern) :
    Refutation.Search.FollowedIn C s (Node.ofSubst Alice_send θ) :=
  .of_noKD (show (DeconstructionFirst.readsKD Alice_send.rule ||
    DeconstructionFirst.concludesKD Alice_send.rule) = false by decide)

open Tamalean.Theories.DHGroup.PossCover in
/-- **The possibility analysis keeps the invariant of the completeness statements**
(`GraphSource.KeepsInvariant`), whatever the model: at `KU` of an honest key it gives no case,
elsewhere it declines (`keyGraphSource`), so there is no case to keep it and none to record a
step, and its goal, `KU(?0)` logged at `#0`, is an action.  So the completeness statements'
scope admits it as a graph source (`GraphScope`); the statement about a `.spthy` lemma asks its
certificate over the traces the criteria keep (`LemmaScope.sourcesCertified`). -/
theorem keyGraphSource_keepsInvariant {S : GProtocolSignature} (registry : GRuleRegistry S)
    [RegistryEvidence registry] (Y : Tamalean.Theories.DHGroup.Symbols S.toGTermSignature)
    (names : List String) :
    (keyGraphSource registry Y names).KeepsInvariant registry :=
  .of_noCases rfl rfl fun u ctx cs h => by
    simp only [keyGraphSource] at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h

open Tamalean.Theories.DHGroup.PossCover in
/-- The possibility analysis on `dh.spthy`'s base model, in the form `certify` reads: the third of
the model's graph sources for its criteria (`PossibilityLaw.graphSourcesUnderCriteria`). -/
private abbrev possibility : GraphSource protocolSig :=
  keyGraphSource baseRegistry PossibilityLaw.view.S PossibilityLaw.names

example : PossibilityLaw.graphSourcesUnderCriteria[2]? = some possibility := rfl

/-- The data of the model's criteria, with the possibility analysis as their graph source. -/
private abbrev possibilityData : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := baseRegistry)).checkerData.withGraphSources
    [possibility]

open Tamalean.Theories.DHGroup.PossCover in
/-- **On `dh.spthy`'s base model, the possibility analysis in the form `certify` reads is a graph
source the completeness statements' scope admits**: its cases keep the invariant (`GraphScope`),
and it is certified over the traces the model's criteria keep (`SourcesCertified`, as
`LemmaScope.sourcesCertified` asks), by the certificate `certify` reads
(`CertifiedGraphSourcesOn`, from `keyGraphSource_extendsOn`). -/
example : Search.GraphScope baseRegistry possibilityData [] ∧
    Search.SourcesCertified baseRegistry possibilityData []
      (HasRedundancyCriteria.criteria (registry := baseRegistry)).NonRedundant :=
  ⟨⟨fun g hg => .inr (by
      rw [List.mem_singleton.mp hg]
      exact keyGraphSource_keepsInvariant baseRegistry _ _)⟩,
    ⟨fun g hg => .inr (by
      rw [List.mem_singleton.mp hg]
      exact keyGraphSource_extendsOn baseRegistry PossibilityLaw.view PossibilityLaw.carrier rfl
        PossibilityLaw.names PossibilityLaw.table PossibilityLaw.table_valid ExposureLaw.payload
        ExposureLaw.frFromFresh _)⟩⟩

/-! ### The exposure analysis keeps the invariant -/

/-- `dh.spthy`'s base model's rules pass the shape tests of the scope. -/
private theorem dhRulesPass : Search.RulesPass ShapeTest.scope baseRegistry :=
  Search.rulesPass_scope ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel)

-- The witnesses: `Corrupt_Ltk`, `Alice_recvAndSend` and `Bob_recvAndSend` log actions, and
-- `Alice_send`, which logs none, reads no `KD`.
#guard Exposure.witnessesFollowedB ExposureLaw.table

/-- **The exposure analysis keeps the invariant of the completeness statements on `dh.spthy`'s
base model** (`GraphSource.KeepsInvariant`): in the form `certify` reads, at `KU(~x)` where
`Alice_send` took `~x`, the cases above, a `coerce` at the goal and the witness before it, each
with the goal behind it; over every trace also the constructions of `exp`, `mult` and `inv` at the
goal, each with the equation of the name with the application of its symbol to new
metavariables. -/
theorem exposure_keepsInvariant :
    (Exposure.graphSource baseRegistry (fun _ => false) ExposureLaw.table).KeepsInvariant
      baseRegistry :=
  Exposure.graphSource_keepsInvariant baseRegistry dhRulesPass (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ ExposureLaw.table_valid (by decide)

example : (Exposure.graphSource baseRegistry (fun f => !baseRegistry.theory.argwise f)
    ExposureLaw.table).KeepsInvariant baseRegistry :=
  Exposure.graphSource_keepsInvariant baseRegistry dhRulesPass (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ ExposureLaw.table_valid (by decide)

/-! ### The keyed origin keeps the invariant -/

-- The keyed term `sign(?0, ?1)` passes the shape tests: `sign` is no destructor and takes two
-- arguments.
#guard (KeyedOrigin.keyedTerm SignatureCheck.view).passes ShapeTest.scope

-- The senders of a signature, `Alice_recvAndSend` and `Bob_recvAndSend`, log actions.
#guard (KeyedOrigin.keyedSenders baseRegistry SignatureCheck.view).map (·.1.rule.name) ==
  ["Alice_recvAndSend", "Bob_recvAndSend"]
#guard KeyedOrigin.sendersFollowedB baseRegistry SignatureCheck.view

-- The one step at the goal with a `KD` premise, the `coerce`, reads `KD x` with `x` the keyed
-- term under its instance, so the receipt's edge into it joins identical facts; the
-- constructions at the goal over every trace have no `KD` premise.
#guard KeyedOrigin.directEdgesJoinB baseRegistry SignatureCheck.view false
#guard KeyedOrigin.directEdgesJoinB baseRegistry SignatureCheck.view true

/-- **The keyed origin keeps the invariant of the completeness statements on `dh.spthy`'s base
model** (`GraphSource.KeepsInvariant`), in the form `certify` reads: at `KU(sign(?0, ?1))`, the
`coerce` with the receipt of an honest output and the edge from it into the `coerce`'s `KD`
premise; the `coerce` with the step of each rule that sends a signature, with the equation of the
signature with the sent output; the `coerce` with the construction of the signature; and the
construction at the goal; each with the goal behind it. -/
theorem keyed_keepsInvariant :
    (KeyedOrigin.graphSource baseRegistry SignatureCheck.view false).KeepsInvariant
      baseRegistry :=
  KeyedOrigin.graphSource_keepsInvariant baseRegistry dhRulesPass (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ _ (by decide) (by decide +kernel)
    (by decide +kernel)

/-- **All of the model's graph sources keep the invariant**, over every trace, where the
constructions of `exp`, `mult` and `inv` at the goal come in too. -/
example : ∀ g ∈ PossibilityLaw.graphSources, g.KeepsInvariant baseRegistry := by
  simp only [PossibilityLaw.graphSources, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  exact ⟨KeyedOrigin.graphSource_keepsInvariant baseRegistry dhRulesPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) _ _ (by decide) (by decide +kernel)
      (by decide +kernel),
    Exposure.graphSource_keepsInvariant baseRegistry dhRulesPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) _ ExposureLaw.table_valid (by decide),
    keyGraphSource_keepsInvariant baseRegistry _ _⟩

/-- The data `certify` reads on the model: its criteria's, with its graph sources for the
criteria's traces, the keyed origin, the exposure analysis and the possibility analysis. -/
private abbrev certifyData : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := baseRegistry)).checkerData.withGraphSources
    PossibilityLaw.graphSourcesUnderCriteria

/-- **On `dh.spthy`'s base model, the completeness statements' scope admits the graph sources
`certify` reads**, all three: their cases keep the invariant (`GraphScope`), and they are
certified over the traces the model's criteria keep (`SourcesCertified`), by the certificate
`certify` reads (`CertifiedGraphSourcesOn`). -/
example : Search.GraphScope baseRegistry certifyData [] ∧
    Search.SourcesCertified baseRegistry certifyData []
      (HasRedundancyCriteria.criteria (registry := baseRegistry)).NonRedundant := by
  refine ⟨⟨fun g hg => .inr ?_⟩, ⟨fun g hg => .inr ((inferInstance : CertifiedGraphSourcesOn
    baseRegistry (HasRedundancyCriteria.criteria (registry := baseRegistry)).NonRedundant
    PossibilityLaw.graphSourcesUnderCriteria).extendsOn g hg)⟩⟩
  simp only [certifyData, CriteriaData.withGraphSources, PossibilityLaw.graphSourcesUnderCriteria,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact keyed_keepsInvariant
  · exact exposure_keepsInvariant
  · exact keyGraphSource_keepsInvariant baseRegistry _ _

end DH

/-! ## The exposure analysis on a frontend model over multiset union -/

section Multiset

open Tamalean.Test.Sources.MultisetSecrecy

/-- `multiset_secrecy.spthy`'s rules pass the shape tests of the scope. -/
private theorem multisetRulesPass : Search.RulesPass ShapeTest.scope registry :=
  Search.rulesPass_scope ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel)

-- The one witness, `Send`, which sends `senc(~s ++ 'a', k)`, logs `Secret`.
#guard Exposure.witnessesFollowedB registry_exposureTable

-- The steps that can log the `KU` of a name `Send` took, with the destructors as collapsing
-- symbols: only `coerce`, since no rule logs the `KU` of an application of a destructor.
#guard (goalSteps registry (Exposure.nameStep (fun f => protocolSig.isDestructor f) Send)).map
  (·.1.rule.name) == ["coerce"]

/-- **The exposure analysis the frontend registers for a model over multiset union keeps the
invariant of the completeness statements** (`GraphSource.KeepsInvariant`): its collapsing symbols
are the destructors, at which no rule of the model logs a `KU`, so the one step at the goal is a
`coerce`, and its table is the one the kernel checked when the model was read. -/
theorem multisetExposure_keepsInvariant : registry_exposureGraphSource.KeepsInvariant registry :=
  Exposure.graphSource_keepsInvariant registry multisetRulesPass (by decide +kernel)
    (by decide +kernel) (by decide +kernel) _ registry_exposureTable_valid (by decide)

/-- The data of the model's criteria, with the exposure analysis as their graph source. -/
private abbrev multisetData : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources
    [registry_exposureGraphSource]

/-- **So the completeness statements' scope admits it as a graph source** (`GraphScope`), with its
certificate over every trace, and so over the traces the criteria keep (`SourcesCertified`). -/
example : Search.GraphScope registry multisetData [] ∧
    Search.SourcesCertified registry multisetData []
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  ⟨⟨fun g hg => .inr (by
      rw [List.mem_singleton.mp hg]
      exact multisetExposure_keepsInvariant)⟩,
    ⟨fun g hg => .inr (by
      rw [List.mem_singleton.mp hg]
      exact registry_exposureGraphSource_extendsOn.weaken fun _ _ => trivial)⟩⟩

end Multiset

/-! ## The axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.GraphSource.extendsOn_of_goalCoversOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GraphSource.extendsOn_of_goalCoversOn

/--
info: 'Tamalean.Core.Exposure.graphSource_extendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Exposure.graphSource_extendsOn

/--
info: 'Tamalean.Core.KeyedOrigin.graphSource_extendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KeyedOrigin.graphSource_extendsOn

/--
info: 'Tamalean.Theories.DHGroup.PossCover.keyGraphSource_extendsOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.DHGroup.PossCover.keyGraphSource_extendsOn

/--
info: 'Tamalean.Core.Refutation.Checker.GraphSource.ExtendsOn.of_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GraphSource.ExtendsOn.of_union

/--
info: 'Tamalean.Test.Sources.InvariantGraphSources.keyGraphSource_keepsInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms keyGraphSource_keepsInvariant

/--
info: 'Tamalean.Core.Exposure.graphSource_optimized_extendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Exposure.graphSource_optimized_extendsOn

/--
info: 'Tamalean.Core.KeyedOrigin.graphSource_optimized_extendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KeyedOrigin.graphSource_optimized_extendsOn

/--
info: 'Tamalean.Core.Exposure.graphSource_keepsInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Exposure.graphSource_keepsInvariant

/--
info: 'Tamalean.Test.Sources.InvariantGraphSources.exposure_keepsInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exposure_keepsInvariant

/--
info: 'Tamalean.Test.Sources.InvariantGraphSources.multisetExposure_keepsInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multisetExposure_keepsInvariant

/--
info: 'Tamalean.Test.Sources.InvariantGraphSources.lak06Sources_keepsInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lak06Sources_keepsInvariant

/--
info: 'Tamalean.Test.Sources.InvariantGraphSources.keyed_keepsInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms keyed_keepsInvariant

end Tamalean.Test.Sources.InvariantGraphSources
