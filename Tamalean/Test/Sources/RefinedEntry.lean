module

public import Tamalean.Metatheory
public import Tamalean.Examples.DH.Types
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Metatheory
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Engine.Tactics.SourceTables
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Source tables: a partial deconstruction refined by a proved lemma

Tamarin precomputes the source of `KU(sign(t.1, t.2))` of `dh.spthy` raw with eleven cases: the
construction `c_sign`; Bob's signed output received and coerced, with his premises solved; Alice's
likewise; and eight partial deconstructions, Alice's output read through `extract` and `ex4` to
the `Y` she received and echoes, one per variant of her rule, each with the chain waiting at `Y`.
Its refined source, with the sources lemma `types` (`IN_ALICE(y, m) ⇒ KU(y) before ∨ OUT_BOB(m)`),
has three cases: `c_sign`, `Alice_recvAndSend` and `Bob_recvAndSend`.

Here, over the model's registry (`Dh.registry`, with every equation of `dh.spthy`), whose
criteria have normal deduction, so that the chains of an entry end:

* **the raw entry** (`source_table … goals [sign(?0, ?1)]`) has four cases: the construction,
  Alice's and Bob's outputs received, each with its premises solved back to `Register_key`, and
  Alice's echoed `Y` as one partial deconstruction, where Tamarin has one per variant.  Bob's
  echoed `X` is no case: he received it in clear, so `KU(X)` comes before his step, and the
  chain's `KD(X)` after it, which deconstruction before construction orders into a cycle.
* **the refined entry** (`… with [Types.types]`) starts from its goal with `types`, which
  holds on the traces the criteria keep, seeded in front.  In the partial case the unfolding
  takes the lemma's instance at Alice's step and splits it:
  `KU(Y)` before her step, while the chain's `KD(Y)` is after it, a cycle again; or
  `OUT_BOB(m)`, solved by Bob's step, so that `Y` is his `'g'^~y`, and the chain from there
  reaches no signature.  Three cases remain, with Tamarin's names, and none has the seed.
* **The certificate** cites `types`' theorem (`ReusableLemma.seeded_holdsOn`), and the table as
  graph sources is certified over the traces the criteria keep.  The entry has a seed and passes
  the test of the completeness statements' scope (`SourceEntry.scopeB`), as the raw one does; the
  model over Diffie–Hellman is in the scope only modulo its carrier's gaps (`CarrierGaps`).
* **The model's table**, over every goal, which the frontend computes and registers
  (`Dh.registry_sourceTable`), has the raw entry of `KU(sign(?0, ?1))` among its entries, and
  the whole table refined by `types` (`Dh.registry_refinedTable`, which the model's file computes
  and registers with `source_table with [types]`) the refined one.
* **Where the command declines**: over every trace, where normal deduction is not among the
  criteria.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
open Tamalean.Examples.DH Tamalean.Examples.DH.Dh
open Tamalean.Spec

namespace Tamalean.Test.Sources.RefinedEntry

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData

/-- The goal's pattern: `sign(?0, ?1)`. -/
def signP : S.GTermPattern := .func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- `lemma types [sources]` of `dh.spthy`, proved by `certify by_induction` over the traces the
criteria keep (`Types.types`), ready to be seeded over them: the unfolding below takes it
so. -/
def types : ReusableLemma registry := ReusableLemma.ofHoldsNonRedundant Types.types

/-- Print an emitted table: per entry its goal and one line per case in the comparison form
(`Search.caseView`), with the name Tamarin gives the case (`CaseView.tamarinName`). -/
private meta def printTable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (table : List (SourceEntry Sig)) : IO Unit := do
  for e in table do
    IO.println s!"{goalText registry e.goal}: {plural e.cases.length "case" "cases"}"
    for c in e.cases do
      let v := caseView registry c
      IO.println s!"  [{v.tamarinName}] {v.render}"

/-- The instances a plan takes. -/
private partial def instances : LeafPlan S → Nat
  | .leaf _ => 0
  | .reduce r cs => (if r matches .instantiate .. then 1 else 0) + (cs.map instances).sum

/-! ## The raw entry -/

source_table raw for registry goals [signP] fuel 0

/--
info: KU(sign(?0, ?1)): 4 cases
  [Alice_recvAndSend] KU(sign(format($1, $?4, $?5, ?9, exp($g, ~?8)), ~?6)) by coerce | Alice_recvAndSend sends Out(sign(format($1, $?4, $?5, ?9, exp($g, ~?8)), ~?6)) | premises from Alice_send, Alice_init, Register_key, Register_key | open KU: sign(format($0, $?5, $?4, exp($g, ~?8), ?9), ~?7)
  [Alice_recvAndSend] KU(sign(?0, ?1)) by coerce | Alice_recvAndSend sends Out(sign(format($1, $?4, $?5, ?9, exp($g, ~?8)), ~?6)) | premises from Alice_send, Alice_init, Register_key, Register_key | chain kd_extract, kd_ex4 | open KU: sign(format($0, $?5, $?4, exp($g, ~?8), ?9), ~?7) | chain left: (#18, 0) ~~> (#0, 0) waits at ?9
  [Bob_recvAndSend] KU(sign(format($0, $?4, $?5, ?9, exp($g, ~?8)), ~?6)) by coerce | Bob_recvAndSend sends Out(sign(format($0, $?4, $?5, ?9, exp($g, ~?8)), ~?6)) | premises from Bob_init, Register_key, Register_key | open KU: — | KU that is no goal: ?9
  [c_sign] KU(sign(?0, ?1)) by ku_sign | open KU: — | KU that is no goal: ?1, ?0
-/
#guard_msgs in
#eval printTable registry raw

/-! ## The entry refined by `types` -/

source_table refined for registry goals [signP] with [Types.types]

/--
info: KU(sign(?0, ?1)): 3 cases
  [Alice_recvAndSend] KU(sign(format($1, $?6, $?7, ?11, exp($g, ~?10)), ~?8)) by coerce | Alice_recvAndSend sends Out(sign(format($1, $?6, $?7, ?11, exp($g, ~?10)), ~?8)) | premises from Alice_send, Alice_init, Register_key, Register_key | open KU: sign(format($0, $?7, $?6, exp($g, ~?10), ?11), ~?9)
  [Bob_recvAndSend] KU(sign(format($0, $?6, $?7, ?11, exp($g, ~?10)), ~?8)) by coerce | Bob_recvAndSend sends Out(sign(format($0, $?6, $?7, ?11, exp($g, ~?10)), ~?8)) | premises from Bob_init, Register_key, Register_key | open KU: — | KU that is no goal: ?11
  [c_sign] KU(sign(?0, ?1)) by ku_sign | open KU: — | KU that is no goal: ?1, ?0
-/
#guard_msgs in
#eval printTable registry refined

-- **Tamarin's refined source**: the names of its three cases.
#guard ((refined.flatMap (·.cases)).map fun c => (caseView registry c).tamarinName).mergeSort
    (· ≤ ·) == ["Alice_recvAndSend", "Bob_recvAndSend", "c_sign"]

-- The entry starts from `types` seeded in front of its goal, and its cases leave the seed out;
-- its leaves have it.
#guard refined.all fun e => e.seeds.length == 1 && e.start.length == e.goal.length + 1
#guard refined.all fun e => e.cases.all fun c => e.seeds.all fun φ => !c.contains (.formula φ)
#guard refined.all fun e => e.leafCtxs.all fun l => e.seeds.all fun φ => l.contains (.formula φ)

-- The partial case is refined by one instance of the lemma: the plan instantiates it once,
-- splits it and opens each part.
#guard refined.all fun e => instances e.plan == 1

-- No closed leaf in Lean's context: the kernel's plan check closes every leaf by a reflected
-- closer.
#guard refined.all (·.closed.isEmpty) && raw.all (·.closed.isEmpty)

-- The emitted entries are the unfolding's.
#guard refined.map (·.leaves) ==
  [(unfoldEntry registry D (patternGoal registry.theory signP)
    (seeds := (goalSeeds [types] (patternGoal registry.theory signP)).map (·.1))).entry.leaves]

-- The unfolding refines a branch before it runs the bounded search on it (`unfoldFrom`): here the
-- search drops no branch.
#guard (unfoldEntry registry D (patternGoal registry.theory signP)
    (seeds := (goalSeeds [types] (patternGoal registry.theory signP)).map (·.1))).dropped == 0

/-! ## The certificate -/

/-- **The entry's certificate** over the traces the criteria keep: the kernel's plan check from the
seed and the goal, and the seed by `types`' theorem. -/
example : refined.entry0.CheckedOn registry D criteria.NonRedundant := refined.entry0_checked

/-- **The table as graph sources, certified**, as a model registers it. -/
example : CertifiedGraphSourcesOn registry criteria.NonRedundant
    (SourceEntry.graphSources refined) :=
  ⟨SourceEntry.graphSourcesExtendOn registry criteria refined.checked⟩

-- The entry has a seed, and passes the test of the completeness statements' scope as the raw one
-- does: its start, `types` in front of the goal, is as a seed is, and the seed is no atom
-- (`SourceEntry.scopeB`, the kernel's verdict).  The model is in the scope only modulo its
-- carrier's gaps (`CarrierGaps`).
example : refined.map (·.scopeB registry.theory) = [true] ∧
    raw.map (·.scopeB registry.theory) = [true] := by
  decide +kernel

/--
info: 'Tamalean.Test.Sources.RefinedEntry.refined.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms refined.checked

/-! ## Where the command declines -/

/--
error: source_table: no table for this registry: its theory is no destructor layer over free constructors, with ground equations or without, as with an equational builtin (`GTheory.structuralOrGroundLayerB` is false), and normal deduction is not among the criteria the table is computed with.  The deconstruction rules such a theory brings apply to every term it does not tell apart, so the chains of an entry multiply up to the search's bound on their steps, and the table is too large to use; normal deduction ends them.
-/
#guard_msgs in
source_table_all_traces everyTrace for registry

/-! ## The model's table, raw and refined

The frontend computes the model's table over every goal with its criteria
(`Dh.registry_sourceTable`); its entry of `KU(sign(?0, ?1))` is the raw entry above.  The
model's file refines the whole table by `types` proved over the traces the criteria keep
(`source_table with [types]`, which makes `Dh.registry_refinedTable` and registers it), as
Tamarin refines every precomputed source by the model's sources lemmas: its entry of
`KU(sign(?0, ?1))` is the refined entry above, and every entry has Tamarin's refined cases (three
for a signature, two for `pk`, one for `verify`, three for `format`, two for a fresh name; nine
for `exp`, where Tamarin has 166, its variants unfolded).  The line registers it, followed by the
table of the model's premise goals, as the sources the tactics read for the traces the criteria
keep. -/

#guard (Dh.registry_sourceTable.filter (·.goal == raw.entry0.goal)).map (·.leaves) ==
  raw.map (·.leaves)

#guard (Dh.registry_refinedTable.filter (·.goal == refined.entry0.goal)).map (·.leaves) ==
  refined.map (·.leaves)

#guard Dh.registry_refinedTable.map (·.cases.length) == [9, 3, 2, 1, 3, 2]
#guard Dh.registry_sourceTable.map (·.cases.length) == [8, 4, 3, 2, 4, 3]

-- **No case keeps a formula but an atom that is not negated**, as Tamarin's refined sources keep
-- no formula (`removeFormulas`): where the plan took an instance of `types` and split it, the
-- instance's disjunction and its parts stay out of the case, and the atoms of the part the
-- case took stay in it.
#guard Dh.registry_refinedTable.all fun e => e.cases.all fun c => c.all (·.keptInCase)

-- **Which refined entries pass the test of the completeness statements' scope**, the kernel's
-- verdict (`SourceEntry.scopeB`): all of them, as the raw ones do.  The entries of `exp` and
-- `verify` have a normal-form condition in their goal, as their raw ones have, one as the checker
-- writes it (`Constraint.normalShapedB`); their seed passes.  None has a leaf closed in Lean's
-- context.
example : Dh.registry_refinedTable.map (·.scopeB registry.theory) =
      [true, true, true, true, true, true] ∧
    Dh.registry_sourceTable.map (·.scopeB registry.theory) =
      [true, true, true, true, true, true] ∧
    Dh.registry_refinedTable.all (·.seedsNoAtomB) = true ∧
    Dh.registry_refinedTable.all (·.closed.isEmpty) = true := by
  decide +kernel

-- In two cases of `KU(exp(?0, ?1))` the instance of `types` brings Bob's step
-- (`OUT_BOB(m)`, logged by `Bob_recvAndSend`).  Its premise `Setup_Bob`, and the `!Sk` and
-- `!Pubk` premises of `Bob_init` that produces it, are solved, as Tamarin 1.12.0's refined sources
-- solve them (its `▶₀` of `Bob_recvAndSend`, `▶₁` and `▶₂` of `Bob_init`): no case leaves a
-- premise open.
#guard ((Dh.registry_refinedTable.flatMap (·.cases)).filter fun c =>
    !(unfedSteps c).isEmpty).length == 2
#guard Dh.registry_refinedTable.all fun e => e.cases.all fun c =>
  (caseView registry c).premises.isEmpty

/-- The sources the line registers for the traces the criteria keep: the refined table, then the
table of the model's premise goals, with their certificate over those traces. -/
example : DefaultGraphSourcesUnderCriteria.sources (registry := registry) =
    SourceEntry.graphSourcesD false Dh.registry_refinedTable Dh.registry_refinedTable_cases
        Dh.registry_refinedTable_data Dh.registry_refinedTable_data_eq ++
      SourceEntry.graphSourcesD true Dh.registry_premiseTable
        (List.map SourceEntry.cases Dh.registry_premiseTable)
        Dh.registry_premiseTable_data Dh.registry_premiseTable_data_eq := rfl

/-- The cases the line writes out are the entries' own (`registry_refinedTable_cases_eq`, which the
kernel checks once), so the sources it registers are the refined table's graph sources. -/
theorem registeredSources : DefaultGraphSourcesUnderCriteria.sources (registry := registry) =
    SourceEntry.graphSources Dh.registry_refinedTable ++
      SourceEntry.graphSourcesWithPremises Dh.registry_premiseTable := by
  rw [← SourceEntry.graphSourcesWith_eq Dh.registry_refinedTable_cases_eq,
    ← SourceEntry.graphSourcesD_false_eq Dh.registry_refinedTable_data_eq,
    ← SourceEntry.graphSourcesD_true_eq Dh.registry_premiseTable_data_eq]
  rfl

example : CertifiedGraphSourcesOn registry criteria.NonRedundant
    (SourceEntry.graphSourcesD false Dh.registry_refinedTable Dh.registry_refinedTable_cases
        Dh.registry_refinedTable_data Dh.registry_refinedTable_data_eq ++
      SourceEntry.graphSourcesD true Dh.registry_premiseTable
        (List.map SourceEntry.cases Dh.registry_premiseTable)
        Dh.registry_premiseTable_data Dh.registry_premiseTable_data_eq) := inferInstance

end Tamalean.Test.Sources.RefinedEntry
