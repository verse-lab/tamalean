module

public import Tamalean.Core
public import Tamalean.Examples.DH.Types
public import Tamalean.Examples.DH.PossibilityLaw
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Core
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Examples.DH.PossibilityLaw
meta import Tamalean.Engine.Tactics.SourceTables
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Source tables: a partial deconstruction refined by a proved lemma

Tamarin precomputes the source of `KU(sign(t.1, t.2))` of `dh.spthy` raw with eleven cases: the
construction `c_sign`; Bob's signed output received and coerced, with his premises solved; Alice's
likewise; and eight partial deconstructions, Alice's output read through `extract` and `ex4` to
the `Y` she received and echoes, one per variant of her rule, each with the chain waiting at `Y`.
Its refined source, with the sources lemma `types` (`IN_ALICE(y, m) ⇒ KU(y) before ∨ OUT_BOB(m)`),
has three cases: `c_sign`, `Alice_recvAndSend` and `Bob_recvAndSend`.

Here, over the model's base registry (`DH.baseRegistry`, without the verify equation), whose
criteria have normal deduction, so that the chains of an entry end:

* **the raw entry** (`source_table … goals [sign(?0, ?1)]`) has four cases: the construction,
  Alice's and Bob's outputs received, each with its premises solved back to `Register_key`, and
  Alice's echoed `Y` as one partial deconstruction, where Tamarin has one per variant.  Bob's
  echoed `X` is no case: he received it in clear, so `KU(X)` comes before his step, and the
  chain's `KD(X)` after it, which deconstruction before construction orders into a cycle.
* **the refined entry** (`… with [types]`) starts from its goal with `types` seeded in front.  In
  the partial case the unfolding takes the lemma's instance at Alice's step and splits it:
  `KU(Y)` before her step, while the chain's `KD(Y)` is after it, a cycle again; or
  `OUT_BOB(m)`, solved by Bob's step, so that `Y` is his `'g'^~y`, and the chain from there
  reaches no signature.  Three cases remain, with Tamarin's names, and none has the seed.
* **The certificate** cites `types`' theorem (`ReusableLemma.seeded_holds`), and the table as graph
  sources is certified over the traces the criteria keep.  The entry has a seed, so it is outside
  the completeness statements' scope, as the model over Diffie–Hellman is.
* **The model's table**, over every goal, which the frontend computes and registers
  (`DH.baseRegistry_sourceTable`), has the raw entry of `KU(sign(?0, ?1))` among its entries, and
  the whole table refined by `types` (`PossibilityLaw.typesTable`) the refined one.
* **Where the command declines**: over every trace, where normal deduction is not among the
  criteria.
-/

@[expose] public section

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search
open Tamalean.Examples.DH Tamalean.Examples.DH.DH

namespace Tamalean.Test.Sources.RefinedEntry

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria baseRegistry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData

/-- The goal's pattern: `sign(?0, ?1)`. -/
def signP : S.GTermPattern := .func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- `lemma types [sources]` of `dh.spthy`, proved by hand over the base model
(`Types.types_checker`), ready to be seeded. -/
def types : ReusableLemma baseRegistry := ReusableLemma.ofHolds Types.types_checker

/-- Print an emitted table: per entry its goal and one line per case in the comparison form
(`Search.caseView`), with the name Tamarin gives the case (`CaseView.tamarinName`). -/
private meta def printTable {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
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

source_table raw for baseRegistry goals [signP] fuel 0

/--
info: KU(sign(?0, ?1)): 4 cases
  [Alice_recvAndSend] KU(sign(format($1, $?4, $?5, ?9, exp($g, ~?8)), ~?1)) by coerce | Alice_recvAndSend sends Out(sign(format($1, $?4, $?5, ?9, exp($g, ~?8)), ~?1)) | premises from Alice_send, Alice_init, Register_key, Register_key | open KU: sign(format($0, $?5, $?4, exp($g, ~?8), ?9), ~?7)
  [Alice_recvAndSend] KU(sign(?0, ?1)) by coerce | Alice_recvAndSend sends Out(sign(format($1, $?4, $?5, ?9, exp($g, ~?8)), ~?6)) | premises from Alice_send, Alice_init, Register_key, Register_key | chain kd_extract, kd_ex4 | open KU: sign(format($0, $?5, $?4, exp($g, ~?8), ?9), ~?7) | chain left: (#18, 0) ~~> (#0, 0) waits at ?9
  [Bob_recvAndSend] KU(sign(format($0, $?4, $?5, ?9, exp($g, ~?8)), ~?1)) by coerce | Bob_recvAndSend sends Out(sign(format($0, $?4, $?5, ?9, exp($g, ~?8)), ~?1)) | premises from Bob_init, Register_key, Register_key | open KU: — | KU that is no goal: ?9
  [c_sign] KU(sign(?0, ?1)) by ku_sign | open KU: — | KU that is no goal: ?1, ?0
-/
#guard_msgs in
#eval printTable baseRegistry raw

/-! ## The entry refined by `types` -/

source_table refined for baseRegistry goals [signP] with [types]

/--
info: KU(sign(?0, ?1)): 3 cases
  [Alice_recvAndSend] KU(sign(format($1, $?6, $?7, ?11, exp($g, ~?10)), ~?1)) by coerce | Alice_recvAndSend sends Out(sign(format($1, $?6, $?7, ?11, exp($g, ~?10)), ~?1)) | premises from Alice_send, Alice_init, Register_key, Register_key | open KU: sign(format($0, $?7, $?6, exp($g, ~?10), ?11), ~?9)
  [Bob_recvAndSend] KU(sign(format($0, $?6, $?7, ?11, exp($g, ~?10)), ~?1)) by coerce | Bob_recvAndSend sends Out(sign(format($0, $?6, $?7, ?11, exp($g, ~?10)), ~?1)) | premises from Bob_init, Register_key, Register_key | open KU: — | KU that is no goal: ?11
  [c_sign] KU(sign(?0, ?1)) by ku_sign | open KU: — | KU that is no goal: ?1, ?0
-/
#guard_msgs in
#eval printTable baseRegistry refined

-- **Tamarin's refined source**: the names of its three cases.
#guard ((refined.flatMap (·.cases)).map fun c => (caseView baseRegistry c).tamarinName).mergeSort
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
  [(unfoldEntry baseRegistry D (patternGoal baseRegistry.theory signP)
    (seeds := (goalSeeds [types] (patternGoal baseRegistry.theory signP)).map (·.1))).entry.leaves]

/-! ## The certificate -/

/-- **The entry's certificate** over the traces the criteria keep: the kernel's plan check from the
seed and the goal, and the seed by `types`' theorem. -/
example : refined.entry0.CheckedOn baseRegistry D criteria.NonRedundant := refined.entry0_checked

/-- **The table as graph sources, certified**, as a model registers it. -/
example : CertifiedGraphSourcesOn baseRegistry criteria.NonRedundant
    (SourceEntry.graphSources refined) :=
  ⟨SourceEntry.graphSourcesExtendOn baseRegistry criteria refined.checked⟩

-- The entry has a seed, so it is outside the completeness statements' scope; the raw one is in
-- it.
#guard refined.map SourceEntry.inScopeB == [false] && raw.map SourceEntry.inScopeB == [true]

/--
info: 'Tamalean.Test.Sources.RefinedEntry.refined.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms refined.checked

/-! ## Where the command declines -/

/--
error: source_table: no table for this registry: its theory is no destructor layer over free constructors (`GTheory.constructorStructural` is false), as with an equational builtin, nor a ground layer over one (`GroundBase`), and normal deduction is not among the criteria the table is computed with.  The deconstruction rules such a theory brings apply to every term it does not tell apart, so the chains of an entry multiply up to the search's bound on their steps, and the table is too large to use; normal deduction ends them.
-/
#guard_msgs in
source_table_all_traces everyTrace for baseRegistry

/-! ## The model's table, raw and refined

The frontend computes the model's table over every goal with its criteria
(`DH.baseRegistry_sourceTable`); its entry of `KU(sign(?0, ?1))` is the raw entry above.  The
model's file refines the whole table by `types` (`PossibilityLaw.typesTable`, `source_table … with
[types]` without `goals`), as Tamarin refines every precomputed source by the model's sources
lemmas: its entry of `KU(sign(?0, ?1))` is the refined entry above, and every entry has Tamarin's
refined cases (three for a signature, two for `pk`, one for `verify`, three for `format`, two for
a fresh name; nine for `exp`, where Tamarin has 166, its variants unfolded). -/

#guard (DH.baseRegistry_sourceTable.filter (·.goal == raw.entry0.goal)).map (·.leaves) ==
  raw.map (·.leaves)

#guard (Tamalean.Examples.DH.PossibilityLaw.typesTable.filter (·.goal == refined.entry0.goal)).map (·.leaves) ==
  refined.map (·.leaves)

#guard Tamalean.Examples.DH.PossibilityLaw.typesTable.map (·.cases.length) == [9, 3, 2, 1, 3, 2]
#guard DH.baseRegistry_sourceTable.map (·.cases.length) == [8, 4, 3, 2, 4, 3]

end Tamalean.Test.Sources.RefinedEntry
