module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Search.SourceUnfold
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Search.SourceUnfold

/-!
# Source tables unfolded until the loop breakers

With the premise depth `0`, the default (`tamalean.sourceTableDepth`,
`Search.PremiseBound.breakers`), the unfolding of a source table solves every protocol-fact premise
of every protocol step of a case that is no loop breaker, through any number of edges, with one
case per rule that produces it, as Tamarin's precomputation of its sources does
(`solveAllSafeGoals`, `Theory/Constraint/Solver/Sources.hs:145-217`).  The frontend computes the
tables of the two models below so, and the kernel checks every entry as it checks those at a depth
above `0`.

On `long_chain.spthy`, six states feed the sending step, and the bottom one comes from `Keep`,
whose premise `L(k)` is the registry's one loop breaker:

* with the depth `4` the case of the sending step stops four edges from the receiving step, with
  `St1(…)` open;
* with `0` it goes down to `Keep`, seven steps, and keeps `L(…)` open, the loop breaker.

On `two_producers.spthy`, the premise `St(k, x)` of the sending step has two producers:

* with the depth `4` it stays a goal of the case;
* with `0` the case splits in two, one per producer, `A` and `B`.
-/

@[expose] public section

namespace Tamalean.Test.Sources.UntilLoopBreaker

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
open Tamalean.Spec

-- the frontend's tables of these models, and their premise tables, until the loop breakers, the
-- default
tamarin_theory_file "../Spthy/spthy/long_chain.spthy"
tamarin_theory_file "../Spthy/spthy/two_producers.spthy"

/-- Print a table in the comparison form. -/
private meta def printTable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (table : List (Unfolded Sig)) : IO Unit := do
  for u in table do
    for l in u.render registry do IO.println l

namespace LongChain

/-- The criteria's data of the model. -/
abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

-- the one loop breaker: `Keep`'s premise `L(k)`, which `Keep` produces
#guard TamarinRanking.loopBreakers registry == [("Keep", 0)]

#guard (unfoldTable registry D (depth := 0)).all (·.entry.checks registry D)
#guard (unfoldPremiseTable registry D (depth := 0)).all (·.entry.checks registry D)

-- the frontend's table, checked by the kernel, is the one of the depth `0`: its case of `Send`
-- has the seven steps
#guard registry_sourceTable.map (·.cases.length) == [2]
#guard registry_sourceTable.map (fun e => e.cases.map (·.length)) ==
  (unfoldTable registry D (depth := 0)).map (fun u => u.entry.cases.map (·.length))

/-! **With the depth `4`** the case of the sending step stops at `S2`, four edges from the
receiving step, and keeps `St1(…)` open. -/

/--
info: KU(~?0): 2 cases, 2 closed at once, 0 dropped by the search, plan of 11 nodes
  KU(~?0) by coerce | Send sends Out(?1) | premises from S5, S4, S3, S2 | open KU: — | open premises: St1(?1) | chain left: (#1, 0) ~~> (#0, 0) waits at ?1
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry (unfoldTable registry D (depth := 4))

/-! **Until the loop breakers** it goes down to `Keep`, and keeps its premise `L(…)` open, the
loop breaker; so do the premise entries, each down to `Keep`. -/

/--
info: KU(~?0): 2 cases, 2 closed at once, 0 dropped by the search, plan of 13 nodes
  KU(~?0) by coerce | Send sends Out(?1) | premises from S5, S4, S3, S2, S1, Keep | open KU: — | open premises: L(?1) | chain left: (#1, 0) ~~> (#0, 0) waits at ?1
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry (unfoldTable registry D (depth := 0))

/--
info: L(?0) ▶₀ Keep: 2 cases, 0 closed at once, 0 dropped by the search, plan of 3 nodes
  L(~?0) by Setup | open KU: —
  L(?0) by Keep | open KU: — | open premises: L(?0)
St0(?0) ▶₀ S1: 1 case, 0 closed at once, 0 dropped by the search, plan of 2 nodes
  St0(?0) by Keep | open KU: — | open premises: L(?0)
St1(?0) ▶₀ S2: 1 case, 0 closed at once, 0 dropped by the search, plan of 3 nodes
  St1(?0) by S1 | premises from Keep | open KU: — | open premises: L(?0)
St2(?0) ▶₀ S3: 1 case, 0 closed at once, 0 dropped by the search, plan of 4 nodes
  St2(?0) by S2 | premises from S1, Keep | open KU: — | open premises: L(?0)
St3(?0) ▶₀ S4: 1 case, 0 closed at once, 0 dropped by the search, plan of 5 nodes
  St3(?0) by S3 | premises from S2, S1, Keep | open KU: — | open premises: L(?0)
St4(?0) ▶₀ S5: 1 case, 0 closed at once, 0 dropped by the search, plan of 6 nodes
  St4(?0) by S4 | premises from S3, S2, S1, Keep | open KU: — | open premises: L(?0)
St5(?0) ▶₀ Send: 1 case, 0 closed at once, 0 dropped by the search, plan of 7 nodes
  St5(?0) by S5 | premises from S4, S3, S2, S1, Keep | open KU: — | open premises: L(?0)
-/
#guard_msgs in
#eval printTable registry (unfoldPremiseTable registry D (depth := 0))

end LongChain

namespace TwoProducers

/-- The criteria's data of the model. -/
abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

-- no loop breaker
#guard TamarinRanking.loopBreakers registry == []

#guard (unfoldTable registry D (depth := 0)).all (·.entry.checks registry D)
#guard (unfoldPremiseTable registry D (depth := 0)).all (·.entry.checks registry D)

-- the frontend's table, checked by the kernel, has the case split
#guard registry_sourceTable.map (·.cases.length) == [3]

/-! **With the depth `4`** the premise `St(…)` of the sending step stays a goal, and the chain
waits at its output, which nothing sorts. -/

/--
info: KU(~?0): 2 cases, 2 closed at once, 0 dropped by the search, plan of 7 nodes
  KU(~?0) by coerce | Send sends Out(?1) | open KU: — | open premises: St(?1, ?3) | chain left: (#1, 0) ~~> (#0, 0) waits at ?1
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry (unfoldTable registry D (depth := 4))

/-! **Until the loop breakers** the case splits in two, one per producer: `A` and `B` each make the
output a fresh name, and the chain ends. -/

/--
info: KU(~?0): 3 cases, 6 closed at once, 0 dropped by the search, plan of 15 nodes
  KU(~?0) by coerce | Send sends Out(~?0) | premises from A | open KU: —
  KU(~?0) by coerce | Send sends Out(~?0) | premises from B | open KU: —
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry (unfoldTable registry D (depth := 0))

end TwoProducers

end Tamalean.Test.Sources.UntilLoopBreaker
