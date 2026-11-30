module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Search.SourceUnfold
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Search.SourceUnfold

/-!
# Tables of checked plans: the unfolding of a bare goal

Tamarin solves a goal such as `KU(senc(t1, t2))` or `KU(~t)` once, on an empty constraint system,
and stores the cases (its sources).  `Search.unfoldEntry` builds the same thing as a plan with an
explicit leaf for every case, run on the bare goal with the reductions every plan uses
(`Engine/Search/SourceUnfold.lean`): the contexts of its open leaves are the cases.  This file is
an experiment on that unfolding, with compiled evaluation throughout (`#guard`, `#eval`): no
theorem depends on it.

On `minimal.spthy`, the running example:

* **the plan checker accepts every entry** on its bare goal, and the leaves it returns are the
  entry's leaves, the cases among them (`SourceEntry.checks`, of the checker's entry the
  unfolding builds, `Unfolded.entry`): with the model's criteria data,
  and with the data of no criteria, the table over every trace;
* **each case with its own definitions substituted**: the plan of an entry ends at every case
  with the substitution of the definitions of the case's own names (`Search.keepCase`), which
  the plan sizes below count, and the goal's constraints stay as written;
* **the tables in a comparison form**, one line per case: the goal after the case's equations,
  the rule at the goal's slot, the sending rule with its output, the rules that produce the
  premises solved inside the entry, the chain's deconstruction steps, the `KU` goals left open
  (the keys of the chain's steps and the messages of the `In` premises), and a chain that is
  left.  With the criteria the cases are those of Tamarin 1.10.0's sources of `KU(senc(t1, t2))`,
  `KU(h(t))` and `KU(~t)` (three, two and three cases, with the same open `KU` goals);
* **over every trace** there is an entry for the pair too.  The entry of a fresh name has the
  same three cases: the two branches in which the chain ends at the constant of the pair, and
  the name would be a public constant, are closed leaves (`sortConflict`, a term sorted
  fresh that the context's definitions make a constant), where with the criteria the
  fresh-names pattern closes the step that concludes `KD('1')` before the chain ends;
* **without the premises solved** (`depth := 0`) `Reveal_psk`'s output `psk` has no sort, and its
  case is a partial deconstruction in every entry: the chain waits at the variable.  With them,
  `Register_psk` makes it a fresh name, and the chain ends;
* **the fuel of the bounded search** changes no entry here: no branch of this model closes
  with steps that cost fuel.

On `chain_wrapped.spthy`, where `Wrap` sends `senc(x, k)` for a received `x`:

* with the criteria the branch through `Wrap` and `kd_sdec` is **closed by the simplification**
  the unfolding takes first at every step (`simplifyMove?`): the deconstruction that concludes
  `KD(x)` is ordered before the logging of `KU(x)` that `Wrap`'s `In(x)` needs, and the orderings
  have a cycle.  Tamarin's source of `KU(~t)` has the same two cases;
* over every trace the branch stays, a partial deconstruction.

On `self_feed.spthy`, where `Loop: [A(x)] --> [A(h(x)), Out(x)]` is the only rule that concludes
`A`, the premise of the sending step is a **loop breaker**: its one producer is a rule on the path
from that step, so it stays a goal of the case at every depth, as in Tamarin's sources.
-/

@[expose] public section

namespace Tamalean.Test.Sources.SourceUnfold

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search

tamarin_theory_file "../../../minimal.spthy"
tamarin_theory_file "../Spthy/spthy/chain_wrapped.spthy"
tamarin_theory_file "../Spthy/spthy/self_feed.spthy"

/-- Print a table in the comparison form. -/
private meta def printTable {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (table : List (Unfolded Sig)) : IO Unit := do
  for u in table do
    for l in u.render registry do IO.println l

/-- The reflected closers the leaves of a plan name, in its order. -/
private partial def planClosers {Sig : GProtocolSignature} : LeafPlan Sig → List NamedCloser
  | .leaf (.closer c _) => [c]
  | .leaf .lean => []
  | .reduce _ cases => cases.flatMap planClosers

/-- The tests that judged the leaves of a table's plans closed, each with the number of leaves: the
reflected closers the kernel evaluates on them, then the tests of the leaves in Lean's context,
the obligations Lean's automation has. -/
private def closedLeaves {Sig : GProtocolSignature} (table : List (Unfolded Sig)) :
    List (String × Nat) :=
  let names := table.flatMap fun u => (planClosers u.entry.plan).map (·.name) ++
    u.reasons.filterMap fun r => r.map (·.name)
  names.eraseDups.map fun n => (n, names.count n)

namespace MinimalExample

/-- The criteria's data of the model. -/
abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

/-- The table with the model's criteria, and the table over every trace. -/
private def table : List (Unfolded protocolSig) := unfoldTable registry D
private def tableAll : List (Unfolded protocolSig) := unfoldTable registry {}

/-! ## The plan checker accepts every entry -/

-- with the criteria: the heads `senc` and `h`, and a fresh name; the pair is split, not solved
#guard table.length == 3 && table.all (·.entry.checks registry D)
-- over every trace: the pair has an entry too
#guard tableAll.length == 4 && tableAll.all (·.entry.checks registry {})
-- an entry over every trace is one with the criteria too, and not the other way round
#guard tableAll.all (·.entry.checks registry D)
#guard !table.all (·.entry.checks registry {})

-- the cases, per entry
#guard table.map (·.entry.cases.length) == [3, 2, 3]
#guard tableAll.map (·.entry.cases.length) == [3, 2, 3, 3]

/-- Every case of the entries has its goal's constraints as written, and no definition of one of
its own names left to substitute (`Search.ownSubstitutionMove?`): the plan substituted them all,
and none of the goal's names. -/
private def ownSubstituted (D : CriteriaData protocolSig) (t : List (Unfolded protocolSig)) :
    Bool :=
  t.all fun u => u.entry.cases.all fun c =>
    u.entry.goal.all c.contains &&
      (ownSubstitutionMove? registry D (ctxTermCeil u.entry.goal) (Supply.ofCtx c) c).isNone

#guard ownSubstituted D table && ownSubstituted {} tableAll

-- the fuel of the bounded search drops no branch of this model
#guard [1, 2, 3].all fun fuel =>
  (unfoldTable registry D fuel).map (fun u => (u.entry.cases.length, u.dropped)) ==
    [(3, 0), (2, 0), (3, 0)]

/-! ## The tables -/

/-! **With the criteria.**  Tamarin's `KU(senc(t1, t2))` has the cases `c_senc`, `I_1_send`,
`B_2_send`; its `KU(h(t))` has `c_h`, `B_2_send`; its `KU(~t)` has `Reveal_psk`, `I_1_send`,
`fresh`. -/

/--
info: KU(senc(?0, ?1)): 3 cases, 5 closed at once, 0 dropped by the search, plan of 25 nodes
  KU(senc(pair($1, ~?7), ~?1)) by coerce | I_1_send sends Out(senc(pair($1, ~?7), ~?1)) | premises from Init_A, Register_psk | open KU: —
  KU(senc(pair($2, h(?7)), ~?1)) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?1)) | premises from R_1_receive, Init_B, Register_psk | open KU: senc(pair($1, ?7), ~?1)
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(h(?0)): 2 cases, 5 closed at once, 0 dropped by the search, plan of 21 nodes
  KU(h(?0)) by coerce | B_2_send sends Out(senc(pair($2, h(?0)), ~?5)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec, kd_snd | open KU: senc(pair($1, ?0), ~?5), ~?5
  KU(h(?0)) by ku_h | open KU: — | KU that is no goal: ?0
KU(~?0): 3 cases, 17 closed at once, 0 dropped by the search, plan of 39 nodes
  KU(~?0) by coerce | Reveal_psk sends Out(~?0) | premises from Register_psk | open KU: —
  KU(~?0) by coerce | I_1_send sends Out(senc(pair($1, ~?0), ~?5)) | premises from Init_A, Register_psk | chain kd_sdec, kd_snd | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry table

/-! The leaves of that table's plans the search judged closed, by the test that judged them
closed: each is closed by that test's reflected closer, which the kernel evaluates when it checks
the entry's plan, and none is an obligation in Lean's context. -/

/--
info: [("forbidden pattern 8", 4), ("forbidden pattern 7", 4), ("sortedClash", 2), ("syntactic", 16), ("sortConflict", 1)]
-/
#guard_msgs in
#eval IO.println (repr (closedLeaves table))

/-! **Over every trace.** -/

/--
info: KU(senc(?0, ?1)): 3 cases, 10 closed at once, 0 dropped by the search, plan of 35 nodes
  KU(senc(pair($1, ~?7), ~?1)) by coerce | I_1_send sends Out(senc(pair($1, ~?7), ~?1)) | premises from Init_A, Register_psk | open KU: —
  KU(senc(pair($2, h(?7)), ~?1)) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?1)) | premises from R_1_receive, Init_B, Register_psk | open KU: senc(pair($1, ?7), ~?1)
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(h(?0)): 2 cases, 10 closed at once, 0 dropped by the search, plan of 32 nodes
  KU(h(?0)) by coerce | B_2_send sends Out(senc(pair($2, h(?0)), ~?5)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec, kd_snd | open KU: senc(pair($1, ?0), ~?5), ~?5
  KU(h(?0)) by ku_h | open KU: — | KU that is no goal: ?0
KU(pair(?0, ?1)): 3 cases, 10 closed at once, 0 dropped by the search, plan of 34 nodes
  KU(pair($1, ~?1)) by coerce | I_1_send sends Out(senc(pair($1, ~?1), ~?6)) | premises from Init_A, Register_psk | chain kd_sdec | open KU: ~?6
  KU(pair($2, h(?7))) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?6)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec | open KU: senc(pair($1, ?7), ~?6), ~?6
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases, 17 closed at once, 0 dropped by the search, plan of 41 nodes
  KU(~?0) by coerce | Reveal_psk sends Out(~?0) | premises from Register_psk | open KU: —
  KU(~?0) by coerce | I_1_send sends Out(senc(pair($1, ~?0), ~?5)) | premises from Init_A, Register_psk | chain kd_sdec, kd_snd | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry tableAll

/-! **Without the premises solved**, `Reveal_psk`'s case waits at its output. -/

/--
info: KU(senc(?0, ?1)): 4 cases, 4 closed at once, 0 dropped by the search, plan of 19 nodes
  KU(senc(?0, ?1)) by coerce | Reveal_psk sends Out(?2) | open KU: — | open premises: Psk(?3, ?4, ?2) | chain left: (#1, 0) ~~> (#0, 0) waits at ?2
  KU(senc(pair($1, ~?7), ?1)) by coerce | I_1_send sends Out(senc(pair($1, ~?7), ?1)) | open KU: — | open premises: Setup_I(?3, ~?4, ?5, ?1)
  KU(senc(pair($2, h(?7)), ?1)) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ?1)) | open KU: — | open premises: St_R_1(?3, ~?4, ?5, ?1, ?7)
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(h(?0)): 3 cases, 4 closed at once, 0 dropped by the search, plan of 16 nodes
  KU(h(?0)) by coerce | Reveal_psk sends Out(?1) | open KU: — | open premises: Psk(?2, ?3, ?1) | chain left: (#1, 0) ~~> (#0, 0) waits at ?1
  KU(h(?0)) by coerce | B_2_send sends Out(senc(pair($2, h(?0)), ?5)) | chain kd_sdec, kd_snd | open KU: — | KU that is no goal: ?5 | open premises: St_R_1(?2, ~?3, ?4, ?5, ?0)
  KU(h(?0)) by ku_h | open KU: — | KU that is no goal: ?0
KU(~?0): 3 cases, 14 closed at once, 0 dropped by the search, plan of 28 nodes
  KU(~?0) by coerce | Reveal_psk sends Out(?1) | open KU: — | open premises: Psk(?2, ?3, ?1) | chain left: (#1, 0) ~~> (#0, 0) waits at ?1
  KU(~?0) by coerce | I_1_send sends Out(senc(pair($1, ~?0), ?5)) | chain kd_sdec, kd_snd | open KU: — | KU that is no goal: ?5 | open premises: Setup_I(?2, ~?3, ?4, ?5)
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry (unfoldTable registry D 0 0)

end MinimalExample

namespace ChainWrapped

/-- The criteria's data of the model. -/
abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

#guard (unfoldTable registry D).all (·.entry.checks registry D)
#guard (unfoldTable registry {}).all (·.entry.checks registry {})

-- with the criteria the simplification closes the branch through `Wrap` and `kd_sdec`, in both
-- entries, which the search dropped before the unfolding took the simplification first
#guard (unfoldTable registry D).map (fun u => (u.entry.cases.length, u.dropped)) == [(2, 0), (2, 0)]
#guard (unfoldTable registry {}).map (fun u => (u.entry.cases.length, u.dropped)) ==
  [(3, 0), (2, 0), (3, 0)]

/-! **With the criteria**: Tamarin's `KU(~t)` has the cases `Setup` and `fresh`. -/

/--
info: KU(senc(?0, ?1)): 2 cases, 4 closed at once, 0 dropped by the search, plan of 15 nodes
  KU(senc(?0, ~?1)) by coerce | Wrap sends Out(senc(?0, ~?1)) | premises from Setup | open KU: — | KU that is no goal: ?0
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 2 cases, 8 closed at once, 0 dropped by the search, plan of 18 nodes
  KU(~?0) by coerce | Setup sends Out(~?0) | open KU: —
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry (unfoldTable registry D)

/-! **Over every trace** the branch stays, with its chain. -/

/--
info: KU(senc(?0, ?1)): 3 cases, 6 closed at once, 0 dropped by the search, plan of 19 nodes
  KU(senc(?0, ~?1)) by coerce | Wrap sends Out(senc(?0, ~?1)) | premises from Setup | open KU: — | KU that is no goal: ?0
  KU(senc(?0, ?1)) by coerce | Wrap sends Out(senc(?3, ~?4)) | premises from Setup | chain kd_sdec | open KU: ~?4 | KU that is no goal: ?3 | chain left: (#7, 0) ~~> (#0, 0) waits at ?3
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(pair(?0, ?1)): 2 cases, 6 closed at once, 0 dropped by the search, plan of 15 nodes
  KU(pair(?0, ?1)) by coerce | Wrap sends Out(senc(?3, ~?4)) | premises from Setup | chain kd_sdec | open KU: ~?4 | KU that is no goal: ?3 | chain left: (#7, 0) ~~> (#0, 0) waits at ?3
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases, 7 closed at once, 0 dropped by the search, plan of 18 nodes
  KU(~?0) by coerce | Setup sends Out(~?0) | open KU: —
  KU(~?0) by coerce | Wrap sends Out(senc(?2, ~?3)) | premises from Setup | chain kd_sdec | open KU: ~?3 | KU that is no goal: ?2 | chain left: (#7, 0) ~~> (#0, 0) waits at ?2
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry (unfoldTable registry {})

end ChainWrapped

namespace SelfFeed

/-- The criteria's data of the model. -/
abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

#guard (unfoldTable registry D).all (·.entry.checks registry D)

/-! **A loop breaker**: the premise `A(x)` of the sending step `Loop` has one producer, `Loop`
itself, a rule on the path from that step: it stays a goal of the case, and the chain waits at
`x`.  Tamarin 1.10.0's sources of this model have the same cases: `KU(h(t))` by `c_h`, and by
`Loop` as a partial deconstruction with its premise `A(t.5)` open, a loop breaker; `KU(~t)` by
`Loop` the same, and by `fresh`. -/

/--
info: KU(h(?0)): 2 cases, 2 closed at once, 0 dropped by the search, plan of 7 nodes
  KU(h(?0)) by coerce | Loop sends Out(?1) | open KU: — | open premises: A(?1) | chain left: (#1, 0) ~~> (#0, 0) waits at ?1
  KU(h(?0)) by ku_h | open KU: — | KU that is no goal: ?0
KU(~?0): 2 cases, 3 closed at once, 0 dropped by the search, plan of 8 nodes
  KU(~?0) by coerce | Loop sends Out(?1) | open KU: — | open premises: A(?1) | chain left: (#1, 0) ~~> (#0, 0) waits at ?1
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry (unfoldTable registry D)

-- the cases do not depend on the depth bound
#guard [0, 8].all fun depth =>
  (unfoldTable registry D (depth := depth)).flatMap (·.render registry) ==
    (unfoldTable registry D).flatMap (·.render registry)

end SelfFeed

end Tamalean.Test.Sources.SourceUnfold
