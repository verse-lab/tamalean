module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# A key from a share the attacker sends: the attack, through the variants of the key

`spthy/dh_received_key.spthy`: `Init_2` raises a share `Y` it receives to its own exponent `~x`
and logs the key `Y^~x`; `Init_1` outputs `'g'^~x`.  The key is not secret: where the attacker
sends `Y = 'g'`, it is `'g'^~x`, which he received, and where he sends `Y = DH-neutral`, it is
`DH-neutral`.  Tamarin 1.10.0 falsifies `key_secret` by one split of the rule's variants.

The attacker's knowledge of the key, `KU(?Y^~x)`, is a fact no source abstracts, which the search
chases by the rules that conclude `KU` (`Search.rawAttackerMoves`).  Each of those rules reads the
head of the term, and `?Y^~x` is an application of `exp`, at which the carrier does not normalize
argument-wise and which no normal-form condition marks, so it stands for every normal form of its
instances: each of the nine rules has a case.  The search used to take the first, a `coerce` of
an output, follow it through exponentiations of other sessions' shares, and stop at the bound on
such chases (`rawChaseBound`) with no verdict, before it reached the case of the attack.  It now
splits the term on the variants of `exp` first, where it stands (`Reduction.variants t t`,
`Search.kuSplit?`): the cases where `?Y` is `DH-neutral` or an exponentiation say what the key is,
and the one where `?Y^~x` keeps its symbol marks it irreducible (`Constraint.irreducible`), against
which the rules of other heads close at once.  The attack is found: `certify` reports the one
where the attacker sends `DH-neutral`.

A term the sorts of its arguments leave one case, `'g'^~x` with `~x` fresh, is not split: its
split would only mark it (`Checker.oneCase`).
-/

@[expose] public section

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/dh_received_key.spthy"

namespace DHReceivedKey

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

/-- A term pattern of the model. -/
abbrev Pat := protocolSig.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def expP (b e : Pat) : Pat := .func .exp [b, e]

/-- `KU(?0^?1)` logged at `#0`, with `?1` a fresh name. -/
private def keyCtx : Ctx protocolSig :=
  [.observed (.KU (expP (mv 0) (mv 1))) ⟨0⟩, .termCondition (.isFresh (mv 1))]

/-! The split before the chase (`kuSplit?`): of `?0^?1`, which no condition marks; not of it
once a normal-form condition does, nor once the path has split it, nor of `'g'^?1`, which the
sorts leave one case. -/

#guard match kuSplit? registry {} keyCtx {} (expP (mv 0) (mv 1)) with
  | some (.variants l r) => l == expP (mv 0) (mv 1) && r == l
  | _ => false

#guard (kuSplit? registry {} (.irreducible (expP (mv 0) (mv 1)) :: keyCtx) {}
  (expP (mv 0) (mv 1))).isNone

#guard (kuSplit? registry {} keyCtx { variantSplit := [(expP (mv 0) (mv 1), expP (mv 0) (mv 1))] }
  (expP (mv 0) (mv 1))).isNone

#guard (kuSplit? registry {} keyCtx {} (expP (.const "g") (mv 1))).isNone

/-! Where a source table has an entry for `exp` in normal form (`Search.tableGoals`), as a graph
source, whose use asks the using context for the condition, `'g'^?1` is split all the same: its
one case adds `irreducible ('g'^?1)` (`Search.sourceNeedsNormal`). -/

/-- An entry whose goal is `KU(exp(?0, ?1))` in normal form; its plan is not read here. -/
private def normalExpEntry : SourceEntry protocolSig :=
  { goal := Search.bareGoal (expP (mv 0) (mv 1)) (normal := true), plan := .leaf .lean,
    leaves := [] }

#guard match kuSplit? registry { graphSources := SourceEntry.graphSources [normalExpEntry] }
    keyCtx {} (expP (.const "g") (mv 1)) with
  | some (.variants l r) => l == expP (.const "g") (mv 1) && r == l
  | _ => false

/-! The search with the rules alone: the model's source table, which the frontend registers, is
left out.  With it `certify` finds the same attack, but the search allocates about four times as
much on the way (its interpretation 9.6 s against 2.2 s) and exceeds the default heartbeat limit
(`LIMITATIONS.md`, source tables). -/

local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

-- The key is not secret: the attacker sends `'g'` for the share, and the key is `'g'^~x`, which
-- he receives; or he sends `DH-neutral`, and the key is `DH-neutral`, which he constructs.  The
-- leaves of the search include the leaves of both attacks, and `certify` builds the trace from the
-- first leaf the search stopped at for want of a move (`Search.certifyData`), the leaf where he
-- sends `DH-neutral`.
/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. ku_DH_neutral: [] --[KU(DH_neutral())]-> [KU(DH_neutral())]
  1. isend: [KU(DH_neutral())] --[K(DH_neutral())]-> [In(DH_neutral())]
  2. fr: [] --[FreshBuiltin(~1)]-> [Fr(~1)]
  3. Init_1: [Fr(~1)] --[]-> [Init(~1), Out(exp($g, ~1))]
  4. Init_2: [Init(~1), In(DH_neutral())] --[InitKey(DH_neutral())]-> []
  5. isend: [KU(DH_neutral())] --[K(DH_neutral())]-> [In(DH_neutral())]
-/
#guard_msgs in
example : Lemmas.key_secret := by
  certify

end DHReceivedKey

end Tamalean.Test.Spthy
