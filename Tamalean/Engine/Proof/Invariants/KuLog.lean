import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant

/-!
# Attacker knowledge between facts and actions

Three reductions connect the attacker's facts to the actions lemmas are stated on, each gated by a
property of the registry decided once:

* `kuLog`: every rule that concludes `KU p` also logs the action `KU p` (the attacker's
  `coerce`, `pub`, `gen_fresh` and construction rules do; protocol rules conclude no `KU`;
  `kuLoggedB`).  So a `KU t` fact reachable at `#s` was logged as the action `KU t` at some step
  before `#s` (Tamarin's rule turning a `KU` premise into a `KU` action), and a lemma whose guard
  mentions `KU` matches against it.
* `kuFact`: conversely, every rule logging `KU p` concludes `KU p` (`kuConcludedB`), so a logged
  `KU t` at `#j` is a reachable fact at the slot right after `#j`, with no step between them,
  whose sources the search then solves, as Tamarin solves a `KU` action by the rule instance at
  `#j`: whatever produced it happened at or before `#j`.
* `inLog`: every rule concluding `In p` is the attacker's send, which logs `K p` and has the
  premise `KU p` (`inFromSendB`), so a reachable `In t` was sent at a step before, with `K t` and
  a reachable `KU t` there.

The proofs about these definitions are in `KuLogSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-- Every rule concluding `KU p` logs the action `KU p`. -/
def kuLoggedB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    match fp with
    | .KU p => decide (GActionPattern.KU p ∈ lr.rule.actions)
    | _ => true

/-- **The `kuLog t s` reduction**: the context's reachable `KU t` at `#s` was logged as the
action `KU t` at a fresh slot before `#s`. -/
def checkKuLogReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (s : TimeMetaId) : Option (List (Ctx Sig)) :=
  if kuLoggedB registry && ctx.contains (.factInState (.KU t) s) then
    let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    some [[Constraint.observed (.KU t) p, Constraint.ltIdx p s] ++ ctx]
  else none

/-! ## A logged `KU` is reachable right after its step -/

/-- Every rule logging the action `KU p` concludes `KU p`. -/
def kuConcludedB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.actions.all fun ap =>
    match ap with
    | .KU p => decide (GFactPattern.KU p ∈ lr.rule.conclusions)
    | _ => true

/-- No step lies strictly between `s` and `t`: `∀#k. ¬(#s < #k) ∨ ¬(#k < #t)`, the bound `k`
distinct from both.  The ordering reasoning (`before`, `adjEdges`) reads it off as `#x ≤ #s` for
every `#x < #t` of the context, and `#t ≤ #y` for every `#s < #y`. -/
def Constraint.adjacent (s t k : TimeMetaId) : Constraint Sig :=
  .formula (.allT k (.or (.atom false (.tLt s k)) (.atom false (.tLt k t))))

/-- **The `kuFact t j` reduction**: the context's logged `KU t` at `#j` is reachable at a fresh
slot `#p` right after `#j`: `#j < #p`, and no step lies strictly between them
(`Constraint.adjacent`), since `#p` is `#j + 1`.  The sources of the reachable `KU t` (the
exposure analysis, say) then take over: they place its producing step before `#p`, hence at or
before `#j`, and everything that step needs strictly before `#j`.  Tamarin solves a `KU t`
action at `#j` by the attacker's rule instance at `#j` itself (`solveAction`, CR-rule `S_at`,
in `Theory/Constraint/Solver/Goals.hs`), whose premises lie before `#j` (`DG2_{2,u}`, in
`Reduction.hs`).  Here the producing step lies at or before `#j`, which gives the ordering
reasoning (`before`) the same consequences for everything that step needs. -/
def checkKuFactReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (j : TimeMetaId) : Option (List (Ctx Sig)) :=
  if kuConcludedB registry && ctx.contains (Constraint.observed (.KU t) j) then
    let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    some [[Constraint.factInState (.KU t) p, Constraint.ltIdx j p,
      Constraint.adjacent j p ⟨ctxSlotCeil ctx + 1⟩] ++ ctx]
  else none

/-! ## A received message was sent: `In t` comes from the attacker's `isend` -/

/-- Every rule concluding `In p` logs `K p` and has the premise `KU p` (the attacker's
`isend`, `[KU x] --[K x]-> [In x]`; protocol rules conclude no `In`). -/
def inFromSendB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    match fp with
    | .In p => decide (GActionPattern.K p ∈ lr.rule.actions) &&
        decide (GFactPattern.KU p ∈ lr.rule.premises)
    | _ => true

/-- **The `inLog t s` reduction**: the context's reachable `In t` at `#s` was sent at a fresh
slot `#p` before `#s`, which logged `K t` and had `KU t` available.  Tamarin inserts this
`isend` node as soon as an `In` premise appears. -/
def checkInLogReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (s : TimeMetaId) : Option (List (Ctx Sig)) :=
  if inFromSendB registry && ctx.contains (.factInState (.In t) s) then
    let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    some [[Constraint.observed (.K t) p, Constraint.factInState (.KU t) p,
      Constraint.ltIdx p s] ++ ctx]
  else none

end Tamalean.Core.Refutation.Checker
