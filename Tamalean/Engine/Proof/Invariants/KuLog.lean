import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Normalized.RegistryEvidence
import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant

/-!
# Attacker knowledge between facts and actions

Two reductions connect the attacker's facts to the actions lemmas are stated on, each gated by a
fact about the registry's rules that the registry's evidence records (`RegistryEvidence`), decided
once per model:

* `kuLog`: every rule that concludes `KU p` also logs the action `KU p` (the attacker's
  `coerce`, `pub`, `gen_fresh` and construction rules do; protocol rules conclude no `KU`;
  `RegistryEvidence.kuLogged`).  So a `KU t` fact reachable at `#s` was logged as the action
  `KU t` at some step before `#s` (Tamarin's rule turning a `KU` premise into a `KU` action), and
  a lemma whose guard mentions `KU` matches against it.
* `kuFact`: conversely, every rule logging `KU p` concludes `KU p`
  (`RegistryEvidence.kuConcluded`), so a logged `KU t` at `#j` is a reachable fact at the slot
  right after `#j`, with no step between them, whose sources the search then solves, as Tamarin
  solves a `KU` action by the rule instance at `#j`: whatever produced it happened at or before
  `#j`.

A received message needs no reduction: every rule concluding `In p` is the attacker's send,
`[KU p] --[K p]-> [In p]` (`RegistryEvidence.inOnlyFromSend`), and the checker adds that sending
step with every node that has an `In` premise (`withExploit`), as Tamarin does.

The proofs about these definitions are in `KuLogSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-- **The `kuLog t s` reduction**: the context's reachable `KU t` at `#s` was logged as the
action `KU t` at a fresh slot before `#s`, when every rule concluding `KU p` logs `KU p`. -/
def checkKuLogReduction (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (t : Sig.GTermPattern) (s : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if E.kuLogged && ctx.expand.contains (.factInState (.KU t) s) then
    let p : TimeMetaId := ⟨next.slot⟩
    some [next.case [Constraint.observed (.KU t) p, Constraint.ltIdx p s] ctx]
  else none

/-! ## A logged `KU` is reachable right after its step -/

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
def checkKuFactReduction (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if E.kuConcluded && ctx.expand.contains (Constraint.observed (.KU t) j) then
    let p : TimeMetaId := ⟨next.slot⟩
    some [next.case [Constraint.factInState (.KU t) p, Constraint.ltIdx j p,
      Constraint.adjacent j p ⟨next.slot + 1⟩] ctx]
  else none

end Tamalean.Core.Refutation.Checker
