module

import Tamalean.Engine.Proof.Sources.GraphSources
public import Tamalean.Engine.Proof.Checker.Exploit

/-!
# The cases of a graph source that an invariant proves

Some sources of the attacker's knowledge rest on an invariant of the model's rules, proved by an
induction over the trace, and not on a checked plan: the exposure analysis says through which
honest output a fresh name reaches the attacker, the keyed origin that a signature was sent by an
honest role or built by the attacker.  Each such proof finds **a step before the goal**, in every
trace where the goal holds: the output's step, the signature's sender, its construction.

As a graph source (`GraphSource`) the goal is an action, `KU(q)` logged at `#0` (`kuGoal`), and
each case is a part of a constraint graph with two nodes:

* **the step at the goal**, `#0`: a node of a rule with an action `KU p` that can be the goal's
  (`goalStepCase`), as `solveAction` adds it, with its premises exploited; where `p` is a
  metavariable the instance has `q` for it, and otherwise every parameter is a new metavariable
  and the case has the equation of `q` with the action's pattern.  `goalSteps` lists the rules'
  actions `KU p` that a source keeps there: a source drops the actions its invariant shows never
  log the goal, a public name's, say;
* **the witness**, at a slot before `#0`: the node of the step the invariant finds, with its side
  conditions and actions and its premises exploited (`witnessCase`).

The local names of a case are above the goal's (`?1`, … and `#1`, …), so they are renamed above
the using context's supply at a use (`GraphSource.caseAt`).

The proofs about these definitions are in `GraphSourceCasesSound.lean`; the sources that use them
are in `ExposureCover.lean`, `KeyedOrigin.lean` and the theories' packages.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The goal of a graph source of `KU(q)`**: the action `KU(q)` logged at `#0`. -/
def kuGoal (q : Sig.GTermPattern) : Ctx Sig :=
  [Constraint.observed (.KU q) ⟨0⟩]

/-- **The instance of the step at the goal**, a rule with the action `KU p`: the goal's term `q`
for the metavariable `p` is, where it is one, and a new metavariable from `off` up for every
other parameter. -/
def goalStepSubst (q p : Sig.GTermPattern) (off : Nat) : TermMetaId → Sig.GTermPattern :=
  fun x => match p with
    | .metaVar y => if x = y then q else .metaVar ⟨off + x.val⟩
    | _ => .metaVar ⟨off + x.val⟩

/-- **The equation of the step at the goal**: none where the action's pattern `p` is a
metavariable, which the instance makes `q`; otherwise that `q` is the action's pattern under the
instance. -/
def goalStepEquations (q p : Sig.GTermPattern) (off : Nat) : Ctx Sig :=
  match p with
  | .metaVar _ => []
  | _ => [Constraint.eqTerm q (p.subst (goalStepSubst q p off))]

/-- **The step at the goal** `#0` of a graph source of `KU(q)`: the node of the rule `R`, whose
action `KU p` logs the goal, with the instance `goalStepSubst`, its side conditions and actions
(`nodeBody`), its premises exploited at the slots from `base` on (`withExploit`), and the
equation of the action's pattern with `q` (`goalStepEquations`). -/
def goalStepCase (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (q p : Sig.GTermPattern) (R : GLawfulProtocolRule Sig) (off base : Nat) : Ctx Sig :=
  withExploit registry (nodeBody (Node.ofSubst R (goalStepSubst q p off)) ⟨0⟩) base ++
    goalStepEquations q p off

/-- **The steps a source keeps at the goal**: each rule of the registry with each of its actions
`KU p` that `keep` keeps, in the registry's order. -/
def goalSteps (registry : GRuleRegistry Sig)
    (keep : GLawfulProtocolRule Sig → Sig.GTermPattern → Bool) :
    List (GLawfulProtocolRule Sig × Sig.GTermPattern) :=
  registry.rules.flatMap fun R => R.rule.actions.filterMap fun A => match A with
    | .KU p => if keep R p then some (R, p) else none
    | _ => none

/-- **The witness of a case**: the node of the rule `R` at `s` with the instance `θ`, its side
conditions and actions (`nodeBody`), its premises exploited at the slots from `base` on
(`withExploit`), and `s` before the goal's slot `#0`. -/
def witnessCase (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (R : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern) (s : TimeMetaId)
    (base : Nat) : Ctx Sig :=
  withExploit registry (nodeBody (Node.ofSubst R θ) s) base ++ [Constraint.ltIdx s ⟨0⟩]

end Tamalean.Core.Refutation.Checker
