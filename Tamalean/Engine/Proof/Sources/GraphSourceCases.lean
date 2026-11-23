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

**The cases the criteria rule out.**  Over every trace a construction whose application
normalizes to the goal's term can log it too (`exp(x, one)` is `x`), so a source certified over
every trace has a case for such a step at the goal.  The criteria's normal construction keeps no
trace in which a construction at a symbol of the theory concludes a term off the theory's layer,
such as a name or a signature.  So a source without those cases is certified over the traces the
criteria keep where the source with them is certified over every trace
(`GraphSource.ExtendsOn.of_union`, `onLayer_of_constructionAtGoal`), given the model's check that
the steps it leaves out are those constructions (`stepsAreTheoryConstructions`); the cases are
renamed safely whatever the use, having no binder (`Constraint.binderFree`).  No model registers
a source in that form now.  For its criteria a model registers the entries of a source table
computed under them (`DefaultGraphSourcesUnderCriteria`), possibly with an invariant source in its
form over every trace, whose certificate holds over the traces any criteria keep;
`certify_all_traces` reads the sources over every trace (`DefaultGraphSources`).

The proofs about these definitions are in `GraphSourceCasesSound.lean` and
`GraphSourceSplitSound.lean`; the sources that use them are in `ExposureCover.lean`,
`KeyedOrigin.lean` and the theories' packages.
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

/-! ## The cases the criteria rule out -/

/-- **A constraint without a binder or a normal-form condition**: an atom, or a constraint of
another kind than a formula, `irreducible` and `irreducibleAC`.  Its renaming at a use is always
safe (`Constraint.renameSafe`); the cases above have only such constraints. -/
def Constraint.binderFree : Constraint Sig → Bool
  | .formula (.atom _ _) => true
  | .formula _ => false
  | .irreducible _ | .irreducibleAC _ => false
  | _ => true

/-- **Every step that `keep` keeps at the goal is a construction at a symbol of `inT`**: an
action `KU(f(…))` of the construction rule of `f` (`AttackerRules.kuApplyRule`), for `f` of `inT`.
What a model checks, by `decide`, of the steps a source leaves out for the traces the criteria
keep, which normal construction rules out at the goal of a term off the theory's layer
(`GraphSource.ExtendsOn.of_union`).  No model uses it now (see the module doc). -/
def stepsAreTheoryConstructions (registry : GRuleRegistry Sig)
    (keep : GLawfulProtocolRule Sig → Sig.GTermPattern → Bool) (inT : Sig.FunSym → Bool) : Bool :=
  (goalSteps registry keep).all fun st => match st.2 with
    | .func f _ => inT f && decide (st.1.rule = AttackerRules.kuApplyRule Sig f)
    | _ => false

end Tamalean.Core.Refutation.Checker
