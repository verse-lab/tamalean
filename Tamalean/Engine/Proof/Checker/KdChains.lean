import Tamalean.Engine.Proof.Constraints.OpenEquality
import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Syntax.Deconstruction

/-!
# Where a `KD` comes from: chains of deconstruction steps

Tamarin does not solve a `KD` premise backward, rule by rule: that search does not end, since a
deconstruction rule has a `KD` premise of a larger term.  It solves it from the far end
(`solvePremise` and `solveChain`, `lib/theory/src/Theory/Constraint/Solver/Goals.hs`): the
premise is the end of a *chain* that starts at the `KD` a received output gives, and the chain
is unfolded forward, one deconstruction rule at a time, each step reading a smaller term.

The reduction here is the first of the two, on the chain constraint `Constraint.kdChain`:

* `checkKdSourceReduction` (`Reduction.kdSource`): a `KD` in a state comes from a received
  output through a chain.

The step it adds is a step of the context: its rule, its premises, its conclusion and its
place in the order are recorded as any step's are (`stepRecord`, from the rule's instance), so
the reductions and closers that read steps read it.

It is sound on every trace of a registry in which only `irecv` and deconstruction rules conclude
`KD` (`GRuleRegistry.kdFromOutputsB`).  It is an arm of the checker over non-redundant traces
(`checkReductionR`), which accepts it when the criteria's evidence records that fact
(`CriteriaData.kdChains`); the checker over every trace rejects it.

The proofs about these definitions are in `KdChainsSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The record of a step

What a context records of a step it adds, built from the step's rule instance: a rule and the
patterns of its parameters.  One builder for every such step, so that whatever adds the same
step (a reduction here, a source case that names its steps) adds the same constraints. -/

/-- The premises `Ps` of a rule instance at `#d`, the first of them at position `i`: each as a
premise of the step, and also as a fact in the state there, unless its position is in `linked`.
A linked premise is one a step recorded with this one supplies; placed in the state it would be
a fact to solve a second time. -/
def premiseRecord (σ : TermMetaId → Sig.GTermPattern) (linked : List Nat) (d : TimeMetaId) :
    Nat → List (GFactPattern Sig) → Ctx Sig
  | _, [] => []
  | i, P :: Ps =>
      (if linked.contains i then [.premiseAt (P.subst σ) d]
        else [.factInState (P.subst σ) d, .premiseAt (P.subst σ) d]) ++
      premiseRecord σ linked d (i + 1) Ps

/-- **The record of a step** at `#d`: the instance of the rule `lr` whose parameters `σ` gives.
The rule, its premises (`premiseRecord`, with the positions `linked` of those another recorded
step supplies), and its conclusions.  Actions and side conditions are not recorded: the rules it
is used for, `irecv` and the deconstruction rules, have none. -/
def stepRecord (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern)
    (linked : List Nat) (d : TimeMetaId) : Ctx Sig :=
  .ruleAt lr d :: (premiseRecord σ linked d 0 lr.rule.premises ++
    lr.rule.conclusions.map fun C => .conclusionAt (C.subst σ) d)

/-- **The record of a receiving step**: the instance of `irecv` that receives `t` at `#c`,
before `#stop`.  Its premise `Out t` is a fact in the state at `#c` unless `linked` says that a
step recorded with it sends `t`. -/
def recvRecord (t : Sig.GTermPattern) (c stop : TimeMetaId) (linked : Bool := false) :
    Ctx Sig :=
  stepRecord (AttackerRules.irecv Sig) (fun _ => t) (if linked then [0] else []) c ++
    [Constraint.ltIdx c stop]

/-! ## Where a `KD` comes from -/

/-- **The case of `kdSource u s`**: a step of `irecv` at a fresh slot `#c` before `#s`, which
receives a fresh message `?t` (`recvRecord`: `Out ?t` is its premise and a fact in the state
there, `KD ?t` its conclusion), and the chain from that `KD ?t` to `KD u` before `#s`. -/
def kdSourceBranch (ctx : Ctx Sig) (u : Sig.GTermPattern) (s : TimeMetaId) : Ctx Sig :=
  let c : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  let t : Sig.GTermPattern := .metaVar ⟨ctxTermCeil ctx⟩
  recvRecord t c s ++ [.kdChain t c u s] ++ ctx

/-- **The `kdSource u s` reduction**, when `enabled`: the context's `KD u` in the state at `#s`
was extracted from a received output: one branch, `kdSourceBranch`.

Tamarin's `solvePremise` for a `KD` premise (`Goals.hs`) adds the same node and chain, and then
solves the node's `Out` premise at once, by a case split over the rules that conclude an `Out`.
Here that split is the next reduction, `producer (.Out ?t)`, whose cases define `?t` as an
output's pattern. -/
def checkKdSourceReduction (enabled : Bool) (ctx : Ctx Sig) (u : Sig.GTermPattern)
    (s : TimeMetaId) : Option (List (Ctx Sig)) :=
  if enabled && ctx.contains (.factInState (.KD u) s) then some [kdSourceBranch ctx u s]
  else none

end Tamalean.Core.Refutation.Checker
