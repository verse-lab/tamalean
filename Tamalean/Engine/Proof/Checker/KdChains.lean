module

public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Engine.Syntax.Deconstruction
public import Tamalean.Engine.Normalized.RegistryEvidence
public import Tamalean.Engine.Proof.Checker.Exploit
public import Tamalean.Engine.Proof.Checker.NodeBinding
public import Tamalean.Engine.Proof.Checker.NodeEq
public import Tamalean.Engine.Normalized.NodeNormal

/-!
# Where a `KD` comes from: chains of deconstruction steps

Tamarin does not solve a `KD` premise backward, rule by rule: that search does not end, since a
deconstruction rule has a `KD` premise of a larger term.  It solves it from the far end
(`solvePremise` and `solveChain`, `lib/theory/src/Theory/Constraint/Solver/Goals.hs`): the
premise is the end of a *chain* that starts at the `KD` a received output gives, and the chain
is unfolded forward, one deconstruction rule at a time, each step reading a smaller term.

The reductions here are those two steps, on the chain between two positions of nodes
(`Constraint.chain`):

* `kdPremiseBranch`, the case of `Reduction.solvePremise` on a `KD` premise of a node: a node of
  `irecv` at a fresh slot, and the chain from its conclusion to the premise;
* `checkChainStepAtReduction` (`Reduction.chainStep s k t l`): the chain ends, an edge from its
  start to its end; or its first link goes into the `KD` premise of a step of one of the
  registry's deconstruction rules, unified with the chain's start (`unifyTerm`,
  `NodeBinding.lean`), and the chain goes on from that step's conclusion.

Each step they add is a step of the context: a node, with its place in the order, recorded as
any step's is (`stepRecord`, from the rule's instance), so the reductions and closers that read
steps (the merges, the ordering of a deconstruction before a construction, the cycle closer) read
a chain's steps.

Both are sound on every trace of the registry, and both checkers accept them (`checkReduction`).
The case of a `KD` premise needs that only `irecv` and deconstruction rules conclude `KD`
(`GRuleRegistry.kdFromOutputs`), which the registry's evidence records
(`RegistryEvidence.kdFromOutputs`); a chain's step needs no fact about the registry.

The proofs about these definitions are in `KdChainsSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The record of a step

What a context records of a step it adds, built from the step's rule instance: the step as a
node, a rule and the patterns of its parameters (`Node.ofSubst`).  One builder for every such
step, so that whatever adds the same step (a reduction here, a source case that names its steps)
adds the same constraint. -/

/-- **The record of a step** at `#d`: the node of the instance of the rule `lr` whose parameters
`σ` gives.  Its premises and its conclusions are the node's, which every reader of a step reads
(the merges, the ordering of a deconstruction before a construction).  The rules it is used for,
`irecv` and the deconstruction rules, have no action and no side condition.  Every premise of
the node is a fact in the state at it, the `KD` one of a chain's step too, which the step before
supplies: a node records no link (Tamarin's edge). -/
def stepRecord (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern)
    (d : TimeMetaId) : Ctx Sig :=
  [.node d (Node.ofSubst lr σ)]

/-! ## The equation of two patterns -/

/-- The equations between parts that `l = r` comes to below the symbols at which the carrier
normalizes argument-wise, at the arity of the application (`GTheory.splitsArgs`), to depth `n`:
two applications of one such symbol are equal exactly when their arguments are, an equation of a
term with itself is dropped, and any other equation is kept whole. -/
def unifyPartsN (argwise : Sig.FunSym → Nat → Bool) :
    Nat → Sig.GTermPattern → Sig.GTermPattern → List (Sig.GTermPattern × Sig.GTermPattern)
  | 0, l, r => if l = r then [] else [(l, r)]
  | n + 1, l, r =>
      if l = r then [] else
      match l, r with
      | .func f as, .func g bs =>
          if f = g ∧ argwise f as.length = true ∧ as.length = bs.length then
            (as.zip bs).flatMap fun p => unifyPartsN argwise n p.1 p.2
          else [(l, r)]
      | _, _ => [(l, r)]

/-- **What the equation of two patterns comes to**: `none` when the theory tells the two apart
(`GTheory.clashTerm`), so that no valuation makes them equal; otherwise the equations between
their parts (`unifyPartsN`), which a context's definitions read as the values of the
metavariables on either side.  Tamarin unifies the two facts of an edge (`insertEdges`,
`Theory/Constraint/Solver/Reduction.hs`); this is the part of that unification the checker does
without a substitution: it keeps the equations, as every reduction does. -/
def unifyParts (T : GTheory Sig) (l r : Sig.GTermPattern) :
    Option (List (Sig.GTermPattern × Sig.GTermPattern)) :=
  if T.clashTerm l r then none else some (unifyPartsN T.splitsArgs alignDepth l r)

/-! ## Chains by positions -/

/-- **The case of `solvePremise t l` on a `KD` premise**: a step of `irecv` at a fresh slot `#r`,
which receives a fresh message `?o` (`stepRecord`: its node, whose premise `Out ?o` is left a
goal and whose conclusion is `KD ?o`), and the chain from that conclusion to premise `l` of the node
at `#t`, which orders `#r` before `#t`.  Tamarin's `solvePremise` for a `KD` premise (`Goals.hs`)
adds the same node and chain goal, and solves the node's `Out` premise at once; here that is the
next reduction, `solvePremise #r 0`. -/
def kdPremiseBranch (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) :
    Supply × Ctx Sig :=
  let r : TimeMetaId := ⟨next.slot⟩
  let o : Sig.GTermPattern := .metaVar ⟨next.term⟩
  next.case T (stepRecord (AttackerRules.irecv Sig) (fun _ => o) r ++ [.chain r 0 t l]) ctx

/-- **The cases of one link of the chain** from the conclusion `k` of `#s`, `KD a`, to the premise
`l` of `#t`, `KD u`, read after the context's definitions:

* the chain ends: the edge from conclusion `k` of `#s` to premise `l` of `#t`, and the equations
  between the parts of `a` and `u` (`unifyParts`; no case when the theory tells them apart);
* or its first link goes into the `KD` premise, at position `kd`, of a step of a deconstruction
  rule of the registry (`GProtocolRule.isDeconstruction`), one case per rule and `KD` premise
  whose pattern the theory does not tell apart from `a`: the rule's node at a fresh slot `#d`,
  from the unification of that premise with `a` (`unifyTerm`: the rule's parameters that face a
  part of `a` are that part in the instance, and only the equations the unification kept are
  recorded; `stepRecord`) and its `KU` premises logged before it (`withExploit`), the edge from
  conclusion `k` of `#s` to premise `kd` of `#d`, and the chain from its conclusion to premise
  `l` of `#t`.

Tamarin's `solveChain` (`Goals.hs`) has these cases: the edge from the chain's start to its end,
and, for each deconstruction rule, a new node whose `KD` premise the start is linked to, with the
chain from its conclusion; its `KU` premises are logged as it is inserted.  The edge and the
chain order `#s` before `#d` and `#d` before `#t`. -/
def chainStepAtBranches (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
    (a u : Sig.GTermPattern) : List (Supply × Ctx Sig) :=
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  let d : TimeMetaId := ⟨next.slot⟩
  (match unifyParts registry.theory (res a) (res u) with
    | some eqs =>
        [next.case registry.theory
          (Constraint.edge s k t l :: eqs.map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
    | none => []) ++
  registry.rules.flatMap fun lr =>
    if lr.rule.isDeconstruction then
      lr.rule.premises.zipIdx.filterMap fun (P, kd) =>
        match P with
        | .KD carrier =>
            if registry.theory.clashTerm carrier (res a) then none
            else (unifyTerm registry.theory (sortedParams lr) carrier (res a) ([], [])).map
              fun found =>
              next.case registry.theory (Constraint.edge s k d kd ::
                (withExploit registry (stepRecord lr (found.1.toSubstOffset next.term) d)
                    (next.slot + 1)
                  ++ found.equations next.term ++ [.chain d 0 t l])) ctx
        | _ => none
    else []

/-- **A case of a chain's first link into a step of the rule `lr`**, at the `KD` premise `kd` of
its node at the fresh slot `#d`, from the unification `found` of that premise with the chain's
start: the edge from conclusion `k` of `#s` into it, the step's node with its `KU` premises logged
before it (`withExploit`), the equations the unification kept, and the chain from the step's
conclusion to premise `l` of `#t`.  The cases of `chainStepAtBranches` that go into a step have
this form, and so do those of the chain step over non-redundant traces (`chainStepAtBranchesR`),
whose step at a union takes one element out. -/
def chainLinkCase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (next : Supply)
    (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
    (lr : GLawfulProtocolRule Sig) (kd : Nat) (found : Unified Sig) : Supply × Ctx Sig :=
  next.case registry.theory (Constraint.edge s k ⟨next.slot⟩ kd ::
    (withExploit registry (stepRecord lr (found.1.toSubstOffset next.term) ⟨next.slot⟩)
        (next.slot + 1)
      ++ found.equations next.term ++ [.chain ⟨next.slot⟩ 0 t l])) ctx

/-- **The `chainStep s k t l` reduction**: the context has the chain from conclusion `k` of `#s`
to premise `l` of `#t`, the first node it records at `#s` has the conclusion `KD a` there, and
the first node at `#t` the premise `KD u`; its cases are `chainStepAtBranches`.  It needs no
fact about the registry.  It is accepted whatever `a` is after the definitions; Tamarin does not
extend a chain that starts at a message variable (`solveChain`, and `openGoals`). -/
def checkChainStepAtReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.chain s k t l) then
    match ((nodesAt ctx s).head?).bind (·.conclusionN? registry.theory k),
        ((nodesAt ctx t).head?).bind (·.premiseN? registry.theory l) with
    | some (.KD a), some (.KD u) => some (chainStepAtBranches registry next ctx s k t l a u)
    | _, _ => none
  else none

end Tamalean.Engine.Refutation.Checker
