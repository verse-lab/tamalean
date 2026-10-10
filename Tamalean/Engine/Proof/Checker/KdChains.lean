import Tamalean.Engine.Proof.Constraints.OpenEquality
import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Syntax.Deconstruction
import Tamalean.Engine.Normalized.RegistryEvidence
import Tamalean.Engine.Proof.Checker.Exploit
import Tamalean.Engine.Proof.Checker.NodeBinding

/-!
# Where a `KD` comes from: chains of deconstruction steps

Tamarin does not solve a `KD` premise backward, rule by rule: that search does not end, since a
deconstruction rule has a `KD` premise of a larger term.  It solves it from the far end
(`solvePremise` and `solveChain`, `lib/theory/src/Theory/Constraint/Solver/Goals.hs`): the
premise is the end of a *chain* that starts at the `KD` a received output gives, and the chain
is unfolded forward, one deconstruction rule at a time, each step reading a smaller term.

The reductions here are those two steps, twice: on the chain between two positions of nodes,
`Constraint.chain`, and on the chain between two terms, `Constraint.kdChain`, which hand-written
plans use and which stays until the loose constraints go.

* `kdPremiseBranch`, the case of `Reduction.solvePremise` on a `KD` premise of a node: a node of
  `irecv` at a fresh slot, and the chain from its conclusion to the premise;
* `checkChainStepAtReduction` (`Reduction.chainStep s k t l`): the chain ends, an edge from its
  start to its end; or its first link goes into the `KD` premise of a step of one of the
  registry's deconstruction rules, unified with the chain's start (`unifyTerm`,
  `NodeBinding.lean`), and the chain goes on from that step's conclusion;
* `checkKdSourceReduction` (`Reduction.kdSource`): a `KD` in a state comes from a received
  output through a chain;
* `checkChainStepReduction` (`Reduction.kdChainStep`): a chain ends at its start, or its first
  step is an instance of one of the registry's deconstruction rules, unified with the chain's
  start.

Each step they add is a step of the context: a node, with its place in the order, recorded as
any step's is (`stepRecord`, from the rule's instance), so the reductions and closers that read
steps (the merges, the ordering of a deconstruction before a construction, the cycle closer) read
a chain's steps.

All are sound on every trace of the registry, and both checkers accept them (`checkReduction`).
Where a `KD` comes from needs that only `irecv` and deconstruction rules conclude `KD`
(`GRuleRegistry.kdFromOutputs`), which the registry's evidence records
(`RegistryEvidence.kdFromOutputs`); a chain's step needs no fact about the registry.

The proofs about these definitions are in `KdChainsSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The record of a step

What a context records of a step it adds, built from the step's rule instance: the step as a
node, a rule and the patterns of its parameters (`Node.ofSubst`).  One builder for every such
step, so that whatever adds the same step (a reduction here, a source case that names its steps)
adds the same constraint. -/

/-- **The record of a step** at `#d`: the node of the instance of the rule `lr` whose parameters
`σ` gives, and its conclusions next to it.  Its premises are the node's, read through the
context's expansion; its conclusions are recorded loose, since a node's record has a protocol
rule's only (`Node.recordedConclusions`) and the readers of a chain's steps read theirs (the
merges, the ordering of a deconstruction before a construction).  The rules it is used for,
`irecv` and the deconstruction rules, have no action and no side condition.  Every premise of
the node is a fact in the state at it, the `KD` one of a chain's step too, which the step before
supplies: a node records no link (Tamarin's edge). -/
def stepRecord (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern)
    (d : TimeMetaId) : Ctx Sig :=
  .node d (Node.ofSubst lr σ) :: (Node.ofSubst lr σ).conclusions.map (.conclusionAt · d)

/-- **The record of a receiving step**: the instance of `irecv` that receives `t` at `#c`,
before `#stop`.  Its premise `Out t` is a fact in the state at `#c`. -/
def recvRecord (t : Sig.GTermPattern) (c stop : TimeMetaId) : Ctx Sig :=
  stepRecord (AttackerRules.irecv Sig) (fun _ => t) c ++ [Constraint.ltIdx c stop]

/-! ## Where a `KD` comes from -/

/-- **The case of `kdSource u s`**: a step of `irecv` at a fresh slot `#c` before `#s`, which
receives a fresh message `?t` (`recvRecord`: `Out ?t` is its premise and a fact in the state
there, `KD ?t` its conclusion), and the chain from that `KD ?t` to `KD u` before `#s`.  The slot
and the metavariable are the next of the context's supply. -/
def kdSourceBranch (next : Supply) (ctx : Ctx Sig) (u : Sig.GTermPattern) (s : TimeMetaId) :
    Supply × Ctx Sig :=
  let c : TimeMetaId := ⟨next.slot⟩
  let t : Sig.GTermPattern := .metaVar ⟨next.term⟩
  next.case (recvRecord t c s ++ [.kdChain t c u s]) ctx

/-- **The `kdSource u s` reduction**, when only `irecv` and deconstruction rules conclude `KD`
(`RegistryEvidence.kdFromOutputs`): the context's `KD u` in the state at `#s` was extracted from
a received output: one branch, `kdSourceBranch`.

Tamarin's `solvePremise` for a `KD` premise (`Goals.hs`) adds the same node and chain, and then
solves the node's `Out` premise at once, by a case split over the rules that conclude an `Out`.
Here that split is the next reduction, `producer (.Out ?t)`, whose cases define `?t` as an
output's pattern. -/
def checkKdSourceReduction (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (u : Sig.GTermPattern) (s : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if E.kdFromOutputs && ctx.expand.contains (.factInState (.KD u) s) then
    some [kdSourceBranch next ctx u s]
  else none

/-! ## One step of a chain -/

/-- **The record of a chain's step**: the instance of the deconstruction rule `lr`, whose
parameters `σ` gives, at `#d`, after the step at `#prev` that concludes the `KD` it reads and
before `#stop` (`stepRecord`).  Its `KD` premise, which the step at `#prev` supplies (Tamarin
marks that premise goal solved, `extendAndMark`, `Goals.hs`), and each `KU` premise, a key, are
premises of the step and facts in the state there.  Each `KU` premise is also logged before the
step, at the slots from `base` on (`withExploit`), as Tamarin does when it inserts the node. -/
def chainNode (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern)
    (prev d stop : TimeMetaId) (base : Nat) : Ctx Sig :=
  [Constraint.ltIdx prev d, Constraint.ltIdx d stop] ++
    withExploit registry (stepRecord lr σ d) base

/-- The equations between parts that `l = r` comes to below the symbols at which the carrier
normalizes argument-wise, to depth `n`: two applications of one such symbol are equal exactly
when their arguments are, an equation of a term with itself is dropped, and any other equation
is kept whole. -/
def unifyPartsN (argwise : Sig.FunSym → Bool) :
    Nat → Sig.GTermPattern → Sig.GTermPattern → List (Sig.GTermPattern × Sig.GTermPattern)
  | 0, l, r => if l = r then [] else [(l, r)]
  | n + 1, l, r =>
      if l = r then [] else
      match l, r with
      | .func f as, .func g bs =>
          if f = g ∧ argwise f = true ∧ as.length = bs.length then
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
  if T.clashTerm l r then none else some (unifyPartsN T.argwise alignDepth l r)

/-- **The cases of one step of the chain** from `KD t` at `#c` to `KD u` before `#s`, read after
the context's definitions:

* the chain ends at its start: `t` is `u`, as the equations between their parts (`unifyParts`;
  no case when the theory tells them apart);
* or its first step is an instance of a deconstruction rule of the registry
  (`DeconstructionFirst.destruction?`), one case per rule whose `KD` premise the theory does not
  tell apart from `t`: the rule's instance at a fresh slot `#d` with `#c < #d < #s`
  (`chainNode`), from the unification of its `KD` premise with `t` (`unifyTerm`: the rule's
  parameters that face a part of `t` are that part in the instance, and only the equations the
  unification kept are recorded), and the chain from its conclusion to `KD u` before `#s`.

Tamarin's `solveChain` (`Goals.hs`) has these cases: the edge from the chain's start to its end,
and, for each deconstruction rule, a new node whose first premise the start is linked to, with
the chain from its conclusion.  The rule's other premises are `KU` facts in the state at `#d`
here, each logged before the node, as Tamarin does at once (`chainNode`). -/
def chainStepBranches (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (c : TimeMetaId) (u : Sig.GTermPattern) (s : TimeMetaId) :
    List (Supply × Ctx Sig) :=
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  let d : TimeMetaId := ⟨next.slot⟩
  (match unifyParts registry.theory (res t) (res u) with
    | some eqs => [next.case (eqs.map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
    | none => []) ++
  registry.rules.filterMap fun lr =>
    match DeconstructionFirst.destruction? lr.rule with
    | some (carrier, _, ρ) =>
        if registry.theory.clashTerm carrier (res t) then none
        else (unifyTerm registry.theory (sortedParams lr) carrier (res t) ([], [])).map
          fun found =>
          let σ := found.1.toSubstOffset next.term
          next.case (chainNode registry lr σ c d s (next.slot + 1)
            ++ found.equations next.term
            ++ [.kdChain (ρ.subst σ) d u s]) ctx
    | none => none

/-- **The `kdChainStep t c u s` reduction**: the context has the chain from `KD t` at `#c` to `KD u`
before `#s`; its cases are `chainStepBranches`.  It needs no fact about the registry: a chain's
steps are of deconstruction rules by what a chain is (the registry's evidence decides only
whether a step's `KU` premises are logged).  It is accepted whatever `t` is after the
definitions.  Tamarin does not extend a chain that starts at a message variable (`solveChain`,
and `openGoals`): there every rule is a case, and the chain waits until the variable has a
value. -/
def checkChainStepReduction (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (c : TimeMetaId) (u : Sig.GTermPattern) (s : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.kdChain t c u s) then
    some (chainStepBranches registry next ctx t c u s)
  else none

/-! ## Chains by positions -/

/-- **The case of `solvePremise t l` on a `KD` premise**: a step of `irecv` at a fresh slot `#r`,
which receives a fresh message `?o` (`stepRecord`: its node, whose premise `Out ?o` is left a
goal, and its conclusion `KD ?o`), and the chain from that conclusion to premise `l` of the node
at `#t`, which orders `#r` before `#t`.  Tamarin's `solvePremise` for a `KD` premise (`Goals.hs`)
adds the same node and chain goal, and solves the node's `Out` premise at once; here that is the
next reduction, `solvePremise #r 0`. -/
def kdPremiseBranch (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) :
    Supply × Ctx Sig :=
  let r : TimeMetaId := ⟨next.slot⟩
  let o : Sig.GTermPattern := .metaVar ⟨next.term⟩
  next.case (stepRecord (AttackerRules.irecv Sig) (fun _ => o) r ++ [.chain r 0 t l]) ctx

/-- **The cases of one link of the chain** from the conclusion `k` of `#s`, `KD a`, to the premise
`l` of `#t`, `KD u`, read after the context's definitions:

* the chain ends: the edge from conclusion `k` of `#s` to premise `l` of `#t`, and the equations
  between the parts of `a` and `u` (`unifyParts`; no case when the theory tells them apart);
* or its first link goes into the `KD` premise, at position `kd`, of a step of a deconstruction
  rule of the registry (`GProtocolRule.isDeconstruction`), one case per rule and `KD` premise
  whose pattern the theory does not tell apart from `a`: the rule's node at a fresh slot `#d`,
  from the unification of that premise with `a` (`unifyTerm`: the rule's parameters that face a
  part of `a` are that part in the instance, and only the equations the unification kept are
  recorded), its conclusions next to it (`stepRecord`) and its `KU` premises logged before it
  (`withExploit`), the edge from conclusion `k` of `#s` to premise `kd` of `#d`, and the chain
  from its conclusion to premise `l` of `#t`.

Tamarin's `solveChain` (`Goals.hs`) has these cases: the edge from the chain's start to its end,
and, for each deconstruction rule, a new node whose `KD` premise the start is linked to, with the
chain from its conclusion; its `KU` premises are logged as it is inserted.  The edge and the
chain order `#s` before `#d` and `#d` before `#t`. -/
def chainStepAtBranches (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
    (a u : Sig.GTermPattern) : List (Supply × Ctx Sig) :=
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  let d : TimeMetaId := ⟨next.slot⟩
  (match unifyParts registry.theory (res a) (res u) with
    | some eqs =>
        [next.case (Constraint.edge s k t l :: eqs.map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
    | none => []) ++
  registry.rules.flatMap fun lr =>
    if lr.rule.isDeconstruction then
      lr.rule.premises.zipIdx.filterMap fun (P, kd) =>
        match P with
        | .KD carrier =>
            if registry.theory.clashTerm carrier (res a) then none
            else (unifyTerm registry.theory (sortedParams lr) carrier (res a) ([], [])).map
              fun found =>
              next.case (Constraint.edge s k d kd ::
                (withExploit registry (stepRecord lr (found.1.toSubstOffset next.term) d)
                    (next.slot + 1)
                  ++ found.equations next.term ++ [.chain d 0 t l])) ctx
        | _ => none
    else []

/-- **The `chainStep s k t l` reduction**: the context has the chain from conclusion `k` of `#s`
to premise `l` of `#t`, the first node it records at `#s` has the conclusion `KD a` there, and
the first node at `#t` the premise `KD u`; its cases are `chainStepAtBranches`.  It needs no
fact about the registry.  It is accepted whatever `a` is after the definitions; Tamarin does not
extend a chain that starts at a message variable (`solveChain`, and `openGoals`). -/
def checkChainStepAtReduction (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.chain s k t l) then
    match ((nodesAt ctx s).head?).bind (·.conclusion? k),
        ((nodesAt ctx t).head?).bind (·.premise? l) with
    | some (.KD a), some (.KD u) => some (chainStepAtBranches registry next ctx s k t l a u)
    | _, _ => none
  else none

end Tamalean.Core.Refutation.Checker
