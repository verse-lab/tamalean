import Tamalean.Engine.Proof.Constraints.OpenEquality
import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Syntax.Deconstruction
import Tamalean.Engine.Normalized.RegistryEvidence

/-!
# Where a `KD` comes from: chains of deconstruction steps

Tamarin does not solve a `KD` premise backward, rule by rule: that search does not end, since a
deconstruction rule has a `KD` premise of a larger term.  It solves it from the far end
(`solvePremise` and `solveChain`, `lib/theory/src/Theory/Constraint/Solver/Goals.hs`): the
premise is the end of a *chain* that starts at the `KD` a received output gives, and the chain
is unfolded forward, one deconstruction rule at a time, each step reading a smaller term.

The two reductions here are those two steps, on the chain constraint `Constraint.kdChain`:

* `checkKdSourceReduction` (`Reduction.kdSource`): a `KD` in a state comes from a received
  output through a chain;
* `checkChainStepReduction` (`Reduction.chainStep`): a chain ends at its start, or its first
  step is an instance of one of the registry's deconstruction rules.

Each step they add is a step of the context: its rule, its premises, its conclusion and its
place in the order are recorded as any step's are (`stepRecord`, from the rule's instance), so
the reductions and closers that read steps (the merges, the ordering of a deconstruction before
a construction, the cycle closer) read a chain's steps.

Both are sound on every trace of the registry, and both checkers accept them (`checkReduction`).
`kdSource` needs that only `irecv` and deconstruction rules conclude `KD`
(`GRuleRegistry.kdFromOutputs`), which the registry's evidence records
(`RegistryEvidence.kdFromOutputs`); `chainStep` needs no fact about the registry.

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

/-- **The `kdSource u s` reduction**, when only `irecv` and deconstruction rules conclude `KD`
(`RegistryEvidence.kdFromOutputs`): the context's `KD u` in the state at `#s` was extracted from
a received output: one branch, `kdSourceBranch`.

Tamarin's `solvePremise` for a `KD` premise (`Goals.hs`) adds the same node and chain, and then
solves the node's `Out` premise at once, by a case split over the rules that conclude an `Out`.
Here that split is the next reduction, `producer (.Out ?t)`, whose cases define `?t` as an
output's pattern. -/
def checkKdSourceReduction (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (ctx : Ctx Sig) (u : Sig.GTermPattern) (s : TimeMetaId) : Option (List (Ctx Sig)) :=
  if E.kdFromOutputs && ctx.expand.contains (.factInState (.KD u) s) then
    some [kdSourceBranch ctx u s]
  else none

/-! ## One step of a chain -/

/-- The positions of the `KD` premises among `Ps`, the first of which is at position `i`. -/
def kdPositions : Nat → List (GFactPattern Sig) → List Nat
  | _, [] => []
  | i, .KD _ :: Ps => i :: kdPositions (i + 1) Ps
  | i, _ :: Ps => kdPositions (i + 1) Ps

/-- **The record of a chain's step**: the instance of the deconstruction rule `lr`, whose
parameters `σ` gives, at `#d`, after the step at `#prev` that concludes the `KD` it reads and
before `#stop`.  Its `KD` premise is linked: it is recorded as a premise of the step and not
placed in the state, since the step at `#prev` supplies it, as Tamarin marks that premise goal
solved (`extendAndMark`, `Goals.hs`).  Each `KU` premise, a key, is a premise of the step and a
fact in the state there. -/
def chainNode (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern)
    (prev d stop : TimeMetaId) : Ctx Sig :=
  [Constraint.ltIdx prev d, Constraint.ltIdx d stop] ++
    stepRecord lr σ (kdPositions 0 lr.rule.premises) d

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
  (`chainNode`), the equations of its `KD` premise with `t`, and the chain from its conclusion
  to `KD u` before `#s`.

Tamarin's `solveChain` (`Goals.hs`) has these cases: the edge from the chain's start to its end,
and, for each deconstruction rule, a new node whose first premise the start is linked to, with
the chain from its conclusion.  The rule's other premises are `KU` facts in the state at `#d`
here; Tamarin turns each into a `KU` action before the node at once, which `kuLog` does. -/
def chainStepBranches (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (c : TimeMetaId) (u : Sig.GTermPattern) (s : TimeMetaId) : List (Ctx Sig) :=
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  let d : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  let σ := Bindings.toSubstOffset ([] : Bindings Sig) (ctxTermCeil ctx)
  (match unifyParts registry.theory (res t) (res u) with
    | some eqs => [eqs.map (fun e => Constraint.eqTerm e.1 e.2) ++ ctx]
    | none => []) ++
  registry.rules.filterMap fun lr =>
    match DeconstructionFirst.destruction? lr.rule with
    | some (carrier, _, ρ) =>
        match unifyParts registry.theory (carrier.subst σ) (res t) with
        | some eqs =>
            some (chainNode lr σ c d s ++ eqs.map (fun e => Constraint.eqTerm e.1 e.2)
              ++ [.kdChain (ρ.subst σ) d u s] ++ ctx)
        | none => none
    | none => none

/-- **The `chainStep t c u s` reduction**: the context has the chain from `KD t` at `#c` to `KD u`
before `#s`; its cases are `chainStepBranches`.  It needs no fact about the registry: a chain's
steps are of deconstruction rules by what a chain is.  It is accepted whatever `t` is after the
definitions.  Tamarin does not extend a chain that starts at a message variable (`solveChain`,
and `openGoals`): there every rule is a case, and the chain waits until the variable has a
value. -/
def checkChainStepReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (c : TimeMetaId) (u : Sig.GTermPattern) (s : TimeMetaId) :
    Option (List (Ctx Sig)) :=
  if ctx.contains (.kdChain t c u s) then
    some (chainStepBranches registry ctx t c u s)
  else none

end Tamalean.Core.Refutation.Checker
