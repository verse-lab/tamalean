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

/-! ## The equation of two patterns -/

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

/-! ## PROTOTYPE, not for commit: Tamarin's chain step through xor

What the compiled search runs in place of `chainStepAtBranches` (`implemented_by` below); the
kernel and every proof keep the original definition.  So a plan for a proof that takes these cases
fails its kernel check; an attack does not depend on the plan, only on its trace, which the kernel
checks.  It emulates three pieces of the design (`work/xor-guards/design.md`): the key split of a
`d_xor_0` step on a sum of apart xor atoms (Tamarin's four cases for two summands), no `d_xor_0`
on a single atom (`kdUnadmittedPremise`), no `d_xor_0` after a `d_xor_0` (`kdTwice`); and it reads
the start of a chain that leaves a `d_xor_0` node in normal form. -/

namespace XorProto

/-- The operation of a self-inverse group the carrier records (xor's `⊕`), and its unit. -/
def xorSym? (T : GTheory Sig) : Option (Sig.FunSym × Sig.FunSym) :=
  T.groups.findSome? fun G => if G.inv.isNone then some (G.op, G.unit) else none

/-- The summands of a pattern under `xr`, flattened, to depth `n`. -/
def summandsN (xr : Sig.FunSym) : Nat → Sig.GTermPattern → List Sig.GTermPattern
  | 0, p => [p]
  | n + 1, p => match p with
    | .func f [a, b] => if f = xr then summandsN xr n a ++ summandsN xr n b else [p]
    | p => [p]

/-- The sum of a list of patterns, right-nested; `none` for the empty list. -/
def sumOf (xr : Sig.FunSym) : List Sig.GTermPattern → Option Sig.GTermPattern
  | [] => none
  | [p] => some p
  | p :: ps => (sumOf xr ps).map fun q => .func xr [p, q]

mutual
def decodeMetasX (off : Nat) : Sig.GTerm → Sig.GTermPattern
  | .fresh k => if off ≤ k then .metaVar ⟨k - off⟩ else .fresh k
  | .const c => .const c
  | .func f args => .func f (decodeMetasListX off args)

def decodeMetasListX (off : Nat) : List Sig.GTerm → List Sig.GTermPattern
  | [] => []
  | t :: ts => decodeMetasX off t :: decodeMetasListX off ts
end

/-- The normal form of an open pattern (the search's `normPat`, which lives above the checker). -/
def normPatX (T : GTheory Sig) (p : Sig.GTermPattern) : Sig.GTermPattern :=
  decodeMetasX p.freshCeil (T.normTerm (p.encodeMetas p.freshCeil))

/-- The patterns a sort condition of the context is on. -/
def sortedPats (ctx : Ctx Sig) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .termCondition (.isFresh p) => some p
    | .termCondition (.isConst p) => some p
    | _ => none

/-- An xor atom by heads and sorts: no instance normalizes to a sum or to the unit. -/
def isAtom (T : GTheory Sig) (xr zr : Sig.FunSym) (sorted : List Sig.GTermPattern) :
    Sig.GTermPattern → Bool
  | .metaVar m => sorted.contains (.metaVar m)
  | .fresh _ => true
  | .const _ => true
  | .func g _ => T.argwise g && !decide (g = xr) && !decide (g = zr)

/-- Two xor atoms that no valuation makes equal, by heads and sorts (conservative). -/
def apart : Sig.GTermPattern → Sig.GTermPattern → Bool
  | .func g _, .func h _ => !decide (g = h)
  | .func _ _, .metaVar _ => true
  | .metaVar _, .func _ _ => true
  | .func _ _, .fresh _ => true
  | .func _ _, .const _ => true
  | .fresh _, .func _ _ => true
  | .const _, .func _ _ => true
  | .fresh a, .fresh b => a != b
  | .const a, .const b => a != b
  | .fresh _, .const _ => true
  | .const _, .fresh _ => true
  | _, _ => false

def pairwiseApart (ss : List Sig.GTermPattern) : Bool :=
  ss.zipIdx.all fun (p, i) => ss.zipIdx.all fun (q, j) => i == j || apart p q

/-- **Tamarin's cases of an xor deconstruction on `start = s₁ ⊕ … ⊕ sₙ`**: for each nonempty
proper subset `Y` of the summands (`X` the rest), the key `⊕Y` (shape 2), and the key `⊕Y ⊕ ?z`
with `irreducibleAC (⊕X ⊕ ?z)` and `irreducibleAC (⊕Y ⊕ ?z)` (shape 1). -/
def splitCases (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (lr : GLawfulProtocolRule Sig) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat)
    (t : TimeMetaId) (l : Nat) (start : Sig.GTermPattern) (xr : Sig.FunSym)
    (ss : List Sig.GTermPattern) : List (Supply × Ctx Sig) :=
  let T := registry.theory
  let d : TimeMetaId := ⟨next.slot⟩
  let n := ss.length
  let z : Sig.GTermPattern := .metaVar ⟨next.term⟩
  let masks := (List.range (2 ^ n)).filter fun m => m != 0 && m != 2 ^ n - 1
  masks.flatMap fun m =>
    let Y := (ss.zipIdx.filter fun (_, i) => m.testBit i).map (·.1)
    let X := (ss.zipIdx.filter fun (_, i) => !m.testBit i).map (·.1)
    match sumOf xr Y, sumOf xr X with
    | some y, some x =>
      let mk (key : Sig.GTermPattern) (extra : Ctx Sig) : Supply × Ctx Sig :=
        let σ : TermMetaId → Sig.GTermPattern := fun p => if p.val = 0 then start else key
        next.case (Constraint.edge s k d 0 ::
          (withExploit registry (stepRecord lr σ d) (next.slot + 1) ++ extra ++
            [.chain d 0 t l])) ctx
      [mk y [], mk (.func xr [y, z])
          [.irreducibleAC (normPatX T (.func xr [x, z])),
           .irreducibleAC (normPatX T (.func xr [y, z]))]]
    | _, _ => []

end XorProto

/-- The prototype's chain step (see `XorProto`). -/
def chainStepAtBranchesXor (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
    (a u : Sig.GTermPattern) : List (Supply × Ctx Sig) :=
  let T := registry.theory
  let defs := ctxDefs T ctx
  let res := resolveN defs (defs.length + 1)
  let d : TimeMetaId := ⟨next.slot⟩
  let xor? := XorProto.xorSym? T
  let isXorRule (lr : GLawfulProtocolRule Sig) : Bool := match xor? with
    | some (xr, _) => decide (lr.rule = AttackerRules.kdTheoryRule Sig xr 0)
    | none => false
  let afterXor : Bool := ((nodesAt ctx s).head?).any fun n => isXorRule n.rule
  let start := if afterXor then XorProto.normPatX T (res a) else res a
  let sorted := (XorProto.sortedPats ctx).map res
  let generic (lr : GLawfulProtocolRule Sig) : List (Supply × Ctx Sig) :=
    lr.rule.premises.zipIdx.filterMap fun (P, kd) =>
      match P with
      | .KD carrier =>
          if T.clashTerm carrier start then none
          else (unifyTerm T (sortedParams lr) carrier start ([], [])).map fun found =>
            next.case (Constraint.edge s k d kd ::
              (withExploit registry (stepRecord lr (found.1.toSubstOffset next.term) d)
                  (next.slot + 1)
                ++ found.equations next.term ++ [.chain d 0 t l])) ctx
      | _ => none
  (match unifyParts T start (res u) with
    | some eqs =>
        [next.case (Constraint.edge s k t l :: eqs.map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
    | none => []) ++
  registry.rules.flatMap fun lr =>
    if lr.rule.isDeconstruction then
      if isXorRule lr then
        match xor? with
        | none => generic lr
        | some (xr, zr) =>
            if afterXor then [] else
            let ss := XorProto.summandsN xr 64 start
            if ss.all (XorProto.isAtom T xr zr sorted) then
              if ss.length < 2 then []
              else if XorProto.pairwiseApart ss then
                XorProto.splitCases registry lr next ctx s k t l start xr ss
              else generic lr
            else generic lr
      else generic lr
    else []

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
@[implemented_by chainStepAtBranchesXor]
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
