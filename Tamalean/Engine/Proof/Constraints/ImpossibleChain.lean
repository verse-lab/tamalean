module

public import Tamalean.Engine.Proof.Constraints.Heads
public import Tamalean.Engine.Proof.Constraints.SortedClash
public import Tamalean.Engine.Syntax.Deconstruction

/-!
# Closing a branch on a chain whose end its start cannot reach

A chain (`Constraint.chain`) runs from the `KD` conclusion of one step, through deconstruction
steps, to the `KD` premise of another.  Each deconstruction step takes a term apart, so what the
chain can end at is limited by its start: a chain from `KD(~n)` ends at `KD(~n)`, never at
`KD(h(~n))`, and under Diffie–Hellman a chain from `KD('g'^~x)` never reaches into the exponent.
Tamarin closes such a constraint system at once: its contradiction `hasImpossibleChain`
(`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:229-283`) compares the root symbol of
the chain's end with the root symbols the start can reach (`possibleRootSyms`: the symbols at the
positions of the start that a deconstruction can reach, none below an exponent, and none at all
from a term without fresh names, which its forbidden `KD` covers).

**The closer** (`impossibleChain`): for every chain of the context, the `KD` conclusion `o` of a
node at its start and the `KD` premise `e` of a node at its end, read after the context's
definitions (`ctxDefs`, `resolveN`); `e` is an application of an argument-wise symbol `g`, so
every instance of it is an application of `g`, and no chain from an instance of `o` reaches an
application of `g` (`chainMayReach`, read with the metavariables the context sorts as names,
`atomMetas`).  The table of heads `H` says which positions a chain reaches; with its law it is
sound on the traces where every chain ends at a term whose root sits at an open position of its
start (`HeadTable.ChainLaw`), which a theory proves:

* over a registry whose deconstruction rules each conclude an open sub-pattern of their `KD`
  premise (`chainSubtermsB`: the destructions a model's subterm-convergent equations give, and
  the projections of pairs), on every trace, with the table that opens every position
  (`chainLaw_of_subterms`);
* under Diffie–Hellman, on the traces that meet normal deduction, with the table that closes the
  exponent (`DHGroup.DeductionRequirements.chainLaw`).

The models over xor and multiset union have no such law here, and the closer declines there.

The closer reads the nodes at a chain's ends, which the expansion has no more, so it is given the
context itself, as a forbidden pattern is (`ChainHeads.pattern`), and reads the equations and the
sort conditions off the expansion (`Ctx.expand`).  It finds the chains first, and computes the
definitions only when there is one with nodes at both ends: the search runs it at every leaf.

The proofs about these definitions are in `ImpossibleChainSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every deconstruction rule of the registry concludes an open sub-pattern of its `KD`
premise**, or the premise itself, reached through argument-wise symbols and open positions of the
table (`openSubB`).  The destructions a model's subterm-convergent equations give pass, and so do
the projections of pairs; a deconstruction rule of a theory symbol, whose `KD` premise is a
variable, does not.  Decided by the kernel. -/
def chainSubtermsB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (H : HeadTable Sig.toGTermSignature) : Bool :=
  registry.rules.all fun lr => match DeconstructionFirst.destruction? lr.rule with
    | some (c, _, ρ) => decide (c = ρ) || openSubB H registry.theory.argwise ρ c
    | none => true

/-- The `KD` premise at position `l` of the nodes of the context at slot `t`. -/
def kdPremisesAt (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .node t' n => if t' = t then match n.premise? l with
        | some (.KD e) => some e
        | _ => none
      else none
    | _ => none

/-- **The ends of the context's chains**: for a chain from conclusion `k` at `s` to premise `l` at
`t`, the `KD` conclusion `k` of a node at `s` and the `KD` premise `l` of a node at `t`, each pair
once per pair of such nodes. -/
def chainEnds (ctx : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.flatMap fun c => match c with
    | .chain s k t l =>
        ctx.flatMap fun c' => match c' with
          | .node s' n => if s' = s then match n.conclusion? k with
              | some (.KD o) => (kdPremisesAt ctx t l).map fun e => (o, e)
              | _ => []
            else []
          | _ => []
    | _ => []

/-- **A chain from `o` cannot end at `e`**, after the definitions `defs` (`n` rounds): `e` is an
application of an argument-wise symbol `g`, and no chain from an instance of `o` reaches an
application of `g`, given that the metavariables `atoms` denote names (`chainMayReach`). -/
def chainEndUnreachable (T : GTheory Sig) (H : HeadTable Sig.toGTermSignature)
    (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (atoms : List TermMetaId)
    (oe : Sig.GTermPattern × Sig.GTermPattern) : Bool :=
  match resolveN defs n oe.2 with
  | .func g _ => T.argwise g && !chainMayReach T H atoms (resolveN defs n oe.1) g
  | _ => false

/-- **The impossible-chain closer**, with the table of heads `H`: a chain of the context whose end
its start cannot reach (`chainEndUnreachable`), read after the context's definitions, with the
metavariables it sorts as names (`atomMetas`, closed under the definitions).  The definitions are
computed only when a chain has nodes at both ends. -/
def impossibleChain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (H : HeadTable Sig.toGTermSignature)
    (ctx : Ctx Sig) : Bool :=
  let ends := chainEnds ctx
  !ends.isEmpty &&
    let ex := ctx.expand
    let defs := ctxDefs registry.theory ex
    let n := defs.length + 1
    ends.any (chainEndUnreachable registry.theory H defs n
      (closeUnderDefs defs n (atomMetas ex)))

end Tamalean.Engine.Refutation.Checker
