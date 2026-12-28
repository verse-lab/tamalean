module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Tactics.SourceTables

/-!
# The impossible-chain closer

A chain of deconstruction steps from `KD(o)` ends at a term whose root sits at a position of `o`
that a deconstruction reaches, so a chain from `KD(g(~a))` never ends at `KD(h(…))`, and under
Diffie–Hellman a chain from `KD('g'^h(~k))` never does either: nothing deconstructs an exponent.
Tamarin closes such a constraint system at once (`hasImpossibleChain`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:229-283`); the closer
`impossibleChain` does, as a forbidden pattern of the built-in criteria, where the frontend gives
the model's requirements a table of heads with its chain law (`DeductionOrder.Requirements.chains`).

What is checked here:

* **a model over the free carrier** (`ChainFree`, `spthy/impossible_chain.spthy`): the frontend
  gives it the table that opens every position, since its deconstruction rules conclude open
  subterms (`chainSubtermsB`), and `certify` proves that the attacker never knows `h(~a)` from
  `g(~a)`; the search closes the case of the model's table in which the attacker would
  deconstruct `h(…)` out of `g(~a)` by the closer;
* **on contexts written by hand**, the closer fires on a chain from `g(~a)` to `h(?y)`, and does not
  on a chain from `<h(~a), ~b>` to `h(?y)`, nor from a metavariable the context does not sort;
* **a model over Diffie–Hellman** (`ChainDH`): the frontend gives it the DH table, which closes the
  exponent; the closer fires on a chain from `'g'^h(~k)` to `h(?y)`, which the table that opens
  every position does not rule out, and does not on a chain from `<'g'^~x, h(~k)>`; the search
  closes a case of the model's table by it;
* **the end to end soundness**: on the models' non-redundant traces no valuation realizes the
  contexts the closer accepts (`NamedCloser.check_sound`, at the criteria's last pattern);
* **a model over xor declines**: its requirements have no table, and its criteria no such pattern.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.ImpossibleChain

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

mutual
/-- The reflected closers a plan's leaves name, in the plan's order. -/
def planClosers {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] : LeafPlan Sig → List NamedCloser
  | .leaf (.closer c _) => [c]
  | .leaf .lean => []
  | .reduce _ cs => planClosersList cs
/-- Companion of `planClosers`. -/
def planClosersList {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] : List (LeafPlan Sig) → List NamedCloser
  | [] => []
  | p :: ps => planClosers p ++ planClosersList ps
end

/-! ## The free carrier -/

tamarin_theory_file "../Spthy/spthy/impossible_chain.spthy"

namespace Free

open ChainFree

abbrev S := protocolSig
abbrev P := S.GTermPattern

def mv (n : Nat) : P := .metaVar ⟨n⟩
def gP (a : P) : P := .func Fun.g [a]
def hP (a : P) : P := .func Fun.h [a]
def pairP (a b : P) : P := .func Fun.pair [a, b]

/-- **The frontend gives the model the table that opens every position**: every deconstruction
rule concludes an open subterm of its `KD` premise. -/
example : chainSubtermsB registry (HeadTable.all _) = true ∧
    registryDeductionOrder.chains.isSome = true := by decide +kernel

/-- The criteria's patterns: the built-in ones, and the impossible-chain closer last. -/
example : (HasRedundancyCriteria.criteria (registry := registry)).patterns.length = 9 := by
  decide +kernel

/-- **A chain from the output of `?0` to the `KD` premise `h(?2)` of a `coerce`**, with `?0`
sorted fresh: the output of a step of `Send` is `g(?0)`. -/
def chainCtx (o e : P) (sorted : List Nat) : Ctx S :=
  sorted.map (fun m => .termCondition (.isFresh (mv m))) ++
    [.node ⟨0⟩ ⟨AttackerRules.irecv S, [o]⟩, .node ⟨1⟩ ⟨AttackerRules.coerce S, [e]⟩,
      .chain ⟨0⟩ 0 ⟨1⟩ 0]

/-- It fires on a chain from `g(?0)` to `h(?2)`, with `?0` a name. -/
example : impossibleChain registry (HeadTable.all _) (chainCtx (gP (mv 0)) (hP (mv 2)) [0]) =
    true := by decide +kernel

/-- …and through the context's definitions: the chain's start `?1` is defined as `g(?0)`. -/
example : impossibleChain registry (HeadTable.all _)
    (.formula (.atom true (.mEq (mv 1) (gP (mv 0)))) :: chainCtx (mv 1) (hP (mv 2)) [0]) =
    true := by decide +kernel

/-- It does not fire on a chain from `<h(?0), ?1>`, from which `fst` reaches `h(?0)`; nor from
`g(?0)` with `?0` not sorted, whose value may be anything; nor on a chain to `?2`, whose root is
not known. -/
example : impossibleChain registry (HeadTable.all _)
      (chainCtx (pairP (hP (mv 0)) (mv 1)) (hP (mv 2)) [0, 1]) = false ∧
    impossibleChain registry (HeadTable.all _) (chainCtx (gP (mv 0)) (hP (mv 2)) []) = false ∧
    impossibleChain registry (HeadTable.all _) (chainCtx (gP (mv 0)) (mv 2) [0]) = false := by
  decide +kernel

/-- **No non-redundant trace realizes the first context**: the criteria's last pattern accepts it,
and its soundness refutes it. -/
theorem chain_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt) :
    ¬ CtxRealized registry dt (chainCtx (gP (mv 0)) (hP (mv 2)) [0]) := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 8) (by decide +kernel) h

/-- **The attacker never knows `h(~a)`**: it knows `g(~a)` alone, and no chain from it reaches
`h(…)`. -/
theorem no_h : Lemmas.no_h := by
  certify

source_table sources for registry

/-- **The search closes a leaf by it**: the table's entry for the attacker's knowledge of `h(?0)`,
the second of `KU(g(?0))`, `KU(h(?0))` and `KU(~?0)`, has the case of `coerce`, whose chain from
the output `g(~a)` would end at `KD(h(?0))`, closed by the criteria's last pattern. -/
example : sources.map (fun e => (planClosers e.plan).contains (.pattern 8)) =
    [false, true, false] := by decide +kernel


end Free

/-! ## Diffie–Hellman -/

tamarin_theory ChainDH
builtins: diffie-hellman
functions: h/1
rule Send: [Fr(~x), Fr(~k)] --[Sent(~k)]-> [Out(<'g'^~x, 'g'^h(~k)>)]
end

namespace DH

open ChainDH Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Theories.DHGroup

abbrev S := protocolSig
abbrev P := S.GTermPattern

def mv (n : Nat) : P := .metaVar ⟨n⟩
def g : P := .const "g"
def expP (b e : P) : P := .func Fun.exp [b, e]
def hP (a : P) : P := .func Fun.h [a]
def pairP (a b : P) : P := .func Fun.pair [a, b]

/-- **The frontend gives the model the DH table**: its destructions pass `chainReadersB`, and its
deconstruction rules of the group's symbols fail `chainSubtermsB`. -/
example : registryDeductionOrder.chains.isSome = true ∧
    chainSubtermsB registry (HeadTable.all _) = false := by decide +kernel

def chainCtx (o e : P) (sorted : List Nat) : Ctx S :=
  sorted.map (fun m => .termCondition (.isFresh (mv m))) ++
    [.node ⟨0⟩ ⟨AttackerRules.irecv S, [o]⟩, .node ⟨1⟩ ⟨AttackerRules.coerce S, [e]⟩,
      .chain ⟨0⟩ 0 ⟨1⟩ 0]

/-- **Nothing below an exponent**: a chain from `'g'^h(?0)` ends at no `h(…)` under the DH table;
the table that opens every position does not rule it out. -/
example : impossibleChain registry (heads theorySymbols)
      (chainCtx (expP g (hP (mv 0))) (hP (mv 2)) [0]) = true ∧
    impossibleChain registry (HeadTable.all _)
      (chainCtx (expP g (hP (mv 0))) (hP (mv 2)) [0]) = false := by decide +kernel

/-- It does not fire on a chain from `<'g'^?0, h(?1)>`, from which `snd` reaches `h(?1)`. -/
example : impossibleChain registry (heads theorySymbols)
    (chainCtx (pairP (expP g (mv 0)) (hP (mv 1))) (hP (mv 2)) [0, 1]) = false := by
  decide +kernel

/-- **No non-redundant trace realizes the first context**, by the criteria's last pattern. -/
theorem chain_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt) :
    ¬ CtxRealized registry dt (chainCtx (expP g (hP (mv 0))) (hP (mv 2)) [0]) := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 8) (by decide +kernel) h

source_table sources for registry

/-- **The search closes a leaf by it**: the table's entry for the attacker's knowledge of `h(?0)`
has the case of `coerce`, whose chain from the output `<'g'^~x, 'g'^h(~k)>` would end at
`KD(h(?0))`, closed by the criteria's last pattern: the `h` of the output sits in an exponent. -/
example : sources.map (fun e => (planClosers e.plan).contains (.pattern 8)) =
    [false, true, false] := by decide +kernel

end DH

/-! ## Xor declines -/

tamarin_theory ChainXor
builtins: xor
functions: h/1
rule Send: [Fr(~a), Fr(~b)] --> [Out(~a ⊕ ~b)]
end

/-- **A model over xor has no table**, and its criteria no impossible-chain pattern. -/
example : ChainXor.registryDeductionOrder.chains.isSome = false ∧
    (HasRedundancyCriteria.criteria (registry := ChainXor.registry)).patterns.length = 9 := by
  decide +kernel

/-! ## Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Checker.impossibleChain_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms impossibleChain_sound

/--
info: 'Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.chainLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.chainLaw

/--
info: 'Tamalean.Test.Checker.ImpossibleChain.Free.no_h' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Free.no_h

end Tamalean.Test.Checker.ImpossibleChain
