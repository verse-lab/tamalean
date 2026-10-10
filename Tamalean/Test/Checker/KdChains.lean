import Tamalean.Core
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Examples.Minimal.MinimalPSK
import Tamalean.Examples.DH.Model
import Tamalean.Examples.Xor.Model
import Tamalean.Test.Frontend.Builtins
import Tamalean.Test.Frontend.GroundEquations
import Tamalean.Test.Spthy.DeepDestructors

/-!
# Chains of deconstruction steps

Tamarin solves a `KD` premise by a chain goal: the premise is the end of a path of
deconstruction steps that starts at the `KD` a received output gives (`solvePremise` and
`solveChain`, `lib/theory/src/Theory/Constraint/Solver/Goals.hs`).  Both checkers, over every
trace and over non-redundant traces, have the constraint (`Constraint.kdChain`) and the two
reductions (`Reduction.kdSource`, `Reduction.kdChainStep`,
`Tamalean/Engine/Proof/Checker/KdChains.lean`).  The search proposes neither: here they are
applied by hand.

Two small Tamarin models, each read from its `.spthy` file, on which the derived sources
decline (a received message forwarded below a constructor; a decryption key that is no argument
of its ciphertext), so that `certify` stops at "no source" on both:

* `chain_wrapped.spthy`: `Wrap` sends `senc(x, k)` for a received `x`.  Tamarin 1.10.0 verifies
  `secret`; with `--open-chains=0`, which keeps the chains in the proof, the branch of `Wrap` is
  `solve( (#vl, 0) ~~> (#vk, 0) )  case d_0_sdec  by contradiction /* cyclic */`;
* `chain_aenc.spthy`: asymmetric encryption with a reveal.  Tamarin 1.10.0 verifies `secret`
  (13 steps with `--open-chains=0`) and falsifies `secret_no_escape`.

What is checked here:

* **the registry fact** (`GRuleRegistry.kdFromOutputsB`): on registries of the corpus, by the
  kernel, and that it fails on a registry with one more rule that concludes `KD`; the registry's
  evidence that the frontend registers records it (`RegistryEvidence.kdFromOutputs`), whatever
  the model's criteria, union elements included;
* **the constraint on a trace** (`Witness.chainB`, the arm of `Constraint.holdsB`): on the
  attack on `secret_no_escape`, a chain of one step, chains that end at their start, and chains
  the trace does not have;
* **the two reductions' cases**, pinned: the receiving step of `kdSource`; for `kdChainStep`, the
  case in which the chain ends and the case of the one rule that applies, with the step's node,
  whose parameters are bound to the parts of the chain's start (no equation), its premises,
  conclusion and orderings; that the start is read after the context's definitions; that every
  rule is a case when the chain starts at a message variable, each with the equation of its
  `KD` premise with that variable; that both checkers accept both with the same cases, and that
  `kdSource` needs the registry fact;
* **the cases against the trace**: the context `kdSource` and then `kdChainStep` leave is realized
  by the attack, under valuations written by hand (`Witness.realizesB`, by the kernel);
* **the criteria on a chain's steps**: the merge of two steps that conclude one `KD`
  (`kdUnique`), the ordering of such a step before a logging of the term's `KU` (`kdBeforeKu`)
  and the fresh-names pattern (`kdFresh`) read the conclusion a chain's step records, as
  recorded and, where an equation of the context defines its metavariable, after the context's
  definitions; and the search proposes the merge, the ordering, for a message variable too, and
  the logging of the `KU` the ordering needs, in both cases;
* **`secret` of both models**, by plans written by hand, with Tamarin's cases: the plan of
  `chain_wrapped.spthy` closes the branch of `Wrap` by the ordering of a deconstruction before a
  construction (`kdBeforeKu`, on the `KD` that the chain's step concludes) and the cycle closer,
  and the move of that branch after the chain's step is the one the search takes there;
* **the one leaf no closer of the checker discharges**: the case of the rule `pub` for the
  attacker's knowledge of a fresh name, where one name is sorted both fresh and public.
  Tamarin's unification is sorted, so it has no such case.  No closer of the search closes that
  leaf, and `check_open` closes it in Lean's context: `grind`'s translation lemma
  `Leaf.isFresh_isConst` says that no term is both;
* **the solved check**: a context with a chain is not solved;
* **a lemma over every trace**, by a plan written by hand that unfolds a chain:
  `chain_origin.spthy`'s `got_origin`, which mentions `KU` and is so stated against the
  registry's attacker and proved over every trace, with Tamarin's cases, checked by the plan
  checker over every trace (`checkLeafPlan_sound_all`);
* the axioms.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive Tamalean.Core.Witness

namespace Tamalean.Test.Checker.KdChains

tamarin_theory_file "../Spthy/spthy/chain_wrapped.spthy"
tamarin_theory_file "../Spthy/spthy/chain_aenc.spthy"
tamarin_theory_file "../Spthy/spthy/chain_origin.spthy"

/-! ## The registry fact -/

/-- Both models pass: only `irecv` and the deconstruction rules conclude `KD`. -/
example : ChainWrapped.registry.kdFromOutputsB = true := by decide +kernel
example : ChainAenc.registry.kdFromOutputsB = true := by decide +kernel

/-- So do the other kinds of model of the corpus: MinimalPSK; an equation whose right-hand side
sits two levels below its carrier; a ground equation (which gives the attacker no rule); and the
equational builtins, whose theory deconstructions have the shape too. -/
example : Tamalean.Examples.Minimal.MinimalPSK.registry.kdFromOutputsB = true := by
  decide +kernel
example : Tamalean.Test.Spthy.DeepDestructors.Deep.registry.kdFromOutputsB = true := by
  decide +kernel
example : Tamalean.Test.Frontend.GroundEquations.GrPair.registry.kdFromOutputsB = true := by
  decide +kernel
example : Tamalean.Examples.DH.DH.registry.kdFromOutputsB = true := by decide +kernel
example : Tamalean.Examples.Xor.LAK06.registry.kdFromOutputsB = true := by decide +kernel
example : Tamalean.Test.Frontend.Builtins.FbMset.registry.kdFromOutputsB = true := by
  decide +kernel

section
open Tamalean.Test.Frontend.Builtins

/-- A model over multiset union has the criteria of unions (`Builtin.unionCriteria`: union
elements on top of pairing and the merges), and its registry's evidence records the fact: the
fact is about the registry and not about the criteria, and the union deconstruction (`d_mun`) has
the shape of a deconstruction rule. -/
example : HasRedundancyCriteria.criteria (registry := FbMset.registry) =
    Builtin.unionCriteria FbMset.registry [FbMset.registryPairingHead] FbMset.Fun.mun
      FbMset.registryUnionElements := rfl
example : RegistryEvidence.kdFromOutputs (registry := FbMset.registry) = true := rfl

end

namespace ChainWrapped

private abbrev S := protocolSig
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
private abbrev D : CriteriaData S := criteria.checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def sencP (m k : S.GTermPattern) : S.GTermPattern := .func .senc [m, k]

/-- The frontend decided the fact for the registry, and its evidence records it, as a literal. -/
example : RegistryEvidence.kdFromOutputs (registry := registry) = true := rfl
example : registry.kdFromOutputs :=
  RegistryEvidence.kdFromOutputs_sound (registry := registry) rfl

/-- The registry's evidence without the fact. -/
@[instance_reducible]
private def noFact : RegistryEvidence registry where
  __ := registryEvidence
  kdFromOutputs := false
  kdFromOutputs_sound := nofun

/-- A rule that concludes `KD` and is neither `irecv` nor a deconstruction: `[KU x] --> [KD x]`. -/
private def leak : GLawfulProtocolRule S :=
  ⟨{ name := "leak", params := [⟨0⟩], premises := [.KU (mv 0)], actions := [],
      conclusions := [.KD (mv 0)] }, .attacker, by decide⟩

/-- A registry with it fails: there a `KD` need not come from an output. -/
example : ({ rules := leak :: registry.rules, theory := registry.theory } :
    GRuleRegistry S).kdFromOutputsB = false := by decide +kernel

/-! ## The reductions' cases -/

/-- `kd_sdec`, the deconstruction rule of `sdec(senc(m, k), k) = m`. -/
private def kdSdec : GLawfulProtocolRule S := AttackerRules.kdApply S sdecAxiom

/-- `KD(?0)` in the state at `#0`. -/
private def kdCtx : Ctx S := [.factInState (.KD (mv 0)) ⟨0⟩]

/-- **`kdSource`'s one case**: a step of `irecv` at the fresh slot `#1` before `#0`, a node,
which receives the fresh message `?1` (its premise `Out(?1)`, also a fact in the state there) and
concludes `KD(?1)`, recorded next to it, and the chain from that `KD(?1)` to `KD(?0)` before
`#0`. -/
example : checkReductionR registry [] D kdCtx (.kdSource (mv 0) ⟨0⟩) =
    some [[.node ⟨1⟩ ⟨AttackerRules.irecv S, [mv 1]⟩, .conclusionAt (.KD (mv 1)) ⟨1⟩,
      Constraint.ltIdx ⟨1⟩ ⟨0⟩, .kdChain (mv 1) ⟨1⟩ (mv 0) ⟨0⟩] ++ kdCtx] := by
  decide +kernel

/-- Through the expansion: the rule, the premise in the state and of the step, the
conclusion. -/
example : (checkReductionR registry [] D kdCtx (.kdSource (mv 0) ⟨0⟩)).map (·.map Ctx.expand) =
    some [[.ruleAt (AttackerRules.irecv S) ⟨1⟩, .factInState (.Out (mv 1)) ⟨1⟩,
      .premiseAt (.Out (mv 1)) ⟨1⟩, .conclusionAt (.KD (mv 1)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      .kdChain (mv 1) ⟨1⟩ (mv 0) ⟨0⟩] ++ kdCtx] := by
  decide +kernel

/-- It needs the `KD` in a state of the context… -/
example : checkReductionR registry [] D kdCtx (.kdSource (mv 0) ⟨1⟩) = none := by decide +kernel

/-- …and the registry fact: without it, it is rejected. -/
example : @checkReductionR S registry noFact [] D kdCtx (.kdSource (mv 0) ⟨0⟩) = none := by
  decide +kernel

/-- **The checker over every trace has it too**, with the same case: it needs the registry fact,
not the criteria. -/
example : checkReduction registry [] kdCtx (.kdSource (mv 0) ⟨0⟩) =
    checkReductionR registry [] D kdCtx (.kdSource (mv 0) ⟨0⟩) := by decide +kernel
example : @checkReduction S registry noFact [] kdCtx (.kdSource (mv 0) ⟨0⟩) = none := by
  decide +kernel

/-- A chain from `KD(senc(?0, ?1))` at `#0` to `KD(?2)` before `#1`. -/
private def chainCtx : Ctx S := [.kdChain (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩]

/-- **`kdChainStep`'s cases** for it: the chain ends at its start, with the equation of its two
ends; or its first step is `kd_sdec` at the fresh slot `#2`, between `#0` and `#1`, a node whose
instance the unification of the rule's `KD` premise with the chain's start gives: the rule's two
parameters are bound to the parts of the start they face, the message to `?0` and the key to
`?1`, and no equation is recorded.  The step concludes `KD(?0)`, recorded next to the node, logs
its key's `KU(?1)` before it, at `#5` (the exploitation of its premises), and the chain goes on
from `KD(?0)`.  The projections `kd_fst` and `kd_snd` are no case: their `KD` premise is a
pair. -/
example : checkReductionR registry [] D chainCtx
    (.kdChainStep (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩) =
    some [Constraint.eqTerm (sencP (mv 0) (mv 1)) (mv 2) :: chainCtx,
      [Constraint.ltIdx ⟨0⟩ ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨1⟩, .node ⟨2⟩ ⟨kdSdec, [mv 0, mv 1]⟩,
        .conclusionAt (.KD (mv 0)) ⟨2⟩, .observed (.KU (mv 1)) ⟨5⟩, Constraint.ltIdx ⟨5⟩ ⟨2⟩,
        .kdChain (mv 0) ⟨2⟩ (mv 2) ⟨1⟩] ++ chainCtx] := by
  decide +kernel

/-- Through the expansion: the rule, its `KD` premise, which is the chain's start as it stands,
and its key `KU(?1)`, each as a premise and as a fact in the state there, and its conclusion. -/
example : (checkReductionR registry [] D chainCtx
    (.kdChainStep (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩)).map (·.map Ctx.expand) =
    some [Constraint.eqTerm (sencP (mv 0) (mv 1)) (mv 2) :: chainCtx,
      [Constraint.ltIdx ⟨0⟩ ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨1⟩, .ruleAt kdSdec ⟨2⟩,
        .factInState (.KD (sencP (mv 0) (mv 1))) ⟨2⟩, .premiseAt (.KD (sencP (mv 0) (mv 1))) ⟨2⟩,
        .factInState (.KU (mv 1)) ⟨2⟩, .premiseAt (.KU (mv 1)) ⟨2⟩, .conclusionAt (.KD (mv 0)) ⟨2⟩,
        .observed (.KU (mv 1)) ⟨5⟩, Constraint.ltIdx ⟨5⟩ ⟨2⟩,
        .kdChain (mv 0) ⟨2⟩ (mv 2) ⟨1⟩] ++ chainCtx] := by
  decide +kernel

/-- The chain from `KD(?3)` to `KD(?2)`, in a context with the equation `?3 = senc(?0, ?1)`. -/
private def definedChainCtx : Ctx S :=
  [.kdChain (mv 3) ⟨0⟩ (mv 2) ⟨1⟩, Constraint.eqTerm (mv 3) (sencP (mv 0) (mv 1))]

/-- **A chain from a metavariable the context defines**: the step reads the chain's start after
the context's definitions, so the cases are those of the chain from `KD(senc(?0, ?1))`, and the
node of `kd_sdec` is the same: its parameters are bound to the parts of what `?3` is. -/
example : checkReductionR registry [] D definedChainCtx (.kdChainStep (mv 3) ⟨0⟩ (mv 2) ⟨1⟩) =
    some [Constraint.eqTerm (sencP (mv 0) (mv 1)) (mv 2) :: definedChainCtx,
      [Constraint.ltIdx ⟨0⟩ ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨1⟩, .node ⟨2⟩ ⟨kdSdec, [mv 0, mv 1]⟩,
        .conclusionAt (.KD (mv 0)) ⟨2⟩, .observed (.KU (mv 1)) ⟨5⟩, Constraint.ltIdx ⟨5⟩ ⟨2⟩,
        .kdChain (mv 0) ⟨2⟩ (mv 2) ⟨1⟩] ++ definedChainCtx] := by
  decide +kernel

/-- **A chain from a message variable**: the checker accepts the step, with every deconstruction
rule as a case next to the one in which the chain ends.  Tamarin does not extend such a chain:
it waits until the variable has a value. -/
example : (checkReductionR registry [] D [.kdChain (mv 0) ⟨0⟩ (mv 1) ⟨1⟩]
    (.kdChainStep (mv 0) ⟨0⟩ (mv 1) ⟨1⟩)).map (·.length) = some 4 := by
  decide +kernel

/-- Of these, the case of `kd_sdec`: no parameter of the rule faces a part of the start, so none
is bound.  The rule's parameters are renamed above the context's metavariables, `?2` and `?3`,
and the equation of the rule's `KD` premise with the start is recorded, `senc(?2, ?3) = ?0`,
which the context's definitions read as the definition of `?0`. -/
example : (checkReductionR registry [] D [.kdChain (mv 0) ⟨0⟩ (mv 1) ⟨1⟩]
    (.kdChainStep (mv 0) ⟨0⟩ (mv 1) ⟨1⟩)).map (·.getD 1 []) =
    some [Constraint.ltIdx ⟨0⟩ ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨1⟩, .node ⟨2⟩ ⟨kdSdec, [mv 2, mv 3]⟩,
      .conclusionAt (.KD (mv 2)) ⟨2⟩, .observed (.KU (mv 3)) ⟨5⟩, Constraint.ltIdx ⟨5⟩ ⟨2⟩,
      Constraint.eqTerm (sencP (mv 2) (mv 3)) (mv 0),
      .kdChain (mv 2) ⟨2⟩ (mv 1) ⟨1⟩, .kdChain (mv 0) ⟨0⟩ (mv 1) ⟨1⟩] := by
  decide +kernel

/-- **A chain from a fresh name ends there**: no deconstruction applies to a name, and the cases
of the rules are closed as they are built (a fresh name is no application). -/
example : (checkReductionPrunedR registry [] D
    [.kdChain (mv 0) ⟨0⟩ (mv 1) ⟨1⟩, .termCondition (.isFresh (mv 0))]
    (.kdChainStep (mv 0) ⟨0⟩ (mv 1) ⟨1⟩)).map (·.length) = some 1 := by
  decide +kernel

/-- The checker over every trace takes the step with the same cases, and the step needs no fact
about the registry. -/
example : checkReduction registry [] chainCtx (.kdChainStep (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩) =
    checkReductionR registry [] D chainCtx (.kdChainStep (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩) := by
  decide +kernel
example : @checkReduction S registry noFact [] chainCtx
    (.kdChainStep (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩) =
    checkReduction registry [] chainCtx (.kdChainStep (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩) := by
  decide +kernel

/-! ### The equation of two patterns -/

-- two ciphertexts: the equations of their parts
example : unifyParts registry.theory (sencP (mv 3) (mv 4)) (sencP (mv 0) (mv 1)) =
    some [(mv 3, mv 0), (mv 4, mv 1)] := by decide +kernel
-- one pattern: nothing to say
example : unifyParts registry.theory (sencP (mv 0) (mv 1)) (sencP (mv 0) (mv 1)) = some [] := by
  decide +kernel
-- a part that is the same on both sides is dropped
example : unifyParts registry.theory (sencP (mv 3) (mv 1)) (sencP (mv 0) (mv 1)) =
    some [(mv 3, mv 0)] := by decide +kernel
-- a ciphertext and a pair: told apart
example : unifyParts registry.theory (sencP (mv 0) (mv 1)) (.func .pair [mv 2, mv 3]) = none := by
  decide +kernel

/-! ## The criteria on a chain's steps

A step that `kdChainStep` adds is a step of the context, with its `KD` conclusion recorded.  What
reads a `KD` conclusion reads it: the merge of two steps that conclude one `KD` (`kdUnique`,
Tamarin's N5), the ordering of such a step before a logging of the term's `KU` (`kdBeforeKu`,
N6), and the fresh-names pattern (`kdFresh`, Tamarin's forbidden `KD`).  A chain's step concludes
`KD` of what its rule's parameter is bound to, a part of the chain's start.  That part may be a
metavariable that an equation of the context defines, as a later reduction adds one, so each of
the three reads the term after the context's definitions.  Each is checked here twice: on a
conclusion that is the term as recorded, and on one that is the term only after the definitions,
with the equation put into the context after the step. -/

/-- The case of `kd_sdec` of the reduction `kdChainStep t c u s` at `ctx`: the first after the
case in which the chain ends. -/
private def sdecCase (ctx : Ctx S) (t : S.GTermPattern) (c : TimeMetaId) (u : S.GTermPattern)
    (s : TimeMetaId) : Ctx S :=
  ((checkReductionR registry [] D ctx (.kdChainStep t c u s)).getD []).getD 1 []

/-- **Two chains**, from the ciphertexts `senc(?0, ?1)` and `senc(m, ?1)`, which the steps at `#0`
and at `#2` conclude, each unfolded by its case of `kd_sdec`: the steps at `#4` and at `#8`
conclude `KD(?0)` and `KD(m)` (each logs its key's `KU` before it, at `#7` and at `#11`). -/
private def twoChainsOf (m : S.GTermPattern) : Ctx S :=
  sdecCase (sdecCase [.kdChain (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩,
      .kdChain (sencP m (mv 1)) ⟨2⟩ (mv 3) ⟨3⟩]
    (sencP (mv 0) (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩) (sencP m (mv 1)) ⟨2⟩ (mv 3) ⟨3⟩

/-- Two chains from one ciphertext: both steps conclude `KD(?0)`, and no equation says so. -/
private def twoChains : Ctx S := twoChainsOf (mv 0)

/-- Two chains from the ciphertexts of `?0` and of `?4`, and then the equation `?4 = ?0`: the
second step concludes `KD(?4)`, which is `KD(?0)` after the context's definitions. -/
private def twoChainsDefined : Ctx S := Constraint.eqTerm (mv 4) (mv 0) :: twoChainsOf (mv 4)

example : [Constraint.node ⟨4⟩ ⟨kdSdec, [mv 0, mv 1]⟩, .conclusionAt (.KD (mv 0)) ⟨4⟩,
    .node ⟨8⟩ ⟨kdSdec, [mv 0, mv 1]⟩, .conclusionAt (.KD (mv 0)) ⟨8⟩].all
    twoChains.contains = true := by decide +kernel
example : [Constraint.node ⟨4⟩ ⟨kdSdec, [mv 0, mv 1]⟩, .conclusionAt (.KD (mv 0)) ⟨4⟩,
    .node ⟨8⟩ ⟨kdSdec, [mv 4, mv 1]⟩, .conclusionAt (.KD (mv 4)) ⟨8⟩,
    Constraint.eqTerm (mv 4) (mv 0)].all twoChainsDefined.contains = true := by decide +kernel

/-- **The merge**: the two steps conclude one `KD`, of `?0`, so they are one step.  As recorded,
and where the second step's conclusion is `KD(?0)` after the definitions. -/
example : ∀ ctx ∈ [twoChains, twoChainsDefined],
    checkReductionR registry [] D ctx (.kdUnique (mv 0) ⟨4⟩ ⟨8⟩) =
      some [Constraint.eqIdx ⟨4⟩ ⟨8⟩ :: ctx] := by decide +kernel

/-- Under the pattern the second step records, `?4`, as well: it is `?0` after the definitions,
as the first step's is. -/
example : checkReductionR registry [] D twoChainsDefined (.kdUnique (mv 4) ⟨4⟩ ⟨8⟩) =
    some [Constraint.eqIdx ⟨4⟩ ⟨8⟩ :: twoChainsDefined] := by decide +kernel

/-- Without the equation that defines `?4` they conclude two terms, and are not merged. -/
example : checkReductionR registry [] D (twoChainsOf (mv 4)) (.kdUnique (mv 0) ⟨4⟩ ⟨8⟩) =
    none := by decide +kernel

-- **The search proposes the merge**, the younger step into the older (next to the merge of the
-- two loggings of the key's `KU`), after the definitions too, and not without the equation.
#guard [twoChains, twoChainsDefined].all fun ctx =>
  (Search.mergeMoves registry D ctx).any (· matches .kdUnique _ ⟨4⟩ ⟨8⟩)
#guard !(Search.mergeMoves registry D (twoChainsOf (mv 4))).any (· matches .kdUnique ..)

/-- One chain from `senc(m, ?1)`, unfolded by `kd_sdec`: the step at `#2` concludes `KD(m)`. -/
private def oneStepOf (m : S.GTermPattern) : Ctx S :=
  sdecCase [.kdChain (sencP m (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩] (sencP m (mv 1)) ⟨0⟩ (mv 2) ⟨1⟩

/-- The chain from `senc(?0, ?1)`: the step at `#2` concludes `KD(?0)`. -/
private def oneStep : Ctx S := oneStepOf (mv 0)

/-- The chain from `senc(?4, ?1)`, and then the equation `?4 = ?0`: the step at `#2` concludes
`KD(?4)`, which is `KD(?0)` after the context's definitions. -/
private def oneStepDefined : Ctx S := Constraint.eqTerm (mv 4) (mv 0) :: oneStepOf (mv 4)

/-- A step at `#2` that concludes `KD` of `?0`: as recorded, and after the definitions. -/
private def oneSteps : List (Ctx S) := [oneStep, oneStepDefined]

example : oneStep.contains (.conclusionAt (.KD (mv 0)) ⟨2⟩) = true ∧
    oneStepDefined.contains (.conclusionAt (.KD (mv 4)) ⟨2⟩) = true := by decide +kernel

/-- **The ordering, of a term that is a metavariable**: with `KU(?0)` logged at `#9`, the step
that concludes its `KD` comes before the logging.  Nothing is said of the step at `#9`: the
`KU` of a message variable is logged by any rule that logs one. -/
example : ∀ ctx ∈ oneSteps,
    checkReductionR registry [] D (Constraint.observed (.KU (mv 0)) ⟨9⟩ :: ctx)
      (.kdBeforeKu (mv 0) ⟨2⟩ ⟨9⟩) =
    some [Constraint.ltIdx ⟨2⟩ ⟨9⟩ :: Constraint.observed (.KU (mv 0)) ⟨9⟩ :: ctx] := by
  decide +kernel

-- **The search proposes it**, for a variable too where a step concludes the `KD`…
#guard oneSteps.all fun ctx =>
  (Search.kdBeforeKuMoves registry D (Constraint.observed (.KU (mv 0)) ⟨9⟩ :: ctx)
    matches [.kdBeforeKu (.metaVar ⟨0⟩) ⟨2⟩ ⟨9⟩])

-- …and, as before, not for a `KD` of a variable that the context has in a state only.
#guard (Search.kdBeforeKuMoves registry D
  [Constraint.observed (.KU (mv 0)) ⟨9⟩, .factInState (.KD (mv 0)) ⟨2⟩]).isEmpty

-- **The logging the ordering needs**: with `KU(?0)` in the state at `#9`, or `In(?0)`, the
-- search logs the `KU`, or adds the step that sent the message, which has the `KU` in its
-- state…
#guard oneSteps.all fun ctx =>
  (Search.eagerMoves registry D (.factInState (.KU (mv 0)) ⟨9⟩ :: ctx)
    matches [.kuLog (.metaVar ⟨0⟩) ⟨9⟩])
#guard oneSteps.all fun ctx =>
  (Search.eagerMoves registry D (.factInState (.In (mv 0)) ⟨9⟩ :: ctx)
    matches [.inLog (.metaVar ⟨0⟩) ⟨9⟩])

-- …and no more once it is there, or where no step concludes the `KD` of that message.
#guard oneSteps.all fun ctx => (Search.orderLogMoves registry D
  ([Constraint.observed (.KU (mv 0)) ⟨8⟩, Constraint.ltIdx ⟨8⟩ ⟨9⟩,
    .factInState (.KU (mv 0)) ⟨9⟩] ++ ctx)).isEmpty
#guard oneSteps.all fun ctx => (Search.orderLogMoves registry D
  ([Constraint.observed (.K (mv 0)) ⟨8⟩, Constraint.ltIdx ⟨8⟩ ⟨9⟩,
    .factInState (.In (mv 0)) ⟨9⟩] ++ ctx)).isEmpty
#guard oneSteps.all fun ctx =>
  (Search.eagerMoves registry D (.factInState (.KU (mv 2)) ⟨9⟩ :: ctx)).isEmpty

/-- A chain from `senc(senc(?0, ?1), ?2)`, unfolded by `kd_sdec`: the step at `#2` concludes
`KD(senc(?0, ?1))`. -/
private def nestedStep : Ctx S :=
  sdecCase [.kdChain (sencP (sencP (mv 0) (mv 1)) (mv 2)) ⟨0⟩ (mv 3) ⟨1⟩]
    (sencP (sencP (mv 0) (mv 1)) (mv 2)) ⟨0⟩ (mv 3) ⟨1⟩

/-- The chain from `senc(?4, ?2)`, and then the equation `?4 = senc(?0, ?1)`: the step at `#2`
concludes `KD(?4)`, which is `KD(senc(?0, ?1))` after the context's definitions. -/
private def nestedStepDefined : Ctx S :=
  Constraint.eqTerm (mv 4) (sencP (mv 0) (mv 1)) ::
    sdecCase [.kdChain (sencP (mv 4) (mv 2)) ⟨0⟩ (mv 3) ⟨1⟩] (sencP (mv 4) (mv 2)) ⟨0⟩ (mv 3) ⟨1⟩

example : nestedStep.contains (.conclusionAt (.KD (sencP (mv 0) (mv 1))) ⟨2⟩) = true ∧
    nestedStepDefined.contains (.conclusionAt (.KD (mv 4)) ⟨2⟩) = true := by decide +kernel

/-- **The ordering, of an application**: the step comes before the logging, and the step that
logs the `KU` is a `coerce`. -/
example : ∀ ctx ∈ [nestedStep, nestedStepDefined],
    checkReductionR registry [] D (Constraint.observed (.KU (sencP (mv 0) (mv 1))) ⟨9⟩ :: ctx)
      (.kdBeforeKu (sencP (mv 0) (mv 1)) ⟨2⟩ ⟨9⟩) =
    some [[Constraint.ltIdx ⟨2⟩ ⟨9⟩, .node ⟨9⟩ ⟨AttackerRules.coerce S, [sencP (mv 0) (mv 1)]⟩] ++
      (Constraint.observed (.KU (sencP (mv 0) (mv 1))) ⟨9⟩ :: ctx)] := by
  decide +kernel

/-- A public constant. -/
private def cP : S.GTermPattern := .concrete (.const "c")

/-- A chain from `senc('c', ?0)`, a ciphertext of a public constant, unfolded by `kd_sdec`: the
step at `#2` concludes `KD('c')`. -/
private def constStep : Ctx S :=
  sdecCase [.kdChain (sencP cP (mv 0)) ⟨0⟩ (mv 1) ⟨1⟩] (sencP cP (mv 0)) ⟨0⟩ (mv 1) ⟨1⟩

/-- The chain from `senc(?2, ?0)`, and then the equation `?2 = 'c'`: the step at `#2` concludes
`KD(?2)`, which is `KD('c')` after the context's definitions. -/
private def constStepDefined : Ctx S :=
  Constraint.eqTerm (mv 2) cP ::
    sdecCase [.kdChain (sencP (mv 2) (mv 0)) ⟨0⟩ (mv 1) ⟨1⟩] (sencP (mv 2) (mv 0)) ⟨0⟩ (mv 1) ⟨1⟩

/-- **The fresh-names pattern reads the step's conclusion**: no trace the criteria keep has a
step that concludes `KD` of a term without a fresh name, so the case is closed, by the pattern
and by no other closer; as recorded, and after the definitions.  Tamarin closes it as it adds
the node (`hasForbiddenKD`). -/
example : constStep.contains (.conclusionAt (.KD cP) ⟨2⟩) = true ∧
    constStepDefined.contains (.conclusionAt (.KD (mv 2)) ⟨2⟩) = true := by decide +kernel
example : ∀ ctx ∈ [constStep, constStepDefined],
    checkCloserR registry D ctx = true ∧ checkCloserT registry ctx .contra = false := by
  decide +kernel

/-- So does the plan checker, on the plan that takes the step and stops there: the case in which
the chain ends is an obligation, and the case of `kd_sdec` is closed by the pattern (the
fresh-names criterion's, the second of the model's). -/
example : criteria.patterns.map (·.name) = ["illegalCoerce", "kdFresh"] := rfl

example : (checkLeafPlan registry [] D [.kdChain (sencP cP (mv 0)) ⟨0⟩ (mv 1) ⟨1⟩]
    (.reduce (.kdChainStep (sencP cP (mv 0)) ⟨0⟩ (mv 1) ⟨1⟩)
      [.leaf .lean, .leaf (.closer (.pattern 1))])).map (·.length) = some 1 := by
  decide +kernel

/-- A `KD` conclusion as recorded, of a ground term without a fresh name. -/
example : checkCloserR registry D [.conclusionAt (.KD cP) ⟨0⟩] = true := by decide +kernel

/-- The step of the chain from `senc(?0, ?1)` concludes `KD(?0)`, and `?0` may stand for a term
with a fresh name: not closed.  Once the context sorts `?0` public, it is; so for the step that
concludes `KD(?4)` with `?4 = ?0`. -/
example : ∀ ctx ∈ oneSteps, checkCloserR registry D ctx = false ∧
    checkCloserR registry D (.termCondition (.isConst (mv 0)) :: ctx) = true := by
  decide +kernel

/-- Without the fresh-names criterion there is no such pattern. -/
example : ∀ ctx ∈ [constStep, constStepDefined],
    checkCloserR registry { D with patterns := [] } ctx = false := by decide +kernel

/-! ## `secret` -/

/-- **The plan**, with Tamarin's cases.  The attacker's `KU(~s)` comes from a `coerce`, from
`pub` or from his own fresh name (`producer`, over the rules).

* `coerce`: its `KD(~s)` was extracted from an output (`kdSource`), sent by `Setup` or by `Wrap`
  (`producer` on the `Out` of the receiving step).
  - `Setup` sent a fresh key.  The chain from it can only end there (`kdChainStep`, one case), so
    the key is `~s`: two rules take one fresh name (`splitEq`, `freshUnique`).  Tamarin:
    `case Setup  by solve( (#vl, 0) ~~> (#vk, 0) )`.
  - `Wrap` sent `senc(x, k)`.  The chain takes one step, `kd_sdec` (`kdChainStep`, one case),
    which concludes `KD(x)`.  `Wrap` received `x`, so the attacker had `KU(x)` logged before: the
    step that sent it and that logging are there since `Wrap`'s node was added (the exploitation
    of its premises).  The step that concludes `KD(x)` comes before that logging (`kdBeforeKu`),
    and the orderings have a cycle.  Tamarin: `case d_0_sdec  by contradiction /* cyclic */`.
    That is the move the search takes there (below).
* `pub`: `~s` would be a public name too.  No closer of the checker discharges that leaf.
* his own fresh name: `Sec` takes it too (`freshUnique`). -/
def secretPlan : Plan S :=
  .reduce (.openExistsAction (.exT ⟨1⟩ (.atom true (.action (.K (mv 0)) ⟨1⟩)))) [
  .reduce (.consumes (.K (mv 0)) (.KU (mv 0)) 1) [
  .reduce (.actionOrigin (.ProtoAction .Secret [mv 0])) [
  .reduce (.producer (.KU (mv 0))) [
    -- `coerce`
    .reduce (.kdSource (mv 0) ⟨4⟩) [
    .reduce (.producer (.Out (mv 1))) [
      -- `Setup`
      .reduce (.kdChainStep (mv 1) ⟨5⟩ (mv 0) ⟨4⟩) [
      .reduce (.splitEq ⟨1⟩ ⟨0⟩) [
      .reduce (.freshUnique (mv 0)) []]],
      -- `Wrap`
      .reduce (.kdChainStep (mv 1) ⟨5⟩ (mv 0) ⟨4⟩) [
      .reduce (.kdBeforeKu (mv 2) ⟨9⟩ ⟨8⟩) [
      .close .contra]]]],
    -- `pub`
    .close .contra,
    -- `gen_fresh`
    .reduce (.freshUnique (mv 0)) []]]]]

set_option maxRecDepth 8000 in
/-- **`secret`**, which Tamarin 1.10.0 verifies.  The kernel checks the plan with an explicit leaf
for every case, and `check_open` closes its leaves in Lean's context, the case of `pub` too, which
no closer of the search closes: the name is fresh, as `Sec` took it, and public, as `pub` says
(`Leaf.isFresh_isConst`). -/
theorem secret : Lemmas.secret := by
  check_open secretPlan

/-- `check`, which takes only leaves the search judges closed, refuses the plan with that leaf. -/
example : True := by
  fail_if_success
    have : Lemmas.secret := by
      check secretPlan
  trivial

/-- The plan's shape: fourteen nodes, two of them chain steps. -/
example : Search.planRender secretPlan =
    "openExistsAction → consumes → actionOrigin → producer [kdSource → producer [kdChainStep → \
      splitEq → freshUnique [] | kdChainStep → kdBeforeKu → •] | • | freshUnique []]" := by
  decide +kernel

set_option maxRecDepth 8000 in
/-- **`certify` does not prove it**: the model has no derived sources (the output of `Wrap` has
a message variable where a deconstruction reaches), and the search does not solve an attacker
fact through the rules, nor propose the chain reductions.  It stops at "no source for the
attacker fact `KU(~?0)`". -/
example : True := by
  fail_if_success
    have : Lemmas.secret := by
      certify
  trivial

/-! ### The branch of `Wrap`, by the search's moves

The search proposes neither `kdSource` nor `kdChainStep`, so it does not reach the branch.  From
the context the plan has there, after the chain's step, its move is the plan's: the step
concludes `KD(?2)`, of the message variable `Wrap` received, whose sending step and `KU` action
`Wrap`'s node has had since it was added (the exploitation of its premises, as in Tamarin), and
the search orders the chain's step before that logging (`kdBeforeKu`): the first move it
accepts, taken alone and without fuel, and the leaf closes.  Tamarin's simplifier orders the
node of `d_0_sdec` before that action as soon as the chain is extended:
`by contradiction /* cyclic */`. -/

private abbrev refs : List (SourceRefinement registry) := DefaultSources.sources

/-- The root of `secret`'s refutation, as `check` enters it: `Secret(?0)` at `#0`, and `K(?0)`
at some time point. -/
private def seed : Ctx S :=
  [.formula (.atom true (.action (.ProtoAction .Secret [mv 0]) ⟨0⟩)),
   .formula (.exT ⟨1⟩ (.atom true (.action (.K (mv 0)) ⟨1⟩)))]

-- The plan is one for that root: given its explicit leaves, it leaves one leaf that no closer
-- of the search closes, the leaf of `pub`.
#guard (Search.leafPlanData registry refs D seed secretPlan true).toOption.map
  (fun d => (d.reasons.filter (·.isNone)).length) == some 1

/-- The case `k` of the reduction `r` at `ctx`. -/
private def caseOf (ctx : Ctx S) (r : Reduction S) (k : Nat) : Ctx S :=
  ((checkReductionPrunedR registry refs D ctx r).getD []).getD k []

/-- The context of the branch of `Wrap`, after the chain's step: the plan's path to it. -/
private def wrapBranch : Ctx S :=
  ([(.openExistsAction (.exT ⟨1⟩ (.atom true (.action (.K (mv 0)) ⟨1⟩))), 0),
    (.consumes (.K (mv 0)) (.KU (mv 0)) 1, 0), (.actionOrigin (.ProtoAction .Secret [mv 0]), 0),
    (.producer (.KU (mv 0)), 0), (.kdSource (mv 0) ⟨4⟩, 0), (.producer (.Out (mv 1)), 1),
    (.kdChainStep (mv 1) ⟨5⟩ (mv 0) ⟨4⟩, 0)] : List (Reduction S × Nat)).foldl
    (fun ctx rk => caseOf ctx rk.1 rk.2) seed

-- the chain's step: `Wrap` sent `senc(?2, ?3)`, which is what the message received, `?1`, is
-- after the definitions, so the parameters of `kd_sdec` are bound to `?2` and `?3`, with no
-- equation, and the step concludes `KD(?2)`
#guard wrapBranch.contains (Constraint.eqTerm (sencP (mv 2) (mv 3)) (mv 1))
#guard wrapBranch.contains (.node ⟨9⟩ ⟨kdSdec, [mv 2, mv 3]⟩)
#guard wrapBranch.contains (.conclusionAt (.KD (mv 2)) ⟨9⟩)
#guard wrapBranch.expand.contains (.factInState (.In (mv 2)) ⟨6⟩)
-- `Wrap`'s premise `In(?2)`: the sending step at `#7`, its edge, and the `KU(?2)` logged at `#8`
#guard wrapBranch.contains (.node ⟨7⟩ ⟨AttackerRules.isend S, [mv 2]⟩)
#guard wrapBranch.contains (.edge ⟨7⟩ 0 ⟨6⟩ 0)
#guard wrapBranch.contains (Constraint.observed (.KU (mv 2)) ⟨8⟩)

/-- **The search takes `r` at `ctx`**: the first move it accepts there is of `r`'s kind and has
`r`'s one case, and it costs no fuel. -/
private def searchTakes (ctx : Ctx S) (r : Reduction S) : Bool :=
  match Search.acceptedMoves registry refs D ctx {},
      checkReductionPrunedR registry refs D ctx r with
  | (r', [c']) :: _, some [c] =>
      Search.reductionTag r' == Search.reductionTag r && c' == c &&
        ({} : Search.Memo S).freeStep registry ctx r'
  | _, _ => false

private def ordered : Ctx S := caseOf wrapBranch (.kdBeforeKu (mv 2) ⟨9⟩ ⟨8⟩) 0

#guard searchTakes wrapBranch (.kdBeforeKu (mv 2) ⟨9⟩ ⟨8⟩)

-- The ordering closes the leaf, for the search and for the kernel: the logging at `#8` is
-- before the sending step at `#7`, which is before `Wrap` at `#6` (the edge between them, read
-- through the expansion), before the reception at `#5`, before the chain's step at `#9`, which
-- is now before `#8`.
#guard !Search.leafCloses registry wrapBranch
#guard Search.leafCloses registry ordered
example : cyclicOrder ordered.expand = true := by decide +kernel

/-- **The leaf no closer discharges**, at its smallest: one name sorted fresh and public.  The
solved check does not take it for a trace either. -/
example : checkCloserR registry D
    [.termCondition (.isFresh (mv 0)), .termCondition (.isConst (mv 0))] = false := by
  decide +kernel

/-! ## The solved check -/

/-- A context with a chain is not solved: no condition says yet when a chain is. -/
example : (SolvedForm.firstFailure registry D [] chainCtx {} matches some (.openChain ..)) =
    true := by decide +kernel

end ChainWrapped

namespace ChainAenc

private abbrev S := protocolSig
private abbrev Term := S.GTerm
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
private abbrev D : CriteriaData S := criteria.checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `kd_adec`, the deconstruction rule of `adec(aenc(m, pk(sk)), sk) = m`: its key `sk` is no
argument of its carrier. -/
private def kdAdec : GLawfulProtocolRule S := AttackerRules.kdApply S adecAxiom

example : toString kdAdec.rule = "kd_adec: [KD(aenc(?0, pk(?1))), KU(?1)] --[]-> [KD(?0)]" := by
  decide +kernel

/-! ## A chain on a trace -/

private def ltk : Term := .fresh 0
private def n : Term := .fresh 1
private def a : Term := .const "A"
private def pkA : Term := .func .pk [ltk]
private def c : Term := .func .aenc [n, pkA]

/-- **The attack on `secret_no_escape`**, which Tamarin finds: `A`'s key is registered and
revealed, a secret is sent to `A`, and the attacker receives the key and the ciphertext,
decrypts, and sends the secret. -/
private def attack : List (StepD S) := ofNamed registry
  [("fr", [ltk]), ("Register", [ltk, a]), ("fr", [n]), ("Send", [n, a, pkA]),
   ("Reveal", [a, ltk]), ("irecv", [ltk]), ("coerce", [ltk]), ("irecv", [c]),
   ("kd_adec", [n, ltk]), ("coerce", [n]), ("isend", [n])]

example : (replayD registry attack).isSome = true := by decide +kernel

/-- The rule of each step. -/
example : (instances registry attack).map (·.1.rule.name) =
    ["fr", "Register", "fr", "Send", "Reveal", "irecv", "coerce", "irecv", "kd_adec", "coerce",
      "isend"] := by decide +kernel

/-- A chain on the attack, between two of its time points. -/
private abbrev chain (start : Term) (i : Nat) (goal : Term) (j : Nat) : Bool :=
  chainB registry attack start i goal j

-- one step: step 7 receives the ciphertext, step 8 decrypts it, before the `coerce` at 9
example : chain c 7 n 9 = true := by decide +kernel
-- no step: the chain ends at its start
example : chain n 8 n 9 = true := by decide +kernel
example : chain ltk 5 ltk 6 = true := by decide +kernel
-- the decryption is not before its own time point
example : chain c 7 n 8 = false := by decide +kernel
-- the step at the start concludes another `KD`: step 5 receives the key
example : chain c 5 n 9 = false := by decide +kernel
-- no step concludes a `KD` at the start: step 3 is `Send`
example : chain c 3 n 9 = false := by decide +kernel
-- the goal is not reached: nothing is extracted from the key, or the key from the ciphertext
example : chain ltk 5 n 9 = false := by decide +kernel
example : chain c 7 ltk 9 = false := by decide +kernel
-- the start is not before the stop
example : chain n 8 n 8 = false := by decide +kernel

/-! ## The cases against the trace -/

/-- `KD(?0)` in the state at `#0`: on the attack, the secret before the `coerce` at step 9. -/
private def kdCtx : Ctx S := [.factInState (.KD (mv 0)) ⟨0⟩]

/-- The case of `kdSource`, and of it the case of `kdChainStep` for `kd_adec` (the first after the
one in which the chain ends). -/
private def sourced : Ctx S :=
  ((checkReductionR registry [] D kdCtx (.kdSource (mv 0) ⟨0⟩)).getD []).headD []
private def stepped : Ctx S :=
  ((checkReductionR registry [] D sourced (.kdChainStep (mv 1) ⟨1⟩ (mv 0) ⟨0⟩)).getD []).getD 1 []

/-- The valuations: the secret; then the ciphertext received (the new metavariable of
`kdSource`) at step 7 (its new slot); then the parameters of `kd_adec`, the secret and the key,
at step 8, whose `KU` the `coerce` at step 6 logs (the slot `#5` of its logging). -/
private def r : Realization S :=
  { terms := [(⟨0⟩, n), (⟨1⟩, c), (⟨2⟩, n), (⟨3⟩, ltk)]
    times := [(⟨0⟩, 9), (⟨1⟩, 7), (⟨2⟩, 8), (⟨5⟩, 6)] }

example : realizesB registry attack r.tv r.iv r.π kdCtx = true := by decide +kernel

/-- **The attack realizes the case of `kdSource`**: the receiving step, its output and the
chain… -/
example : sourced.length = 5 ∧ sourced.expand.length = 7 := by decide +kernel
example : realizesB registry attack r.tv r.iv r.π sourced = true := by decide +kernel

/-- **…and the case of `kdChainStep`**: the decryption step with its key, logged before it, and the
chain from its conclusion, which ends there. -/
example : stepped.expand.contains (.ruleAt kdAdec ⟨2⟩) = true := by decide +kernel
example : stepped.contains (.kdChain (mv 2) ⟨2⟩ (mv 0) ⟨0⟩) = true := by decide +kernel
example : realizesB registry attack r.tv r.iv r.π stepped = true := by decide +kernel

/-- With the receiving step at the reception of the key, the trace does not realize the case:
no chain leads from the key to the secret. -/
example : realizesB registry attack r.tv (fun s => if s = ⟨1⟩ then 5 else r.iv s) r.π sourced =
    false := by decide +kernel

/-! ## `secret` -/

/-- **The plan**, with Tamarin's cases.  The public key of the `Secret`'s agent was registered
(`producer` on `!Pk`), and the attacker's `KU(~n)` comes from a `coerce`, from `pub` or from his
own fresh name.  The `KD(~n)` of the `coerce` was extracted from an output (`kdSource`):

* of `Register`, a public key: no deconstruction applies, and it is no fresh name (`kdChainStep`,
  no case).  Tamarin: `case Register  by solve( (#vl, 0) ~~> (#vk, 0) )`;
* of `Reveal`, a long-term key, which `Register` made fresh (`producer` on `!Ltk`): the chain
  ends there (`kdChainStep`), so the key is `~n`, and two rules take one fresh name.  Tamarin:
  `case Reveal  by solve( … )`;
* of `Send`, `aenc(n', pkB')`: the chain takes `kd_adec` (`kdChainStep`), with a key `KU(sk)`, and
  then ends (`kdChainStep`): `n'` is `~n`, so the two `Send` are one step (`splitEq`,
  `freshUnique`, `instanceEq`), and `sk` is the long-term key of the `Secret`'s agent
  (`decomposeTermEq`).  Tamarin: `case d_0_adec`, `case Var_fresh_1_n`.  That key is fresh, so
  its `KU` comes from a `coerce`, `pub` or the attacker's own fresh name again, and the `KD` of
  the `coerce` from an output (`kdSource`):
  - of `Register`: no case, as above;
  - of `Reveal`: the chain ends, the key revealed is the agent's, so the two `Register` are one
    step and the agent is the `Secret`'s (`instanceEq`): its `Reveal` is what the lemma excludes.
    Tamarin: `case Var_fresh_1_ltk  by contradiction /* from formulas */`;
  - of `Send`: the chain takes `kd_adec` and ends at a fresh name that `Send` and `Register`
    both take.  Tamarin: `case d_0_adec  by solve( … )`. -/
def secretPlan : Plan S :=
  .reduce (.decomposeFormula (.and (.exT ⟨1⟩ (.atom true (.action (.K (mv 1)) ⟨1⟩)))
    (.allT ⟨1⟩ (.atom false (.action (.ProtoAction .Reveal [mv 0]) ⟨1⟩))))) [
  .reduce (.openExistsAction (.exT ⟨1⟩ (.atom true (.action (.K (mv 1)) ⟨1⟩)))) [
  .reduce (.consumes (.K (mv 1)) (.KU (mv 1)) 2) [
  .reduce (.actionOrigin (.ProtoAction .Secret [mv 0, mv 1])) [
  .reduce (.producer (.ProtoFact .Pk [mv 0, mv 4])) [
  .reduce (.producer (.KU (mv 1))) [
    -- `coerce`
    .reduce (.kdSource (mv 1) ⟨6⟩) [
    .reduce (.producer (.Out (mv 6))) [
      -- `Register`
      .reduce (.kdChainStep (mv 6) ⟨7⟩ (mv 1) ⟨6⟩) [],
      -- `Reveal`
      .reduce (.producer (.ProtoFact .Ltk [mv 7, mv 6])) [
      .reduce (.kdChainStep (mv 6) ⟨7⟩ (mv 1) ⟨6⟩) [
      .reduce (.splitEq ⟨6⟩ ⟨1⟩) [
      .reduce (.freshUnique (mv 1)) []]]],
      -- `Send`
      .reduce (.kdChainStep (mv 6) ⟨7⟩ (mv 1) ⟨6⟩) [
      .reduce (.kdChainStep (mv 7) ⟨10⟩ (mv 1) ⟨6⟩) [
      .reduce (.splitEq ⟨7⟩ ⟨1⟩) [
      .reduce (.freshUnique (mv 1)) [
      .reduce (.instanceEq ⟨0⟩ ⟨8⟩) [
      .reduce (.decomposeTermEq (mv 4) (mv 9)) [
      .reduce (.rewriteFact (.KU (mv 11)) (mv 11) (mv 5)) [
      .reduce (.producer (.KU (mv 5))) [
        -- `coerce`
        .reduce (.kdSource (mv 5) ⟨14⟩) [
        .reduce (.producer (.Out (mv 12))) [
          -- `Register`
          .reduce (.kdChainStep (mv 12) ⟨15⟩ (mv 5) ⟨14⟩) [],
          -- `Reveal`
          .reduce (.producer (.ProtoFact .Ltk [mv 13, mv 12])) [
          .reduce (.kdChainStep (mv 12) ⟨15⟩ (mv 5) ⟨14⟩) [
          .reduce (.splitEq ⟨12⟩ ⟨5⟩) [
          .reduce (.freshUnique (mv 5)) [
          .reduce (.instanceEq ⟨4⟩ ⟨17⟩) [
          .close .contra]]]]],
          -- `Send`
          .reduce (.kdChainStep (mv 12) ⟨15⟩ (mv 5) ⟨14⟩) [
          .reduce (.kdChainStep (mv 13) ⟨18⟩ (mv 5) ⟨14⟩) [
          .reduce (.splitEq ⟨13⟩ ⟨5⟩) [
          .reduce (.freshUnique (mv 5)) []]]]]],
        -- `pub`
        .close .contra,
        -- `gen_fresh`
        .reduce (.freshUnique (mv 5)) []]]]]]]]]]],
    -- `pub`
    .close .contra,
    -- `gen_fresh`
    .reduce (.freshUnique (mv 1)) []]]]]]]

set_option maxRecDepth 8000 in
/-- **`secret`**, which Tamarin 1.10.0 verifies.  The kernel checks the plan with an explicit leaf
for every case, and `check_open` closes its leaves in Lean's context, the two no closer of the
search closes too, the cases of `pub` for the long-term key and for the secret: each is a fresh
name that `pub` says is public (`Leaf.isFresh_isConst`). -/
theorem secret : Lemmas.secret := by
  check_open secretPlan

set_option maxRecDepth 8000 in
/-- **`certify` does not prove it** either: no derived sources (the key of `kd_adec` is no
argument of its carrier), and it stops at "no source for the attacker fact `KU(~?1)`". -/
example : True := by
  fail_if_success
    have : Lemmas.secret := by
      certify
  trivial

end ChainAenc

/-! ## A lemma over every trace

The chain reductions need a fact about the registry and no criterion, so the checker over every
trace has them too.  `chain_origin.spthy`: `Send` outputs `senc(h(~s), k)` under the key `Setup`
outputs, and `Recv` receives a hash.  `got_origin` says that a hash `Recv` receives was sent by
`Send` or built by the attacker from a preimage he knew: its formula mentions `KU`, so neither
the bridge from the full attacker, against which the reader states the file's lemma, nor the
bridge to non-redundant traces applies.  It is stated here against the registry's attacker, with
the reader's formula, and proved over every trace.  (Over `K` it would be another lemma, and
false: the attacker who hashes a name he knows need not send the name;
`got_origin_over_K_false`, `Tamalean/Test/FullAttacker/Frontend.lean`.)  Tamarin 1.10.0 verifies
it (4 steps). -/

namespace ChainOrigin

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def hP (t : S.GTermPattern) : S.GTermPattern := .func .h [t]

/-- **The plan**, with Tamarin's cases.  `Recv` received `h(?0)`, which the attacker sent, with
`KU(h(?0))` logged before (its node's premise exploited); his `KU(h(?0))` comes from a `coerce`,
from `pub`, from his own fresh name, or from hashing (`producer`, over the rules).

* `coerce`: its `KD(h(?0))` was extracted from an output (`kdSource`), of `Setup` or of `Send`
  (`producer` on the `Out` of the receiving step).
  - `Setup` sent a fresh key, from which no chain leads to a hash (`kdChainStep`, no case);
  - `Send` sent `senc(h(~s), k)`: the chain takes `kd_sdec` (`kdChainStep`, one case), whose key
    the attacker has from `Setup`, and ends at `h(~s)` (`kdChainStep`), so `~s` is `?0`, sent
    before.  Tamarin: `case Send`, `case d_0_sdec`, `case h  by contradiction`.
* `pub`: a hash is no public name.
* his own fresh name: a hash is no fresh name either (the `fr` step of its `Fr` premise sorts it
  fresh, and the case is closed at once).
* hashing: he had `KU(?0)` before, logged when its node was added.  Tamarin: `case c_h  by
  contradiction`. -/
def gotOriginPlan : Plan S :=
  .reduce (.decomposeFormula (.and
      (.allT ⟨1⟩ (.or (.atom false (.action (.ProtoAction .Sent [mv 0]) ⟨1⟩))
        (.atom false (.tLt ⟨1⟩ ⟨0⟩))))
      (.allT ⟨1⟩ (.or (.atom false (.action (.KU (mv 0)) ⟨1⟩))
        (.atom false (.tLt ⟨1⟩ ⟨0⟩)))))) [
  .reduce (.actionOrigin (.ProtoAction .Got [hP (mv 0)])) [
  .reduce (.producer (.KU (hP (mv 0)))) [
    -- `coerce`
    .reduce (.kdSource (hP (mv 0)) ⟨4⟩) [
    .reduce (.producer (.Out (mv 1))) [
      -- `Setup`
      .reduce (.kdChainStep (mv 1) ⟨5⟩ (hP (mv 0)) ⟨4⟩) [],
      -- `Send`
      .reduce (.kdChainStep (mv 1) ⟨5⟩ (hP (mv 0)) ⟨4⟩) [
      .reduce (.kdChainStep (hP (mv 2)) ⟨8⟩ (hP (mv 0)) ⟨4⟩) [
      .close .contra]]]],
    -- `pub`
    .close .contra,
    -- `ku_h`
    .close .contra]]]

open Lean Meta Elab Tactic in
private unsafe def evalLeafPlanImpl (e : Expr) : MetaM (Except String Search.LeafPlanData) := do
  evalExpr (Except String Search.LeafPlanData)
    (← mkAppM ``Except #[mkConst ``String, mkConst ``Search.LeafPlanData]) e

open Lean Meta Elab Tactic in
@[implemented_by evalLeafPlanImpl]
private def evalLeafPlan (_e : Expr) : MetaM (Except String Search.LeafPlanData) :=
  return .error "not evaluated"

open Lean Meta Elab Tactic in
/-- Close a leaf entered over every trace by the plan `p` given by hand, with no sources: the plan
gets an explicit leaf for every case (`Search.leafPlanData`), the kernel checks it with the data
of no criteria (`checkLeafPlan_sound_all`), and its leaves are closed in Lean's context. -/
elab "close_over_every_trace " p:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let plan ← elabTerm p none
    let refs ← mkAppOptM ``List.nil #[← mkAppM ``SourceRefinement #[registry]]
    let D ← criteriaData (← mkAppOptM ``RedundancyCriteria.none #[none, some registry])
    match ← evalLeafPlan (← mkAppM ``Search.leafPlanData #[registry, refs, D, ctx, plan,
        toExpr true]) with
    | .ok d => discard <| closeWithLeafPlan "got_origin" g sig registry dt ctx htr hfu refs d true
    | .error e => throwError e
  replaceMainGoal []

/-- The formula of `got_origin`, which the reader states against the full attacker. -/
abbrev gotOriginFormula : TraceFormula S :=
  tamarinFormula All x #i. Got(h(x)) @ #i
    ==> (Ex #j. Sent(x) @ #j & #j < #i) | (Ex #k. KU(x) @ #k & #k < #i)

example : Lemmas.got_origin =
    ModuloTheory.Holds registry.withDestructorConstructions gotOriginFormula := rfl

/-- **`got_origin`, over every trace of the registry's attacker**: the goal is entered as
`certify_all_traces` enters it (`enterSeedOverEveryTrace`), and the plan, given its explicit
leaves, is checked by the plan checker with the data of no criteria (`checkLeafPlan_sound_all`),
with the registry's evidence, which the frontend decided once; its leaves are closed in Lean's
context. -/
theorem got_origin : ModuloTheory.Holds registry gotOriginFormula := by
  run_tac enterSeedOverEveryTrace
  close_over_every_trace gotOriginPlan

/-- The plan's shape: two chain steps after the source of the `KD`. -/
example : Search.planRender gotOriginPlan =
    "decomposeFormula → actionOrigin → producer [kdSource → producer [kdChainStep [] | \
      kdChainStep → kdChainStep → •] | • | •]" := by
  decide +kernel

/-- **`certify_all_traces` does not prove it**: its search proposes no chain reduction. -/
example : True := by
  fail_if_success
    have : ModuloTheory.Holds registry gotOriginFormula := by
      certify_all_traces
  trivial

end ChainOrigin

/-! ## Axioms -/

open Lean Meta in
/-- The constants the proof of `thm` mentions, through the auxiliary declarations it made. -/
private partial def proofConstants (thm : Name) : MetaM NameSet := do
  let rec go (n : Name) (acc : NameSet) : MetaM NameSet := do
    let some info := (← getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

-- The two proofs of `secret` go through the soundness of the checker over non-redundant traces,
-- and the proof of `got_origin` through the one over every trace alone.
run_meta do
  for thm in [``ChainWrapped.secret, ``ChainAenc.secret] do
    let consts ← proofConstants thm
    unless consts.contains ``checkLeafPlan_sound do
      throwError "the proof of {thm} does not mention checkLeafPlan_sound"
  let consts ← proofConstants ``ChainOrigin.got_origin
  unless consts.contains ``checkLeafPlan_sound_all do
    throwError "the proof of got_origin does not mention checkLeafPlan_sound_all"
  for c in [``checkLeafPlan_sound, ``ModuloTheory.holds_iff_holdsNonRedundant] do
    if consts.contains c then
      throwError "the proof of got_origin mentions {c}"

-- Lean's axioms only.
run_meta do
  for thm in [``ChainWrapped.secret, ``ChainAenc.secret, ``ChainOrigin.got_origin,
      ``Tamalean.Core.kdChain_of_inState, ``Tamalean.Core.DeconChain.snoc,
      ``Tamalean.Core.GStep.kd_of_destruction,
      ``Tamalean.Core.Witness.chainReach_sound, ``Tamalean.Core.Witness.deconChain_of_chainB,
      ``Tamalean.Core.Refutation.Checker.Constraint.holds_of_holdsB,
      ``Tamalean.Core.Refutation.Checker.stepRecord_holds,
      ``Tamalean.Core.Refutation.Checker.kdSource_extends,
      ``Tamalean.Core.Refutation.Checker.checkKdSourceReduction_sound,
      ``Tamalean.Core.Refutation.Checker.unifyParts_sound,
      ``Tamalean.Core.Refutation.Checker.chainStepBranches_extends,
      ``Tamalean.Core.Refutation.Checker.checkChainStepReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Core.Refutation.Checker.checkLeafPlan_sound,
      ``Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_all,
      ``Tamalean.Core.Builtin.evidence_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Core.kdChain_of_inState' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kdChain_of_inState

/--
info: 'Tamalean.Core.Refutation.Checker.kdSource_extends' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kdSource_extends

/--
info: 'Tamalean.Core.Refutation.Checker.chainStepBranches_extends' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chainStepBranches_extends

/--
info: 'Tamalean.Core.Refutation.Checker.checkKdSourceReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkKdSourceReduction_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkChainStepReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkChainStepReduction_sound

/--
info: 'Tamalean.Test.Checker.KdChains.ChainWrapped.secret' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ChainWrapped.secret

/--
info: 'Tamalean.Test.Checker.KdChains.ChainAenc.secret' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ChainAenc.secret

end Tamalean.Test.Checker.KdChains
