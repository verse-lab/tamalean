import Tamalean.Engine.Normalized.FreshPositions
import Tamalean.Engine.Proof.Sources.Anchoring
import Tamalean.Engine.Proof.Sources.ConstructorSources

/-!
# Default sources derived from the registry

Tamarin precomputes the sources of the attacker's facts from the rules: a ciphertext the
protocol outputs is known because an output carried it or because the attacker built it, and a
fresh name that reaches the attacker was extracted from an output that contains it.  The
refinements that state this in Tamalean are generic core constructions, and each asks two things
of a model, both read off the registry here:

* **which terms to anchor.**  An `f`-headed term is *self-anchored* (`SelfAnchored`) when no
  output exposes it through the attacker's deconstructions except by being it, which the
  registry decides per head symbol (`Anchoring.outputsSafeAlong`).  The anchors are the compound
  `Out` conclusions of the rules (`outApplications`) whose head passes: each gets the anchored
  `KD` source `[Out t]` (`anchoredKDSchemas`), and each passing head the flat `KU` source
  `[Out f(…)]` or construction (`anchoredKUFlatSchemas`);
* **which rule variables hold atoms**, the oracle the anchoring walk and the keyed extraction
  rest on (`Anchoring.AtomicOracleNorm`).  `registryAtomic` flags a variable its rule
  side-conditions `isFresh` or `isConst`, reads from an `Fr` premise, or reads from a position
  of a protocol-fact premise that always holds a fresh name (`FreshPositions.freshPositions`,
  the greatest fixpoint over fact positions).  `registryAtomic_oracle` is its soundness,
  proved once from the fresh-position invariant: nothing is left to a model.

`derivedDefaultSources` assembles them with the generic atomic and constructor sources in the
order of MinimalPSK's hand-assembled list: the anchored `KU` schemas, the anchored `KD` schemas,
`compoundKUSchemas`, the flat atomic `KU` source and the atomic `KD` source.  It takes the
anchored heads as data (`heads`): the frontend computes them once (`anchoredHeads`), so that the
kernel, when it checks a plan against the sources, never re-runs the anchoring walk.  What it
needs of the registry beyond its shape (`hrules`) and the carrier's argument-wise symbols
(`hal`) is one `Bool`, `sourcesCheck`, a conjunction of registry checks listed with their names
in `checks` so that a frontend can say which failed; one of them is that every given head passes
the walk.  `derivedDefaultSourcesStructural` is the version for a structural carrier, the
frontend's carrier for a model without an equational builtin.

The sources are proof aids: each refinement has its soundness theorem (`…_sound`), the derived
lists too (`derivedDefaultSources_sound`), and none changes what a lemma means.

The proofs about these definitions are in `RegistrySourcesSound.lean`.
-/

namespace Tamalean.Core.RegistrySources

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed
  Tamalean.Core.Anchoring Tamalean.Core.FreshPositions Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Atomicity from the registry -/

/-- The atomicity flags of a position set: a variable its rule binds fresh (`freshVar`), or
side-conditions `isConst`. -/
def atomicOf (S : PosSet Sig) (R : GProtocolRule Sig) (x : TermMetaId) : Bool :=
  freshVar S R x || decide (GTermCondition.isConst (.metaVar x) ∈ R.sideConditions)

/-- **The registry's atomicity flags**, from its fresh positions. -/
def registryAtomic (registry : GRuleRegistry Sig) : GProtocolRule Sig → TermMetaId → Bool :=
  atomicOf (freshPositions registry.rules)

/-! ## Anchors from the registry -/

/-- The compound `Out` conclusions of the registry's rules, as head symbol and arguments, in
rule order.  Only protocol rules conclude `Out`. -/
def outApplications (registry : GRuleRegistry Sig) :
    List (Sig.FunSym × List Sig.GTermPattern) :=
  registry.rules.flatMap fun lr => lr.rule.conclusions.filterMap fun
    | .Out (.func f args) => some (f, args)
    | _ => none

/-- Their head symbols, each once, in order of first occurrence. -/
def outHeads (registry : GRuleRegistry Sig) : List Sig.FunSym :=
  (outApplications registry).foldl (init := []) fun acc fa =>
    if decide (fa.1 ∈ acc) then acc else acc ++ [fa.1]

/-- The one case of the anchored `KD` source of `t`: received in an output `Out(t)`, by a step
that concludes `KD(t)` (`pathSteps t []`). -/
def anchoredKDCases (t : Sig.GTermPattern) : List (FactSourceCase Sig) :=
  [{ description := "received (anchored)", ingredientFacts := [.Out t],
     derivation := some (.extract []), concluded := pathSteps t [] }]

/-- **The anchored heads**: the output heads that pass the anchoring walk under the registry's
atomicity flags.  Computed once, by the frontend when it installs a model's sources, and passed
to `derivedDefaultSources` as data, so that checking a plan never re-runs the walk. -/
def anchoredHeads (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (argwise : Sig.FunSym → Bool) :
    List Sig.FunSym :=
  (outHeads registry).filter fun f =>
    outputsSafeAlong registry axioms (registryAtomic registry) f argwise

/-! ## The registry checks -/

/-- The checks `derivedDefaultSources` rests on, each with what it says. -/
def checks (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (argwise : Sig.FunSym → Bool)
    (heads : List Sig.FunSym) : List (String × Bool) :=
  [("every `Fr` conclusion has a fresh payload", registry.freshPayloadCheck),
   ("only the attacker's `fr` rule concludes `Fr` or logs its action", registry.frFromFreshB),
   ("no protocol rule concludes an attacker fact", ps.all protoConcludesNoAttacker),
   ("every destructor equation has one carrier and a variable right-hand side",
      axioms.all axiomDeconWF),
   ("every destructor equation extracts an argument of its carrier",
      axioms.all fun ax => (moveOf (Sig := Sig) ax).isSome),
   ("every destructor equation's keys are arguments of its carrier",
      axioms.all fun ax => (keyedMoveOf (Sig := Sig) ax).isSome),
   ("the patterns the derivation reads are built from argument-wise symbols, and the \
      outputs' reachable positions are well-formed", outputsPosWFAlong registry axioms argwise),
   ("every variable the attacker's deconstructions reach in an output holds a name",
      collectAtomicOK registry axioms (registryAtomic registry)
        && subAtomicOK registry axioms (registryAtomic registry)),
   ("every anchored head passes the anchoring walk",
      heads.all fun f => outputsSafeAlong registry axioms (registryAtomic registry) f argwise)]

/-- All of `checks`. -/
def sourcesCheck (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (argwise : Sig.FunSym → Bool)
    (heads : List Sig.FunSym) : Bool :=
  (checks registry axioms ps argwise heads).all (·.2)

/-! ## For a structural carrier -/

/-- The symbols a structural carrier is argument-wise at: every constructor. -/
abbrev constructorArgwise (Sig : GProtocolSignature) : Sig.FunSym → Bool :=
  fun f => !Sig.isDestructor f

end Tamalean.Core.RegistrySources
