module

public import Tamalean.Metatheory.Theories.DHGroup.ForbiddenExp
public import Tamalean.Examples.DH.Model
meta import Tamalean.Metatheory.Theories.DHGroup.ForbiddenExp
meta import Tamalean.Examples.DH.Model
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Forbidden exponentiation, end to end

The built-in criteria end with no forbidden deconstruction (`DeductionOrder.forbiddenStep`):
under Diffie–Hellman, no `d_exp_0` step reads `KU(e)` and concludes `KD(g^c)` with `g` without a
fresh name and every atom of `c` an atom of `e` (`DHGroup.forbiddenExp`, Tamarin's N7).  What is
checked here, by the kernel:

* **the traces the criteria keep** and the model's forbidden pattern `forbiddenExp`;
* **the elimination on a trace**, by `decide +kernel`: a protocol reveals `~x` and sends
  `'g'^~x`; the attacker raises `'g'^~x` to `~b*inv(~x)`, with a name `~b` of his own, which gives
  `'g'^~b`: the step is forbidden, and the elimination builds `'g'^~b` by `ku_exp('g', ~b)`
  instead;
* the theorems' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.ForbiddenExp

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Theories.DHGroup

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} [Destructors S.toGTermSignature] (dt : GDetailedTrace S) : List String :=
  dt.map (·.lawfulRule.rule.name)

tamarin_theory DhReveal
builtins: diffie-hellman
rule Gen: [Fr(~x)] --> [Out(~x), Out('g'^~x)]
end

namespace Reveal

open DhReveal

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- **The traces the model's criteria keep**: those up to the product split, without a
forbidden exponentiation. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion registryNormalConstruction.inT dt ∧
        normalDeduction registryNormalDeduction.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt ∧
        GroupSplit.criterion (splitGroups registry theorySymbols) dt ∧
        ForbiddenDeconstruction.criterion
          (forbiddenExp theorySymbols registryNormalDeduction.tests.inT) dt :=
  Builtin.nonRedundant_iff

/-- The model's criteria have the forbidden pattern `forbiddenExp`, the last. -/
example : (criteria.patterns.map (·.name)).getLast? = some "forbiddenExp" := by decide +kernel

def nf (t : Term) : Term := registry.theory.normTerm t
def x : Term := .fresh 0
def b : Term := .fresh 1
def g : Term := .const "g"
def gx : Term := nf (.func Fun.exp [g, x])
def ix : Term := nf (.func Fun.inv [x])
def e : Term := nf (.func Fun.mult [b, ix])
def gb : Term := nf (.func Fun.exp [gx, e])

/-- The protocol reveals `~x` and sends `'g'^~x`; the attacker receives both, coerces `~x`,
generates `~b`, builds `~b*inv(~x)`, takes `d_exp_0('g'^~x, ~b*inv(~x))`, which concludes
`'g'^~b`, coerces it and sends it. -/
def raised : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [x]), (Gen, vals [x]),
   (AttackerRules.irecv S, vals [x]), (AttackerRules.coerce S, vals [x]),
   (AttackerRules.irecv S, vals [gx]),
   (TextbookAttacker.fr S, vals [b]), (AttackerRules.genFresh S, vals [b]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [x]),
   (AttackerRules.kuApply S Fun.mult (by decide), vals [b, ix]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [gx, e]),
   (AttackerRules.coerce S, vals [gb]), (AttackerRules.isend S, vals [gb])]

/-- The conclusion is `'g'^~b`. -/
example : gb = nf (.func Fun.exp [g, b]) := by decide +kernel

/-- It is a trace that meets the criteria up to the product split, but has a forbidden
exponentiation. -/
example : (registry.replayFrom initialState raised).isSome = true ∧
    normalDeduction registryNormalDeduction.tests raised ∧
    DeconstructionFirst (transparentTerm registry [registryPairingHead]) registry.theory.argwise
      raised ∧
    freshNamesCriterion raised ∧
    GroupSplit.criterion (splitGroups registry theorySymbols) raised ∧
    ¬ ForbiddenDeconstruction.criterion
      (forbiddenExp theorySymbols registryNormalDeduction.tests.inT) raised := by
  decide +kernel

/-- **The elimination builds `'g'^~b` instead**: `pub('g')` and `ku_exp('g', ~b)` conclude
what the forbidden step did, as `KU`, and the `coerce` of it is left out (the criteria before
it place the `coerce` of `~x` just before its use). -/
example : names (criteria.eliminate raised) =
    ["fr", "Gen", "irecv", "irecv", "fr", "gen_fresh", "coerce", "ku_inv", "ku_mult", "pub",
      "ku_exp", "isend"] := by decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate raised)).isSome = true ∧
    (criteria.eliminate raised).kuFreeLabels = raised.kuFreeLabels ∧
    ForbiddenDeconstruction.criterion
      (forbiddenExp theorySymbols registryNormalDeduction.tests.inT)
      (criteria.eliminate raised) := by decide +kernel

private theorem raised_valid : registry.ValidTrace raised :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The same from the elimination's specification: a valid trace the criteria keep, with the
labels of the original. -/
theorem eliminate_raised : registry.ValidTrace (criteria.eliminate raised) ∧
    criteria.NonRedundant (criteria.eliminate raised) ∧
    (criteria.eliminate raised).kuFreeLabels = raised.kuFreeLabels :=
  criteria.eliminate_spec raised raised_valid

end Reveal

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.DeductionOrder.forbiddenStep,
      ``Tamalean.Metatheory.DeductionOrder.SplitClosure.eliminate_noForbidden,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_noForbidden,
      ``Tamalean.Metatheory.Builtin.criteria, ``Tamalean.Metatheory.Builtin.nonRedundant_iff,
      ``Tamalean.Metatheory.Builtin.evidence_sound,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.orderClosure,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.forbiddenExpPattern,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.order,
      ``Tamalean.Metatheory.Refutation.Checker.patternAtoms_cover,
      ``Reveal.eliminate_raised] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

end Tamalean.Test.Redundancy.ForbiddenExp
