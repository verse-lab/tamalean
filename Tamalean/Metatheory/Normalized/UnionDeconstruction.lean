module

public import Tamalean.Engine.Syntax.Attacker
import Tamalean.Metatheory.Normalized.ModuloTheorySound
import Tamalean.Metatheory.Normalized.Origination
public import Tamalean.Metatheory.Normalized.Semantics
public import Tamalean.Engine.Normalized.LawfulCarrier

/-!
# Union deconstruction, modulo the equations

Tamarin's intruder rule for multisets, `d_union : [KD(x ++ y)] --> [KD(x)]`
(`multisetIntruderRules`, `lib/theory/src/Theory/Tools/IntruderRules.hs`), is a rule modulo AC.
Its instances are the pairs of a premise `KD(s)` and a conclusion `KD(c)` with `s = x ++ y` and
`c = x` modulo the equations, for any terms `x` and `y`: since `++` is associative and
commutative, `x` is any non-empty proper sub-multiset of `s`.

Tamalean has the one rule `AttackerRules.kdUnionRule u`, `[KD u(x, y)] --> [KD x]`, whose steps
read and conclude normal forms.  This file proves that it has every instance of Tamarin's:

* `kdUnionStep_premise`, `kdUnionStep_conclusion`: the step at `x`, `y` reads `KD` of the normal
  form of `u(x, y)` and concludes `KD` of the normal form of `x`, and it logs nothing;
* `kdUnionStep_instance`: for a registry whose normalizer decides its equations (`ModuloTheory`),
  if `s = u(x, y)` and `c = x` modulo the equations, the step at `x`, `y` reads `KD` of `s`'s
  normal form and concludes `KD` of `c`'s.  Facts of a trace are normal forms, so that is every
  instance of the rule modulo the equations;
* `kdUnionStep_transition`: the step fires in every state that has its premise, in a registry
  that has the rule.

`Tamalean/Metatheory/Theories/Multiset/Attacker.lean` instantiates it for multiset union: the one rule also
takes the second argument out, and any regrouping of the union.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace AttackerRules
open Tamalean.Engine.AttackerRules

/-- The valuation of a union deconstruction: `x`, the part it concludes, and `y`, the rest. -/
def unionVal (x y : Sig.GTerm) : Sig.TermValuation :=
  fun id => if id.val = 0 then x else y

/-- **The union deconstruction at `u`, taking `x` out of `u(x, y)`**, as a step. -/
def kdUnionStep (registry : GRuleRegistry Sig) [RegistryCarrier registry] (u : Sig.FunSym)
    (hu : Sig.isDestructor u = false) (har : Sig.funArity u = 2) (x y : Sig.GTerm) : GStep Sig :=
  ⟨kdUnion Sig u hu har, unionVal x y, registry.theory⟩

section Step

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {u : Sig.FunSym} {hu : Sig.isDestructor u = false}
  {har : Sig.funArity u = 2} {x y : Sig.GTerm}

/-- The step reads `KD` of the normal form of `u(x, y)`, and nothing else. -/
theorem kdUnionStep_premise :
    (kdUnionStep registry u hu har x y).premise =
      {GFact.KD (registry.theory.normTerm (.func u [x, y]))} := by
  simp [GStep.premise, kdUnionStep, kdUnion, kdUnionRule, unionVal, GFactPattern.evalT,
    registry.theory.normFact_eq, GFact.eval, GFact.mapTerms]

/-- The step concludes `KD` of the normal form of `x`, and nothing else. -/
theorem kdUnionStep_conclusion :
    (kdUnionStep registry u hu har x y).conclusion =
      {GFact.KD (registry.theory.normTerm x)} := by
  simp [GStep.conclusion, kdUnionStep, kdUnion, kdUnionRule, unionVal, GFactPattern.evalT,
    registry.theory.normFact_eq, GFact.eval, GFact.mapTerms]

/-- The step logs nothing. -/
theorem kdUnionStep_label : (kdUnionStep registry u hu har x y).label = 0 := by
  simp [GStep.label, kdUnionStep, kdUnion, kdUnionRule]

/-- The rule has no side condition. -/
theorem kdUnionStep_side : (kdUnionStep registry u hu har x y).sideConditionsHold := by
  intro c hc
  simp [kdUnionStep, kdUnion, kdUnionRule] at hc

/-- **Every instance of Tamarin's `d_union` modulo the equations is a step of `kdUnionRule`.**
If `s = u(x, y)` and `c = x` modulo the registry's equations, the step at `x`, `y` reads `KD` of
the normal form of `s` and concludes `KD` of the normal form of `c`. -/
theorem kdUnionStep_instance [ModuloTheory registry] [LawfulCarrier registry] {s c : Sig.GTerm}
    (hs : EquationalEq (ModuloTheory.equations registry) s (.func u [x, y]))
    (hc : EquationalEq (ModuloTheory.equations registry) c x) :
    (kdUnionStep registry u hu har x y).premise = {GFact.KD (registry.theory.normTerm s)} ∧
      (kdUnionStep registry u hu har x y).conclusion =
        {GFact.KD (registry.theory.normTerm c)} := by
  rw [kdUnionStep_premise, kdUnionStep_conclusion,
    (LawfulCarrier.normalizing (registry := registry) s _).mp hs,
    (LawfulCarrier.normalizing (registry := registry) c _).mp hc]
  exact ⟨rfl, rfl⟩

/-- **The step fires wherever its premise is known**: in a registry with the rule, from a state
that has `KD` of the normal form of `u(x, y)`, to the state that also has `KD` of the normal form
of `x`. -/
theorem kdUnionStep_transition (hmem : kdUnion Sig u hu har ∈ registry.rules) {st : GState Sig}
    (hKD : GFact.KD (registry.theory.normTerm (.func u [x, y])) ∈ st.persistent) :
    GTransition registry st (kdUnionStep registry u hu har x y)
      ⟨st.linear, st.persistent ∪ {GFact.KD (registry.theory.normTerm x)}⟩ := by
  have hlin : ∀ t : Sig.GTerm, filterLinear ({GFact.KD t} : Multiset (GFact Sig)) = 0 := by
    intro t; simp [filterLinear, Multiset.filter_singleton]
  have hpers : ∀ t : Sig.GTerm,
      filterPersistent ({GFact.KD t} : Multiset (GFact Sig)) = {GFact.KD t} := by
    intro t; simp [filterPersistent, Multiset.filter_singleton]
  refine GTransition.mk' (kdUnionStep registry u hu har x y) st hmem rfl kdUnionStep_side ?_ ?_ ?_
  · rw [kdUnionStep_premise, hpers]
    simpa using hKD
  · rw [kdUnionStep_premise, hlin, Multiset.add_zero]
  · rw [kdUnionStep_conclusion, hlin, hpers, Multiset.add_zero]

end Step

end AttackerRules

end Tamalean.Metatheory
