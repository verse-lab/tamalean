module

public import Tamalean.Spec.Model
public import Tamalean.Metatheory.Normalized.RegistrySound
public import Tamalean.Engine.Normalized.ModuloTheory
public import Tamalean.Engine.SplitAttacker.Theory

/-!
# The split attacker of a model

The engine's checker and search run on the split attacker of Tamarin's implementation: knowledge
split into `KU` and `KD`, construction rules for constructors, and destruction rules computed from
the equations (`defaultAttackerRules`).  This file computes it for a model against the
Dolev–Yao attacker (`DYModel`, `Tamalean/Spec/Model.lean`), over any signature that interprets the
model's theories (`Interpretation`): the model's own (`Interpretation.embed`) or one renamed from
it.  It computes, as functions of the interpretation and the protocol rules, the theory symbols,
the union symbols, the destructor and ground equations, the attacker's rules and the registry the
checker and the search run on (`SplitAttacker.registry ι ps`).  They are not in the model's
namespace: a model has no dot notation for them.

Nothing here is part of what a lemma of a model states: the bridge
(`Tamalean/Metatheory/SplitAttacker/Bridge.lean`) carries results about the registry to the model.

**The theories.**  Each theory is a *layer* or a *base* theory, by the shape of its equations
(`isLayer`, `Tamalean/Engine/SplitAttacker/Theory.lean`), classified once over its own declarations
and carried into the signature along the interpretation.  A layer's equations lie on top of the
others: `destructorRule?` reads `f(args) = x` as a lawful rewrite rule, and decides its validity on
the spot; `isGround` reads `f(args) = c`.  The destructor equations give the split attacker's
destruction rules; the ground ones give none, as in Tamarin (`destructionRules`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`).  `wellKinded` says every layer equation is of one
of the two kinds; a model decides it per model.  A base theory's symbols get the theory
deconstructions (`deconstructed`), except its union symbols, which the split attacker takes apart
with its own rule (`AttackerRules.kdUnionRule`).

The search reads the generated registry, so this file belongs with the engine's compiled code
(`Tamalean/Engine/SplitAttacker/`).  It sits here for now: the proof that the registry's rules
are constructor-only (`GRuleRegistry.rules_constructorOnly_of_default_protocol`) is in the proof
library.

**The destructors.**  The specification has none.  The registry reads them from the instance of
`Destructors` of the signature, which a generated model gets from its layer of destructor
equations (`destructors`), and its flag that every rule is constructor-only is the engine's check
of the protocol rules against them (`protocolConstructorOnly`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Engine.Normalization Tamalean.Engine.SplitAttacker

namespace SplitAttacker

section

variable {TSig : GTermSignature} [Destructors TSig]

/-- The equation a rewrite rule states, read left to right. -/
def eqOf (r : GRewriteRule TSig) : GTermPattern TSig × GTermPattern TSig :=
  (.func r.head r.args, r.rhs)

/-- **A destructor equation**, `f(args) = x` with `x` a variable of an argument, as a lawful
rewrite rule: its validity is decided here, per equation. -/
def destructorRule? : GTermPattern TSig × GTermPattern TSig → Option (GLawfulRewriteRule TSig)
  | (.func f args, .metaVar x) =>
      if h : (⟨f, args, .metaVar x⟩ : GRewriteRule TSig).valid = true then
        some ⟨_, h⟩
      else none
  | _ => none

theorem eqOf_destructorRule? {e : GTermPattern TSig × GTermPattern TSig}
    {r : GLawfulRewriteRule TSig} (h : destructorRule? e = some r) :
    eqOf r.rule = e := by
  unfold destructorRule? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

end

/-- The base theories: those that are no layer, in the order of the theory list. -/
def baseTheories (theories : List Theory) : List Theory := theories.filter (!isLayer ·)

theorem mem_of_baseTheories_eq {theories : List Theory} {T : Theory}
    (h : baseTheories theories = [T]) : T ∈ theories :=
  List.mem_of_mem_filter (h ▸ List.mem_singleton_self T : T ∈ baseTheories theories)

/-! ## Over an interpretation of the theories -/

variable {theories : List Theory} {Sig : GProtocolSignature} (ι : Interpretation theories Sig)

/-- The symbols that get the theory deconstructions: the base theories'. -/
def theorySymbols : List Sig.FunSym :=
  theories.attach.flatMap fun ⟨T, hT⟩ => (deconstructed T).map (ι.map hT).fn

/-- **The theories' attacker rules**, in the signature: the textbook attacker's rules besides its
own (`TextbookAttacker.rules`). -/
def theoryRules : List (GLawfulProtocolRule Sig) :=
  theories.attach.flatMap fun ⟨T, hT⟩ =>
    T.attackerRules.map (GLawfulProtocolRule.rename (ι.map hT))

/-- **The union symbols**: those the theories' attacker rules take apart (`takeApartSymbol?`). -/
def unionSymbols : List Sig.FunSym :=
  (theoryRules ι).filterMap takeApartSymbol?

/-- The equations of the base theories, in the order of the theory list. -/
def baseEquations : Equations Sig.toGTermSignature :=
  theories.attach.flatMap fun ⟨T, hT⟩ =>
    if isLayer T then [] else T.equations.rename (ι.map hT).fn

/-- The equations of the layers, in the order of the theory list. -/
def layerEquations : Equations Sig.toGTermSignature :=
  theories.attach.flatMap fun ⟨T, hT⟩ =>
    if isLayer T then T.equations.rename (ι.map hT).fn else []

variable [Destructors Sig.toGTermSignature]

/-- **The destructor equations**, as lawful rewrite rules, in the order of the theory list. -/
def destructorRules : List (GLawfulRewriteRule Sig.toGTermSignature) :=
  (layerEquations ι).filterMap destructorRule?

/-- **The ground equations**, in the order of the theory list. -/
def groundEquations : Equations Sig.toGTermSignature :=
  (layerEquations ι).filter isGround

/-- **Every layer equation is of a kind the split attacker represents**: a destructor equation
or a ground one.  A model decides it per model. -/
def wellKinded : Bool := (layerEquations ι).all fun e => (destructorRule? e).isSome || isGround e

/-- **The split attacker's rules**: the default attacker for the destructor equations, the theory
symbols and the union symbols. -/
def attackerRules : List (GLawfulProtocolRule Sig) :=
  defaultAttackerRules _ (destructorRules ι) (theorySymbols ι) (unionSymbols ι)

/-- **The protocol rules apply no destructor** (`GProtocolRule.constructorOnly`), the
destructors the engine infers from the model's theories (`Destructors`).  This is the engine's
check: rule validity does not ask it, as Tamarin does not.  A model decides it per model. -/
def protocolConstructorOnly (ps : List (GLawfulProtocolRule Sig)) : Bool :=
  ps.all fun lr => lr.rule.constructorOnly

/-- **The split registry the checker and the search run on**: the split attacker's rules, then the
protocol rules `ps`.  Its flag that every rule is constructor-only is the engine's check of the
protocol rules (`protocolConstructorOnly`); the split attacker's rules are constructor-only by
construction. -/
def registry (ps : List (GLawfulProtocolRule Sig)) : GRuleRegistry Sig where
  rules := attackerRules ι ++ ps
  constructorOnly := protocolConstructorOnly ps
  constructorOnly_sound := GRuleRegistry.rules_constructorOnly_of_default_protocol

/-- The registry's equations and attacker rules are the theories'. -/
instance (ps : List (GLawfulProtocolRule Sig)) : ModuloTheory (registry ι ps) where
  equations := ι.equations
  attackerRules := theoryRules ι

end SplitAttacker

end Tamalean.Metatheory
