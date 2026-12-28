module

public import Tamalean.Spec.Model
public import Tamalean.Metatheory.Normalized.RegistrySound
public import Tamalean.Engine.Normalized.ModuloTheory
public import Tamalean.Engine.SplitAttacker.Theory

/-!
# The split attacker of a model

The engine's checker and search run on the split attacker of Tamarin's implementation: knowledge
split into `KU` and `KD`, construction rules for constructors, and destruction rules computed from
the equations (`defaultAttackerRules`).  This file computes it from a model against the
Dolev–Yao attacker (`DYModel`, `Tamalean/Spec/Model.lean`), as functions of the model: the theory
symbols, the union symbols, the destructor and ground equations, the attacker's rules and the
registry the checker and the search run on (`SplitAttacker.registry M`).  They are not in the
model's namespace: a model has no dot notation for them.

Nothing here is part of what a lemma of a model states: the bridge
(`Tamalean/Metatheory/SplitAttacker/Bridge.lean`) carries results about the registry to the model.

**The theories.**  Each theory is a *layer* or a *base* theory, by the shape of its equations
(`isLayer`, `Tamalean/Engine/SplitAttacker/Theory.lean`), classified once over its own declarations
and carried into the model's signature (`Theory.embed`).  A layer's equations lie on top of the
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
`Destructors` of the model's signature, which a generated model gets from its layer of destructor
equations (`destructors`), and its flag that every rule is constructor-only is the engine's check
of the model's protocol rules against them (`protocolConstructorOnly`).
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

/-- The union symbol `u` as the symbols of the multiset theory, when it has the arity of a
union. -/
def multisetSymbols? {TSig : GTermSignature} (u : TSig.FunSym) :
    Option (Engine.Theories.Multiset.Symbols TSig) :=
  if h : [u].map TSig.funArity = [2] then some ⟨u, h⟩ else none

/-! ## Per model -/

variable {FA : FASig} (M : DYModel FA)

/-- The base theories: those that are no layer, in the model's order. -/
def baseTheories : List Theory := M.theories.filter (!isLayer ·)

theorem mem_of_baseTheories_eq {T : Theory} (h : baseTheories M = [T]) : T ∈ M.theories :=
  List.mem_of_mem_filter (h ▸ List.mem_singleton_self T : T ∈ baseTheories M)

/-- The symbols that get the theory deconstructions: the base theories'. -/
def theorySymbols : List (Model.sig M.theories FA).FunSym :=
  M.theories.attach.flatMap fun ⟨T, hT⟩ => (deconstructed T).map (Theory.embed FA hT).fn

/-- **The unions the attacker takes apart**: the theories' union symbols, as the symbols of
the multiset theory (`ModuloTheory.unions`). -/
def unions : List (Engine.Theories.Multiset.Symbols (Model.sig M.theories FA).toGTermSignature) :=
  (M.theories.attach.flatMap fun ⟨T, hT⟩ =>
    (unionSymbolsOf T).map (Theory.embed FA hT).fn).filterMap multisetSymbols?

/-- The union symbols: the unions'. -/
def unionSymbols : List (Model.sig M.theories FA).FunSym := (unions M).map (·.mun)

/-- The equations of the base theories, in the model's order. -/
def baseEquations : Equations (Model.sig M.theories FA).toGTermSignature :=
  M.theories.attach.flatMap fun ⟨T, hT⟩ =>
    if isLayer T then [] else T.equations.rename (Theory.embed FA hT).fn

/-- The equations of the layers, in the model's order. -/
def layerEquations : Equations (Model.sig M.theories FA).toGTermSignature :=
  M.theories.attach.flatMap fun ⟨T, hT⟩ =>
    if isLayer T then T.equations.rename (Theory.embed FA hT).fn else []

variable [Destructors (Model.sig M.theories FA).toGTermSignature]

/-- **The destructor equations**, as lawful rewrite rules, in the model's order. -/
def destructorRules : List (GLawfulRewriteRule (Model.sig M.theories FA).toGTermSignature) :=
  (layerEquations M).filterMap destructorRule?

/-- **The ground equations**, in the model's order. -/
def groundEquations : Equations (Model.sig M.theories FA).toGTermSignature :=
  (layerEquations M).filter isGround

/-- **Every layer equation is of a kind the split attacker represents**: a destructor equation
or a ground one.  A model decides it per model. -/
def wellKinded : Bool := (layerEquations M).all fun e => (destructorRule? e).isSome || isGround e

/-- **The split attacker's rules**: the default attacker for the destructor equations, the theory
symbols and the union symbols. -/
def attackerRules : List (GLawfulProtocolRule (Model.sig M.theories FA)) :=
  defaultAttackerRules _ (destructorRules M) (theorySymbols M) (unionSymbols M)

/-- **The model's protocol rules apply no destructor** (`GProtocolRule.constructorOnly`), the
destructors the engine infers from the model's theories (`Destructors`).  This is the engine's
check: rule validity does not ask it, as Tamarin does not.  A model decides it per model. -/
def protocolConstructorOnly : Bool := M.protocolRules.all fun lr => lr.rule.constructorOnly

/-- **The split registry the checker and the search run on**: the split attacker's rules, then the
model's protocol rules.  Its flag that every rule is constructor-only is the engine's check of the
model's rules (`protocolConstructorOnly`); the split attacker's rules are constructor-only by
construction. -/
def registry : GRuleRegistry (Model.sig M.theories FA) where
  rules := attackerRules M ++ M.protocolRules
  constructorOnly := protocolConstructorOnly M
  constructorOnly_sound := GRuleRegistry.rules_constructorOnly_of_default_protocol

/-- The registry's equations are the model's, and its unions the theories'. -/
instance : ModuloTheory (registry M) where
  equations := M.equations
  unions := unions M

/-- **All theories' attacker rules together are one `takeApart` rule per multiset union**: then
the textbook attacker of the model (`TextbookAttacker.rules`) is the engine's textbook attacker
for the unions (`TextbookAttacker.rulesWith`).  Without the multiset theory both sides are
empty; with it both are `[takeApart mun]`.  Only a theory that brings another attacker rule
breaks it.  It holds by `rfl` at a concrete model. -/
def TakesUnionsApart : Prop :=
  (M.theories.attach.flatMap fun ⟨T, hT⟩ =>
      T.attackerRules.map (GLawfulProtocolRule.rename (Theory.embed FA hT))) =
    (unions M).map (Engine.Theories.Multiset.takeApart _)

end SplitAttacker

end Tamalean.Metatheory
