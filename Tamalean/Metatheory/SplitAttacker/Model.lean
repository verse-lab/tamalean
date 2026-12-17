module

public import Tamalean.Spec.Model
public import Tamalean.Metatheory.Normalized.RegistrySound
public import Tamalean.Engine.Normalized.ModuloTheory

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

**The equations.**  The model has one list of its own, as written (`userEquations`).
`destructorRule?` reads `f(args) = x`, with `x` a variable, as a lawful rewrite rule, and decides
its validity on the spot; `isGround` reads `f(args) = c`, with `c` a nullary symbol.  The destructor equations give the split
attacker's destruction rules; the ground ones give none, as in Tamarin (`destructionRules`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`).  `wellKinded` says every equation is of one of
the two kinds; a model decides it per model.

**The builtins.**  A builtin's symbols (`b.theory.symbols b.S`) get the theory deconstructions
(`Builtin.theorySymbols b`), except the multiset builtin's, which is a union symbol (`b.theory.kind`).  The split attacker
takes a union apart with its own rule (`AttackerRules.kdUnionRule`), not with the builtin's
attacker rule.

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

open Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace SplitAttacker

/-- The equation a rewrite rule states, read left to right. -/
def eqOf (r : GRewriteRule Sig.toGTermSignature) :
    GTermPattern Sig.toGTermSignature × GTermPattern Sig.toGTermSignature :=
  (.func r.head r.args, r.rhs)

/-- **A destructor equation**, `f(args) = x` with `x` a variable of an argument, as a lawful
rewrite rule: its validity is decided here, per equation. -/
def destructorRule? : GTermPattern Sig.toGTermSignature × GTermPattern Sig.toGTermSignature →
    Option (GLawfulRewriteRule Sig.toGTermSignature)
  | (.func f args, .metaVar x) =>
      if h : (⟨f, args, .metaVar x⟩ : GRewriteRule Sig.toGTermSignature).valid = true then
        some ⟨_, h⟩
      else none
  | _ => none

/-- **A ground equation**, `f(args) = c` with `c` a nullary symbol: it gives no destruction
rule. -/
def isGround : GTermPattern Sig.toGTermSignature × GTermPattern Sig.toGTermSignature → Bool
  | (.func _ _, .func _ []) => true
  | _ => false

theorem eqOf_destructorRule?
    {e : GTermPattern Sig.toGTermSignature × GTermPattern Sig.toGTermSignature}
    {r : GLawfulRewriteRule Sig.toGTermSignature} (h : destructorRule? e = some r) :
    eqOf r.rule = e := by
  unfold destructorRule? at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-! ## Per builtin -/

namespace Builtin

variable {TSig : GTermSignature}

/-- The symbols of a builtin that get the theory deconstructions (`d_exp`, `d_xor`), in the
frontend's order (plans name rules by position): its theory's symbols, except under the multiset
builtin, whose symbol is a union symbol. -/
def theorySymbols (b : Model.Builtin TSig) : List TSig.FunSym :=
  if b.theory.kind = .multiset then [] else b.theory.symbols b.S

/-- The union symbols of a builtin: the multiset builtin's symbol, none for the others. -/
def unionSymbols (b : Model.Builtin TSig) : List TSig.FunSym :=
  if b.theory.kind = .multiset then b.theory.symbols b.S else []

end Builtin

/-- The union symbol `u` as the symbols of the multiset theory, when it has the arity of a
union. -/
def multisetSymbols? {TSig : GTermSignature} (u : TSig.FunSym) :
    Option (Theories.Multiset.Symbols TSig) :=
  if h : [u].map TSig.funArity = [2] then some ⟨u, h⟩ else none

/-! ## Per model -/

variable (M : DYModel Sig)

/-- The symbols that get the theory deconstructions: the builtins'. -/
def theorySymbols : List Sig.FunSym := M.builtins.flatMap Builtin.theorySymbols

/-- **The unions the attacker takes apart**: the multiset builtin's symbol, as the symbols of
the multiset theory (`ModuloTheory.unions`). -/
def unions : List (Theories.Multiset.Symbols Sig.toGTermSignature) :=
  (M.builtins.flatMap Builtin.unionSymbols).filterMap multisetSymbols?

/-- The union symbols: the unions'. -/
def unionSymbols : List Sig.FunSym := (unions M).map (·.mun)

/-- **The destructor equations**, as lawful rewrite rules, in the model's order. -/
def destructorRules : List (GLawfulRewriteRule Sig.toGTermSignature) :=
  M.userEquations.filterMap destructorRule?

/-- **The ground equations**, in the model's order. -/
def groundEquations : Equations Sig.toGTermSignature := M.userEquations.filter isGround

/-- **Every equation is of a kind the split attacker represents**: a destructor equation or a
ground one.  A model decides it per model. -/
def wellKinded : Bool := M.userEquations.all fun e => (destructorRule? e).isSome || isGround e

/-- **The split attacker's rules**: the default attacker for the destructor equations, the theory
symbols and the union symbols. -/
def attackerRules : List (GLawfulProtocolRule Sig) :=
  defaultAttackerRules Sig (destructorRules M) (theorySymbols M) (unionSymbols M)

/-- **The model's protocol rules apply no destructor** (`GProtocolRule.constructorOnly`), the
destructors the engine infers from the model's theory (`Destructors`).  This is the engine's check:
rule validity does not ask it, as Tamarin does not.  A model decides it per model. -/
def protocolConstructorOnly : Bool := M.protocolRules.all fun lr => lr.rule.constructorOnly

/-- **The split registry the checker and the search run on**: the split attacker's rules, then the
model's protocol rules.  Its flag that every rule is constructor-only is the engine's check of the
model's rules (`protocolConstructorOnly`); the split attacker's rules are constructor-only by
construction. -/
def registry : GRuleRegistry Sig where
  rules := attackerRules M ++ M.protocolRules
  constructorOnly := protocolConstructorOnly M
  constructorOnly_sound := GRuleRegistry.rules_constructorOnly_of_default_protocol

/-- The registry's equations are the model's, and its unions the builtins'. -/
instance : ModuloTheory (registry M) where
  equations := M.equations
  unions := unions M

/-- **All builtins' attacker rules together are one `takeApart` rule per multiset union**: then
the textbook attacker of the model (`TextbookAttacker.rules`) is the engine's textbook attacker
for the unions (`TextbookAttacker.rulesWith`).  Without the multiset builtin both sides are
empty; with it both are `[takeApart mun]`.  Only a builtin that brings another attacker rule
breaks it.  It holds by `rfl` at a concrete model. -/
def TakesUnionsApart : Prop :=
  M.builtins.flatMap (fun b => b.theory.attackerRules b.S) =
    (unions M).map (Theories.Multiset.takeApart Sig)

end SplitAttacker

end Tamalean.Metatheory
