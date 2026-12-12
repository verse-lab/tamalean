module

public import Tamalean.Spec.Model
public import Tamalean.Core.Normalized.RegistrySound
public import Tamalean.Engine.Normalized.ModuloTheory

/-!
# The split attacker of a model

The engine's checker and search run on the split attacker of Tamarin's implementation: knowledge
split into `KU` and `KD`, construction rules for constructors, and destruction rules computed from
the equations (`defaultAttackerRules`).  This file computes it from a model against the
Dolev–Yao attacker (`DYModel`, `Tamalean/Spec/Syntax/Model.lean`).  `SplitAttackerModel` extends
the model, and `toSplitAttacker` builds it.  Its getters are the theory symbols, the union
symbols, the destructor and ground equations, the attacker's rules and the registry the checker
and the search run on.

Nothing here is part of what a lemma of a model states: the bridge
(`Tamalean/Core/SplitAttacker/Bridge.lean`) carries results about the registry to the model.

**The equations.**  The model has one list, as written.  `destructorRule?` reads `f(args) = x`,
with `x` a variable, as a lawful rewrite rule, and decides its validity on the spot; `isGround`
reads `f(args) = c`, with `c` a nullary symbol.  The destructor equations give the split
attacker's destruction rules; the ground ones give none, as in Tamarin (`destructionRules`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`).  `wellKinded` says every equation is of one of
the two kinds; a model decides it per model.

The search reads the generated registry, so this file belongs with the engine's compiled code
(`Tamalean/Engine/SplitAttacker/`).  It sits here for now: the proof that the registry's rules
are constructor-only (`GRuleRegistry.rules_constructorOnly_of_default_protocol`) is in the proof
library.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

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

variable {TSig : GTermSignature}

/-- The symbols of a builtin that get the theory deconstructions (`d_exp`, `d_xor`), in the
frontend's order: plans name rules by position. -/
def theorySymbols : Model.Builtin TSig → List TSig.FunSym
  | .diffieHellman S => [S.exp, S.mult, S.inv, S.one, S.neutral]
  | .diffieHellmanAdditive S => [S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult]
  | .xor x z => [x, z]
  | .multiset _ => []

end SplitAttacker

/-- **A model with the split attacker** (`KU`/`KD`), computed from a model against the Dolev–Yao
attacker. -/
structure SplitAttackerModel (Sig : GProtocolSignature) extends DYModel Sig

/-- The split attacker of a model. -/
def toSplitAttacker (M : DYModel Sig) : SplitAttackerModel Sig := ⟨M⟩

namespace SplitAttackerModel

open SplitAttacker

variable (S : SplitAttackerModel Sig)

/-- The symbols that get the theory deconstructions: the builtins'. -/
def theorySymbols : List Sig.FunSym := S.builtins.flatMap SplitAttacker.theorySymbols

/-- The union symbols: the builtins' unions'. -/
def unionSymbols : List Sig.FunSym := S.unions.map (·.mun)

/-- **The destructor equations**, as lawful rewrite rules, in the model's order. -/
def destructorRules : List (GLawfulRewriteRule Sig.toGTermSignature) :=
  S.equations.filterMap destructorRule?

/-- **The ground equations**, in the model's order. -/
def groundEquations : Equations Sig.toGTermSignature := S.equations.filter isGround

/-- **Every equation is of a kind the split attacker represents**: a destructor equation or a
ground one.  A model decides it per model. -/
def wellKinded : Bool := S.equations.all fun e => (destructorRule? e).isSome || isGround e

/-- **The split attacker's rules**: the default attacker for the destructor equations, the theory
symbols and the union symbols. -/
def attackerRules : List (GLawfulProtocolRule Sig) :=
  defaultAttackerRules Sig S.destructorRules S.theorySymbols S.unionSymbols

/-- **The split registry the checker and the search run on**: the split attacker's rules, then the
model's protocol rules.  Every rule is constructor-only. -/
def registry : GRuleRegistry Sig where
  rules := S.attackerRules ++ S.rules
  constructorOnly := true
  constructorOnly_sound := fun _ =>
    GRuleRegistry.rules_constructorOnly_of_default_protocol S.protocol

/-- The registry's equations are the model's, and its unions the builtins'. -/
instance : ModuloTheory S.registry where
  equations := S.allEquations
  unions := S.unions

end SplitAttackerModel

end Tamalean.Core
