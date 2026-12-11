module

public import Tamalean.Engine.Syntax.Term

/-!
# Protocol signatures and generic facts

A protocol declares its vocabulary by providing a `ProtocolSignature`:

* **function symbols** (inherited from `GTermSignature`) — `hash`, `senc`,
  `pair`, … are user-declared, not framework built-ins;
* **state-fact symbols** — `Psk`, `Setup_I`, `St_I_1`, …;
* **action-fact symbols** — `Running`, `Commit`, `Secret`, ….

The framework contributes the built-in fact/action symbols, yielding the
protocol's fact and action types `GFact Sig` and `GAction Sig`:

* built-in facts `In`, `Out`, `Fr`, `KD`, `KU` and built-in actions `Fresh`,
  `K`, `KU` are structural constructors — the built-in rules and the framework's
  syntactic guarantees refer to them generically.  The built-in `Fresh` is
  logged by the attacker's `fr` rule alone; Tamarin's Fresh rule logs no action,
  so this is a deliberate difference from Tamarin (`AttackerRules.fr`).  It is
  a constructor of its own, so a model's own action named `Fresh` (a `proto`
  action, like `minimal.spthy`'s) is never confused with it;
* everything protocol-specific is a `proto` fact/action: a declared symbol
  applied to a list of terms.

Arities are a well-formedness check (`GFact.wellFormed`), not enforced by the
types: facts with the wrong number of arguments simply never arise from
well-formed schemas and never match anything.
-/

@[expose] public section

namespace Tamalean.Core

/-- The observable vocabulary shared by protocol models that differ only in
their state-fact vocabulary. Interface transformations reuse this structure
definitionally, so their ground action traces have the same Lean type. -/
structure GActionSignature extends GTermSignature where
  -- protocol-specific actions
  ActionSym : Type
  actionArity : ActionSym → Nat
  actionName : ActionSym → String
  [deqAction : DecidableEq ActionSym]

structure GFactSignature extends GActionSignature where
  -- protocol-specific facts
  FactSym : Type
  factArity : FactSym → Nat
  persistent : FactSym → Bool
  /-- Display name, also used by DSL/server layers later. -/
  factName : FactSym → String
  [deqFact : DecidableEq FactSym]

/-- A protocol's vocabulary: observable terms and actions (via
`GActionSignature`) plus state-fact symbols.

The symbol types are typically small enums defined by the protocol author.
`persistent` classifies state facts as Tamarin's `!`-facts (checked, not
consumed, by premises); built-in facts have fixed persistence (`KD`/`KU`
persistent, `In`/`Out`/`Fr` linear). -/
structure GProtocolSignature extends GActionSignature, GFactSignature

instance : Coe GProtocolSignature GActionSignature :=
  ⟨GProtocolSignature.toGActionSignature⟩

instance : Coe GProtocolSignature GFactSignature :=
  ⟨GProtocolSignature.toGFactSignature⟩

instance (Sig : GProtocolSignature) : DecidableEq Sig.FactSym := Sig.deqFact
instance (Sig : GActionSignature) : DecidableEq Sig.ActionSym := Sig.deqAction

/-- The action signature's term type. -/
abbrev GActionSignature.GTerm (Sig : GActionSignature) : Type :=
  Tamalean.Core.GTerm Sig.toGTermSignature

/-- The protocol's term type. -/
abbrev GProtocolSignature.GTerm (Sig : GProtocolSignature) : Type :=
  Sig.toGActionSignature.GTerm

-- ============================================================================
-- Facts
-- ============================================================================

/-- A fact over a protocol signature: framework built-ins plus the protocol's
state facts. -/
inductive GFact (Sig : GProtocolSignature) where
  | In : Sig.GTerm → GFact Sig
  | Out : Sig.GTerm → GFact Sig
  | Fr : Sig.GTerm → GFact Sig
  | KD : Sig.GTerm → GFact Sig
  | KU : Sig.GTerm → GFact Sig
  /-- The knowledge of the textbook attacker (`Tamalean/Core/Textbook/`), the `K` of the message
  deduction rules `MD` of Tamarin's publications (Tamarin's implementation has no such fact): one
  persistent fact for everything the attacker knows.  The split attacker of the lower layers
  never has it: its knowledge is `KD` and `KU`, no rule of its registries concludes `K`
  (`GRuleRegistry.noKB`), and so no state of their traces holds one
  (`GRuleRegistry.noK_of_reachable`). -/
  | K : Sig.GTerm → GFact Sig
  | ProtoFact : (s : Sig.FactSym) → (args : List Sig.GTerm) → GFact Sig
  deriving DecidableEq

namespace GFact

variable {Sig : GProtocolSignature}

/-- Persistent facts (Tamarin's `!` prefix) are only checked (not consumed) in
premises and have multiplicity at most 1 in the state. -/
def isPersistent : GFact Sig → Bool
  | .KD _ => true
  | .KU _ => true
  | .K _ => true
  | .ProtoFact s _ => Sig.persistent s
  | _ => false

@[simp] theorem KD_isPersistent (t : Sig.GTerm) : (KD t).isPersistent = true := rfl
@[simp] theorem KU_isPersistent (t : Sig.GTerm) : (KU t).isPersistent = true := rfl
@[simp] theorem K_isPersistent (t : Sig.GTerm) : (K t).isPersistent = true := rfl
@[simp] theorem In_isPersistent (t : Sig.GTerm) : (In t).isPersistent = false := rfl
@[simp] theorem Out_isPersistent (t : Sig.GTerm) : (Out t).isPersistent = false := rfl
@[simp] theorem Fr_isPersistent (t : Sig.GTerm) : (Fr t).isPersistent = false := rfl
@[simp] theorem ProtoFact_isPersistent (s : Sig.FactSym) (args : List Sig.GTerm) :
    (ProtoFact s args).isPersistent = Sig.persistent s := rfl

/-- Whether a fact is the textbook attacker's knowledge `K`. -/
def isK : GFact Sig → Bool
  | .K _ => true
  | _ => false

/-- Fact symbols applied to the declared number of arguments, with all argument
terms themselves well-formed. -/
def wellFormed : GFact Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.wellFormed
  | .ProtoFact s args =>
    args.length == Sig.factArity s && args.all GTerm.wellFormed

def toString : GFact Sig → String
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .K t => s!"K({t})"
  | .ProtoFact s args =>
    s!"{Sig.factName s}({joinSep ", " (args.map GTerm.toString)})"

instance : ToString (GFact Sig) := ⟨toString⟩

end GFact

-- ============================================================================
-- Action facts
-- ============================================================================

/-- An action fact (trace label) over an action signature: framework built-ins
plus the protocol's action facts. -/
inductive GAction (Sig : GActionSignature) where
  /-- The built-in freshness action, logged by the attacker's `fr` rule alone
  (`AttackerRules.fr`).  Distinct from every protocol action, a model's own `Fresh`
  included. -/
  | Fresh : Sig.GTerm → GAction Sig
  | K : Sig.GTerm → GAction Sig
  | KU : Sig.GTerm → GAction Sig
  | ProtoAction : (a : Sig.ActionSym) → (args : List Sig.GTerm) → GAction Sig
  deriving DecidableEq

namespace GAction

variable {Sig : GActionSignature}

/-- Action symbols applied to the declared number of arguments, with all
argument terms themselves well-formed. -/
def wellFormed : GAction Sig → Bool
  | .Fresh t | .K t | .KU t => t.wellFormed
  | .ProtoAction a args =>
    args.length == Sig.actionArity a && args.all GTerm.wellFormed

/-- Printed as the property DSL writes an action, except the built-in `Fresh`: it prints as
`FreshBuiltin(t)`, since `Fresh(t)` in a lemma or a `.spthy` file is a protocol action. -/
def toString : GAction Sig → String
  | .Fresh t => s!"FreshBuiltin({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .ProtoAction a args =>
    s!"{Sig.actionName a}({joinSep ", " (args.map GTerm.toString)})"

instance : ToString (GAction Sig) := ⟨toString⟩

end GAction

end Tamalean.Core
