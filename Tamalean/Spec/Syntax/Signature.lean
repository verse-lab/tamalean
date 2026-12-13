module

public import Tamalean.Spec.Syntax.Term

/-!
# Protocol signatures, facts and actions

The vocabularies of a protocol (`GActionSignature`, `GFactSignature`, `GProtocolSignature`), its
facts (`GFact`) with their persistence, and its actions (`GAction`).  Moved from
`Engine/Syntax/Signature.lean`, which keeps the rest.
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

end GFact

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

end Tamalean.Core
