module

public import Tamalean.Spec.Syntax.Term

/-!
# Protocol signatures, facts and actions

The vocabularies of a protocol (`GActionSignature`, `GFactSignature`, `GProtocolSignature`), its
facts (`GFact`) with their persistence, and its actions (`GAction`).
-/

@[expose] public section

namespace Tamalean.Core

/-- Vocabulary for actions, which is the sole dependency of a protocol's
observable trace. -/
structure GActionSignature extends GTermSignature where
  -- protocol-specific actions
  ActionSym : Type
  actionArity : ActionSym → Nat
  actionName : ActionSym → String
  [deqAction : DecidableEq ActionSym]

structure GFactSignature extends GTermSignature where
  -- protocol-specific facts
  FactSym : Type
  factArity : FactSym → Nat
  persistent : FactSym → Bool
  factName : FactSym → String
  [deqFact : DecidableEq FactSym]

/-- A protocol's vocabulary: terms (`GTermSignature`),
actions (`GActionSignature`), and facts (`GFactSignature`).

`GActionSignature` comes first, so Lean stores it as one field, with the term signature inside it:
`Sig.toGActionSignature` and `Sig.toGTermSignature` are projections.  A parent that shares fields
with an earlier one is stored field by field, and its `to…` is a function that builds it anew
(`Sig.toGFactSignature`).  With `GTermSignature` first, `Sig.toGActionSignature` would be such a
function too, and the kernel would unfold it wherever it checks a protocol's actions. -/
structure GProtocolSignature extends GActionSignature, GTermSignature, GFactSignature

/-- A protocol signature where an action signature is expected, as in `GAction Sig` and
`GActionPattern Sig`: Lean inserts `Sig.toGActionSignature`. -/
instance : Coe GProtocolSignature GActionSignature :=
  ⟨GProtocolSignature.toGActionSignature⟩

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
  /-- The knowledge of the textbook attacker. (We do not distinguish between `KD` and `KU` facts.) -/
  | K : Sig.GTerm → GFact Sig
  | ProtoFact : (s : Sig.FactSym) → (args : List Sig.GTerm) → GFact Sig
  deriving DecidableEq

namespace GFact

variable {Sig : GProtocolSignature}

/-- Persistent facts (Tamarin's `!` prefix). -/
def isPersistent : GFact Sig → Bool
  | .KD _ => true
  | .KU _ => true
  | .K _ => true
  | .ProtoFact s _ => Sig.persistent s
  | _ => false

end GFact

/-- An action fact over an action signature: framework built-ins
plus the protocol's action facts. -/
inductive GAction (Sig : GActionSignature) where
  | Fresh : Sig.GTerm → GAction Sig
  | K : Sig.GTerm → GAction Sig
  | KU : Sig.GTerm → GAction Sig
  | ProtoAction : (a : Sig.ActionSym) → (args : List Sig.GTerm) → GAction Sig
  deriving DecidableEq

end Tamalean.Core
