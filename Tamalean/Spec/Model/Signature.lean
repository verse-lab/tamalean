module

public import Tamalean.Spec.Model.Term

/-!
# Protocol signatures, facts and actions

The vocabularies of a protocol (`GActionSignature`, `GFactSignature`, `GProtocolSignature`), a
model's fact and action symbols (`FASig`), its facts (`GFact`) with their persistence, and its
actions (`GAction`).
-/

@[expose] public section

namespace Tamalean.Spec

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

/-- A model's fact and action symbols, with their arities, names and the facts' persistence. -/
structure FASig where
  FactSym : Type
  factArity : FactSym → Nat
  persistent : FactSym → Bool
  factName : FactSym → String
  [deqFact : DecidableEq FactSym]
  ActionSym : Type
  actionArity : ActionSym → Nat
  actionName : ActionSym → String
  [deqAction : DecidableEq ActionSym]

/-- No fact and no action symbol: a theory's attacker rules use the built-in facts only. -/
def FASig.none : FASig where
  FactSym := Empty
  factArity e := nomatch e
  persistent e := nomatch e
  factName e := nomatch e
  ActionSym := Empty
  actionArity e := nomatch e
  actionName e := nomatch e

/-- The terms over a signature, `Sig.GTerm`: dot notation finds it for a term, an action and a
protocol signature alike. -/
abbrev GTermSignature.GTerm (TSig : GTermSignature) : Type :=
  Tamalean.Spec.GTerm TSig

/-- A fact over a protocol signature, with variables of type `V`.  By default there are no
variables (`GFact Sig`); facts occurring in rules have variables (`GFactPattern`). -/
inductive GFact (Sig : GProtocolSignature) : (V : Type := Empty) → Type where
  | In {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig V
  | Out {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig V
  | Fr {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig V
  | KD {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig V
  | KU {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig V
  /-- The knowledge of the textbook attacker. (We do not distinguish between `KD` and `KU` facts.) -/
  | K {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig V
  | ProtoFact {V : Type} : (s : Sig.FactSym) → (args : List (GTerm Sig.toGTermSignature V)) →
      GFact Sig V

/-- Persistent facts (Tamarin's `!` prefix). -/
def GFact.isPersistent {Sig : GProtocolSignature} {V : Type} : GFact Sig V → Bool
  | .KD _ => true
  | .KU _ => true
  | .K _ => true
  | .ProtoFact s _ => Sig.persistent s
  | _ => false

/-- An action fact over an action signature, with variables of type `V`.  By default there are no
variables (`GAction Sig`); actions occurring in rules have variables (`GActionPattern`). -/
inductive GAction (Sig : GActionSignature) : (V : Type := Empty) → Type where
  | Fresh {V : Type} : GTerm Sig.toGTermSignature V → GAction Sig V
  | K {V : Type} : GTerm Sig.toGTermSignature V → GAction Sig V
  | KU {V : Type} : GTerm Sig.toGTermSignature V → GAction Sig V
  | ProtoAction {V : Type} :
      (a : Sig.ActionSym) → (args : List (GTerm Sig.toGTermSignature V)) → GAction Sig V

end Tamalean.Spec
