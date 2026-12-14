module

public import Tamalean.Spec.Syntax.Term
public import Tamalean.Spec.Syntax.Proofs.Term

/-!
# Protocol signatures, facts and actions

The vocabularies of a protocol (`GActionSignature`, `GFactSignature`, `GProtocolSignature`), its
facts (`GFact`) with their persistence, and its actions (`GAction`), whose arguments are terms
with variables, by default none.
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

/-- The terms over a signature, `Sig.GTerm`: dot notation finds it for a term, an action and a
protocol signature alike. -/
abbrev GTermSignature.GTerm (TSig : GTermSignature) : Type :=
  Tamalean.Core.GTerm TSig

/-- **The knowledge a layer has**: the kinds of its knowledge facts (`Fact`) and of its knowledge
actions (`Action`).  Facts, actions, rules, states, traces and formulas take one, and each layer
fixes its own:

* `Knowledge.textbook`, the attacker of Tamarin's publications: one kind of each, the fact `K(t)`
  and the action `K(t)` (`GFact.K`, `GAction.K`);
* `Knowledge.protocol`, protocol rules: no kind of either, so a protocol rule cannot name
  knowledge at all;
* the engine's split attacker, in `Engine/Syntax/Signature.lean`: two kinds of fact (`KU(t)`,
  `KD(t)`) and two kinds of action (`K(t)`, `KU(t)`), as in Tamarin's implementation. -/
structure Knowledge where
  /-- the kinds of knowledge fact -/
  Fact : Type
  /-- the kinds of knowledge action -/
  Action : Type
  [deqFact : DecidableEq Fact]
  [deqAction : DecidableEq Action]

instance (Kn : Knowledge) : DecidableEq Kn.Fact := Kn.deqFact
instance (Kn : Knowledge) : DecidableEq Kn.Action := Kn.deqAction

/-- **The textbook attacker's knowledge**: one knowledge fact, `K(t)`, and one knowledge action,
`K(t)`, which its send rule logs. -/
@[reducible] def Knowledge.textbook : Knowledge := ⟨Unit, Unit⟩

/-- **The knowledge of protocol rules**: none.  A protocol rule cannot name a knowledge fact or a
knowledge action. -/
@[reducible] def Knowledge.protocol : Knowledge := ⟨Empty, Empty⟩

/-- A fact over a protocol signature, with the knowledge `Kn` and variables of type `V`: framework
built-ins plus the protocol's state facts.  By default there are no variables (`GFact Sig Kn`); a
fact of a rule is a pattern (`GFactPattern`). -/
inductive GFact (Sig : GProtocolSignature) (Kn : Knowledge) : (V : Type := Empty) → Type where
  | In {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig Kn V
  | Out {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig Kn V
  | Fr {V : Type} : GTerm Sig.toGTermSignature V → GFact Sig Kn V
  /-- A knowledge fact of kind `k`: on the textbook layer `K(t)` (`GFact.K`). -/
  | Know {V : Type} : (k : Kn.Fact) → GTerm Sig.toGTermSignature V → GFact Sig Kn V
  | ProtoFact {V : Type} : (s : Sig.FactSym) → (args : List (GTerm Sig.toGTermSignature V)) →
      GFact Sig Kn V
  deriving DecidableEq

/-- **The textbook attacker's knowledge fact** `K(t)`, persistent. -/
@[match_pattern] abbrev GFact.K {Sig : GProtocolSignature} {V : Type}
    (t : GTerm Sig.toGTermSignature V) : GFact Sig .textbook V :=
  .Know () t

namespace GFact

variable {Sig : GProtocolSignature} {Kn : Knowledge} {V : Type}

/-- Persistent facts (Tamarin's `!` prefix): knowledge, and the protocol's persistent facts. -/
def isPersistent : GFact Sig Kn V → Bool
  | .Know _ _ => true
  | .ProtoFact s _ => Sig.persistent s
  | _ => false

end GFact

/-- An action fact over an action signature, with the knowledge `Kn` and variables of type `V`:
framework built-ins plus the protocol's action facts.  By default there are no variables
(`GAction Sig Kn`); an action of a rule or a formula is a pattern (`GActionPattern`). -/
inductive GAction (Sig : GActionSignature) (Kn : Knowledge) : (V : Type := Empty) → Type where
  | Fresh {V : Type} : GTerm Sig.toGTermSignature V → GAction Sig Kn V
  /-- A knowledge action of kind `k`: on the textbook layer `K(t)` (`GAction.K`). -/
  | Know {V : Type} : (k : Kn.Action) → GTerm Sig.toGTermSignature V → GAction Sig Kn V
  | ProtoAction {V : Type} : (a : Sig.ActionSym) → (args : List (GTerm Sig.toGTermSignature V)) →
      GAction Sig Kn V
  deriving DecidableEq

/-- The layers whose attacker sends, and logs the action `K(t)` when it does: the kind of that
action.  The textbook attacker and the split attacker. -/
class Knowledge.Sends (Kn : Knowledge) where
  /-- the kind of the action `K(t)` -/
  sent : Kn.Action

instance : Knowledge.Sends .textbook := ⟨()⟩

/-- **The action `K(t)`**: the attacker sent `t`.  On the textbook layer it is the one knowledge
action. -/
@[match_pattern] abbrev GAction.K {Sig : GActionSignature} {Kn : Knowledge} [Knowledge.Sends Kn]
    {V : Type} (t : GTerm Sig.toGTermSignature V) : GAction Sig Kn V :=
  .Know Knowledge.Sends.sent t

end Tamalean.Core
