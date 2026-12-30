module

public import Tamalean.Engine.Syntax.Term
public import Tamalean.Spec.Model.Signature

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
  so this is a deliberate difference from Tamarin (`TextbookAttacker.fr`).  It is
  a constructor of its own, so a model's own action named `Fresh` (a `proto`
  action, like `minimal.spthy`'s) is never confused with it;
* everything protocol-specific is a `proto` fact/action: a declared symbol
  applied to a list of terms.

Arities are a well-formedness check (`GFact.wellFormed`), not enforced by the
types: facts with the wrong number of arguments simply never arise from
well-formed schemas and never match anything.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

/-- Two fact symbols compared, borrowing the signature and the symbols (`symDecEq`). -/
def factDecEq (Sig : @& GProtocolSignature) (a b : @& Sig.FactSym) : Decidable (a = b) :=
  Sig.deqFact a b

/-- Two action symbols compared, borrowing the signature and the symbols (`symDecEq`). -/
def actionDecEq (Sig : @& GActionSignature) (a b : @& Sig.ActionSym) : Decidable (a = b) :=
  Sig.deqAction a b

@[csimp] theorem instDecidableEqFactSym_eq_factDecEq :
    @instDecidableEqFactSym = @factDecEq := rfl

@[csimp] theorem instDecidableEqActionSym_eq_actionDecEq :
    @instDecidableEqActionSym = @actionDecEq := rfl

-- The specification does not decide the equality of facts and actions; the engine does.
deriving instance DecidableEq for GFact
deriving instance DecidableEq for GAction

/-- Two facts compared, borrowing them. -/
def GFact.beqB {Sig : GProtocolSignature} {V : Type} [DecidableEq V] :
    (a b : @& GFact Sig V) → Bool
  | .In t, .In u | .Out t, .Out u | .Fr t, .Fr u | .KD t, .KD u | .KU t, .KU u | .K t, .K u =>
      termBeqB t u
  | .ProtoFact s as, .ProtoFact s' bs => decide (s = s') && termsBeqB as bs
  | _, _ => false

theorem GFact.beqB_iff {Sig : GProtocolSignature} {V : Type} [DecidableEq V] (a b : GFact Sig V) :
    GFact.beqB a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [GFact.beqB, termBeqB_iff, termsBeqB_iff]

def GFact.decEqB {Sig : GProtocolSignature} {V : Type} [DecidableEq V] (a b : @& GFact Sig V) :
    Decidable (a = b) :=
  decidable_of_iff _ (GFact.beqB_iff a b)

@[csimp] theorem instDecidableEqGFact_eq_decEqB : @instDecidableEqGFact = @GFact.decEqB := by
  funext Sig V _ a b; exact Subsingleton.elim _ _

/-- Two actions compared, borrowing them. -/
def GAction.beqB {Sig : GActionSignature} {V : Type} [DecidableEq V] :
    (a b : @& GAction Sig V) → Bool
  | .Fresh t, .Fresh u | .K t, .K u | .KU t, .KU u => termBeqB t u
  | .ProtoAction s as, .ProtoAction s' bs => decide (s = s') && termsBeqB as bs
  | _, _ => false

theorem GAction.beqB_iff {Sig : GActionSignature} {V : Type} [DecidableEq V]
    (a b : GAction Sig V) : GAction.beqB a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [GAction.beqB, termBeqB_iff, termsBeqB_iff]

def GAction.decEqB {Sig : GActionSignature} {V : Type} [DecidableEq V]
    (a b : @& GAction Sig V) : Decidable (a = b) :=
  decidable_of_iff _ (GAction.beqB_iff a b)

@[csimp] theorem instDecidableEqGAction_eq_decEqB : @instDecidableEqGAction = @GAction.decEqB := by
  funext Sig V _ a b; exact Subsingleton.elim _ _

-- ============================================================================
-- Facts
-- ============================================================================

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine

namespace GFact

variable {Sig : GProtocolSignature} {V W : Type}

@[simp] theorem KD_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (KD (Sig := Sig) t).isPersistent = true := rfl
@[simp] theorem KU_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (KU (Sig := Sig) t).isPersistent = true := rfl
@[simp] theorem K_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (K (Sig := Sig) t).isPersistent = true := rfl
@[simp] theorem In_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (In (Sig := Sig) t).isPersistent = false := rfl
@[simp] theorem Out_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (Out (Sig := Sig) t).isPersistent = false := rfl
@[simp] theorem Fr_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (Fr (Sig := Sig) t).isPersistent = false := rfl
@[simp] theorem ProtoFact_isPersistent (s : Sig.FactSym)
    (args : List (GTerm Sig.toGTermSignature V)) :
    (ProtoFact s args).isPersistent = Sig.persistent s := rfl

/-- Whether a fact is the textbook attacker's knowledge `K`. -/
def isK : GFact Sig V → Bool
  | .K _ => true
  | _ => false

/-- A function applied to every term of a fact: a normalizer, a renaming, an evaluation
(`GFact.eval_eq_mapTerms`). -/
def mapTerms (g : GTerm Sig.toGTermSignature V → GTerm Sig.toGTermSignature W) :
    GFact Sig V → GFact Sig W
  | .In t => .In (g t)
  | .Out t => .Out (g t)
  | .Fr t => .Fr (g t)
  | .KD t => .KD (g t)
  | .KU t => .KU (g t)
  | .K t => .K (g t)
  | .ProtoFact s args => .ProtoFact s (args.map g)

def toString [ToString V] : GFact Sig V → String
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .K t => s!"K({t})"
  | .ProtoFact s args =>
    s!"{Sig.factName s}({joinSep ", " (args.map GTerm.toString)})"

instance [ToString V] : ToString (GFact Sig V) := ⟨toString⟩

end GFact

-- ============================================================================
-- Action facts
-- ============================================================================

namespace GAction

variable {Sig : GActionSignature} {V W : Type}

/-- A function applied to every term of an action (`GFact.mapTerms`). -/
def mapTerms (g : GTerm Sig.toGTermSignature V → GTerm Sig.toGTermSignature W) :
    GAction Sig V → GAction Sig W
  | .Fresh t => .Fresh (g t)
  | .K t => .K (g t)
  | .KU t => .KU (g t)
  | .ProtoAction a args => .ProtoAction a (args.map g)

/-- Printed as the property DSL writes an action, except the built-in `Fresh`: it prints as
`FreshBuiltin(t)`, since `Fresh(t)` in a lemma or a `.spthy` file is a protocol action. -/
def toString [ToString V] : GAction Sig V → String
  | .Fresh t => s!"FreshBuiltin({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .ProtoAction a args =>
    s!"{Sig.actionName a}({joinSep ", " (args.map GTerm.toString)})"

instance [ToString V] : ToString (GAction Sig V) := ⟨toString⟩

end GAction

end Tamalean.Spec
