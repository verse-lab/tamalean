module

public import Tamalean.Engine.Syntax.Term
public import Tamalean.Spec.Syntax.Signature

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

open Tamalean.Spec.Syntax

namespace Tamalean.Core

-- The specification does not decide the equality of facts and actions; the engine does.
deriving instance DecidableEq for GFact
deriving instance DecidableEq for GAction

-- ============================================================================
-- Facts
-- ============================================================================

end Tamalean.Core

namespace Tamalean.Spec.Syntax

open Tamalean.Core

namespace GFact

variable {Sig : GProtocolSignature}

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

end Tamalean.Spec.Syntax
