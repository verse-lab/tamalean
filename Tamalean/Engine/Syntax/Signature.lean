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

* built-in facts `In`, `Out`, `Fr` and knowledge, and built-in actions `Fresh` and
  knowledge, are structural constructors; the kinds of knowledge are the layer's
  (`Knowledge`): on the split attacker's layer below (`Knowledge.split`) the facts `KU`, `KD`
  and the actions `K`, `KU` — the built-in rules and the framework's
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

-- ============================================================================
-- The split attacker's knowledge
-- ============================================================================

/-- The two kinds of the split attacker's knowledge fact: built up (`up`, `KU(t)`) and taken
apart (`down`, `KD(t)`).  Tamarin's `DirTag`, `UpK | DnK`. -/
inductive Knowledge.Dir where
  | up
  | down
  deriving DecidableEq, Repr

/-- The two kinds of the split attacker's knowledge action: the attacker sent a message
(`sent`, `K(t)`, logged by `isend`) and built one up (`up`, `KU(t)`, logged by the rules that
conclude `KU`). -/
inductive Knowledge.SplitAction where
  | sent
  | up
  deriving DecidableEq, Repr

/-- **The split attacker's knowledge**, as in Tamarin's implementation: facts `KU(t)` and `KD(t)`,
actions `K(t)` and `KU(t)`. -/
@[reducible] def Knowledge.split : Knowledge := ⟨Knowledge.Dir, Knowledge.SplitAction⟩

instance : Knowledge.Sends .split := ⟨Knowledge.SplitAction.sent⟩

/-- The split attacker's knowledge fact `KU(t)`: built-up knowledge. -/
@[match_pattern] abbrev GFact.KU {Sig : GProtocolSignature} {V : Type}
    (t : GTerm Sig.toGTermSignature V) : GFact Sig .split V :=
  .Know Knowledge.Dir.up t

/-- The split attacker's knowledge fact `KD(t)`: taken-apart knowledge. -/
@[match_pattern] abbrev GFact.KD {Sig : GProtocolSignature} {V : Type}
    (t : GTerm Sig.toGTermSignature V) : GFact Sig .split V :=
  .Know Knowledge.Dir.down t

/-- The split attacker's action `KU(t)`: it built `t` up. -/
@[match_pattern] abbrev GAction.KU {Sig : GActionSignature} {V : Type}
    (t : GTerm Sig.toGTermSignature V) : GAction Sig .split V :=
  .Know Knowledge.SplitAction.up t

-- ============================================================================
-- Facts
-- ============================================================================

namespace GFact

variable {Sig : GProtocolSignature} {Kn : Knowledge} {V W : Type}

@[simp] theorem Know_isPersistent (k : Kn.Fact) (t : GTerm Sig.toGTermSignature V) :
    (Know (Sig := Sig) k t).isPersistent = true := rfl
@[simp] theorem In_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (In (Sig := Sig) (Kn := Kn) t).isPersistent = false := rfl
@[simp] theorem Out_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (Out (Sig := Sig) (Kn := Kn) t).isPersistent = false := rfl
@[simp] theorem Fr_isPersistent (t : GTerm Sig.toGTermSignature V) :
    (Fr (Sig := Sig) (Kn := Kn) t).isPersistent = false := rfl
@[simp] theorem ProtoFact_isPersistent (s : Sig.FactSym)
    (args : List (GTerm Sig.toGTermSignature V)) :
    (ProtoFact (Kn := Kn) s args).isPersistent = Sig.persistent s := rfl

/-- A function applied to every term of a fact: a normalizer, a renaming, an evaluation
(`GFact.eval_eq_mapTerms`). -/
def mapTerms (g : GTerm Sig.toGTermSignature V → GTerm Sig.toGTermSignature W) :
    GFact Sig Kn V → GFact Sig Kn W
  | .In t => .In (g t)
  | .Out t => .Out (g t)
  | .Fr t => .Fr (g t)
  | .Know k t => .Know k (g t)
  | .ProtoFact s args => .ProtoFact s (args.map g)

/-- The name of a kind of knowledge fact, as printed: `K` on the textbook layer, `KU` and `KD`
on the split layer. -/
class _root_.Tamalean.Core.Knowledge.Names (Kn : Knowledge) where
  factName : Kn.Fact → String
  actionName : Kn.Action → String

instance : Knowledge.Names .textbook := ⟨fun _ => "K", fun _ => "K"⟩
instance : Knowledge.Names .protocol := ⟨nofun, nofun⟩
instance : Knowledge.Names .split :=
  ⟨fun | .up => "KU" | .down => "KD", fun | .sent => "K" | .up => "KU"⟩

def toString [ToString V] [Knowledge.Names Kn] : GFact Sig Kn V → String
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .Know k t => s!"{Knowledge.Names.factName k}({t})"
  | .ProtoFact s args =>
    s!"{Sig.factName s}({joinSep ", " (args.map GTerm.toString)})"

instance [ToString V] [Knowledge.Names Kn] : ToString (GFact Sig Kn V) := ⟨toString⟩

end GFact

-- ============================================================================
-- Action facts
-- ============================================================================

namespace GAction

variable {Sig : GActionSignature} {Kn : Knowledge} {V W : Type}

/-- A function applied to every term of an action (`GFact.mapTerms`). -/
def mapTerms (g : GTerm Sig.toGTermSignature V → GTerm Sig.toGTermSignature W) :
    GAction Sig Kn V → GAction Sig Kn W
  | .Fresh t => .Fresh (g t)
  | .Know k t => .Know k (g t)
  | .ProtoAction a args => .ProtoAction a (args.map g)

/-- Printed as the property DSL writes an action, except the built-in `Fresh`: it prints as
`FreshBuiltin(t)`, since `Fresh(t)` in a lemma or a `.spthy` file is a protocol action. -/
def toString [ToString V] [Knowledge.Names Kn] : GAction Sig Kn V → String
  | .Fresh t => s!"FreshBuiltin({t})"
  | .Know k t => s!"{Knowledge.Names.actionName k}({t})"
  | .ProtoAction a args =>
    s!"{Sig.actionName a}({joinSep ", " (args.map GTerm.toString)})"

instance [ToString V] [Knowledge.Names Kn] : ToString (GAction Sig Kn V) := ⟨toString⟩

end GAction

end Tamalean.Core
