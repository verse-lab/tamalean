module

public import Tamalean.Spec.Model.Theory

/-!
# A theory's kind, for the split attacker

The split attacker reads a theory by the shape of its equations and rules, never by its name.  A
theory whose equations all have the shape `f(args) = x`, with `x` a variable, or `f(args) = c`,
with `c` a nullary symbol, is a *layer* (`inDestructorLayer`): its equations lie on top of the
others.  Every other theory is a *base* theory.  Its symbols get the theory deconstructions
(`deconstructed`), except its union symbols: those its attacker rules take apart, read off the
rules' shape `[K(f(x, y))] --> [K(x)]` (`takeApartSymbol?`).  The split attacker
(`Tamalean/Metatheory/SplitAttacker/Model.lean`) and the frontend read these.
-/

@[expose] public section

namespace Tamalean.Engine.SplitAttacker

open Tamalean.Spec

/-- **A ground equation**, `f(args) = c` with `c` a nullary symbol: it gives no destruction
rule. -/
def isGround {TSig : GTermSignature} : GTermPattern TSig × GTermPattern TSig → Bool
  | (.func _ _, .func _ []) => true
  | _ => false

/-- The shape of a destructor equation, `f(args) = x` with `x` a variable. -/
def isDestructorShape {TSig : GTermSignature} : GTermPattern TSig × GTermPattern TSig → Bool
  | (.func _ _, .metaVar _) => true
  | _ => false

/-- **A layer**: a theory whose equations all have the shape of a destructor equation or of a
ground one. -/
def inDestructorLayer (T : Theory) : Bool :=
  T.equations.all fun e => isDestructorShape e || isGround e

/-- **The union a rule takes apart**: `f`, when the rule is `[K(f(x, y))] --> [K(x)]`, with `x` and
`y` distinct variables and no side condition (Tamarin's `d_union`, over `K`). -/
def takeApartSymbol? {Sig : GProtocolSignature} (lr : GLawfulProtocolRule Sig) :
    Option Sig.FunSym :=
  match lr.rule.premises, lr.rule.actions, lr.rule.conclusions with
  | [.K (.func f [.metaVar x, .metaVar y])], [], [.K (.metaVar z)] =>
      if z = x ∧ x ≠ y ∧ lr.rule.sideConditions.isEmpty then some f else none
  | _, _, _ => none

/-- The union symbols of a theory: those its attacker rules take apart. -/
def unionSymbolsOf (T : Theory) : List (Decl.tsig T.decls).FunSym :=
  T.attackerRules.filterMap takeApartSymbol?

/-- The symbols of a theory that get the theory deconstructions (`d_exp`, `d_xor`), in its order
(plans name rules by position): none for a layer, else its symbols but its union symbols. -/
def deconstructed (T : Theory) : List (Decl.tsig T.decls).FunSym :=
  if inDestructorLayer T then [] else (Decl.tsig T.decls).funSymbols.removeAll (unionSymbolsOf T)

end Tamalean.Engine.SplitAttacker
