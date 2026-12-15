module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Builtin
public import Tamalean.Spec.Model.Proofs.Attacker

/-!
# Attacker rules

The rules of the textbook attacker over one knowledge fact `K`:
receive every sent message (`recv`), send every known message (`send`), know every public
name (`pub`) and every fresh name drawn (`fresh`), and apply any function symbol to known
messages (`apply`).  Each builtin of the model brings its own attacker rules
(`Model.Builtin.attackerRules`, from its theory's `BuiltinTheory`): the multiset builtin the rule
that takes a union apart (`Theories.Multiset.takeApart`), every other builtin none.  The textbook
attacker's rules (`TextbookAttacker.rules`) are all of them, at the model's builtins.

The rule that draws fresh names (`TextbookAttacker.fr`) produces `Fr` facts, which either a
protocol rule or the attacker's rule `fresh` consumes.  Honest participants and the attacker thus
share the generation of fresh names; we count the rule among the attacker's rules
(`TextbookAttacker.rules`).
-/

@[expose] public section

namespace Tamalean.Spec

namespace TextbookAttacker

open GTermPattern (x y x_id y_id)

/-- `[] --[Fresh(~x)]-> [Fr(~x)]` — freshness generation.  The `isFresh` side condition is
the sort of Tamarin's `~x`.

Using `Fresh(~x)` as the action label deviates from Tamarin, which specifies no action label.
Since applying this rule corresponds to an IO operation, Arquint et al. (S&P 2023) add an action
label (like Tamalean) so that implementations can refine a protocol model.

This difference is safe.  Every step keeps its position and only this rule's label, empty in
Tamarin, gains an action, so every formula that does not mention the built-in action has the
truth value it has in Tamarin.  A formula that mentions it says when a name was
generated, which no action of Tamarin's traces records.  That time is not canonical, since a
step with no premises can be scheduled anywhere before its consumer; only "generated no
later than consumed" is robust. -/
def fr (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "fr"
      params := [x_id]
      premises := []
      actions := [.Fresh x]
      conclusions := [.Fr x]
      sideConditions := [.isFresh x] }
  role := .attacker

/-- `[Out(x)] --> [K(x)]`: the attacker receives every sent message. -/
def recv (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "recv"
      params := [x_id]
      premises := [.Out x]
      actions := []
      conclusions := [.K x] }
  role := .attacker

/-- `[K(x)] --[K(x)]-> [In(x)]`: the attacker sends every message he knows, and the action `K`
records it. -/
def send (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "isend"
      params := [x_id]
      premises := [.K x]
      actions := [.K x]
      conclusions := [.In x] }
  role := .attacker

/-- `[] --> [K($x)]`: the attacker knows every public name. -/
def pub (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "pub"
      params := [x_id]
      premises := []
      actions := []
      conclusions := [.K x]
      sideConditions := [.isConst x] }
  role := .attacker

/-- `[Fr(~x)] --> [K(~x)]`: the attacker knows every fresh name he draws. -/
def fresh (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "fresh"
      params := [x_id]
      premises := [.Fr x]
      actions := []
      conclusions := [.K x] }
  role := .attacker

/-- The argument patterns of an application of `f`: the variables `?0, …, ?(n-1)`. -/
def argPatterns (Sig : GProtocolSignature) (f : Sig.FunSym) : List Sig.GTermPattern :=
  (List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩

/-- **The rule that applies the function symbol `f`**:
`[K(x₁), …, K(xₙ)] --> [K(f(x₁, …, xₙ))]`. -/
def applyRule (Sig : GProtocolSignature) (f : Sig.FunSym) : GProtocolRule Sig :=
  { name := s!"apply_{Sig.funName f}"
    params := (List.range (Sig.funArity f)).map (⟨·⟩)
    premises := (argPatterns Sig f).map .K
    actions := []
    conclusions := [.K (.func f (argPatterns Sig f))]
    sideConditions := [] }

/-- The rule that applies `f`, as a rule of the attacker. -/
def apply (Sig : GProtocolSignature) (f : Sig.FunSym) : GLawfulProtocolRule Sig :=
  { rule := applyRule Sig f, role := .attacker, valid := applyRule_valid Sig f }

/-- All textbook attacker's rules incl. applying each function symbol and the attacker rules of
each of the model's builtins (`Model.Builtin.attackerRules`). -/
def rules (Sig : GProtocolSignature) (builtins : List (Model.Builtin Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  [fr Sig, recv Sig, send Sig, pub Sig, fresh Sig] ++ Sig.funSymbols.map (apply Sig) ++
    builtins.flatMap Model.Builtin.attackerRules

end TextbookAttacker

end Tamalean.Spec
