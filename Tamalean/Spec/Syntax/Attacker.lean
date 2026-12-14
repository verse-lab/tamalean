module

public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Theories.AC
public import Tamalean.Spec.Syntax.Proofs.Attacker

/-!
# The attacker's rules

The variables `?0` and `?1` of the attacker's rules (`AttackerRules.x`, `AttackerRules.y`) and the
rule that draws a fresh name (`AttackerRules.fr`), which the textbook attacker's rules use.

The rules of the attacker of Tamarin's publications (`TextbookAttacker.rules`), over one knowledge
fact `K`: receive every sent message (`recv`), send every known message (`send`), know every public
name (`pub`) and every fresh name drawn (`fresh`), apply any function symbol to known messages
(`apply`), and take a union of the model apart (`takeApart`).  With them, the rule that draws fresh
names (`AttackerRules.fr`).
-/

@[expose] public section

namespace Tamalean.Core

namespace AttackerRules

/-- The single shared parameter `?0` of the one-variable attacker rules. -/
abbrev x_id : TermMetaId := ⟨0⟩
abbrev x {Sig : GProtocolSignature} : Sig.GTermPattern := .metaVar x_id

/-- The second parameter `?1`, of the attacker rules with two variables. -/
abbrev y_id : TermMetaId := ⟨1⟩
abbrev y {Sig : GProtocolSignature} : Sig.GTermPattern := .metaVar y_id

/-- `[] --[Fresh(~x)]-> [Fr(~x)]` — freshness generation.  The `isFresh` side condition is
the sort of Tamarin's `~x`.

**A deliberate difference from Tamarin** (`LIMITATIONS.md`, §3.1).  Tamarin's Fresh rule logs
no action: `mkFreshRuleAC` in `lib/theory/src/Theory/Constraint/Solver/Reduction.hs` builds
its instances as `Rule (ProtoInfo (ProtoRuleACInstInfo FreshRule [] [])) [] [freshFact m] []
[m]`, with no premises, the one conclusion `Fr(m)` and no action.  This rule logs the built-in
action `Fresh(~x)` (`GActionPattern.Fresh`), because refinement proofs, which relate an
implementation's observable traces to the model, need the generation of a name on the trace.
The built-in action is its own constructor, never a protocol action: a model's own `Fresh`
(such as `minimal.spthy`'s, logged by `I_1_send`) is a `ProtoAction`, the property DSL and
the `.spthy` reader read `Fresh(…)` as that protocol action, and the built-in has no surface
spelling there.  No protocol rule can log it (`GProtocolRule.actionsProtocolOnly`).

The difference is safe.  Every step keeps its position and only this rule's label, empty in
Tamarin, gains an action, so every formula that does not mention the built-in action has the
truth value it has in Tamarin.  A formula that mentions it says when a name was
generated, which no action of Tamarin's traces records.  That time is not canonical, since a step with no premises can be
scheduled anywhere before its consumer; only "generated no later than consumed" is robust.

That a name is generated at most once is not part of the rule.  It is trace validity,
`GDetailedTrace.FreshUnique`, stated on this label: two steps logging the same `Fresh(t)` are
one step.  Tamarin states it on rule instances instead — constraint rule DG4
(`enforceNodeUniqueness` in `lib/theory/src/Theory/Constraint/Solver/Simplify.hs`) merges any
two Fresh-rule nodes with the same instance — and the two readings coincide on every registry
that passes `GRuleRegistry.frFromFreshB` (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`),
since there only this rule concludes `Fr` (Tamarin's well-formedness check 3) and only this
rule logs `Fresh`. -/
def fr (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "fr"
      params := [x_id]
      premises := []
      actions := [.Fresh x]
      conclusions := [.Fr x]
      sideConditions := [.isFresh x] }
  role := .attacker

end AttackerRules

namespace TextbookAttacker

/-- **The textbook attacker's knowledge fact, as a pattern**: `MD`'s `K(p)`. -/
def know (Sig : GProtocolSignature) (p : Sig.GTermPattern) : GFactPattern Sig := .K p

/-- The argument patterns of an application of `f`: the variables `?0, …, ?(n-1)`. -/
def argPatterns (Sig : GProtocolSignature) (f : Sig.FunSym) : List Sig.GTermPattern :=
  (List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩

/-- **The rule that applies the function symbol `f`**:
`[K(x₁), …, K(xₙ)] --> [K(f(x₁, …, xₙ))]`.  Silent, as in `MD`. -/
def applyRule (Sig : GProtocolSignature) (f : Sig.FunSym) : GProtocolRule Sig :=
  { name := s!"apply_{Sig.funName f}"
    params := (List.range (Sig.funArity f)).map (⟨·⟩)
    premises := (argPatterns Sig f).map (know Sig)
    actions := []
    conclusions := [know Sig (.func f (argPatterns Sig f))]
    sideConditions := [] }

open AttackerRules in
/-- `[Out(x)] --> [K(x)]`: the attacker receives every sent message. -/
def recv (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "recv"
      params := [x_id]
      premises := [.Out x]
      actions := []
      conclusions := [know Sig x] }
  role := .attacker

open AttackerRules in
/-- `[K(x)] --[K(x)]-> [In(x)]`: the attacker sends every message he knows, and the action `K`
records it, as in `MD`.  Tamarin's implementation logs the same action in its `isend`,
`[!KU(x)] --[K(x)]-> [In(x)]`. -/
def send (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "isend"
      params := [x_id]
      premises := [know Sig x]
      actions := [.K x]
      conclusions := [.In x] }
  role := .attacker

open AttackerRules in
/-- `[] --> [K($x)]`: the attacker knows every public name. -/
def pub (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "pub"
      params := [x_id]
      premises := []
      actions := []
      conclusions := [know Sig x]
      sideConditions := [.isConst x] }
  role := .attacker

open AttackerRules in
/-- `[Fr(~x)] --> [K(~x)]`: the attacker knows every fresh name he draws. -/
def fresh (Sig : GProtocolSignature) : GLawfulProtocolRule Sig where
  rule :=
    { name := "fresh"
      params := [x_id]
      premises := [.Fr x]
      actions := []
      conclusions := [know Sig x] }
  role := .attacker

/-- The rule that applies `f`, as a rule of the attacker. -/
def apply (Sig : GProtocolSignature) (f : Sig.FunSym) : GLawfulProtocolRule Sig :=
  { rule := applyRule Sig f, role := .attacker, valid := applyRule_valid Sig f }

open AttackerRules in
/-- **The rule that takes a union apart**, at the union `S.mun` of the multiset theory:
`[K(x ++ y)] --> [K(x)]`, the counterpart over `K` of the split attacker's `d_union`,
`[!KD(x ++ y)] --> [!KD(x)]`.  Silent. -/
def takeApart (Sig : GProtocolSignature) (S : Theories.Multiset.Symbols Sig.toGTermSignature) :
    GLawfulProtocolRule Sig where
  rule :=
    { name := s!"take_apart_{Sig.funName S.mun}"
      params := [x_id, y_id]
      premises := [know Sig (.func S.mun [x, y])]
      actions := []
      conclusions := [know Sig x] }
  role := .attacker
  valid := takeApart_valid Sig S

/-- **The textbook attacker's rules**, for the union symbols `unions` of the model's equations:
`fr`, `recv`, `send`, `pub`, `fresh`, the rule that applies each function symbol, and the rule
that takes each union apart. -/
def rules (Sig : GProtocolSignature)
    (unions : List (Theories.Multiset.Symbols Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  [AttackerRules.fr Sig, recv Sig, send Sig, pub Sig, fresh Sig] ++
    Sig.funSymbols.map (apply Sig) ++ unions.map (takeApart Sig)

end TextbookAttacker

end Tamalean.Core
