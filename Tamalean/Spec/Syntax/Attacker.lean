module

public import Tamalean.Spec.Syntax.Rule
public import Tamalean.Spec.Syntax.Theories.AC
public import Tamalean.Spec.Syntax.Proofs.Attacker

/-!
# Attacker rules

The rules of the textbook attacker over one knowledge fact `K`:
receive every sent message (`recv`), send every known message (`send`), know every public
name (`pub`) and every fresh name drawn (`fresh`), apply any function symbol to known messages
(`apply`), and take a multiset union of the model apart (`takeApart`).

The rule that draws fresh names (`AttackerRules.fr`) produces `Fr` facts, which either a protocol
rule or the attacker's rule `fresh` consumes.  Honest participants and the attacker thus share the
generation of fresh names; we count the rule among the attacker's rules (`TextbookAttacker.rules`).
-/

@[expose] public section

namespace Tamalean.Core

namespace AttackerRules

/-- Shorthand for the first parameter of attacker rules. -/
abbrev x_id : TermMetaId := ⟨0⟩
abbrev x {Sig : GProtocolSignature} : Sig.GTermPattern := .metaVar x_id

/-- Shorthand for the second parameter of attacker rules. -/
abbrev y_id : TermMetaId := ⟨1⟩
abbrev y {Sig : GProtocolSignature} : Sig.GTermPattern := .metaVar y_id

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
records it, as in `MD`. -/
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
/-- `[K(x ++ y)] --> [K(x)]`: the rule that takes a multiset union apart.
Commutativity ensures that the attacker also learns `y`. -/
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

/-- All textbook attacker's rules incl. applying each function symbol and taking a multiset
union apart. -/
def rules (Sig : GProtocolSignature)
    (unions : List (Theories.Multiset.Symbols Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  [AttackerRules.fr Sig, recv Sig, send Sig, pub Sig, fresh Sig] ++
    Sig.funSymbols.map (apply Sig) ++ unions.map (takeApart Sig)

end TextbookAttacker

end Tamalean.Core
