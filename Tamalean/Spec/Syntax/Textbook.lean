module

public import Tamalean.Spec.Syntax.Attacker
public import Tamalean.Spec.Syntax.Theories.AC
public import Tamalean.Spec.Syntax.Proofs.Textbook

/-!
# The textbook attacker's rules

The rules of the attacker of Tamarin's publications (`TextbookAttacker.rules`), over one knowledge
fact `K`: receive every sent message (`recv`), send every known message (`send`), know every public
name (`pub`) and every fresh name drawn (`fresh`), apply any function symbol to known messages
(`apply`), and take a union of the model apart (`takeApart`).  With them, the rule that draws fresh
names (`AttackerRules.fr`).  Moved from `Core/Textbook/Registry.lean`, which keeps the textbook
registry and the lemmas about the rules.
-/

@[expose] public section

namespace Tamalean.Core

namespace TextbookAttacker

variable (Sig : GProtocolSignature)

variable {Sig}
variable (Sig)

open AttackerRules in
/-- `[Out(x)] --> [K(x)]`: the attacker receives every sent message. -/
def recv : GLawfulProtocolRule Sig where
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
def send : GLawfulProtocolRule Sig where
  rule :=
    { name := "isend"
      params := [x_id]
      premises := [know Sig x]
      actions := [.K x]
      conclusions := [.In x] }
  role := .attacker

open AttackerRules in
/-- `[] --> [K($x)]`: the attacker knows every public name. -/
def pub : GLawfulProtocolRule Sig where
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
def fresh : GLawfulProtocolRule Sig where
  rule :=
    { name := "fresh"
      params := [x_id]
      premises := [.Fr x]
      actions := []
      conclusions := [know Sig x] }
  role := .attacker

/-- The rule that applies `f`, as a rule of the attacker. -/
def apply (f : Sig.FunSym) : GLawfulProtocolRule Sig :=
  { rule := applyRule Sig f, role := .attacker, valid := applyRule_valid Sig f }

open AttackerRules in
/-- **The rule that takes a union apart**, at the union `S.mun` of the multiset theory:
`[K(x ++ y)] --> [K(x)]`, the counterpart over `K` of the split attacker's `d_union`,
`[!KD(x ++ y)] --> [!KD(x)]`.  Silent. -/
def takeApart (S : Theories.Multiset.Symbols Sig.toGTermSignature) : GLawfulProtocolRule Sig where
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
def rules (unions : List (Theories.Multiset.Symbols Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  [AttackerRules.fr Sig, recv Sig, send Sig, pub Sig, fresh Sig] ++
    Sig.funSymbols.map (apply Sig) ++ unions.map (takeApart Sig)

end TextbookAttacker

end Tamalean.Core
