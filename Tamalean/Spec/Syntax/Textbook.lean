module

public import Tamalean.Spec.Syntax.Attacker
public import Tamalean.Spec.Syntax.Theories.AC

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

/-- **The textbook attacker's knowledge fact, as a pattern**: `MD`'s `K(p)`. -/
def know (p : Sig.GTermPattern) : GFactPattern Sig := .K p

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

/-- The argument patterns of an application of `f`: the variables `?0, …, ?(n-1)`. -/
def argPatterns (f : Sig.FunSym) : List Sig.GTermPattern :=
  (List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩

/-- **The rule that applies the function symbol `f`**:
`[K(x₁), …, K(xₙ)] --> [K(f(x₁, …, xₙ))]`.  Silent, as in `MD`. -/
def applyRule (f : Sig.FunSym) : GProtocolRule Sig :=
  { name := s!"apply_{Sig.funName f}"
    params := (List.range (Sig.funArity f)).map (⟨·⟩)
    premises := (argPatterns Sig f).map (know Sig)
    actions := []
    conclusions := [know Sig (.func f (argPatterns Sig f))]
    sideConditions := [] }

theorem applyRule_valid (f : Sig.FunSym) : (applyRule Sig f).valid .attacker = true := by
  simp only [GProtocolRule.valid, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro id hid
    apply List.elem_eq_true_of_mem
    simp only [applyRule, argPatterns, know, GProtocolRule.metas, GFactPattern.metas_K,
      GTermPattern.metas_metaVar, GTermPattern.metas_func, List.flatMap_nil,
      List.append_nil, List.flatMap_cons, List.flatMap_map, List.map_map,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Function.comp_apply] at hid ⊢
    grind
  · simp [applyRule, argPatterns, know, GProtocolRule.wellFormed, List.all_map,
      Function.comp_def]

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
  valid := by
    simp [GProtocolRule.valid, GProtocolRule.wellScoped, GProtocolRule.metas,
      GProtocolRule.wellFormed, know, S.arity]

/-- **The textbook attacker's rules**, for the union symbols `unions` of the model's equations:
`fr`, `recv`, `send`, `pub`, `fresh`, the rule that applies each function symbol, and the rule
that takes each union apart. -/
def rules (unions : List (Theories.Multiset.Symbols Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  [AttackerRules.fr Sig, recv Sig, send Sig, pub Sig, fresh Sig] ++
    Sig.funSymbols.map (apply Sig) ++ unions.map (takeApart Sig)

end TextbookAttacker

end Tamalean.Core
