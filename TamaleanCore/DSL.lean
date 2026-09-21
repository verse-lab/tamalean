import TamaleanCore.Semantics

/-!
# Tamarin-style property DSL

`tamarinProperty` is a term-level DSL for stating trace properties the way
Tamarin lemmas are written:

```lean
theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := …
```

elaborates to

```lean
∀ (I R n : _) (i : Nat),
  registry.forallTraces fun dt =>
    registry.actionAtIdx dt
      (GAction.ProtoAction .Running [.const "R", .const "I", …]) i →
      ∃ j : Nat, registry.actionAtIdx dt (GAction.Fresh n) j
```

The registry-aware query normalizes its action argument.  Thus the surface
property has the same modulo-theory semantics as rule evaluation, constraints,
and the checked refutation language.

Conventions (kept protocol-generic by elaborating to anonymous-constructor
dot notation, resolved against the protocol's symbol types):

* `registry` is resolved *unhygienically* in the caller's scope — the protocol
  file is expected to have its `GRuleRegistry` named (or `open`ed as)
  `registry`;
* action names elaborate to the protocol's `ActionSym` constructor obtained by
  lowercasing the first letter (`Running(…)` ↦ `.running`), except the
  built-ins `Fresh`/`K`/`KU`;
* `⟨a, b⟩` elaborates to the function symbol `.pair`; a general application
  `f(…)` elaborates to the function symbol constructor literally named `f`;
* string literals are public constants (`"R"` ↦ `GTerm.const "R"`);
* bare identifiers must be bound by the `All` quantifier prefix.
-/

namespace TamaleanCore

open Lean

declare_syntax_cat tamTerm
syntax ident : tamTerm
syntax str : tamTerm
syntax "⟨" tamTerm ", " tamTerm "⟩" : tamTerm
syntax ident "(" tamTerm,* ")" : tamTerm

declare_syntax_cat tamAction
syntax ident "(" tamTerm,* ")" : tamAction

/-- Antecedent grammar: observed actions `A @ #i` combined with `|`
(disjunction).  Each leaf's timepoint must be bound by the `All` prefix; distinct
disjuncts may use distinct timepoints (`A @ #i | B @ #j`). -/
declare_syntax_cat tamHyp
syntax:max tamAction " @ " "#" ident : tamHyp
syntax:max "(" tamHyp ")" : tamHyp
syntax:35 tamHyp:36 " & " tamHyp:35 : tamHyp
syntax:30 tamHyp:31 " | " tamHyp:30 : tamHyp

/-- Consequent grammar.  Atoms are an action-at-a-timepoint `A @ #k` and
timepoint-ordering constraints `#k < #i` / `#k <= #i` (relating a witness to an
antecedent timepoint).  `Ex X #k.` binds message and timepoint variables and
`not` is logical negation. Quantifiers scope *rightward*
(Tamarin-style: `Ex #j. A@j & #j < #i` is `Ex #j. (A@j & #j < #i)`); `&`
(tighter) and `|` combine.  Use parentheses to bound a quantifier:
`(Ex #j. A@j) | (Ex #k. B@k)`. -/
declare_syntax_cat tamConseq
syntax:max tamAction " @ " "#" ident : tamConseq
syntax:max "#" ident " < " "#" ident : tamConseq
syntax:max "#" ident " <= " "#" ident : tamConseq
syntax:max "#" ident " = " "#" ident : tamConseq
syntax:max "(" tamConseq ")" : tamConseq
syntax:10 "Ex " "#" ident ". " tamConseq:10 : tamConseq
syntax:10 "Ex " ident+ ("#" ident)+ ". " tamConseq:10 : tamConseq
syntax:10 "Ex " ident+ ". " tamConseq:10 : tamConseq
syntax:10 "All " "#" ident ". " tamConseq:11 " ==> " tamConseq:10 : tamConseq
syntax:40 "not " tamConseq:40 : tamConseq
syntax:35 tamConseq:36 " & " tamConseq:35 : tamConseq
syntax:30 tamConseq:31 " | " tamConseq:30 : tamConseq

syntax (name := tamarinPropertyTerm)
  "tamarinProperty "
  "All " ident+ ("#" ident)+ ". "
  tamHyp " ==> "
  tamConseq : term

/-- `.foo` dotted-identifier syntax (anonymous-constructor notation). -/
def mkDotIdent (n : Name) : TSyntax `term :=
  ⟨mkNode ``Lean.Parser.Term.dotIdent #[mkAtom ".", mkIdent n]⟩

partial def elabTamTerm (vars : List (Name × TSyntax `ident)) (stx : Syntax) :
    MacroM (TSyntax `term) := do
  match stx with
  | `(tamTerm| $x:ident) =>
    match vars.find? (·.1 == x.getId) with
    | some (_, v) => pure ⟨v.raw⟩
    | none => Macro.throwErrorAt stx s!"unknown variable '{x.getId}' (bind it in the All prefix)"
  | `(tamTerm| $s:str) => `(GTerm.const $s)
  | `(tamTerm| ⟨$a:tamTerm, $b:tamTerm⟩) => do
    `(GTerm.func $(mkDotIdent `pair) [$(← elabTamTerm vars a), $(← elabTamTerm vars b)])
  | `(tamTerm| $f:ident($args:tamTerm,*)) => do
    let es ← args.getElems.mapM (elabTamTerm vars)
    `(GTerm.func $(mkDotIdent f.getId) [$es,*])
  | _ => Macro.throwErrorAt stx "unsupported term syntax"

def elabTamAction (vars : List (Name × TSyntax `ident)) (stx : Syntax) :
    MacroM (TSyntax `term) := do
  match stx with
  | `(tamAction| $f:ident($args:tamTerm,*)) => do
    let es ← args.getElems.mapM (elabTamTerm vars)
    match f.getId.toString with
    | "Fresh" =>
      match es with
      | #[t] => `(GAction.Fresh $t)
      | _ => Macro.throwErrorAt stx "Fresh takes exactly one argument"
    | "K" =>
      match es with
      | #[t] => `(GAction.K $t)
      | _ => Macro.throwErrorAt stx "K takes exactly one argument"
    | "KU" =>
      match es with
      | #[t] => `(GAction.KU $t)
      | _ => Macro.throwErrorAt stx "KU takes exactly one argument"
    -- One spelling per symbol: the action constructor is named exactly as the
    -- registry names it (`Running` ↦ `Action.Running`), as the frontend generates.
    | other => `(GAction.ProtoAction $(mkDotIdent (Name.mkSimple other)) [$es,*])
  | _ => Macro.throwErrorAt stx "unsupported action syntax"

/-- Elaborate an antecedent into a shallow `Prop` over the trace `dt`: each
`A @ #i` leaf is an `actionAtIdx`, `|` maps to `∨`. -/
partial def elabTamHyp (vars : List (Name × TSyntax `ident)) (dt : TSyntax `ident)
    (stx : Syntax) : MacroM (TSyntax `term) := do
  match stx with
  | `(tamHyp| $act:tamAction @ #$idx:ident) => do
    let actStx ← elabTamAction vars act
    `(GRuleRegistry.actionAtIdx $(mkIdent `registry) $dt $actStx $idx)
  | `(tamHyp| ($h)) => elabTamHyp vars dt h
  | `(tamHyp| $a & $b) => do
    `($(← elabTamHyp vars dt a) ∧ $(← elabTamHyp vars dt b))
  | `(tamHyp| $a | $b) => do
    `($(← elabTamHyp vars dt a) ∨ $(← elabTamHyp vars dt b))
  | _ => Macro.throwErrorAt stx "unsupported antecedent syntax"

/-- Elaborate a consequent into a shallow `Prop` over the trace `dt`. -/
partial def elabTamConseq (vars : List (Name × TSyntax `ident)) (dt : TSyntax `ident)
    (stx : Syntax) : MacroM (TSyntax `term) := do
  match stx with
  | `(tamConseq| Ex #$idx. $body) => do
    `(Exists fun ($idx : Nat) => $(← elabTamConseq vars dt body))
  | `(tamConseq| Ex $xs:ident* $[#$times:ident]*. $body) => do
    let boundVars := xs.toList.map fun x => (x.getId, x)
    let mut result ← elabTamConseq (boundVars ++ vars) dt body
    for t in times.toList.reverse do
      result ← `(Exists fun ($t : Nat) => $result)
    for x in xs.toList.reverse do
      result ← `(Exists fun ($x : _) => $result)
    pure result
  | `(tamConseq| All #$idx. $hyp ==> $body) => do
    `(∀ ($idx : Nat), $(← elabTamConseq vars dt hyp) → $(← elabTamConseq vars dt body))
  | `(tamConseq| not $body) => do
    `(¬ $(← elabTamConseq vars dt body))
  | `(tamConseq| $act:tamAction @ #$idx:ident) => do
    `(GRuleRegistry.actionAtIdx $(mkIdent `registry) $dt
      $(← elabTamAction vars act) $idx)
  | `(tamConseq| #$a:ident < #$b:ident) => `($a < $b)
  | `(tamConseq| #$a:ident <= #$b:ident) => `($a ≤ $b)
  | `(tamConseq| #$a:ident = #$b:ident) => `($a = $b)
  | `(tamConseq| ($c)) => elabTamConseq vars dt c
  | `(tamConseq| $a & $b) => do
    `($(← elabTamConseq vars dt a) ∧ $(← elabTamConseq vars dt b))
  | `(tamConseq| $a | $b) => do
    `($(← elabTamConseq vars dt a) ∨ $(← elabTamConseq vars dt b))
  | _ => Macro.throwErrorAt stx "unsupported consequent syntax"

macro_rules (kind := tamarinPropertyTerm)
  | `(tamarinProperty
        All $vars* $[#$times]*. $hyp:tamHyp ==> $conseq:tamConseq) => do
    let varList := vars.toList.map fun v => (v.getId, v)
    let dt := mkIdent `dt
    let hypStx ← elabTamHyp varList dt hyp
    let conseqStx ← elabTamConseq varList dt conseq
    let msgBinders ← vars.toList.mapM fun v => `(bracketedBinder| ($v : _))
    let timeBinders ← times.toList.mapM fun t => `(bracketedBinder| ($t : Nat))
    let bindersArr := (msgBinders ++ timeBinders).toArray
    `(∀ $[$bindersArr]*,
        GRuleRegistry.forallTraces $(mkIdent `registry) fun $dt:ident =>
          $hypStx → $conseqStx)

end TamaleanCore
