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
    dt.actionAtIdx (GAction.ProtoAction .running [.const "R", .const "I", …]) i →
      ∃ j : Nat, dt.actionAtIdx (GAction.Fresh n) j
```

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

/-- Consequent grammar: existentially-quantified actions combined with `&`
(conjunction, binds tighter) and `|` (disjunction), with parentheses.  Mirrors
Tamarin's lemma consequents. -/
declare_syntax_cat tamConseq
syntax:max "Ex " "#" ident ". " tamAction " @ " "#" ident : tamConseq
syntax:max "(" tamConseq ")" : tamConseq
syntax:35 tamConseq:36 " & " tamConseq:35 : tamConseq
syntax:30 tamConseq:31 " | " tamConseq:30 : tamConseq

syntax (name := tamarinPropertyTerm)
  "tamarinProperty "
  "All " ident+ "#" ident ". "
  tamAction " @ " "#" ident " ==> "
  tamConseq : term

/-- `.foo` dotted-identifier syntax (anonymous-constructor notation). -/
def mkDotIdent (n : Name) : TSyntax `term :=
  ⟨mkNode ``Lean.Parser.Term.dotIdent #[mkAtom ".", mkIdent n]⟩

/-- `Running` ↦ `running`, the symbol-constructor naming convention. -/
def lowerFirst (s : String) : Name :=
  match s.toList with
  | [] => Name.anonymous
  | c :: rest => Name.mkSimple (String.ofList (c.toLower :: rest))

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
    | other => `(GAction.ProtoAction $(mkDotIdent (lowerFirst other)) [$es,*])
  | _ => Macro.throwErrorAt stx "unsupported action syntax"

/-- Elaborate a consequent into a shallow `Prop` over the trace `dt`: each
`Ex #j. A @ j` leaf is an `Exists`, `&`/`|` map to `∧`/`∨`. -/
partial def elabTamConseq (vars : List (Name × TSyntax `ident)) (dt : TSyntax `ident)
    (stx : Syntax) : MacroM (TSyntax `term) := do
  match stx with
  | `(tamConseq| Ex #$idx. $act @ #$_idx2) => do
    let actStx ← elabTamAction vars act
    `(Exists fun ($idx : Nat) => GDetailedTrace.actionAtIdx $dt $actStx $idx)
  | `(tamConseq| ($c)) => elabTamConseq vars dt c
  | `(tamConseq| $a & $b) => do
    `($(← elabTamConseq vars dt a) ∧ $(← elabTamConseq vars dt b))
  | `(tamConseq| $a | $b) => do
    `($(← elabTamConseq vars dt a) ∨ $(← elabTamConseq vars dt b))
  | _ => Macro.throwErrorAt stx "unsupported consequent syntax"

macro_rules (kind := tamarinPropertyTerm)
  | `(tamarinProperty
        All $vars* #$idxA. $ante @ #$_idxA2 ==> $conseq:tamConseq) => do
    let varList := vars.toList.map fun v => (v.getId, v)
    let anteStx ← elabTamAction varList ante
    let dt := mkIdent `dt
    let conseqStx ← elabTamConseq varList dt conseq
    let binders ← vars.toList.mapM fun v => `(bracketedBinder| ($v : _))
    let bindersArr := binders.toArray
    `(∀ $[$bindersArr]* ($idxA : Nat),
        GRuleRegistry.forallTraces $(mkIdent `registry) fun $dt:ident =>
          GDetailedTrace.actionAtIdx $dt $anteStx $idxA → $conseqStx)

end TamaleanCore
