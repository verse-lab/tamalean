import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Normalized.ModuloTheory

/-!
# Tamarin-style property DSL

`tamarinProperty` is a term-level DSL for stating trace properties the way
Tamarin lemmas are written:

```lean
theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify
```

(`Fresh` here is MinimalPSK's own action, logged by its initiator rule as in
`minimal.spthy`, not the framework's built-in `GAction.Fresh`, which the attacker's `fr`
rule logs and which has no spelling in this DSL.)

The statement it elaborates to is the property **modulo the registry's equational
theory** — `ModuloTheory.Holds registry φ`, where `φ` is the surface property reflected
as a `TraceFormula`.  That semantics quantifies over `E`-classes of traces
(`QuotientSemantics.lean`); no normalizer occurs anywhere in it, so what the theorem
says does not depend on how the theory is decided.  It needs a `ModuloTheory registry`
instance, which names the equations and proves the registry's normalizer faithful to
them; a model with no instance cannot state a modulo-`E` property at all.

`ModuloTheory.holds_iff` bridges that statement to the checker's own reading over
normalized traces, and this is the one place faithfulness is spent.  The tactic
front-ends (`certify`, `certify_all_traces`, `check`, `check_open`, the interactive ones)
cross the bridge themselves, so a proof script sees exactly the goal it saw before.

`tamarinCheckerProperty` states the checker's reading directly:

```lean
∀ (I R n : _) (i : Nat),
  registry.forallTraces fun dt =>
    registry.actionAtIdx dt
      (GAction.ProtoAction .Running [.const "R", .const "I", …]) i →
      ∃ j : Nat, registry.actionAtIdx dt (GAction.ProtoAction .Fresh [n]) j
```

It is for theorems that are *about the checker* — hand-written backward searches — not for a
protocol's security lemmas.  It names no formula, so no tactic enters it: the tactics take a
lemma by its formula, `tamarinProperty` or a statement over non-redundant traces.

Conventions (kept protocol-generic by elaborating to anonymous-constructor
dot notation, resolved against the protocol's symbol types):

* `registry` is resolved *unhygienically* in the caller's scope — the protocol
  file is expected to have its `GRuleRegistry` named (or `open`ed as)
  `registry`;
* an action name elaborates to the protocol's `ActionSym` constructor of the same
  name (`Running(…)` ↦ `.Running`), except the attacker built-ins `K`/`KU`.  As in
  Tamarin, `Fresh(…)` is an ordinary protocol action, which a model may declare and a
  lemma may then mention, and which is an unknown-constructor error in a model that
  does not declare it.  The built-in `GAction.Fresh` that `fr` logs (a deliberate
  difference from Tamarin, `AttackerRules.fr`) has no spelling here: a statement about it
  is written in Lean with the constructors;
* `⟨a, b⟩` elaborates to the function symbol `.pair`; a general application
  `f(…)` elaborates to the function symbol constructor literally named `f`;
* string literals are public constants (`"R"` ↦ `GTerm.const "R"`);
* bare identifiers must be bound by the `All` quantifier prefix;
* `s = t` between messages is equality modulo the equational theory, as in Tamarin, in the
  antecedent and the consequent alike, and `not (s = t)` its negation: the formula atom `mEq`,
  which `tamarinProperty` reads modulo the registry's equations and the checker's reading as
  equality of normal forms (`GTheory.TermEq`);
* every variable and timepoint of the `All` prefix must be guarded, as Tamarin requires
  (`formulaToGuarded`): it occurs in an action of the antecedent, or an equality of the
  antecedent fixes it, one whose other side the actions and earlier equalities fix.
-/

namespace Tamalean.Core

open Lean

declare_syntax_cat tamTerm
syntax ident : tamTerm
syntax str : tamTerm
syntax "⟨" tamTerm ", " tamTerm "⟩" : tamTerm
syntax ident "(" tamTerm,* ")" : tamTerm

declare_syntax_cat tamAction
syntax ident "(" tamTerm,* ")" : tamAction

/-- Antecedent grammar: observed actions `A @ #i`, message equalities `s = t` (equality modulo
the equational theory, as in Tamarin), timepoint equalities `#i = #j` and orderings
`#i < #j`, combined with `not`, `&` and `|`.  Every variable and timepoint must be bound by the
`All` prefix; distinct disjuncts may use distinct timepoints (`A @ #i | B @ #j`).  As in
Tamarin, the actions and equalities among the top-level conjuncts are the lemma's guards
(`formulaToGuarded` in `Theory/Constraint/System/Guarded.hs`): an equality one side of which
the actions fix guards the variables of its other side, as in
`All x y #i. A(x) @ #i & y = h(x) ==> …`. -/
declare_syntax_cat tamHyp
syntax:max tamAction " @ " "#" ident : tamHyp
syntax:max tamTerm " = " tamTerm : tamHyp
syntax:max "#" ident " = " "#" ident : tamHyp
syntax:max "#" ident " < " "#" ident : tamHyp
syntax:max "(" tamHyp ")" : tamHyp
syntax:40 "not " tamHyp:40 : tamHyp
syntax:35 tamHyp:36 " & " tamHyp:35 : tamHyp
syntax:30 tamHyp:31 " | " tamHyp:30 : tamHyp

/-- Consequent grammar.  Atoms are an action-at-a-timepoint `A @ #k`,
timepoint-ordering constraints `#k < #i` / `#k <= #i` (relating a witness to an
antecedent timepoint), timepoint equality `#k = #i`, and message equality `s = t`, which
means equality modulo the equational theory, as in Tamarin.  `Ex X #k.` binds message and
timepoint variables and `not` is logical negation. Quantifiers scope *rightward*
(Tamarin-style: `Ex #j. A@j & #j < #i` is `Ex #j. (A@j & #j < #i)`); `&`
(tighter) and `|` combine.  Use parentheses to bound a quantifier:
`(Ex #j. A@j) | (Ex #k. B@k)`. -/
declare_syntax_cat tamConseq
syntax:max tamAction " @ " "#" ident : tamConseq
syntax:max "#" ident " < " "#" ident : tamConseq
syntax:max "#" ident " <= " "#" ident : tamConseq
syntax:max "#" ident " = " "#" ident : tamConseq
syntax:max tamTerm " = " tamTerm : tamConseq
syntax:max "(" tamConseq ")" : tamConseq
syntax:10 "Ex " "#" ident ". " tamConseq:10 : tamConseq
syntax:10 "Ex " ident+ ("#" ident)+ ". " tamConseq:10 : tamConseq
syntax:10 "Ex " ident+ ". " tamConseq:10 : tamConseq
syntax:10 "All " "#" ident ". " tamConseq:11 " ==> " tamConseq:10 : tamConseq
syntax:40 "not " tamConseq:40 : tamConseq
syntax:35 tamConseq:36 " & " tamConseq:35 : tamConseq
syntax:30 tamConseq:31 " | " tamConseq:30 : tamConseq

/-- `tamarinCheckerProperty …` — the **checker's own** statement, over normalized traces.
For files that are about the checker (hand-written derivations); a protocol's security lemmas
say `tamarinProperty`, which is the same property modulo the registry's equations, and which
the tactics take: this reading names no formula, and no tactic enters it. -/
syntax (name := tamarinCheckerPropertyTerm)
  "tamarinCheckerProperty "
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

/-- Message equality in the checker's reading: equality of normal forms,
`registry.theory.TermEq s t`, as `evalT` reads the formula's `mEq` atom. -/
def elabTamTermEq (vars : List (Name × TSyntax `ident)) (a b : Syntax) :
    MacroM (TSyntax `term) := do
  `($(mkCIdent `Tamalean.Core.GTheory.TermEq)
      (GRuleRegistry.theory $(mkIdent `registry))
      $(← elabTamTerm vars a) $(← elabTamTerm vars b))

/-- Elaborate an antecedent into a shallow `Prop` over the trace `dt`: each
`A @ #i` leaf is an `actionAtIdx`, a message equality is `TermEq` modulo the registry's
theory, `not` maps to `¬`, `&` to `∧` and `|` to `∨`. -/
partial def elabTamHyp (vars : List (Name × TSyntax `ident)) (dt : TSyntax `ident)
    (stx : Syntax) : MacroM (TSyntax `term) := do
  match stx with
  | `(tamHyp| $act:tamAction @ #$idx:ident) => do
    let actStx ← elabTamAction vars act
    `($(mkCIdent `Tamalean.Core.GRuleRegistry.actionAtIdx) $(mkIdent `registry) $dt $actStx $idx)
  | `(tamHyp| $a:tamTerm = $b:tamTerm) => elabTamTermEq vars a b
  | `(tamHyp| #$a:ident = #$b:ident) => `($a = $b)
  | `(tamHyp| #$a:ident < #$b:ident) => `($a < $b)
  | `(tamHyp| not $h) => do `(¬ $(← elabTamHyp vars dt h))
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
    `($(mkCIdent `Tamalean.Core.GRuleRegistry.actionAtIdx) $(mkIdent `registry) $dt
      $(← elabTamAction vars act) $idx)
  | `(tamConseq| #$a:ident < #$b:ident) => `($a < $b)
  | `(tamConseq| #$a:ident <= #$b:ident) => `($a ≤ $b)
  | `(tamConseq| #$a:ident = #$b:ident) => `($a = $b)
  | `(tamConseq| $a:tamTerm = $b:tamTerm) => elabTamTermEq vars a b
  | `(tamConseq| ($c)) => elabTamConseq vars dt c
  | `(tamConseq| $a & $b) => do
    `($(← elabTamConseq vars dt a) ∧ $(← elabTamConseq vars dt b))
  | `(tamConseq| $a | $b) => do
    `($(← elabTamConseq vars dt a) ∨ $(← elabTamConseq vars dt b))
  | _ => Macro.throwErrorAt stx "unsupported consequent syntax"

/-! ## Guardedness -/

/-- The variables of a surface term. -/
partial def tamTermVars (stx : Syntax) : MacroM (List Name) := do
  match stx with
  | `(tamTerm| $x:ident) => pure [x.getId]
  | `(tamTerm| ⟨$a:tamTerm, $b:tamTerm⟩) => pure ((← tamTermVars a) ++ (← tamTermVars b))
  | `(tamTerm| $_:ident($args:tamTerm,*)) => do
    let vs ← args.getElems.mapM tamTermVars
    pure vs.toList.flatten
  | _ => pure []

/-- A timepoint, as a name distinct from every message variable's. -/
def timeName (t : TSyntax `ident) : Name := Name.mkSimple ("#" ++ t.getId.toString)

/-- The guards among the conjuncts of an antecedent, flattened through `&` and parentheses, as
Tamarin's `conjActionsEqs` collects them: the variables of each action (its timepoint
included), and the two sides of each equality, in order. -/
partial def tamHypGuards (stx : Syntax) : MacroM (List Name × List (List Name × List Name)) := do
  match stx with
  | `(tamHyp| $a & $b) => do
    let (as₁, es₁) ← tamHypGuards a
    let (as₂, es₂) ← tamHypGuards b
    pure (as₁ ++ as₂, es₁ ++ es₂)
  | `(tamHyp| ($h)) => tamHypGuards h
  | `(tamHyp| $act:tamAction @ #$idx:ident) => do
    match act with
    | `(tamAction| $_:ident($args:tamTerm,*)) => do
      let vs ← args.getElems.mapM tamTermVars
      pure (timeName idx :: vs.toList.flatten, [])
    | _ => pure ([timeName idx], [])
  | `(tamHyp| $a:tamTerm = $b:tamTerm) => pure ([], [(← tamTermVars a, ← tamTermVars b)])
  | `(tamHyp| #$a:ident = #$b:ident) => pure ([], [([timeName a], [timeName b])])
  | _ => pure ([], [])

/-- Reject an antecedent that leaves a variable or timepoint of the `All` prefix unguarded, as
Tamarin does (`formulaToGuarded`): each must occur in an action among the antecedent's
conjuncts, or be fixed by an equality among them whose other side the actions and the earlier
equalities fix (`remainingUnguarded`).  A timepoint that only an ordering, a negation or a
disjunction mentions, or a variable that only such a conjunct or the consequent mentions, is
unguarded. -/
def checkGuarded (vars times : List (TSyntax `ident)) (hyp : Syntax) : MacroM Unit := do
  let (actVars, eqs) ← tamHypGuards hyp
  let binders := vars.map (·.getId) ++ times.map timeName
  let ug := remainingUnguarded (binders.filter (!actVars.contains ·)) eqs
  unless ug.isEmpty do
    Macro.throwErrorAt hyp s!"unguarded variable(s) {", ".intercalate (ug.map toString)} in \
      the antecedent: as in Tamarin, every variable and timepoint of the `All` prefix must \
      occur in an action of the antecedent, or be fixed by an equality of the antecedent whose \
      other side is guarded"

/-- The **checker** reading, over normalized traces: `registry.forallTraces fun dt => …`.
`tamarinProperty` states the same property modulo the registry's equations; the two are
bridged by `ModuloTheory.holds_iff`. -/
macro_rules (kind := tamarinCheckerPropertyTerm)
  | `(tamarinCheckerProperty
        All $vars* $[#$times]*. $hyp:tamHyp ==> $conseq:tamConseq) => do
    checkGuarded vars.toList times.toList hyp
    let varList := vars.toList.map fun v => (v.getId, v)
    let dt := mkIdent `dt
    let hypStx ← elabTamHyp varList dt hyp
    let conseqStx ← elabTamConseq varList dt conseq
    let msgBinders ← vars.toList.mapM fun (v : TSyntax `ident) => `(bracketedBinder| ($v : _))
    let timeBinders ← times.toList.mapM fun (t : TSyntax `ident) =>
      `(bracketedBinder| ($t : Nat))
    let bindersArr := (msgBinders ++ timeBinders).toArray
    `(∀ $[$bindersArr]*,
        $(mkCIdent `Tamalean.Core.GRuleRegistry.forallTraces) $(mkIdent `registry) fun $dt:ident =>
          $hypStx → $conseqStx)


/-! # Stated modulo the registry's equations

The same surface grammar, elaborated into a `TraceFormula` and stated as
`ModuloTheory.Holds registry φ` — the semantics over `E`-classes, in which no normalizer
occurs.  `ModuloTheory.holds_iff` bridges it to the checker's statement, and the tactic
front-ends take this shape. -/

/-! ## Terms and actions, as patterns -/

/-- Elaborate a surface term into a `GTermPattern`, with bound variables as metavariables. -/
partial def elabTamTermPat (vars : List (Name × Nat)) (stx : Syntax) :
    MacroM (TSyntax `term) := do
  match stx with
  | `(tamTerm| $x:ident) =>
    match vars.find? (·.1 == x.getId) with
    | some (_, k) => `(GTermPattern.metaVar ⟨$(Syntax.mkNumLit (toString k))⟩)
    | none => Macro.throwErrorAt stx s!"unknown variable '{x.getId}' (bind it in the All prefix)"
  | `(tamTerm| $s:str) => `(GTermPattern.concrete (GTerm.const $s))
  | `(tamTerm| ⟨$a:tamTerm, $b:tamTerm⟩) => do
    `(GTermPattern.func $(mkDotIdent `pair)
        [$(← elabTamTermPat vars a), $(← elabTamTermPat vars b)])
  | `(tamTerm| $f:ident($args:tamTerm,*)) => do
    let es ← args.getElems.mapM (elabTamTermPat vars)
    `(GTermPattern.func $(mkDotIdent f.getId) [$es,*])
  | _ => Macro.throwErrorAt stx "unsupported term syntax"

/-- Elaborate a surface action into a `GActionPattern`. -/
def elabTamActionPat (vars : List (Name × Nat)) (stx : Syntax) : MacroM (TSyntax `term) := do
  match stx with
  | `(tamAction| $f:ident($args:tamTerm,*)) => do
    let es ← args.getElems.mapM (elabTamTermPat vars)
    match f.getId.toString with
    | "K" =>
      match es with
      | #[t] => `(GActionPattern.K $t)
      | _ => Macro.throwErrorAt stx "K takes exactly one argument"
    | "KU" =>
      match es with
      | #[t] => `(GActionPattern.KU $t)
      | _ => Macro.throwErrorAt stx "KU takes exactly one argument"
    | other => `(GActionPattern.ProtoAction $(mkDotIdent (Name.mkSimple other)) [$es,*])
  | _ => Macro.throwErrorAt stx "unsupported action syntax"

/-! ## Antecedent and consequent, as formulas -/

/-- The time metavariable a surface timepoint name denotes. -/
def timeId (times : List (Name × Nat)) (t : TSyntax `ident) : MacroM (TSyntax `term) :=
  match times.find? (·.1 == t.getId) with
  | some (_, k) => `((⟨$(Syntax.mkNumLit (toString k))⟩ : TimeMetaId))
  | none => Macro.throwErrorAt t s!"unknown timepoint '#{t.getId}' (bind it first)"

partial def elabTamHypF (vars : List (Name × Nat)) (times : List (Name × Nat))
    (stx : Syntax) : MacroM (TSyntax `term) := do
  match stx with
  | `(tamHyp| $act:tamAction @ #$idx:ident) => do
    `(TraceFormula.action $(← elabTamActionPat vars act) $(← timeId times idx))
  | `(tamHyp| $a:tamTerm = $b:tamTerm) => do
    `(TraceFormula.mEq $(← elabTamTermPat vars a) $(← elabTamTermPat vars b))
  | `(tamHyp| #$a:ident = #$b:ident) => do
    `(TraceFormula.tEq $(← timeId times a) $(← timeId times b))
  | `(tamHyp| #$a:ident < #$b:ident) => do
    `(TraceFormula.tLt $(← timeId times a) $(← timeId times b))
  | `(tamHyp| not $h) => do `(TraceFormula.neg $(← elabTamHypF vars times h))
  | `(tamHyp| ($h)) => elabTamHypF vars times h
  | `(tamHyp| $a & $b) => do
    `(TraceFormula.and $(← elabTamHypF vars times a) $(← elabTamHypF vars times b))
  | `(tamHyp| $a | $b) => do
    `(TraceFormula.or $(← elabTamHypF vars times a) $(← elabTamHypF vars times b))
  | _ => Macro.throwErrorAt stx "unsupported antecedent syntax"

/-- Elaborate a consequent, threading the next free metavariable ids for the binders it
introduces. -/
partial def elabTamConseqF (vars : List (Name × Nat)) (times : List (Name × Nat))
    (nextVar nextTime : Nat) (stx : Syntax) : MacroM (TSyntax `term) := do
  match stx with
  | `(tamConseq| Ex #$idx. $body) => do
    let body ← elabTamConseqF vars ((idx.getId, nextTime) :: times) nextVar (nextTime + 1) body
    `(TraceFormula.exT ⟨$(Syntax.mkNumLit (toString nextTime))⟩ $body)
  | `(tamConseq| Ex $xs:ident* $[#$ts:ident]*. $body) => do
    let mut vs := vars
    let mut n := nextVar
    for x in xs do
      vs := (x.getId, n) :: vs
      n := n + 1
    let mut tms := times
    let mut m := nextTime
    for t in ts do
      tms := (t.getId, m) :: tms
      m := m + 1
    let mut result ← elabTamConseqF vs tms n m body
    for t in ts.toList.reverse do
      let some (_, k) := tms.find? (·.1 == t.getId) | Macro.throwErrorAt t "binder lost"
      result ← `(TraceFormula.exT ⟨$(Syntax.mkNumLit (toString k))⟩ $result)
    for x in xs.toList.reverse do
      let some (_, k) := vs.find? (·.1 == x.getId) | Macro.throwErrorAt x "binder lost"
      result ← `(TraceFormula.exM VarSort.msg ⟨$(Syntax.mkNumLit (toString k))⟩ $result)
    pure result
  | `(tamConseq| Ex $xs:ident*. $body) => do
    let mut vs := vars
    let mut n := nextVar
    for x in xs do
      vs := (x.getId, n) :: vs
      n := n + 1
    let mut result ← elabTamConseqF vs times n nextTime body
    for x in xs.toList.reverse do
      let some (_, k) := vs.find? (·.1 == x.getId) | Macro.throwErrorAt x "binder lost"
      result ← `(TraceFormula.exM VarSort.msg ⟨$(Syntax.mkNumLit (toString k))⟩ $result)
    pure result
  | `(tamConseq| All #$idx. $hyp ==> $body) => do
    let times' := (idx.getId, nextTime) :: times
    let hypF ← elabTamConseqF vars times' nextVar (nextTime + 1) hyp
    let bodyF ← elabTamConseqF vars times' nextVar (nextTime + 1) body
    `(TraceFormula.allT ⟨$(Syntax.mkNumLit (toString nextTime))⟩ (TraceFormula.imp $hypF $bodyF))
  | `(tamConseq| not $body) => do
    `(TraceFormula.neg $(← elabTamConseqF vars times nextVar nextTime body))
  | `(tamConseq| $act:tamAction @ #$idx:ident) => do
    `(TraceFormula.action $(← elabTamActionPat vars act) $(← timeId times idx))
  | `(tamConseq| #$a:ident < #$b:ident) => do
    `(TraceFormula.tLt $(← timeId times a) $(← timeId times b))
  | `(tamConseq| #$a:ident <= #$b:ident) => do
    -- `≤` is `<` or `=`
    `(TraceFormula.or (TraceFormula.tLt $(← timeId times a) $(← timeId times b))
        (TraceFormula.tEq $(← timeId times a) $(← timeId times b)))
  | `(tamConseq| #$a:ident = #$b:ident) => do
    `(TraceFormula.tEq $(← timeId times a) $(← timeId times b))
  | `(tamConseq| $a:tamTerm = $b:tamTerm) => do
    `(TraceFormula.mEq $(← elabTamTermPat vars a) $(← elabTamTermPat vars b))
  | `(tamConseq| ($c)) => elabTamConseqF vars times nextVar nextTime c
  | `(tamConseq| $a & $b) => do
    `(TraceFormula.and $(← elabTamConseqF vars times nextVar nextTime a)
        $(← elabTamConseqF vars times nextVar nextTime b))
  | `(tamConseq| $a | $b) => do
    `(TraceFormula.or $(← elabTamConseqF vars times nextVar nextTime a)
        $(← elabTamConseqF vars times nextVar nextTime b))
  | _ => Macro.throwErrorAt stx "unsupported consequent syntax"

/-! ## The surface -/

/-- `tamarinFormula All x⃗ #i⃗. hyp ==> conseq` — the property as a `TraceFormula`. -/
syntax (name := tamarinFormulaTerm)
  "tamarinFormula "
  "All " ident+ ("#" ident)+ ". "
  tamHyp " ==> "
  tamConseq : term

/-- `tamarinProperty …` — the property **modulo the registry's equations**, stated as
`ModuloTheory.Holds registry φ`: quantified over `E`-classes of traces, with no normalizer
anywhere in it.  This is what a protocol's security lemmas say. -/
syntax (name := tamarinPropertyTerm)
  "tamarinProperty "
  "All " ident+ ("#" ident)+ ". "
  tamHyp " ==> "
  tamConseq : term

/-- Build the closed formula for an `All x⃗ #i⃗. hyp ==> conseq` property. -/
def buildFormula (vars : Array (TSyntax `ident)) (times : Array (TSyntax `ident))
    (hyp conseq : Syntax) : MacroM (TSyntax `term) := do
  checkGuarded vars.toList times.toList hyp
  let varList := vars.toList.zipIdx.map fun (v, k) => (v.getId, k)
  let timeList := times.toList.zipIdx.map fun (t, k) => (t.getId, k)
  let nextVar := vars.size
  let nextTime := times.size
  let hypF ← elabTamHypF varList timeList hyp
  let conseqF ← elabTamConseqF varList timeList nextVar nextTime conseq
  let mut body ← `(TraceFormula.imp $hypF $conseqF)
  for t in timeList.reverse do
    body ← `(TraceFormula.allT ⟨$(Syntax.mkNumLit (toString t.2))⟩ $body)
  for v in varList.reverse do
    body ← `(TraceFormula.allM VarSort.msg ⟨$(Syntax.mkNumLit (toString v.2))⟩ $body)
  pure body

macro_rules (kind := tamarinFormulaTerm)
  | `(tamarinFormula All $vars* $[#$times]*. $hyp:tamHyp ==> $conseq:tamConseq) => do
    buildFormula vars times hyp conseq

macro_rules (kind := tamarinPropertyTerm)
  | `(tamarinProperty All $vars* $[#$times]*. $hyp:tamHyp ==> $conseq:tamConseq) => do
    let φ ← buildFormula vars times hyp conseq
    `($(mkCIdent `Tamalean.Core.ModuloTheory.Holds) $(mkIdent `registry) $φ)


end Tamalean.Core
