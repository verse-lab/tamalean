module

public import Tamalean.Engine.Normalized.Registry
public import Tamalean.Engine.Normalized.ModuloTheory
public meta import Tamalean.Engine.Normalized.Registry
public meta import Tamalean.Engine.Normalized.ModuloTheory
public meta import Tamalean.Engine.Syntax.Formula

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

The statement it elaborates to is the property **against the full attacker, modulo the
registry's equational theory** — `ModuloTheory.Holds registry.withDestructorConstructions φ`,
where `φ` is the surface property reflected as a `TraceFormula`.

* **The full attacker** applies every function symbol, destructors included, as Tamarin's
  attacker does (`c_sdec`, `c_fst`, …): `registry.withDestructorConstructions` is the registry's
  rules followed by a construction rule for every destructor symbol
  (`Tamalean/Core/FullAttacker/Registry.lean`).  The registry's own attacker has none, so its
  traces hold no application of a destructor that its equation does not reduce.
* **Modulo the equations**: the semantics quantifies over `E`-classes of traces
  (`QuotientSemantics.lean`); no normalizer occurs anywhere in it, so what the theorem says does
  not depend on how the theory is decided.  It needs a `ModuloTheory registry` instance, which
  names the equations and proves the registry's normalizer faithful to them; a model with no
  instance cannot state a modulo-`E` property at all.

The tactic front-ends (`certify`, `certify_all_traces`, `check`, `check_open`, the interactive
ones) search and check against the registry's attacker, and cross the bridges to it themselves,
so a proof script works on a goal against the registry's attacker:

* `ModuloTheory.holds_withDestructorConstructions_iff` takes the lemma from the full attacker to
  the registry's.  It applies when the model has the bridge's requirements, which the frontend
  declares for every model it generates that meets them (`FullAttackerRequirements`), and the
  formula is one whose value a stuck term cannot change (`TraceFormula.stuckInvariantB`: no
  `KU`, every time point guarded by an action, closed, no destructor in a term, no quantifier
  over public names).  Where it does not apply, the tactics refuse the lemma and say why.
* `ModuloTheory.holds_iff` takes it on to the checker's own reading over normalized traces,
  and this is the one place faithfulness is spent.

**A lemma against the full attacker mentions the attacker through `K` only.**  `K(t) @ #i` is
the action of the attacker sending `t`, which both attackers log alike.  `KU(t) @ #i` is the
action of the steps that conclude the attacker's knowledge fact, and the two attackers do not
log it alike (the full attacker's destructor constructions log it too), so the bridge takes no
lemma that mentions it.  `tamarinProperty` elaborates such a lemma as any other, and the tactics
refuse it, with the two ways to state it explicitly against the registry's attacker, the formula
alone coming from `tamarinFormula`: over its non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`, the counterpart of Tamarin's
reading of it, for `certify`), or over every trace (`ModuloTheory.Holds registry (tamarinFormula …)`, for
`certify_all_traces`).  An attack on it, or a witness of an exists-trace lemma, needs neither:
a trace of the registry's attacker is one of the full attacker's.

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

public meta section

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

/-- `.foo` dotted-identifier syntax (anonymous-constructor notation). -/
def mkDotIdent (n : Name) : TSyntax `term :=
  ⟨mkNode ``Lean.Parser.Term.dotIdent #[mkAtom ".", mkIdent n]⟩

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

/-! # Stated against the full attacker, modulo the registry's equations

The surface grammar, elaborated into a `TraceFormula` and stated as
`ModuloTheory.Holds registry.withDestructorConstructions φ` — against the attacker that applies
every function symbol, in the semantics over `E`-classes, in which no normalizer occurs.
`ModuloTheory.holds_withDestructorConstructions_iff` and `ModuloTheory.holds_iff` bridge it to
the checker's statement, and the tactic front-ends take this shape. -/

/-! ## Terms and actions, as patterns -/

/-- Elaborate a surface term into a `GTermPattern`, with bound variables as metavariables. -/
partial def elabTamTermPat (vars : List (Name × Nat)) (stx : Syntax) :
    MacroM (TSyntax `term) := do
  match stx with
  | `(tamTerm| $x:ident) =>
    match vars.find? (·.1 == x.getId) with
    | some (_, k) => `(GTermPattern.metaVar ⟨$(Syntax.mkNumLit (toString k))⟩)
    | none => Macro.throwErrorAt stx s!"unknown variable '{x.getId}' (bind it in the All prefix)"
  | `(tamTerm| $s:str) => `(GTermPattern.const $s)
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

/-- `tamarinProperty …` — the property **against the full attacker, modulo the registry's
equations**, stated as `ModuloTheory.Holds registry.withDestructorConstructions φ`: against the
attacker that applies every function symbol, destructors included, as Tamarin's does, and
quantified over `E`-classes of traces, with no normalizer anywhere in it.  This is what a
protocol's security lemmas say.  The macro states every formula so, one that mentions `KU`
included, and the tactics refuse such a statement, since the bridge from the full attacker takes
no lemma on `KU`: a lemma on `KU` is written out against the registry's attacker, with the formula
from `tamarinFormula` (see the module documentation). -/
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
    `($(mkCIdent `Tamalean.Core.ModuloTheory.Holds)
        ($(mkCIdent `Tamalean.Core.GRuleRegistry.withDestructorConstructions)
          $(mkIdent `registry)) $φ)


end Tamalean.Core
