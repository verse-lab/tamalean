module

public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Normalized.LawfulCarrier
public meta import Tamalean.Engine.Normalized.Carrier
public meta import Tamalean.Engine.Normalized.LawfulCarrier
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

The statement it elaborates to is the property **against the textbook attacker, modulo the
registry's equational theory**, where `φ` is the surface property reflected as a
`TraceFormula`.  Where `registry` is the registry of a model the frontend generated
(`NAME.registry`, next to `NAME.model`) and the model has no restrictions, it is the model's
statement, `NAME.model.Holds φ` (`Tamalean/Spec/Statements.lean`), which the tactics take through
the model's bridge (`NAME.model_holds_iff`) to `ModuloTheory.Holds registry.textbook φ`, the same
statement.  For a model with restrictions, and for any other registry (a registry written by
hand), it is `ModuloTheory.Holds registry.textbook φ` itself: over every trace, the restrictions
left out, as a test that a lemma needs them states it.  The model's statement under its
restrictions is `model.Holds (tamarinFormula …)`, as the `.spthy` reader states a lemma.

* **The textbook attacker** is the attacker of the message deduction rules of Tamarin's
  publications: one knowledge fact `K`, and rules that receive and send messages, know public
  names and the fresh names drawn, apply any function symbol to known messages, destructors
  included, and take a union apart (`registry.textbook`, the registry's protocol rules after these
  rules, `Tamalean/Core/Textbook/Registry.lean`).
* **Modulo the equations**: the semantics quantifies over `E`-classes of traces
  (`QuotientSemantics.lean`); no normalizer occurs anywhere in it, so what the theorem says does
  not depend on how the theory is decided.  It needs a `ModuloTheory registry` instance, which
  names the equations; a model with no instance cannot state a modulo-`E` property at all.  The
  tactics also need the normalizer (`RegistryCarrier registry`) and the proof that it is faithful
  to the equations (`LawfulCarrier registry`).

The tactic front-ends (`certify`, `certify_all_traces`, `check`, `check_open_partial`, the
interactive ones) search and check against the split attacker of the registry, over normal forms,
and cross the bridge to it themselves, so a proof script works on such a goal as it is:
`TextbookAttacker.holds_iff` takes the lemma from the textbook attacker to the split attacker's
normalized traces.  It applies when the model has the bridge's requirements, which the frontend
declares for every model it generates that meets them (`TextbookRequirements`), and the formula
is one whose value a stuck term cannot change (`TraceFormula.stuckInvariantB`: no `KU`, every
time point guarded by an action, closed, no destructor in a term, no quantifier over public
names).  Where it does not apply, the tactics refuse the lemma and say why.

**A lemma against the textbook attacker mentions the attacker through `K` only.**  `K(t) @ #i` is
the action of the attacker sending `t`, which the textbook attacker and the split attacker log
alike.  `KU(t) @ #i` is the action of the split attacker's steps that conclude its knowledge fact
`KU`, which the textbook attacker does not have, so the bridge takes no lemma that mentions it.
`tamarinProperty` refuses such a lemma, and names the two ways to state it against the registry's
split attacker, the formula alone coming from `tamarinFormula`: over its non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`, the counterpart of Tamarin's
reading of it, for `certify`), or over every trace (`ModuloTheory.Holds registry
(tamarinFormula …)`, for `certify_all_traces`).  These are the two layers the `.spthy` reader's
clauses name (`restating_non_redundant [l]`, `restating [l]`).  `KD` is no action: no rule logs
it, as in Tamarin, and a formula that names it is an error.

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
  difference from Tamarin, `TextbookAttacker.fr`) has no spelling here: a statement about it
  is written in Lean with the constructors;
* `⟨a, b⟩` elaborates to the function symbol `.pair`; a general application
  `f(…)` elaborates to the function symbol constructor literally named `f`;
* every action and every function application must have as many arguments as the signature's
  `actionArity`/`funArity` says, which the elaborators check (see "Arities" below): an action
  atom with another number of arguments would match no action of a trace, and make the lemma
  vacuously true;
* string literals are public constants (`"R"` ↦ `GTerm.const "R"`);
* bare identifiers must be bound by the `All` quantifier prefix;
* `s = t` between messages is equality modulo the equational theory, as in Tamarin, in the
  antecedent and the consequent alike, and `not (s = t)` its negation: the formula atom `mEq`,
  which `tamarinProperty` reads modulo the registry's equations and the checker's reading as
  equality of normal forms (`GTheory.TermEq`);
* the formula must be guarded, as Tamarin requires of every lemma (`formulaToGuarded`): every
  variable and timepoint of the `All` prefix occurs in an action of the antecedent, or an
  equality of the antecedent fixes it, one whose other side the actions and earlier equalities
  fix (`checkGuarded`); and so must every quantifier of the consequent, nested ones included:
  the variables of a block of `Ex` by the conjuncts of its body, the timepoint of an
  `All #k. hyp ==> body` by the conjuncts of `hyp` (`checkConseqGuarded`).  An unguarded formula
  is an error naming the variables, as Tamarin requires (`Ex #k. #i < #k` in a consequent is one).
-/

public meta section

open Tamalean.Spec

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
`(Ex #j. A@j) | (Ex #k. B@k)`.  As in Tamarin, every quantifier must be guarded: the variables of
`Ex` by an action or an equality among the conjuncts of its body, the timepoint of `All` by one
among the conjuncts of its antecedent (`checkConseqGuarded`). -/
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

/-- The names bound at a point of a surface formula, a timepoint as its `timeName`, each with the
binder it denotes.  A name denotes its first entry's binder, as the elaboration resolves it: the
outermost of the `All` prefix's binders of that name, and the innermost of the consequent's. -/
abbrev Scope := List (Name × Nat)

/-- The binders the names `ns` denote in `scope`.  A name no binder binds is left out: its
elaboration fails. -/
def Scope.binders (scope : Scope) (ns : List Name) : List Nat :=
  ns.filterMap fun n => (scope.find? (·.1 == n)).map (·.2)

/-- The guards of an action `act @ #idx`: the binders of its timepoint and of its arguments. -/
def actionGuards (scope : Scope) (act : Syntax) (idx : TSyntax `ident) : MacroM (List Nat) := do
  match act with
  | `(tamAction| $_:ident($args:tamTerm,*)) => do
    let vs ← args.getElems.mapM tamTermVars
    pure (scope.binders (timeName idx :: vs.toList.flatten))
  | _ => pure (scope.binders [timeName idx])

/-- The guards among the conjuncts of an antecedent or of a consequent's subformula, flattened
through `&` and parentheses, as Tamarin's `conjActionsEqs` collects them: the binders of each
action (its timepoint included), and those of the two sides of each equality, in order; and the
conjuncts that are neither. -/
partial def conjGuards (scope : Scope) (stx : Syntax) :
    MacroM (List Nat × List (List Nat × List Nat) × List Syntax) := do
  let both (a b : Syntax) := do
    let (as₁, es₁, rs₁) ← conjGuards scope a
    let (as₂, es₂, rs₂) ← conjGuards scope b
    pure (as₁ ++ as₂, es₁ ++ es₂, rs₁ ++ rs₂)
  let termEq (a b : Syntax) := do
    pure ([], [(scope.binders (← tamTermVars a), scope.binders (← tamTermVars b))], [])
  let timeEq (a b : TSyntax `ident) :=
    pure ([], [(scope.binders [timeName a], scope.binders [timeName b])], [])
  match stx with
  | `(tamHyp| $a & $b) => both a b
  | `(tamHyp| ($h)) => conjGuards scope h
  | `(tamHyp| $act:tamAction @ #$idx:ident) => pure (← actionGuards scope act idx, [], [])
  | `(tamHyp| $a:tamTerm = $b:tamTerm) => termEq a b
  | `(tamHyp| #$a:ident = #$b:ident) => timeEq a b
  | `(tamConseq| $a & $b) => both a b
  | `(tamConseq| ($c)) => conjGuards scope c
  | `(tamConseq| $act:tamAction @ #$idx:ident) => pure (← actionGuards scope act idx, [], [])
  | `(tamConseq| $a:tamTerm = $b:tamTerm) => termEq a b
  | `(tamConseq| #$a:ident = #$b:ident) => timeEq a b
  | _ => pure ([], [], [stx])

/-- The binders of a quantifier block, `vs`, that the guards among the conjuncts of `φ` leave
unguarded, read as Tamarin's `remainingUnguarded` reads them (`blockGuardedB` on the elaborated
formula): the actions guard their binders, and the equalities, in order, guard the binders of one
side where the other side has no unguarded binder.  Also the conjuncts that are no guards. -/
def blockUnguarded (scope : Scope) (vs : List Nat) (φ : Syntax) :
    MacroM (List Nat × List Syntax) := do
  let (acts, eqs, rest) ← conjGuards scope φ
  pure (remainingUnguarded (vs.filter (!acts.contains ·)) eqs, rest)

/-- The names of the binders `ug` among a block's `binders`. -/
def unguardedNames (binders : List (Name × Nat)) (ug : List Nat) : String :=
  ", ".intercalate ((binders.filter (ug.contains ·.2)).map (toString ·.1))

/-- Reject an antecedent that leaves a variable or timepoint of the `All` prefix unguarded, as
Tamarin does (`formulaToGuarded`): each must occur in an action among the antecedent's
conjuncts, or be fixed by an equality among them whose other side the actions and the earlier
equalities fix (`remainingUnguarded`).  A timepoint that only an ordering, a negation or a
disjunction mentions, or a variable that only such a conjunct or the consequent mentions, is
unguarded.  The antecedent has no quantifier, so its other conjuncts are guarded. -/
def checkGuarded (vars times : List (TSyntax `ident)) (hyp : Syntax) : MacroM Unit := do
  let binders := (vars.map (·.getId) ++ times.map timeName).zipIdx
  let (ug, _) ← blockUnguarded binders (binders.map (·.2)) hyp
  unless ug.isEmpty do
    Macro.throwErrorAt hyp s!"unguarded variable(s) {unguardedNames binders ug} in \
      the antecedent: as in Tamarin, every variable and timepoint of the `All` prefix must \
      occur in an action of the antecedent, or be fixed by an equality of the antecedent whose \
      other side is guarded"

/-- A consequent's subformula without its outer parentheses. -/
partial def stripParens (stx : Syntax) : MacroM Syntax := do
  match stx with
  | `(tamConseq| ($c)) => stripParens c
  | _ => pure stx

/-- **A block of existentials**: the consecutive `Ex` quantifiers from `stx` on, through
parentheses, as Tamarin's `openFormulaPrefix` opens them and `exBlockB` reads the elaborated
formula.  Each binder takes the next free id, and its name shadows the names bound so far, as the
elaboration binds it.  The scope with the block's binders, the binders, the body after the
block, and the next free id. -/
partial def exBlock (scope : Scope) (block : List (Name × Nat)) (next : Nat) (stx : Syntax) :
    MacroM (Scope × List (Name × Nat) × Syntax × Nat) := do
  let bind (names : List Name) (body : Syntax) : MacroM _ := do
    let bs := names.zipIdx.map fun (n, k) => (n, next + k)
    exBlock (bs.reverse ++ scope) (block ++ bs) (next + names.length) body
  match ← stripParens stx with
  | `(tamConseq| Ex #$idx. $body) => bind [timeName idx] body
  | `(tamConseq| Ex $xs:ident* $[#$ts:ident]*. $body) =>
    bind (xs.toList.map (·.getId) ++ ts.toList.map timeName) body
  | `(tamConseq| Ex $xs:ident*. $body) => bind (xs.toList.map (·.getId)) body
  | _ => pure (scope, block, stx, next)

/-- The subformula `stx` as written, on one line. -/
def oneLine (stx : Syntax) : String :=
  let s := ((stx.getSubstring? (withLeading := false) (withTrailing := false)).map
    (·.toString)).getD (toString stx)
  let s := s.map fun c => if c.isWhitespace then ' ' else c
  " ".intercalate ((s.splitOn " ").filter (!·.isEmpty))

/-- **Reject a consequent with an unguarded quantifier**, as Tamarin does (`formulaToGuarded`,
which checks every subformula): the variables of a block of `Ex` must be guarded by the conjuncts
of its body, and the timepoint of an `All #k. hyp ==> body` by the conjuncts of `hyp`, as the
prefix's are by the antecedent's (`checkGuarded`); and so on in every conjunct that is no guard,
and in `body`, under every connective and `not`.  This is `TraceFormula.guardedB` on the formula
the consequent elaborates to, read on its syntax so that the error names the variables.  `scope`
holds the binders of the formula around `stx`, and `next` is the next free id. -/
partial def checkConseqGuarded (scope : Scope) (next : Nat) (stx : Syntax) : MacroM Unit := do
  let fail (binders : List (Name × Nat)) (ug : List Nat) : MacroM Unit :=
    Macro.throwErrorAt stx s!"unguarded variable(s) {unguardedNames binders ug} in the \
      subformula `{oneLine stx}`: as in Tamarin (`formulaToGuarded`), a variable an `Ex` \
      binds must occur in an action among the conjuncts of its body, and a timepoint an `All` \
      binds in an action among the conjuncts of its antecedent, or be fixed by an equality among \
      them whose other side is guarded"
  match stx with
  | `(tamConseq| ($c)) => checkConseqGuarded scope next c
  | `(tamConseq| not $c) => checkConseqGuarded scope next c
  | `(tamConseq| $a & $b) | `(tamConseq| $a | $b) => do
    checkConseqGuarded scope next a
    checkConseqGuarded scope next b
  | `(tamConseq| All #$k. $hyp ==> $body) => do
    let binders := [(timeName k, next)]
    let scope := binders ++ scope
    let (ug, rest) ← blockUnguarded scope [next] hyp
    unless ug.isEmpty do fail binders ug
    for r in rest do checkConseqGuarded scope (next + 1) r
    checkConseqGuarded scope (next + 1) body
  | _ =>
    let (scope, binders, body, next) ← exBlock scope [] next stx
    unless binders.isEmpty do
      let (ug, rest) ← blockUnguarded scope (binders.map (·.2)) body
      unless ug.isEmpty do fail binders ug
      for r in rest do checkConseqGuarded scope next r

/-! # Stated against the textbook attacker, modulo the registry's equations

The surface grammar, elaborated into a `TraceFormula` and stated as
`ModuloTheory.Holds registry.textbook φ` — against the attacker that applies every function
symbol, in the semantics over `E`-classes, in which no normalizer occurs.
`TextbookAttacker.holds_iff` bridges it to the checker's statement, and the tactic front-ends take
this shape. -/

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
    | "KD" => Macro.throwErrorAt stx "`KD` is no action: no rule logs it, as in Tamarin, \
        so `KD(t) @ #i` holds at no position; write the formula without it"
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

/-! ## Lemmas on `KU` and `KD`

`KU` and `KD` are the attacker's facts as Tamarin's solver splits its knowledge, which Tamarin
evaluates over its normal dependency graphs; `KU(t) @ #i` is the action of a step that concludes
`KU(t)`.  No lemma on them is stated against the textbook attacker: `tamarinProperty` refuses one,
and says where to state it, and the `.spthy` reader states one only on the layer the command names
(`tamarin_theory_file "f.spthy" restating_non_redundant [l]`, or `restating [l]` for every trace).
-/

/-- The atoms on `KU` of a surface formula.  (One on `KD` is an error of its own:
`elabTamActionPat`.) -/
partial def kuActions (stx : Syntax) : MacroM (Array Syntax) := do
  let here : Array Syntax ← match stx with
    | `(tamAction| $f:ident($_:tamTerm,*)) =>
      pure (if f.getId.toString == "KU" then #[stx] else #[])
    | _ => pure #[]
  stx.getArgs.foldlM (fun acc a => return acc ++ (← kuActions a)) here

/-! ## The surface -/

/-- `tamarinFormula All x⃗ #i⃗. hyp ==> conseq` — the property as a `TraceFormula`. -/
syntax (name := tamarinFormulaTerm)
  "tamarinFormula "
  "All " ident+ ("#" ident)+ ". "
  tamHyp " ==> "
  tamConseq : term

/-- `tamarinProperty …` — the property **against the textbook attacker, modulo the registry's
equations**, stated as `ModuloTheory.Holds registry.textbook φ`: against the attacker of the
message deduction rules of Tamarin's publications, which applies every function symbol,
destructors included, and quantified over `E`-classes of traces, with no normalizer anywhere in
it.  This is what a
protocol's security lemmas say.  A formula that mentions `KU` is an error that says where such a
lemma is stated: written out, with the formula from `tamarinFormula` (see the module
documentation).  `KD` is no action, and an error too. -/
syntax (name := tamarinPropertyTerm)
  "tamarinProperty "
  "All " ident+ ("#" ident)+ ". "
  tamHyp " ==> "
  tamConseq : term

/-- Build the closed formula for an `All x⃗ #i⃗. hyp ==> conseq` property, after checking that
it is guarded, as Tamarin asks of every lemma: the prefix (`checkGuarded`) and every quantifier of
the consequent (`checkConseqGuarded`). -/
def buildFormula (vars : Array (TSyntax `ident)) (times : Array (TSyntax `ident))
    (hyp conseq : Syntax) : MacroM (TSyntax `term) := do
  checkGuarded vars.toList times.toList hyp
  checkConseqGuarded (vars.toList.map (·.getId) ++ times.toList.map timeName).zipIdx
    (vars.size + times.size) conseq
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

/-! ## Arities

An action or a function symbol applied to another number of arguments than its arity elaborates,
since `GActionPattern` and `GTermPattern` do not enforce arities.  Such an atom matches no action
of a trace, so the lemma would hold vacuously.  So the two elaborators check every application
against the signature's `actionArity` and `funArity`, as Tamarin does: its parser rejects a
function symbol applied to another number of arguments (`lookupArity` and `naryOpApp`,
`lib/theory/src/Theory/Text/Parser/Term.hs:61–99`), and its wellformedness check reports an action
of a lemma used with another arity than in the rules (`factUsage`,
`lib/theory/src/Theory/Tools/Wellformedness.hs:712–763`, whose facts include the lemmas', line
678).  The `.spthy` reader checks the same against its own tables (`genTerm`, `genFml`). -/

/-- An application in a surface formula: the syntax to report at, the symbol as the elaboration
names it, whether it is an action (else a function symbol), and its number of arguments. -/
structure TamApp where
  ref : Syntax
  sym : Name
  action : Bool
  args : Nat

/-- The applications of a surface formula: every action but the attacker's `K` and `KU`, whose
one argument the elaboration checks, and every function application, a tuple `⟨a, b⟩` as one of
`pair`. -/
partial def tamApps (stx : Syntax) : MacroM (Array TamApp) := do
  let here : Array TamApp ← match stx with
    | `(tamAction| $f:ident($args:tamTerm,*)) =>
      let name := f.getId.toString
      pure (if name == "K" || name == "KU" then #[]
        else #[{ ref := f, sym := Name.mkSimple name, action := true, args := args.getElems.size }])
    | `(tamTerm| $f:ident($args:tamTerm,*)) =>
      pure #[{ ref := f, sym := f.getId, action := false, args := args.getElems.size }]
    | `(tamTerm| ⟨$_:tamTerm, $_:tamTerm⟩) =>
      pure #[{ ref := stx, sym := `pair, action := false, args := 2 }]
    | _ => pure #[]
  stx.getArgs.foldlM (fun acc a => return acc ++ (← tamApps a)) here

open Lean.Elab Lean.Elab.Term Lean.Meta in
/-- **Check every application against the arities of the signature `sig`** (a
`GProtocolSignature`): the symbol's `actionArity` or `funArity`, computed by the kernel, must be
its number of arguments.  A symbol that does not elaborate is skipped: the formula's elaboration
reports it. -/
def checkArities (sig : Expr) (apps : Array TamApp) : TermElabM Unit := do
  let sigA := mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig
  let sigT := mkApp (mkConst ``GActionSignature.toGTermSignature) sigA
  for app in apps do
    let (symTy, arityOf, what) := if app.action then
        (mkApp (mkConst ``GActionSignature.ActionSym) sigA,
          mkApp (mkConst ``GActionSignature.actionArity) sigA, "an action")
      else (mkApp (mkConst ``GTermSignature.FunSym) sigT,
          mkApp (mkConst ``GTermSignature.funArity) sigT, "a function symbol")
    let saved ← saveState
    let sym? ← try
        some <$> (withoutErrToSorry <| withSynthesize <|
          elabTermEnsuringType (mkDotIdent app.sym) symTy)
      catch _ => saved.restore; pure none
    let some sym := sym? | continue
    let arity ← instantiateMVars (mkApp arityOf sym)
    let n? ← match Kernel.whnf (← getEnv) (← getLCtx) arity with
      | .ok (.lit (.natVal n)) => pure (some n)
      | .ok v => (evalNat v).run
      | .error _ => pure none
    let some n := n? | throwErrorAt app.ref "cannot compute the arity of `{app.sym}`, so the \
      number of its arguments cannot be checked"
    unless n == app.args do
      throwErrorAt app.ref "`{app.sym}` is {what} of arity {n}, applied here to {app.args} \
        argument(s){if app.action then ": an action atom with another number of arguments \
        matches no action of a trace, so the lemma would hold vacuously (Tamarin's \
        wellformedness check reports it)" else " (Tamarin's parser rejects this)"}"

open Lean.Elab Lean.Elab.Term Lean.Meta in
/-- The `GProtocolSignature` of a `TraceFormula` type, if it is known. -/
def traceFormulaSig? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOfArity ``TraceFormula 1 && !ty.appArg!.hasMVar then return some ty.appArg!
  return none

open Lean.Elab Lean.Elab.Term Lean.Meta in
/-- `tamarinFormula …`: the formula, with its arities checked against the signature of the
expected type, `TraceFormula Sig`. -/
@[term_elab tamarinFormulaTerm] def elabTamarinFormula : TermElab := fun stx expectedType? =>
  match stx with
  | `(tamarinFormula All $vars* $[#$times]*. $hyp:tamHyp ==> $conseq:tamConseq) => do
    -- the symbols are resolved against the expected type, `TraceFormula Sig`
    if let some ty := expectedType? then
      if (← instantiateMVars ty).hasMVar then tryPostpone
    else tryPostpone
    let φ ← liftMacroM <| buildFormula vars times hyp conseq
    let e ← withSynthesize <| elabTermEnsuringType φ expectedType?
    let apps ← liftMacroM <| tamApps (mkNullNode #[hyp.raw, conseq.raw])
    unless apps.isEmpty do
      let some sig ← traceFormulaSig? (← inferType e)
        | throwError "tamarinFormula: the signature is not known here, so the arities cannot \
            be checked: give the expected type `TraceFormula Sig`"
      checkArities sig apps
    return e
  | _ => throwUnsupportedSyntax

open Lean.Elab Lean.Elab.Term Lean.Meta in
/-- `tamarinProperty …`: the statement, with its arities checked against the signature of
`registry`. -/
@[term_elab tamarinPropertyTerm] def elabTamarinProperty : TermElab := fun stx expectedType? =>
  match stx with
  | `(tamarinProperty All $vars* $[#$times]*. $hyp:tamHyp ==> $conseq:tamConseq) => do
    -- no lemma on `KU` against the textbook attacker: where to state one
    if let some ref := (← liftMacroM <| kuActions (mkNullNode #[hyp.raw, conseq.raw]))[0]? then
      throwErrorAt ref "tamarinProperty: the property mentions `KU`, the attacker's knowledge as \
        Tamarin's solver splits it, which Tamarin evaluates over its normal dependency graphs, \
        and `tamarinProperty` states a lemma against the textbook attacker only.  State it with \
        the formula from `tamarinFormula`, over the model's non-redundant traces, Tamarin's reading \
        (`ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`), or over every trace of \
        the registry's attacker (`ModuloTheory.Holds registry (tamarinFormula …)`)"
    let φ ← liftMacroM <| buildFormula vars times hyp conseq
    -- the model's statement, where `registry` is the registry of a model the frontend generated
    -- (`NAME.registry`, next to `NAME.model`) and the model has no restrictions; else the
    -- statement over the textbook registry, over every trace
    let env ← getEnv
    let model? ← try
        let reg ← instantiateMVars (← withoutErrToSorry (elabTerm (mkIdent `registry) none))
        let some m := reg.constName?.bind fun n =>
            let m := n.getPrefix ++ `model
            if n.getString! == "registry" && env.contains m then some m else none
          | pure none
        let rs ← withoutErrToSorry <| elabTerm (← `($(mkCIdent m).restrictions)) none
        pure <| if (← whnf (← instantiateMVars rs)).isAppOf ``List.nil then some m else none
      catch _ => pure none
    let stx ← match model? with
      | some m => `($(mkCIdent `Tamalean.Spec.Model.Holds)
          ($(mkCIdent `Tamalean.Spec.DYModel.toModel) $(mkCIdent m)) $φ)
      | none => `($(mkCIdent `Tamalean.Core.ModuloTheory.Holds)
          ($(mkCIdent `Tamalean.Core.GRuleRegistry.textbook)
            $(mkIdent `registry)) $φ)
    let e ← elabTerm stx expectedType?
    let apps ← liftMacroM <| tamApps (mkNullNode #[hyp.raw, conseq.raw])
    unless apps.isEmpty do
      -- the signature of `registry`, which the statement elaborated
      let reg ← elabTerm (mkIdent `registry) none
      let regTy ← whnfR (← instantiateMVars (← inferType reg))
      unless regTy.isAppOfArity ``GRuleRegistry 1 && !regTy.appArg!.hasMVar do
        throwError "tamarinProperty: `registry` is no `GRuleRegistry` of a known signature, so \
          the arities cannot be checked"
      checkArities regTy.appArg! apps
    return e
  | _ => throwUnsupportedSyntax


end Tamalean.Core
