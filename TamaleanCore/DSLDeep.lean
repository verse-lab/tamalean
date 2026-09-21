import TamaleanCore.DSL
import TamaleanCore.ModuloTheory

/-!
# The property DSL, stated modulo the registry's equations

`DSL.lean` elaborates `tamarinProperty …` into a *shallow* `Prop` over normalized traces:
`registry.forallTraces fun dt => …`, whose meaning is fixed by `registry.theory`, a
normalizer.  This module elaborates the same surface syntax into a **`TraceFormula`** and
states

    ModuloTheory.Holds registry φ    -- `TraceFormula.HoldsE registry.rules E φ`

with `E` the registry's `ModuloTheory` instance: the semantics over `E`-classes, in which no
normalizer occurs.  The two are equivalent exactly when the registry's normalizer is
faithful to `E` (`ModuloTheory.holds_iff`), which is what the tactics rewrite with before
running the refutation pipeline.

The surface syntax is unchanged — a lemma reads the same, and now says what it should.
-/

namespace TamaleanCore.Frontend

open Lean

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
    | "Fresh" =>
      match es with
      | #[t] => `(GActionPattern.Fresh $t)
      | _ => Macro.throwErrorAt stx "Fresh takes exactly one argument"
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

/-- `tamarinPropertyE …` — the property **modulo the registry's equations**. -/
syntax (name := tamarinPropertyETerm)
  "tamarinPropertyE "
  "All " ident+ ("#" ident)+ ". "
  tamHyp " ==> "
  tamConseq : term

/-- Build the closed formula for an `All x⃗ #i⃗. hyp ==> conseq` property. -/
def buildFormula (vars : Array (TSyntax `ident)) (times : Array (TSyntax `ident))
    (hyp conseq : Syntax) : MacroM (TSyntax `term) := do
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

macro_rules (kind := tamarinPropertyETerm)
  | `(tamarinPropertyE All $vars* $[#$times]*. $hyp:tamHyp ==> $conseq:tamConseq) => do
    let φ ← buildFormula vars times hyp conseq
    `(ModuloTheory.Holds $(mkIdent `registry) $φ)

end TamaleanCore.Frontend
