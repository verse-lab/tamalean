import TamaleanMinimal.BackwardSearchServer

/-!
# Tamarin-Style DSL for Lemma Definitions

Provides custom syntax for defining Tamarin-style security protocol lemmas.
Generates `TamarinLemma` definitions with `actionGoal`-based initial states.

## Usage

```lean
tamarinLemma running_implies_fresh :
  All I R n #i.
  Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==>
  Ex #j. Fresh(n) @ #j
```
-/

-- ============================================================================
-- Syntax Categories
-- ============================================================================

declare_syntax_cat tamTerm
syntax ident : tamTerm
syntax str : tamTerm
syntax "⟨" tamTerm ", " tamTerm "⟩" : tamTerm
syntax "h(" tamTerm ")" : tamTerm
syntax "senc(" tamTerm ", " tamTerm ")" : tamTerm

declare_syntax_cat tamAction
syntax "Fresh(" tamTerm ")" : tamAction
syntax "Running(" tamTerm ", " tamTerm ", " tamTerm ")" : tamAction
syntax "Commit(" tamTerm ", " tamTerm ", " tamTerm ")" : tamAction
syntax "Secret(" tamTerm ", " tamTerm ", " tamTerm ")" : tamAction
syntax "Honest(" tamTerm ")" : tamAction
syntax "K(" tamTerm ")" : tamAction
syntax "Reveal(" tamTerm ")" : tamAction
syntax "Register(" tamTerm ", " tamTerm ", " tamTerm ")" : tamAction

-- ============================================================================
-- Command Syntax
-- ============================================================================

syntax (name := tamarinLemmaCmd)
  "tamarinLemma " ident " : "
  "All " ident+ "#" ident ". "
  tamAction " @ " "#" ident " ==> "
  "Ex " "#" ident ". " tamAction " @ " "#" ident : command

-- ============================================================================
-- Elaboration Helpers
-- ============================================================================

open Lean in
/-- Convert a tamTerm syntax node to Lean term syntax for the `Term` type. -/
private partial def tamTermToSyntax (stx : Syntax) (varMap : List (Name × Nat))
    : MacroM (TSyntax `term) := do
  match stx with
  | `(tamTerm| $x:ident) =>
    let name := x.getId
    match varMap.find? (·.1 == name) with
    | some (_, idx) =>
      let idxLit := Syntax.mkNumLit (toString idx)
      `(Term.Fresh $idxLit)
    | none => Macro.throwErrorAt stx s!"Unknown variable '{name}'"
  | `(tamTerm| $s:str) =>
    `(Term.Const $s)
  | `(tamTerm| ⟨$a, $b⟩) => do
    let ea ← tamTermToSyntax a varMap
    let eb ← tamTermToSyntax b varMap
    `(Term.Pair $ea $eb)
  | `(tamTerm| h($a)) => do
    let ea ← tamTermToSyntax a varMap
    `(Term.Hash $ea)
  | `(tamTerm| senc($a, $b)) => do
    let ea ← tamTermToSyntax a varMap
    let eb ← tamTermToSyntax b varMap
    `(Term.SEnc $ea $eb)
  | _ => Macro.throwErrorAt stx "Unsupported term syntax"

open Lean in
/-- Convert a tamTerm to a TermVar.concrete syntax. -/
private partial def tamTermToTermVarSyntax (stx : Syntax) (varMap : List (Name × Nat))
    : MacroM (TSyntax `term) := do
  let t ← tamTermToSyntax stx varMap
  `(TermVar.concrete $t)

open Lean in
/-- Convert a tamAction to ActionFactPattern syntax. -/
private def tamActionToAFPSyntax (stx : Syntax) (varMap : List (Name × Nat))
    : MacroM (TSyntax `term) := do
  match stx with
  | `(tamAction| Fresh($t)) => do
    let et ← tamTermToTermVarSyntax t varMap
    `(ActionFactPattern.Fresh $et)
  | `(tamAction| Running($a, $b, $c)) => do
    let ea ← tamTermToTermVarSyntax a varMap
    let eb ← tamTermToTermVarSyntax b varMap
    let ec ← tamTermToTermVarSyntax c varMap
    `(ActionFactPattern.Running $ea $eb $ec)
  | `(tamAction| Commit($a, $b, $c)) => do
    let ea ← tamTermToTermVarSyntax a varMap
    let eb ← tamTermToTermVarSyntax b varMap
    let ec ← tamTermToTermVarSyntax c varMap
    `(ActionFactPattern.Commit $ea $eb $ec)
  | `(tamAction| Secret($a, $b, $c)) => do
    let ea ← tamTermToTermVarSyntax a varMap
    let eb ← tamTermToTermVarSyntax b varMap
    let ec ← tamTermToTermVarSyntax c varMap
    `(ActionFactPattern.Secret $ea $eb $ec)
  | `(tamAction| Honest($t)) => do
    let et ← tamTermToTermVarSyntax t varMap
    `(ActionFactPattern.Honest $et)
  | `(tamAction| K($t)) => do
    let et ← tamTermToTermVarSyntax t varMap
    `(ActionFactPattern.K $et)
  | `(tamAction| Reveal($t)) => do
    let et ← tamTermToTermVarSyntax t varMap
    `(ActionFactPattern.Reveal $et)
  | `(tamAction| Register($a, $b, $c)) => do
    let ea ← tamTermToTermVarSyntax a varMap
    let eb ← tamTermToTermVarSyntax b varMap
    let ec ← tamTermToTermVarSyntax c varMap
    `(ActionFactPattern.Register $ea $eb $ec)
  | _ => Macro.throwErrorAt stx "Unsupported action fact syntax"

open Lean in
/-- Convert a tamAction to ActionFact syntax (raw Terms, not TermVars). -/
private def tamActionToAFSyntax (stx : Syntax) (varMap : List (Name × Nat))
    : MacroM (TSyntax `term) := do
  match stx with
  | `(tamAction| Fresh($t)) => do
    let et ← tamTermToSyntax t varMap
    `(ActionFact.Fresh $et)
  | `(tamAction| Running($a, $b, $c)) => do
    let ea ← tamTermToSyntax a varMap
    let eb ← tamTermToSyntax b varMap
    let ec ← tamTermToSyntax c varMap
    `(ActionFact.Running $ea $eb $ec)
  | `(tamAction| Commit($a, $b, $c)) => do
    let ea ← tamTermToSyntax a varMap
    let eb ← tamTermToSyntax b varMap
    let ec ← tamTermToSyntax c varMap
    `(ActionFact.Commit $ea $eb $ec)
  | `(tamAction| Secret($a, $b, $c)) => do
    let ea ← tamTermToSyntax a varMap
    let eb ← tamTermToSyntax b varMap
    let ec ← tamTermToSyntax c varMap
    `(ActionFact.Secret $ea $eb $ec)
  | `(tamAction| Honest($t)) => do
    let et ← tamTermToSyntax t varMap
    `(ActionFact.Honest $et)
  | `(tamAction| K($t)) => do
    let et ← tamTermToSyntax t varMap
    `(ActionFact.K $et)
  | `(tamAction| Reveal($t)) => do
    let et ← tamTermToSyntax t varMap
    `(ActionFact.Reveal $et)
  | `(tamAction| Register($a, $b, $c)) => do
    let ea ← tamTermToSyntax a varMap
    let eb ← tamTermToSyntax b varMap
    let ec ← tamTermToSyntax c varMap
    `(ActionFact.Register $ea $eb $ec)
  | _ => Macro.throwErrorAt stx "Unsupported action fact syntax"

-- ============================================================================
-- Command Elaborator
-- ============================================================================

private def enumerate (xs : List α) (start : Nat := 0) : List (α × Nat) :=
  match xs with
  | [] => []
  | x :: rest => (x, start) :: enumerate rest (start + 1)

open Lean Elab Command in
@[command_elab tamarinLemmaCmd]
def elabTamarinLemma : CommandElab := fun stx => do
  match stx with
  | `(tamarinLemma $name : All $vars* #$idxAnte. $ante @ #$_idxAnteRef ==> Ex #$idxCons. $cons @ #$_idxConsRef) => do
    let lemmaName := name.getId
    let varList := vars.toList.map (·.getId)
    let varMap : List (Name × Nat) := enumerate varList
    -- Generate ActionFactPattern syntax for goals and constraints
    let anteAFPStx ← liftMacroM <| tamActionToAFPSyntax ante varMap
    let consAFPStx ← liftMacroM <| tamActionToAFPSyntax cons varMap
    -- Generate ActionFact syntax for the semantic constraint
    let anteAFStx ← liftMacroM <| tamActionToAFSyntax ante varMap
    let consAFStx ← liftMacroM <| tamActionToAFSyntax cons varMap
    -- Build varNames syntax: [(Term.Fresh 0, "I"), ...]
    let varNamePairs ← liftMacroM <| varMap.mapM fun (n, idx) => do
      let idxLit := Lean.Syntax.mkNumLit (toString idx)
      let nameStr := Lean.Syntax.mkStrLit (toString n)
      `((Term.Fresh $idxLit, $nameStr))
    let varNamePairsArr := varNamePairs.toArray
    -- Description string
    let varNamesStr := " ".intercalate (varList.map toString)
    let descStr := s!"∀ {varNamesStr} #{idxAnte.getId}. {ante} @ #{idxAnte.getId} ==> ∃ #{idxCons.getId}. {cons} @ #{idxCons.getId}"
    let nameStr := Lean.Syntax.mkStrLit (toString lemmaName)
    let descStx := Lean.Syntax.mkStrLit descStr
    -- Generate the def command
    let cmd ← `(
      def $name : TamarinLemma := {
        name := $nameStr
        description := $descStx
        initState := @BackwardSearchState.mk MinimalProtocol
          (fun (dt : @DetailedTrace MinimalProtocol) (_tv : TermValuation) =>
            (¬∃ j, @detailedAtIdx MinimalProtocol dt ($consAFStx) j) ∧
            @detailedAtIdx MinimalProtocol dt ($anteAFStx) 0)
          [BackwardSearchGoal.actionGoal ($anteAFPStx) (IndexVar.concrete 0)]
          []
          [ActionExistenceConstraint.notExists ($consAFPStx)]
          ⟨0⟩ ⟨0⟩
        varNames := [$[$varNamePairsArr],*]
      })
    elabCommand cmd
  | _ => throwError "Invalid tamarinLemma syntax"

-- ============================================================================
-- Lemma Definitions
-- ============================================================================

tamarinLemma running_implies_fresh :
  All I R n #i.
  Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==>
  Ex #j. Fresh(n) @ #j

-- ============================================================================
-- Lemma Registry
-- ============================================================================

def minimalPSKLemmaRegistryDSL : List TamarinLemma :=
  [running_implies_fresh]
