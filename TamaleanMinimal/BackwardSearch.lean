/-
  Clean Backward Search Algorithm

  A fresh implementation focusing on:
  - Understandable: Clear separation of concerns
  - Extensible: Easy to add new rules and sources
  - Flexible: Supports interactive step-by-step exploration
  - Certification-ready: Designed to generate Lean proofs (future)
-/

import TamaleanMinimal.BackwardSolverCore

-- ============================================================================
-- Clean Backward Search Algorithm
--
-- This module provides a step-by-step backward search with:
-- - Idempotent substitution (no cycles, occurs check enforced)
-- - Separated global context (counters) from branch-local state
-- - Explicit choice enumeration for interactive exploration
-- ============================================================================

namespace BackwardSearch

-- ============================================================================
-- Core Type Aliases
-- ============================================================================

-- MetaVarId and FreshId are imported from BackwardSolverGeneric

/-- Goal identifier (distinct from MetaVarId) -/
structure GoalId where
  id : Nat
  deriving DecidableEq, Repr, Hashable, BEq

namespace GoalId
instance : Inhabited GoalId := ⟨⟨0⟩⟩
instance : ToString GoalId := ⟨fun g => s!"{g.id}"⟩
end GoalId

-- ============================================================================
-- Idempotent Substitution
-- ============================================================================

/-- A substitution mapping metavariables to terms.
    Invariant: After any operation, applying the substitution twice gives the same
    result as applying it once (idempotence). This is maintained by:
    1. Occurs check before every binding
    2. When adding ?n → t, updating all existing bindings to eliminate ?n -/
structure Subst where
  bindings : List (MetaVarId × SymTerm)
  deriving Repr, Inhabited

namespace Subst

def empty : Subst := { bindings := [] }

def lookup (σ : Subst) (n : MetaVarId) : Option SymTerm :=
  σ.bindings.lookup n

/-- Check if metavar n occurs in term t -/
def occursIn (n : MetaVarId) : SymTerm → Bool
  | .metaVar m => n == m
  | .fresh _ => false
  | .const _ => false
  | .hash t => occursIn n t
  | .senc m k => occursIn n m || occursIn n k
  | .pair x y => occursIn n x || occursIn n y

/-- Substitute metavar n with term s in term t -/
def substVar (n : MetaVarId) (s : SymTerm) : SymTerm → SymTerm
  | .metaVar m => if m == n then s else .metaVar m
  | .fresh f => .fresh f
  | .const c => .const c
  | .hash t => .hash (substVar n s t)
  | .senc m k => .senc (substVar n s m) (substVar n s k)
  | .pair x y => .pair (substVar n s x) (substVar n s y)

/-- Apply substitution to a term (single pass - idempotent by construction) -/
def apply (σ : Subst) : SymTerm → SymTerm
  | .metaVar n => σ.lookup n |>.getD (.metaVar n)
  | .fresh f => .fresh f
  | .const c => .const c
  | .hash t => .hash (apply σ t)
  | .senc m k => .senc (apply σ m) (apply σ k)
  | .pair x y => .pair (apply σ x) (apply σ y)

/-- Extend substitution with a new binding ?n → t.
    Returns none if occurs check fails.
    Maintains idempotence by updating all existing bindings. -/
def extend (σ : Subst) (n : MetaVarId) (t : SymTerm) : Option Subst :=
  -- 1. Occurs check: fail if n appears in t
  if occursIn n t then none
  else
    -- 2. Apply current substitution to t
    let t' := apply σ t
    -- 3. Check occurs again after applying σ (could introduce cycle)
    if occursIn n t' then none
    else
      -- 4. Update all existing bindings to substitute n → t'
      let bindings' := σ.bindings.map fun (m, s) => (m, substVar n t' s)
      -- 5. Add the new binding
      some { bindings := (n, t') :: bindings' }

/-- Compose two substitutions: apply σ2 after σ1.
    Returns none if any occurs check fails. -/
def compose (σ1 σ2 : Subst) : Option Subst :=
  σ2.bindings.foldlM (fun acc (n, t) => acc.extend n t) σ1

/-- Check if a term is ground (no metavariables) -/
def isGround : SymTerm → Bool
  | .metaVar _ => false
  | .fresh _ => true
  | .const _ => true
  | .hash t => isGround t
  | .senc m k => isGround m && isGround k
  | .pair x y => isGround x && isGround y

end Subst

-- ============================================================================
-- Goals
-- ============================================================================

/-- What we're trying to find a source for -/
inductive GoalContent where
  | fact : SymTamarinFact → GoalContent    -- Need a rule that produces this fact
  | action : SymActionFact → GoalContent   -- Need a rule that emits this action
  deriving Repr, BEq

/-- A goal with a unique identifier -/
structure Goal where
  id : GoalId
  content : GoalContent
  deriving Repr

namespace Goal

def applySubst (σ : Subst) (g : Goal) : Goal :=
  { g with content := match g.content with
    | .fact f => .fact (f.applySubst σ.bindings)
    | .action a => .action (a.applySubst σ.bindings) }

end Goal

-- ============================================================================
-- Constraints
-- ============================================================================

/-- A constraint that must hold for the branch to be valid -/
inductive Constraint where
  | termFresh : MetaVarId → Constraint     -- ?n must resolve to a fresh value
  | termConst : MetaVarId → Constraint     -- ?n must resolve to a constant
  | notEqual : SymTerm → SymTerm → Constraint  -- t1 ≠ t2
  | forbidden : ForbiddenClause → Constraint   -- Negated security property
  deriving Repr, Inhabited

-- ============================================================================
-- Rule Application
-- ============================================================================

/-- A specific way to resolve a goal.
    The same rule name may appear multiple times with different instantiations. -/
structure RuleApplication where
  ruleName : String
  instantiation : Subst              -- Variable bindings for this application
  newGoals : List GoalContent        -- Goals this creates
  newConstraints : List Constraint   -- Constraints this adds
  frClaims : List SymTerm            -- Fresh values claimed
  emittedActions : List SymActionFact -- Actions added to trace
  /-- If set, applying this rule would cause an Fr linearity violation. -/
  frConflict : Option FrConflictInfo := none
  deriving Repr

-- ============================================================================
-- Proof State
-- ============================================================================

/-- Global context shared across all branches -/
structure GlobalCtx where
  nextMeta : MetaVarId      -- Fresh metavar counter
  nextGoalId : GoalId       -- Fresh goal ID counter
  deriving Repr, Inhabited

namespace GlobalCtx

def init : GlobalCtx := { nextMeta := MetaVarId.zero, nextGoalId := ⟨0⟩ }

def freshMeta (ctx : GlobalCtx) : (MetaVarId × GlobalCtx) :=
  (ctx.nextMeta, { ctx with nextMeta := ctx.nextMeta.succ })

def freshGoalId (ctx : GlobalCtx) : (GoalId × GlobalCtx) :=
  (ctx.nextGoalId, { ctx with nextGoalId := ⟨ctx.nextGoalId.id + 1⟩ })

/-- Allocate goal IDs for a list of goal contents -/
def allocateGoals (ctx : GlobalCtx) (contents : List GoalContent) : (List Goal × GlobalCtx) :=
  contents.foldl (fun (acc, ctx') content =>
    let (id, ctx'') := ctx'.freshGoalId
    (acc ++ [{ id := id, content := content }], ctx'')
  ) ([], ctx)

end GlobalCtx

/-- Branch-specific proof state -/
structure ProofState where
  goals : List Goal                         -- Open goals to resolve
  subst : Subst                             -- Current variable bindings (idempotent)
  constraints : List Constraint             -- All constraints
  /-- Fr linearity tracking: (term, goalId, ruleName, ruleIndex)
      ruleIndex is the path position (#N in visualization) where Fr was claimed -/
  frClaims : List (SymTerm × GoalId × String × Nat)
  trace : List (SymActionFact × GoalId)     -- Actions on trace
  resolvedGoals : List Goal                 -- Goals we've already resolved
  deriving Repr

namespace ProofState

def init : ProofState := {
  goals := []
  subst := Subst.empty
  constraints := []
  frClaims := []
  trace := []
  resolvedGoals := []
}

end ProofState

-- ============================================================================
-- Available Choices
-- ============================================================================

/-- What we show the user: the current goal and all ways to resolve it -/
structure AvailableChoices where
  goal : Goal
  applications : List RuleApplication
  deriving Repr

-- ============================================================================
-- Step Result
-- ============================================================================

/-- Result of applying a rule -/
inductive StepResult where
  | ok : GlobalCtx → ProofState → StepResult
  | done : GlobalCtx → ProofState → StepResult  -- No more goals
  | noSource : Goal → StepResult                 -- No source for this goal
  deriving Repr

-- ============================================================================
-- Unification
-- ============================================================================

/-- Unify two terms, extending the substitution -/
partial def unify (t1 t2 : SymTerm) (σ : Subst) : Option Subst :=
  let t1' := σ.apply t1
  let t2' := σ.apply t2
  match t1', t2' with
  | .metaVar n, .metaVar m =>
    if n == m then some σ
    else σ.extend n (.metaVar m)
  | .metaVar n, t => σ.extend n t
  | t, .metaVar n => σ.extend n t
  | .fresh n, .fresh m => if n == m then some σ else none
  | .const s, .const t => if s == t then some σ else none
  | .hash t1, .hash t2 => unify t1 t2 σ
  | .senc m1 k1, .senc m2 k2 =>
    match unify m1 m2 σ with
    | some σ' => unify k1 k2 σ'
    | none => none
  | .pair x1 y1, .pair x2 y2 =>
    match unify x1 x2 σ with
    | some σ' => unify y1 y2 σ'
    | none => none
  | _, _ => none

/-- Unify two facts -/
def unifyFact (f1 f2 : SymTamarinFact) (σ : Subst) : Option Subst :=
  match f1, f2 with
  | .In t1, .In t2 => unify t1 t2 σ
  | .Out t1, .Out t2 => unify t1 t2 σ
  | .Fr t1, .Fr t2 => unify t1 t2 σ
  | .KD t1, .KD t2 => unify t1 t2 σ
  | .KU t1, .KU t2 => unify t1 t2 σ
  | .Ext n1 ts1, .Ext n2 ts2 =>
    if n1 == n2 && ts1.length == ts2.length then
      (ts1.zip ts2).foldlM (fun σ' (t1, t2) => unify t1 t2 σ') σ
    else none
  | _, _ => none

/-- Unify two actions -/
def unifyAction (a1 a2 : SymActionFact) (σ : Subst) : Option Subst :=
  match a1, a2 with
  | .Fresh t1, .Fresh t2 => unify t1 t2 σ
  | .K t1, .K t2 => unify t1 t2 σ
  | .KU t1, .KU t2 => unify t1 t2 σ
  | .Ext n1 ts1, .Ext n2 ts2 =>
    if n1 == n2 && ts1.length == ts2.length then
      (ts1.zip ts2).foldlM (fun σ' (t1, t2) => unify t1 t2 σ') σ
    else none
  | _, _ => none

-- ============================================================================
-- Source Enumeration (simplified - will be expanded)
-- ============================================================================

/-- Generate fresh metavariables for a term pattern -/
def freshenTerm (t : SymTerm) (ctx : GlobalCtx) (varMap : List (MetaVarId × MetaVarId))
    : (SymTerm × GlobalCtx × List (MetaVarId × MetaVarId)) :=
  match t with
  | .metaVar n =>
    match varMap.find? (·.1 == n) with
    | some (_, m) => (.metaVar m, ctx, varMap)
    | none =>
      let (m, ctx') := ctx.freshMeta
      (.metaVar m, ctx', (n, m) :: varMap)
  | .fresh f => (.fresh f, ctx, varMap)
  | .const c => (.const c, ctx, varMap)
  | .hash t =>
    let (t', ctx', varMap') := freshenTerm t ctx varMap
    (.hash t', ctx', varMap')
  | .senc m k =>
    let (m', ctx', varMap') := freshenTerm m ctx varMap
    let (k', ctx'', varMap'') := freshenTerm k ctx' varMap'
    (.senc m' k', ctx'', varMap'')
  | .pair x y =>
    let (x', ctx', varMap') := freshenTerm x ctx varMap
    let (y', ctx'', varMap'') := freshenTerm y ctx' varMap'
    (.pair x' y', ctx'', varMap'')

/-- Enumerate sources for a KU goal (simplified Dolev-Yao) -/
def enumerateKUSources (t : SymTerm) (state : ProofState) (ctx : GlobalCtx)
    : List (RuleApplication × GlobalCtx) :=
  let t' := state.subst.apply t
  match t' with
  -- If it's a pair, we can decompose
  | .pair x y =>
    let app : RuleApplication := {
      ruleName := "ku_pair"
      instantiation := Subst.empty
      newGoals := [.action (.KU x), .action (.KU y)]
      newConstraints := []
      frClaims := []
      emittedActions := []
    }
    [(app, ctx)]
  -- If it's senc, we need the key
  | .senc m k =>
    let app : RuleApplication := {
      ruleName := "ku_senc"
      instantiation := Subst.empty
      newGoals := [.action (.KU (.senc m k)), .action (.KU k)]  -- Need ciphertext and key
      newConstraints := []
      frClaims := []
      emittedActions := []
    }
    -- Also can just know the plaintext directly
    let appDirect : RuleApplication := {
      ruleName := "ku_senc_direct"
      instantiation := Subst.empty
      newGoals := [.action (.KU m), .action (.KU k)]  -- Know plaintext and key
      newConstraints := []
      frClaims := []
      emittedActions := [.KU (.senc m k)]
    }
    [(app, ctx), (appDirect, ctx)]
  -- For a metavar, we can try pub (if it's a constant) or coerce from KD
  | .metaVar n =>
    let (_freshN, _ctx') := ctx.freshMeta
    -- pub: learn a public constant
    let pubApp : RuleApplication := {
      ruleName := "pub"
      instantiation := Subst.empty  -- Will be unified with goal
      newGoals := []
      newConstraints := [.termConst n]  -- Must be a constant
      frClaims := []
      emittedActions := [.KU (.metaVar n)]
    }
    -- coerce: from KD to KU
    let coerceApp : RuleApplication := {
      ruleName := "coerce"
      instantiation := Subst.empty
      newGoals := [.fact (.KD (.metaVar n))]
      newConstraints := []
      frClaims := []
      emittedActions := [.KU (.metaVar n)]
    }
    [(pubApp, ctx), (coerceApp, ctx)]
  -- For constants, pub works
  | .const _ =>
    let app : RuleApplication := {
      ruleName := "pub"
      instantiation := Subst.empty
      newGoals := []
      newConstraints := []
      frClaims := []
      emittedActions := [.KU t']
    }
    [(app, ctx)]
  -- For fresh values, need to derive them somehow
  | .fresh _ =>
    -- Fresh values can't be learned directly by attacker
    -- They must come from protocol rules
    []
  | .hash inner =>
    let app : RuleApplication := {
      ruleName := "ku_hash"
      instantiation := Subst.empty
      newGoals := [.action (.KU inner)]
      newConstraints := []
      frClaims := []
      emittedActions := [.KU (.hash inner)]
    }
    [(app, ctx)]

/-- Enumerate sources for a goal (simplified) -/
def enumerateSources (goal : Goal) (state : ProofState) (ctx : GlobalCtx)
    : List (RuleApplication × GlobalCtx) :=
  match goal.content with
  | .action (.KU t) => enumerateKUSources t state ctx
  | .action (.K t) =>
    -- K can be converted to KU goal
    let app : RuleApplication := {
      ruleName := "k_to_ku"
      instantiation := Subst.empty
      newGoals := [.action (.KU t)]
      newConstraints := []
      frClaims := []
      emittedActions := []
    }
    [(app, ctx)]
  | .action (.Fresh t) =>
    -- Fresh action - need Fr fact
    let app : RuleApplication := {
      ruleName := "fresh"
      instantiation := Subst.empty
      newGoals := [.fact (.Fr t)]
      newConstraints := []
      frClaims := [t]
      emittedActions := [.Fresh t]
    }
    [(app, ctx)]
  | .fact (.Fr t) =>
    -- Fr fact - this is axiomatic (but we track it for linearity)
    let app : RuleApplication := {
      ruleName := "fr_axiom"
      instantiation := Subst.empty
      newGoals := []
      newConstraints := [.termFresh (match t with | .metaVar n => n | _ => 0)]
      frClaims := [t]
      emittedActions := []
    }
    [(app, ctx)]
  | _ => []  -- Other goal types need protocol rules

-- ============================================================================
-- Step Function
-- ============================================================================

/-- Get available choices for the current goal -/
def getChoices (ctx : GlobalCtx) (state : ProofState) : Option (AvailableChoices × GlobalCtx) :=
  match state.goals with
  | [] => none  -- No goals = proof complete
  | goal :: _ =>
    let sourcesWithCtx := enumerateSources goal state ctx
    let (apps, finalCtx) := sourcesWithCtx.foldl (fun (acc, _) (app, ctx') =>
      (acc ++ [app], ctx')
    ) ([], ctx)
    some ({ goal := goal, applications := apps }, finalCtx)

/-- Apply a rule application to the current state.
    ruleIndex is the path position (#N in visualization) for provenance tracking. -/
def applyRule (ctx : GlobalCtx) (state : ProofState) (app : RuleApplication) (ruleIndex : Nat)
    : StepResult :=
  match state.goals with
  | [] => .done ctx state
  | goal :: rest =>
    -- 1. Compose substitutions
    match state.subst.compose app.instantiation with
    | none => .noSource goal  -- Shouldn't happen if app came from getChoices
    | some σ' =>
      -- 2. Add new constraints
      let allConstraints := state.constraints ++ app.newConstraints
      -- 3. Track Fr claims with rule name and rule index for provenance
      let frClaims' := app.frClaims.map (·, goal.id, app.ruleName, ruleIndex) ++ state.frClaims
      -- 4. Add trace actions
      let trace' := app.emittedActions.map (·, goal.id) ++ state.trace
      -- 5. Allocate fresh goal IDs
      let (newGoals, ctx') := ctx.allocateGoals app.newGoals
      -- 6. Build new state
      .ok ctx' {
        goals := newGoals ++ rest
        subst := σ'
        constraints := allConstraints
        frClaims := frClaims'
        trace := trace'
        resolvedGoals := goal :: state.resolvedGoals
      }

-- ============================================================================
-- Pretty Printing
-- ============================================================================

partial def prettyTerm (t : SymTerm) (σ : Subst) : String :=
  let t' := σ.apply t
  match t' with
  | .metaVar n => s!"?{n.id}"
  | .fresh n => s!"${n.id}"
  | .const s => s
  | .hash inner => s!"h({prettyTerm inner σ})"
  | .senc m k => s!"senc({prettyTerm m σ}, {prettyTerm k σ})"
  | .pair x y => s!"<{prettyTerm x σ}, {prettyTerm y σ}>"

def prettyFact (f : SymTamarinFact) (σ : Subst) : String :=
  match f with
  | .In t => s!"In({prettyTerm t σ})"
  | .Out t => s!"Out({prettyTerm t σ})"
  | .Fr t => s!"Fr({prettyTerm t σ})"
  | .KD t => s!"KD({prettyTerm t σ})"
  | .KU t => s!"KU({prettyTerm t σ})"
  | .Ext name ts => s!"{name}({", ".intercalate (ts.map (prettyTerm · σ))})"

def prettyAction (a : SymActionFact) (σ : Subst) : String :=
  match a with
  | .Fresh t => s!"Fresh({prettyTerm t σ})"
  | .K t => s!"K({prettyTerm t σ})"
  | .KU t => s!"KU({prettyTerm t σ})"
  | .Ext name ts => s!"{name}({", ".intercalate (ts.map (prettyTerm · σ))})"

def prettyGoalContent (g : GoalContent) (σ : Subst) : String :=
  match g with
  | .fact f => s!"fact: {prettyFact f σ}"
  | .action a => s!"action: {prettyAction a σ}"

def prettyGoal (g : Goal) (σ : Subst) : String :=
  s!"[{g.id}] {prettyGoalContent g.content σ}"

def prettyRuleApp (app : RuleApplication) (σ : Subst) : String :=
  let goals := app.newGoals.map (prettyGoalContent · σ)
  let goalsStr := if goals.isEmpty then "none" else "\n    " ++ "\n    ".intercalate goals
  s!"{app.ruleName} → new goals: {goalsStr}"

-- ============================================================================
-- Visualization (DOT format)
-- ============================================================================

/-- Generate DOT representation of current state -/
def generateDOT (state : ProofState) (choices : Option AvailableChoices) : String :=
  let nl := "\n"
  let header := "digraph ProofState {\n  rankdir=TB;\n  node [shape=box];\n\n"

  -- Show current goals
  let goalsSection :=
    if state.goals.isEmpty then
      "  subgraph cluster_goals {\n    label=\"Goals (COMPLETE)\";\n    style=filled;\n    color=lightgreen;\n    done [label=\"All goals resolved!\"];\n  }\n\n"
    else
      let goalNodes := state.goals.mapIdx fun i g =>
        let label := prettyGoalContent g.content state.subst
        let style := if i == 0 then "style=filled, color=yellow" else ""
        s!"    goal_{g.id} [label=\"{label}\" {style}];"
      let goalsJoined := nl.intercalate goalNodes
      "  subgraph cluster_goals {\n    label=\"Open Goals\";\n" ++ goalsJoined ++ "\n  }\n\n"

  -- Show choices for current goal
  let choicesSection := match choices with
    | none => ""
    | some c =>
      if c.applications.isEmpty then
        "  subgraph cluster_choices {\n    label=\"No sources available\";\n    color=red;\n    nosource [label=\"Dead end\"];\n  }\n\n"
      else
        let choiceNodes := c.applications.mapIdx fun i app =>
          let label := app.ruleName
          let newGoals := app.newGoals.map (prettyGoalContent · state.subst) |> ", ".intercalate
          let fullLabel := if newGoals.isEmpty then label else label ++ "\\n→ " ++ newGoals
          s!"    choice_{i} [label=\"{fullLabel}\" style=filled color=lightblue];"
        let edges := c.applications.mapIdx fun i _ =>
          s!"  goal_{c.goal.id} -> choice_{i} [style=dashed];"
        let choicesJoined := nl.intercalate choiceNodes
        let edgesJoined := nl.intercalate edges
        "  subgraph cluster_choices {\n    label=\"Available Choices\";\n" ++ choicesJoined ++ "\n  }\n\n" ++ edgesJoined ++ "\n\n"

  -- Show trace
  let traceSection :=
    if state.trace.isEmpty then ""
    else
      let traceNodes := state.trace.mapIdx fun i (action, goalId) =>
        let label := prettyAction action state.subst
        s!"    trace_{i} [label=\"{label}\\n(from goal {goalId})\"];"
      let traceJoined := nl.intercalate traceNodes
      "  subgraph cluster_trace {\n    label=\"Trace\";\n" ++ traceJoined ++ "\n  }\n\n"

  -- Show resolved goals
  let resolvedSection :=
    if state.resolvedGoals.isEmpty then ""
    else
      let resolvedNodes := state.resolvedGoals.map fun g =>
        s!"    resolved_{g.id} [label=\"{prettyGoalContent g.content state.subst}\" style=filled color=lightgray];"
      let resolvedJoined := nl.intercalate resolvedNodes
      "  subgraph cluster_resolved {\n    label=\"Resolved Goals\";\n" ++ resolvedJoined ++ "\n  }\n\n"

  let footer := "}\n"

  header ++ goalsSection ++ choicesSection ++ traceSection ++ resolvedSection ++ footer

-- ============================================================================
-- Interactive Exploration
-- ============================================================================

/-- State for interactive exploration -/
structure ExploreState where
  ctx : GlobalCtx
  state : ProofState
  history : List (GlobalCtx × ProofState)  -- For backtracking
  deriving Repr

namespace ExploreState

def init (initialGoals : List GoalContent) : ExploreState :=
  let ctx := GlobalCtx.init
  let (goals, ctx') := ctx.allocateGoals initialGoals
  {
    ctx := ctx'
    state := { ProofState.init with goals := goals }
    history := []
  }

/-- Get current choices -/
def choices (es : ExploreState) : Option AvailableChoices :=
  match getChoices es.ctx es.state with
  | some (c, _) => some c
  | none => none

/-- Apply a choice by index -/
def applyChoice (es : ExploreState) (idx : Nat) : Option ExploreState :=
  match getChoices es.ctx es.state with
  | none => none
  | some (c, ctx') =>
    match c.applications[idx]? with
    | none => none
    | some app =>
      -- ruleIndex is the path position (#N in visualization)
      let ruleIndex := es.history.length
      match applyRule ctx' es.state app ruleIndex with
      | .ok ctx'' state' =>
        some {
          ctx := ctx''
          state := state'
          history := (es.ctx, es.state) :: es.history
        }
      | .done ctx'' state' =>
        some {
          ctx := ctx''
          state := state'
          history := (es.ctx, es.state) :: es.history
        }
      | .noSource _ => none

/-- Go back one step -/
def back (es : ExploreState) : Option ExploreState :=
  match es.history with
  | [] => none
  | (ctx, state) :: rest =>
    some { ctx := ctx, state := state, history := rest }

/-- Generate visualization -/
def toDOT (es : ExploreState) : String :=
  generateDOT es.state es.choices

end ExploreState

end BackwardSearch
