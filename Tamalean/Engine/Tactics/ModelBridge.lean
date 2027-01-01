module

public import Tamalean.Engine.Tactics.RefutationTactic
public import Tamalean.Engine.Tactics.KernelRegistry
public meta import Tamalean.Engine.Tactics.RefutationTactic
public meta import Tamalean.Engine.Tactics.KernelRegistry

/-!
# From a lemma of a model to the statement the tactics prove

A lemma the frontend states is a statement of its model: `model.Holds φ` for an all-traces lemma,
`model.Sat ψ` for an exists-trace one (`Tamalean/Spec/Statements.lean`).  The tactics search and
check over the normalized traces of the registry of the model's numbered twin, its split
attacker.  The frontend emits, next to each model with the requirements of the bridge from its
textbook attacker, the two theorems that join the two (`NAME.model_holds_iff`,
`NAME.model_sat_iff`, from `SplitAttacker.holds_iff_normalized` and `sat_iff_normalized`):

    model.Holds φ ↔ ((formula numbering φ).restricted restrictions).Holds registry

for a closed formula `φ` whose value under the restrictions a stuck term cannot change
(`TraceFormula.stuckInvariantB`), and `(formula numbering φ).Holds registry` for a model without
restrictions.  `bridgeGoal` rewrites a goal that is a lemma of a model (or the negation of an
all-traces one) with them, and `bridgeProof` a proof of one, so that the tactics then run as on the
statement over the registry, its formula written with positions (`numberedStatement`).  The kernel
decides both conditions, once per goal.  A goal of any other form is left as it is.
-/

public meta section

open Tamalean.Spec

namespace Tamalean.Engine.Tactics.ModelBridge

open Lean Meta Elab Tactic Tamalean.Engine.Refutation.Checker

/-- A lemma of a model the frontend generated, read off a statement. -/
structure ModelStatement where
  /-- `model.Holds φ` (all-traces), else `model.Sat φ` (exists-trace). -/
  holds : Bool
  /-- The statement is the negation of the lemma. -/
  neg : Bool
  /-- The model's statement itself, `model.Holds φ` or `model.Sat φ`. -/
  stmt : Expr
  /-- The model, `NAME.model`. -/
  model : Name
  /-- The formula. -/
  formula : Expr

/-- The heads at which `exposeStatement` stops: a lemma of a model, a negation, and the statements
the tactics read already (`PropertyStatement`'s, and those of the exists-trace and restricted
lemmas), which are no lemma of a model. -/
private def stopHeads : List Name :=
  [``Not, `Tamalean.Spec.Model.Holds, `Tamalean.Spec.Model.Sat,
    `Tamalean.Engine.ModuloTheory.Holds, `Tamalean.Engine.ModuloTheory.Sat,
    `Tamalean.Engine.ModuloTheory.HoldsUnder, `Tamalean.Engine.ModuloTheory.SatUnder,
    `Tamalean.Engine.ModuloTheory.HoldsNonRedundant, `Tamalean.Spec.TraceFormula.HoldsE,
    `Tamalean.Spec.TraceFormula.SatE, `Tamalean.Spec.TraceFormula.Holds,
    `Tamalean.Spec.TraceFormula.HoldsNonRedundant]

/-- Unfold the head of `e` until it is one of `stopHeads`, nothing unfolds, or after `fuel`
unfoldings: a lemma is a few definitions above its statement (`NAME.Lemmas.l`, a definition of the
user's), and a goal the tactics have entered is no lemma of a model, so unfolding stops early on
it. -/
private def exposeStatement (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  let e ← instantiateMVars e
  if stopHeads.any e.isAppOf then return e
  match fuel with
  | 0 => return e
  | fuel + 1 =>
    match ← unfoldDefinition? e with
    | some e' => exposeStatement e'.headBeta fuel
    | none => return e

/-- **The lemma of a model at the head of `t`**: `model.Holds φ`, `model.Sat φ`, or the negation
of either, after unfolding the definitions that state it (a lemma `NAME.Lemmas.l` the `.spthy`
reader states, or a definition written by hand).  The model must be a constant (`NAME.model`);
`none` for any other statement. -/
def modelStatement? (t : Expr) : MetaM (Option ModelStatement) := do
  let t ← exposeStatement t
  let neg := t.isAppOfArity ``Not 1
  let s ← if neg then exposeStatement t.appArg! else pure t
  let holds := s.isAppOfArity `Tamalean.Spec.Model.Holds 3
  unless holds || s.isAppOfArity `Tamalean.Spec.Model.Sat 3 do return none
  let M := s.getArg! 1
  unless M.isAppOfArity `Tamalean.Spec.LawfulModel.toModel 2 do return none
  let L := M.getArg! 1
  unless L.isAppOfArity `Tamalean.Spec.DYModel.toLawfulModel 2 do return none
  let some model := (L.getArg! 1).constName? | return none
  return some { holds, neg, stmt := s, model, formula := s.getArg! 2 }

/-- The theorem the frontend emits for the model's lemmas of this kind. -/
def ModelStatement.bridgeName (m : ModelStatement) : Name :=
  m.model.getPrefix ++ (if m.holds then `model_holds_iff else `model_sat_iff)

/-- The statement `S` with its formula, the last argument, written as a literal where it is a
renaming (`formula numbering φ`), also under restrictions (`(formula numbering φ).restricted Rs`,
`admitted`): the kernel evaluates the renaming (`KernelRegistry.deepNorm`). -/
def numberedStatement (S : Expr) : MetaM Expr := do
  let φ := S.appArg!
  if φ.isAppOfArity `Tamalean.Spec.TraceFormula.restricted 3 ||
      φ.isAppOfArity `Tamalean.Spec.TraceFormula.admitted 3 then
    unless φ.appArg!.isAppOf `Tamalean.Metatheory.SymbolRenaming.formula do return S
    return mkApp S.appFn! (mkApp φ.appFn! (← KernelRegistry.deepNorm φ.appArg!))
  unless φ.isAppOf `Tamalean.Metatheory.SymbolRenaming.formula do return S
  return mkApp S.appFn! (← KernelRegistry.deepNorm φ)

/-- The proof of `lhs = true` by `rfl`, where the kernel evaluates `lhs` to `true`; `none` where
it does not. -/
private def kernelTrueProof? (ty : Expr) : MetaM (Option Expr) := do
  let some (_, lhs, _) := ty.eq? | return none
  unless (← kernelWhnf lhs).isConstOf ``Bool.true do return none
  return some (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) ty)

/-- **The bridge at the lemma's formula**: `model.Holds φ ↔ S` (or `Sat`), with the kernel's
proofs that `φ` is closed and that its value under the restrictions a stuck term cannot change;
`S` is the statement the tactics prove, its formula a literal (`numberedStatement`).  `tactic`
names the caller in an error. -/
def bridgeIff (tactic : String) (m : ModelStatement) : MetaM (Expr × Expr) := do
  let thm := m.bridgeName
  unless (← getEnv).contains thm do
    let registry := m.model.getPrefix ++ `registry
    let why ← if (← getEnv).contains registry then missingTextbookRequirements (mkConst registry)
      else pure "the model is not one the frontend generated"
    throwError "{tactic}: the statement is a lemma of the model `{m.model}`, which has no \
      bridge to the statement the tactics prove (`{thm}`): {why}"
  let f := mkApp (mkConst thm) m.formula
  let .forallE _ closedTy _ _ ← whnfR (← inferType f)
    | throwError "{tactic}: unexpected bridge `{thm}`"
  let some hφ ← kernelTrueProof? closedTy
    | throwError "{tactic}: the formula of this lemma of `{m.model}` has a free variable:\
      {indentExpr m.formula}\nThe tactics prove a lemma of a model through `{thm}`, which takes a \
      closed formula: a lemma of a model holds under every value of a free variable, and the \
      tactics read the formula at one."
  let f := mkApp f hφ
  let .forallE _ stuckTy _ _ ← whnfR (← inferType f)
    | throwError "{tactic}: unexpected bridge `{thm}`"
  let some hs ← kernelTrueProof? stuckTy
    | let some (_, lhs, _) := stuckTy.eq? | throwError "{tactic}: unexpected bridge `{thm}`"
      let (why, bridgeable) ← stuckInvariantFailure lhs.appArg! "the textbook attacker"
      let next := if bridgeable then "Tamarin's wellformedness check rejects such a lemma too."
        else "State the lemma over the model's split attacker: over its non-redundant traces \
          (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over \
          every trace (`TraceFormula.Holds registry φ`), and prove it there with \
          `certify_all_traces`."
      throwError "{tactic}: the bridge from the model `{m.model}` to the traces the tactics \
        refute (`{thm}`) does not take this lemma: {why}.\n{next}"
  let iff := mkApp f hs
  let some (_, rhs) := (← whnfR (← inferType iff)).iff?
    | throwError "{tactic}: unexpected bridge `{thm}`"
  let rhs ← numberedStatement rhs
  return (← mkExpectedTypeHint iff (mkApp2 (mkConst ``Iff) m.stmt rhs), rhs)

/-- **Rewrite the goal `g` with its model's bridge**, where it is a lemma of a model or the
negation of an all-traces one: the new goal is the statement over the registry (its
negation).  Any other goal is returned as it is. -/
def bridgeGoalOf (tactic : String) (g : MVarId) : MetaM MVarId := g.withContext do
  let some m ← modelStatement? (← g.getType) | return g
  if m.neg && !m.holds then
    throwError "{tactic}: the goal is the negation of an exists-trace lemma of `{m.model}`, which \
      the tactics do not prove: state the all-traces lemma of the negated formula instead"
  let (iff, rhs) ← bridgeIff tactic m
  let g' ← mkFreshExprSyntheticOpaqueMVar (if m.neg then mkNot rhs else rhs) (← g.getTag)
  let pf := if m.neg then
      mkApp4 (mkConst ``mt) m.stmt rhs (mkApp3 (mkConst ``Iff.mp) m.stmt rhs iff) g'
    else mkApp3 (mkConst ``Iff.mpr) m.stmt rhs iff |>.app g'
  g.assign pf
  return g'.mvarId!

/-- `bridgeGoalOf` on the main goal, where there is one. -/
def bridgeGoal (tactic : String) : TacticM Unit := do
  let gs ← getGoals
  let some g := gs.head? | return
  replaceMainGoal [← bridgeGoalOf tactic g]

/-- **A proof of a lemma of a model, as a proof of the statement the tactics prove**:
`(NAME.model_holds_iff hφ hs).mp h` for `h : model.Holds φ`.  Any other proof is returned as it
is. -/
def bridgeProof (tactic : String) (h : Expr) : MetaM Expr := do
  let some m ← modelStatement? (← inferType h) | return h
  if m.neg then return h
  let (iff, rhs) ← bridgeIff tactic m
  return mkApp4 (mkConst ``Iff.mp) m.stmt rhs iff h

end Tamalean.Engine.Tactics.ModelBridge
