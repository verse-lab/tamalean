import TamaleanCore.CertName
import TamaleanCore.CertCheckSound
import TamaleanCore.Consequent
import TamaleanCore.DSL

/-!
# `tamarin_check`: a proof strategy for `tamarinProperty` goals

A *tactic* (separate from the property statement) that proves a goal of the
fragment

```
∀ vars #i, A(vars) @ i ⟹ ∃ #j, C(vars) @ j
```

by the verified decidable checker.  It reflects the goal — recovering the
antecedent/consequent actions, turning the quantified variables into pattern
`metaVar`s, and building the valuation `qv` — then closes the goal with
`checkActionQuery_sound … (by decide) …`.  Unlike the `tamarin_property`
command, the statement is written with the ordinary `tamarinProperty` DSL and
the proof is supplied separately:

```lean
theorem foo : tamarinProperty All … ==> Ex … := by tamarin_check
```
-/

namespace TamaleanCore

open Lean Lean.Meta Lean.Elab.Tactic

/-- Destructure a `List` literal `Expr` into its element `Expr`s. -/
private partial def getListElems (e : Expr) : MetaM (Array Expr) := do
  match e.getAppFnArgs with
  | (``List.cons, #[_, a, tl]) => return #[a] ++ (← getListElems tl)
  | (``List.nil, _) => return #[]
  | _ => throwError "tamarin_check: expected a concrete list, got{indentExpr e}"

/-- Reflect a concrete `GTerm` into a `GTermPattern`: a quantified variable
(`fvar` in `univ`) becomes the corresponding `metaVar`; everything else is
structural (`func`) or concrete. -/
private partial def termToPat (univ : Array FVarId) (sig tsig : Expr) (e : Expr) :
    MetaM Expr := do
  match e with
  | .fvar fid =>
    match univ.findIdx? (· == fid) with
    | some idx =>
      let mid ← mkAppM ``TermMetaId.mk #[mkNatLit idx]
      mkAppOptM ``GTermPattern.metaVar #[some tsig, some mid]
    | none => mkAppM ``GTermPattern.concrete #[e]
  | _ =>
    match e.getAppFnArgs with
    | (``GTerm.func, #[_, f, args]) =>
      let elems ← getListElems args
      let pats ← elems.mapM (termToPat univ sig tsig)
      let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
      mkAppOptM ``GTermPattern.func #[some tsig, some f, some patList]
    | _ => mkAppM ``GTermPattern.concrete #[e]

/-- Reflect a concrete `GAction` into a `GActionPattern`. -/
private def actionToPat (univ : Array FVarId) (sig tsig : Expr) (e : Expr) :
    MetaM Expr := do
  match e.getAppFnArgs with
  | (``GAction.Fresh, #[_, t]) =>
    mkAppOptM ``GActionPattern.Fresh #[some sig, some (← termToPat univ sig tsig t)]
  | (``GAction.K, #[_, t]) =>
    mkAppOptM ``GActionPattern.K #[some sig, some (← termToPat univ sig tsig t)]
  | (``GAction.KU, #[_, t]) =>
    mkAppOptM ``GActionPattern.KU #[some sig, some (← termToPat univ sig tsig t)]
  | (``GAction.ProtoAction, #[_, a, args]) =>
    let elems ← getListElems args
    let pats ← elems.mapM (termToPat univ sig tsig)
    let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
    mkAppOptM ``GActionPattern.ProtoAction #[some sig, some a, some patList]
  | _ => throwError "tamarin_check: unsupported action{indentExpr e}"

/-- Build `qv := fun id => [univ…].getD id.val (.const "")`. -/
private def buildQv (tsig : Expr) (univ : Array FVarId) : MetaM Expr := do
  let univList ← mkListLit (← mkAppM ``GTerm #[tsig]) (univ.toList.map Expr.fvar)
  let dflt ← mkAppOptM ``GTerm.const #[some tsig, some (mkStrLit "")]
  withLocalDeclD `id (mkConst ``TermMetaId) fun idVar => do
    let idVal ← mkAppM ``TermMetaId.val #[idVar]
    mkLambdaFVars #[idVar] (← mkAppM ``List.getD #[univList, idVal, dflt])

/-- Default search depth used by `tamarin_check` when no fuel is given. -/
private def defaultFuel : Nat := 10

/-- Run the (untrusted, compiled) Phase-A search and reify its name-based
certificate.  Compiled — fast, real stack, and *not* part of any proof term
(the certificate is re-checked in the kernel), so it adds no axioms. -/
private unsafe def evalNameCertImpl (e : Expr) : MetaM (Option NameActionCert) :=
  evalExpr (Option NameActionCert)
    (mkApp (.const ``Option [levelZero]) (.const ``NameActionCert [])) e

@[implemented_by evalNameCertImpl]
private def evalNameCert (_e : Expr) : MetaM (Option NameActionCert) := return none

/-- Evaluate a closed `Bool` (the checker on the expanded certificate) with
compiled code — control flow only, not part of any proof, so no axioms. -/
private unsafe def evalBoolImpl (e : Expr) : MetaM Bool := evalExpr Bool (mkConst ``Bool) e

@[implemented_by evalBoolImpl]
private def evalBool (_e : Expr) : MetaM Bool := return true

/-- Recursively reflect a shallow consequent (`∨`/`∧`/`∃ #j, _ @ j`) into a deep
`Goal` expression together with an optional `GoalCert`: each reachability leaf
runs the compiled Phase-A search; `∧` needs both branches; `∨` takes whichever
branch the search closes (left preferred).  Returns the `Goal` unconditionally
(its `eval` must match the shallow goal) and the cert when found. -/
private partial def reflectConseq (univ : Array FVarId) (sig tsig registry fuel q : Expr)
    (e : Expr) : MetaM (Expr × Option Expr) := do
  match e.getAppFnArgs with
  | (``Or, #[a, b]) =>
    let (ga, ca?) ← reflectConseq univ sig tsig registry fuel q a
    let (gb, cb?) ← reflectConseq univ sig tsig registry fuel q b
    let goal ← mkAppM ``Goal.or #[ga, gb]
    match ca? with
    | some ca => return (goal, some (← mkAppM ``GoalCert.orL #[ca]))
    | none => match cb? with
      | some cb => return (goal, some (← mkAppM ``GoalCert.orR #[cb]))
      | none => return (goal, none)
  | (``And, #[a, b]) =>
    let (ga, ca?) ← reflectConseq univ sig tsig registry fuel q a
    let (gb, cb?) ← reflectConseq univ sig tsig registry fuel q b
    let goal ← mkAppM ``Goal.and #[ga, gb]
    match ca?, cb? with
    | some ca, some cb => return (goal, some (← mkAppM ``GoalCert.andC #[ca, cb]))
    | _, _ => return (goal, none)
  | (``Exists, #[_, lam]) =>
    let cons ← lambdaTelescope lam fun _ body => pure body.getAppArgs[2]!
    let c ← actionToPat univ sig tsig cons
    let goal ← mkAppM ``Goal.reach #[c]
    let searchExpr ← mkAppM ``GRuleRegistry.backwardNameCert #[registry, c, fuel, q]
    match ← evalNameCert searchExpr with
    | some nc =>
      let certExpr ← mkAppM ``expandActionCert #[registry, Lean.toExpr nc]
      return (goal, some (← mkAppM ``GoalCert.reach #[certExpr]))
    | none => return (goal, none)
  | _ => throwError "tamarin_check: unsupported consequent shape{indentExpr e}"

/-- `tamarin_check` proves a `tamarinProperty` goal of the single-action
fragment by the verified decidable checker.  An optional natural number sets the
search depth (fuel); it defaults to `defaultFuel`.  Larger fuel allows deeper
chases at higher kernel `decide` cost. -/
elab "tamarin_check" fuelStx:(num)? : tactic => do
  let fuelN := match fuelStx with
    | some s => s.getNat
    | none => defaultFuel
  let g ← getMainGoal
  -- `intros` stops at `forallTraces` (a non-reducible def); unfold it, then
  -- introduce the trace, its validity hypotheses, and the antecedent.
  let (fvars1, g1) ← g.intros
  let g1u ← g1.deltaTarget (· == ``GRuleRegistry.forallTraces)
  -- `dt`, the trace-validity hypotheses; the body is a beta-redex so the
  -- antecedent is then introduced explicitly (`intro1` whnf-reduces).
  let (fvars2, g2a) ← g1u.intros
  let (hrunF, g2) ← g2a.intro1
  let fvars := fvars1 ++ fvars2 ++ #[hrunF]
  g2.withContext do
    -- locate the antecedent hypothesis and the trace-validity hypothesis
    let mut hrun? : Option FVarId := none
    let mut htr? : Option FVarId := none
    let mut univ : Array FVarId := #[]
    for f in fvars do
      -- reduce reducibly so the `Sig.GTerm` abbrev unfolds to `GTerm …` (the
      -- `def`s `actionAtIdx`/`DetailedTraces` are not reducible, so they survive).
      let ty ← whnfR (← f.getType)
      match ty.getAppFnArgs with
      | (``GDetailedTrace.actionAtIdx, _) => hrun? := some f
      | (``GRuleRegistry.DetailedTraces, _) => htr? := some f
      | _ => if ty.isAppOf ``GTerm then univ := univ.push f
    let some hrun := hrun?
      | throwError "tamarin_check: no `actionAtIdx` antecedent hypothesis in scope"
    let some htr := htr?
      | throwError "tamarin_check: no `DetailedTraces` hypothesis in scope"
    -- antecedent: actionAtIdx Sig dt ante i
    let hrunArgs := (← hrun.getType).getAppArgs
    let sig := hrunArgs[0]!
    let ante := hrunArgs[2]!
    -- registry: DetailedTraces Sig registry dt
    let registry := (← htr.getType).getAppArgs[1]!
    -- reflect the antecedent and build the valuation
    let tsig ← mkAppM ``GProtocolSignature.toGTermSignature #[sig]
    let q ← actionToPat univ sig tsig ante
    let qv ← buildQv tsig univ
    let fuel := mkNatLit fuelN
    -- Phase A: walk the (possibly `∨`/`∧`) consequent, searching each
    -- reachability leaf for a (storable, name-based) certificate.
    let (goal, cert?) ← reflectConseq univ sig tsig registry fuel q (← g2.getType)
    let some cert := cert?
      | throwError "tamarin_check: backward search found no proof within fuel {fuelN}.\n\
          Either the property does not hold on this protocol, or the search needs a \
          larger bound — try `tamarin_check {2 * fuelN}`."
    -- Phase B: re-check the certificate against the consequent tree in the
    -- kernel, then apply the verified soundness theorem.  The `decide` is linear
    -- in the certificate (no re-search), so raising `maxRecDepth` is safe.
    let chkExpr ← mkAppM ``checkGoal #[registry, q, goal, cert]
    -- Compiled pre-check that the certificate actually validates — report a
    -- coverage failure cleanly rather than as a kernel error.
    unless ← evalBool chkExpr do
      throwError "tamarin_check: no valid certificate within fuel {fuelN}.\n\
        The property may not hold on this protocol, or it may be outside the \
        projection matcher's/fragment's reach (try a larger bound: \
        `tamarin_check {2 * fuelN}`)."
    let hchk ← withOptions (·.setNat `maxRecDepth 8000) do
      mkDecideProof (← mkEq chkExpr (mkConst ``Bool.true))
    let proof ← mkAppM ``checkGoal_sound
      #[registry, q, Expr.fvar htr, qv, Expr.fvar hrun, goal, cert, hchk]
    unless ← isDefEq (← g2.getType) (← inferType proof) do
      throwError "tamarin_check: produced proof of{indentExpr (← inferType proof)}\n\
        does not match goal{indentExpr (← g2.getType)}"
    g2.assign proof

end TamaleanCore
