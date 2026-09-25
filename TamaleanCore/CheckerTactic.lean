import TamaleanCore.CertName
import TamaleanCore.CertCheckSound
import TamaleanCore.Consequent
import TamaleanCore.LinearCollision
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
  let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
  match e.getAppFnArgs with
  | (``GAction.Fresh, #[_, t]) =>
    mkAppOptM ``GActionPattern.Fresh #[some actionSig, some (← termToPat univ sig tsig t)]
  | (``GAction.K, #[_, t]) =>
    mkAppOptM ``GActionPattern.K #[some actionSig, some (← termToPat univ sig tsig t)]
  | (``GAction.KU, #[_, t]) =>
    mkAppOptM ``GActionPattern.KU #[some actionSig, some (← termToPat univ sig tsig t)]
  | (``GAction.ProtoAction, #[_, a, args]) =>
    let elems ← getListElems args
    let pats ← elems.mapM (termToPat univ sig tsig)
    let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
    mkAppOptM ``GActionPattern.ProtoAction #[some actionSig, some a, some patList]
  | _ => throwError "tamarin_check: unsupported action{indentExpr e}"

/-- Extract the queried action from either the registry-aware surface DSL or
the legacy raw trace occurrence. -/
private def actionAtIdxAction (e : Expr) : MetaM Expr := do
  let parse (e : Expr) : Option Expr :=
    match e.getAppFnArgs with
    | (``GRuleRegistry.actionAtIdx, args) => some args[args.size - 2]!
    | (``GDetailedTrace.actionAtIdx, args) => some args[args.size - 2]!
    | _ => none
  match parse e with
  | some action => pure action
  | none =>
      match parse (← whnfR e) with
      | some action => pure action
      | none => throwError "tamarin_check: unsupported action occurrence{indentExpr e}"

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

/-- Evaluate the depth-`k` chain search (`findChainCollision`), reifying its
`(nonceMetaVal, chaseIndices)` result.  Compiled — not part of any proof (the
chain is re-checked by `decide`), so no axioms. -/
private unsafe def evalChainImpl (e : Expr) : MetaM (Option (Nat × List (Nat × Nat))) := do
  let nat := mkConst ``Nat
  let listPair ← mkAppM ``List #[← mkAppM ``Prod #[nat, nat]]
  evalExpr (Option (Nat × List (Nat × Nat))) (← mkAppM ``Option #[← mkAppM ``Prod #[nat, listPair]]) e

@[implemented_by evalChainImpl]
private def evalChain (_e : Expr) : MetaM (Option (Nat × List (Nat × Nat))) := return none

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
    -- the `Ex #k.` body is either `actionAtIdx … C k` or, with a timepoint
    -- constraint, `actionAtIdx … C k ∧ (k < i)` / `… ∧ (k ≤ i)`.
    let (cons, boundName) ← lambdaTelescope lam fun _ body => do
      match body.getAppFnArgs with
      | (``And, #[a, b]) =>
        let bnd ← match b.getAppFnArgs with
          | (``LT.lt, _) => pure ``TimeBound.lt
          | (``LE.le, _) => pure ``TimeBound.le
          | _ => throwError "tamarin_check: unsupported consequent constraint{indentExpr b}"
        pure (← actionAtIdxAction a, bnd)
      | _ => pure (← actionAtIdxAction body, ``TimeBound.free)
    let c ← actionToPat univ sig tsig cons
    let goal ← mkAppM ``Goal.reach #[mkConst boundName, c]
    let searchExpr ← mkAppM ``GRuleRegistry.backwardNameCert #[registry, c, fuel, q]
    match ← evalNameCert searchExpr with
    | some nc =>
      let certExpr ← mkAppM ``expandActionCert #[registry, Lean.toExpr nc]
      return (goal, some (← mkAppM ``GoalCert.reach #[certExpr]))
    | none => return (goal, none)
  | _ => throwError "tamarin_check: unsupported consequent shape{indentExpr e}"

/-- Close an equality goal `#i = #j` from two observations `hoaExpr : A @ i`,
`hobExpr : B @ j` by the unified depth-`k` lineage collision: search a chain
(empty = direct `Fr n`, deeper = `St ← … ← Fr n`) bottoming at a shared fresh
fact, reconstruct it, re-check by `decide`, and apply `chainCollisionCS_sound`.
Both the `&` antecedent and the nested-`∀` consequent feed through here. -/
private def proveCollision (univ : Array FVarId) (sig tsig registry qv htr : Expr)
    (hfu? : Option Expr) (fuel : Expr) (fuelN : Nat) (g : MVarId) (hoaExpr hobExpr : Expr) :
    MetaM Unit :=
  g.withContext do
    let some hfu := hfu?
      | throwError "tamarin_check: no `FreshUnique` hypothesis for the freshness argument"
    let qA ← actionToPat univ sig tsig (← actionAtIdxAction (← inferType hoaExpr))
    let qB ← actionToPat univ sig tsig (← actionAtIdxAction (← inferType hobExpr))
    let qAm ← mkAppM ``metaCeil #[← mkAppM ``GActionPattern.metas #[qA]]
    let qBm ← mkAppM ``metaCeil #[← mkAppM ``GActionPattern.metas #[qB]]
    let off ← mkAppM ``max #[qAm, qBm]
    let some (mval, steps) ←
        evalChain (← mkAppM ``findChainCollision #[registry, qA, qB, off, fuel])
      | throwError "tamarin_check: no lineage chain (any depth, within fuel {fuelN}) bottoming \
          at a shared fresh fact forces both observations to coincide — collision not \
          established (try a larger bound: `tamarin_check {2 * fuelN}`)"
    -- reconstruct the chain `Expr` from the chase indices (re-checked by `decide`)
    let pairTy ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Nat]
    let stepsExpr ← mkListLit pairTy
      (← steps.mapM fun (a, b) => mkAppM ``Prod.mk #[mkNatLit a, mkNatLit b])
    let chain ← mkAppM ``buildChain #[registry, qA, off, stepsExpr]
    let nPat ← mkAppOptM ``GTermPattern.metaVar
      #[some tsig, some (← mkAppM ``TermMetaId.mk #[mkNatLit mval])]
    let ctop ← mkAppM ``chainTop #[nPat, chain]
    let frNPat ← mkAppOptM ``GFactPattern.Fr #[some sig, some nPat]
    withOptions (·.set `maxRecDepth (8000 : Nat)) do
      let hwf ← mkAppM ``GRuleRegistry.frFromFresh_of_B
        #[← mkDecideProof (← mkEq (← mkAppM ``GRuleRegistry.frFromFreshB #[registry])
          (mkConst ``Bool.true))]
      let hoffA ← mkDecideProof (← mkAppM ``LE.le #[qAm, off])
      let hoffB ← mkDecideProof (← mkAppM ``LE.le #[qBm, off])
      let hnoff ← mkDecideProof (← mkAppM ``LE.le
        #[← mkAppM ``metaCeil #[← mkAppM ``GFactPattern.metas #[frNPat]], off])
      let hlinks ← mkDecideProof (← mkEq
        (← mkAppM ``chainLinks #[registry, nPat, chain]) (mkConst ``Bool.true))
      let hca ← mkDecideProof (← mkEq
        (← mkAppM ``actionConsumesFactCheckCS #[registry, qA, ctop, off]) (mkConst ``Bool.true))
      let hcb ← mkDecideProof (← mkEq
        (← mkAppM ``actionConsumesFactCheckCS #[registry, qB, ctop, off]) (mkConst ``Bool.true))
      let proof ← mkAppM ``chainCollisionCS_sound
        #[registry, hwf, hoffA, hoffB, hnoff, hlinks, hca, hcb, htr, hfu, qv, hoaExpr, hobExpr]
      unless ← isDefEq (← g.getType) (← inferType proof) do
        throwError "tamarin_check: produced proof of{indentExpr (← inferType proof)}\n\
          does not match goal{indentExpr (← g.getType)}"
      g.assign proof

/-- Prove the consequent goal `g` from an antecedent hypothesis `h`.  A
disjunctive antecedent (`A @ i ∨ B @ i`) is case-split (no axioms) and each branch
handled recursively.  An equality consequent `#i = #j` is closed by the
collision (`proveCollision`): the `&` form (`A @ i & B @ j ⟹ #i = #j`) takes the
two conjuncts, the nested-`∀` form (`C @ i ⟹ All #ii. C @ ii ⟹ #i = #ii`)
introduces the binder and guard.  A reachability consequent is closed by the
verified checker via `checkGoal_sound`. -/
private partial def proveImpl (univ : Array FVarId) (sig tsig registry qv htr : Expr)
    (hfu? : Option Expr) (fuel : Expr) (fuelN : Nat) (g : MVarId) (h : FVarId) : MetaM Unit :=
  g.withContext do
    let hty ← whnfR (← h.getType)
    -- disjunctive antecedent: case-split, same consequent in each branch
    if let (``Or, _) := hty.getAppFnArgs then
      let sgs ← g.cases h
      for sg in sgs do
        proveImpl univ sig tsig registry qv htr hfu? fuel fuelN sg.mvarId sg.fields[0]!.fvarId!
      return
    let goalTy ← whnfR (← g.getType)
    -- collision `#i = #j` from a conjunctive antecedent (`A @ i & B @ j`)
    if let (``Eq, _) := goalTy.getAppFnArgs then
      let (``And, _) := hty.getAppFnArgs
        | throwError "tamarin_check: an equality consequent needs a conjunctive antecedent (`&`) \
            or the `All #ii. … ==> #i = #ii` form"
      proveCollision univ sig tsig registry qv htr hfu? fuel fuelN g
        (← mkAppM ``And.left #[Expr.fvar h]) (← mkAppM ``And.right #[Expr.fvar h])
      return
    -- nested-∀ injective uniqueness: `C @ i ⟹ All #ii. C @ ii ⟹ #i = #ii`
    if goalTy.isForall then
      let (_, g1) ← g.intro1
      let (hGuard, g2) ← g1.intro1
      proveCollision univ sig tsig registry qv htr hfu? fuel fuelN g2
        (Expr.fvar h) (Expr.fvar hGuard)
      return
    -- reachability leaf: `actionAtIdx Sig dt Q i`
    do
      let ante ← actionAtIdxAction (← h.getType)
      let q ← actionToPat univ sig tsig ante
      let (goal, cert?) ← reflectConseq univ sig tsig registry fuel q (← g.getType)
      let some cert := cert?
        | throwError "tamarin_check: backward search found no proof within fuel {fuelN}.\n\
            Either the property does not hold on this protocol, or the search needs a \
            larger bound — try `tamarin_check {2 * fuelN}`."
      let chkExpr ← mkAppM ``checkGoal #[registry, q, goal, cert]
      unless ← evalBool chkExpr do
        throwError "tamarin_check: no valid certificate within fuel {fuelN}.\n\
          The property may not hold on this protocol, or it may be outside the \
          projection matcher's/fragment's reach (try a larger bound: \
          `tamarin_check {2 * fuelN}`)."
      let hchk ← withOptions (·.set `maxRecDepth (8000 : Nat)) do
        mkDecideProof (← mkEq chkExpr (mkConst ``Bool.true))
      let proof ← mkAppM ``checkGoal_sound
        #[registry, q, htr, qv, Expr.fvar h, goal, cert, hchk]
      unless ← isDefEq (← g.getType) (← inferType proof) do
        throwError "tamarin_check: produced proof of{indentExpr (← inferType proof)}\n\
          does not match goal{indentExpr (← g.getType)}"
      g.assign proof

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
    -- locate the trace-validity hypothesis and the quantified message variables;
    -- the antecedent (`hrunF`, possibly an `∨`) is the root to prove from.
    let mut htr? : Option FVarId := none
    let mut hfu? : Option FVarId := none
    let mut univ : Array FVarId := #[]
    for f in fvars do
      -- reduce reducibly so the `Sig.GTerm` abbrev unfolds to `GTerm …` (the
      -- `def`s `actionAtIdx`/`DetailedTraces` are not reducible, so they survive).
      let ty ← whnfR (← f.getType)
      match ty.getAppFnArgs with
      | (``GRuleRegistry.DetailedTraces, _) => htr? := some f
      | (``GDetailedTrace.FreshUnique, _) => hfu? := some f
      | _ => if ty.isAppOf ``GTerm then univ := univ.push f
    let some htr := htr?
      | throwError "tamarin_check: no `DetailedTraces` hypothesis in scope"
    -- `DetailedTraces Sig registry dt`
    let htrArgs := (← htr.getType).getAppArgs
    let sig := htrArgs[0]!
    let registry := htrArgs[1]!
    let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
    let tsig ← mkAppM ``GActionSignature.toGTermSignature #[actionSig]
    let qv ← buildQv tsig univ
    let fuel := mkNatLit fuelN
    -- Eliminate any antecedent disjunction (`Or.elim`) and, per observation,
    -- search/verify the consequent tree.
    proveImpl univ sig tsig registry qv (Expr.fvar htr) (hfu?.map Expr.fvar) fuel fuelN g2 hrunF

end TamaleanCore
