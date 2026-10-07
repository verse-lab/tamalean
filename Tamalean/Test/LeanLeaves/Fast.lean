import Tamalean.Test.LeanLeaves.Realize
import Tamalean.Test.LeanLeaves.Lemmas
import Tamalean.Engine.Tactics.RefutationInteractive
import Batteries.Tactic.OpenPrivate

/-!
# Experiment: the fast prelude

`realizeFast` turns a leaf `CtxRealized registry dt [c₁, …, cₙ] → False` into

    nv iv, hnv : ∀ x, T.normTerm (nv x) = nv x, h₁ : P₁, …, hₙ : Pₙ ⊢ False

without `simp`: it applies `ctxRealized_elim` and states each `Pₖ`, the unfolding of
`realC registry dt nv iv cₖ` on the literal constraint, which this module computes as a term
(`bConstraint`).  Lean's elaborator checks nothing here; the kernel checks, when the leaf's
theorem is added, that the stated hypotheses are the unfolding (a definitional equality it
decides by computing `realC` on the literal).

After the constraints it adds what the automation cannot compute by itself:

* the name of every rule the leaf mentions, `r.name = "…"` (by `rfl`), so that two rules are
  seen to differ;
* for every equation of two realized terms, the equation of their sizes, on request
  (`sizes := true`: the occurs check as arithmetic).
-/

namespace Tamalean.Test.LeanLeaves

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive

/-- What the builder needs to know. -/
structure RCtx where
  sig : Expr
  registry : Expr
  theory : Expr
  dt : Expr
  nv : Expr
  iv : Expr
  /-- `T.argwise f`, evaluated once per symbol. -/
  argwise : IO.Ref (Std.HashMap Expr Bool)
  /-- The normal forms of the concrete terms, evaluated once each. -/
  concrete : IO.Ref (Std.HashMap Expr Expr)
  /-- The rules the leaf mentions. -/
  rules : IO.Ref (Array Expr)

/-- The message and time variables bound by the quantifiers above. -/
structure Env where
  terms : List (Nat × Expr) := []
  times : List (Nat × Expr) := []

/-- A natural number written as a literal or with `Nat.succ`/`Nat.zero`/`OfNat`. -/
partial def natOf? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    match_expr e with
    | Nat.zero => some 0
    | Nat.succ n => (natOf? n).map (· + 1)
    | OfNat.ofNat _ n _ => natOf? n
    | _ => none

/-- The index of a `TermMetaId.mk n` / `TimeMetaId.mk n`. -/
def idOf (e : Expr) : MetaM Nat := do
  match natOf? e.appArg! with
  | some n => pure n
  | none => throwError "realize: the id{indentExpr e}\nis not a literal"

/-- The elements of a list literal. -/
partial def listElems (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  match_expr e with
  | List.nil _ => return acc
  | List.cons _ hd tl => listElems tl (acc.push hd)
  | _ => throwError "realize: expected a list literal{indentExpr e}"

/-- Normalize a constructor tree through the kernel (as `kernelNormalize` of the tactics). -/
partial def kernelNormal (e : Expr) : MetaM Expr := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let .const n _ := fn | return e
  let some (.ctorInfo ci) := (← getEnv).find? n | return e
  let args := e.getAppArgs
  let mut newArgs := args
  for i in [ci.numParams : args.size] do
    unless ← isProof args[i]! do
      newArgs := newArgs.set! i (← kernelNormal args[i]!)
  return mkAppN fn newArgs

def RCtx.isArgwise (r : RCtx) (f : Expr) : MetaM Bool := do
  if let some b := (← r.argwise.get)[f]? then return b
  let v ← kernelWhnf (mkApp3 (mkConst ``GTheory.argwise) r.sig r.theory f)
  let b := v.isConstOf ``Bool.true
  unless b || v.isConstOf ``Bool.false do
    throwError "realize: `argwise` did not evaluate at{indentExpr f}"
  r.argwise.modify (·.insert f b)
  return b

def RCtx.normTerm (r : RCtx) (t : Expr) : Expr :=
  mkApp3 (mkConst ``GTheory.normTerm) r.sig r.theory t

def RCtx.normConcrete (r : RCtx) (t : Expr) : MetaM Expr := do
  if let some v := (← r.concrete.get)[t]? then return v
  let v ← kernelNormal (r.normTerm t)
  r.concrete.modify (·.insert t v)
  return v

/-- `realTerm T nv p` on the literal pattern `p`, unfolded. -/
partial def bTerm (r : RCtx) (env : Env) (p : Expr) : MetaM Expr := do
  match_expr p with
  | GTermPattern.metaVar _ id =>
      match env.terms.lookup (← idOf id) with
      | some t => pure t
      | none => pure (mkApp r.nv id)
  | GTermPattern.concrete _ t => r.normConcrete t
  | GTermPattern.func tsig f args =>
      let as ← (← listElems args).mapM (bTerm r env)
      let lst ← mkListLit (mkApp (mkConst ``GTerm) tsig) as.toList
      let app := mkApp3 (mkConst ``GTerm.func) tsig f lst
      if ← r.isArgwise f then pure app else pure (r.normTerm app)
  | _ => throwError "realize: expected a literal term pattern{indentExpr p}"

def bTerms (r : RCtx) (env : Env) (tsig args : Expr) : MetaM Expr := do
  let as ← (← listElems args).mapM (bTerm r env)
  mkListLit (mkApp (mkConst ``GTerm) tsig) as.toList

/-- The term signature a pattern argument is over, read off the pattern's own type. -/
def tsigOf (p : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType p)
  match_expr ty with
  | GTermPattern tsig => pure tsig
  | _ => throwError "realize: not a term pattern{indentExpr p}"

/-- `realFact T nv F`, unfolded. -/
def bFact (r : RCtx) (env : Env) (F : Expr) : MetaM Expr := do
  match_expr F with
  | GFactPattern.In sig t => return mkApp2 (mkConst ``GFact.In) sig (← bTerm r env t)
  | GFactPattern.Out sig t => return mkApp2 (mkConst ``GFact.Out) sig (← bTerm r env t)
  | GFactPattern.Fr sig t => return mkApp2 (mkConst ``GFact.Fr) sig (← bTerm r env t)
  | GFactPattern.KD sig t => return mkApp2 (mkConst ``GFact.KD) sig (← bTerm r env t)
  | GFactPattern.KU sig t => return mkApp2 (mkConst ``GFact.KU) sig (← bTerm r env t)
  | GFactPattern.ProtoFact sig s args =>
      let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature)
        (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
      return mkApp3 (mkConst ``GFact.ProtoFact) sig s (← bTerms r env tsig args)
  | _ => throwError "realize: expected a literal fact pattern{indentExpr F}"

/-- `realAction T nv A`, unfolded. -/
def bAction (r : RCtx) (env : Env) (A : Expr) : MetaM Expr := do
  match_expr A with
  | GActionPattern.Fresh asig t => return mkApp2 (mkConst ``GAction.Fresh) asig (← bTerm r env t)
  | GActionPattern.K asig t => return mkApp2 (mkConst ``GAction.K) asig (← bTerm r env t)
  | GActionPattern.KU asig t => return mkApp2 (mkConst ``GAction.KU) asig (← bTerm r env t)
  | GActionPattern.ProtoAction asig a args =>
      let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature) asig
      return mkApp3 (mkConst ``GAction.ProtoAction) asig a (← bTerms r env tsig args)
  | _ => throwError "realize: expected a literal action pattern{indentExpr A}"

def bTime (r : RCtx) (env : Env) (slot : Expr) : MetaM Expr := do
  match env.times.lookup (← idOf slot) with
  | some k => pure k
  | none => pure (mkApp r.iv slot)

/-- `realAtom registry dt nv iv a`, unfolded. -/
def bAtom (r : RCtx) (env : Env) (a : Expr) : MetaM Expr := do
  match_expr a with
  | FormulaAtom.action _ A i =>
      return mkApp4 (mkConst ``GDetailedTrace.actionAtIdx) r.sig r.dt (← bAction r env A)
        (← bTime r env i)
  | FormulaAtom.tLt _ i j => mkAppM ``LT.lt #[← bTime r env i, ← bTime r env j]
  | FormulaAtom.tEq _ i j => mkEq (← bTime r env i) (← bTime r env j)
  | FormulaAtom.mEq _ x y => mkEq (← bTerm r env x) (← bTerm r env y)
  | _ => throwError "realize: expected a literal atom{indentExpr a}"

/-- `realF registry dt φ nv iv`, unfolded. -/
partial def bFormula (r : RCtx) (env : Env) (φ : Expr) : MetaM Expr := do
  let termTy := mkApp (mkConst ``GProtocolSignature.GTerm) r.sig
  -- the hypotheses of a message quantifier of sort `s` about its variable `t`
  let sortHyps (s t : Expr) : MetaM (Array Expr) := do
    let norm ← mkEq (r.normTerm t) t
    if s.isConstOf ``VarSort.msg then return #[norm]
    else if s.isConstOf ``VarSort.fresh then return #[norm, ← mkAppM ``GTerm.IsFresh #[t]]
    else if s.isConstOf ``VarSort.pub then return #[norm, ← mkAppM ``GTerm.IsConst #[t]]
    else throwError "realize: expected a literal sort{indentExpr s}"
  match_expr φ with
  | NNFFormula.tt _ => return mkConst ``True
  | NNFFormula.ff _ => return mkConst ``False
  | NNFFormula.atom _ pol a =>
      let p ← bAtom r env a
      if pol.isConstOf ``Bool.true then return p
      else if pol.isConstOf ``Bool.false then return mkNot p
      else throwError "realize: expected a literal polarity{indentExpr pol}"
  | NNFFormula.and _ a b => return mkAnd (← bFormula r env a) (← bFormula r env b)
  | NNFFormula.or _ a b => return mkOr (← bFormula r env a) (← bFormula r env b)
  | NNFFormula.allM _ s x body =>
      let n ← idOf x
      withLocalDeclD `t termTy fun t => do
        let body' ← bFormula r { env with terms := (n, t) :: env.terms } body
        let hyps ← sortHyps s t
        let body' ← hyps.foldrM (fun h acc => mkArrow h acc) body'
        mkForallFVars #[t] body'
  | NNFFormula.exM _ s x body =>
      let n ← idOf x
      withLocalDeclD `t termTy fun t => do
        let body' ← bFormula r { env with terms := (n, t) :: env.terms } body
        let hyps ← sortHyps s t
        let body' := hyps.foldr (fun h acc => mkAnd h acc) body'
        mkAppM ``Exists #[← mkLambdaFVars #[t] body']
  | NNFFormula.allT _ i body =>
      let n ← idOf i
      withLocalDeclD `k (mkConst ``Nat) fun k => do
        mkForallFVars #[k] (← bFormula r { env with times := (n, k) :: env.times } body)
  | NNFFormula.exT _ i body =>
      let n ← idOf i
      withLocalDeclD `k (mkConst ``Nat) fun k => do
        mkAppM ``Exists
          #[← mkLambdaFVars #[k] (← bFormula r { env with times := (n, k) :: env.times } body)]
  | _ => throwError "realize: expected a literal formula{indentExpr φ}"

/-- `realC registry dt nv iv c`, unfolded. -/
def bConstraint (r : RCtx) (c : Expr) : MetaM Expr := do
  let env : Env := {}
  match_expr c with
  | Constraint.formula _ φ => bFormula r env φ
  | Constraint.frPremise sig n slot =>
      return mkApp4 (mkConst ``LinPremAt) r.sig r.dt
        (mkApp2 (mkConst ``GFact.Fr) sig (← bTerm r env n)) (← bTime r env slot)
  | Constraint.factInState _ F slot =>
      return mkApp5 (mkConst ``InState) r.sig r.registry r.dt (← bFact r env F)
        (← bTime r env slot)
  | Constraint.premiseAt _ F slot =>
      return mkApp4 (mkConst ``PremAt) r.sig r.dt (← bFact r env F) (← bTime r env slot)
  | Constraint.conclusionAt _ F slot =>
      return mkApp4 (mkConst ``ConcAt) r.sig r.dt (← bFact r env F) (← bTime r env slot)
  | Constraint.termCondition _ cond =>
      match_expr cond with
      | GTermCondition.isFresh _ p => mkAppM ``GTerm.IsFresh #[← bTerm r env p]
      | GTermCondition.isConst _ p => mkAppM ``GTerm.IsConst #[← bTerm r env p]
      | _ => throwError "realize: expected a literal side condition{indentExpr cond}"
  | Constraint.ruleAt _ rule slot =>
      unless (← r.rules.get).contains rule do r.rules.modify (·.push rule)
      return mkApp4 (mkConst ``RuleAt) r.sig r.dt rule (← bTime r env slot)
  | _ => throwError "realize: expected a literal constraint{indentExpr c}"

/-- Which constraints a prelude realizes: all of them, or only those of the kinds a closer
reads (the others are dropped: a realized context stays realized without them). -/
inductive Keep where
  | all
  /-- Only the formulas whose atoms are all on time points. -/
  | time
  /-- Formulas, sort conditions and rules: no state, premise or conclusion facts. -/
  | noFacts

/-- The formula has only time-point atoms. -/
partial def timeOnly (φ : Expr) : Bool :=
  match_expr φ with
  | NNFFormula.tt _ => true
  | NNFFormula.ff _ => true
  | NNFFormula.atom _ _ a =>
      match_expr a with
      | FormulaAtom.tLt _ _ _ => true
      | FormulaAtom.tEq _ _ _ => true
      | _ => false
  | NNFFormula.and _ a b => timeOnly a && timeOnly b
  | NNFFormula.or _ a b => timeOnly a && timeOnly b
  | NNFFormula.allT _ _ body => timeOnly body
  | NNFFormula.exT _ _ body => timeOnly body
  | _ => false

def Keep.keeps (k : Keep) (c : Expr) : Bool :=
  match k with
  | .all => true
  | .time =>
      match_expr c with
      | Constraint.formula _ φ => timeOnly φ
      | _ => false
  | .noFacts =>
      match_expr c with
      | Constraint.formula _ _ => true
      | Constraint.termCondition _ _ => true
      | Constraint.ruleAt _ _ _ => true
      | _ => false

/-- The adjacency `∀ k, ¬(#a < k) ∨ ¬(k < #b)` (`Constraint.adjacent`): its two slots. -/
def adjacency? (c : Expr) : MetaM (Option (Expr × Expr)) := do
  match_expr c with
  | Constraint.formula _ φ =>
    match_expr φ with
    | NNFFormula.allT _ k body =>
      match_expr body with
      | NNFFormula.or _ l r =>
        match_expr l with
        | NNFFormula.atom _ pl al =>
          match_expr r with
          | NNFFormula.atom _ pr ar =>
            match_expr al with
            | FormulaAtom.tLt _ a k' =>
              match_expr ar with
              | FormulaAtom.tLt _ k'' b =>
                let n ← idOf k
                if pl.isConstOf ``Bool.false && pr.isConstOf ``Bool.false && (← idOf k') == n
                    && (← idOf k'') == n && (← idOf a) != n && (← idOf b) != n then
                  return some (a, b)
                else return none
              | _ => return none
            | _ => return none
          | _ => return none
        | _ => return none
      | _ => return none
    | _ => return none
  | _ => return none

/-- What the fast prelude adds after the constraints. -/
structure Extras where
  /-- For every rule the context places at a slot, that the step is an instance of the rule
  (`ruleAt_stepInst`): every premise, action and conclusion of the step is one of the rule's,
  under one valuation. -/
  instances : Bool := false
  /-- The trace facts the lemmas on fresh names and on the redundancy criteria take as
  hypotheses: `registry.frFromFresh`, and `KUUnique`, `KDUnique`, `KDBeforeKU` where the
  criteria's evidence has them. -/
  traceFacts : Bool := false
  /-- The facts about the carrier the theory lemmas read (`addTheoryFacts`). -/
  theoryFacts : Bool := false

/-- Assert `name : ty := pf` and introduce it. -/
def assertIntro (g : MVarId) (name : Name) (ty pf : Expr) : MetaM MVarId := do
  return (← (← g.assert name ty pf).intro1P).2

/-- The hypothesis of the local context whose type's head is `c`. -/
def findHyp? (c : Name) : MetaM (Option (FVarId × Expr)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR d.type
    if ty.getAppFn.isConstOf c then return some (d.fvarId, ty)
  return none

/-- Add the trace facts (`Extras.traceFacts`). -/
def addTraceFacts (g : MVarId) (sig registry : Expr) : MetaM MVarId := g.withContext do
  let mut g := g
  -- `registry.frFromFresh`, when the registry passes the decidable check
  let chk := mkApp2 (mkConst ``GRuleRegistry.frFromFreshB) sig registry
  if (← kernelWhnf chk).isConstOf ``Bool.true then
    let hB ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
      (← mkEq chk (mkConst ``Bool.true))
    g ← assertIntro g `hff (mkApp2 (mkConst ``GRuleRegistry.frFromFresh) sig registry)
      (← mkAppM `Tamalean.Core.GRuleRegistry.frFromFresh_of_B #[hB])
  -- what the criteria's evidence has
  let some (_, hnTy) ← g.withContext (findHyp? `Tamalean.Core.RedundancyCriteria.NonRedundant)
    | return g
  let R := hnTy.getAppArgs[2]!
  let ev ← synthInstance (← mkAppM `Tamalean.Core.Refutation.Checker.ReductionEvidence #[R])
  let evs ← synthInstance
    (← mkAppOptM `Tamalean.Core.Refutation.Checker.ReductionEvidenceSound
      #[none, none, some R, some ev])
  for (flag, sound, name) in
      [(`Tamalean.Core.Refutation.Checker.ReductionEvidence.kuUnique,
          `Tamalean.Core.Refutation.Checker.ReductionEvidenceSound.kuUnique_sound, `hkuUnique),
        (`Tamalean.Core.Refutation.Checker.ReductionEvidence.kdUnique,
          `Tamalean.Core.Refutation.Checker.ReductionEvidenceSound.kdUnique_sound, `hkdUnique),
        (`Tamalean.Core.Refutation.Checker.ReductionEvidence.kdBeforeKu,
          `Tamalean.Core.Refutation.Checker.ReductionEvidenceSound.kdBeforeKu_sound,
          `hkdBeforeKu)] do
    let flagE ← mkAppOptM flag #[none, none, some R, some ev]
    if (← kernelWhnf flagE).isConstOf ``Bool.true then
      let hflag ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
        (← mkEq flagE (mkConst ``Bool.true))
      let pf ← mkAppOptM sound #[none, none, some R, some ev, some evs, some hflag]
      g ← assertIntro g name (← inferType pf) pf
  return g

/-- Add the facts about the carrier the theory lemmas read: `T.openSubst = b`, and
`T.alienOpaque f = b` for every symbol of the signature (each by `rfl`, evaluated by the
kernel). -/
def addTheoryFacts (g : MVarId) (sig registry : Expr) : MetaM MVarId := g.withContext do
  let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
  let mut g := g
  let boolFact (e : Expr) : MetaM (Option (Expr × Expr)) := do
    let v ← kernelWhnf e
    unless v.isConstOf ``Bool.true || v.isConstOf ``Bool.false do return none
    let ty ← mkEq e v
    return some (ty, ← mkExpectedTypeHint (← mkEqRefl v) ty)
  if let some (ty, pf) ← boolFact (mkApp2 (mkConst ``GTheory.openSubst) sig theory) then
    g ← assertIntro g `hopen ty pf
  let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature)
    (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
  let funs ← listElems (← kernelNormal (mkApp (mkConst ``GTermSignature.funSymbols) tsig))
  for f in funs, k in [0:funs.size] do
    if let some (ty, pf) ← boolFact (mkApp3 (mkConst ``GTheory.alienOpaque) sig theory f) then
      g ← g.withContext <| assertIntro g (Name.mkSimple s!"halien{k}") ty pf
  return g

/-- **The fast prelude**, on a goal `CtxRealized registry dt lit → False` with a literal
context.  With `keep ≠ .all`, the constraints it does not keep are cleared: they stay in the
statement the kernel checks and cost the automation nothing. -/
def realizeFast (keep : Keep := .all) (extras : Extras := {}) : TacticM Unit := do
  let g ← getMainGoal
  let (hs, g') ← g.withContext do
    let (sig, registry, dt, lit) ← parseInteractiveGoal g
    let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
    -- `ctxRealized_elim`
    let cons ← listElems lit
    let valTy := mkApp (mkConst ``GProtocolSignature.TermValuation) sig
    let mTy ← withLocalDeclD `nv valTy fun nv =>
      withLocalDeclD `iv (mkConst ``TimeValuation) fun iv => do
        let hnvTy ← withLocalDeclD `x (mkConst ``TermMetaId) fun x => do
          let nx := mkApp nv x
          mkForallFVars #[x] (← mkEq (mkApp3 (mkConst ``GTheory.normTerm) sig theory nx) nx)
        let imp := mkAppN (mkConst ``RealImp)
          #[sig, registry, dt, nv, iv, mkConst ``False, lit]
        mkForallFVars #[nv, iv] (← mkArrow hnvTy imp)
    let m ← mkFreshExprSyntheticOpaqueMVar mTy
    g.assign (mkAppN (mkConst ``ctxRealized_elim) #[sig, registry, dt, lit, m])
    let (fvs, g1) ← m.mvarId!.introN 3 [`nv, `iv, `hnv]
    g1.withContext do
      let r : RCtx := {
        sig, registry, theory, dt, nv := .fvar fvs[0]!, iv := .fvar fvs[1]!
        argwise := ← IO.mkRef {}, concrete := ← IO.mkRef {}, rules := ← IO.mkRef #[] }
      -- the constraints, unfolded; one that is not kept stays folded and is cleared below
      let mut props : Array Expr := #[]
      let mut kept : Array Bool := #[]
      for c in cons do
        if keep.keeps c then
          props := props.push (← try bConstraint r c catch e =>
            throwError "realize: constraint {props.size}{indentExpr c}\nfails: {e.toMessageData}")
          kept := kept.push true
        else
          props := props.push
            (mkAppN (mkConst ``realC) #[sig, registry, dt, r.nv, r.iv, c])
          kept := kept.push false
      let target ← props.foldrM (fun p acc => mkArrow p acc) (mkConst ``False)
      let g2 ← try g1.replaceTargetDefEq target catch e =>
        throwError "realize: the target{indentExpr target}\nfails: {e.toMessageData}" 
      let names := (List.range props.size).map fun k => Name.mkSimple s!"h{k}"
      let (hs, g3) ← g2.introN props.size names
      -- drop what is not kept
      let drop := (hs.zip kept).filterMap fun (h, k) => if k then none else some h
      let g3 ← g3.tryClearMany drop
      -- the names of the rules
      let mut g4 := g3
      for rule in ← r.rules.get, k in [0:(← r.rules.get).size] do
        let nameE := mkApp2 (mkConst ``GLawfulProtocolRule.name) sig rule
        let v ← kernelWhnf nameE
        if let .lit (.strVal _) := v then
          let ty ← mkEq nameE v
          let pf ← mkExpectedTypeHint (← mkEqRefl v) ty
          g4 ← g4.withContext <| assertIntro g4 (Name.mkSimple s!"hrule{k}") ty pf
      -- adjacencies, as arithmetic
      for c in cons, h in hs, k in [0:cons.size] do
        if kept[k]! then
          if let some (a, b) ← adjacency? c then
            let ia := mkApp r.iv a
            let ib := mkApp r.iv b
            let ty ← mkAppM ``LE.le #[ib, ← mkAppM ``HAdd.hAdd #[ia, mkNatLit 1]]
            let pf ← g4.withContext <|
              mkAppOptM ``adjacent_le #[some ia, some ib, some (.fvar h)]
            g4 ← g4.withContext <| assertIntro g4 (Name.mkSimple s!"hadj{k}") ty pf
      -- the trace facts
      if extras.traceFacts then
        g4 ← g4.withContext <| addTraceFacts g4 sig registry
      if extras.theoryFacts then
        g4 ← g4.withContext <| addTheoryFacts g4 sig registry
      -- every placed rule's step is an instance of the rule
      if extras.instances then
        let some (htr, _) ← g4.withContext (findHyp? `Tamalean.Core.GRuleRegistry.DetailedTraces)
          | throwError "realize: no `DetailedTraces` hypothesis"
        let mut n := 0
        for c in cons, h in hs, k in [0:cons.size] do
          unless kept[k]! do continue
          let rule? := match_expr c with
            | Constraint.ruleAt _ rule slot => some (rule, slot)
            | _ => none
          let some (rule, slot) := rule? | continue
          let i := mkApp r.iv slot
          -- `∃ ρ, StepInst registry dt rule i ρ`, opened
          let ex ← g4.withContext <| mkAppOptM ``ruleAt_stepInst
            #[some sig, some registry, some dt, some (.fvar htr), some rule, some i, some (.fvar h)]
          let rhoName := Name.mkSimple s!"ρ{n}"
          let gAll ← g4.withContext do
            let goalTy ← g4.getType
            let instOf (ρ : Expr) := mkAppN (mkConst ``StepInst) #[sig, registry, dt, rule, i, ρ]
            -- the three statements, unfolded on the rule's literal lists
            let r' (ρ : Expr) : RCtx := { r with nv := ρ }
            let rulePats (proj : Name) : MetaM (Array Expr) := do
              listElems (← kernelNormal (mkApp2 (mkConst proj) sig
                (mkApp2 (mkConst ``GLawfulProtocolRule.rule) sig rule)))
            let prems ← rulePats ``GProtocolRule.premises
            let acts ← rulePats ``GProtocolRule.actions
            let concs ← rulePats ``GProtocolRule.conclusions
            let disj (x : Expr) (alts : Array Expr) : MetaM Expr := do
              if alts.isEmpty then return mkConst ``False
              let eqs ← alts.mapM fun a => mkEq x a
              return eqs.pop.foldr (fun e acc => mkOr e acc) eqs.back!
            let factTy := mkApp (mkConst ``GFact) sig
            let actTy := mkApp (mkConst ``GAction)
              (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
            let stmts (ρ : Expr) : MetaM (Array Expr) := do
              let pP ← withLocalDeclD `f factTy fun f => do
                mkForallFVars #[f] (← mkArrow (mkApp4 (mkConst ``PremAt) sig dt f i)
                  (← disj f (← prems.mapM (bFact (r' ρ) {}))))
              let pA ← withLocalDeclD `a actTy fun a => do
                mkForallFVars #[a] (← mkArrow
                  (mkApp4 (mkConst ``GDetailedTrace.actionAtIdx) sig dt a i)
                  (← disj a (← acts.mapM (bAction (r' ρ) {}))))
              let pC ← withLocalDeclD `f factTy fun f => do
                mkForallFVars #[f] (← mkArrow (mkApp4 (mkConst ``ConcAt) sig dt f i)
                  (← disj f (← concs.mapM (bFact (r' ρ) {}))))
              let pN ← withLocalDeclD `x (mkConst ``TermMetaId) fun x => do
                let ρx := mkApp ρ x
                mkForallFVars #[x] (← mkEq (r.normTerm ρx) ρx)
              return #[pN, pP, pA, pC]
            -- `Exists.elim ex (fun ρ hinst => ?new ρ hinst.normal hinst.prem hinst.act hinst.conc)`
            let valTy := mkApp (mkConst ``GProtocolSignature.TermValuation) sig
            let names := #["hnorm", "hprem", "hact", "hconc"].map
              fun s => Name.mkSimple s!"{s}{n}"
            -- the statements as functions of `ρ`, and the new goal's type
            let (psFn, newTy) ← withLocalDeclD rhoName valTy fun ρ => do
              let ps ← stmts ρ
              let newTy ← (ps.zip names).foldrM
                (fun (p, nm) acc => pure (Lean.mkForall nm .default p acc)) goalTy
              pure (← ps.mapM (mkLambdaFVars #[ρ] ·), ← mkForallFVars #[ρ] newTy)
            let new ← mkFreshExprSyntheticOpaqueMVar newTy
            let lam ← withLocalDeclD rhoName valTy fun ρ => do
              withLocalDeclD `hinst (instOf ρ) fun hinst => do
                let projs := #[``StepInst.normal, ``StepInst.prem, ``StepInst.act, ``StepInst.conc]
                let vals ← (projs.zip psFn).mapM fun (proj, pFn) => do
                  mkExpectedTypeHint (← mkAppM proj #[hinst]) (pFn.beta #[ρ])
                mkLambdaFVars #[ρ, hinst] (mkAppN (mkApp new ρ) vals)
            g4.assign (← mkAppOptM ``Exists.elim #[none, none, some goalTy, some ex, some lam])
            pure new.mvarId!
          let (_, g5) ← gAll.introN 5 [rhoName, Name.mkSimple s!"hnorm{n}",
            Name.mkSimple s!"hprem{n}", Name.mkSimple s!"hact{n}", Name.mkSimple s!"hconc{n}"]
          g4 := g5
          n := n + 1
      pure (hs, g4)
  let _ := hs
  replaceMainGoal [g']

end Tamalean.Test.LeanLeaves
