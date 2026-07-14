import TamaleanCore.ReplayTactic
import TamaleanCore.RefutationChecker

/-!
# `check`: prove a `tamarinProperty` via the verified `checkPlan_sound`

`check planTerm` discharges a `tamarinProperty` goal by **reflecting** it into a
seeded constraint context and applying the verified Phase-B function checker
`checkPlan_sound` + `decide` — eliminating the per-proof boilerplate (the `set qv`,
the `pat.eval qv = …` rewrites, the seed context, and the `CtxRealized`
realisation).  Unlike `replay` (which *interprets* the plan interactively), `check`
builds a kernel proof term whose correctness rests entirely on `checkPlan_sound`.

It is built **MetaM-native**: the seed `Ctx`, the `iv : TimeValuation`, the
`CtxRealized` witness (via `List.forall_mem_cons`), the `not_exists` transport, the
`Classical.byContradiction` wrapper, and the `checkPlan_sound` application are all
constructed as `Expr`s and `assign`ed.  The only localized tactic is `proveEvalEq`,
a `simp` sub-lemma for each `pat.eval qv = <observed>` equation.

It reuses `ReplayTactic`'s reflection helpers (`collectObsPatterns`/`buildReplayQv`/
`collectActionBinds`/`splitAnd`/`rewriteWith`/`getListExprs`) and is **general**
over the supported consequent shapes: `Eq` of two antecedent timepoints
(collision) and `∃ j, dt.actionAtIdx C j` (reachability).
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore
open Lean Lean.Meta Lean.Elab.Tactic Lean.Elab.Term

/-- Reflect a concrete `GTerm` `Expr` into a `GTermPattern` `Expr`, matching
against the recovered bindings `binds : metaId ↦ term`: a sub-term defeq to a
bound term becomes the corresponding `.metaVar`; a `GTerm.func` recurses
structurally; anything else is `.concrete`.  This is the consequent-side analogue
of `tamarin_check`'s `termToPat` (which matches `fvar`s against the quantified
variables); here the match is by definitional equality against the bound terms,
so the reflected pattern evaluates back to the original term under `qv`. -/
private partial def reflectTermPat (tsig : Expr) (binds : Array (Nat × Expr)) (e : Expr) :
    MetaM Expr := do
  -- a sub-term that *is* one of the bound terms reflects to its meta variable
  for (k, t) in binds do
    if ← isDefEq e t then
      let mid ← mkAppM ``TermMetaId.mk #[mkNatLit k]
      return ← mkAppOptM ``GTermPattern.metaVar #[some tsig, some mid]
  match (← whnf e).getAppFnArgs with
  | (``GTerm.func, #[_, f, args]) =>
    let elems ← getListExprs args
    let pats ← elems.mapM (reflectTermPat tsig binds)
    let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
    mkAppOptM ``GTermPattern.func #[some tsig, some f, some patList]
  | _ => mkAppM ``GTermPattern.concrete #[e]

/-- Reflect a concrete `GAction` `Expr` into a `GActionPattern` `Expr`, matching
its argument terms against `binds` (`reflectTermPat`).  Used to turn the negated
reachability consequent's action `C` into a pattern `Cpat` with `Cpat.eval qv = C`. -/
private def reflectActionPat (sig tsig : Expr) (binds : Array (Nat × Expr)) (e : Expr) :
    MetaM Expr := do
  match (← whnf e).getAppFnArgs with
  | (``GAction.Fresh, #[_, t]) =>
    mkAppOptM ``GActionPattern.Fresh #[some sig, some (← reflectTermPat tsig binds t)]
  | (``GAction.K, #[_, t]) =>
    mkAppOptM ``GActionPattern.K #[some sig, some (← reflectTermPat tsig binds t)]
  | (``GAction.KU, #[_, t]) =>
    mkAppOptM ``GActionPattern.KU #[some sig, some (← reflectTermPat tsig binds t)]
  | (``GAction.ProtoAction, #[_, a, args]) =>
    let elems ← getListExprs args
    let pats ← elems.mapM (reflectTermPat tsig binds)
    let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
    mkAppOptM ``GActionPattern.ProtoAction #[some sig, some a, some patList]
  | _ => throwError "check: unsupported consequent action{indentExpr e}"

/-- Prove `pat.eval qv = observed` (an `eval` equation) by discharging a fresh
metavariable with `simp` — the *only* localized tactic in `check`, used as a
sub-lemma exactly as `replay`'s `consumes`/`actionOrigin` do.  Returns the proof. -/
private def proveEvalEq (lhs observed : Expr) : MetaM Expr := do
  let goalTy ← mkEq lhs observed
  let mv ← mkFreshExprMVar goalTy
  let (rem, _) ← Lean.Elab.runTactic mv.mvarId!
    (← `(tactic| simp [GActionPattern.eval, GFactPattern.eval, GTermPattern.eval, List.getD]))
  unless rem.isEmpty do
    throwError "check: could not prove the eval equation{indentExpr goalTy}"
  instantiateMVars mv

/-- Build the seed `Ctx` (constraint `List`) Expr from the `observed` constraints
(slots `⟨0⟩ … ⟨n-1⟩`) and the consequent `tail` constraint. -/
private def mkSeedCtx (sig : Expr) (obsCons : Array Expr) (tails : Array Expr) : MetaM Expr := do
  let cTy ← mkAppM ``Constraint #[sig]
  mkListLit cTy (obsCons.toList ++ tails.toList)

/-- Build `iv : TimeValuation = fun s => [tp₀, …].getD s.val 0`, a `TimeMetaId → Nat`
mapping slot `k` to the `k`-th recorded antecedent timepoint. -/
private def mkIv (timepoints : Array Expr) : MetaM Expr := do
  let tpList ← mkListLit (mkConst ``Nat) timepoints.toList
  withLocalDeclD `s (mkConst ``TimeMetaId) fun sVar => do
    let sVal ← mkAppM ``TimeMetaId.val #[sVar]
    mkLambdaFVars #[sVar] (← mkAppM ``List.getD #[tpList, sVal, mkNatLit 0])

/-- Build the realisation function `∀ c ∈ seed, c.holds registry dt qv iv` from the
per-constraint proofs `pfs` (aligned with `seed`'s elements), nesting
`List.forall_mem_cons.mpr ⟨pf₀, … List.forall_mem_nil⟩`.  Each `pfₖ` is checked to
be defeq to its `holds` obligation (so a defeq proof — e.g. an `observed`'s
rewritten hypothesis after `iv ⟨k⟩` reduces — is accepted). -/
private def mkRealFn (registry dt qv iv seed : Expr) (cons : Array Expr) (pfs : Array Expr) :
    MetaM Expr := do
  -- the predicate `fun c => c.holds registry dt qv iv`
  let cTy ← inferType cons[0]!
  let pred ← withLocalDeclD `c cTy fun cVar => do
    mkLambdaFVars #[cVar] (← mkAppM ``Constraint.holds #[registry, dt, qv, iv, cVar])
  -- fold from the right: nil, then `forall_mem_cons.mpr ⟨pfₖ, acc⟩`
  let nilPf ← mkAppOptM ``List.forall_mem_nil #[some cTy, some pred]
  let mut acc := nilPf
  let mut tailList ← mkListLit cTy []
  for k in [0:cons.size] do
    let i := cons.size - 1 - k
    let c := cons[i]!
    -- coerce `pfs[i]` to the exact `holds` obligation for `c` (defeq)
    let obl ← mkAppM ``Constraint.holds #[registry, dt, qv, iv, c]
    let pf ← do
      let p := pfs[i]!
      unless ← isDefEq (← inferType p) obl do
        throwError "check: realisation proof for constraint{indentExpr c}\n\
          has type{indentExpr (← inferType p)}\nbut the obligation is{indentExpr obl}"
      mkExpectedTypeHint p obl
    let pair ← mkAppM ``And.intro #[pf, acc]
    let iff ← mkAppOptM ``List.forall_mem_cons #[some cTy, some pred, some c, some tailList]
    acc ← mkAppM ``Iff.mpr #[iff, pair]
    tailList ← mkAppM ``List.cons #[c, tailList]
  -- `acc : ∀ x ∈ seed, pred x`; confirm it matches the seed
  unless ← isDefEq tailList seed do
    throwError "check: rebuilt seed list does not match the constructed seed"
  return acc

/-- Process the consequent (the goal after intros) into **all candidate tail seed
constraints** — one per reachable disjunct — each paired with a thunk producing its
realisation proof from the original by-contra hypothesis `hne : ¬ <whole consequent>`.
The caller lets the *plan* select which candidate it proves (the one whose seed
`checkPlan` accepts), so the disjunct choice is a-priori and deterministic — no blind
retry.  Recurses on the consequent's *shape*:

* `A ∨ B`: collect candidates from **both** disjuncts (a disjunct whose shape we can't
  reflect — e.g. the `Reveal & Honest` escape — contributes none).  `¬(A ∨ B)` yields
  `¬A`/`¬B` via `fun h => hne (Or.inl/​inr h)`, threaded into each side's `negThunk`.
* `Eq lhs rhs` (collision): tail `neIdx ⟨kl⟩ ⟨kr⟩` of the two timepoints' slots;
  realisation = the (negated) hypothesis `¬(lhs = rhs)`.
* `∃ j, dt.actionAtIdx C j` (reachability): tail `noAction Cpat`; realisation =
  `¬∃ …` transported through `not_exists` and `Cpat.eval qv = C`.

`negThunk` maps the original `hne` to `¬ conseqTy` for the current level (identity at
the top; composed with the `Or.inl`/`Or.inr` trick when descending into a disjunct). -/
private partial def processConseq (sig tsig qv : Expr) (g2 : MVarId)
    (binds : Array (Nat × Expr)) (timepoints : Array Expr)
    (conseqTy : Expr) (negThunk : Expr → MetaM Expr) :
    MetaM (Array (Expr × (Expr → MetaM Expr))) := do
  match (← whnfR conseqTy).getAppFnArgs with
  | (``Or, #[a, b]) =>
    -- `¬(a ∨ b)` ⟹ `¬a := fun ha => nab (Or.inl ha)` (and `Or.inr` for the right)
    let negLeft := fun (hne : Expr) => do
      let nab ← negThunk hne
      withLocalDeclD `ha a fun ha => do
        mkLambdaFVars #[ha] (.app nab (← mkAppOptM ``Or.inl #[some a, some b, some ha]))
    let negRight := fun (hne : Expr) => do
      let nab ← negThunk hne
      withLocalDeclD `hb b fun hb => do
        mkLambdaFVars #[hb] (.app nab (← mkAppOptM ``Or.inr #[some a, some b, some hb]))
    -- a disjunct whose shape we cannot reflect contributes no candidate
    let la ← (try processConseq sig tsig qv g2 binds timepoints a negLeft catch _ => pure #[])
    let lb ← (try processConseq sig tsig qv g2 binds timepoints b negRight catch _ => pure #[])
    return la ++ lb
  | (``Eq, #[_, lhs, rhs]) =>
    -- collision: `tp_kl = tp_kr`; tail = `neIdx ⟨kl⟩ ⟨kr⟩`, proof = `¬(lhs = rhs)`.
    let findTp := fun (x : Expr) => do
      let mut idx? : Option Nat := none
      for tp in timepoints, k in [0:timepoints.size] do
        if idx?.isNone && (← isDefEq x tp) then idx? := some k
      match idx? with
      | some k => pure k
      | none => throwError "check: an `Eq` consequent timepoint is not an antecedent \
          observation's timepoint{indentExpr x}"
    let kl ← findTp lhs
    let kr ← findTp rhs
    let sl ← mkAppM ``TimeMetaId.mk #[mkNatLit kl]
    let sr ← mkAppM ``TimeMetaId.mk #[mkNatLit kr]
    let tail ← mkAppOptM ``Constraint.neIdx #[some sig, some sl, some sr]
    return #[(tail, negThunk)]
  | (``Exists, #[exDom, lam]) =>
    -- reachability: `∃ j, dt.actionAtIdx C j`; tail = `noAction Cpat`.
    let cAction ← lambdaTelescope lam fun _ body => do
      let b ← whnfR body
      match b.getAppFnArgs with
      | (``GDetailedTrace.actionAtIdx, _) => pure b.getAppArgs[2]!
      | _ => throwError "check: unsupported reachability consequent leaf{indentExpr body}"
    let cpat ← reflectActionPat sig tsig binds cAction
    let cEval ← mkAppM ``GActionPattern.eval #[cpat, qv]
    let hCeq ← proveEvalEq cEval cAction
    let tail ← mkAppOptM ``Constraint.noAction #[some sig, some cpat]
    -- transport `¬ ∃ j, dt.actionAtIdx C j` to `∀ idx, ¬ dt.actionAtIdx (Cpat.eval qv) idx`
    let thunk := fun (hne : Expr) => do
      let nex ← negThunk hne
      let iff ← mkAppOptM ``not_exists #[some exDom, some lam]
      let allNot ← mkAppM ``Iff.mp #[iff, nex]
      rewriteWith g2 allNot (← mkAppM ``Eq.symm #[hCeq])
    return #[(tail, thunk)]
  | _ => throwError "check: unsupported consequent shape{indentExpr conseqTy}"

/-- `check planTerm` proves a `tamarinProperty` goal by reflecting it into a seed
constraint context and applying the verified `checkPlan_sound`. -/
elab "check" planStx:term : tactic => do
  let planExpr ← Lean.Elab.Tactic.elabTerm planStx none
  -- Intro the universal vars, unfold `forallTraces`, intro `htr`/`hfu`/antecedent
  -- exactly as `replay` does.
  let g ← getMainGoal
  let (fvars1, g1) ← g.intros
  let g1u ← g1.deltaTarget (· == ``GRuleRegistry.forallTraces)
  let (fvars2, g2a) ← g1u.intros
  let (hAnd, g2) ← g2a.intro1
  let fvars := fvars1 ++ fvars2
  g2.withContext do
    let mut htr? : Option FVarId := none
    let mut hfu? : Option FVarId := none
    for f in fvars do
      match (← whnfR (← f.getType)).getAppFnArgs with
      | (``GRuleRegistry.DetailedTraces, _) => htr? := some f
      | (``GDetailedTrace.FreshUnique, _) => hfu? := some f
      | _ => pure ()
    let some htr := htr? | throwError "check: no `DetailedTraces` hypothesis in scope"
    let some hfu := hfu? | throwError "check: no `FreshUnique` hypothesis in scope"
    let htrArgs := (← htr.getType).getAppArgs
    let sig := htrArgs[0]!
    let registry := htrArgs[1]!
    let dt := htrArgs[2]!
    let tsig ← mkAppM ``GProtocolSignature.toGTermSignature #[sig]
    -- The antecedent has one observation per `consumes`/`actionOrigin` in the plan.
    let obsPats ← collectObsPatterns planExpr
    let obs ← splitAnd g2 (Expr.fvar hAnd) obsPats.size
    -- Recover `qv` by matching each observation pattern against its conjunct, and
    -- record each observation's timepoint (arg 3 of its `actionAtIdx` type).
    let mut binds : Array (Nat × Expr) := #[]
    let mut timepoints : Array Expr := #[]
    let mut observeds : Array Expr := #[]
    for pat in obsPats, h in obs do
      let hty ← whnfR (← inferType h)
      let observed := hty.getAppArgs[2]!
      let tp := hty.getAppArgs[3]!
      binds := binds ++ (← collectActionBinds pat observed)
      timepoints := timepoints.push tp
      observeds := observeds.push observed
    let qv ← buildReplayQv tsig binds
    let iv ← mkIv timepoints
    -- For each observation, prove `pat.eval qv = observed`, then rewrite the
    -- hypothesis to `dt.actionAtIdx (pat.eval qv) tp` (defeq to the `observed`
    -- constraint's `holds` once `iv ⟨k⟩` reduces to `tp`).
    let mut obsRw : Array Expr := #[]
    let mut obsCons : Array Expr := #[]
    for pat in obsPats, h in obs, k in [0:obsPats.size] do
      let aEval ← mkAppM ``GActionPattern.eval #[pat, qv]
      let hAeq ← proveEvalEq aEval observeds[k]!
      obsRw := obsRw.push (← rewriteWith g2 h (← mkAppM ``Eq.symm #[hAeq]))
      let slot ← mkAppM ``TimeMetaId.mk #[mkNatLit k]
      obsCons := obsCons.push (← mkAppOptM ``Constraint.observed #[some sig, some pat, some slot])
    -- Seed the negation of **every** reachable consequent disjunct (peeling `∨`):
    -- `¬(A ∨ B)` gives both `¬A` and `¬B`, so every disjunct's tail constraint is
    -- available at once.  The **plan's own `contra`** then closes against whichever
    -- tail its chase reaches — no external selection, no `Or.inl`/`inr`; the plan
    -- decides which disjunct matters (extra, unreached tails are inert).
    let goalTy ← whnfR (← g2.getType)
    let leaves ← processConseq sig tsig qv g2 binds timepoints goalTy pure
    if leaves.isEmpty then
      throwError "check: no reflectable disjunct in the consequent{indentExpr goalTy}"
    let tailCons := leaves.map (·.1)
    let seed ← mkSeedCtx sig obsCons tailCons
    -- `by_contra`: introduce `hne : ¬ goal`, build `False`, abstract, and assign
    -- `Classical.byContradiction`.
    let negGoal ← mkAppM ``Not #[← g2.getType]
    withLocalDeclD `hne negGoal fun hne => do
      let tailPfs ← leaves.mapM (fun (_, thunk) => thunk hne)
      let cons := obsCons ++ tailCons
      let pfs := obsRw ++ tailPfs
      let realFn ← mkRealFn registry dt qv iv seed cons pfs
      -- `⟨qv, iv, realFn⟩ : CtxRealized registry dt seed`.  Both existential motives
      -- are supplied *explicitly* (`mkAppOptM`); inferring them from the witness is
      -- ambiguous (higher-order), so `mkAppM`/`mkExpectedTypeHint` cannot solve them.
      let cTy ← mkAppM ``Constraint #[sig]
      -- `mkAllHolds tv' iv' := ∀ c ∈ seed, c.holds registry dt tv' iv'`
      let mkAllHolds ← withLocalDeclD `tv' (← inferType qv) fun tv' =>
        withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' => do
          let body ← withLocalDeclD `c cTy fun cVar => do
            mkForallFVars #[cVar]
              (← mkArrow (← mkAppM ``Membership.mem #[seed, cVar])
                (← mkAppM ``Constraint.holds #[registry, dt, tv', iv', cVar]))
          mkLambdaFVars #[tv', iv'] body
      -- inner: `∃ iv, innerPred qv iv`, motive `fun iv => mkAllHolds qv iv`
      let innerPred ← withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' => do
        mkLambdaFVars #[iv'] (mkAllHolds.beta #[qv, iv'])
      let inner ← mkAppOptM ``Exists.intro
        #[some (mkConst ``TimeValuation), some innerPred, some iv, some realFn]
      -- outer: `∃ tv, ∃ iv, mkAllHolds tv iv`, motive `fun tv => ∃ iv, mkAllHolds tv iv`
      let outerPred ← withLocalDeclD `tv' (← inferType qv) fun tv' => do
        let innerExTy ← mkAppM ``Exists #[← (do
          withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' =>
            mkLambdaFVars #[iv'] (mkAllHolds.beta #[tv', iv']))]
        mkLambdaFVars #[tv'] innerExTy
      let real ← mkAppOptM ``Exists.intro
        #[some (← inferType qv), some outerPred, some qv, some inner]
      -- the plan accepts the seed (its `contra` closes against the reached disjunct's
      -- tail); re-check by kernel `decide`
      let hchk ← withOptions (·.setNat ``maxRecDepth 8000) do
        mkDecideProof (← mkEq (← mkAppM ``checkPlan #[registry, seed, planExpr])
          (mkConst ``Bool.true))
      let falsePf ← mkAppM ``checkPlan_sound
        #[registry, .fvar htr, .fvar hfu, planExpr, seed, hchk, real]
      let proof ← mkLambdaFVars #[hne] falsePf
      g2.assign (← mkAppM ``Classical.byContradiction #[proof])

end TamaleanCore.Refutation.Checker
