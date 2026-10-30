import Tamalean.Engine.Tactics.RefutationTactic

/-!
# Closing a leaf in Lean's context

A leaf of a refutation is a goal `CtxRealized registry dt ctx → False`: no valuation makes every
constraint of `ctx` hold on the trace `dt`.  The tactics here close it with Lean's own automation,
on the leaf's constraints as hypotheses, instead of with a reflected closer: the constraint store
is the hypothesis context, and the solvers are `omega` and `grind`.

* **The prelude** (`realizeLeaf`, the tactic `realize`) applies the realization lemma
  `Leaf.ctxRealized_elim` of the proof library and *states* the leaf's constraints as hypotheses
  `h₀ … hₙ`, each the unfolding of `Leaf.realC` on its literal constraint over a valuation `nv` of
  normal forms (`hnv`), a valuation `iv` of time points and a provider assignment `π` of the
  trace (`hπ`), which the edges read.  It computes the statements here, as
  terms; nothing checks them in the elaborator, and the kernel checks that they are the unfolding
  when it checks the proof (a definitional equality it decides by computing `Leaf.realC` on the
  literal).  No `simp` runs.  It then adds what the automation cannot compute by itself, each
  fact proved by the kernel's evaluation or by a lemma of the proof library: the name of every
  rule the leaf places (`r.name = "…"`), every adjacency as arithmetic (`Leaf.adjacent_le`),
  `registry.frFromFresh` when the registry's evidence records it, the certificates of the
  merges and the ordering the criteria's evidence enables (on a leaf over non-redundant
  traces), the carrier's flags its laws over atoms read, and the facts of the registry's theory
  when it has a lemma set (`Leaf.LeafTheory`, `theoryFacts`).
* **The closer** (`closeRealized`) runs `omega`, then `grind` restricted to the translation
  lemmas of the proof library (the attribute `tamalean_leaf`) and the lemma sets of the
  registry's theory under a pinned configuration (`leafGrind`).  It is deterministic, has no
  fallback, and either closes the goal or fails.
* **`grind_leaf`** is both, by hand, on a goal `CtxRealized registry dt ctx → False` (the goal the
  step tactics leave): one auxiliary theorem per leaf.  On failure it shows the realized
  hypotheses.
* Every tactic that closes a goal by a plan (`certify`, `certify_leaf`, `certify_all_traces`, the
  combinators, `check`, `check_open`, `check_open_partial`, `rclose`) and the step tactics close
  so the leaves the plan sends to Lean's context (`closeWithLeafPlan`, `handPlanCheckCore`,
  `applyReductionCore`, in `RefutationInteractive.lean`).  `closeWithLeafPlan` hints a leaf the
  closer does not close to its fallback, when a closer modulo the theory judged it closed.

Soundness comes from the kernel alone: a tactic here may fail, and it never makes a goal
closable that is not a theorem.
-/

namespace Tamalean.Core.Refutation.Leaf

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive

/-! ## What the prelude evaluates once

The prelude asks the kernel about the registry: whether the carrier normalizes argument-wise at a
symbol, the names of the rules a leaf places, and the facts every leaf of the registry gets.  A
`Cache` keeps the answers across the leaves of one tactic call, which are all of one registry and
one criteria. -/

/-- The answers of the kernel about one registry, kept across the leaves of one tactic call. -/
structure Cache where
  /-- `T.argwise f`, per symbol. -/
  argwise : IO.Ref (Std.HashMap Expr Bool)
  /-- The name of each rule, as a string literal (`none`: it does not evaluate to one). -/
  ruleNames : IO.Ref (Std.HashMap Expr (Option Expr))
  /-- The facts every leaf gets (`registryFacts`, `theoryFacts`), once computed: name,
  statement, proof. -/
  facts : IO.Ref (Option (Array (Name × Expr × Expr)))
  /-- The `grind` attributes of the registry's theory (`theoryFacts`), once computed. -/
  attrs : IO.Ref (Array String)
  /-- Those of its lemmas on degrees, for a leaf of a group conflict (`theoryFacts`). -/
  groupAttrs : IO.Ref (Array String)
  /-- The facts a leaf of a group conflict gets besides (`argwiseFacts`), once computed. -/
  groupFacts : IO.Ref (Option (Array (Name × Expr × Expr)))
  /-- The facts of each node's step (`Leaf.looseOf`), as literals: the leaves of one plan share
  most of their nodes. -/
  records : IO.Ref (Std.HashMap Expr (Array Expr))

/-- An empty cache. -/
def Cache.new : IO Cache := do
  return { argwise := ← IO.mkRef {}, ruleNames := ← IO.mkRef {},
           facts := ← IO.mkRef none, attrs := ← IO.mkRef #[], groupAttrs := ← IO.mkRef #[],
           groupFacts := ← IO.mkRef none, records := ← IO.mkRef {} }

/-- `e = v`, with `v` the kernel's value of the Boolean `e`, proved by `rfl`: the kernel checks
the evaluation again when it checks the proof.  `none` if `e` evaluates to no literal. -/
private def boolFact (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let v ← kernelWhnf e
  let b ← if v.isConstOf ``Bool.true then pure true
    else if v.isConstOf ``Bool.false then pure false
    else return none
  let ty ← mkEq e v
  return some (b, ty, ← mkExpectedTypeHint (← mkEqRefl v) ty)

/-- **The facts every leaf of the registry gets**, as name, statement and proof:

* `hff : registry.frFromFresh`, when the registry's evidence records it
  (`RegistryEvidence.frFromFresh`), for the uniqueness of consumed fresh names;
* on a leaf over the traces criteria `R` keep (`hnonredundant` in scope), the certificates of
  the merges and the ordering their evidence enables (`KUUnique`, `KDUnique`, `KDBeforeKU`);
* when the carrier has some symbol it does not treat as foreign, `T.alienOpaque f = b` for
  every symbol of the signature, which the alien-head law (`Leaf.alien_head2_lin`) reads.
  Otherwise the alien-head law cannot fire, and the leaf gets none of them. -/
def registryFacts (sig registry : Expr) (criteria? : Option Expr) :
    MetaM (Array (Name × Expr × Expr)) := do
  let mut facts := #[]
  -- the fresh names, from the registry's evidence
  let E ← synthInstance (← mkAppM ``RegistryEvidence #[registry])
  let flag := mkApp3 (mkConst ``RegistryEvidence.frFromFresh) sig registry E
  if let some (true, _, pf) ← boolFact flag then
    facts := facts.push (`hff, mkApp2 (mkConst ``GRuleRegistry.frFromFresh) sig registry,
      mkApp4 (mkConst ``RegistryEvidence.frFromFresh_sound) sig registry E pf)
  -- the criteria's evidence
  if let some R := criteria? then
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
      if let some (true, _, hflag) ← boolFact flagE then
        let pf ← mkAppOptM sound #[none, none, some R, some ev, some evs, some hflag]
        facts := facts.push (name, ← inferType pf, pf)
  -- the carrier's flags
  let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
  let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature)
    (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
  let funs ← peelList (mkApp (mkConst ``GTermSignature.funSymbols) tsig)
  let mut alien := #[]
  let mut owned := false
  for f in funs, k in [0:funs.size] do
    let f ← kernelNormalize f
    if let some (b, ty, pf) ← boolFact (mkApp3 (mkConst ``GTheory.alienOpaque) sig theory f) then
      owned := owned || !b
      alien := alien.push (Name.mkSimple s!"halien{k}", ty, pf)
  if owned then
    facts := facts ++ alien
  return facts

/-- **The facts a leaf of a group conflict gets besides** (`Search.groupConflict`):
`T.argwise f = true` for every symbol the carrier normalizes argument-wise (`Leaf.norm_argwise1`,
…).  The theory's lemmas on degrees read the normal forms of a product's factors, of which such
an application, which the realization keeps as a constructor tree, is its own, and they count
the atoms with the head of such a symbol. -/
def argwiseFacts (sig registry : Expr) : MetaM (Array (Name × Expr × Expr)) := do
  let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
  let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature)
    (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
  let funs ← peelList (mkApp (mkConst ``GTermSignature.funSymbols) tsig)
  let mut facts := #[]
  for f in funs, k in [0:funs.size] do
    let f ← kernelNormalize f
    if let some (true, ty, pf) ← boolFact (mkApp3 (mkConst ``GTheory.argwise) sig theory f) then
      facts := facts.push (Name.mkSimple s!"hargwise{k}", ty, pf)
  return facts

/-- The conjuncts of `ty`, proved by `pf`, with their proofs. -/
private partial def splitAnd (ty pf : Expr) : MetaM (Array (Expr × Expr)) := do
  match_expr ty with
  | And a b =>
      return (← splitAnd a (mkApp3 (mkConst ``And.left) a b pf))
        ++ (← splitAnd b (mkApp3 (mkConst ``And.right) a b pf))
  | _ => return #[(ty, pf)]

/-- **The facts of the registry's theory**, when it has a lemma set for the leaf tactics (a
`Leaf.LeafTheory` instance, which the frontend emits): its `fact`, one hypothesis `htheory…` per
conjunct (so that a class among them is a local instance, which `grind`'s AC module finds), the
`grind` attributes of its lemma sets, and those of its lemmas on degrees. -/
def theoryFacts (sig registry : Expr) :
    MetaM (Array (Name × Expr × Expr) × Array String × Array String) := do
  let cls := `Tamalean.Core.Refutation.Leaf.LeafTheory
  unless (← getEnv).contains cls do return (#[], #[], #[])
  let some inst ← synthInstance? (mkApp2 (mkConst cls) sig registry) | return (#[], #[], #[])
  let fact ← kernelWhnf (mkApp3 (mkConst `Tamalean.Core.Refutation.Leaf.LeafTheory.fact)
    sig registry inst)
  let proof := mkApp3 (mkConst `Tamalean.Core.Refutation.Leaf.LeafTheory.proof) sig registry inst
  let conj ← splitAnd fact (← mkExpectedTypeHint proof fact)
  let facts := conj.mapIdx fun k (ty, pf) => (Name.mkSimple s!"htheory{k}", ty, pf)
  let names := fun (field : Name) => do
    let mut attrs := #[]
    for a in ← peelList (← kernelWhnf (mkApp3 (mkConst field) sig registry inst)) do
      match ← kernelWhnf a with
      | .lit (.strVal n) => attrs := attrs.push n
      | _ => throwError
          "realize: an attribute of the registry's `LeafTheory` is no string{indentExpr a}"
    return attrs
  return (facts, ← names `Tamalean.Core.Refutation.Leaf.LeafTheory.attrs,
    ← names `Tamalean.Core.Refutation.Leaf.LeafTheory.groupAttrs)

/-! ## The prelude -/

/-- What building the statements needs to know about one leaf. -/
private structure Builder where
  cache : Cache
  sig : Expr
  registry : Expr
  theory : Expr
  dt : Expr
  /-- The valuation of normal forms. -/
  nv : Expr
  /-- The valuation of time points. -/
  iv : Expr
  /-- The provider assignment. -/
  pi : Expr
  /-- The rules the leaf places, for their names. -/
  rules : IO.Ref (Array Expr)

/-- The message and time variables bound by the quantifiers above the term being built. -/
private structure Env where
  terms : List (Nat × Expr) := []
  times : List (Nat × Expr) := []

/-- A natural number written as a literal or with `Nat.succ`/`Nat.zero`/`OfNat`. -/
private partial def natOf? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    match_expr e with
    | Nat.zero => some 0
    | Nat.succ n => (natOf? n).map (· + 1)
    | OfNat.ofNat _ n _ => natOf? n
    | _ => none

/-- `e`, or its weak-head normal form by the kernel if `e` is not already an application of a
constructor: the prelude reads literal terms, and evaluates what is not one. -/
private def literal (e : Expr) : MetaM Expr := do
  if let .const n _ := e.getAppFn then
    if let some (.ctorInfo _) := (← getEnv).find? n then return e
  kernelWhnf e

/-- The index of a `TermMetaId.mk n` / `TimeMetaId.mk n`. -/
private def idOf (e : Expr) : MetaM Nat := do
  let e ← literal e
  let n := e.appArg!
  match natOf? n with
  | some k => pure k
  | none =>
    match natOf? (← kernelWhnf n) with
    | some k => pure k
    | none => throwError "realize: the variable{indentExpr e}\nis not numbered by a literal"

private def Builder.isArgwise (b : Builder) (f : Expr) : MetaM Bool := do
  if let some v := (← b.cache.argwise.get)[f]? then return v
  let v ← kernelWhnf (mkApp3 (mkConst ``GTheory.argwise) b.sig b.theory f)
  let v ← if v.isConstOf ``Bool.true then pure true
    else if v.isConstOf ``Bool.false then pure false
    else throwError "realize: `argwise` does not evaluate at{indentExpr f}"
  b.cache.argwise.modify (·.insert f v)
  return v

private def Builder.normTerm (b : Builder) (t : Expr) : Expr :=
  mkApp3 (mkConst ``GTheory.normTerm) b.sig b.theory t

/-- The carrier's AC canonicalization of `t` (`GTheory.acCanon`). -/
private def Builder.acCanon (b : Builder) (t : Expr) : Expr :=
  mkApp3 (mkConst ``GTheory.acCanon) b.sig b.theory t

mutual
/-- `Leaf.realTerm T nv p` on the literal pattern `p`, unfolded. -/
private partial def bTerm (b : Builder) (env : Env) (p : Expr) : MetaM Expr := do
  let p ← literal p
  match_expr p with
  | GTermPattern.metaVar _ id =>
      match env.terms.lookup (← idOf id) with
      | some t => pure t
      | none => pure (mkApp b.nv id)
  | GTermPattern.fresh tsig n => pure (mkApp2 (mkConst ``GTerm.fresh) tsig n)
  | GTermPattern.const tsig c => pure (mkApp2 (mkConst ``GTerm.const) tsig c)
  | GTermPattern.func tsig f args =>
      let app := mkApp3 (mkConst ``GTerm.func) tsig f (← bTerms b env tsig args)
      if ← b.isArgwise f then pure app else pure (b.normTerm app)
  | _ => throwError "realize: expected a literal term pattern{indentExpr p}"

/-- `Leaf.realTerms T nv args`, unfolded. -/
private partial def bTerms (b : Builder) (env : Env) (tsig args : Expr) : MetaM Expr := do
  let as ← (← peelList args).mapM (bTerm b env)
  mkListLit (mkApp (mkConst ``GTerm) tsig) as.toList
end

/-- `p.eval nv` on the literal pattern `p`, unfolded: the instance of `p` under the valuation of
normal forms, with no normalizer in it. -/
private partial def bEval (b : Builder) (p : Expr) : MetaM Expr := do
  let p ← literal p
  match_expr p with
  | GTermPattern.metaVar _ id => pure (mkApp b.nv id)
  | GTermPattern.fresh tsig n => pure (mkApp2 (mkConst ``GTerm.fresh) tsig n)
  | GTermPattern.const tsig c => pure (mkApp2 (mkConst ``GTerm.const) tsig c)
  | GTermPattern.func tsig f args =>
      let as ← (← peelList args).mapM (bEval b)
      pure (mkApp3 (mkConst ``GTerm.func) tsig f
        (← mkListLit (mkApp (mkConst ``GTerm) tsig) as.toList))
  | _ => throwError "realize: expected a literal term pattern{indentExpr p}"

/-- The term signature of a protocol signature. -/
private def tsigOf (sig : Expr) : Expr :=
  mkApp (mkConst ``GActionSignature.toGTermSignature)
    (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)

/-- `Leaf.realFact T nv F`, unfolded. -/
private def bFact (b : Builder) (env : Env) (F : Expr) : MetaM Expr := do
  let F ← literal F
  match_expr F with
  | GFactPattern.In sig t => return mkApp2 (mkConst ``GFact.In) sig (← bTerm b env t)
  | GFactPattern.Out sig t => return mkApp2 (mkConst ``GFact.Out) sig (← bTerm b env t)
  | GFactPattern.Fr sig t => return mkApp2 (mkConst ``GFact.Fr) sig (← bTerm b env t)
  | GFactPattern.KD sig t => return mkApp2 (mkConst ``GFact.KD) sig (← bTerm b env t)
  | GFactPattern.KU sig t => return mkApp2 (mkConst ``GFact.KU) sig (← bTerm b env t)
  | GFactPattern.ProtoFact sig s args =>
      return mkApp3 (mkConst ``GFact.ProtoFact) sig s (← bTerms b env (tsigOf sig) args)
  | _ => throwError "realize: expected a literal fact pattern{indentExpr F}"

/-- `Leaf.realAction T nv A`, unfolded. -/
private def bAction (b : Builder) (env : Env) (A : Expr) : MetaM Expr := do
  let A ← literal A
  match_expr A with
  | GActionPattern.Fresh asig t =>
      return mkApp2 (mkConst ``GAction.Fresh) asig (← bTerm b env t)
  | GActionPattern.K asig t => return mkApp2 (mkConst ``GAction.K) asig (← bTerm b env t)
  | GActionPattern.KU asig t => return mkApp2 (mkConst ``GAction.KU) asig (← bTerm b env t)
  | GActionPattern.ProtoAction asig a args =>
      let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature) asig
      return mkApp3 (mkConst ``GAction.ProtoAction) asig a (← bTerms b env tsig args)
  | _ => throwError "realize: expected a literal action pattern{indentExpr A}"

/-- `iv slot`, or the time variable a quantifier above binds. -/
private def bTime (b : Builder) (env : Env) (slot : Expr) : MetaM Expr := do
  match env.times.lookup (← idOf slot) with
  | some k => pure k
  | none => pure (mkApp b.iv slot)

/-- `Leaf.realAtom registry dt nv iv a`, unfolded. -/
private def bAtom (b : Builder) (env : Env) (a : Expr) : MetaM Expr := do
  let a ← literal a
  match_expr a with
  | FormulaAtom.action _ A i =>
      return mkApp4 (mkConst `Tamalean.Core.GDetailedTrace.actionAtIdx) b.sig b.dt
        (← bAction b env A) (← bTime b env i)
  | FormulaAtom.tLt _ i j => mkAppM ``LT.lt #[← bTime b env i, ← bTime b env j]
  | FormulaAtom.tEq _ i j => mkEq (← bTime b env i) (← bTime b env j)
  | FormulaAtom.mEq _ x y => mkEq (← bTerm b env x) (← bTerm b env y)
  | _ => throwError "realize: expected a literal atom{indentExpr a}"

/-- `Leaf.realF registry dt φ nv iv`, unfolded. -/
private partial def bFormula (b : Builder) (env : Env) (φ : Expr) : MetaM Expr := do
  let termTy := mkApp (mkConst ``GProtocolSignature.GTerm) b.sig
  -- the hypotheses of a message quantifier of sort `s` about its variable `t`
  let sortHyps (s t : Expr) : MetaM (Array Expr) := do
    let s ← literal s
    let norm ← mkEq (b.normTerm t) t
    if s.isConstOf ``VarSort.msg then return #[norm]
    else if s.isConstOf ``VarSort.fresh then return #[norm, ← mkAppM ``GTerm.IsFresh #[t]]
    else if s.isConstOf ``VarSort.pub then return #[norm, ← mkAppM ``GTerm.IsConst #[t]]
    else throwError "realize: expected a literal sort{indentExpr s}"
  let φ ← literal φ
  match_expr φ with
  | NNFFormula.tt _ => return mkConst ``True
  | NNFFormula.ff _ => return mkConst ``False
  | NNFFormula.atom _ pol a =>
      let p ← bAtom b env a
      let pol ← literal pol
      if pol.isConstOf ``Bool.true then return p
      else if pol.isConstOf ``Bool.false then return mkNot p
      else throwError "realize: expected a literal polarity{indentExpr pol}"
  | NNFFormula.and _ l r => return mkAnd (← bFormula b env l) (← bFormula b env r)
  | NNFFormula.or _ l r => return mkOr (← bFormula b env l) (← bFormula b env r)
  | NNFFormula.allM _ s x body =>
      let n ← idOf x
      withLocalDeclD `t termTy fun t => do
        let body' ← bFormula b { env with terms := (n, t) :: env.terms } body
        let body' ← (← sortHyps s t).foldrM (fun h acc => mkArrow h acc) body'
        mkForallFVars #[t] body'
  | NNFFormula.exM _ s x body =>
      let n ← idOf x
      withLocalDeclD `t termTy fun t => do
        let body' ← bFormula b { env with terms := (n, t) :: env.terms } body
        let body' := (← sortHyps s t).foldr (fun h acc => mkAnd h acc) body'
        mkAppM ``Exists #[← mkLambdaFVars #[t] body']
  | NNFFormula.allT _ i body =>
      let n ← idOf i
      withLocalDeclD `k (mkConst ``Nat) fun k => do
        mkForallFVars #[k] (← bFormula b { env with times := (n, k) :: env.times } body)
  | NNFFormula.exT _ i body =>
      let n ← idOf i
      withLocalDeclD `k (mkConst ``Nat) fun k => do
        mkAppM ``Exists
          #[← mkLambdaFVars #[k] (← bFormula b { env with times := (n, k) :: env.times } body)]
  | _ => throwError "realize: expected a literal formula{indentExpr φ}"

/-- `Leaf.realC registry dt nv iv π c`, unfolded: an edge reads `π`. -/
private def bConstraint (b : Builder) (c : Expr) : MetaM Expr := do
  let env : Env := {}
  let c ← literal c
  match_expr c with
  | Constraint.formula _ φ => bFormula b env φ
  | Constraint.frPremise sig n slot =>
      return mkApp4 (mkConst `Tamalean.Core.Refutation.Leaf.LinPremAt) b.sig b.dt
        (mkApp2 (mkConst ``GFact.Fr) sig (← bTerm b env n)) (← bTime b env slot)
  | Constraint.factInState _ F slot =>
      return mkApp5 (mkConst `Tamalean.Core.Refutation.Leaf.InState) b.sig b.registry b.dt
        (← bFact b env F) (← bTime b env slot)
  | Constraint.premiseAt _ F slot =>
      return mkApp4 (mkConst `Tamalean.Core.Refutation.Leaf.PremAt) b.sig b.dt
        (← bFact b env F) (← bTime b env slot)
  | Constraint.conclusionAt _ F slot =>
      return mkApp4 (mkConst `Tamalean.Core.Refutation.Leaf.ConcAt) b.sig b.dt
        (← bFact b env F) (← bTime b env slot)
  | Constraint.termCondition _ cond =>
      let cond ← literal cond
      match_expr cond with
      | GTermCondition.isFresh _ p => mkAppM ``GTerm.IsFresh #[← bTerm b env p]
      | GTermCondition.isConst _ p => mkAppM ``GTerm.IsConst #[← bTerm b env p]
      | _ => throwError "realize: expected a literal side condition{indentExpr cond}"
  | Constraint.node sig slot n =>
      let n ← literal n
      match_expr n with
      | Tamalean.Core.Refutation.Checker.Node.mk _ rule inst =>
          unless (← b.rules.get).contains rule do b.rules.modify (·.push rule)
          let params ← peelList (mkApp2 (mkConst ``GProtocolRule.params) sig
            (mkApp2 (mkConst ``GLawfulProtocolRule.rule) sig rule))
          let insts ← peelList inst
          let termTy := mkApp (mkConst ``GProtocolSignature.GTerm) sig
          let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TermMetaId) termTy
          let mut vals := #[]
          for x in params do
            let k ← idOf x
            let x := mkApp (mkConst ``TermMetaId.mk) (mkNatLit k)
            let pat := if h : k < insts.size then insts[k]
              else mkApp2 (mkConst ``GTermPattern.metaVar) (tsigOf sig) x
            vals := vals.push (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TermMetaId) termTy x
              (← bTerm b env pat))
          return mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.NodeAt)
            #[b.sig, b.theory, b.dt, rule, ← mkListLit pairTy vals.toList, ← bTime b env slot]
      | _ => throwError "realize: expected a literal node{indentExpr n}"
  | Constraint.edge _ s k t l =>
      let s ← bTime b env s
      let t ← bTime b env t
      return mkAnd (← mkAppM ``LT.lt #[s, t])
        (mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.EdgeAt) #[b.sig, b.dt, b.pi, s, k, t, l])
  | Constraint.chain _ s k t l =>
      let s ← bTime b env s
      let t ← bTime b env t
      return mkAnd (← mkAppM ``LT.lt #[s, t])
        (mkAppN (mkConst `Tamalean.Core.DeconPath) #[b.sig, b.dt, b.pi, s, k, t, l])
  | Constraint.irreducible _ p =>
      -- the instance of `p` under the normal forms is its own normal form
      let t ← bEval b p
      mkEq (b.normTerm t) t
  | Constraint.irreducibleAC _ p =>
      -- the normal form of the instance is its canonical arrangement
      let t ← bEval b p
      mkEq (b.normTerm t) (b.acCanon t)
  | _ => throwError "realize: expected a literal constraint{indentExpr c}"

/-- `Leaf.Loose.real registry dt nv iv l`, unfolded: a fact of a node's step, stated as the
translation lemmas read it.  (The leaf's facts are of the proof library, which this module does
not import: they are named, not referred to.) -/
private def bLoose (b : Builder) (l : Expr) : MetaM Expr := do
  let env : Env := {}
  let l ← literal l
  let args := l.getAppArgs
  if l.isAppOfArity `Tamalean.Core.Refutation.Leaf.Loose.rule 3 then
    let rule := args[1]!
    unless (← b.rules.get).contains rule do b.rules.modify (·.push rule)
    return mkApp4 (mkConst `Tamalean.Core.Refutation.Leaf.RuleAt) b.sig b.dt rule (← bTime b env args[2]!)
  else if l.isAppOfArity `Tamalean.Core.Refutation.Leaf.Loose.state 3 then
    return mkApp5 (mkConst `Tamalean.Core.Refutation.Leaf.InState) b.sig b.registry b.dt
      (← bFact b env args[1]!) (← bTime b env args[2]!)
  else if l.isAppOfArity `Tamalean.Core.Refutation.Leaf.Loose.prem 3 then
    return mkApp4 (mkConst `Tamalean.Core.Refutation.Leaf.PremAt) b.sig b.dt (← bFact b env args[1]!)
      (← bTime b env args[2]!)
  else if l.isAppOfArity `Tamalean.Core.Refutation.Leaf.Loose.fresh 3 then
    return mkApp4 (mkConst `Tamalean.Core.Refutation.Leaf.LinPremAt) b.sig b.dt
      (mkApp2 (mkConst ``GFact.Fr) args[0]! (← bTerm b env args[1]!)) (← bTime b env args[2]!)
  else if l.isAppOfArity `Tamalean.Core.Refutation.Leaf.Loose.conc 3 then
    return mkApp4 (mkConst `Tamalean.Core.Refutation.Leaf.ConcAt) b.sig b.dt (← bFact b env args[1]!)
      (← bTime b env args[2]!)
  else throwError "realize: expected a literal fact of a step{indentExpr l}"

/-- `Leaf.Item.real registry dt nv iv π x`, unfolded: a constraint (`bConstraint`) or a fact of a
node's step (`bLoose`). -/
private def bItem (b : Builder) (x : Expr) : MetaM Expr := do
  let x ← literal x
  if x.isAppOfArity `Tamalean.Core.Refutation.Leaf.Item.con 2 then bConstraint b x.appArg!
  else if x.isAppOfArity `Tamalean.Core.Refutation.Leaf.Item.loose 2 then bLoose b x.appArg!
  else throwError "realize: expected a literal item{indentExpr x}"

/-- The two slots of an adjacency `∀ k, ¬(#a < k) ∨ ¬(k < #b)` (`Constraint.adjacent`). -/
private def adjacency? (c : Expr) : MetaM (Option (Expr × Expr)) := do
  -- a context written by hand may name the adjacency by its definition
  let c ← if c.isAppOfArity ``Checker.Constraint.adjacent 4 then
      pure ((← unfoldDefinition? c).getD c) else pure c
  let some (k, a, k', k'', b') ← (do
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
                unless pl.isConstOf ``Bool.false && pr.isConstOf ``Bool.false do return none
                match_expr al with
                | FormulaAtom.tLt _ a k' =>
                  match_expr ar with
                  | FormulaAtom.tLt _ k'' b' => return some (k, a, k', k'', b')
                  | _ => return none
                | _ => return none
              | _ => return none
            | _ => return none
          | _ => return none
        | _ => return none
      | _ => return none : MetaM (Option (Expr × Expr × Expr × Expr × Expr)))
    | return none
  let n ← idOf k
  if (← idOf k') == n && (← idOf k'') == n && (← idOf a) != n && (← idOf b') != n then
    return some (a, b')
  return none

/-- Assert `name : ty := pf` in `g` and introduce it. -/
private def assertIntro (g : MVarId) (name : Name) (ty pf : Expr) : MetaM MVarId := do
  return (← (← g.assert name ty pf).intro1P).2

private unsafe def evalRuleNameImpl (e : Expr) : MetaM (Option String) := do
  try return some (← evalExpr String (mkConst ``String) e) catch _ => return none

/-- A rule's name that the kernel's evaluation leaves no literal (one built from a symbol's, such
as `ku_senc`), computed by the compiled code; the kernel checks the equation the prelude states
with it by evaluation. -/
@[implemented_by evalRuleNameImpl]
private def evalRuleName (_e : Expr) : MetaM (Option String) := return none

/-- The facts of the step of the node constraint `c` (`Constraint.node sig slot n`), as literal
items (`Leaf.looseOf`, each as `Leaf.Item.loose`), computed by the kernel once per cache.  Its
rule names the rule as the node does, not as the projection of the node the list computes. -/
private def recordOf (cache : Cache) (sig c : Expr) : MetaM (Array Expr) := do
  if let some r := (← cache.records.get).get? c then return r
  let r ← match_expr c with
    | Constraint.node _ slot n =>
        let facts ← peelList (mkApp3 (mkConst `Tamalean.Core.Refutation.Leaf.looseOf) sig n slot)
        let lr? ← match_expr (← literal n) with
          | Node.mk _ lr _ => pure (some lr)
          | _ => pure none
        facts.mapM fun d => do
          let d ← kernelWhnf d
          let d ← match lr? with
            | some lr =>
                if d.isAppOfArity `Tamalean.Core.Refutation.Leaf.Loose.rule 3 then
                  pure (mkApp3 (mkConst `Tamalean.Core.Refutation.Leaf.Loose.rule) sig lr
                    (← kernelNormalize d.appArg!))
                else kernelNormalize d
            | none => kernelNormalize d
          return mkApp2 (mkConst `Tamalean.Core.Refutation.Leaf.Item.loose) sig d
    | _ => pure #[mkApp2 (mkConst `Tamalean.Core.Refutation.Leaf.Item.con) sig c]
  cache.records.modify (·.insert c r)
  return r

/-- A hypothesis of the local context whose type is an application of `head`. -/
private def traceHypOf? (head : Name) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOf head then return some (.fvar d.fvarId)
  return none

/-- **The prelude**, on a goal `CtxRealized registry dt ctx → False` with a literal context
`ctx = [c₀, …, cₙ]`: the goal `False`, with the valuations `nv` (of normal forms, `hnv`) and
`iv`, the provider assignment `π` (of the trace, `hπ`), the constraints as hypotheses `h₀ … hₙ`
(`hₖ : Leaf.realC registry dt nv iv π cₖ`, unfolded)
and the facts the automation needs besides (`hrule…`, `hadj…`, `registryFacts`).

It applies `Leaf.ctxRealized_elim` and states the unfolded hypotheses as the new target; the
kernel checks, when it checks the proof, that they are the unfolding.  The criteria whose
certificates the leaf gets are those of its `hnonredundant`, if it has one; `cache` keeps what
the kernel evaluated across the leaves of one registry.

A leaf with nodes (`Constraint.node`) is realized item by item (`Leaf.items`,
`Leaf.itemsRealized_elim`, with the leaf's `htr`): every node as the facts of its step
(`Leaf.looseOf`), which the automation's lemmas are about, and every edge and every chain followed
by the ordering of its two slots.  The items are computed by the kernel into a literal list, which
is the leaf's items by evaluation, a node's facts once per cache. -/
partial def realizeLeaf (cache : Cache) (g : MVarId) : MetaM MVarId := g.withContext do
  let (sig, registry, dt, lit) ← parseInteractiveGoal g
  let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
  let cons ← peelList lit
  -- a leaf with nodes, on a valid trace: its items
  let hasNode ← cons.anyM fun c => return (← literal c).isAppOf ``Constraint.node
  let htr? ← if hasNode then traceHypOf? `Tamalean.Core.GRuleRegistry.DetailedTraces
    else pure none
  -- the items, literal: every node as the facts of its step, computed once per cache, and every
  -- edge and every chain followed by the ordering of its two slots; or the constraints
  let mut elems : Array Expr := #[]
  if htr?.isSome then
    for c in cons do
      let c' ← literal c
      elems := elems ++ (← if c'.isAppOf ``Constraint.node then recordOf cache sig c'
        else if c'.isAppOfArity ``Constraint.edge 5
            || c'.isAppOfArity ``Constraint.chain 5 then
          let args := c'.getAppArgs
          let con := fun c => mkApp2 (mkConst `Tamalean.Core.Refutation.Leaf.Item.con) sig c
          pure #[con c, con (mkApp3 (mkConst ``Constraint.ltIdx) sig args[1]! args[3]!)]
        else pure #[mkApp2 (mkConst `Tamalean.Core.Refutation.Leaf.Item.con) sig c])
  else
    elems := cons
  -- `ctxRealized_elim` (or `itemsRealized_elim`), with its hypothesis as the new goal
  let valTy := mkApp (mkConst ``GProtocolSignature.TermValuation) sig
  let natE := mkConst ``Nat
  let piTy ← mkArrow natE (← mkArrow natE (← mkAppM ``Option #[← mkAppM ``Prod #[natE, natE]]))
  let itemsLit ← mkListLit (mkApp (mkConst `Tamalean.Core.Refutation.Leaf.Item) sig) elems.toList
  let mTy ← withLocalDeclD `nv valTy fun nv =>
    withLocalDeclD `iv (mkConst ``TimeValuation) fun iv =>
    withLocalDeclD `π piTy fun π => do
      let hnvTy ← withLocalDeclD `x (mkConst ``TermMetaId) fun x => do
        let nx := mkApp nv x
        mkForallFVars #[x] (← mkEq (mkApp3 (mkConst ``GTheory.normTerm) sig theory nx) nx)
      let hπTy := mkApp3 (mkConst `Tamalean.Core.Providers) sig dt π
      let imp := if htr?.isSome then
          mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.ItemImp)
            #[sig, registry, dt, nv, iv, π, mkConst ``False, itemsLit]
        else
          mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.RealImp)
            #[sig, registry, dt, nv, iv, π, mkConst ``False, lit]
      mkForallFVars #[nv, iv, π] (← mkArrow hπTy (← mkArrow hnvTy imp))
  let m ← mkFreshExprSyntheticOpaqueMVar mTy
  match htr? with
  | some htr =>
      g.assign (mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.itemsRealized_elim)
        #[sig, registry, dt, htr, lit, m])
  | none =>
      g.assign (mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.ctxRealized_elim)
        #[sig, registry, dt, lit, m])
  let (fvs, g1) ← m.mvarId!.introN 5 [`nv, `iv, `π, `hπ, `hnv]
  g1.withContext do
    let b : Builder := {
      cache, sig, registry, theory, dt, nv := .fvar fvs[0]!, iv := .fvar fvs[1]!
      pi := .fvar fvs[2]!, rules := ← IO.mkRef #[] }
    -- the constraints, unfolded
    let mut props : Array Expr := #[]
    for c in elems do
      props := props.push (← try (if htr?.isSome then bItem b c else bConstraint b c) catch e =>
        throwError "realize: constraint {props.size} of the leaf{indentExpr c}\n\
          cannot be realized: {e.toMessageData}")
    -- the constraints the items are, at their positions (for the adjacencies)
    let consAt : Array (Option Expr) ← elems.mapM fun x => do
      if htr?.isNone then return some x
      let x ← literal x
      return if x.isAppOfArity `Tamalean.Core.Refutation.Leaf.Item.con 2 then some x.appArg! else none
    let target ← props.foldrM (fun p acc => mkArrow p acc) (mkConst ``False)
    let g2 ← g1.replaceTargetDefEq target
    let names := (List.range props.size).map fun k => Name.mkSimple s!"h{k}"
    let (hs, g3) ← g2.introN props.size names
    let mut g := g3
    -- the names of the rules the leaf places
    let rules ← b.rules.get
    for rule in rules, k in [0:rules.size] do
      let nameE := mkApp2 (mkConst ``GLawfulProtocolRule.name) sig rule
      let lit? ← match (← cache.ruleNames.get)[rule]? with
        | some v => pure v
        | none => do
            let v ← kernelWhnf nameE
            let v ← if let .lit (.strVal _) := v then pure (some v)
              else pure ((← evalRuleName nameE).map mkStrLit)
            cache.ruleNames.modify (·.insert rule v)
            pure v
      if let some v := lit? then
        let ty ← mkEq nameE v
        g ← g.withContext <| assertIntro g (Name.mkSimple s!"hrule{k}") ty
          (← mkExpectedTypeHint (← mkEqRefl v) ty)
    -- every adjacency, as arithmetic
    for c? in consAt, h in hs, k in [0:consAt.size] do
      let some c := c? | continue
      if let some (a, b') ← adjacency? c then
        let ia := mkApp b.iv a
        let ib := mkApp b.iv b'
        let ty ← mkAppM ``LE.le #[ib, ← mkAppM ``HAdd.hAdd #[ia, mkNatLit 1]]
        let pf ← g.withContext <| mkAppOptM `Tamalean.Core.Refutation.Leaf.adjacent_le
          #[some ia, some ib, some (.fvar h)]
        g ← g.withContext <| assertIntro g (Name.mkSimple s!"hadj{k}") ty pf
    -- the facts every leaf of the registry gets
    let facts ← match ← cache.facts.get with
      | some facts => pure facts
      | none => do
          let criteria? ← try pure (some (← recoverNonRedundantHyp).1) catch _ => pure none
          let (tfacts, attrs, groupAttrs) ← theoryFacts sig registry
          let facts := (← registryFacts sig registry criteria?) ++ tfacts
          cache.facts.set (some facts)
          cache.attrs.set attrs
          cache.groupAttrs.set groupAttrs
          pure facts
    for (name, ty, pf) in facts do
      g ← g.withContext <| assertIntro g name ty pf
    return g

/-! ## The closer -/

/-- The heartbeats each of `omega` and `grind` may spend on one leaf, in the unit of
`maxHeartbeats`.  Pinned, so that what closes a leaf does not depend on the option of the file it
is in.  The most a leaf of the benchmark files' plans takes, closed or not, is under a twentieth
of it. -/
def leafHeartbeats : Nat := 400000

/-- The recursion depth the leaf tactics run with (`maxRecDepth`), pinned as the heartbeats are:
the realization and `grind` recurse along the leaf's terms, and the leaves of the
Diffie–Hellman plans need more than Lean's default of 512. -/
def leafRecDepth : Nat := 8000

/-- **`grind` as the leaf tactics run it**: restricted to the translation lemmas and the lemma
sets `extra` of the registry's theory (`only [tamalean_leaf, extra…]`), with its search limits
pinned at the values the lemma set was measured with (`splits` 9, `ematch` 5, `gen` 8,
`instances` 1000; `grind`'s defaults in Lean 4.34), so that a change of `grind`'s defaults does
not change which leaves close.  The limits matter where the theory does: at `splits` 2, `ematch`
2, `gen` 4, `instances` 200, every leaf of MinimalPSK's plans still closes, but of the 87 leaves
of the Diffie–Hellman plans 3 do not on the parts `certify` proves them from (three that
`atomDistinctClash` judges closed), and 6 not as `grind_leaf` takes them, whole.
`-abstractProof`: the leaf tactics make the whole leaf one auxiliary theorem. -/
def leafGrind (extra : Array String := #[]) : MetaM (TSyntax `tactic) := do
  let params ← (#["tamalean_leaf"] ++ extra).mapM fun a =>
    `(Lean.Parser.Tactic.grindParam| $(mkIdent (Name.mkSimple a)):ident)
  `(tactic| grind -abstractProof (splits := 9) (ematch := 5) (gen := 8) (instances := 1000)
      only [$params,*])

/-- Run `tac` on `g` alone, with the leaf budget (`leafHeartbeats`).  `none` if it closes `g`;
otherwise the failure, with the state restored.  An error the tactic logs instead of throwing is
a failure too, and a tactic leaves no message behind.  The list of goals is left as it was. -/
private def tryClose (g : MVarId) (tac : TacticM Unit) : TacticM (Option MessageData) := do
  let s ← saveState
  let goals ← getGoals
  let msgs ← Core.getMessageLog
  let errors (l : MessageLog) : Nat := (l.toList.filter (·.severity == .error)).length
  let r ← tryCatchRuntimeEx
    (do
      setGoals [g]
      withCurrHeartbeats <| withTheReader Core.Context
        (fun c => { c with maxHeartbeats := leafHeartbeats * 1000 }) tac
      if errors (← Core.getMessageLog) > errors msgs then
        throwError "the tactic logged an error"
      unless (← getGoals).isEmpty do throwError "goals are left"
      pure none)
    (fun e => pure (some e.toMessageData))
  if r.isSome then s.restore
  setGoals goals
  Core.setMessageLog msgs
  return r

/-- **The closer**, on a realized leaf `⊢ False`: `omega`, then `grind` (`leafGrind`, with the
lemma sets `extra` of the registry's theory).  The name of the one that closes it, else the
failure of `grind`.  With `tryOmega := false`, `grind` alone: for a leaf whose test compares
terms, which `omega` does not close. -/
def closeRealized (g : MVarId) (extra : Array String := #[]) (tryOmega : Bool := true) :
    TacticM (Except MessageData String) := do
  if tryOmega && (← tryClose g (evalTactic (← `(tactic| omega)))).isNone then return .ok "omega"
  match ← tryClose g (evalTactic (← leafGrind extra)) with
  | none => return .ok "grind"
  | some failure => return .error failure

/-- The trace's hypotheses of a leaf goal, by the head of their type: `DetailedTraces`,
`FreshUnique`, and `NonRedundant` on a leaf over non-redundant traces. -/
private def traceHypNames : List (Name × Name) :=
  [(`Tamalean.Core.GRuleRegistry.DetailedTraces, `htr),
    (`Tamalean.Core.GDetailedTrace.FreshUnique, `hfu),
    (`Tamalean.Core.RedundancyCriteria.NonRedundant, `hnonredundant)]

/-- The trace's hypotheses of a leaf goal (`traceHypNames`). -/
private def traceHyps (g : MVarId) : MetaM (Array (FVarId × Name)) := g.withContext do
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, n) := traceHypNames.find? (ty.isAppOf ·.1) then
      hs := hs.push (d.fvarId, n)
  return hs

/-- Give the trace of a leaf goal and its hypotheses accessible names (`dt`, `htr`, `hfu`,
`hnonredundant`), for a leaf finished by hand: the entry of a lemma introduces them
inaccessible. -/
private def nameTraceHyps (g : MVarId) : MetaM MVarId := do
  let mut g := g
  -- the trace is the argument of `CtxRealized` in the target
  if let .forallE _ dom _ _ ← instantiateMVars (← g.getType) then
    if let .fvar dt := dom.getAppArgs.getD 2 (mkConst ``False) then
      g ← g.rename dt `dt
  for (h, n) in ← traceHyps g do
    g ← g.rename h n
  return g

/-- Clear the hypotheses a leaf's proof does not use, keeping those its target depends on (the
trace, the registry) and the trace's (`traceHypNames`); the others (the lemma's variables and
antecedent, which the leaf's context already holds) go, and the rest is named
(`nameTraceHyps`). -/
private def clearForLeaf (g : MVarId) : MetaM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let keep := (← traceHyps g).map (·.1)
  let mut drop : Array FVarId := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail || keep.contains d.fvarId || tgt.containsFVar d.fvarId do
      drop := drop.push d.fvarId
  -- from the last: what a kept hypothesis mentions (the trace) stays, as `tryClear` fails on it
  nameTraceHyps (← g.tryClearMany drop)

/-- The lemma sets of the registry's theory, for a goal `realize` left: the registry is read off
the trace's hypothesis `htr : registry.DetailedTraces dt` (`theoryFacts`). -/
def realizedAttrs (g : MVarId) : MetaM (Array String) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity `Tamalean.Core.GRuleRegistry.DetailedTraces 3 then
      return (← theoryFacts ty.appFn!.appFn!.appArg! ty.appFn!.appArg!).2.1
  return #[]

/-- The leaf `realized`, realized from the leaf goal `g`, with the facts a leaf of a group conflict
gets besides (`argwiseFacts`), computed once per cache. -/
def withGroupFacts (cache : Cache) (g realized : MVarId) : MetaM MVarId := do
  let facts ← match ← cache.groupFacts.get with
    | some facts => pure facts
    | none => do
        let (sig, registry, _, _) ← g.withContext <| parseInteractiveGoal g
        let facts ← argwiseFacts sig registry
        cache.groupFacts.set (some facts)
        pure facts
  let mut realized := realized
  for (name, ty, pf) in facts do
    realized ← realized.withContext <| assertIntro realized name ty pf
  return realized

/-- The lemma sets of the registry's theory the closer gets, on a leaf of a group conflict
(`group`) with those on degrees. -/
def closerAttrs (cache : Cache) (group : Bool) : MetaM (Array String) := do
  let attrs ← cache.attrs.get
  if group then return attrs ++ (← cache.groupAttrs.get) else return attrs

/-- The outcome of closing one leaf. -/
inductive Outcome where
  /-- The leaf is proved, by one auxiliary theorem. -/
  | closed
  /-- `omega` and `grind` did not close it: the realized goal, which is still open, and the
  failure of `grind`. -/
  | failed (realized : MVarId) (failure : MessageData)

/-- **Close one leaf** `g : CtxRealized registry dt ctx → False`: clear what a leaf does not use,
realize it (`realizeLeaf`), and run the closer (`closeRealized`), at the recursion depth
`leafRecDepth`.  A closed leaf's proof is one auxiliary theorem, which the kernel checks when it
is added.  A leaf the closer does not close is left realized, as a goal.  On a leaf of a group
conflict (`group`, `Search.groupConflict`) the closer gets the theory's lemmas on degrees, and the
leaf the facts they read (`argwiseFacts`).  With `tryOmega := false` the closer runs `grind`
alone.

The theorem is closed over the leaf's context with the context's let-variables unfolded
(`zetaDelta`), which is type-correct whatever they are.  Without it, `mkAuxTheorem` first
type-checks the proof in the elaborator (`Meta.check`) to find the let-variables it may abstract,
and that check can cost more than `grind` and the kernel together: it decides the definitional
equalities of `grind`'s certificates by `Meta.whnf`, which unfolds the carrier's normal form at
the leaf's atoms.  On the leaf of `unblinded_registered` (`DHExponentProduct`) whose base is
`DH-neutral`, the type of `grind`'s AC certificate (`Expr.denote ctx e = …`) against the equation
over `Leaf.opN` it proves took the check some 500000 heartbeats, through the Diffie–Hellman
group's normal form; the kernel checks the whole theorem in under a tenth of a second. -/
def closeLeaf (cache : Cache) (g : MVarId) (group : Bool := false) (tryOmega : Bool := true) :
    TacticM Outcome :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := leafRecDepth }) do
  let g ← clearForLeaf g
  g.withContext do
    let ty ← g.getType
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let realized ← realizeLeaf cache m.mvarId!
    let realized ← if group then withGroupFacts cache g realized else pure realized
    match ← closeRealized realized (← closerAttrs cache group) tryOmega with
    | .ok _ =>
        let pf ← instantiateMVars m
        g.assign (← mkAuxTheorem ty pf (zetaDelta := true))
        return .closed
    | .error failure =>
        g.assign m
        return .failed realized failure

/-! ## A direct proof from the search's witness

For a leaf the test `sortedClash` judged closed, the search names the constraints the clash is
between (`Search.LeafWitness`).  On the leaf realized from those constraints, one lemma of the
proof library applied to their hypotheses proves `False`, and `grind` is not needed. -/

/-- Why a leaf closes, by the positions of its realized hypotheses `h0 …`: the search's witness
(`Search.LeafWitness`) with the positions of the constraints the leaf is realized from. -/
inductive DirectWitness where
  /-- `h{cond}` is a sort condition, and the equations `h{e}` of `chain` (each with its current
  side on the left when its flag is `true`) take its term to an application. -/
  | sortFunc (cond : Nat) (chain : List (Nat × Bool))
  /-- `h{eq}` equates a theory's application to two atoms with an alien application; `left`: the
  theory's application is on the left; `atoms`: the sort condition of each argument, `none` for a
  public constant. -/
  | alienHead (eq : Nat) (left : Bool) (atoms : List (Option Nat))
  deriving Inhabited

/-- The hypothesis `h{k}` of the realized leaf. -/
private def realizedHyp (k : Nat) : MetaM Expr := do
  match (← getLCtx).findFromUserName? (Name.mkSimple s!"h{k}") with
  | some d => return d.toExpr
  | none => throwError "direct proof: the leaf has no hypothesis h{k}"

/-- The sort condition `h`, as `(fresh, tsig, t)` for `h : t.IsFresh` (`fresh`) or
`h : t.IsConst`. -/
private def sortOf (h : Expr) : MetaM (Bool × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType h)
  if ty.isAppOfArity ``GTerm.IsFresh 2 then return (true, ty.appFn!.appArg!, ty.appArg!)
  if ty.isAppOfArity ``GTerm.IsConst 2 then return (false, ty.appFn!.appArg!, ty.appArg!)
  throwError "direct proof: no sort condition{indentExpr ty}"

/-- The sides of the equation `h`, its left side first, or its right side first when `left` is
`false`, with the proof of the equation in that order. -/
private def orientedEq (h : Expr) (left : Bool) : MetaM (Expr × Expr × Expr) := do
  let h ← if left then pure h else mkEqSymm h
  let some (_, l, r) := (← instantiateMVars (← inferType h)).eq?
    | throwError "direct proof: no equation"
  return (l, r, h)

/-- The proof that the term `a`, an argument of an application the alien-head law reads, is an
atom (`Leaf.AtomT`): from its sort condition `h?`, or, for `none`, because it is a public
constant. -/
private def atomProof (tsig a : Expr) (h? : Option Expr) : MetaM Expr := do
  match h? with
  | none =>
      unless a.isAppOfArity ``GTerm.const 2 do
        throwError "direct proof: no public constant{indentExpr a}"
      return mkApp2 (mkConst `Tamalean.Core.Refutation.Leaf.atomT_const) tsig a.appArg!
  | some h =>
      let (fresh, _, t) ← sortOf h
      unless ← isDefEq t a do throwError "direct proof: the sort condition is about another term"
      if fresh then return mkApp3 (mkConst `Tamalean.Core.Refutation.Leaf.atomT_of_fresh) tsig a h
      let atomT := mkApp2 (mkConst `Tamalean.Core.Refutation.Leaf.AtomT) tsig a
      mkExpectedTypeHint (← mkAppOptM ``Or.inr
        #[some (mkApp2 (mkConst ``GTerm.IsFresh) tsig a), none, some h]) atomT

/-- **The direct proof of `False`** on a realized leaf, from the witness `w`:
* `sortFunc`: the sort condition, rewritten along the chain's equations, is about an application
  `f(…)`, which is neither a fresh name nor a public one (`Leaf.isFresh_func`,
  `Leaf.isConst_func`);
* `alienHead`: the equation contradicts the alien-head law (`Leaf.alien_head2`), with the
  carrier's flags `T.alienOpaque f = false` and `T.alienOpaque g = true` evaluated by the
  kernel. -/
def directProof (sig theory : Expr) (w : DirectWitness) : MetaM Expr := do
  match w with
  | .sortFunc c chain =>
      let hc ← realizedHyp c
      let (fresh, tsig, t) ← sortOf hc
      let P := mkApp (mkConst (if fresh then ``GTerm.IsFresh else ``GTerm.IsConst)) tsig
      let mut h := hc
      let mut cur := t
      for (e, left) in chain do
        let (l, r, he) ← orientedEq (← realizedHyp e) left
        unless ← isDefEq l cur do throwError "direct proof: the chain of equations breaks"
        h ← mkEqMP (← mkCongrArg P he) h
        cur := r
      unless cur.isAppOfArity ``GTerm.func 3 do
        throwError "direct proof: no application{indentExpr cur}"
      let lemma := if fresh then `Tamalean.Core.Refutation.Leaf.isFresh_func
        else `Tamalean.Core.Refutation.Leaf.isConst_func
      return mkApp (mkApp3 (mkConst lemma) tsig cur.appFn!.appArg! cur.appArg!) h
  | .alienHead e left atoms =>
      let (l, r, he) ← orientedEq (← realizedHyp e) left
      -- `l = T.normTerm (.func f [a, b])` and `r = .func g bs`
      unless l.isAppOfArity ``GTheory.normTerm 3 && r.isAppOfArity ``GTerm.func 3 do
        throwError "direct proof: the equation is no alien-head clash"
      let app := l.appArg!
      unless app.isAppOfArity ``GTerm.func 3 do
        throwError "direct proof: the equation is no alien-head clash"
      let tsig := app.getAppArgs[0]!
      let args := app.appArg!
      unless args.isAppOfArity ``List.cons 3 && args.appArg!.isAppOfArity ``List.cons 3 &&
          args.appArg!.appArg!.isAppOf ``List.nil do
        throwError "direct proof: the theory's application has not two arguments"
      let a := args.appFn!.appArg!
      let b := args.appArg!.appFn!.appArg!
      let f := app.getAppArgs[1]!
      let g := r.getAppArgs[1]!
      let some (false, _, hf) ← boolFact (mkApp3 (mkConst ``GTheory.alienOpaque) sig theory f)
        | throwError "direct proof: the theory's symbol is alien to the theory"
      let some (true, _, hg) ← boolFact (mkApp3 (mkConst ``GTheory.alienOpaque) sig theory g)
        | throwError "direct proof: the other symbol is not alien to the theory"
      let hyp? := fun (k? : Option Nat) => k?.mapM realizedHyp
      let ha ← atomProof tsig a (← hyp? (atoms[0]?).join)
      let hb ← atomProof tsig b (← hyp? (atoms[1]?).join)
      mkAppM `Tamalean.Core.Refutation.Leaf.alien_head2 #[hf, hg, ha, hb, he]

/-- **Close one leaf by its direct proof** (`directProof`), from the witness `w`: realize it as
`closeLeaf` does, build the proof, check it in the elaborator, and make the leaf one auxiliary
theorem, which the kernel checks.  `false`, with the state unchanged, when the proof cannot be
built or does not check. -/
def closeLeafDirect (cache : Cache) (g : MVarId) (w : DirectWitness) : TacticM Bool :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := leafRecDepth }) do
  let s ← saveState
  try
    let g ← clearForLeaf g
    g.withContext do
      let ty ← g.getType
      let m ← mkFreshExprSyntheticOpaqueMVar ty
      let realized ← realizeLeaf cache m.mvarId!
      let (sig, registry, _, _) ← parseInteractiveGoal g
      let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
      let pf ← realized.withContext do
        let pf ← directProof sig theory w
        unless ← isDefEq (← inferType pf) (mkConst ``False) do
          throwError "direct proof: the proof is not of `False`"
        Meta.check pf
        pure pf
      realized.assign pf
      g.assign (← mkAuxTheorem ty (← instantiateMVars m) (zetaDelta := true))
      return true
  catch _ =>
    s.restore
    return false

/-- The error of a leaf `omega` and `grind` do not close, showing its realized hypotheses. -/
def openLeafError (tactic : String) (what : MessageData) (realized : MVarId) : MessageData :=
  m!"{tactic}: `omega` and `grind` (with the translation lemmas `tamalean_leaf`) do not close \
    {what}.  Its constraints, realized:\n{MessageData.ofGoal realized}\n\
    (`realize` states them so; `grind only [tamalean_leaf]` after it shows `grind`'s own report)"

/-! ## The tactics -/

/-- `realize` — turn the current leaf `CtxRealized registry dt ctx → False` into the goal `False`
with its constraints as hypotheses `h0 …` over a valuation `nv` of normal forms and a valuation
`iv` of time points (`realizeLeaf`), and the trace's hypotheses named (`dt`, `htr`, `hfu`,
`hnonredundant`), for a proof by hand. -/
syntax (name := realizeStx) "realize" : tactic

/-- `grind_leaf` — close the current leaf `CtxRealized registry dt ctx → False` in Lean's context:
realize it, then `omega`, then `grind` with the translation lemmas `tamalean_leaf` under a pinned
configuration.  The proof is one auxiliary theorem, which the kernel checks.  On a goal `False`
that `realize` left, it runs `omega` and `grind` on it.  When neither closes the leaf, it fails
and shows the realized hypotheses. -/
syntax (name := grindLeafStx) "grind_leaf" : tactic

elab_rules : tactic
  | `(tactic| realize) => do
      let g ← getMainGoal
      replaceMainGoal [← realizeLeaf (← Cache.new) (← nameTraceHyps g)]
  | `(tactic| grind_leaf) => do
      let g ← getMainGoal
      if (← whnfR (← g.getType)).isConstOf ``False then
        if let .error _ ← closeRealized g (← realizedAttrs g) then
          throwError openLeafError "grind_leaf" "this goal" g
        replaceMainGoal []
        return
      match ← closeLeaf (← Cache.new) g with
      | .closed => replaceMainGoal []
      | .failed realized _ => throwError openLeafError "grind_leaf" "this leaf" realized

end Tamalean.Core.Refutation.Leaf
