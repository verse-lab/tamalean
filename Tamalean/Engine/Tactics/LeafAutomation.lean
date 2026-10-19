import Tamalean.Engine.Tactics.RefutationTactic
import Tamalean.Engine.Tactics.PhaseTimes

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
symbol, the normal forms of the concrete terms a leaf mentions, the names of the rules it places,
and the facts every leaf of the registry gets.  A `Cache` keeps the answers across the leaves of
one tactic call, which are all of one registry and one criteria. -/

/-- The answers of the kernel about one registry, kept across the leaves of one tactic call. -/
structure Cache where
  /-- `T.argwise f`, per symbol. -/
  argwise : IO.Ref (Std.HashMap Expr Bool)
  /-- The normal form of each concrete term. -/
  concrete : IO.Ref (Std.HashMap Expr Expr)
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
  /-- The loose record of each node (`Node.record`), as literal constraints: the leaves of one
  plan share most of their nodes. -/
  records : IO.Ref (Std.HashMap Expr (Array Expr))

/-- An empty cache. -/
def Cache.new : IO Cache := do
  return { argwise := ← IO.mkRef {}, concrete := ← IO.mkRef {}, ruleNames := ← IO.mkRef {},
           facts := ← IO.mkRef none, attrs := ← IO.mkRef #[], groupAttrs := ← IO.mkRef #[],
           groupFacts := ← IO.mkRef none, records := ← IO.mkRef {} }

/-- The caches of the registries, across calls (`tamalean.leafCostCache`, leaf-cost study): every
answer they hold is a closed term about the registry. -/
initialize globalCaches : IO.Ref (Std.HashMap Expr Cache) ← IO.mkRef {}

/-- The cache of the registry (and criteria) `key`, kept across calls. -/
def Cache.forRegistry (key : Expr) : IO Cache := do
  if let some c := (← globalCaches.get)[key]? then return c
  let c ← Cache.new
  globalCaches.modify (·.insert key c)
  return c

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

private def Builder.normConcrete (b : Builder) (t : Expr) : MetaM Expr := do
  if let some v := (← b.cache.concrete.get)[t]? then return v
  let v ← kernelNormalize (b.normTerm t)
  b.cache.concrete.modify (·.insert t v)
  return v

mutual
/-- `Leaf.realTerm T nv p` on the literal pattern `p`, unfolded. -/
private partial def bTerm (b : Builder) (env : Env) (p : Expr) : MetaM Expr := do
  let p ← literal p
  match_expr p with
  | GTermPattern.metaVar _ id =>
      match env.terms.lookup (← idOf id) with
      | some t => pure t
      | none => pure (mkApp b.nv id)
  | GTermPattern.concrete _ t => b.normConcrete t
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
  | GTermPattern.concrete _ t => pure t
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
  | Constraint.ruleAt _ rule slot =>
      unless (← b.rules.get).contains rule do b.rules.modify (·.push rule)
      return mkApp4 (mkConst `Tamalean.Core.Refutation.Leaf.RuleAt) b.sig b.dt rule
        (← bTime b env slot)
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
  | _ => throwError "realize: expected a literal constraint{indentExpr c}"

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

/-- The loose record of the node constraint `c` (`Constraint.node sig slot n`), as literal
constraints, computed by the kernel once per cache.  Its `ruleAt` names the rule as the node
does, not as the projection of the node the record computes. -/
private def recordOf (cache : Cache) (sig c : Expr) : MetaM (Array Expr) := do
  if let some r := (← cache.records.get).get? c then return r
  let r ← match_expr c with
    | Constraint.node _ slot n =>
        let rec_ ← peelList (← literalCtx sig (mkApp3 (mkConst ``Node.record) sig n slot))
        match_expr (← literal n) with
        | Node.mk _ lr _ =>
            rec_.mapM fun d => do
              match_expr d with
              | Constraint.ruleAt _ _ s => return mkApp3 (mkConst ``Constraint.ruleAt) sig lr s
              | _ => return d
        | _ => pure rec_
    | _ => pure #[c]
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

A leaf with nodes (`Constraint.node`) is realized through its expansion (`Ctx.expand`), every
node as its loose record, which the automation's lemmas are about: on a valid trace a realized
leaf realizes its expansion (`CtxRealized.expand`, with the leaf's `htr`).  The expansion is
computed by the kernel into a literal context, which is the expansion by evaluation, a node's
record once per cache. -/
partial def realizeLeaf (cache : Cache) (g : MVarId) : MetaM MVarId := g.withContext do
  let (sig, registry, dt, lit, cons, hasNode) ← Tamalean.LeafCost.phase "realize/peel" (leaf := true) do
    let (sig, registry, dt, lit) ← parseInteractiveGoal g
    let cons ← peelList lit
    -- a leaf with nodes: its expansion
    let hasNode ← cons.anyM fun c => return (← literal c).isAppOf ``Constraint.node
    pure (sig, registry, dt, lit, cons, hasNode)
  Tamalean.LeafCost.curLeaf.modify fun r => { r with consHashes := cons.map (·.hash) }
  let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
  if hasNode then
    if let some htr ← traceHypOf? `Tamalean.Core.GRuleRegistry.DetailedTraces then
      let m ← Tamalean.LeafCost.phase "realize/expand" (leaf := true) do
        -- the expansion, literal: every node by its record, computed once per cache, and every
        -- edge and every chain followed by the ordering of its two slots
        let mut out : Array Expr := #[]
        for c in cons do
          let c' ← literal c
          out := out ++ (← if c'.isAppOf ``Constraint.node then recordOf cache sig c'
            else if c'.isAppOfArity ``Constraint.edge 5
                || c'.isAppOfArity ``Constraint.chain 5 then
              let args := c'.getAppArgs
              pure #[c, mkApp3 (mkConst ``Constraint.ltIdx) sig args[1]! args[3]!]
            else pure #[c])
        let expanded ← mkListLit (← mkAppM ``Constraint #[sig]) out.toList
        let realized := fun (l : Expr) =>
          mkAppN (mkConst `Tamalean.Core.Refutation.Checker.CtxRealized) #[sig, registry, dt, l]
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (realized expanded) (mkConst ``False))
        g.assign (← withLocalDeclD `h (realized lit) fun h => do
          mkLambdaFVars #[h] (mkApp m (mkAppN
            (mkConst `Tamalean.Core.Refutation.Checker.CtxRealized.expand)
            #[sig, registry, dt, htr, lit, h])))
        pure m
      return ← realizeLeaf cache m.mvarId!
  -- `ctxRealized_elim`, with its hypothesis as the new goal
  let (fvs, g1) ← Tamalean.LeafCost.phase "realize/elim" (leaf := true) do
    let valTy := mkApp (mkConst ``GProtocolSignature.TermValuation) sig
    let natE := mkConst ``Nat
    let piTy ← mkArrow natE (← mkArrow natE (← mkAppM ``Option #[← mkAppM ``Prod #[natE, natE]]))
    let mTy ← withLocalDeclD `nv valTy fun nv =>
      withLocalDeclD `iv (mkConst ``TimeValuation) fun iv =>
      withLocalDeclD `π piTy fun π => do
        let hnvTy ← withLocalDeclD `x (mkConst ``TermMetaId) fun x => do
          let nx := mkApp nv x
          mkForallFVars #[x] (← mkEq (mkApp3 (mkConst ``GTheory.normTerm) sig theory nx) nx)
        let hπTy := mkApp3 (mkConst `Tamalean.Core.Providers) sig dt π
        let imp := mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.RealImp)
          #[sig, registry, dt, nv, iv, π, mkConst ``False, lit]
        mkForallFVars #[nv, iv, π] (← mkArrow hπTy (← mkArrow hnvTy imp))
    let m ← mkFreshExprSyntheticOpaqueMVar mTy
    g.assign (mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.ctxRealized_elim)
      #[sig, registry, dt, lit, m])
    m.mvarId!.introN 5 [`nv, `iv, `π, `hπ, `hnv]
  g1.withContext do
    let b : Builder := {
      cache, sig, registry, theory, dt, nv := .fvar fvs[0]!, iv := .fvar fvs[1]!
      pi := .fvar fvs[2]!, rules := ← IO.mkRef #[] }
    -- the constraints, unfolded
    let (hs, g3) ← Tamalean.LeafCost.phase "realize/build" (leaf := true) do
      let mut props : Array Expr := #[]
      for c in cons do
        props := props.push (← try bConstraint b c catch e =>
          throwError "realize: constraint {props.size} of the leaf{indentExpr c}\n\
            cannot be realized: {e.toMessageData}")
      let target ← props.foldrM (fun p acc => mkArrow p acc) (mkConst ``False)
      let g2 ← g1.replaceTargetDefEq target
      let names := (List.range props.size).map fun k => Name.mkSimple s!"h{k}"
      g2.introN props.size names
    let mut g := g3
    g ← Tamalean.LeafCost.phase "realize/rules" (leaf := true) do
      let mut g := g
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
      for c in cons, h in hs, k in [0:cons.size] do
        if let some (a, b') ← adjacency? c then
          let ia := mkApp b.iv a
          let ib := mkApp b.iv b'
          let ty ← mkAppM ``LE.le #[ib, ← mkAppM ``HAdd.hAdd #[ia, mkNatLit 1]]
          let pf ← g.withContext <| mkAppOptM `Tamalean.Core.Refutation.Leaf.adjacent_le
            #[some ia, some ib, some (.fvar h)]
          g ← g.withContext <| assertIntro g (Name.mkSimple s!"hadj{k}") ty pf
      pure g
    -- the facts every leaf of the registry gets
    let facts ← match ← cache.facts.get with
      | some facts => pure facts
      | none => Tamalean.LeafCost.phase "realize/facts-compute" (leaf := true) do
          let criteria? ← try pure (some (← recoverNonRedundantHyp).1) catch _ => pure none
          let (tfacts, attrs, groupAttrs) ← theoryFacts sig registry
          let facts := (← registryFacts sig registry criteria?) ++ tfacts
          cache.facts.set (some facts)
          cache.attrs.set attrs
          cache.groupAttrs.set groupAttrs
          pure facts
    g ← Tamalean.LeafCost.phase "realize/facts-assert" (leaf := true) do
      let mut g := g
      for (name, ty, pf) in facts do
        g ← g.withContext <| assertIntro g name ty pf
      pure g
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

/-- The category of a hypothesis of a realized leaf, by its name (leaf-cost study). -/
def hypCategory (n : String) : String :=
  if n.startsWith "hrule" then "rule"
  else if n.startsWith "hadj" then "adj"
  else if n.startsWith "halien" || n.startsWith "htheory" || n.startsWith "hargwise"
      || n == "hff" || n.startsWith "hku" || n.startsWith "hkd" then "fact"
  else if n.startsWith "h" && ((n.drop 1).toNat?).isSome then "constraint"
  else "base"

open Lean.Meta.Grind in
/-- **The leaf's `grind`, decomposed** (leaf-cost study, `tamalean.grindProbe`): the steps of
`Grind.main` under `leafGrind`'s parameters, with the time of the parameters, of the goal's
initialization, of each hypothesis's preprocessing and internalization, and of the search
(`solve`).  The proof is the one `grind` builds. -/
def grindProbe (g : MVarId) (extra : Array String) : TacticM Unit := g.withContext do
  let stx ← leafGrind extra
  let `(tactic| grind $cfg:optConfig only [$ps,*]) := stx
    | throwError "grindProbe: unexpected syntax"
  let t0 ← IO.monoNanosNow
  let config ← Lean.Elab.Tactic.elabGrindConfig cfg
  let params ← Lean.Elab.Tactic.mkGrindParams config true ps.getElems g
  Tamalean.LeafCost.leafTime "probe/params" ((← IO.monoNanosNow) - t0)
  let failed ← Grind.withProtectedMCtx config g fun g' => do
    let go : GrindM Bool := withGTransparency do
      let ta ← IO.monoNanosNow
      let g'' ← g'.unfoldReducible
      let g'' ← g''.betaReduce
      appendTagSuffix g'' `grind
      let mut goal ← mkGoalCore g''
      Tamalean.LeafCost.leafTime "probe/init" ((← IO.monoNanosNow) - ta)
      let lctx := (← g''.getDecl).lctx
      let n := lctx.decls.size
      let mut hyps : Array (String × Nat) := #[]
      let mut fuel := n + 8
      while goal.nextDeclIdx < n && fuel > 0 do
        fuel := fuel - 1
        let idx := goal.nextDeclIdx
        let t ← IO.monoNanosNow
        goal ← processHypotheses goal (some 1)
        let dt := (← IO.monoNanosNow) - t
        let name := match (if idx < n then lctx.decls.get! idx else none : Option LocalDecl) with
          | some d => if d.isImplementationDetail then "-" else d.userName.toString
          | none => "-"
        if name != "-" then hyps := hyps.push (name, dt)
      for (nm, t) in hyps do
        Tamalean.LeafCost.leafTime s!"probe/hyp:{hypCategory nm}" t
      Tamalean.LeafCost.curLeaf.modify fun r => { r with hypTimes := hyps }
      let tx ← IO.monoNanosNow
      goal ← GoalM.run' goal (assertExtra params)
      Tamalean.LeafCost.leafTime "probe/extra" ((← IO.monoNanosNow) - tx)
      let ts ← IO.monoNanosNow
      let failure? ← solve goal
      Tamalean.LeafCost.leafTime "probe/solve" ((← IO.monoNanosNow) - ts)
      return failure?.isSome
    go.run params
  if failed then throwError "grindProbe: grind did not close the leaf"
  replaceMainGoal []

/-- **The closer**, on a realized leaf `⊢ False`: `omega`, then `grind` (`leafGrind`, with the
lemma sets `extra` of the registry's theory).  The name of the one that closes it, else the
failure of `grind`. -/
def closeRealized (g : MVarId) (extra : Array String := #[]) (tryOmega : Bool := true) :
    TacticM (Except MessageData String) := do
  if tryOmega then
    if (← Tamalean.LeafCost.phase "leaf/omega" (leaf := true)
        (tryClose g (evalTactic (← `(tactic| omega))))).isNone then return .ok "omega"
  if tamalean.grindProbe.get (← getOptions) then
    if (← Tamalean.LeafCost.phase "leaf/grind" (leaf := true)
        (tryClose g (grindProbe g extra))).isNone then return .ok "grind"
    Tamalean.LeafCost.count "probe failed"
  match ← Tamalean.LeafCost.phase "leaf/grind" (leaf := true)
      (tryClose g (evalTactic (← leafGrind extra))) with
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
leaf the facts they read (`argwiseFacts`).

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
  let g ← Tamalean.LeafCost.phase "leaf/clear" (leaf := true) (clearForLeaf g)
  g.withContext do
    let ty ← g.getType
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    let realized ← Tamalean.LeafCost.phase "leaf/realize" (leaf := true) do
      let realized ← realizeLeaf cache m.mvarId!
      if group then withGroupFacts cache g realized else pure realized
    let nh ← realized.withContext do
      return (← getLCtx).foldl (fun n d => if d.isImplementationDetail then n else n + 1) 0
    Tamalean.LeafCost.curLeaf.modify fun r => { r with hyps := nh }
    if tamalean.leafDump.get (← getOptions) then
      let r ← Tamalean.LeafCost.curLeaf.get
      logInfo m!"LEAFGOAL {r.index} {r.reason}\n{MessageData.ofGoal realized}"
    match ← closeRealized realized (← closerAttrs cache group) tryOmega with
    | .ok c =>
        Tamalean.LeafCost.curLeaf.modify fun r => { r with closer := c }
        let pf ← Tamalean.LeafCost.phase "leaf/instMVars" (leaf := true) (instantiateMVars m)
        Tamalean.LeafCost.phase "leaf/aux" (leaf := true) do
          g.assign (← mkAuxTheorem ty pf (zetaDelta := true))
        return .closed
    | .error failure =>
        g.assign m
        return .failed realized failure

/-! ## Leaf-cost study: a direct proof from the search's witness (scratch) -/

/-- The clash of a `sortedClash` leaf, by the positions of the realized hypotheses `h0 …`
(`Search.LeafWitness`, with the positions of the realized part). -/
inductive DirectWitness where
  | sortDirect (cond : Nat)
  | sortFunc (cond eq : Nat) (left : Bool)
  | alienHead (eq : Nat) (left : Bool) (atoms : List (Option Nat))
  deriving Inhabited

/-- The hypothesis `h{k}` of the realized leaf. -/
private def realizedHyp (k : Nat) : MetaM Expr := do
  match (← getLCtx).findFromUserName? (Name.mkSimple s!"h{k}") with
  | some d => return d.toExpr
  | none => throwError "direct: no hypothesis h{k}"

/-- `¬ (GTerm.func f args).IsFresh` (or `IsConst`, `fresh := false`) applied to `h`. -/
private def sortFuncProof (fresh : Bool) (tsig f args h : Expr) : Expr :=
  let lemma := if fresh then `Tamalean.Core.Refutation.Leaf.isFresh_func
    else `Tamalean.Core.Refutation.Leaf.isConst_func
  mkApp (mkApp3 (mkConst lemma) tsig f args) h

/-- The sort of a sort condition `h : t.IsFresh` / `t.IsConst`: `(fresh, tsig, t)`. -/
private def sortOf (h : Expr) : MetaM (Bool × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType h)
  if ty.isAppOfArity ``GTerm.IsFresh 2 then return (true, ty.appFn!.appArg!, ty.appArg!)
  if ty.isAppOfArity ``GTerm.IsConst 2 then return (false, ty.appFn!.appArg!, ty.appArg!)
  throwError "direct: no sort condition{indentExpr ty}"

/-- The proof of `AtomT a` from the sort condition `h?` (`none`: `a` is a public constant). -/
private def atomProof (tsig a : Expr) (h? : Option Expr) : MetaM Expr := do
  match h? with
  | none =>
      unless a.isAppOfArity ``GTerm.const 2 do throwError "direct: no constant{indentExpr a}"
      return mkApp2 (mkConst `Tamalean.Core.Refutation.Leaf.atomT_const) tsig a.appArg!
  | some h =>
      let (fresh, _, _) ← sortOf h
      if fresh then return mkApp3 (mkConst `Tamalean.Core.Refutation.Leaf.atomT_of_fresh) tsig a h
      let atomT := mkApp2 (mkConst `Tamalean.Core.Refutation.Leaf.AtomT) tsig a
      mkExpectedTypeHint (← mkAppOptM ``Or.inr
        #[some (← mkAppM ``GTerm.IsFresh #[a]), none, some h]) atomT

/-- **The direct proof of `False`** on a realized leaf, from the witness `w`: a lemma of the proof
library applied to the hypotheses the witness names. -/
def directProof (sig theory : Expr) (w : DirectWitness) : MetaM Expr := do
  match w with
  | .sortDirect c =>
      let h ← realizedHyp c
      let (fresh, tsig, t) ← sortOf h
      unless t.isAppOfArity ``GTerm.func 3 do throwError "direct: no application{indentExpr t}"
      return sortFuncProof fresh tsig t.appFn!.appArg! t.appArg! h
  | .sortFunc c e left =>
      let hc ← realizedHyp c
      let (fresh, tsig, t) ← sortOf hc
      let he ← realizedHyp e
      let he ← if left then pure he else mkEqSymm he
      let some (_, l, r) := (← instantiateMVars (← inferType he)).eq?
        | throwError "direct: no equation"
      unless l == t && r.isAppOfArity ``GTerm.func 3 do throwError "direct: equation mismatch"
      let P := mkApp (mkConst (if fresh then ``GTerm.IsFresh else ``GTerm.IsConst)) tsig
      let hc' ← mkEqMP (← mkCongrArg P he) hc
      return sortFuncProof fresh tsig r.appFn!.appArg! r.appArg! hc'
  | .alienHead e left atoms =>
      let he ← realizedHyp e
      let he ← if left then pure he else mkEqSymm he
      let some (_, l, r) := (← instantiateMVars (← inferType he)).eq?
        | throwError "direct: no equation"
      -- `l = T.normTerm (.func f [a, b])`, `r = .func g bs`
      unless l.isAppOfArity ``GTheory.normTerm 3 && r.isAppOfArity ``GTerm.func 3 do
        throwError "direct: alien-head shape"
      let app := l.appArg!
      unless app.isAppOfArity ``GTerm.func 3 do throwError "direct: alien-head shape"
      let tsig := app.getAppArgs[0]!
      let f := app.getAppArgs[1]!
      let g := r.getAppArgs[1]!
      let l1 := app.appArg!
      unless l1.isAppOfArity ``List.cons 3 do throwError "direct: arity"
      let l2 := l1.appArg!
      unless l2.isAppOfArity ``List.cons 3 && l2.appArg!.isAppOf ``List.nil do
        throwError "direct: arity"
      let args := (l1.appFn!.appArg!, l2.appFn!.appArg!)
      let some (false, _, hf) ← boolFact (mkApp3 (mkConst ``GTheory.alienOpaque) sig theory f)
        | throwError "direct: f is alien"
      let some (true, _, hg) ← boolFact (mkApp3 (mkConst ``GTheory.alienOpaque) sig theory g)
        | throwError "direct: g is not alien"
      let hyp? := fun (k? : Option Nat) => k?.mapM realizedHyp
      let ha ← atomProof tsig args.1 (← hyp? (atoms[0]?).join)
      let hb ← atomProof tsig args.2 (← hyp? (atoms[1]?).join)
      mkAppM `Tamalean.Core.Refutation.Leaf.alien_head2 #[hf, hg, ha, hb, he]

/-- **Close one leaf by the direct proof** of the witness `w` (leaf-cost study): realize it as
`closeLeaf` does, build `directProof`, check it in the elaborator, and make the leaf one auxiliary
theorem.  `false`, with the state unchanged, if the proof cannot be built or does not check. -/
def closeLeafDirect (cache : Cache) (g : MVarId) (w : DirectWitness) : TacticM Bool :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := leafRecDepth }) do
  let s ← saveState
  try
    let g ← Tamalean.LeafCost.phase "leaf/clear" (leaf := true) (clearForLeaf g)
    g.withContext do
      let ty ← g.getType
      let m ← mkFreshExprSyntheticOpaqueMVar ty
      let realized ← Tamalean.LeafCost.phase "leaf/realize" (leaf := true)
        (realizeLeaf cache m.mvarId!)
      let nh ← realized.withContext do
        return (← getLCtx).foldl (fun n d => if d.isImplementationDetail then n else n + 1) 0
      Tamalean.LeafCost.curLeaf.modify fun r => { r with hyps := nh }
      let (sig, registry, _, _) ← parseInteractiveGoal g
      let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
      let pf ← Tamalean.LeafCost.phase "leaf/direct" (leaf := true) <| realized.withContext do
        let pf ← directProof sig theory w
        Tamalean.LeafCost.phase "leaf/direct-check" (leaf := true) do
          unless ← isDefEq (← inferType pf) (mkConst ``False) do throwError "direct: not False"
          Meta.check pf
        pure pf
      realized.assign pf
      let pf ← Tamalean.LeafCost.phase "leaf/instMVars" (leaf := true) (instantiateMVars m)
      Tamalean.LeafCost.phase "leaf/aux" (leaf := true) do
        g.assign (← mkAuxTheorem ty pf (zetaDelta := true))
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
