module

public import Tamalean.Engine.Search.Driver
public import Tamalean.Engine.Search.SourceUnfold
public import Tamalean.Engine.Proof.Constraints.TimeGuard

/-!
# Tamarin's smart ranking, as a heuristic

Tamarin's default heuristic (`--heuristic=s`, `SmartRanking False`; `smartRanking` in
`Theory/Constraint/Solver/ProofMethod.hs`) orders the open goals of a constraint system by four
stable sorts, the last one deciding first:
1. by age, the oldest goal first (`goalNrRanking`);
2. by class, the first that holds (`sortDecisionTree solveFirst`): chain goals; disjunctions;
   goals on a fact named `F_…`; premises of protocol facts that are no loop breakers, but
   `AuthOut`; actions but `KU`; the other premises but `AuthOut` (`KD`, loop breakers); the `KU`
   of a private function; the `KU` of a fresh value; splits of at most three cases; the `KU` of a
   symbol whose precomputed source has one case; the `KU` of a signature; the `KU` of
   `exp(_, mult(…))`; every other goal but a larger split; the larger splits;
3. goals on a fact named `L_…` last (`notSolveLast`);
4. by usefulness (`sortOnUsefulness`): useful goals; then loop breakers and the `KU` of a term with
   no fresh value (probably constructible); then the `KU` of a term with public names only, or
   one that a pair or an inverse in a message a step not after the goal sends holds (currently
   deducible); with a formula guarded by `KU`, every `KU` is useful (`openGoals`, `Goals.hs`).

`Heuristic.tamarinSmart` ranks across the search's tiers (`Heuristic.acrossTiers`), as Tamarin
has none, and gives a move the key (open, usefulness, last, class, age) of the goal it answers,
each read as Tamarin reads it:
* **loop breakers** are computed from the model's protocol rules as Tamarin computes them
  (`loopBreakers`: `useAutoLoopBreakersAC`, `Theory/Tools/LoopBreakers.hs`), and a premise of a
  step is one where its position is one of its rule's;
* **one-case sources** are the cases of the model's source of the symbol
  (`LeafInfo.symbolCases`, `Search.Heuristic.withSources`), Tamarin's precomputed source;
* **a split's size** is its cases as the checker computes them, before it prunes the closed
  ones (`Candidate.rawCases`), as Tamarin's equation store holds them (`splitSize`);
* **the age** of every goal is the creation order of the constraint it is about
  (`Candidate.age`, `Search.goalAge`), Tamarin's goal number;
* **a message counts as sent** where a step that is not after the goal (nor the goal's own) has
  it among its outputs' or deconstructions' top-level terms (`extractible`, `Goals.hs`); no step
  is last, since the formulas have no `last` atom;
* **a goal Tamarin does not count as open** (`openGoals`: the `KU` of a message variable at a
  slot without a step, of a public name, of a pair, an inverse, a product, a union or a term of
  an AC symbol over message variables) comes after every open one: Tamarin never solves it, and
  the search needs it only to build a trace;
* a move with no goal in Tamarin (a conjunction, an existential, an instance, a fresh premise,
  the solution of an equation in a group, an action only one rule has) is simplification there,
  and comes first.
The model has no private function: the frontend declares none.  The annotations `[+]` and `[-]`
on facts are not supported: the frontend does not read them, and a fact is first or last by its
name only (`F_…`, `L_…`).  The moves that close the leaf at once stay first (`orderMoves`), as
Tamarin checks contradictions before its ranking, and the search's simplification tiers keep
their place, as Tamarin's simplifier runs before it (`rankedMoves`).
-/

@[expose] public section

namespace Tamalean.Core.Refutation

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

namespace TamarinRanking

/-! ## Loop breakers

Tamarin's premise solving relation (`premSolvingRelAC`, `Theory/Tools/LoopBreakers.hs`) relates
premise `p` of a rule `R` to every premise of a rule `S` one of whose conclusions unifies with
`p`: solving `p` by `S` opens `S`'s premises.  Its loop breakers are the premises a greedy
depth-first search over it finds closing a cycle (`dfsLoopBreakers`, `Data/DAG/Simple.hs`), in
the order of the relation's list: `S` outermost, then `R`, then `p`, then `S`'s premises. -/

/-- A substitution of the unifier: each bound metavariable with its pattern. -/
abbrev USubst (Sig : GProtocolSignature) := List (TermMetaId × Sig.GTermPattern)

/-- The pattern `p` with its top-level binding in `σ` followed. -/
def walk (σ : USubst Sig) : Nat → Sig.GTermPattern → Sig.GTermPattern
  | 0, p => p
  | n + 1, .metaVar x => match σ.lookup x with
      | some q => walk σ n q
      | none => .metaVar x
  | _, p => p

/-- **Two patterns may be equal modulo the theory `T`**, under the bindings `σ` found so far,
as Tamarin's unification of a conclusion with a premise asks (`unifiableLNFacts`): the equations
`eqs` are solved one by one, a metavariable bound to the pattern it faces, two applications of a
symbol at which the carrier normalizes argument-wise compared argument by argument, two names
compared by name; a metavariable of sort fresh (`fresh`) faces a fresh name or a metavariable, one
of sort public (`pub`) a public name or a metavariable.  A pair the carrier does not tell apart
(`GTheory.clashTerm`) and that no rule above decides, such as two exponentiations under
Diffie–Hellman, may be equal.  `none` where they cannot; past the fuel, they may. -/
def unifiable (T : GTheory Sig) (fresh pub : TermMetaId → Bool) :
    Nat → List (Sig.GTermPattern × Sig.GTermPattern) → USubst Sig → Option (USubst Sig)
  | 0, _, σ => some σ
  | _, [], σ => some σ
  | fuel + 1, (a, b) :: eqs, σ =>
      let a := walk σ (σ.length + 1) a
      let b := walk σ (σ.length + 1) b
      let sortOk := fun (x : TermMetaId) (q : Sig.GTermPattern) => match q with
        | .metaVar y => !(fresh x && pub y) && !(pub x && fresh y)
        | .fresh _ => !pub x
        | .const _ => !fresh x
        | .func _ _ => !fresh x && !pub x
      let bind := fun (x : TermMetaId) (q : Sig.GTermPattern) =>
        if !sortOk x q then none
        else match q with
          | .metaVar y =>
              -- the sorted one stays: the other is bound to it
              if (fresh y || pub y) && !(fresh x || pub x) then
                unifiable T fresh pub fuel eqs ((x, q) :: σ)
              else unifiable T fresh pub fuel eqs ((y, .metaVar x) :: σ)
          | _ =>
              if q.metas.contains x then
                if T.clashTerm (.metaVar x) q then none else unifiable T fresh pub fuel eqs σ
              else unifiable T fresh pub fuel eqs ((x, q) :: σ)
      if a == b then unifiable T fresh pub fuel eqs σ
      else match a, b with
        | .metaVar x, q => bind x q
        | q, .metaVar x => bind x q
        | .func f xs, .func g ys =>
            if f == g && T.splitsAt f then
              if xs.length == ys.length then unifiable T fresh pub fuel (xs.zip ys ++ eqs) σ
              else none
            else if T.clashTerm (.func f xs) (.func g ys) then none
            else unifiable T fresh pub fuel eqs σ
        | p, q => if T.clashTerm p q then none else unifiable T fresh pub fuel eqs σ

/-- The rule's metavariables of sort fresh and of sort public, after the renaming `ren`. -/
def sortsOf (lr : GLawfulProtocolRule Sig) (ren : TermMetaId → TermMetaId) :
    List TermMetaId × List TermMetaId :=
  lr.rule.sideConditions.foldr (init := ([], [])) fun c (fs, ps) => match c with
    | .isFresh (.metaVar m) => (ren m :: fs, ps)
    | .isConst (.metaVar m) => (fs, ren m :: ps)
    | _ => (fs, ps)

/-- **A conclusion of the rule `S` may supply the premise `P` of the rule `R`**: a protocol fact
of one symbol, whose arguments may be equal (`unifiable`), the two rules' metavariables apart. -/
def suppliesPremise (T : GTheory Sig) (S R : GLawfulProtocolRule Sig) (P : GFactPattern Sig) :
    Bool :=
  let off := (R.rule.metas.map (·.val)).foldl max 0 + 1
  let ren := fun (m : TermMetaId) => (⟨m.val + off⟩ : TermMetaId)
  let (fS, pS) := sortsOf S ren
  let (fR, pR) := sortsOf R id
  let fresh := fun m => fS.contains m || fR.contains m
  let pub := fun m => pS.contains m || pR.contains m
  S.rule.conclusions.any fun C => match C.subst (fun m => .metaVar (ren m)), P with
    | .ProtoFact s as, .ProtoFact t bs =>
        s == t && as.length == bs.length &&
          (unifiable T fresh pub (as.length * 64 + 64) (as.zip bs) []).isSome
    | _, _ => false

/-- **Tamarin's premise solving relation** over the registry's protocol rules, as a list in
Tamarin's order: premise `p` of `R` (by `R`'s name) to every premise of `S`, where a conclusion
of `S` may supply `p` (`premSolvingRelAC`). -/
def premiseRelation (registry : GRuleRegistry Sig) : List ((String × Nat) × (String × Nat)) :=
  let rules := registry.rules.filter (·.role == .protocol)
  rules.flatMap fun S => rules.flatMap fun R =>
    R.rule.premises.zipIdx.flatMap fun (P, p) =>
      if suppliesPremise registry.theory S R P then
        S.rule.premises.zipIdx.map fun (_, q) => ((R.name, p), (S.name, q))
      else []

/-- The premises the relation relates `x` to, in its order (`image`). -/
def image (rel : List ((String × Nat) × (String × Nat))) (x : String × Nat) :
    List (String × Nat) :=
  rel.filterMap fun (a, b) => if a == x then some b else none

/-- The depth-first search of `dfsLoopBreakers` from `x`, with its parents `parents`, and the
premises visited and the loop breakers found so far: `x` is a loop breaker where the relation
leads from it back to a parent or to itself, and else the search goes on into each premise it
leads to that is not visited yet. -/
def findBreakers (rel : List ((String × Nat) × (String × Nat))) :
    Nat → List (String × Nat) → String × Nat → List (String × Nat) × List (String × Nat) →
      List (String × Nat) × List (String × Nat)
  | 0, _, _, st => st
  | fuel + 1, parents, x, (vis, brk) =>
      let vis := x :: vis
      let parents := x :: parents
      let ys := image rel x
      if ys.any parents.contains then (vis, brk ++ [x])
      else ys.foldl (init := (vis, brk)) fun st y =>
        if st.1.contains y then st else findBreakers rel fuel parents y st

/-- **The loop breakers of the registry's protocol rules**, Tamarin's (`useAutoLoopBreakersAC`):
each a rule's name and the position of one of its premises. -/
def loopBreakers (registry : GRuleRegistry Sig) : List (String × Nat) :=
  let rel := premiseRelation registry
  let n := rel.length + 1
  (rel.foldl (init := (([] : List (String × Nat)), ([] : List (String × Nat))))
    fun st (x, _) => if st.1.contains x then st else findBreakers rel n [] x st).2

/-! ## Actions only one rule has

Tamarin's simplifier solves an action goal at once where only one rule has an action of its
symbol and arity (`solveUniqueActions`, `Simplify.hs`): the goal never reaches the ranking.  The
attacker's `K(m)`, which only `isend` has, is one. -/

/-- The symbol and arity of an action, as Tamarin compares actions (`(tag, arity)`). -/
def actionKey : GActionPattern Sig → String × Nat
  | .ProtoAction a args => (Sig.actionName a, args.length)
  | .KU _ => ("!KU", 1)
  | .K _ => ("!K", 1)
  | .Fresh _ => ("!Fresh", 1)

/-- **The actions only one rule of the registry has**, each once among all actions of all rules
(`solveUniqueActions`). -/
def uniqueActions (registry : GRuleRegistry Sig) : List (String × Nat) :=
  let keys := registry.rules.flatMap fun lr => lr.rule.actions.map actionKey
  keys.filter fun k => keys.count k == 1

/-! ## The goal a move answers -/

/-- The term of the `KU` goal the move `r` answers at `ctx`, with the slot of the step it is
for, and whether the `KU` is logged there: the `KU` whose origin it finds, at its slot, or the
term of a `KU` or an `In` premise it solves, of the step at its slot (Tamarin turns either into a
`KU` goal at once, `exploitPrems`, logged at a new slot just before the step). -/
def kuGoal? (ctx : Ctx Sig) : Reduction Sig → Option (Sig.GTermPattern × TimeMetaId × Bool)
  | .solveAction s (.KU p) => some (p, s, true)
  | .solvePremise t l =>
      let F? : Option (GFactPattern Sig) :=
        (nodesAt ctx t).findSome? fun (n : Checker.Node Sig) => n.premise? l
      match F? with
      | some (.KU p) | some (.In p) => some (p, t, false)
      | _ => none
  | _ => none

/-- **The premise is a loop breaker**: the premise `l` of the step at `t` is at a position of its
rule's that is one (`loopBreakers`). -/
def premiseBreaker (breakers : List (String × Nat)) (ctx : Ctx Sig) : Reduction Sig → Bool
  | .solvePremise t l =>
      (nodesAt ctx t).any fun (n : Checker.Node Sig) => breakers.contains (n.rule.name, l)
  | _ => false

/-- Every leaf of `p` (a name or a metavariable) satisfies `leaf`. -/
def allLeaves (leaf : Sig.GTermPattern → Bool) : Sig.GTermPattern → Bool
  | .func _ args => args.attach.all fun ⟨a, _⟩ => allLeaves leaf a
  | p => leaf p

/-- The terms the attacker reads off `t` by unpairing and inverting (Tamarin's
`toplevelTerms`). -/
def topParts : Sig.GTermPattern → List Sig.GTermPattern
  | .func f args =>
      if Sig.funName f == "pair" || Sig.funName f == "inv" then
        .func f args :: args.attach.flatMap fun ⟨a, _⟩ => topParts a
      else [.func f args]
  | t => [t]

/-- `φ` has a guard on `KU`: a negated `KU` atom of a universal (`hasKUGuards`). -/
def guardsKU : NNFFormula Sig → Bool
  | .atom false (.action (.KU _) _) => true
  | .and a b | .or a b => guardsKU a || guardsKU b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => guardsKU a
  | _ => false

/-- **The `KU` of `p` at a slot is an open goal to Tamarin** (`openGoals`): not of a message
variable at a slot without a step (`stepAt`), nor of a term of public names only (`pubTerm`), nor
of a pair, an inverse, a product or a union, which Tamarin splits as it adds them, nor of a term
of an AC symbol (`ac`) over message variables. -/
def kuOpen (msgVar pubTerm : Sig.GTermPattern → Bool) (ac : Sig.FunSym → Bool) (stepAt : Bool) :
    Sig.GTermPattern → Bool
  | .func f args =>
      let n := Sig.funName f
      !(n == "pair" || n == "inv" || n == "mult" || n == "union")
        && !(ac f && args.all msgVar) && !(args.isEmpty && pubTerm (.func f args))
  | p => !(msgVar p && !stepAt) && !pubTerm p

/-- **The class of the goal a candidate answers** in Tamarin's decision tree (`solveFirst`),
`0` for a move Tamarin's simplifier takes; `ku` is the term of its `KU` goal, if it answers one,
`fresh` tells a fresh value, `oneCase` a symbol whose source has one case, `unique` an action only
one rule has (`uniqueActions`), and `breaker` a loop breaker. -/
def goalClass (fresh : Sig.GTermPattern → Bool) (oneCase : Sig.FunSym → Bool)
    (unique : String × Nat → Bool) (ku : Option Sig.GTermPattern) (breaker : Bool)
    (c : Candidate Sig) : Nat :=
  match ku with
  | some p =>
      if fresh p then 8
      else match p with
        | .func f args =>
            if oneCase f then 10
            else if Sig.funName f == "sign" then 11
            else match args with
              | [_, .func g _] => if Sig.funName f == "exp" && Sig.funName g == "mult" then 12 else 13
              | _ => 13
        | _ => 13
  | none => match c.view, c.move with
    | .chain, _ => 1
    | .premise "Out" .., _ => 1
    | _, .splitNotBefore .. => 2
    -- the solution of an equation in a group is Tamarin's unification, in its simplifier
    | _, .solveFor .. => 0
    | .disjunction, .decomposeFormula (.or ..) => 2
    | .disjunction, _ => 0
    | .premise f .., _ =>
        if f == "Fr" then 0
        else if f.startsWith "F_" then 3
        else if f == "AuthOut" then 13
        else if breaker then 6 else 4
    | _, .solveAction _ A => if unique (actionKey A) then 0
        else if (actionKey A).1.startsWith "F_" then 3 else 5
    | .kd _, _ => 6
    | .split, _ => if c.rawCases.get ≤ 3 then 9 else 14
    | _, _ => 0

/-- `1` for a goal on a fact named `L_…`, which Tamarin solves last. -/
def solveLast : GoalView → Nat
  | .premise f .. | .action f _ => if f.startsWith "L_" then 1 else 0
  | _ => 0

/-- The position of the premise a candidate solves, `0` for another goal: Tamarin numbers the
premises of a step in their order. -/
def premisePosition : GoalView → Nat
  | .premise _ _ _ l => l
  | _ => 0

/-- **The slots the context orders at or after `#i`**, by its orderings, edges and chains and
its equations between slots (Tamarin's `reachableSet` over `rawLessRel`). -/
def notBefore (rc : Ctx Sig) (i : TimeMetaId) : List TimeMetaId :=
  let lts := ltEdges rc
  let eqs := eqEdges rc
  let (le, lt) := reachN lts eqs [] (lts.length + eqs.length + 1) ([i], [])
  le ++ lt

end TamarinRanking

open TamarinRanking in
/-- **Tamarin's smart ranking** (`--heuristic=s`, its default): each move keyed by whether its
goal is open to Tamarin, and by the usefulness, the last-ness, the class and the age of the goal
it answers, across the search's tiers. -/
def Heuristic.tamarinSmart (registry : GRuleRegistry Sig) : Heuristic Sig :=
  let breakers := loopBreakers registry
  let unique := uniqueActions registry
  let groupOps := registry.theory.groups.map (·.op)
  { name := "Tamarin's smart ranking"
    acrossTiers := true
    readsSources := true
    keys := some fun info cs =>
      let rc := readCtx info.ctx
      let defs := ctxDefs registry.theory rc
      let n := defs.length + 1
      let res := resolveN defs n
      let metas := freshMetasR defs n rc
      let pubs := publicVars defs n rc
      let fresh := fun (p : Sig.GTermPattern) => match p with
        | .fresh _ => true
        | .metaVar m => metas.contains m
        | _ => false
      let pubLeaf := fun (p : Sig.GTermPattern) => match p with
        | .const _ => true
        | .metaVar m => pubs.contains m.val
        | _ => false
      let msgVar := fun (p : Sig.GTermPattern) => match p with
        | .metaVar m => !metas.contains m && !pubs.contains m.val
        | _ => false
      let ac := fun (f : Sig.FunSym) => groupOps.contains f || Sig.funName f == "union"
      let oneCase := fun (f : Sig.FunSym) =>
        (info.symbolCases.find? (·.1 == f)).any fun (_, k) => k.get == some 1
      let kuGuards := rc.any fun c => match c with
        | .formula φ => guardsKU φ
        | _ => false
      -- every sending step, with the top-level terms of its outputs and deconstructions
      let sent := info.ctx.filterMap fun c => match c with
        | .node s nd => some (s, nd.conclusions.flatMap fun F => match F with
          | .Out t | .KD t => topParts (res t)
          | _ => [])
        | _ => none
      cs.map fun (c : Candidate Sig) =>
        let ku := (kuGoal? info.ctx c.move).map fun (p, s, logged) => (res p, s, logged)
        let breaker := premiseBreaker breakers info.ctx c.move
        -- a `KU` a premise asks for is logged at a new slot, which has no step
        let opened : Nat := match ku with
          | some (p, s, logged) =>
              if kuOpen msgVar (allLeaves pubLeaf) ac (logged && hasRuleAt info.ctx s) p then 0
              else 1
          | none => 0
        let useful : Nat := if breaker then 1 else match ku with
          | some (p, s, _) =>
              if kuGuards then 0
              else if allLeaves pubLeaf p then 2
              else
                let after := notBefore rc s
                if sent.any (fun (j, ts) => !after.contains j && ts.contains p) then 2
                else if allLeaves (!fresh ·) p then 1
                else 0
          | none => 0
        [-(opened : Int), -(useful : Int), -(solveLast c.view : Int),
          -(goalClass fresh oneCase unique.contains (ku.map (·.1)) breaker c : Int),
          -(c.age : Int),
          -(premisePosition c.view : Int)] }

namespace Search

/-- **The heuristic `h` with the cases of the model's sources**, where it reads them
(`Heuristic.readsSources`), each computed where first read: for every goal of a model's table
that is the `KU` of an application `f(…)` (`tableGoals`, Tamarin's `KU` goals of its precomputed
sources), the cases of the graph source of the criteria's data `D` whose goal it is, the model's
table; where `D` has none and the carrier is a destructor layer over free constructors, the
cases of the entry the unfolding computes for it (`unfoldEntry`), as the frontend computes a
model's table (`source_table`); else none. -/
def Heuristic.withSources (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (h : Heuristic Sig) : Heuristic Sig :=
  if !h.readsSources then h else
  let D' := { D with heuristic := .searchOrder }
  { h with symbolCases := (tableGoals registry.theory D').filterMap fun goal =>
      let f? := goal.findSome? fun c => match c with
        | .formula (.atom true (.action (.KU (.func f _)) _)) => some f
        | _ => none
      f?.map fun f => (f, Thunk.mk fun _ =>
        match D'.graphSources.find? (·.goal == goal) with
        | some g => (g.cases ⟨[], []⟩ g.goal).map (·.length)
        | none =>
            if registry.theory.constructorStructural then
              some (unfoldEntry registry D' goal).entry.cases.length
            else none) }

end Search

end Tamalean.Core.Refutation
