module

public import Tamalean.Engine.Search.Driver
public import Tamalean.Engine.Search.SourceUnfold
public import Tamalean.Engine.Proof.Constraints.TimeGuard
public import Tamalean.Engine.Proof.Constraints.Last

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
has none, and gives a move the key (open, usefulness, last, class, age, premise position) of the
goal it answers.  It reads no move's cases but a split's number of them, as Tamarin reads the
size of a split off its equation store; the search computes the cases of the move it takes only,
the first in this order that the checker accepts with progress (`pickedMove?`).  The search's
simplification tiers keep their place, as Tamarin's simplifier runs before its ranking
(`simplificationMove?`).

**What is Tamarin's.**  The four sorts and their order, the classes of the decision tree, the
usefulness of a goal and which goals are open, each read as Tamarin reads it:
* **Tamarin's views of a term** (`Views`: a pair, an inverse, a product, a union, an
  exponentiation) are read off what the search knows of the model, never off a symbol's name:
  the criteria's transparent constructors and union symbols, the carrier's groups and tables of
  variants.  A signature is told by its name `sign`, as Tamarin tells it (`isSignatureGoal`);
* **a goal Tamarin does not count as open** (`openGoals`: the `KU` of a message variable at a
  slot without a step, of a public name, of a pair, an inverse, a product, a union, a nullary
  function or a term of an AC symbol over message variables) comes after every open one:
  Tamarin never solves it, and the search needs it only to build a trace.  So does the `KU` of
  an application that Tamarin's rules modulo AC name by a message variable (`variantVar`): an
  application of a symbol with a table of variants, not known to be irreducible, whose variants
  still differ.  In Tamarin the split of the rule's variants is a goal of its own, and only that
  split gives the `KU` a term other than a variable;
* **a premise Tamarin has solved** comes after every open goal too (`premiseSolved`): one that
  an edge or a chain of the context ends at, as Tamarin solves a premise goal by inserting the
  edge, or the chain of a `KD` premise (`solvePremise`, `solveChain`, `Goals.hs`), and a `KU`
  premise whose `KU`, logged before its step, has a step at its slot, as Tamarin turns a `KU`
  premise into that action at once (`exploitPrems`, `Reduction.hs`) and the step solves it.  The
  search offers the chase of such a premise again while the equations of its edge are open:
  Tamarin unifies the two facts of an edge as it inserts it (`insertEdges`), and here those
  equations are constraints that later moves solve.  Ranked as an open goal, the chase of a `KD`
  premise came before the split of those equations, and added a second step, which the merges
  folded into the first, again and again until the fuel ran out;
* **an action Tamarin's simplifier solves** (`solveUniqueActions`: only one rule has an action
  of its name and arity, and no argument of it is a union) comes first, as do the other moves
  with no goal in Tamarin (a conjunction, an existential, an instance, a fresh premise, and the
  naming of a sorted group term: Tamarin answers a sort condition on a product inside its
  unification);
* **a step of Tamarin's unification of an equation** comes first too (`unifiesOnInsertion`): the
  identification of the nonces of an equation, or of two atoms of an equation in a group, the
  decomposition of two irreducible applications of one symbol, and the solution of an equation in
  a group.  Tamarin unifies an equation where it inserts it, with a case for each unifier
  (`SplitNow`), before it ranks any goal: the two facts of an edge (`insertEdges`, which also
  ends a chain, `solveChain`), the substitution of a precomputed source's case
  (`solveSubstEqs`, `Sources.hs`), an action with an action of its node (`solveAction`), and the
  equation of a formula (`insertAtom`).  Here those equations are constraints, and these moves
  solve them.  A split on the variants of a symbol is no such step: it is Tamarin's split of the
  variants of a rule, which is a goal (`solveRuleConstraints`, `SplitG`), ranked by its size;
* **the unification of a source case with its use** comes first, all of it
  (`Candidate.sourceCase`): every move on an equation or a sort condition that a case of a graph
  source (a model's table entry among them) added where the search used the source, or that such
  a move added, a split on the variants of a side of the equation or of the term of the sort
  condition included.  Tamarin applies a precomputed source by matching its goal with the goal
  and unifying the matcher with each case (`refineSubst`, `Sources.hs`), and the case's
  substitution with the constraint system's (`conjoinSystem`, `Reduction.hs`), each with a case
  per unifier (`solveSubstEqs SplitNow`), before it ranks any goal.  A table entry's case is
  stored in normal form, with the goal's arguments defined (`?1 = mult(~?3, ?6)`, from a step of
  `d_exp`; `normalFormMove?`), which the use instantiates; where a source's case keeps an
  equation at its goal's symbol, Tamarin's terms are normal forms and its unification is modulo
  AC, so the split on the variants of the case's side, which says that it is a normal form,
  belongs to that unification here;
* **every `KU` is useful** where a formula Tamarin keeps (a universal) has a quantifier guarded
  by `KU`, a universal's or an existential's, with `K(t)` read as `KU(t)` (`hasKUGuards`);
* **a message counts as sent** where a step that is not after the goal (nor the goal's own) has
  it among its outputs' or deconstructions' top-level terms (`extractible`, `Goals.hs`), and is
  not the last step (`Constraint.last`), from which Tamarin deduces no message.  The terms are
  compared in normal form (`resolveNorm`), as Tamarin's terms are normal forms;
* **the `KU` goal that deconstruction before construction leaves open**: Tamarin's simplifier
  only orders a step concluding `KD(m)` before the step with the action `KU(m)`
  (`exploitUniqueMsgOrder`, `Simplify.hs:167-173`), so the `KU` stays an open goal, which a step
  before it deduces (`extractible`, `Goals.hs:141-157`) and the ranking puts last (`tagUsefulness
  CurrentlyDeducible = 2`, `ProofMethod.hs:1074`).  Here the ordering also puts a `coerce` at the
  `KU`'s slot (`coerceAtSlot`), and the `coerce`'s premise `KD(m)` is what is left: its chase is
  ranked as that `KU` goal (`coerceGoal?`);
* **a split's size** is its cases as the checker computes them, before it prunes the closed ones
  (`Candidate.rawCases`), as Tamarin's equation store holds them (`splitSize`);
* the premise `Out` of the attacker's receiving step counts as a chain goal, as Tamarin solves it
  inside the step that solves the `KD` premise (`.premise "Out"`).

**What differs from Tamarin, and why.**
* **Loop breakers** (`loopBreakers`) are Tamarin's depth-first search over its premise solving
  relation (`useAutoLoopBreakersAC`, `Theory/Tools/LoopBreakers.hs`), on the protocol rules
  themselves rather than on their variants, with syntactic unification refined by the carrier's
  clashes, and without Tamarin's exclusion of a `[no_precomp]` premise, which the reader skips.
  For rules whose terms have no variants beyond themselves this is Tamarin's relation; on the
  models compared with Tamarin (`Test/Search/TamarinRanking.lean`), Tamarin 1.12.0 prints the
  same loop breakers as this computes.
* **One-case sources** are the entries of the model's source table, or the unfoldings that
  compute one (`LeafInfo.symbolCases`, `Search.Heuristic.withSources`): this tool's precomputed
  sources, which can have another number of cases than Tamarin's for one symbol.
* **The age** of a goal is the place of the constraint it is about among the leaf's
  constraints (`Candidate.age`, `Search.goalAge`), their creation order, as Tamarin numbers its
  goals; a move that replaces a constraint (`solveFor`, a substitution) makes it the newest,
  where Tamarin keeps the goal's number.
* **The annotations `[+]` and `[-]`** on facts are not supported: the reader skips them, with a
  warning, and a fact is first or last by its name only (`F_…`, `L_…`).  The frontend declares
  no private function.
* **The constraint systems differ**, so the two tools do not always have the same goals: where
  Tamarin's source of a fact already holds the premises one rule supplies, the search solves them
  as moves of their own (ranked as premises; with a model's oracle, as no goal, `premiseSourced`),
  and the search's splits of equations and its chains are its own.  The
  comparison with Tamarin's proofs, step by step, is in `Test/Search/TamarinRanking.lean` and
  `scripts/tamarin-ranking/`.
* **The unification of an equation** is a step of its own here, ranked first, by age among the
  moves with no goal in Tamarin; Tamarin makes it inside the step that inserts the equation.
  The search takes it where it applies: the nonces of an equation are identified once its sides
  are resolved to nonces.  It comes first for the equations of two rule instances at one step
  too (`nodeEq`), which Tamarin unifies later (`setNodes`, `SplitLater`) and, where they have
  more than one unifier, ranks as a split of its equation store, by its size.
* **A source case's split on variants** comes first even where the case's side is the term of
  a protocol rule with variants: Tamarin keeps the split of that rule's variants a goal of the
  case (`conjoinSystem` adds it as a `SplitG`), ranked by its size, where here one split on the
  variants of the side does both, the rule's variants and the normal form of the case's term.
  The attacker's rules have no such split in Tamarin: each variant of `d_exp` is a rule of its
  own (`dhIntruderRules`, `variantsIntruder`).

**A model's oracle.**  `Heuristic.tamarinSmart registry (oracle := o)` is Tamarin's `O` with the
oracle `o` (`GoalOracle`): the open goals `o` gives a priority come first, the larger first, each
priority's goals in the smart order, and the other goals after them in the smart order, as
Tamarin solves the goals its oracle returns first (`oracleRanking`,
`Theory/Constraint/Solver/ProofMethod.hs:601-631`).  The moves that are no goal in Tamarin stay
before them, as Tamarin's simplifier and its unification take them before it consults its
oracle: the moves of the unification of a source case with its use among them (class `0`,
`Candidate.sourceCase`), which Tamarin makes inside the step that applied the source.  So do,
after those, the premises Tamarin's precomputed source would already have solved
(`premiseSourced`): a protocol premise, no loop breaker, of a step brought in to supply a fact
(by a table's or a source's case, or by the search's chase of a premise or a message), not of a
step the search inserted for an action goal.  Tamarin's sources solve every such premise back to
the loop breakers (`saturateSources`, `Sources.hs`), and the model's tables only a few edges
deep (`tamalean.sourceTableDepth`), so the search has them as goals where Tamarin has none, and a
model's oracle, written for Tamarin's goals, has no line for them.  A goal
Tamarin does not count as open stays after every open one, as Tamarin never hands it to the
oracle.  The oracle reads each goal as the ranking does (`SmartGoal`) and the
lemma's name (`LeafInfo.lemma`), which Tamarin passes to its oracle; the port of a model's oracle
is the model's (WireGuard's, `Tamalean/Examples/Native/WireGuard/Oracle.lean`).  Without `oracle` the
keys are those of Tamarin's `s`, as above.
-/

@[expose] public section

open Tamalean.Spec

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
def premiseRelation (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : List ((String × Nat) × (String × Nat)) :=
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
def loopBreakers (registry : GRuleRegistry Sig) [RegistryCarrier registry] : List (String × Nat) :=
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
def uniqueActions (registry : GRuleRegistry Sig) [RegistryCarrier registry] : List (String × Nat) :=
  let keys := registry.rules.flatMap fun lr => lr.rule.actions.map actionKey
  keys.filter fun k => keys.count k == 1

/-- The arguments of an action. -/
def actionArgs : GActionPattern Sig → List Sig.GTermPattern
  | .ProtoAction _ args => args
  | .KU p | .K p | .Fresh p => [p]

/-! ## Tamarin's views of a term

Tamarin tells a pair, an inverse, a product, a union and an exponentiation by its built-in views
(`viewTerm2`: `FPair`, `FInv`, `FMult`, `FUnion`, `FExp`).  Here each is read off what the search
knows of the model, never off a symbol's name: the constructors whose `KU` the criteria split at
once (`LeafInfo.transparent`: implicit pairing's `pair`), the carrier's groups (`GTheory.groups`:
a group with an inverse symbol is Diffie–Hellman's product, its inverse symbol Tamarin's
inverse; xor's group has none), the criteria's union symbols (`LeafInfo.unions`), and the
carrier's tables of variants (`GTheory.variants`: Diffie–Hellman's exponentiation).  A signature
is the one goal Tamarin tells by name (`isSignatureGoal` compares the name with `sign`), and so
does this ranking. -/

/-- **The heads Tamarin's views tell apart**, for one leaf. -/
structure Views (Sig : GProtocolSignature) where
  /-- `FPair`: a constructor the criteria split at once. -/
  pair : Sig.FunSym → Bool
  /-- `FInv`: the inverse symbol of one of the carrier's groups. -/
  inv : Sig.FunSym → Bool
  /-- `FMult`: the operation of one of the carrier's groups that has an inverse symbol. -/
  product : Sig.FunSym → Bool
  /-- `FUnion`: a union symbol of the criteria. -/
  union : Sig.FunSym → Bool
  /-- An AC symbol (`isTrivialACFunSymTerm`): the operation of one of the carrier's groups (a
  product, xor's sum) or a union symbol. -/
  ac : Sig.FunSym → Bool
  /-- `FExp`: a symbol the carrier has a table of variants for. -/
  exp : Sig.FunSym → Bool

/-- The views of the carrier `T`, with the criteria's transparent constructors and union symbols
(`LeafInfo.transparent`, `LeafInfo.unions`). -/
def Views.of (T : GTheory Sig) (transparent unions : List Sig.FunSym) : Views Sig where
  pair f := transparent.contains f
  inv f := T.groups.any (·.inv == some f)
  product f := T.groups.any fun G => G.op == f && G.inv.isSome
  union f := unions.contains f
  ac f := T.groups.any (·.op == f) || unions.contains f
  exp f := T.variants.any (·.sym == f)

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

/-- **The `KU` goal Tamarin keeps where the search has a `coerce`**: the term `m` and the slot
`#t` of the `coerce` whose premise `KD(m)` the move `r` solves (the premise `l` of the step at
`#t`), where `m` is an application of a symbol the normalizer keeps argument-wise and no
transparent one (`transparent`), the terms deconstruction before construction puts a `coerce`
at (`coerceAtSlot`).

Tamarin's simplifier orders a step concluding `KD(m)` before the step with the action `KU(m)`,
and adds nothing else (`exploitUniqueMsgOrder`, `Theory/Constraint/Solver/Simplify.hs:167-173`):
the `KU` goal stays open, and the step concluding `KD(m)` is before it, so Tamarin counts the
goal as currently deducible (`extractible`, `Goals.hs:141-157`, `:115`) and ranks it after every
useful goal (`tagUsefulness CurrentlyDeducible = 2`, `ProofMethod.hs:1074`).  The reduction here
also puts a `coerce` at the `KU`'s slot, which solves the `KU` and leaves the `coerce`'s premise
`KD(m)`; ranked as a `KD` premise, its chase would come before Tamarin's next goal.  So the
ranking reads that chase as the `KU` goal where a step not after `#t` sends `m` or deconstructs
it, as Tamarin's `extractible` reads it, in the keys of `Heuristic.tamarinSmart`.  Elsewhere the
chase keeps the key of a `KD` premise: Tamarin has that goal where it solved a `KU` goal by
`coerce`, and solves it by a chain (`solvePremise`, `Goals.hs:261-277`). -/
def coerceGoal? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (transparent : List Sig.FunSym) (ctx : Ctx Sig) :
    Reduction Sig → Option (Sig.GTermPattern × TimeMetaId)
  | .solvePremise t l =>
      (nodesAt ctx t).findSome? fun (n : Checker.Node Sig) =>
        if n.rule == AttackerRules.coerce Sig then
          match n.premise? l with
          | some (.KD m@(.func f _)) =>
              if registry.theory.argwise f && !transparent.contains f then some (m, t) else none
          | _ => none
        else none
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
def topParts (V : Views Sig) : Sig.GTermPattern → List Sig.GTermPattern
  | .func f args =>
      if V.pair f || V.inv f then
        .func f args :: args.attach.flatMap fun ⟨a, _⟩ => topParts V a
      else [.func f args]
  | t => [t]

/-- An atom on the attacker's knowledge: `KU(t) @ #i`, or `K(t) @ #i`, which Tamarin reads as
`KU` in a formula. -/
def kuAtom : FormulaAtom Sig → Bool
  | .action (.KU _) _ | .action (.K _) _ => true
  | _ => false

/-- The body of an existential has a guard on `KU`: an atom on the attacker's knowledge among
the conjuncts it opens with, through the existentials nested there (`kuAtom`). -/
def exGuardsKU : NNFFormula Sig → Bool
  | .atom true a => kuAtom a
  | .and a b => exGuardsKU a || exGuardsKU b
  | .exM _ _ a | .exT _ a => exGuardsKU a
  | _ => false

/-- **`φ` has a guard on `KU`** (`guardFactTags`): a quantifier of it, universal or
existential, is guarded by an atom on the attacker's knowledge (`kuAtom`).  A universal's guards
are its negated atoms; an existential's, the atoms among the conjuncts its body opens with. -/
def guardsKU : NNFFormula Sig → Bool
  | .atom false a => kuAtom a
  | .and a b | .or a b => guardsKU a || guardsKU b
  | .allM _ _ a | .allT _ a => guardsKU a
  | .exM _ _ a | .exT _ a => exGuardsKU a || guardsKU a
  | _ => false

/-- **A formula of the leaf that Tamarin keeps in its store has a guard on `KU`**
(`hasKUGuards`, over `sFormulas`): Tamarin opens an existential, splits a conjunction and makes a
disjunction a goal as it adds them, and keeps the universals; the leaf keeps every formula it was
given, so only its universals are read. -/
def storedGuardsKU : NNFFormula Sig → Bool
  | φ@(.allM ..) | φ@(.allT ..) => guardsKU φ
  | _ => false

/-- **The application `p` is a variable of Tamarin's rule modulo AC**: `p` is an application
`f(args)` of a symbol with a table of variants in the carrier `T` (`variantsOf`, the table of a
ground equation's head among them), none of the irreducible applications `irrs` of the context
denotes it (`sameValue`, as the search's split reads the context, `Search.kuSplit?`), and more
than one case of its split is left by its arguments (`variantPruned`, with the metavariables
`atoms` the context pins to atoms).

Tamarin turns a protocol rule into its variants by naming every application of a symbol that
may reduce with a new message variable (`abstrTerm`, `variantsProtoRule`,
`Theory/Tools/RuleVariants.hs:102-108`), computing the variants of those applications, and
substituting into the rule what all the variants agree on (`simpDisjunction`, line 81): the
whole variant where only one is left (`simpSingleton`, `Theory/Tools/EquationStore.hs:414`).
What is left is the split of the rule's variants, which Tamarin adds as a goal of its own where
it inserts the rule (`solveRuleConstraints`, `Theory/Constraint/Solver/Reduction.hs:790-798`).
Until that split is solved the application is the variable, and its `KU` is the `KU` of a
message variable.  Where the variants all have one head, Tamarin substitutes that head over new
variables (`simpAbstractFun`, `EquationStore.hs:424-451`), and the `KU` is open.  This test does
not tell that case apart, which the tables of the carriers do not leave: where more than one case
of `exp`'s table is left, one of them has an argument, a part of one, or `DH-neutral` for its
result, and a ground equation's head has a case for its right-hand side (`true()` for `verify`)
and one for itself. -/
def variantVar (T : GTheory Sig) (atoms : List TermMetaId) (irrs : List Sig.GTermPattern) :
    Sig.GTermPattern → Bool
  | .func f args =>
      match variantsOf T f args.length with
      | some V =>
          !irrs.any (sameValue T (.func f args))
            && 1 < (V.cases.filter fun c => !variantPruned T atoms args c).length
      | none => false
  | _ => false

/-- **The `KU` of `p` at a slot is an open goal to Tamarin** (`openGoals`): not of a message
variable at a slot without a step (`stepAt`), nor of a term of public names only (`pubTerm`), nor
of a pair, an inverse, a product or a union, which Tamarin splits as it adds them, nor of a term
of an AC symbol over message variables (`Views`).  Nor of an application that Tamarin's rule
modulo AC names by a message variable (`variantVar`), at a slot without a step: Tamarin does not
count the `KU` of a message variable as open where its slot has no step
(`Theory/Constraint/Solver/Goals.hs:79`), and a `KU` premise is a `KU` at a new slot without a
step (`exploitPrem`, `Reduction.hs:265-269`).  Tamarin ranks open goals only (`rankProofMethods`,
`ProofMethod.hs:526`), so it never solves that `KU` while the application is a variable: the
split of the rule's variants, an open goal (`Goals.hs:106`), instantiates it first. -/
def kuOpen (V : Views Sig) (msgVar pubTerm variantVar : Sig.GTermPattern → Bool)
    (stepAt : Bool) : Sig.GTermPattern → Bool
  | .func f args =>
      !(V.pair f || V.inv f || V.product f || V.union f)
        && !(V.ac f && args.all msgVar) && !(args.isEmpty && pubTerm (.func f args))
        && !(variantVar (.func f args) && !stepAt)
  | p => !(msgVar p && !stepAt) && !pubTerm p

/-- **The move chases a premise that Tamarin has solved**, which is no goal in Tamarin
(`openGoals`): it solves premise `l` of the step at `#t` (`solvePremise`), and an edge or a
chain of the context ends at that premise, at a slot of the class of `#t` in `cls`, as Tamarin
solves a premise goal by inserting the edge, or the chain of a `KD` premise (`solvePremise`,
`solveChain`, `Goals.hs`); or the premise is a `KU` whose logging before the step, `KU(u) @ #p`
with `u` the premise's term after the definitions `res`, has a step at a slot of the class of
`#p`: Tamarin turns a `KU` premise into that action at once (`exploitPrems`, `Reduction.hs`),
and the step solves it.  `rc` is the expansion of `ctx`, which holds the edges, the chains and
the loggings, and `ctx` holds the nodes. -/
def premiseSolved (ctx rc : Ctx Sig) (cls : List (Nat × Nat))
    (res : Sig.GTermPattern → Sig.GTermPattern) : Reduction Sig → Bool
  | .solvePremise t l =>
      let cl := fun (s : TimeMetaId) => classRep cls s.val
      let linked := rc.any fun c => match c with
        | .edge _ _ t' l' | .chain _ _ t' l' => l' == l && cl t' == cl t
        | _ => false
      let F? : Option (GFactPattern Sig) :=
        (nodesAt ctx t).findSome? fun (n : Checker.Node Sig) => n.premise? l
      linked || match F? with
        | some (.KU u) => rc.any fun c => match c with
            | .formula (.atom true (.action (.KU u') p)) =>
                res u' == res u && rc.contains (Constraint.ltIdx p t)
                  && ctx.any fun c' => match c' with
                    | .node s _ => cl s == cl p
                    | _ => false
            | _ => false
        | _ => false
  | _ => false

/-- **The move chases a premise that Tamarin's precomputed source would already have solved**: it
solves premise `l` of the step at `#t`, a protocol fact (no `KU`, `KD`, `In`, `Out` or `Fr`) of a
protocol rule's that is no loop breaker (`breakers`), and the step was brought in to supply a fact:
an edge or a chain of the context starts at a slot of the class of `#t` in `cls`.  `rc` is the
expansion of `ctx`, which holds the edges and the chains, and `ctx` holds the nodes.

Tamarin solves a premise goal, and the `KU` goal of a symbol it has a source for, by a precomputed
source (`solveWithSource`, `Theory/Constraint/Solver/ProofMethod.hs:315-320`), whose cases it
saturated beforehand: `saturateSources` solves in each case every goal that is safe
(`solveAllSafeGoals`, `Theory/Constraint/Solver/Sources.hs:145-217`), and a premise goal is
safe where it is no loop breaker, no `KU` and no `KD` of xor (`safeGoal`, line 155).  So the
premises of every protocol step a source brought in are solved as the source is applied, back to
the loop breakers, and the steps they bring in have theirs solved too.  A protocol step enters
Tamarin's constraint system otherwise only for an action goal (`solveAction`, `Goals.hs:219`), whose
premises are goals.  Here a step comes in to supply a fact (a case of a model's table, a graph
source, or the search's own chase of a premise or of a message), and so has an edge or a chain
out of its slot, or it comes in for an action goal, and has none until a merge makes it one with
a step of the first kind, as Tamarin's merge does.  The model's tables unfold a premise a few
edges only (`tamalean.sourceTableDepth`), so the premises past their depth are open here and
solved in Tamarin.  A model's oracle is written for Tamarin's goals: the oracle mode of
`Heuristic.tamarinSmart` ranks these premises with the moves that are no goal in Tamarin. -/
def premiseSourced (breakers : List (String × Nat)) (ctx rc : Ctx Sig) (cls : List (Nat × Nat)) :
    Reduction Sig → Bool
  | .solvePremise t l =>
      let cl := fun (s : TimeMetaId) => classRep cls s.val
      let supplies := rc.any fun c => match c with
        | .edge s _ _ _ | .chain s _ _ _ => cl s == cl t
        | _ => false
      supplies && (nodesAt ctx t).any fun (n : Checker.Node Sig) =>
        n.rule.role == .protocol && !breakers.contains (n.rule.name, l) &&
          match n.premise? l with
          | some (.ProtoFact ..) => true
          | _ => false
  | _ => false

/-- **The move is a step of Tamarin's unification of an equation**, which Tamarin makes where it
inserts the equation, with a case for each unifier (`solveTermEqs SplitNow`, `Reduction.hs`),
and which is no goal of its: the identification of the nonces of an equation (`splitAtoms`, and
`splitEq`, its binary counterpart, also for a sort condition on a group term over nonces), of
two atoms of an equation in a group (`splitGroupAtoms`), the decomposition of two irreducible
applications of one symbol (`irreducibleEq`), and the solution of an equation in a group
(`solveFor`).  Tamarin unifies so the two facts of an edge (`insertEdges`), which also ends a
chain (`solveChain`), the substitution of a precomputed source's case (`solveSubstEqs`,
`Sources.hs`), an action with an action of its node (`solveAction`, `Goals.hs`), and a formula's
equation (`insertAtom`).  A split on the variants of a symbol (`variants`, `defVariants`,
`sortVariants`) is not such a step: Tamarin splits the variants of a rule as a goal
(`solveRuleConstraints`, `SplitG`), which it ranks by its size. -/
def unifiesOnInsertion : Reduction Sig → Bool
  | .splitAtoms .. | .splitEq .. | .splitGroupAtoms .. | .irreducibleEq .. | .solveFor .. => true
  | _ => false

/-- **The class of the goal a candidate answers** in Tamarin's decision tree (`solveFirst`),
`0` for a move Tamarin's simplifier or its unification takes (the naming of a sorted group term,
`moveGoalView`, a step of the unification of an equation, `unifiesOnInsertion`, every move
of the unification of a source case with its use, `Candidate.sourceCase`, and the split of a
negated ordering with one case, whose slots the nodes there tell apart, which Tamarin's simplifier
reads as the ordering, `evalFormulaAtoms`); `ku` is the
term of its `KU` goal, if it answers one,
`fresh` tells a fresh value, `oneCase` a symbol whose source has one case, `unique` an action
Tamarin's simplifier solves (`solveUniqueActions`: only one rule has it, and no argument of it is
a union), and `breaker` a loop breaker. -/
def goalClass (V : Views Sig) (fresh : Sig.GTermPattern → Bool) (oneCase : Sig.FunSym → Bool)
    (unique : GActionPattern Sig → Bool) (ku : Option Sig.GTermPattern) (breaker : Bool)
    (c : Candidate Sig) : Nat :=
  match ku with
  | some p =>
      if fresh p then 8
      else match p with
        | .func f args =>
            if oneCase f then 10
            else if Sig.funName f == "sign" then 11
            else match args with
              | [_, .func g _] => if V.exp f && V.product g then 12 else 13
              | _ => 13
        | _ => 13
  | none => match c.view, c.move with
    | .chain, _ => 1
    | .premise "Out" .., _ => 1
    | _, .splitNotBefore .. => if c.rawCases.get ≤ 1 then 0 else 2
    | .disjunction, .decomposeFormula (.or ..) => 2
    | .disjunction, _ => 0
    | .premise f .., _ =>
        if f == "Fr" then 0
        else if f.startsWith "F_" then 3
        else if f == "AuthOut" then 13
        else if breaker then 6 else 4
    | _, .solveAction _ A => if unique A then 0
        else if (actionKey A).1.startsWith "F_" then 3 else 5
    | .kd _, _ => 6
    | .split, r =>
        if unifiesOnInsertion r || c.sourceCase then 0 else if c.rawCases.get ≤ 3 then 9 else 14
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

/-- **A move as the smart ranking reads it**: the candidate; the term of the `KU` goal it
answers, after the leaf's definitions (`kuGoal?`, or `coerceGoal?` for the chase of a `coerce`'s
premise that Tamarin reads as a `KU` goal), if it answers one; whether it solves a loop
breaker (`premiseBreaker`); and whether Tamarin counts its goal as open (`kuOpen`,
`premiseSolved`). -/
structure SmartGoal (Sig : GProtocolSignature) where
  candidate : Candidate Sig
  ku : Option Sig.GTermPattern
  breaker : Bool
  isOpen : Bool

/-- **A model's oracle**: at the leaf `info`, the priority of the goal `g`, as the ranking reads
it, the larger first, or `none` for a goal it does not rank.  Tamarin's ranking `O`
(`OracleSmartRanking`, `Theory/Constraint/Solver/ProofMethod.hs:487`) hands a model's oracle the
lemma's name (`LeafInfo.lemma`) and every open goal, in the order of its smart ranking `s`, and
solves the goals the oracle returns first, in the order it returns them, then the others in the
smart order (`oracleRanking`, `ProofMethod.hs:601-631`).  An oracle that sorts the goals it ranks
into priorities and returns them by priority, the larger first, each priority's goals in the order
it reads them, as the template of Tamarin's manual does, is this function: the goals of one
priority keep the smart order. -/
abbrev GoalOracle (Sig : GProtocolSignature) := LeafInfo Sig → SmartGoal Sig → Option Nat

/-! ### An oracle as lines of goal patterns

A model's oracle is commonly a list of regular expressions over the goals as Tamarin prints them,
each with a priority: a goal gets the priority of the first expression that matches its text, and
the goals are returned by priority.  `GoalPattern` reads the expressions such oracles use as tests
of the goal the search's move answers, and `GoalOracle.ofLines` is the oracle of such a list, as
data, which the search runs compiled. -/

/-- **An ordering of `φ` ends at a last position of `ctx`**: `#t < L` or `¬(#t < L)`, with
`last L` in `ctx`; the induction hypothesis writes Tamarin's `¬last(#t)` and `last(#t)` so
(`Induction.relativize`). -/
def mentionsLast (ctx : Ctx Sig) : NNFFormula Sig → Bool
  | .atom _ (.tLt _ j) => (lastSlots ctx).contains j
  | .and a b | .or a b => mentionsLast ctx a || mentionsLast ctx b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => mentionsLast ctx a
  | _ => false

/-- **`φ` has an action named `name`.** -/
def mentionsAction (name : String) : NNFFormula Sig → Bool
  | .atom _ (.action (.ProtoAction a _) _) => Sig.actionName a == name
  | .and a b | .or a b => mentionsAction name a || mentionsAction name b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => mentionsAction name a
  | _ => false

/-- **What a line of an oracle matches**, as a goal the search's move answers. -/
inductive GoalPattern where
  /-- the split of a disjunction with an ordering on a last position, which Tamarin prints with
  `last(#t)` (`.*last.*`) -/
  | lastOrdering
  /-- the `KU` goal of an application of the symbol `name` (`.*KU. name.*`) -/
  | kuOf (name : String)
  /-- the action goal of the action `name`, or the split of a disjunction with such an action
  (`.*name.*`) -/
  | action (name : String)
  /-- a premise goal of a fact whose name contains `part` (`.*part.*`) -/
  | premiseWith (part : String)

/-- The disjunction the goal's move splits, if it splits one. -/
def SmartGoal.disjunction? (g : SmartGoal Sig) : Option (NNFFormula Sig) :=
  match g.candidate.move with
  | .decomposeFormula φ@(.or _ _) => some φ
  | _ => none

/-- Whether the pattern matches the goal `g` at the leaf `info`. -/
def GoalPattern.test (info : LeafInfo Sig) (g : SmartGoal Sig) : GoalPattern → Bool
  | .lastOrdering => g.disjunction?.any (mentionsLast info.ctx)
  | .kuOf name => match g.ku with
      | some (.func f _) => Sig.funName f == name
      | _ => false
  | .action name => match g.candidate.view with
      | .action a _ => a == name
      | _ => g.disjunction?.any (mentionsAction name)
  | .premiseWith part => match g.candidate.view with
      | .premise f .. => f.contains part
      | _ => false

/-- **The oracle of a list of lines**: for the lemma `lemma`, a goal's priority is that of the
first line whose pattern matches it, none where no line does; for every other lemma, none. -/
@[noinline] def GoalOracle.ofLines (lemma : String) (lines : List (GoalPattern × Nat)) : GoalOracle Sig :=
  fun info g =>
    if info.lemma != lemma then none
    else (lines.find? fun l => l.1.test info g).map (·.2)

end TamarinRanking

open TamarinRanking in
/-- **Tamarin's smart ranking** (`--heuristic=s`, its default): each move keyed by whether its
goal is open to Tamarin, and by the usefulness, the last-ness, the class and the age of the goal
it answers, across the search's tiers.  With an `oracle`, Tamarin's `O`: the open goals the oracle ranks come first, by its priority, after the
moves that are no goal in Tamarin, which its simplifier and its unification take before it ranks
any goal (class `0`), and after them the premises Tamarin's precomputed source would already have
solved (`premiseSourced`); by default there is none, and the keys are the smart ones, where such a
premise keeps the class of a premise. -/
def Heuristic.tamarinSmart (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (oracle : Option (GoalOracle Sig) := none) : Heuristic Sig :=
  let breakers := loopBreakers registry
  let unique := uniqueActions registry
  { name := "Tamarin's smart ranking"
    acrossTiers := true
    readsSources := true
    readsSourceCases := true
    keys := some fun info cs =>
      let V := Views.of registry.theory info.transparent info.unions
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
      -- an application that Tamarin's rule modulo AC names by a message variable: a symbol with
      -- a table of variants, no irreducible application of the leaf denotes it, and more than one
      -- case of its split is left
      let unsplit := variantVar registry.theory (closeUnderDefs defs n (atomMetas rc))
        ((irreducibleApps rc).map res)
      -- an action Tamarin's simplifier solves: only one rule has it, and no argument of it is a
      -- union, which has several unifiers (`solveUniqueActions`)
      let solvedUnique := fun (A : GActionPattern Sig) =>
        unique.contains (actionKey A) && !(actionArgs A).any fun t => match res t with
          | .func f _ => V.union f
          | _ => false
      let oneCase := fun (f : Sig.FunSym) =>
        (info.symbolCases.find? (·.1 == f)).any fun (_, k) => k.get == some 1
      let kuGuards := rc.any fun c => match c with
        | .formula φ => storedGuardsKU φ
        | _ => false
      -- every sending step but the last one (`Constraint.last`), from which Tamarin deduces no
      -- message, with the top-level terms of its outputs and deconstructions, in normal form
      let lasts := lastSlots rc
      let sent := info.ctx.filterMap fun c => match c with
        | .node s nd =>
          if lasts.any (sameSlot rc s ·) then none
          else some (s, nd.conclusions.flatMap fun F => match F with
            | .Out t | .KD t => topParts V (resolveNorm registry.theory defs t)
            | _ => [])
        | _ => none
      -- a step not after `#s` sends the term `p` (after the definitions) or deconstructs it, the
      -- two compared in normal form, as Tamarin's terms are (`extractible`)
      let deducible := fun (p : Sig.GTermPattern) (s : TimeMetaId) =>
        let q := normNodeTerm registry.theory p
        let after := notBefore rc s
        sent.any fun (j, ts) => !after.contains j && ts.contains q
      -- the place of the logging of `KU(p)` at `#s`, as `Search.goalAge` gives a `KU` goal's age
      let loggedAge := fun (p : Sig.GTermPattern) (s : TimeMetaId) =>
        (info.ctx.findIdx? fun c => match c with
          | .observed (.KU u) s' => s' == s && res u == p
          | _ => false).map (info.ctx.length - 1 - ·)
      let cls := slotClasses rc
      let read := cs.map fun (c : Candidate Sig) =>
        -- the `KU` goal the move answers; or, for the chase of the premise of a `coerce` that
        -- deconstruction before construction puts at a `KU` a step before it deduces, that `KU`
        -- goal, which Tamarin keeps open (`coerceGoal?`), with the age of its logging and no step
        -- at its slot
        let goal : Option (Sig.GTermPattern × TimeMetaId × Bool) × Nat :=
          match kuGoal? info.ctx c.move with
          | some (p, s, logged) => (some (res p, s, logged), c.age)
          | none => match coerceGoal? registry info.transparent info.ctx c.move with
            | some (m, s) =>
                let p := res m
                if deducible p s then (some (p, s, false), (loggedAge p s).getD c.age)
                else (none, c.age)
            | none => (none, c.age)
        let ku := goal.1
        let age := goal.2
        let breaker := premiseBreaker breakers info.ctx c.move
        -- a premise Tamarin has solved is no open goal; a `KU` a premise asks for is logged at a
        -- new slot, which has no step
        let opened : Nat :=
          if premiseSolved info.ctx rc cls res c.move then 1
          else match ku with
          | some (p, s, logged) =>
              if kuOpen V msgVar (allLeaves pubLeaf) unsplit (logged && hasRuleAt info.ctx s) p
              then 0 else 1
          | none => 0
        (({ candidate := c, ku := ku.map (·.1), breaker, isOpen := opened == 0 } : SmartGoal Sig),
          ku, opened, age)
      read.map fun (g, ku, opened, age) =>
        let c := g.candidate
        let breaker := g.breaker
        let useful : Nat := if breaker then 1 else match ku with
          | some (p, s, _) =>
              if kuGuards then 0
              else if allLeaves pubLeaf p then 2
              else if deducible p s then 2
              else if allLeaves (!fresh ·) p then 1
              else 0
          | none => 0
        let late := solveLast c.view
        let cl := goalClass V fresh oneCase solvedUnique (ku.map (·.1)) breaker c
        let smart : List Int :=
          [-(useful : Int), -(late : Int), -(cl : Int), -(age : Int),
            -(premisePosition c.view : Int)]
        match oracle with
        | none => [-(opened : Int)] ++ smart
        | some o =>
            -- a move that is no goal in Tamarin, which the smart order puts before every goal,
            -- stays there; after it the open goals the oracle ranks, by its priority.  Where it
            -- ranks none, the order is the smart one: such a move's other keys are all `0`.  A
            -- premise Tamarin's precomputed source would already have solved is no goal in
            -- Tamarin either (`premiseSourced`): it joins them, after them by its class.
            let noGoal : Nat :=
              if (useful == 0 && late == 0 && cl == 0)
                  || premiseSourced breakers info.ctx rc cls c.move then 1
              else 0
            let ranked : Nat :=
              if opened == 0 && noGoal == 0 then ((o info g).map (· + 1)).getD 0 else 0
            [-(opened : Int), (noGoal : Int), (ranked : Int)] ++ smart }

/-- **Tamarin's smart ranking on the model's registry**, for a registry with no heuristic of its
own: Tamarin's default (`defaultHeuristic`, `lib/theory/src/Theory/Constraint/System.hs:518-524`),
which it ranks every lemma by unless a heuristic is given (`selectHeuristic`,
`lib/theory/src/Theory/Proof.hs:758-760`). -/
instance (priority := low) DefaultHeuristic.ofTamarinSmart {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] :
    DefaultHeuristic registry :=
  ⟨.tamarinSmart registry⟩

namespace Search

/-- **The heuristic `h` with the cases of the model's sources**, where it reads them
(`Heuristic.readsSources`), each computed where first read: for every goal of a model's table
that is the `KU` of an application `f(…)` (`tableGoals`, Tamarin's `KU` goals of its precomputed
sources), the cases of the graph source of the criteria's data `D` whose goal it is, the model's
table; where `D` has none and the carrier is a destructor layer over free constructors, the
cases of the entry the unfolding computes for it (`unfoldEntry`), as the frontend computes a
model's table (`source_table`); else none. -/
def Heuristic.withSources (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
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
