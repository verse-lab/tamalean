import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Engine.Proof.Checker.RedundancyChecker
import Tamalean.Engine.Proof.Uniqueness.LinearCollision
import Tamalean.Engine.Search.PlanEncoding
import Tamalean.Engine.Search.MatchModulo

/-!
# Refutation search (Phase A) — the untrusted plan synthesizer

Constructs a `Refutation.Plan` by searching **in the verified checker's own
state space**: the search state is a context `Ctx Sig` with its supply of new names
(`Checker.Supply`), the sole transition function is `Checker.checkReductionFrom` (which
computes every successor context and its supply, including all fresh metavariables and
slots — the solver never invents them), and the sole leaf test is the checker's own leaf
closer `Checker.checkCloserT`.
Acceptance by `checkPlan` is therefore **by construction**: every emitted node
records a transition the checker itself performed.

The solver contributes only *choice*:
* a **move generator** proposing candidate `Reduction`s whose parameters are
  read off the context (observed actions, reachable facts, equations,
  formulas) — `chaseMoves` concatenates the per-family generators in priority
  order, so experimenting with the ranking is reordering those lines;
  `acceptedMoves` puts immediate wins first, then the nonce splits
  (`splitAtoms`, else `splitEq`), then the rest;
* **instantiation of guarded universals**: a new instance of a guarded universal of the
  context (`saturationMove?`) is taken before any other move, as Tamarin's simplifier
  instantiates every guarded universal, the negated goal's and the reuse lemmas' alike, before
  every proof step;
* **eager substitution of definitions**, for a model whose theory is switched over to it
  (`CriteriaData.eagerSubstitution`: those of the equational builtins): a definition `?x = t` of the context is
  substituted as soon as it is there, before any other move (`substitutionMove?`, the checker's
  `substitute`), as Tamarin's simplifier applies the substitution of its equation store
  (`substSystem`), and the path's bookkeeping follows it; a substitution is dropped from the plan
  where the steps below it check without it, spelled as before (`respell`);
* **rewriting what a substitution leaves into its normal form**: after a substitution or the
  solution of an equation in a group, a subterm of the context's patterns that is not normal is
  rewritten into its normal form (`normalizationMove?`, the checker's `normalize`), innermost
  first, as Tamarin keeps every term of a constraint system in normal form; not a term that a
  rule's own pattern builds over a node's instance, which the context stores nowhere, nor a
  product only for the order of its factors;
* **eager collisions of fresh values**: two steps that consume one fresh name are identified as
  soon as both are there, before any other move (`collisionMoves`), with the equations between
  their instances, as Tamarin's simplifier merges them (the constraint rules DG4 and DG3,
  `enforceNodeUniqueness` and `enforceEdgeUniqueness`), and unifies their rule instances
  (`nodeEqMoves`); a fact that is another under the two names a merged step's parameter
  then has, a premise of the younger step say, gets no chase of its own;
* **eager merging, ordering and splitting** over non-redundant traces: two slots logging one `KU`,
  or recording one conclusion `KD`, are merged before any other move (`mergeMoves`), as Tamarin's
  simplifier does (`enforceNodeUniqueness`, N5↑ and N5↓), and the logged `KU` of the younger slot
  is solved by the older one's; a logged `KU` of a message whose `KD` the context has elsewhere is
  ordered after it and solved by a `coerce` (`kdBeforeKuMoves`), as Tamarin's simplifier orders
  them (`exploitUniqueMsgOrder`, N6), and where a step of the context concludes the `KD`, the
  `KU` of that message which the context has in a state, or needs for a received message, is
  logged for it first (`orderLogMoves`); then a logged `KU` of an application of a transparent
  constructor the model's criteria split (`CriteriaData.transparent`), a pair say, is split into
  its components' `KU`, and a logged `KU` of a union (`CriteriaData.unions`) into its elements'
  (`eagerSplitMoves`), as Tamarin's `insertAction` does, and neither it nor a reachable `KU` of
  such a term is ever solved as a goal;
* **restating a fact along an equation** (`rewriteFactMoves`): where the search does not
  substitute a definition (a theory not switched over, or a sorted metavariable defined as an
  application), the context keeps the equation and the facts recorded under its metavariable, so
  a fact in a state is restated under the term the equation defines the metavariable as, and
  the chase works on that term (`KU(?m)` as `KU(exp('g', ~x))`, which the source refinements
  match).  A fact the path has explained, one
  it chased or a premise that an edge of the context ends at (`Memo.explained`), is not
  restated: the copy would be the premise the fact already is, and would be chased again;
* **moves for a leaf that is not yet a trace** (`completionMoves`), tried only where no other
  move is accepted: an equation solved on its substituted sides, an action observed at a step
  that is none of its instance's, a negated ordering left open, and an occurrence of a fact
  that no step supplies, chased once per path;
* a **driver**: one greedy search (Tamarin-style — commit to the first applicable candidate,
  only the checker's case splits branch; nothing is undone), run once: a failure is reported,
  never retried with another configuration.  The tactics run it compiled, in the elaborator,
  emitting a minimal plan (`goGreedyMin`) that the kernel checks; the step tactics ask it for
  one step (`nodeStep`) or for a refutation with open leaves (`outline`).

The search runs over the traces a model's redundancy criteria keep: every tactic but
`certify_all_traces` enters its goal over them, and that one runs the search over every trace.
It takes the data the checker reads from the criteria (`Checker.CriteriaData`, empty over every
trace), and uses of it the heads to split eagerly, the merges the evidence enables, and the
forbidden patterns' checks: `goGreedyMin` closes a leaf one of them matches (`patternCloses`), as
Tamarin's solver rejects a constraint system with a forbidden `KD` (`hasForbiddenKD`), and checks
its plans as `checkPlanR` does (`planChecksR`).  With the empty data a plan neither splits nor
merges and closes no leaf by a pattern, so it is one `checkPlan` accepts.  The step tactics' search (`nodeStep`,
`outline`) closes leaves by the checker's closer only.

**Nodes.**  The search reads a context through its expansion (`readCtx`, `Ctx.expand`), so a
step that a node records is read as a step recorded loosely: its rule, its actions, its premises
and its conclusions.  Its judgments read the expansion too: the leaf closers, the pruning of the
cases (`prunedCases`), and the plan checks of the minimization (`planChecks`, `planChecksR`).
The contexts it moves between, and the cases the checker computes, are the contexts as they are.

Being untrusted, nothing here carries a soundness obligation: a plan emitted here becomes one with
an explicit leaf for every case (`LeafHints`), which the kernel checks (`checkLeafPlan_sound`),
and whose leaves are closed in Lean's context.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Reading a context

A context records a step as a node (`Constraint.node`: a rule and an instance of it).  Every
move generator, every judgment of the search (its closers, its pruning, its plan checks), the
solved check, the trace's construction and the graph read a context through its expansion
(`Ctx.expand`), in which a node is its loose record (`Node.record`): its rule, its premises and
its conclusions.  What the checker computes from a context, its cases, is computed from the
context as it is, and so are the search's states and its paths.  Its progress test reads both: a
node is new when the context lacks it, any other constraint when the expansion does
(`progresses`).

**New names.**  The plan checker carries a supply of new slots and metavariables down a plan,
from the ceilings of the plan's root (`Checker.Supply`, `checkLeafPlanFrom`), and so does the
search down a path: every function that asks the checker for the cases of a reduction, or that
names something above the names of its context, is given the supply `next` of the context, and a
case comes with its own.  Nothing here scans a context for the next free name but where a search
starts: `synthPlanE`, and a step tactic's question about one context.  The functions a test calls
on one context (`acceptedMoves`, `saturationMove?`, `chaseMoves`, `producerMoves`, `Memo.update`,
`groupSolveMove?`, `substitutionMove?`) take the supply last, with the context's ceilings as its
default; the search passes it. -/

/-- **The context as the search reads it**: its expansion (`Ctx.expand`), every node replaced by
its loose record, so that a scan sees the rule, the side conditions, the actions, the premises
and the conclusions of a node; the checker reads it so too.  A context without a node is its own
expansion, returned as it is (`Ctx.expand` tests first): the search reads a context dozens of
times at each of its nodes. -/
@[inline] def readCtx (ctx : Ctx Sig) : Ctx Sig := ctx.expand

/-- **A sort condition no term meets**, after the context's definitions: a term the context
sorts both fresh and public, or a closed term it sorts fresh (public) whose normal form is a
public (fresh) name.  No term is both (`Leaf.isFresh_isConst`), and Tamarin's unification, which
is sorted, has neither case; here the rule `pub`, whose parameter is public, can face a
metavariable the context sorts fresh, as the producer of the attacker's `KU` of a fresh name, a
chain can end at a constant of a message where the goal is a fresh name, with the equation
between the two, and an equation can define a fresh-sorted metavariable as a public constant, as
the base `'g'` that the variants of an exponentiation leave of `('g'^~a)^?y` when the exponents
cancel.  No reflected closer reads it: Lean's automation closes such a leaf. -/
def sortConflict (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := ctx.filterMap fun c => match c with
    | .termCondition (.isFresh p) => some (resolveN defs n p)
    | _ => none
  (!fresh.isEmpty && ctx.any fun c => match c with
    | .termCondition (.isConst p) => fresh.contains (resolveN defs n p)
    | _ => false)
  || ctx.any fun c => match c with
    | .termCondition cond =>
        let q := resolveN defs n (condPattern cond)
        q.metas.isEmpty &&
          match cond, registry.theory.normTerm (q.eval fun _ => .const "") with
          | .isFresh _, .const _ | .isConst _, .fresh _ => true
          | _, _ => false
    | _ => false

/-! ### Group terms against atoms

A carrier that records a group (`GTheory.groups`) normalizes a product, an inverse or the unit to
a term of the same degree (`SymbolGroup.DegreeLaw`): its atoms of a kind counted with their signs,
modulo `2` where every element is its own inverse.  Identifying atoms of one kind changes no
degree, so where every atom of a group term is known to be one of the kind or one not of it in
every instance, its degree is one number, which a term of another degree never equals.  Of all
atoms, `(~a·~b)·(~c·~d)⁻¹`, of degree `0`, is no fresh name, no hash and no exponentiation, which
are atoms, and `~x ⊕ h(m)` is no fresh name; of the hashes, `~a·~b·~c⁻¹` has degree `0`, so it
is no hash.  No reflected closer reads it: the theory's lemma set for Lean's context states the
degrees, and Lean's automation closes such a leaf.  A group term with an atom that may be
anything, an unsorted metavariable say, is left to the moves: `?x·~a = h(m)` has a solution. -/

/-- The pattern is an application of a symbol of the group `G`, with the arity the degree reads
(`SymbolGroup.degree`). -/
def groupShaped (G : SymbolGroup Sig.toGTermSignature) : Sig.GTermPattern → Bool
  | .func f [_, _] => f == G.op
  | .func f [_] => G.inv == some f
  | .func f [] => f == G.unit
  | _ => false

/-- **The degree of a pattern in the group `G`**, of the atoms with the head `k` (of all atoms:
`none`), the same in every instance: `atom p` says that every instance of `p`, a leaf of the
pattern below the group's symbols, is an atom, with the head of `p` if it is an application.
`none` where a leaf is not known to be one. -/
def patDegree (G : SymbolGroup Sig.toGTermSignature) (atom : Sig.GTermPattern → Bool)
    (k : Option Sig.FunSym) : Sig.GTermPattern → Option Int
  | .func f [a, b] =>
      if f = G.op then do return (← patDegree G atom k a) + (← patDegree G atom k b)
      else leaf (.func f [a, b])
  | .func f [a] => if G.inv = some f then (patDegree G atom k a).map (- ·) else leaf (.func f [a])
  | .func f [] => if f = G.unit then some 0 else leaf (.func f [])
  | p => leaf p
where
  leaf (p : Sig.GTermPattern) : Option Int :=
    if !atom p then none else
    match k, p with
    | none, _ => some 1
    | some g, .func f _ => some (if f = g then 1 else 0)
    | some _, _ => some 0

/-- The leaves of a pattern below the symbols of the group `G`. -/
def patAtoms (G : SymbolGroup Sig.toGTermSignature) : Sig.GTermPattern → List Sig.GTermPattern
  | .func f [a, b] => if f = G.op then patAtoms G a ++ patAtoms G b else [.func f [a, b]]
  | .func f [a] => if G.inv = some f then patAtoms G a else [.func f [a]]
  | .func f [] => if f = G.unit then [] else [.func f []]
  | p => [p]

/-- **An equation or a sort condition no instance of a group term meets**, after the context's
definitions, in a group the carrier records: two sides of different degrees, or a term sorted as
a name whose degree is not a name's (`1` of all atoms, `0` at every head), of all atoms or of
those with the head of an atom of the two.  An atom here is a sorted metavariable, a name, an
application of a symbol the carrier normalizes argument-wise, or one the context says
irreducible, of a symbol outside the group. -/
def groupConflict (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let T := registry.theory
  if T.groups.isEmpty then false else
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  let res := resolveN defs n
  let sorted := closeUnderDefs defs n (atomMetas ctx)
  let rirrs := (irreducibles ctx).map res
  let eqs := (ctxEqPairs T ctx).map fun (l, r) => (res l, res r)
  let conds := (sortConds ctx).map (res ∘ condPattern)
  T.groups.any fun G =>
    let inGroup := fun f => f == G.op || G.inv == some f || f == G.unit
    let app : Sig.GTermPattern → Bool := fun p => match p with
      | .func f _ => !inGroup f && (T.argwise f || rirrs.contains p)
      | _ => false
    let atom : Sig.GTermPattern → Bool := fun p => match p with
      | .metaVar m => sorted.contains m
      | .concrete t => match T.normTerm t with
          | .fresh _ | .const _ => true
          | _ => false
      | p => app p
    let differ := fun (a b : Int) => (a - b) % G.modulus != 0
    let kinds := fun (ps : List Sig.GTermPattern) => none :: (ps.flatMap (patAtoms G)).filterMap
      fun a => match a with
        | .func f _ => if app a then some (some f) else none
        | _ => none
    (eqs.any fun (l, r) => (kinds [l, r]).eraseDups.any fun k =>
        match patDegree G atom k l, patDegree G atom k r with
        | some a, some b => differ a b
        | _, _ => false)
      || conds.any fun p => (kinds [p]).eraseDups.any fun k =>
        match patDegree G atom k p with
        | some a => differ a (if k.isNone then 1 else 0)
        | none => false

/-- The search's leaf test: the checker's own leaf closer, a sort condition no term meets
(`sortConflict`), and a group term no term it is equated with or sorted as meets
(`groupConflict`), which Lean's automation closes on the realized leaf, all three on the
context's expansion (`readCtx`); and a step that takes one fresh name at two of its premises
(`freshTwiceClash`), a reflected closer, on the context itself, whose nodes it reads.  A caller
gives it the context, not its expansion, which has no nodes. -/
@[inline] def leafCloses (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let whole := ctx
  let ctx := readCtx ctx
  Checker.checkCloserF registry.theory.freshSafe ctx .contra
      registry.theory.constructorStructural
    || Checker.clashEquation registry ctx
    || Checker.openContra registry ctx
    || Checker.sortedClash registry ctx
    || Checker.atomDistinctClash registry ctx
    || Checker.timeGuardClash registry ctx
    || Checker.orderClash ctx
    || Checker.cyclicOrder ctx
    || Checker.slotEqClash ctx
    || Checker.adjacentClash ctx
    || Checker.occursClash registry ctx
    || Checker.irreducibleClash registry ctx
    || sortConflict registry ctx
    || groupConflict registry ctx
    || Checker.freshTwiceClash registry whole

/-- **A forbidden pattern of the criteria matches the leaf**: no trace they keep realizes it
(`ForbiddenPattern`), so the checker over those traces closes it (`checkCloserR`).  Over every
trace (empty data) there is no pattern.  A pattern is given the context itself: it reads the
expansion (`Ctx.expand`), or the nodes, which say what stands at each position of a rule. -/
@[inline] def patternCloses (D : CriteriaData Sig) (ctx : Ctx Sig) : Bool :=
  D.patterns.any fun p => p ctx

/-- **The syntactic closer closes the case**: the search prunes it, as `checkReductionPruned`
prunes it, giving a plan no sub-plan for it.  It reads the case's expansion (`readCtx`). -/
def prunedCase (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  checkCloserF registry.theory.freshSafe (readCtx ctx) .contra registry.theory.constructorStructural

/-- **The cases of `r` at `ctx` the search takes**, from the supply `next` of `ctx`: those
`checkReductionFrom` gives, each with its supply, without those the syntactic closer closes
(`prunedCase`): `checkReductionPrunedFrom`, with the closer read on the cases' expansions. -/
def prunedCases (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (next : Supply) (ctx : Ctx Sig)
    (r : Reduction Sig) : Option (List (Supply × Ctx Sig)) :=
  (checkReductionFrom registry refs next ctx r).map (·.filter (!prunedCase registry ·.2))

/-- `prunedCases` over the traces the criteria keep, with their data `D`: `checkReductionFromR`'s
cases (`checkReductionPrunedFromR`, with the closer read on the cases' expansions). -/
def prunedCasesR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Supply × Ctx Sig)) :=
  (checkReductionFromR registry refs D next ctx r).map (·.filter (!prunedCase registry ·.2))

mutual
/-- **The search's judgment of a plan** at `ctx`, whose supply is `next`: `checkPlanFrom`, with
the search's pruning (`prunedCases`) and its leaf test (`leafCloses`), which read the contexts'
expansions.  The supply goes down the plan as the plan checker carries it. -/
def planChecks (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (next : Supply) (ctx : Ctx Sig) :
    Plan Sig → Bool
  | .close _ => leafCloses registry ctx
  | .reduce r cases =>
      match prunedCases registry refs next ctx r with
      | none => false
      | some ctxs => ctxs.length == cases.length && planChecksList registry refs ctxs cases
/-- Companion of `planChecks`: each case from its supply. -/
def planChecksList (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) :
    List (Supply × Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: ctxs, plan :: plans =>
      planChecks registry refs c.1 c.2 plan && planChecksList registry refs ctxs plans
end

mutual
/-- `planChecks` over the traces the criteria keep, with their data `D` (`checkPlanFromR`): the
search's pruning `prunedCasesR`, and a leaf closed by the leaf test or a forbidden pattern
(`patternCloses`). -/
def planChecksR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Plan Sig → Bool
  | .close _ => leafCloses registry ctx || patternCloses D ctx
  | .reduce r cases =>
      match prunedCasesR registry refs D next ctx r with
      | none => false
      | some ctxs => ctxs.length == cases.length && planChecksListR registry refs D ctxs cases
/-- Companion of `planChecksR`: each case from its supply. -/
def planChecksListR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) :
    List (Supply × Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: ctxs, plan :: plans =>
      planChecksR registry refs D c.1 c.2 plan && planChecksListR registry refs D ctxs plans
end

/-- **The criteria forbid deconstructing `t`**: a forbidden pattern of theirs closes the context
that only places `KD t` in a state, so no trace they keep has a step that concludes `KD t` (the
fresh-names criterion's `kdFresh`, for a ground `t` without fresh names).  Over every trace
nothing is forbidden. -/
def kdForbidden (D : CriteriaData Sig) (t : Sig.GTermPattern) : Bool :=
  patternCloses D [.factInState (.KD t) ⟨0⟩]

/-! ## Context scans (read-only views of the constraint store)

A scan reads the context it is given.  The generators and the judgments below give it the
context's expansion (`readCtx`). -/

/-- Observed actions `A @ slot`, in context order (newest first). -/
def observedList (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A s)) => some (A, s)
    | _ => none

/-- Reachable facts `factInState F slot`, in context order. -/
def factInStateList (ctx : Ctx Sig) : List (GFactPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .factInState F s => some (F, s)
    | _ => none

/-- Positive term equations `a = b`, in context order. -/
def eqTermList (ctx : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.mEq a b)) => some (a, b)
    | _ => none

/-- Formula constraints, in context order. -/
def formulaList (ctx : Ctx Sig) : List (NNFFormula Sig) :=
  ctx.filterMap fun c => match c with
    | .formula phi => some phi
    | _ => none

/-- Fresh-premise views `frPremise n slot`, in context order. -/
def frPremiseList (ctx : Ctx Sig) : List (Sig.GTermPattern × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .frPremise n s => some (n, s)
    | _ => none

/-- Is some rule identity recorded at `slot`? -/
def hasRuleAt (ctx : Ctx Sig) (slot : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .ruleAt _ s => s = slot
    | _ => false

/-- Keep only the first occurrence per key (the checker's scans always take
the frontmost match). -/
def dedupFirstAux [BEq α] (seen : List α) : List (α × β) → List (α × β)
  | [] => []
  | (a, b) :: rest =>
      if seen.contains a then dedupFirstAux seen rest
      else (a, b) :: dedupFirstAux (a :: seen) rest

def dedupFirst [BEq α] (l : List (α × β)) : List (α × β) :=
  dedupFirstAux [] l

/-! ## Per-path memos

Three move families produce always-fresh output (new slots / freshened
metas), so the generic progress guard cannot stop their repetition; they are
gated by memos instead. -/

/-- A fact's **skeleton**: every metavariable collapsed to one canonical hole,
so structurally-identical facts over different fresh metas (the attacker
regress `KU(?7), KU(?14), KU(?18), …`) share a key.  Concrete subterms are
kept, so different protocol facts stay distinct. -/
def factSkeleton (F : GFactPattern Sig) : GFactPattern Sig :=
  F.subst (fun _ => .metaVar ⟨0⟩)

structure Memo (Sig : GProtocolSignature) where
  /-- Exact `producer` facts already chased on this path.  Never chase the
  identical fact twice — a pure-waste repeat. -/
  chased : List (GFactPattern Sig) := []
  /-- Formulas already decomposed / opened. -/
  opened : List (NNFFormula Sig) := []
  /-- Formulas that instances added, and the parts opening them added: their disjunctions are
  split by `deferSplit`'s rule. -/
  residuals : List (NNFFormula Sig) := []
  /-- Instances already taken on this path. -/
  applied : List (NNFFormula Sig × Bindings Sig × List (TimeMetaId × TimeMetaId)) := []
  /-- `KU t` facts at `#s` already logged on this path. -/
  kuLogged : List (Sig.GTermPattern × TimeMetaId) := []
  /-- `In t` facts at `#s` whose sending step was already added. -/
  inLogged : List (Sig.GTermPattern × TimeMetaId) := []
  /-- Constraints that instances added, and the steps on them added: moves on these rank after
  the goal's own. -/
  derived : List (Constraint Sig) := []
  /-- Saturation steps taken on this path; the first `freeSaturation` cost no fuel. -/
  saturationSteps : Nat := 0
  /-- Slots at which `inLog` added a sending step. -/
  inLogSlots : List TimeMetaId := []
  /-- Slots opened from existentials of instances. -/
  derivedSlots : List TimeMetaId := []
  /-- Instances taken whose matched slots were all such slots. -/
  chainCount : Nat := 0
  /-- Chases of last-resort schemas taken on this path (`lastResortBound`). -/
  lastResortChases : Nat := 0
  /-- Chases of `KU` facts no source abstracts, by the rules, taken on this path
  (`rawChaseBound`). -/
  rawChases : Nat := 0
  /-- The occurrences `F` at `#s` whose producer this path chased: by `producer F`, at the
  frontmost occurrence of `F`, by `producerAt F s`, or by `solvePremise` at a position of the
  node at `#s`.  An occurrence is chased once per path, but an open premise position is solved
  whatever this records (`producerAtMoves`). -/
  chasedAt : List (GFactPattern Sig × TimeMetaId) := []
  /-- The equations `l = r` whose side `l` this path split on its variants
  (`variantEquationMoves`): one split per side and path. -/
  variantSplit : List (Sig.GTermPattern × Sig.GTermPattern) := []
  /-- Substitutions of definitions taken on this path.  One costs no fuel while the path has
  taken fewer than its context has metavariables (`Memo.freeStep`). -/
  substitutions : Nat := 0
  /-- The last step on this path rewrote the context: a substitution, the solution of an
  equation in a group, or a rewriting of a term into its normal form.  The terms of the context
  are looked at for one to rewrite only then (`normalizationMove?`). -/
  rewritten : Bool := false
  /-- Rewritings of a term into its normal form taken on this path.  One costs no fuel while
  the path has taken fewer than its context has constraints (`Memo.freeStep`). -/
  normalizations : Nat := 0
  /-- Steps that cost no fuel taken on this path since the last that cost some: one costs none
  only while they are fewer than `freeRunBound` (`Memo.freeStep`, `Memo.step`). -/
  freeRun : Nat := 0

/-- The times one fact-**skeleton** (metavariables erased) is chased on a path before the
search defers its further chases.  The corpus never chases a skeleton more than twice per path
(e.g. `psk` for the accepted registration and the honest-replay
registration); beyond that is, as a rule, the attacker fresh-meta regress, which Tamarin's
precomputed sources cut implicitly.  The search does not withhold a chase past the bound: it
takes the chase only where it accepts no other move (`PremiseGate.deferred`, the tier of
`deferredMoves`).  The chase costs fuel, so a path that keeps chasing ends when its fuel does. -/
def chaseBound : Nat := 2

/-- The bound for protocol state facts under a carrier whose constructors are not
structural (DH, xor).  Their producers are protocol rules, whose lineages end at
registration and `Fr`, so they do not regress; injective agreement over DH needs three
sessions of one role on a path (measured; a fourth only made the search chase more).  Under
constructor-structural carriers (free, or destructor equations only, such as MinimalPSK)
the corpus never needs more than `chaseBound`, and a higher bound only makes the search
chase more.  The search does not withhold a chase past this bound: it takes the chase in its last
tier (`backstopMoves`), which it consults only where no other tier offers a move.  The chase costs
fuel. -/
def protoChaseBound : Nat := 3

/-- Whether the search chases a reachable fact (`producer`), and if not, why.  The move
generators filter by it (`premiseGate`, `lastResortGate`), and the goal table
(`SearchGoals.openGoals`) reports it, so the two cannot disagree. -/
inductive PremiseGate where
  /-- It is chased. -/
  | chase
  /-- The identical fact was chased on this path already. -/
  | chased
  /-- The search chases the fact only where it accepts no other move.  This happens in two cases:
  * the path has chased facts of the fact's shape `chaseBound` times, or, for a fact whose schema
    is a last resort, it has chased `lastResortBound` facts through such schemas: the tier of
    `deferredMoves` takes the chase;
  * the fact is a protocol state fact under a carrier whose constructors are not structural, and
    the path has chased facts of its shape `protoChaseBound` times: the last tier
    (`backstopMoves`) takes the chase. -/
  | deferred
  /-- An attacker fact no source refinement abstracts in this context. -/
  | noSource
  /-- Its schema asks to be chased last (`lastResortMoves`). -/
  | lastResort
  /-- A `KU` of a constructor application whose arguments are all message variables nothing
  constrains, which `lastResortMoves` does not chase. -/
  | trivial
  /-- A `KU` of an application of a transparent constructor, or of a union, the criteria split:
  its components' `KU` are logged instead (`eagerSplitMoves`), as Tamarin never solves it
  (`openGoals`). -/
  | split
  deriving Inhabited

/-- Whether the search may still chase `F`, given the facts the path has chased so far: `.chase`,
`.chased`, or, past `chaseBound`, `.deferred`.  With `wide`, the gate bounds protocol state facts
by `protoChaseBound` instead, and it defers them past that bound too.  The two flags lift the
bounds in the later tiers:
* with `bounded := false` (the gate of the tier of the deferred chases, `deferredMoves`),
  `chaseBound` does not apply;
* with `backstops := false` as well (the gate of the search's last tier, `backstopMoves`),
  `protoChaseBound` does not apply either. -/
def Memo.chaseGate (memo : Memo Sig) (F : GFactPattern Sig) (wide : Bool := false)
    (bounded : Bool := true) (backstops : Bool := true) : PremiseGate :=
  let proto := match F with
    | .ProtoFact _ _ => wide
    | _ => false
  if memo.chased.contains F then .chased
  else
    let count := memo.chased.countP (fun G => factSkeleton G == factSkeleton F)
    if proto then (if !backstops || count < protoChaseBound then .chase else .deferred)
    else if !bounded || count < chaseBound then .chase else .deferred

/-- The formulas a branch `c` of a step at `ctx` added. -/
def newFormulas (ctx c : Ctx Sig) : List (NNFFormula Sig) :=
  (c.take (c.length - ctx.length)).filterMap fun k => match k with
    | .formula ψ => some ψ
    | _ => none

/-- Record the opening of `phi` by `r`, at `ctx` whose supply is `next`; the parts of an
instance's residual stay residuals, and a slot opened from one, the supply's next, is recorded. -/
def Memo.opening (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig)
    (phi : NNFFormula Sig) (r : Reduction Sig) (opensSlot : Bool) : Memo Sig :=
  let memo := { memo with opened := phi :: memo.opened }
  if memo.residuals.contains phi then
    let kids := match checkReductionFrom registry [] next ctx r with
      | some cs => caseCtxs cs
      | none => []
    { memo with
      residuals := kids.flatMap (newFormulas ctx) ++ memo.residuals
      derivedSlots :=
        if opensSlot then ⟨next.slot⟩ :: memo.derivedSlots else memo.derivedSlots }
  else memo

/-- An instance matched at `ρ` is a link of a chain of instances: every matched slot was opened
from, or carries an action added by, an earlier instance. -/
def Memo.chainLink (memo : Memo Sig) (ρ : List (TimeMetaId × TimeMetaId)) : Bool :=
  !ρ.isEmpty && ρ.all fun b =>
    memo.derivedSlots.contains b.2 || memo.derived.any fun c => match c with
      | .formula (.atom true (.action _ s)) => s == b.2
      | _ => false

/-- **The memo under a substitution**: what the path's bookkeeping says, said of the context
with `?x` replaced by `t` (`Reduction.substitute`).  Every pattern it records is replaced as the
checker replaces it in the context (`Constraint.substitute`, `substFormula`): a fact this path
has chased, an occurrence it has chased, a `KU` it has logged, a formula it has opened, an
instance it has taken (its formula and what its binders are bound to), what instances added.  So
what the path has explained stays explained under the new spelling, and gets no second chase.
Tamarin substitutes its goals with the rest of the constraint system, and a goal keeps its status
(`substGoals`, `Theory/Constraint/Solver/Reduction.hs`). -/
def Memo.substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) (memo : Memo Sig) :
    Memo Sig :=
  let θ := substAt x t
  let fml := substFormula x t
  let term := fun (p : Sig.GTermPattern × TimeMetaId) => (p.1.subst θ, p.2)
  { memo with
    substitutions := memo.substitutions + 1
    chased := memo.chased.map (·.subst θ)
    opened := memo.opened.map fml
    residuals := memo.residuals.map fml
    applied := memo.applied.map fun (φ, σ, ρ) => (fml φ, σ.map fun (m, p) => (m, p.subst θ), ρ)
    kuLogged := memo.kuLogged.map term
    inLogged := memo.inLogged.map term
    derived := memo.derived.map (Constraint.substitute T x t)
    chasedAt := memo.chasedAt.map fun (F, s) => (F.subst θ, s)
    -- an equation split on its variants is replaced as the context's is: the defining equation
    -- stays
    variantSplit := memo.variantSplit.map fun (l, r) =>
      if definesAt x t (.atom true (.mEq l r)) then (l, r) else (l.subst θ, r.subst θ) }

/-- **The memo under a rewriting**: what the path's bookkeeping says, said of the context with
every occurrence of `p` replaced by `q` (`Reduction.normalize`).  Every pattern it records is
replaced as the checker replaces it in the context (`Constraint.replaceP`), so what the path has
explained stays explained under the new spelling, as under a substitution
(`Memo.substitute`). -/
def Memo.replaceP (p q : Sig.GTermPattern) (memo : Memo Sig) : Memo Sig :=
  let rp := fun (t : Sig.GTermPattern) => t.replaceP p q
  let fml := replaceFormula p q
  let term := fun (e : Sig.GTermPattern × TimeMetaId) => (rp e.1, e.2)
  { memo with
    normalizations := memo.normalizations + 1
    chased := memo.chased.map (·.replaceP p q)
    opened := memo.opened.map fml
    residuals := memo.residuals.map fml
    applied := memo.applied.map fun (φ, σ, ρ) => (fml φ, σ.map fun (m, t) => (m, rp t), ρ)
    kuLogged := memo.kuLogged.map term
    inLogged := memo.inLogged.map term
    derived := memo.derived.map (Constraint.replaceP p q)
    chasedAt := memo.chasedAt.map fun (F, s) => (F.replaceP p q, s)
    variantSplit := memo.variantSplit.map fun (l, r) => (rp l, rp r) }

def Memo.updateBase (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (memo : Memo Sig) : Reduction Sig → Memo Sig
  | .producer F =>
      { memo with
        chased := F :: memo.chased
        chasedAt := match consumedSlot? F (readCtx ctx) with
          | some s => (F, s) :: memo.chasedAt
          | none => memo.chasedAt }
  | .producerAt F s =>
      { memo with chased := F :: memo.chased, chasedAt := (F, s) :: memo.chasedAt }
  | .solvePremise t l =>
      match ((nodesAt ctx t).head?).bind (·.premise? l) with
      | some F => { memo with chased := F :: memo.chased, chasedAt := (F, t) :: memo.chasedAt }
      | none => memo
  | .decomposeFormula phi => memo.opening registry next ctx phi (.decomposeFormula phi) false
  | .openExistsAction phi => memo.opening registry next ctx phi (.openExistsAction phi) true
  | .openExistsFormula phi => memo.opening registry next ctx phi (.openExistsFormula phi) true
  | .openExistsMsg phi => memo.opening registry next ctx phi (.openExistsMsg phi) false
  | .instantiate φ σ ρ =>
      let derived := memo.chainLink ρ
      let added := match checkInstantiateReduction registry next ctx φ σ ρ with
        | some [c] => newFormulas ctx c.2
        | _ => []
      { memo with
        applied := (φ, σ, ρ) :: memo.applied
        residuals := added ++ memo.residuals
        chainCount := if derived then memo.chainCount + 1 else memo.chainCount }
  | .kuLog t s => { memo with kuLogged := (t, s) :: memo.kuLogged }
  | .inLog t s =>
      { memo with
        inLogged := (t, s) :: memo.inLogged
        inLogSlots := ⟨next.slot⟩ :: memo.inLogSlots }
  | .variants l r => { memo with variantSplit := (l, r) :: memo.variantSplit }
  | .substitute x t => memo.substitute registry.theory x t
  | .normalize p q => memo.replaceP p q
  | _ => memo

/-- **The facts the path has explained**: those it chased (`Memo.chased`), and the premises of
the context's nodes that an edge of the context ends at.  The search does not restate such a
fact along an equation (`rewriteFactMoves`). -/
def Memo.explained (memo : Memo Sig) (ctx : Ctx Sig) : List (GFactPattern Sig) :=
  memo.chased ++ ctx.filterMap fun c => match c with
    | .edge _ _ t l => ((nodesAt ctx t).head?).bind (·.premise? l)
    | _ => none

/-- Is an observation of `A` one that an instance led to? -/
def Memo.derivedObs (memo : Memo Sig) (A : GActionPattern Sig) : Bool :=
  memo.derived.any fun c => match c with
    | .formula (.atom true (.action A' _)) => A' == A
    | _ => false

/-- Is a reachable `F` one that an instance led to? -/
def Memo.derivedFact (memo : Memo Sig) (F : GFactPattern Sig) : Bool :=
  memo.derived.any fun c => match c with
    | .factInState F' _ => F' == F
    | _ => false

/-- The move, at the context `ctx`, works on what an instance led to. -/
def Memo.derivedTarget (memo : Memo Sig) (ctx : Ctx Sig) : Reduction Sig → Bool
  | .solveAction _ A =>
      memo.derivedObs A
  | .producer F | .producerAt F _ | .rewriteFact F _ _ => memo.derivedFact F
  | .solvePremise t l =>
      match ((nodesAt ctx t).head?).bind (·.premise? l) with
      | some F => memo.derivedFact F
      | none => false
  | .kuFact t _ => memo.derivedObs (.KU t)
  | _ => false

/-- Does the schema that resolves `F` (the first whose pattern matches, as in
`GRuleRegistry.resolveSources`) ask to be chased last (`SourceRefinement.lastResort`)? -/
def chasedLast {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) : Bool :=
  match refs.find? (fun r => (matchFactPat r.pattern F []).isSome) with
  | some r => r.lastResort
  | none => false

/-- Record the move `r` taken at `ctx`, whose supply is `next`: the per-path bookkeeping, and,
when `r` is an instance (or the `kuLog`/`inLog` one needs, or the opening of its residual) or
works on what one led to, what it adds counts as derived from instances too. -/
def Memo.update (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) (next : Supply := Supply.ofCtx ctx) :
    Memo Sig :=
  let memo' := memo.updateBase registry next ctx r
  let memo' := match r with
    | .instantiate _ _ _ | .kuLog _ _ | .inLog _ _ | .decomposeTermEq _ _
    | .rewriteObserved _ _ _ =>
        { memo' with saturationSteps := memo'.saturationSteps + 1 }
    | .producer F | .producerAt F _ =>
        let memo' := if chasedLast refs F && (match r with | .producer _ => true | _ => false)
          then { memo' with lastResortChases := memo'.lastResortChases + 1 } else memo'
        -- a `KU` no refinement engages for, chased by the rules (`rawAttackerMoves`)
        match F with
        | .KU _ =>
            let refined := match (registry.resolveSources refs F).refined with
              | some rs => (rs.alternatives next (readCtx ctx)).isSome
              | none => false
            if refined then memo' else { memo' with rawChases := memo'.rawChases + 1 }
        | _ => memo'
    | _ => memo'
  let instanceStep := match r with
    | .instantiate _ _ _ | .kuLog _ _ | .inLog _ _ => true
    | .decomposeFormula φ | .openExistsAction φ | .openExistsFormula φ | .openExistsMsg φ =>
        memo.residuals.contains φ
    | _ => false
  -- a step that rewrote the context may have left a term to rewrite into its normal form
  let memo' := { memo' with rewritten := match r with
    | .substitute _ _ | .solveFor _ _ _ _ | .normalize _ _ => true
    | _ => false }
  if instanceStep || memo.derivedTarget ctx r then
    let kids := caseCtxs ((checkReductionFrom registry refs next ctx r).getD [])
    -- what the step added, as the search reads it: a node added is its loose record
    { memo' with
      derived := readCtx (kids.flatMap (fun c => c.take (c.length - ctx.length)))
        ++ memo'.derived }
  else memo'

/-! ## Terms after the context's definitions

The checker keeps the equations of a context and does not substitute them, so a context can
record one message under several patterns: `KU(?x)` logged at one slot and `KU(h(?y))` at
another, with `?x = h(?y)` among its equations.  Tamarin substitutes the equations it has solved
before its simplifier merges, orders or splits (`substSystem`,
`Theory/Constraint/Solver/Simplify.hs`), so it compares terms after them.  The eager moves below
do the same: they compare the terms of the context's `KU` and `KD` after its definitions are
substituted (`ctxDefs`, `resolveN`), and the checker's reductions accept what they then propose
(`RedundancyChecker.lean`, "Reading a context after its definitions").  The definitions are read
once per node, for all of them (`Resolved`, `eagerMoves`). -/

/-- **A context's logged `KU` after its definitions**: the substitution of the definitions, and
the logged `KU`, newest first, each with the term its pattern resolves to, the pattern as
recorded, and its slot. -/
structure Resolved (Sig : GProtocolSignature) where
  res : Sig.GTermPattern → Sig.GTermPattern
  logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)

/-- The logged `KU` of `ctx` after its definitions. -/
def Resolved.of (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Resolved Sig :=
  let ctx := readCtx ctx
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  ⟨res, (observedList ctx).filterMap fun (A, s) => match A with
    | .KU t => some (res t, t, s)
    | _ => none⟩

/-- The reachable `KU` at `#s` of a pattern that resolves to `r` is logged: among the logged
`KU` of the context, `logged` (`Resolved.logged`), one resolves to `r` at a slot before `#s`. -/
def kuLoggedBefore (ctx : Ctx Sig)
    (logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)) (r : Sig.GTermPattern)
    (s : TimeMetaId) : Bool :=
  logged.any fun (r', _, p) => r' == r && ctx.contains (Constraint.ltIdx p s)

/-! ## Eager splitting of transparent constructor applications, and of unions

Over non-redundant traces, a model's criteria may name transparent constructors whose logged
`KU` the checker splits into the components' `KU` (`Reduction.kuImplicit`), a pair's say, and
union symbols whose logged `KU` it splits into the elements' (the same reduction, at a union:
`checkKuUnionReduction`).  As Tamarin's `insertAction` (`Theory/Constraint/Solver/Reduction.hs`)
does, the search splits such a `KU` as soon as it appears, before any other move, and a
reachable `KU` of such a term is logged first (`kuLog`), so that it is split too.  Neither is
ever solved as a goal: Tamarin's `openGoals` (`Goals.hs`) never offers the `KU` of a pair or of
a union ("handled by `insertAction`").

A `KU` is of such a term when its pattern is one after the context's definitions: `KU(?x)` with
`?x = <a, b>` among the equations is split into `KU(a)` and `KU(b)`, as Tamarin's `KU(<a, b>)`
after its substitution, and `KU(?x)` with `?x = a ++ b` into the `KU` of the elements among `a`
and `b`.

**A union is split on its elements, and again when it has more.**  The checker adds the `KU` of
the parts of a union pattern that denote an element under every valuation (`elementPattern`): a
part the context gives a sort, an application of another symbol, a closed term that is no union.
A message variable without a sort is no such part, since it may stand for a union (Tamarin
splits on it all the same, `RedundancyChecker.lean`).  The context gives a variable its sort when
the step that binds it is found, and its definitions can put a union or a sorted variable in a
variable's place, both of which can be after the union's `KU` appears.  So the split of a union
is proposed whenever one of its element parts has no `KU` logged before it (`unionElementParts`,
`unionSplitDone`), and taken again when a part becomes an element; the elements it logs a second
time are merged with their first logging (`mergeMoves`).  It is proposed under the pattern as
recorded when that is an application with every element the resolved pattern has, and under the
resolved pattern otherwise (`unionSplitPattern`): `KU(?x ++ 'c')` with `?x = ~a ++ ~b` among the
equations is split into `KU(~a)`, `KU(~b)` and `KU('c')`, as Tamarin's flattened union after its
substitution.

**The splits end.**  A split adds no term that is not a proper part of the term it splits, as
recorded or after the definitions, and it is taken only when one of the parts it adds has no
logged `KU` before the slot.  After it, every part it adds has one.  So a logged `KU` of a
transparent application is split once, and a logged `KU` of a union at most once per part of
its resolved pattern: each further split needs a part that became an element since the last.
The `KU` a split logs are of smaller terms, so the splits of the splits end too, and between two
steps that cost fuel a path takes finitely many of them. -/

/-- `p` is an application of a head, with its arity, the criteria's data `D` names
(`CriteriaData.transparent`), at which the registry's normalizer is argument-wise (the checker's
gate, `checkKuImplicitReduction`). -/
def transparentApp (registry : GRuleRegistry Sig) (D : CriteriaData Sig) :
    Sig.GTermPattern → Bool
  | .func f as =>
      D.transparent.any (fun p => p.1 == f && p.2 == as.length) &&
        registry.theory.argwise f
  | _ => false

/-- `p` is an application to two arguments of a union symbol the criteria's data `D` names
(`CriteriaData.unions`; the checker's gate, `checkKuUnionReduction`). -/
def unionApp (D : CriteriaData Sig) : Sig.GTermPattern → Bool
  | .func f as => D.unions.contains f && as.length == 2
  | _ => false

/-- The criteria split the logged `KU p`: `p` is a transparent application (`transparentApp`) or
a union (`unionApp`) after the context's definitions.  They keep the head of an application, so
they are read only for a metavariable, and only for one that an equation of the context
mentions: no other has a definition. -/
def splitsKU (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (p : Sig.GTermPattern) : Bool :=
  let ctx := readCtx ctx
  match p with
  | .metaVar m =>
      !(D.transparent.isEmpty && D.unions.isEmpty) &&
        ((eqTermList ctx).any fun (a, b) => a.metas.contains m || b.metas.contains m) &&
        let defs := ctxDefs registry.theory ctx
        let r := resolveN defs (defs.length + 1) p
        transparentApp registry D r || unionApp D r
  | p => transparentApp registry D p || unionApp D p

/-- The logged `KU t` at `#j` is split: the `KU` of each of its arguments is logged, under a
pattern that resolves to what the argument resolves to, at a slot the context orders before
`#j`. -/
def splitDone (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)) (t : Sig.GTermPattern)
    (j : TimeMetaId) : Bool :=
  match t with
  | .func _ as => as.all fun a => kuLoggedBefore ctx logged (res a) j
  | _ => true

/-- **The terms whose `KU` the split of the logged `KU` of the union `u` adds** in the context
`ctx` (`checkKuUnionReduction`): the parts under its nested unions that denote an element in
`ctx` (`unionPatternParts`, `elementPattern`). -/
def unionElementParts (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    Sig.GTermPattern → List Sig.GTermPattern
  | .func f as => (unionPatternParts f (.func f as)).filter (elementPattern registry f ctx)
  | _ => []

/-- **The pattern under which a logged `KU` of a union is split**, recorded as `t` and resolving
to `r`: `t` when it is an application with as many element parts as `r` has (the move the search
made before it read the definitions), and `r` otherwise, which has those of `t` and the ones the
definitions bring out: a union or a sorted variable in a variable's place. -/
def unionSplitPattern (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t r : Sig.GTermPattern) :
    Sig.GTermPattern :=
  match t with
  | .func _ _ =>
      if (unionElementParts registry ctx t).length < (unionElementParts registry ctx r).length
      then r else t
  | _ => r

/-- The logged `KU` of the union `u` at `#j` is split: the `KU` of each of its element parts is
logged, under a pattern that resolves to what the part resolves to, at a slot the context orders
before `#j`. -/
def unionSplitDone (registry : GRuleRegistry Sig) (res : Sig.GTermPattern → Sig.GTermPattern)
    (ctx : Ctx Sig) (logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId))
    (u : Sig.GTermPattern) (j : TimeMetaId) : Bool :=
  (unionElementParts registry ctx u).all fun a => kuLoggedBefore ctx logged (res a) j

/-! ## Merging repeated knowledge

Over non-redundant traces, a model's criteria may make the attacker derive each `KU` and each
`KD` fact once (Tamarin's normal-form conditions N5↑ and N5↓), which the checker uses to merge two
slots logging one `KU` (`Reduction.kuUnique`) or recording one conclusion `KD`
(`Reduction.kdUnique`).  As Tamarin's simplifier does (`enforceNodeUniqueness`,
`Theory/Constraint/Solver/Simplify.hs`), the search merges them as soon as both are there, before
any other move: a younger slot is merged into the oldest of its kind, as Tamarin keeps the first
node of the ones it merges.  A logged `KU` merged into an older one is then solved by it: it gets
no origin of its own, and is not split again.

The terms are compared after the context's definitions (`Resolved`): two loggings of `KU(?x)`
and of `KU(h(?y))` are of one term once the context has `?x = h(?y)`, and are merged then. -/

/-- The logged `KU t` at `#s` is merged into an older logging of it: the criteria merge logged
`KU`, and the context has `KU` of `t`, as recorded or after its definitions, logged at an older
slot `#i` with `#i = #s` (`kuUnique`). -/
def kuMergedAway (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (s : TimeMetaId) : Bool :=
  let ctx := readCtx ctx
  D.kuUnique &&
    -- the terms logged at the older slots the context identifies with `#s`
    let older := (observedList ctx).filterMap fun (A, i) => match A with
      | .KU t' => if i.val < s.val && ctx.contains (Constraint.eqIdx i s) then some t' else none
      | _ => none
    !older.isEmpty && (older.contains t ||
      let defs := ctxDefs registry.theory ctx
      let n := defs.length + 1
      older.any fun t' => resolveN defs n t' == resolveN defs n t)

/-- The pairs of slots of `slots` to merge: every slot with an older one of the same term, merged
into the oldest of them, unless the context already has their equality.  Each slot comes with the
term its pattern resolves to, by which the slots are compared, and with the pattern as recorded;
a pair comes with the pattern recorded at its older slot. -/
def mergePairs (ctx : Ctx Sig)
    (slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)) :
    List (Sig.GTermPattern × TimeMetaId × TimeMetaId) :=
  slots.filterMap fun (r, _, j) =>
    let older := (slots.filter fun (r', _, i) => r' == r && decide (i.val < j.val)).map (·.2)
    match older.foldl (fun m (t, i) => match m with
        | some (u, k) => if i.val < k.val then some (t, i) else some (u, k)
        | none => some (t, i)) none with
    | some (t, i) => if ctx.contains (Constraint.eqIdx i j) then none else some (t, i, j)
    | none => none

/-- **The merge moves**: `kuUnique t i j` for every logged `KU` at `#j` with an older logging
`#i` of the same term after the context's definitions, `#i` the oldest and `t` the pattern
recorded there, not merged yet; and `kdUnique t i j` likewise for the recorded conclusions `KD`;
each when the criteria's evidence enables it. -/
def mergeMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  let ku := if D.kuUnique then
      (mergePairs ctx v.logged).map fun (t, i, j) => Reduction.kuUnique t i j
    else []
  let kd := if D.kdUnique then
      (mergePairs ctx (ctx.filterMap fun c => match c with
        | .conclusionAt (.KD t) s => some (v.res t, t, s)
        | _ => none)).map fun (t, i, j) => Reduction.kdUnique t i j
    else []
  ku ++ kd

/-- **The logging moves of the merges**: `kuLog t s` for every reachable `KU t` at `#s` that is
not logged before `#s`, when the context logs `KU` of the same term after its definitions and the
criteria merge logged `KU`.  Tamarin
inserts the `KU` action of a `KU` premise as soon as the premise appears (the constraint rule
DG2_{2,u}, `exploitPrem` in `Theory/Constraint/Solver/Reduction.hs`), so that its simplifier
merges it with the other logging (N5↑); the search logs the premise when that merge follows,
which `mergeMoves` then makes. -/
def mergeLogMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if !D.kuUnique || v.logged.isEmpty then [] else
  (factInStateList ctx).filterMap fun (F, s) => match F with
    | .KU t =>
        let r := v.res t
        if v.logged.any (·.1 == r) && !kuLoggedBefore ctx v.logged r s then some (.kuLog t s)
        else none
    | _ => none

/-- **The eager splitting moves**: `kuImplicit` on every logged `KU` the criteria split and that
is not split yet (a union: on the elements it has in this context), nor merged into an older
one, then `kuLog` on every reachable `KU` of such a term that is not logged yet.  A logged `KU`
is split under its pattern as recorded when that is an application, and under what the context's
definitions resolve it to otherwise; a union also under the resolved pattern when that has more
elements (`unionSplitPattern`). -/
def eagerSplitMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if D.transparent.isEmpty && D.unions.isEmpty then [] else
  let splits := v.logged.filterMap fun (r, t, j) =>
    let u := match t with
      | .func _ _ => t
      | _ => r
    if transparentApp registry D r then
      if !splitDone v.res ctx v.logged u j && !kuMergedAway registry D ctx t j then
        some (.kuImplicit u j)
      else none
    else if unionApp D r then
      let u := unionSplitPattern registry ctx t r
      if !unionSplitDone registry v.res ctx v.logged u j && !kuMergedAway registry D ctx t j then
        some (.kuImplicit u j)
      else none
    else none
  let logs := (factInStateList ctx).filterMap fun (F, s) => match F with
    | .KU t =>
        let r := v.res t
        if (transparentApp registry D r || unionApp D r) && !kuLoggedBefore ctx v.logged r s then
          some (.kuLog t s)
        else none
    | _ => none
  splits ++ logs

/-- **The ordering moves** (deconstruction before construction): `kdBeforeKu t i j` for every
logged `KU` at `#j` and every `KD` of the same term after the context's definitions that the
context has in a state, or as a recorded conclusion, at another slot `#i`, when the criteria's
evidence enables it, unless the context already has what the move adds.

* For a `KD` in a state, the term is an application the evidence says is no transparent one
  (`nonTransparentHead`).  The step at `#j` is then a `coerce`, as on Tamarin's normal
  dependency graphs (N6), where a node concluding `KD m` comes before the node with the action
  `KU m`, which is a `coerce`.
* For a `KD` that a step concludes, the term is any: a message variable too, for which the move
  adds the order of the two steps and nothing else.  Tamarin orders every node with a `KD m`
  conclusion before the node with the action `KU m`, whatever `m` is (`exploitUniqueMsgOrder`),
  and that is how it closes a chain that reaches a message the attacker knew before: the order
  has a cycle.  Only a step that the chain reductions add records such a conclusion
  (`stepRecord`).

The move is proposed at a slot whose step is known too, as Tamarin orders every `KD` conclusion
before every `KU` action of one message: a step there that is no `coerce` closes the branch, with
two rules at one slot, and a `coerce` gets the ordering.  `t` is the pattern as recorded where
the context has the `KU` and the `KD` under it, and what the definitions resolve it to
otherwise.

**The checker reads the facts as recorded first** (`checkKdBeforeKuReduction`): a `KU u` at `#j`
and a `KD u` in the state at `#i`, both under the move's pattern `u`, give it the `KD` in the
state at `#j`, before it looks for a conclusion `KD` at `#i` after the definitions.  Where the
move means the order after a conclusion that the context records at `#i` under another pattern
only, it is proposed under that pattern (`misread`), so that the checker adds the order; and for
a term of a `coerce`, only where the step at `#j` is a `coerce` already, since otherwise the
`coerce` is what the move adds. -/
def kdBeforeKuMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if !D.kdBeforeKu then [] else
  -- the context's `KD`: what each resolves to, its pattern, its slot, whether it is in a state
  let kds := ctx.filterMap fun c => match c with
    | .factInState (.KD t) i => some (v.res t, t, i, true)
    | .conclusionAt (.KD t) i => some (v.res t, t, i, false)
    | _ => none
  if kds.isEmpty then [] else
  -- those a step concludes: the ordering is for every term there
  let concluded := kds.filter fun (_, _, _, inState) => !inState
  -- the checker, under the pattern `u`, would read a `KD` in the state at `#i` where the context
  -- records the conclusion at `#i` under another pattern only
  let misread := fun (u : Sig.GTermPattern) (i j : TimeMetaId) =>
    ctx.contains (Constraint.observed (.KU u) j) && !ctx.contains (.conclusionAt (.KD u) i) &&
      ctx.contains (.factInState (.KD u) i)
  v.logged.flatMap fun (r, t, j) =>
    if !nonTransparentHead registry D.transparent r then
      concluded.filterMap fun (r', t', i, _) =>
        if r' != r || i == j || ctx.contains (Constraint.ltIdx i j) then none
        else some (.kdBeforeKu (if misread r i j then t' else r) i j)
    else
    let coerced := ctx.contains (.ruleAt (AttackerRules.coerce Sig) j)
    kds.filterMap fun (r', t', i, inState) =>
      if r' != r || i == j then none else
      -- what the move adds is there: the `coerce`, and the `KD` in the state at `#j` or the order
      let done := coerced &&
        (if inState then kds.any fun (r'', _, i', st) => st && i' == j && r'' == r
          else ctx.contains (Constraint.ltIdx i j))
      if done then none
      else
        let u := if t' == t && nonTransparentHead registry D.transparent t then t else r
        some (.kdBeforeKu (if !inState && coerced && misread u i j then t' else u) i j)

/-- The reachable `In` at `#s` of a pattern that resolves to `r` is sent: the context observes
`K` of a pattern that resolves to `r` at a slot it orders before `#s`, as `inLog` adds it. -/
def sentBefore (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (r : Sig.GTermPattern) (s : TimeMetaId) : Bool :=
  (observedList ctx).any fun (A, p) => match A with
    | .K t => res t == r && ctx.contains (Constraint.ltIdx p s)
    | _ => false

/-- **The logging moves of the ordering**: for a message whose `KD` a step of the context
concludes (a recorded conclusion, after the context's definitions), `kuLog t s` for every
reachable `KU t` of it at `#s` that is not logged before `#s`, and `inLog t s` for every
reachable `In t` of it at `#s` that the context does not have sent before `#s`, whose sending
step has the `KU` in its state.  The ordering (`kdBeforeKuMoves`) then reads the logged `KU`.

Tamarin has the `KU` action of a `KU` premise, and the sending node of an `In` premise with its
`KU` action, as soon as the premise appears (`exploitPrem`,
`Theory/Constraint/Solver/Reduction.hs`), so its simplifier orders the node that concludes
`KD m` before them at once (N6).  The search logs them when that ordering follows: for a
message variable too, whose `KU` it never solves as a goal. -/
def orderLogMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if !D.kdBeforeKu then [] else
  -- the terms whose `KD` a step of the context concludes
  let concluded := ctx.filterMap fun c => match c with
    | .conclusionAt (.KD t) _ => some (v.res t)
    | _ => none
  if concluded.isEmpty then [] else
  (factInStateList ctx).filterMap fun (F, s) => match F with
    | .KU t =>
        let r := v.res t
        if concluded.contains r && !kuLoggedBefore ctx v.logged r s then some (.kuLog t s)
        else none
    | .In t =>
        let r := v.res t
        if concluded.contains r && !sentBefore v.res ctx r s then some (.inLog t s) else none
    | _ => none

/-- The logged `KU t` at `#s` is solved without an origin of its own: the criteria split `t`, or
merge the logging into an older one. -/
def kuSettled (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (s : TimeMetaId) : Bool :=
  let ctx := readCtx ctx
  splitsKU registry D ctx t || kuMergedAway registry D ctx t s

/-- **The eager moves over non-redundant traces**, in the order the search tries them: the
merges, the loggings a merge needs, the orderings, the loggings an ordering needs, then the eager
splits.  They read the context's `KU` after its definitions, which are computed once for all of
them; with the data of no criteria there is none. -/
def eagerMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let ctx := readCtx ctx
  if !D.kuUnique && !D.kdUnique && !D.kdBeforeKu && D.transparent.isEmpty && D.unions.isEmpty
  then [] else
  let v := Resolved.of registry ctx
  mergeMoves registry D ctx v ++ mergeLogMoves registry D ctx v ++
    kdBeforeKuMoves registry D ctx v ++ orderLogMoves registry D ctx v ++
    eagerSplitMoves registry D ctx v

/-! ## The data a move supplies

A reduction reads most of its patterns off the context.  What a plan supplies of its own, and
what then enters a case, are the bindings of an instance (`instantiate`) and the target of a
rewriting (`normalize`).  The completeness statements follow only the reductions whose data apply
no destructor (`Search.Reached`), so that a context without destructors keeps none
(`Search.Reached.noDestructor`), and the search proposes no other (`acceptedMoves`).  A reduction
whose data apply one is checked, and sound, all the same: only outside those statements. -/

/-- **The data the reduction supplies apply no destructor**: the bindings of an instance, and the
target of a rewriting whose source applies none.  Every other reduction reads the patterns it adds
off the context, the registry's rules, its sources and source table, and new names, and
passes. -/
def _root_.Tamalean.Core.Refutation.Reduction.dataConstructorOnly : Reduction Sig → Bool
  | .instantiate _ σ _ => σ.all fun b => b.2.constructorOnly
  | .normalize p q => !p.constructorOnly || q.constructorOnly
  | _ => true

mutual
/-- **The data of every reduction of the plan apply no destructor**
(`Reduction.dataConstructorOnly`), as those of every move the search takes do. -/
def _root_.Tamalean.Core.Refutation.Plan.dataConstructorOnly : Plan Sig → Bool
  | .close _ => true
  | .reduce r ps => r.dataConstructorOnly && Plan.dataConstructorOnlyList ps
/-- `Plan.dataConstructorOnly` of every plan of the list. -/
def _root_.Tamalean.Core.Refutation.Plan.dataConstructorOnlyList : List (Plan Sig) → Bool
  | [] => true
  | p :: ps => p.dataConstructorOnly && Plan.dataConstructorOnlyList ps
end

/-! ## Move families

Pure enumeration: every proposed tuple is read off the context or the
registry; validity is always `checkReduction`'s to decide. -/

/-- The formula `φ` of the context is opened: a conjunction has both parts in the context, a
disjunction one, an existential an instance, at a slot or a metavariable of the context (as
`checkDecomposeFormula`, `checkOpenExistsFormula` and `checkOpenExistsMsg` add them).  An atom
and a universal are other conditions'. -/
def openedIn (ctx : Ctx Sig) (slots : List TimeMetaId) : NNFFormula Sig → Bool
  | .ff => false
  | .and a b => ctx.contains (.formula a) && ctx.contains (.formula b)
  | .or a b => ctx.contains (.formula a) || ctx.contains (.formula b)
  | .exT bound body =>
      match conjSignedAtoms body with
      | some atoms => slots.any fun p => atoms.all fun sa =>
          ctx.contains (.formula (.atom sa.1 (sa.2.renameSlot bound p)))
      | none => slots.any fun p =>
          ctx.contains (.formula (body.subst (fun y => .metaVar y)
            fun j => if j = bound then p else j))
  | .exM s x body =>
      (List.range (ctxTermCeil ctx)).any fun k =>
        ctx.contains (.formula (body.subst (openMsgSubst x ⟨k⟩) id)) &&
          (sortConditions s ⟨k⟩).all ctx.contains
  | _ => true

/-- **The formulas whose opening the search takes with progress wherever the leaf has not opened
them**: a conjunction, a disjunction, and an existential of a time point whose body is a
conjunction of atoms one of which mentions the bound slot (`∃#i. A@#i`, or `∃#j. B@#j ∧ #j < #i`):
the opening's case adds the parts the leaf lacks, or an atom at a new slot.  Of the others, an
existential of a message and an existential of a time point over another body are opened by a
substitution the checker asks to be capture-free, and their instance can be one the context has,
where the bound variable does not occur in the body. -/
def opensWithProgress : NNFFormula Sig → Bool
  | .and _ _ | .or _ _ => true
  | .exT i body =>
      match conjSignedAtoms body with
      | some atoms => atoms.any fun sa => (NNFFormula.atom sa.1 sa.2).timeMetas.contains i
      | none => false
  | _ => false

/-- The formula move on the context formula `phi`: `decomposeFormula` on ∧/∨,
`openExistsAction` on `∃#i. A@#i`, `openExistsFormula` on other time existentials,
`openExistsMsg` on message existentials.  `some none` when `phi` is such a formula and solved
(opened on this path, or an existential whose witness is present); `none` when it is none of
them (an atom, a universal).  A formula whose opening progresses (`opensWithProgress`) is solved
only where the context has opened it too, as the solved check reads it (`openedIn`): a reduction
that rewrites the context (a substitution, a rewriting, a solution in a group, the variants of a
definition) can leave the formula without the parts the path's opening added. -/
def formulaMove? (ctx : Ctx Sig) (memo : Memo Sig) (phi : NNFFormula Sig) :
    Option (Option (Reduction Sig)) :=
  let ctx := readCtx ctx
  let solved := memo.opened.contains phi &&
    (!opensWithProgress phi || openedIn ctx (ctx.flatMap Constraint.timeMetas).eraseDups phi)
  let move := fun (r : Reduction Sig) => some (if solved then none else some r)
  match phi with
  | .and _ _ | .or _ _ => move (.decomposeFormula phi)
  | .exT bound (.atom true (.action A bodySlot)) =>
      if bodySlot = bound then
        -- context-derived gate (the memo's intent, robust to per-step invocation
        -- with a fresh memo, e.g. the interactive `chase`): an existential whose
        -- witness observation is already present is never worth reopening
        if solved || ctx.any fun c => match c with
            | .formula (.atom true (.action A' _)) => A' == A
            | _ => false then some none
        else some (some (.openExistsAction phi))
      else move (.openExistsFormula phi)
  | .exT _ _ => move (.openExistsFormula phi)
  | .exM _ _ _ => move (.openExistsMsg phi)
  | _ => none

/-- `formulaMove?` on every formula of the context, in context order. -/
def formulaMoves (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  (formulaList ctx).filterMap fun phi => (formulaMove? ctx memo phi).join

/-- **A `⊥` of the context, closed**: its instance with no binding (`instantiate ⊥ [] []`), whose
one disjunct the context refutes, so that the checker gives it no case.  Tamarin's solver closes
such a system by the contradiction `FormulasFalse` (`Theory/Constraint/Solver/Contradictions.hs`);
no closer reads `⊥` here.  The negation `∃a #i. A(a) @ #i ∧ ⊥` of `All a #i. A(a) @ #i ==> T`
puts one into the context once its conjunction is split. -/
def falsumMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  if ctx.contains (.formula .ff) then [.instantiate .ff [] []] else []

/-! ## Instantiating guarded universals before any other move

Tamarin instantiates every guarded universal of the constraint system whose guard matches, in
its simplifier, before it picks the next goal: `insertImpliedFormulas`
(`Theory/Constraint/Solver/Simplify.hs`, the rule `S_∀`) runs over the system's formulas and its
reuse lemmas alike, at every step of every proof.  The search does the same with every guarded
universal of the context — the negated goal's own, the seeded lemmas', and the ones instances
leave — whether or not a lemma is seeded: at every node, before any other move, it applies the
first new, useful instance (`saturationMove?`), matching the whole guard at once
against the context's observations — also after substituting the context's definitions, and
counting a reachable `KU t` that is not yet logged as an observation (it is logged first,
`kuLog`), and an `In t` premise as the `K t` and `KU t` of the attacker step that sent it (added
first, `inLog`) — and then its equations, in order (`matchEqGuards`).  Under a carrier with AC
or rewrite equations, an observation is also matched modulo the theory, as Tamarin matches
modulo AC on normal forms (`matchActModE`), when it does not match syntactically or its
syntactic match leads nowhere; an instance is taken once, also when another matcher finds it at
bindings equal modulo the theory.  Instances whose matched slots all come from earlier instances
are bounded per path (`reuseChainBound`), so a lemma that feeds itself cannot stall the search. -/

/-- A guarded universal `∀x̄ ∀#ī. ¬G₁@#i₁ ∨ … ∨ ¬Gₖ@#iₖ ∨ ¬E₁ ∨ … ∨ ¬Eₘ ∨ ψ`: its binders, its
action guards (the negated actions at bound slots), and its equation guards (the negated
message and time equalities `Eⱼ`, in order).  These are Tamarin's guards (`formulaToGuarded` in
`Theory/Constraint/System/Guarded.hs`): the actions and equalities among the conjuncts of a
universal's antecedent, or of the body of the existential whose negation it is. -/
structure Guarded (Sig : GProtocolSignature) where
  xs : List TermMetaId
  is : List TimeMetaId
  guards : List (GActionPattern Sig × TimeMetaId)
  eqs : List (FormulaAtom Sig) := []

/-- The binders `ugM`/`ugT` still unguarded once the equation guards are read, in order, after
the actions: an equation `s = t` one side of which mentions no unguarded binder guards the
binders of its other side; a time equality guards its other slot (`remainingUnguarded`, which
is Tamarin's). -/
def unguardedAfterEqs (ugM : List TermMetaId) (ugT : List TimeMetaId)
    (eqs : List (FormulaAtom Sig)) : List TermMetaId × List TimeMetaId :=
  (remainingUnguarded ugM (eqs.filterMap fun e => match e with
      | .mEq s t => some (s.metas, t.metas)
      | _ => none),
    remainingUnguarded ugT (eqs.filterMap fun e => match e with
      | .tEq i j => some ([i], [j])
      | _ => none))

/-- The negated equality a disjunct is, as an atom. -/
def negEqAtom? : NNFFormula Sig → Option (FormulaAtom Sig)
  | .atom false (.mEq s t) => some (.mEq s t)
  | .atom false (.tEq i j) => some (.tEq i j)
  | _ => none

/-- The equalities of `eqs`, in order, that guard a binder still unguarded (`ugM`/`ugT`) when
they are read, with the binders unguarded after them. -/
def bindingEqs (ugM : List TermMetaId) (ugT : List TimeMetaId) :
    List (FormulaAtom Sig) → List (FormulaAtom Sig) × List TermMetaId × List TimeMetaId
  | [] => ([], ugM, ugT)
  | e :: es =>
      let (ugM', ugT') := unguardedAfterEqs ugM ugT [e]
      if ugM'.length < ugM.length || ugT'.length < ugT.length then
        let (gs, ugM'', ugT'') := bindingEqs ugM' ugT' es
        (e :: gs, ugM'', ugT'')
      else bindingEqs ugM ugT es

/-- The guarded universal a context formula is, if it is one: it has a binder, and every binder
occurs in an action guard or is fixed by an equation guard (Tamarin's guardedness), so a match
of the actions and then of the equations fixes all of them.

Every negated action at a bound slot among the body's disjuncts is a guard.  An equality is one
when it is on the antecedent's side, the left of the body's disjunction (`TraceFormula.toNNF`
turns `A ⇒ C` into `¬A ∨ C`), or elsewhere among the disjuncts when it fixes a binder the
guards before it leave unguarded.  Negation normal form cannot tell `A ⇒ ¬E` from `¬(A ∧ E)`,
which Tamarin guards differently: the first by `A` alone, with `¬E` a consequence, the second by
`A` and `E`, as it guards every negated existential (a negated goal's, or one in a lemma's
consequence) by all the actions and equalities of its body.  An equality that fixes a binder has
only the second reading, since without it the first is unguarded, and it is a guard; any other
is a consequence and stays a disjunct of the instance, which is sound in either reading. -/
def guardedOf (φ : NNFFormula Sig) : Option (Guarded Sig) :=
  let (xs, is, body) := φ.peelAll
  if xs.isEmpty && is.isEmpty then none else
  let guards := body.disjuncts.filterMap fun d => match d with
    | .atom false (.action G i) => if is.contains i then some (G, i) else none
    | _ => none
  let (ante, rest) := match body with
    | .or l r => (l.disjuncts, r.disjuncts)
    | d => ([d], [])
  let ugM := xs.filter fun x => !guards.any fun (G, _) => G.metas.contains x
  let ugT := is.filter fun i => !guards.any fun (_, j) => j == i
  let anteEqs := ante.filterMap negEqAtom?
  let (ugM, ugT) := unguardedAfterEqs ugM ugT anteEqs
  let (restEqs, ugM, ugT) := bindingEqs ugM ugT (rest.filterMap negEqAtom?)
  let eqs := anteEqs ++ restEqs
  if guards.isEmpty && eqs.isEmpty then none
  else if ugM.isEmpty && ugT.isEmpty then some ⟨xs, is, guards, eqs⟩ else none

/-- Where an observation a guard can match comes from: the context, or a step still to be
added — logging a reachable `KU t` at `#s` (`kuLog`), or sending a reachable `In t` at `#s`
(`inLog`, which logs `K t` and makes `KU t` available). -/
inductive ObsSrc (Sig : GProtocolSignature) where
  | real
  | ku (t : Sig.GTermPattern) (s : TimeMetaId)
  | sent (t : Sig.GTermPattern) (s : TimeMetaId)
  deriving BEq

/-- What a guard can match: every observed action, also after substituting the context's
definitions; every reachable `KU t` not yet logged; and the `K t`, `KU t` of every reachable
`In t` not yet sent (Tamarin adds the attacker's sending step as soon as an `In` premise
appears).  The flag marks the entries to match modulo the theory: one per observation, the one
with the definitions substituted. -/
def reuseObs (ctx : Ctx Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) :
    List (GActionPattern Sig × TimeMetaId × ObsSrc Sig × Bool) :=
  let ctx := readCtx ctx
  let obs := observedList ctx
  let real := obs.flatMap fun (A, s) =>
    let A' := resolveAct defs n A
    if A' = A then [(A, s, ObsSrc.real, true)] else [(A, s, .real, false), (A', s, .real, true)]
  let loggedKU := obs.filterMap fun (A, _) => match A with
    | .KU t => some t
    | _ => none
  let loggedK := obs.filterMap fun (A, _) => match A with
    | .K t => some t
    | _ => none
  let virt := (factInStateList ctx).flatMap fun (F, s) => match F with
    | .KU t =>
        if loggedKU.contains t then [] else [(GActionPattern.KU t, s, ObsSrc.ku t s, true)]
    | .In t =>
        if loggedK.contains t then []
        else [(GActionPattern.K t, s, ObsSrc.sent t s, true),
          (GActionPattern.KU t, s, ObsSrc.sent t s, true)]
    | _ => []
  real ++ virt

/-- The first match of the guards `gs`, extending `σ`/`ρ`, that `p` accepts; `virt` collects
the observations still to be added that it uses.  An observation is matched syntactically, and,
when that leads to no match of the whole guard and the observation has a normal form (computed
at first use), by `modE` against its normal form, skipping the matchers that `same` equates with
the syntactic one already tried. -/
def findGuardMatch {α : Type}
    (obs : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig))))
    (modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig))
    (same : Bindings Sig → Bindings Sig → Bool)
    (p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α) :
    List (GActionPattern Sig × TimeMetaId) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      List (ObsSrc Sig) → Option α
  | [], σ, ρ, virt => p σ ρ virt
  | (G, i) :: gs, σ, ρ, virt =>
      obs.findSome? fun (A, s, src, An) =>
        if !G.sameHead A || !(ρ.all fun b => b.1 != i || b.2 == s) then none else
        let next := fun σ' =>
          findGuardMatch obs modE same p gs σ' (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ)
            (match src with | .real => virt | _ => src :: virt)
        let syn := matchActionPat G A σ
        match syn.bind next with
        | some r => some r
        | none => An.bind fun An =>
            ((modE G An.get σ).filter fun σ' => !(syn.any (same · σ'))).findSome? next

/-- Every extension of a match `σ`/`ρ` of the action guards to the equation guards, read in
order, as Tamarin's `impliedFormulas` (`Theory/Constraint/System.hs`) extends it
(`candidateSubsts`): once one side of `s = t` has no unbound binder, the other side is matched
against its value, syntactically, as it stands or with the context's definitions substituted,
and, under a carrier matched modulo the theory (`modE`), modulo AC on normal forms
(`matchModAC`, as the action guards are matched by `matchActModE`), skipping the matchers that
equal a syntactic one modulo the theory.  Once one side of `#i = #j` is fixed, the other is
bound to the same slot.  An equation both sides of which are fixed is left to the checker, which
drops the negated guard only when the context proves the equation (`refutedIn`).  The matchers
are enumerated in order, so the caller backtracks over them; like the action guards' matching
modulo the theory, this one can miss matchers (`matchModAC`, with `capped` as there), and it
never admits one that the checker would not accept. -/
def matchEqGuards (T : GTheory Sig) (acs : Thunk (List Sig.FunSym)) (modE : Bool)
    (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (xs : List TermMetaId) (is : List TimeMetaId) (capped : Bool := true) :
    List (FormulaAtom Sig) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      List (Bindings Sig × List (TimeMetaId × TimeMetaId))
  | [], σ, ρ => [(σ, ρ)]
  | .mEq s t :: es, σ, ρ =>
      let unfixed := fun (p : Sig.GTermPattern) =>
        p.metas.any fun y => xs.contains y && (σ.lookup y).isNone
      if !unfixed s && !unfixed t then matchEqGuards T acs modE defs n xs is capped es σ ρ
      else if unfixed s && unfixed t then []
      else
        let (pat, fixed) := if unfixed s then (s, t) else (t, s)
        let q := fixed.subst σ.toSubst
        let syn := ((matchTermPat pat q σ).toList
          ++ (matchTermPat pat (resolveN defs n q) σ).toList).eraseDups
        let viaE : List (Bindings Sig) :=
          if !modE then [] else
          let vars := xs.filter fun x => (σ.lookup x).isNone
          let p := normPat T (resolveN defs n (pat.subst σ.toSubst))
          (matchModAC acs.get vars (fun p q => decide (p = q) || openEq T p q) capped (patSize p)
            p (normPat T (resolveN defs n q)) σ).filter fun σ' =>
              !syn.any (sameBindingsModE T defs n · σ')
        (syn ++ viaE).flatMap fun σ' => matchEqGuards T acs modE defs n xs is capped es σ' ρ
  | .tEq i j :: es, σ, ρ =>
      let fixed := fun (k : TimeMetaId) => !is.contains k || ρ.any (·.1 == k)
      if fixed i && fixed j then matchEqGuards T acs modE defs n xs is capped es σ ρ
      else if fixed i then
        matchEqGuards T acs modE defs n xs is capped es σ ((j, lookupSlot ρ i) :: ρ)
      else if fixed j then
        matchEqGuards T acs modE defs n xs is capped es σ ((i, lookupSlot ρ j) :: ρ)
      else []
  | _ :: es, σ, ρ => matchEqGuards T acs modE defs n xs is capped es σ ρ

/-- A disjunct the context already makes true (the dual of `refutedIn`, for the search only):
an instance with one says nothing new. -/
def validIn (registry : GRuleRegistry Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (n : Nat) (ctx : Ctx Sig) : NNFFormula Sig → Bool
  | .tt => true
  | .atom true (.tEq i j) => decide (i = j)
  | .atom true (.mEq p q) =>
      decide (p = q) || decide (resolveN defs n p = resolveN defs n q) ||
        openEq registry.theory (resolveN defs n p) (resolveN defs n q)
  | .atom true (.tLt i j) => before ctx i j
  | .atom false (.tLt i j) => decide (i = j) || before ctx j i
  | .atom b a => ctx.any fun c => match c with
      | .formula (.atom b' a') => (b' == b) && atomEquiv registry.theory defs n a a'
      | _ => false
  | _ => false

/-- An instance is useful when the checker accepts it, every guard is refuted (its residual is
the universal's consequence alone), and it adds something: it closes the branch, or adds a
formula the context neither holds nor already makes true.  An action guard is refuted when its
instance is not left in the residual; an equation guard when the checker refutes its instance
(`refutedIn`, as `instantiateE` does).  An instance whose residual is a disjunction is taken
too, as Tamarin inserts every implied formula; `deferSplit` decides when it is split. -/
def usefulInstance (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (φ : NNFFormula Sig) (g : Guarded Sig) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId)) : Bool :=
  match (checkInstantiateReduction registry next ctx φ σ ρ).map caseCtxs with
  | some [] => true
  | some [c] =>
      match c.head? with
      | some (.formula ψ) =>
          let rc := readCtx ctx
          let σs := instSubst g.xs σ
          let ρs := instSlots g.is ρ
          let defs := ctxDefs registry.theory rc
          let n := defs.length + 1
          let ds := ψ.disjuncts
          !rc.contains (.formula ψ) && !ds.any (validIn registry defs n rc)
            && (g.guards.all fun (G, i) =>
              !ds.contains (.atom false (.action (G.subst σs) (ρs i))))
            && g.eqs.all fun a =>
              refutedIn registry defs n rc ((NNFFormula.atom false a).subst σs ρs)
      | _ => false
  | _ => false

/-- How many instances the saturation tier takes on one path whose every matched slot comes from
an earlier instance (the slot was opened from the earlier instance's existential, or it carries an
action that the earlier instance added).  The bound stops chains of universals that feed
themselves.  The search does not withhold an instance past the bound: it takes the instance in
its last tier (`backstopMoves`), which it consults only where no other tier offers a move. -/
def reuseChainBound : Nat := 2

/-- Saturation steps a path takes without spending search fuel. -/
def freeSaturation : Nat := 16

/-- **The saturation move**: the first new, useful instance of a guarded universal of the
context, or the `kuLog`/`inLog` a match needs first.  Every guarded universal is a candidate, as
Tamarin's `S_∀` treats all of them: the negated goal's, the seeded lemmas', and the ones
instances leave.  The search's last tier (`backstopMoves`) lifts two limits: with
`chainBound := false` the instances past `reuseChainBound` are candidates too, and with
`capped := false` the matcher matches a guard modulo AC past `dealCap` too.  `next` is the supply
of `ctx`. -/
def saturationMove? (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (chainBound : Bool := true) (next : Supply := Supply.ofCtx ctx) (capped : Bool := true) :
    Option (Reduction Sig) :=
  -- the context as it is read; the checker's moves are computed on the context as it is
  let rc := readCtx ctx
  let clauses := (formulaList rc).filterMap fun φ => (guardedOf φ).map (φ, ·)
  -- only observations some guard could match are worth resolving
  let heads := clauses.flatMap fun (_, g) => g.guards.map (·.1)
  let candidate := fun (A : GActionPattern Sig) => heads.any (·.sameHead A)
  -- a universal guarded by equations alone needs no observation
  let anyCandidate := clauses.any (·.2.guards.isEmpty)
    || (observedList rc).any (fun (A, _) => candidate A)
    || (factInStateList rc).any fun (F, _) => match F with
      | .KU t => candidate (.KU t)
      | .In t => candidate (.K t) || candidate (.KU t)
      | _ => false
  if !anyCandidate then none else
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  -- where terms are not kept in normal form (a carrier with AC or rewrite equations), a guard is
  -- also matched modulo the theory
  let T := registry.theory
  let modE := !T.constructorStructural
  let acs : Thunk (List Sig.FunSym) := Thunk.mk fun _ => acSymbols T
  let obs := ((reuseObs rc defs n).filter fun (A, _, _, _) => candidate A).map
    fun (A, s, src, e) => (A, s, src,
      if modE && e then some (Thunk.mk fun _ => normActPat T (resolveAct defs n A)) else none)
  clauses.findSome? fun (φ, g) =>
        -- a free metavariable of a guard stands for its value under the definitions, which the
        -- observations it is matched against may carry instead of it
        let free := ((g.guards.flatMap (fun (G, _) => G.metas)
          ++ g.eqs.flatMap (·.toTrace.termMetas)).filter fun y => !g.xs.contains y).eraseDups
        -- an instance already taken, also at bindings equal modulo the theory
        let taken := fun (σx : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)) =>
          memo.applied.any fun (φ', σ', ρ') =>
            decide (φ' = φ ∧ ρ' = ρ)
              && (decide (σ' = σx) || (modE && sameBindingsModE T defs n σ' σx))
        findGuardMatch obs (fun G An σ => matchActModE T acs.get defs n g.xs G An σ capped)
          (sameBindingsModE T defs n) (fun σ ρ virt =>
          (matchEqGuards T acs modE defs n g.xs g.is capped g.eqs σ ρ).findSome? fun (σ, ρ) =>
          match virt with
          | .ku t s :: _ =>
              if memo.kuLogged.contains (t, s) then none
              else if (checkKuLogReduction registry next ctx t s).isSome then some (.kuLog t s)
              else none
          | .sent t s :: _ =>
              if memo.inLogged.contains (t, s) then none
              else if (checkInLogReduction registry next ctx t s).isSome then some (.inLog t s)
              else none
          | _ =>
              let σx := σ.filter fun b => g.xs.contains b.1
              if taken σx ρ then none
              else if chainBound && memo.chainLink ρ && reuseChainBound ≤ memo.chainCount
              then none
              -- bindings that apply a destructor are skipped (`Reduction.dataConstructorOnly`)
              else if !σx.all (·.2.constructorOnly) then none
              else if usefulInstance registry next ctx φ g σx ρ then some (.instantiate φ σx ρ)
              else none)
          g.guards (free.map fun y => (y, resolveN defs n (.metaVar y))) [] []

/-- **The bookkeeping without what the path took**: no instance taken (`Memo.applied`), no `KU`
logged (`kuLogged`) and no `In` sent (`inLogged`) yet, as the solved check reads a leaf from an
empty path; what the path's instances added (`derived`, `derivedSlots`, `chainCount`) is kept, for
`reuseChainBound`. -/
def Memo.unbooked (memo : Memo Sig) : Memo Sig :=
  { derived := memo.derived, derivedSlots := memo.derivedSlots, chainCount := memo.chainCount }

/-- **The saturation step the search takes**: the first new, useful instance the path has not
taken (`saturationMove?`), or, where there is none, the one the solved check reads, with no
instance or logging taken (`Memo.unbooked`): an instance the path took at a context where its
residual was another, or a logging a rewriting of the context has lost, is taken again.  In the
saturation tier both calls respect `reuseChainBound` and `dealCap`.  With `chainBound := false`
(the last tier, `backstopMoves`) both calls ignore the two limits. -/
def saturationStep? (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (next : Supply := Supply.ofCtx ctx) (chainBound : Bool := true) : Option (Reduction Sig) :=
  (saturationMove? registry ctx memo chainBound next chainBound).orElse fun _ =>
    saturationMove? registry ctx memo.unbooked chainBound next chainBound

/-- A branch closes within `k` steps of opening its head formula's existentials and
conjunctions: the lookahead that decides whether an instance's disjunction is split at once.
The branch comes with its supply. -/
def closesSoon (registry : GRuleRegistry Sig) : Nat → Supply → Ctx Sig → Bool
  | 0, _, ctx => leafCloses registry ctx
  | k + 1, next, ctx =>
      leafCloses registry ctx ||
        match ctx.head? with
        | some (.formula φ) =>
            let step : Option (Reduction Sig) := match φ with
              | .and _ _ => some (.decomposeFormula φ)
              | .exT _ _ => some (.openExistsFormula φ)
              | .exM _ _ _ => some (.openExistsMsg φ)
              | _ => none
            match step with
            | some r =>
                match checkReductionFrom registry [] next ctx r with
                | some [c] => closesSoon registry k c.1 c.2
                | some [] => true
                | _ => false
            | none => false
        | _ => false

/-- A split of a disjunction an instance left, with more than one branch surviving the lookahead,
waits until after the protocol moves; the others are split at once.  Splitting one at once is
Tamarin's simplification when every other disjunct is false (`evalFormulaAtoms`); waiting with
a disjunction that genuinely branches departs from Tamarin, which ranks it right after the chain
goals.  The departure is a temporary workaround (`chaseMoves` lists the evidence). -/
def deferSplit (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (memo : Memo Sig) : Reduction Sig → Bool
  | .decomposeFormula (.or a b) =>
      memo.residuals.contains (.or a b) &&
        match checkReductionFrom registry [] next ctx (.decomposeFormula (.or a b)) with
        | some cs => 1 < (cs.filter fun c => !closesSoon registry 3 c.1 c.2).length
        | none => false
  | _ => false

/-- The pattern of an origin move on `KU`. -/
def kuOriginOf : Reduction Sig → Option Sig.GTermPattern
  | .solveAction _ (.KU p) | .kuFact p _ =>
      some p
  | _ => none

/-- `p` is, after substituting the definitions `defs`, a message variable that the fresh-sorted
metavariables `fresh` do not include: a variable nothing constrains, whose `KU` Tamarin never
solves (it is no open goal, `openGoals` in `Theory/Constraint/Solver/Goals.hs`). -/
def unconstrainedMeta (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (fresh : List TermMetaId) (p : Sig.GTermPattern) : Bool :=
  match resolveN defs n p with
  | .metaVar m => !fresh.contains m
  | _ => false

/-- `p` is, after substituting the definitions `defs`, a public name: Tamarin never solves its
`KU` either (a goal of sort `LSortPub` is no open goal, `openGoals`). -/
def publicName (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (p : Sig.GTermPattern) :
    Bool :=
  match resolveN defs n p with
  | .concrete (.const _) => true
  | _ => false

/-- The origin moves, in three classes.  An origin on `KU` of a message variable that nothing
constrains, or of a public name, is dropped: Tamarin never solves `KU` of such a term (it is no
open goal, `openGoals` in `Theory/Constraint/Solver/Goals.hs`).  An origin on `KU` of a variable the context
knows to be fresh solves what Tamarin's smart ranking calls a fresh-knows goal
(`isFreshKnowsGoal`), which it ranks before every other `KU` goal but a private function's; an
origin on `KU` of a fresh name, which Tamarin's constraint systems do not have (their fresh
values are fresh-sorted variables), is put in the same class.  Returns the origins not on `KU`,
those on `KU` of a fresh value, and the other origins on `KU`, each in the order given.
`chaseMoves` places the classes. -/
def kuDiscipline (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (moves : List (Reduction Sig)) :
    List (Reduction Sig) × List (Reduction Sig) × List (Reduction Sig) :=
  let ctx := readCtx ctx
  if moves.all fun r => (kuOriginOf r).isNone then (moves, [], []) else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let unconstrained := unconstrainedMeta defs n fresh
  let freshValue := fun (p : Sig.GTermPattern) => match resolveN defs n p with
    | .metaVar m => fresh.contains m
    | .concrete (.fresh _) => true
    | _ => false
  let kept := moves.filter fun r => match kuOriginOf r with
    | some p => !unconstrained p && !publicName defs n p
    | none => true
  let (others, ku) := kept.partition fun r => (kuOriginOf r).isNone
  let (freshKU, restKU) := ku.partition fun r => (kuOriginOf r).any freshValue
  (others, freshKU, restKU)

/-- `freshUnique n` whenever two distinct steps hold a fresh premise on the
same nonce pattern. -/
def freshUniqueMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  let frs := frPremiseList ctx
  ((frs.map (·.1)).eraseDups).filterMap fun n =>
    match (frs.filter fun (n', _) => n' == n).map (·.2) with
    | s :: rest => if rest.any (· ≠ s) then some (.freshUnique n) else none
    | [] => none

/-- The pairs of distinct recorded conclusions of one shape at steps the context identifies
(the same slot, or `#s = #t`), one orientation per unordered pair, the newer conclusion first. -/
def identifiedConclusions (ctx : Ctx Sig) :
    List ((GFactPattern Sig × TimeMetaId) × (GFactPattern Sig × TimeMetaId)) :=
  let ctx := readCtx ctx
  let concls := ctx.filterMap fun c => match c with
    | .conclusionAt F s => some (F, s)
    | _ => none
  let teqs := ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq s t)) => some (s, t)
    | _ => none
  let slotEq : TimeMetaId → TimeMetaId → Bool := fun s t =>
    s = t || teqs.contains (s, t) || teqs.contains (t, s)
  (concls.zipIdx).flatMap fun ((F, s), i) =>
    (concls.zipIdx).filterMap fun ((G, t), j) =>
      if i < j && slotEq s t && F ≠ G && (sourceFactEquations F G).isSome then
        some ((F, s), (G, t))
      else none

/-- **The renaming the merges of a context give**: once `nodeEq` has equated the parameters of
two nodes of one step (or the context equates two recorded conclusions of steps it identifies,
`identifiedConclusions`), the metavariables at one position of the two, also under the heads at
which the carrier normalizes argument-wise, are two names of one parameter of one rule
instance.  The renaming sends each such metavariable to the oldest of its names, and lists only
those it moves. -/
def mergeRenaming (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (TermMetaId × TermMetaId) :=
  let raw := ctx
  let ctx := readCtx ctx
  let equated := fun (a b : Sig.GTermPattern) =>
    ctx.contains (Constraint.eqTerm a b) || ctx.contains (Constraint.eqTerm b a)
  let concluded := (identifiedConclusions ctx).flatMap fun ((F, _), (G, _)) =>
    ((sourceFactEquations F G).getD []).filter fun (a, b) => equated a b
  -- the parameters of two nodes of one step, which `nodeEq` equated
  let nodes := raw.filterMap fun c => match c with
    | .node s n => some (s, n)
    | _ => none
  let params := if nodes.length < 2 then [] else
    let cls := slotClasses ctx
    (unorderedPairs nodes).flatMap fun ((s, n₁), (t, n₂)) =>
      if classRep cls s.val == classRep cls t.val && decide (n₁.rule = n₂.rule) then
        (n₁.paramEquations n₂).filter fun (a, b) => equated a b
      else []
  let pairs := (concluded ++ params).flatMap fun (a, b) =>
      (alignArgwise registry.theory.argwise alignDepth a b).filterMap fun (p, q) =>
        match p, q with
        | .metaVar x, .metaVar y => if x != y then some (x, y) else none
        | _, _ => none
  -- the classes of the pairs, each metavariable with the oldest of its class
  let classes := pairs.foldl (fun (cls : List (TermMetaId × TermMetaId)) (x, y) =>
    let rx := (cls.lookup x).getD x
    let ry := (cls.lookup y).getD y
    if rx == ry then cls
    else
      let (lo, hi) := if rx.val < ry.val then (rx, ry) else (ry, rx)
      let cls := if cls.any (·.1 == x) then cls else (x, rx) :: cls
      let cls := if cls.any (·.1 == y) then cls else (y, ry) :: cls
      cls.map fun (m, r) => if r == hi then (m, lo) else (m, r)) []
  classes.filter fun (m, r) => m != r

/-- `F` with each metavariable under the name the renaming `ρ` gives it (`mergeRenaming`). -/
def renameFact (ρ : List (TermMetaId × TermMetaId)) (F : GFactPattern Sig) : GFactPattern Sig :=
  if ρ.isEmpty then F else F.subst fun m => .metaVar ((ρ.lookup m).getD m)

/-! ### Premises by position

A node's premises are positions of its rule's premises (`Node.premise?`).  A premise of a
protocol fact that no source refinement resolves is solved by position (`solvePremise`): the
providing step's node, and an edge from its conclusion to the premise (`Constraint.edge`), which
solves the position.  Tamarin solves every premise of every node so (`PremiseG`). -/

/-- The premise positions of the context's nodes: each node's slot, the index of the premise in
its rule's premises, and the premise. -/
def nodePremisePositions (ctx : Ctx Sig) : List (TimeMetaId × Nat × GFactPattern Sig) :=
  ctx.flatMap fun c => match c with
    | .node t n => n.premises.zipIdx.map fun (P, l) => (t, l, P)
    | _ => []

/-- The premise positions the context's edges end at, by the class of their slot. -/
def edgeTargets (ctx : Ctx Sig) (cls : List (Nat × Nat)) : List (Nat × Nat) :=
  ctx.filterMap fun c => match c with
    | .edge _ _ t l => some (classRep cls t.val, l)
    | _ => none

/-- A premise the search solves by position: a protocol fact that no source refinement resolves
(`GRuleRegistry.resolveSources` falls back to the registry's rules for it). -/
def positional {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry)) :
    GFactPattern Sig → Bool
  | F@(.ProtoFact _ _) => !refs.any fun r => (matchFactPat r.pattern F []).isSome
  | _ => false

/-- **The open position of an occurrence**: a premise position of a node at `slot` whose premise
is `F` and that no edge of the context ends at (in the class of `slot`). -/
def openPosition? (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) : Option Nat :=
  let cls := slotClasses ctx
  let targets := edgeTargets ctx cls
  ((nodePremisePositions ctx).find? fun (t, l, P) =>
    t == slot && P == F && !targets.contains (classRep cls t.val, l)).map (·.2.1)

/-- **The occurrences of the expansion an edge solves**: a fact `F` in the state at `slot` that is
a premise of the nodes there at positions every one of which an edge of the context ends at, and
that the context does not place there otherwise. -/
def solvedOccurrences (ctx : Ctx Sig) : List (GFactPattern Sig × TimeMetaId) :=
  if !ctx.any fun c => match c with | .edge _ _ _ _ => true | _ => false then [] else
  let cls := slotClasses ctx
  let targets := edgeTargets ctx cls
  let ps := nodePremisePositions ctx
  (ps.filter fun (t, l, _) => targets.contains (classRep cls t.val, l)).filterMap fun (t, _, P) =>
    let solvedAll := ps.all fun (t', l', P') =>
      !(t' == t && P' == P) || targets.contains (classRep cls t'.val, l')
    if solvedAll && !ctx.contains (.factInState P t) then some (P, t) else none

/-- **The reachable facts the search tracks as premises to chase**: one per fact pattern, at its
frontmost occurrence that no edge solves (`solvedOccurrences`), without the copies the merges of
the context leave.  A fact that is another fact of the context under a younger name of a merged
step's parameter (`mergeRenaming`) is that fact: a premise of the younger step, which the older
step has, or a fact of a step it feeds.  It gets no chase of its own, as the node Tamarin keeps
of two it merges has one set of premises, and as a logged `KU` merged into an older one gets no
origin of its own (`kuMergedAway`). -/
def openPremises (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (GFactPattern Sig × TimeMetaId) :=
  let solved := solvedOccurrences ctx
  let raw := ctx
  let ctx := readCtx ctx
  let occs := factInStateList ctx
  let facts := dedupFirst (if solved.isEmpty then occs else occs.filter (!solved.contains ·))
  match mergeRenaming registry raw with
  | [] => facts
  | ρ => facts.filter fun (F, _) =>
      let F' := renameFact ρ F
      F' == F || !facts.any (·.1 == F')

/-- `freshUniqueMoves`, with the nonce patterns compared as the checker's `sameNonce` does:
after substituting the context's definitions, under a carrier whose constructors are not
structural. -/
def freshUniqueMovesE (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if registry.theory.constructorStructural then freshUniqueMoves ctx else
  let defs := ctxDefs registry.theory ctx
  let k := defs.length + 1
  let frs := (frPremiseList ctx).map fun (n, s) => (resolveN defs k n, n, s)
  ((frs.map (·.1)).eraseDups).filterMap fun r =>
    match frs.filter (fun x => x.1 == r) with
    | (_, n, s) :: rest => if rest.any (fun x => x.2.2 ≠ s) then some (.freshUnique n) else none
    | [] => none

/-- `decomposeTermEq` on equations between same-headed, same-arity function
applications. -/
def decomposeTermEqMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  (eqTermList ctx).filterMap fun (l, r) =>
    match l, r with
    | .func f as, .func g bs =>
        if f = g && as.length == bs.length then some (.decomposeTermEq l r)
        else none
    | _, _ => none

/-- `rewriteObserved A src dst`, restricted to metaVar→metaVar oriented
toward the LOWER meta id (the antecedent side) — this both matches the
corpus and well-founds rewriting. -/
def rewriteObservedMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  let obs := observedList ctx
  let eqs := eqTermList ctx
  obs.flatMap fun (A, _) =>
    eqs.filterMap fun (a, b) =>
      match a, b with
      | .metaVar i, .metaVar j =>
          if i.val = j.val then none
          else
            let (src, dst) : Sig.GTermPattern × Sig.GTermPattern :=
              if j.val < i.val then (a, b) else (b, a)
            if A.replaceP src dst ≠ A then some (.rewriteObserved A src dst)
            else none
      | _, _ => none

/-- `rewriteFact F src dst`, oriented from an open metavariable toward a
structured term (or toward the lower id for two metavariables).  This is the
bridge from a theory-aware origin equation such as `?m = exp(g,x)` to the
canonical fact query `KU(exp(g,x))`, on which source refinements operate.

A fact the path has explained (`explained`, `Memo.explained`: one it chased, or a premise that
an edge of the context ends at) is not restated: the copy would be the premise the fact already
is, a fact in the state at the same step, and it would be chased again.  Nor is a fact renamed
along an equation between two names the renaming `ρ` of the context's merges identifies
(`mergeRenaming`): that copy would be the same premise of the same step too.  (Tamarin
substitutes such an equation, and the premise keeps the edge that solved it.) -/
def rewriteFactMoves (ctx : Ctx Sig) (renames : Bool := true)
    (ρ : List (TermMetaId × TermMetaId) := []) (explained : List (GFactPattern Sig) := []) :
    List (Reduction Sig) :=
  let ctx := readCtx ctx
  let facts := factInStateList ctx
  let eqs := eqTermList ctx
  let name := fun (m : TermMetaId) => (ρ.lookup m).getD m
  facts.flatMap fun (F, _) =>
    if explained.contains F then [] else
    eqs.filterMap fun (a, b) =>
      let oriented : Option (Sig.GTermPattern × Sig.GTermPattern) :=
        match a, b with
        | .metaVar i, .metaVar j =>
            if i.val = j.val || !renames || name i == name j then none
            else if j.val < i.val then some (a, b) else some (b, a)
        | .metaVar _, _ => some (a, b)
        | _, .metaVar _ => some (b, a)
        | _, _ => none
      match oriented with
      | some (src, dst) =>
          if F.replaceP src dst ≠ F then some (.rewriteFact F src dst) else none
      | none => none

/-- `chainUnique` for an action observed at two distinct slots: the chain
certificate comes from the existing untrusted lineage search.  The chain's metavariables are
named from the supply `next` of the context up. -/
def chainUniqueMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (next : Supply) :
    List (Reduction Sig) :=
  let obs := observedList (readCtx ctx)
  let collidable := (obs.filterMap fun (A, s) =>
    if obs.any fun (A', t) => A' == A && t ≠ s then some A else none).eraseDups
  collidable.filterMap fun A =>
    let off := max (metaCeil A.metas) next.term
    (findChainCollision registry A A off 8).map fun (mval, idxs) =>
      .chainUnique A (.metaVar ⟨mval⟩) (buildChain registry A off idxs) off

/-- The origin move `r` (`solveAction s A`) for the observation `A` at `s`, unless the step at
`s` is known: a rule identity at `s` (the gate doubles as the anti-loop guard), or, for `KU t`,
the reachable `KU t` its sources are chased through.  A `KU` the criteria settle otherwise
(`settled t s`) has no origin move: its split, or the older logging it is merged into, solves
it.  A `KU t` whose deconstruction the criteria forbid (`kdForbidden`) has its origin taken: the
rules that log it, whose `coerce` branch a forbidden pattern closes, as Tamarin solves such a
`KU` goal by its construction rules alone.  So does a `KU t` that an entry of the source table
applies to (`tableApplies`): `solveAction` takes the entry's cases, as Tamarin solves a goal by
its precomputed sources first (`solveWithSource`). -/
def originMove? (settled : Sig.GTermPattern → TimeMetaId → Bool) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (s : TimeMetaId) (r : Reduction Sig)
    (kdForbidden : Sig.GTermPattern → Bool := fun _ => false)
    (tableApplies : Sig.GTermPattern → TimeMetaId → Bool := fun _ _ => false) :
    Option (Reduction Sig) :=
  let ctx := readCtx ctx
  if hasRuleAt ctx s then none else
  match A with
  | .KU t =>
      if settled t s then none else
      if kdForbidden t || tableApplies t s then some r else
      -- a logged `KU t` with no step yet is solved as Tamarin solves it, through the sources of
      -- the reachable `KU t` (`kuFact`), not by enumerating the attacker's rules that log `KU`
      -- (once per logged `KU t`: already done when the context holds a reachable `KU t` after it,
      -- as `kuFact` adds it; the context says so, as the solved check reads it, not the path)
      let reached := ctx.any fun c => match c with
        | .factInState (.KU t') p => t' == t && ctx.contains (Constraint.ltIdx s p)
        | _ => false
      if reached then none else some (Reduction.kuFact t s)
  | _ => some r

/-- `solveAction s A` for the observations `A` at `s` whose slot carries no rule identity yet
(`originMove?`): the newest observation of each action first, then the older ones. -/
def actionOriginMoves (settled : Sig.GTermPattern → TimeMetaId → Bool) (ctx : Ctx Sig)
    (kdForbidden : Sig.GTermPattern → Bool := fun _ => false)
    (tableApplies : Sig.GTermPattern → TimeMetaId → Bool := fun _ _ => false) :
    List (Reduction Sig) :=
  let ctx := readCtx ctx
  let obs := observedList ctx
  let newest := dedupFirst obs
  (newest.filterMap fun (A, s) =>
    originMove? settled ctx A s (.solveAction s A) kdForbidden tableApplies)
  ++ (obs.filterMap fun (A, s) =>
    if newest.contains (A, s) then none
    else originMove? settled ctx A s (.solveAction s A) kdForbidden tableApplies)

/-- Is `F` attacker knowledge (`KU`/`KD`)?  These are the derivations that
regress without bound, so they may be chased **only** through a source
refinement (the sound finite abstraction). -/
def isAttackerFact : GFactPattern Sig → Bool
  | .KU _ | .KD _ => true
  | _ => false

/-- Does the resolved source set carry a refinement for `F` **that engages in this
context**?  Pattern-level matching is not enough: a catch-all schema (`.KU (mv 0)`)
matches every attacker fact but may *decline* the concrete context (guard-based
`alternatives` returning `none`), in which case the checker falls back to the raw
producer split — exactly the unbounded regress this gate exists to prevent.  So the
gate consults `alternatives next ctx`, mirroring `checkProducerReduction`. -/
def hasRefinement (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (F : GFactPattern Sig)
    (next : Supply) : Bool :=
  let ctx := readCtx ctx
  match (registry.resolveSources refs F).refined with
  | some r => (r.alternatives next ctx).isSome
  | none => false

/-- Does the context already pin a rule instance that could produce the fact
occurrence `F` at `slot` — an edge `p < slot` whose step is a rule with a
conclusion matching `F`?  This is Tamarin's *solved premise* (a premise with an
incoming edge), read off the context rather than off a search path.

It is a **display** notion, deliberately not a search gate: `ltIdx` edges are
also introduced by reductions other than the producer split, so a rule that
merely happens to be ordered before `slot` and could conclude a same-shaped
fact reads as a producer here.  Suppressing a move on that basis would deny the
search a step it needs; suppressing a *listing* only hides an entry the user
can still type.  The applicable-steps list uses it; `producerMoves` does not.

The judgement is per **occurrence**, never per fact: a second protocol session
contributes its own facts at its own slots, and solving one session's premise
must not retire the other's — a fact stays chasable while any occurrence of it
is still open. -/
def hasProducerAt (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) : Bool :=
  let ctx := readCtx ctx
  ctx.any fun c => match c with
    | .formula (.atom true (.tLt p s)) =>
        s = slot && ctx.any fun c' => match c' with
          | .ruleAt R q =>
              q = p && R.rule.conclusions.any fun fp =>
                !fp.clash F && (matchFactPat fp F []).isSome
          | _ => false
    | _ => false

/-- **The context records a step that concludes `KD t`**, after its definitions: a recorded
conclusion (`conclusionAt`), of a node a chain added or of a source case's derivation
(`FactSourceCase.concluded`).  `ctx` is read as it is given. -/
def kdConcludedIn (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern) : Bool :=
  let concluded := ctx.filterMap fun c => match c with
    | .conclusionAt (.KD u) _ => some u
    | _ => none
  if concluded.isEmpty then false else
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  concluded.any fun u => res u == res t

/-- Whether `producerMoves` chases the reachable fact `F`: a fact-skeleton chased `chaseBound`
times on the path is deferred (`Memo.chaseGate`, which receives `bounded` and `backstops`), an
attacker fact
is chased only when a refinement abstracts it, and a fact whose schema is a last resort is left
to `lastResortMoves`.  A `KU` the criteria's data `D` splits is never chased: its components'
`KU` are logged instead.  A `KD` that a step of the context concludes (`kdConcludedIn`) is no
goal either, as for the attacker facts no source abstracts (`rawAttackerMove?`): the step, or the
source case's derivation that records it, supplies it. -/
def premiseGate (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (F : GFactPattern Sig)
    (next : Supply) (bounded : Bool := true) (backstops : Bool := true) : PremiseGate :=
  let ctx := readCtx ctx
  if (match F with | .KU t => splitsKU registry D ctx t | _ => false) then .split else
  if (match F with | .KD t => kdConcludedIn registry ctx t | _ => false) then .chased else
  match memo.chaseGate F (wide := !registry.theory.constructorStructural) bounded backstops with
  | .chase =>
      if isAttackerFact F && !hasRefinement registry refs ctx F next then .noSource
      else if chasedLast refs F then .lastResort
      else .chase
  | g => g

/-- **The move that chases the occurrence `F` at `slot`** of the expansion: `solvePremise` at
its open position (`openPosition?`), for a premise the search solves by position (`positional`);
otherwise `producer F` at the frontmost occurrence of `F`, and `producerAt F slot` at another. -/
def premiseMove {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) : Reduction Sig :=
  match (if positional refs F then openPosition? ctx F slot else none) with
  | some l => .solvePremise slot l
  | none => if consumedSlot? F (readCtx ctx) == some slot then .producer F else .producerAt F slot

/-- The chase of each reachable fact `premiseGate` chases, frontmost-first, of those the search
tracks (`openPremises`), by `premiseMove`; `.Fr` facts are demoted last (their producer is the
attacker's `fr`, which logs only the built-in `Fresh`).  With `bounded := false` (the tier of the
deferred chases, `deferredMoves`) the function also proposes the facts past `chaseBound`; with
`backstops := false` as well (the last tier, `backstopMoves`) it also proposes the protocol state
facts past `protoChaseBound`. -/
def producerMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) (bounded : Bool := true)
    (backstops : Bool := true) : List (Reduction Sig) :=
  let facts := openPremises registry ctx
  let raw := ctx
  let ctx := readCtx ctx
  let allowed := facts.filter fun (F, _) =>
    premiseGate registry refs D ctx memo F next bounded backstops matches .chase
  let (frFacts, rest) := allowed.partition fun (F, _) =>
    match F with | .Fr _ => true | _ => false
  -- under a carrier with equations, solve protocol state facts first (Tamarin's ranking): they
  -- pin the sessions and their nonces' sorts, which the equation splits need, before the
  -- search follows network inputs into further sessions
  let rest := if registry.theory.constructorStructural then rest
    else (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => true | _ => false)
      ++ (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => false | _ => true)
  (rest ++ frFacts).map fun (F, s) => premiseMove refs raw F s

/-- The number of chases of last-resort schemas that one path takes before the search defers the
others.  The search takes a deferred chase only where it accepts no other move (the tier of the
deferred chases, `deferredMoves`). -/
def lastResortBound : Nat := 1

/-- Is the last-resort fact `F` worth chasing: not a `KU` of a constructor application whose
arguments are all message variables nothing constrains (`unconstrainedMeta`)? -/
def lastResortWorth (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    GFactPattern Sig → Bool :=
  let ctx := readCtx ctx
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  fun F => match F with
    | .KU (.func _ args) => args.any fun a => !unconstrainedMeta defs n fresh a
    | _ => true

/-- Whether `lastResortMoves` chases the fact `F`, whose schema is a last resort, given its
`worth` test.  The gate defers the chase once the path has taken `lastResortBound` such chases,
unless `bounded` is false; otherwise it answers as `premiseGate` does, with `backstops`. -/
def lastResortGate (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (worth : GFactPattern Sig → Bool) (F : GFactPattern Sig) (next : Supply)
    (bounded : Bool := true) (backstops : Bool := true) : PremiseGate :=
  let ctx := readCtx ctx
  if (match F with | .KU t => splitsKU registry D ctx t | _ => false) then .split else
  if bounded && lastResortBound ≤ memo.lastResortChases then .deferred
  else if !worth F then .trivial
  else match memo.chaseGate F (wide := !registry.theory.constructorStructural) bounded backstops
      with
    | .chase => if hasRefinement registry refs ctx F next then .chase else .noSource
    | g => g

/-- `producer F` for the facts whose schema is a last resort (`SourceRefinement.lastResort`),
frontmost-first.  The search takes `lastResortBound` of them per path before it defers the rest.
With `bounded := false` (the tier of the deferred chases) the function proposes the deferred ones
too, and with `backstops := false` (the last tier) also the protocol state facts past
`protoChaseBound`.  `acceptedMoves` proposes these chases only at a node where no other move is
accepted, and the closing suffix never takes them.  So a
search that succeeds without them takes exactly the steps it took before they existed, and one
that fails pays for them only where it would otherwise be stuck.

A `KU` of a constructor application whose arguments are all message variables nothing
constrains is not chased: Tamarin never solves `KU` of such a variable, and splitting the
application would leave only those. -/
def lastResortMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply) (bounded : Bool := true) (backstops : Bool := true) :
    List (Reduction Sig) :=
  let raw := ctx
  let ctx := readCtx ctx
  if bounded && lastResortBound ≤ memo.lastResortChases then [] else
  let worth := lastResortWorth registry ctx
  ((openPremises registry raw).filter fun (F, _) =>
    chasedLast refs F
      && lastResortGate registry refs D ctx memo worth F next bounded backstops matches .chase).map
      fun (F, _) => .producer F

/-! ### Attacker facts no source abstracts, and chains

An attacker fact no source refinement abstracts in the context is solved as Tamarin solves it,
by the rules and by chains (`solvePremise`, `solveChain`, `Theory/Constraint/Solver/Goals.hs`).
A `KU` that is no trivial goal (a message variable nothing constrains, a public name, an
application the criteria split) is solved by the rules that conclude it (`producer`, over the
registry's rules): the construction rule of its head, or a `coerce` of the `KD` of the term.
A `KD` premise of a node is solved by a chain (`solvePremise` on it: a node of `irecv` and the
chain from its conclusion to the premise, `Constraint.chain`), which is then unfolded forward,
one link at a time (`chainStep`).  So `KD` never regresses: a chain is walked from the output
it starts at.  A link of a destructor rule concludes a proper part of the term it reads, so a
chain of such links ends by itself; a link of a theory's deconstruction rule concludes an
application of the term it reads.  Past a bound on such links (`chainDepthBound`), the search
takes them only in its last tier (`backstopMoves`).

These moves come where the search has no other (`rawAttackerMoves`, at the end of
`acceptedMoves`, after the moves for a leaf that is not yet a trace): a search that succeeds without them takes the moves it took before them, and a
model whose sources abstract its attacker facts keeps its plans.  A chain, once the context has
one, is a goal the search solves before every other chase (`chainMoves`), as Tamarin's ranking
puts chain goals first (`smartRanking`).  A chain whose start is a message variable is no goal:
it waits until the variable has a value (`openGoals`). -/

/-- **The chain from conclusion `k` of `#s` to premise `l` of `#t` is unfolded**: the context has
the edge that ends it, or an edge from its start into a premise of a step `#d` and the chain from
that step's conclusion to the same end (`chainStep`'s cases). -/
def chainUnfolded (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    Bool :=
  ctx.contains (.edge s k t l) || ctx.any fun c => match c with
    | .edge s' k' d _ => s' == s && k' == k && ctx.contains (.chain d 0 t l)
    | _ => false

/-- The chains of the context that are not unfolded, by their positions. -/
def openChains (ctx : Ctx Sig) : List (TimeMetaId × Nat × TimeMetaId × Nat) :=
  ctx.filterMap fun c => match c with
    | .chain s k t l => if chainUnfolded ctx s k t l then none else some (s, k, t, l)
    | _ => none

/-- **The step of the class of `#s`**, as the solved check reads a leaf's steps
(`SolvedForm.View.stepAt`): the first node of the context, in its order, at a slot of the class of
`#s` under the expansion's equations of slots, with its slot. -/
def classNode? (ctx : Ctx Sig) (s : TimeMetaId) : Option (TimeMetaId × Node Sig) :=
  let cls := slotClasses (readCtx ctx)
  (ctx.filterMap fun c => match c with
    | .node t n => some (t, n)
    | _ => none).find? fun x => classRep cls x.1.val == classRep cls s.val

/-- **The variables a leaf sorts public**: the metavariables its definitions `defs` leave open
that a condition `isConst` of the context is on, in order. -/
def publicVars (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (ctx : Ctx Sig) :
    List Nat :=
  (ctx.filterMap fun c => match c with
    | .termCondition (.isConst p) => match resolveN defs n p with
        | .metaVar m => some m.val
        | _ => none
    | _ => none).eraseDups.mergeSort

/-- **The start of a chain**: the term of the `KD` conclusion `k` of the step of the class of
`#s` (`classNode?`). -/
def chainStart? (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) : Option Sig.GTermPattern :=
  match (classNode? ctx s).bind (·.2.conclusion? k) with
  | some (.KD a) => some a
  | _ => none

/-- **The message variable a chain waits at**: its start, after the context's definitions, when
that is a metavariable the context sorts neither fresh nor public (`freshMetasR`, `publicVars`).
Tamarin does not extend such a chain, nor count it as an open goal: it waits until the variable
has a value (`openGoals`).  The search reads it as the solved check reads a chain
(`SolvedForm.chainSettled`): at the step of the class of the chain's start, and with the sorts
the check reads. -/
def chainWaitsAt? (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) :
    Option TermMetaId :=
  match chainStart? ctx s k with
  | some a =>
      let rc := readCtx ctx
      let defs := ctxDefs registry.theory rc
      let n := defs.length + 1
      match resolveN defs n a with
      | .metaVar m =>
          if (freshMetasR defs n rc).contains m || (publicVars defs n rc).contains m.val then none
          else some m
      | _ => none
  | none => none

/-- **The rule is a destructor rule**: a deconstruction rule (`DeconstructionFirst.destruction?`)
whose conclusion is a proper subterm of its `KD` premise, a pattern over symbols at which the
carrier normalizes argument-wise (`GTheory.splitsAt`).  The rules of a destructor equation are
(`AttackerRules.kdRulesOf`: of `sdec(senc(m, k), k) = m`, of `fst(<x, y>) = x`, of a model's own
equation, the rules below the root of its argument too), over the carrier of a model the frontend
generates: the right-hand side of such an equation is a variable of an argument, and its
arguments are over those symbols (but for the symbols of a model's ground equations, at which
the carrier normalizes).  The deconstruction rules at a symbol of an equational builtin are
not: a theory deconstruction rule (`AttackerRules.kdTheoryRule`) concludes an application of the
term it reads, and the `KD` premise of the union deconstruction (`AttackerRules.kdUnionRule`) is
a union.  The test reads the rule's shape, and no name.

A step of a destructor rule in a chain concludes less than it reads.  `chainStep` unifies the
rule's `KD` premise with the chain's start (`unifyTerm`), argument by argument at these symbols.
So the step's conclusion is a proper part of the start, or, where the start has a metavariable
or an application of another symbol in the place of an application of the premise, the rule's
conclusion over new metavariables: for a right-hand side that is a variable, a new message
variable, at which the chain waits (`chainWaitsAt?`). -/
def destructorRule (T : GTheory Sig) (r : GProtocolRule Sig) : Bool :=
  match DeconstructionFirst.destruction? r with
  | some (carrier, _, ρ) =>
      ρ != carrier && ρ.occursIn carrier && carrier.argwiseAlongCert T.splitsAt
  | none => false

/-- The most steps of a theory's deconstruction rules that the search takes of the chains toward
one premise: a loop backstop.  Such a step (`AttackerRules.kdTheoryRule`: `d_exp_0`, `d_xor_0`)
reads any term `x` and concludes the application of its symbol to it, so a chain through such
rules goes on from a term no smaller than its start, `x^?y`, `(x^?y)^?z`, …, and need not end;
the union deconstruction (`AttackerRules.kdUnionRule`), whose `KD` premise is equated with the
chain's start as a whole, is counted with them.  Tamarin excludes such steps by its normal-form
conditions (`forbiddenEdge`, and rule instances in normal form).  A model with normal deduction
among its criteria has them as forbidden patterns, which close such a step; for any other model
over a theory with deconstruction rules, the search defers the next step of a chain that has taken
this many of them: it takes the step in its last tier (`backstopMoves`), which it consults only
where no other tier offers a move.  The step costs fuel.

A step of a destructor rule (`destructorRule`) is not counted: it concludes a proper part of the
term it reads, or a new message variable, at which the chain waits, so a chain of such steps ends
by itself, however deep a message nests its parts. -/
def chainDepthBound : Nat := 3

/-- The steps the context has taken of the chains toward premise `l` of `#t` that count toward
`chainDepthBound`: its chains to that premise that start at a step of a deconstruction rule that
is no destructor rule (`destructorRule`).  The chain of `solvePremise` starts at a step of
`irecv`, and each chain of `chainStep` at the step it added, the first node at its slot. -/
def chainDepth (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) : Nat :=
  ctx.countP fun c => match c with
    | .chain s _ t' l' =>
        t' == t && l' == l && match (nodesAt ctx s).head? with
          | some n =>
              n.rule.rule.isDeconstruction && !destructorRule registry.theory n.rule.rule
          | none => false
    | _ => false

/-- **The chain goals**, Tamarin's first-ranked goals: for each chain of the context not unfolded,
the `Out` premise of the receiving node it starts at, while no edge solves it (`solvePremise`,
which Tamarin takes with the `KD` premise), else the chain's first link (`chainStep`).  The
function proposes no move for a chain in two cases, and the chain stays open:
* the chain waits at a message variable;
* with `backstops` (every tier but the last), the chains toward the chain's end have taken
  `chainDepthBound` steps of a theory's deconstruction rules (`chainDepth`, which counts no step
  of a destructor rule). -/
def chainMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (backstops : Bool := true) :
    List (Reduction Sig) :=
  (openChains ctx).filterMap fun (s, k, t, l) =>
    let out := ((nodesAt ctx s).head?).bind fun n =>
      if n.rule = AttackerRules.irecv Sig then
        match n.premise? 0 with
        | some P => if openPosition? ctx P s == some 0 then some P else none
        | none => none
      else none
    if out.isSome then some (.solvePremise s 0)
    else if (chainWaitsAt? registry ctx s k).isSome
        || (backstops && chainDepthBound ≤ chainDepth registry ctx t l)
    then none
    else some (.chainStep s k t l)

/-- **The move for an attacker fact no source abstracts**, the occurrence `F` at `slot` of the
open premises, if it is a goal: a `KD` premise of a node, by the chain to it (`solvePremise` at
its open position); a `KU` that is no trivial goal and that no step of the context concludes, by
the rules that conclude it (`premiseMove`, a `producer` over the registry's rules).  A `KD` that
a step of the context concludes, after the definitions, is no goal either. -/
def rawAttackerMove? (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) :
    Option (Reduction Sig) :=
  let rc := readCtx ctx
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  let res := resolveN defs n
  -- a step of the context concludes the `KD` or the `KU` of the term
  let concluded := fun (kd : Bool) (t : Sig.GTermPattern) => rc.any fun c => match c with
    | .conclusionAt (.KD u) _ => kd && res u == res t
    | .conclusionAt (.KU u) _ => !kd && res u == res t
    | _ => false
  match F with
  | .KD t => if concluded true t then none else (openPosition? ctx F slot).map (.solvePremise slot ·)
  | .KU t =>
      if unconstrainedMeta defs n (freshMetasR defs n rc) t || publicName defs n t
        || splitsKU registry D rc t || concluded false t then none
      else
        match res t with
        | .concrete (.const _) => none
        | _ => some (premiseMove refs ctx F slot)
  | _ => none

/-- The number of chases by the rules, of `KU` facts that no source abstracts, that one path takes
before the search defers the others: a loop backstop.  Each such chase can add a construction step
whose arguments' `KU` are goals in turn, or a `coerce` whose chain starts at an output whose sending
step has premises of its own.  On the raw sources of a model over xor, a failing search grows with
the fuel like 2 to the power of a quarter of it.  The models whose attacker facts no source
abstracts need two such chases on a path.  The search takes a chase past the bound in its last
tier (`backstopMoves`), which it consults only where no other tier offers a move.  The chase costs
fuel. -/
def rawChaseBound : Nat := 3

/-- **A `KU t` in the state at `slot`, by the source table**: logging it (`kuLog`) where an entry
of the table applies to the logged `KU t` at the new slot, whose `solveAction` then takes the
entry's cases (`originMove?`), as Tamarin solves a `KU` premise as a `KU` goal by its sources.
`some none` where the context logs `KU t` before `slot` already, at a step it has or that an entry
applies to: that logging is the goal, and the fact needs no chase of its own; `none` where the
table has no entry for it, and the fact is chased by the rules. -/
def tableKuLog? (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (slot : TimeMetaId) : Option (Option (Reduction Sig)) :=
  if D.table.isEmpty then none else
  let rc := readCtx ctx
  if rc.any (fun c => match c with
      | .formula (.atom true (.action (.KU t') p)) =>
          t' == t && rc.contains (.ltIdx p slot) && (hasRuleAt rc p
            || (tableSolveActionCases? registry D.table next ctx p (.KU t)).isSome)
      | _ => false) then some none else
  let r := Reduction.kuLog t slot
  match checkReductionFrom registry [] next ctx r with
  | some [c] =>
      if (tableSolveActionCases? registry D.table c.1 c.2 ⟨next.slot⟩ (.KU t)).isSome
      then some (some r) else none
  | _ => none

/-- **The split before a `KU t` is chased by the rules**: `variants t t`, where `t` is, after
the context's definitions, an application of a symbol with a table of variants in the carrier
(`GTheory.variants`) that no irreducible pattern of the context denotes (`sameValue`) and that
the table does not leave one case by the sorts of its arguments (`oneCase`), and that the path
has not split yet (`Memo.variantSplit`).

The rules that conclude `KU` read the head of `t`: a construction rule concludes an application
of its symbol, and a `coerce` the `KD` of `t`, from a chain that ends at a term of `t`'s head.
An application at a symbol the carrier does not normalize argument-wise stands for every normal
form of its instances: `Y^~x`, with `Y` a message the attacker sends, is `DH-neutral` where `Y`
is, and an exponentiation of the base of `Y` where that is one.  So every rule may conclude it,
and a chase of it by the rules has a case for each, most of them for terms that are no instance
of `t`.  Tamarin's `KU` goal is a term in normal form: the rule instance that brought it is a
variant of its rule, one per shape (N1).  The split gives `t` its shapes first, each as a case:
the cases where it rewrites say to what (`DH-neutral`, a part of an argument), and those where
it keeps its symbol mark it irreducible (`Constraint.irreducible`), against which the leaf test
closes at once the cases of the rules whose conclusion never has its head
(`irreducibleClash`). -/
def kuSplit? (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (t : Sig.GTermPattern) : Option (Reduction Sig) :=
  let T := registry.theory
  if T.variants.isEmpty || memo.variantSplit.any (·.1 == t) then none else
  let rc := readCtx ctx
  let defs := ctxDefs T rc
  let n := defs.length + 1
  let res := resolveN defs n
  match res t with
  | .func f args =>
      if (variantsOf T f args.length).isNone
          || (irreducibles rc).any (fun p => match p with
              | .func _ _ => sameValue T (res t) (res p)
              | _ => false)
          || oneCase T (closeUnderDefs defs n (atomMetas rc)) f args
      then none
      else some (.variants t t)
  | _ => none

/-- **The moves for the attacker facts no source abstracts** (`rawAttackerMove?`), at the open
premises whose gate says so (`premiseGate`: no refinement engages, and the chase is not
deferred, or `bounded` is false); and at those whose last-resort schema the search leaves as
trivial, a `KU` of an application, which is a goal to Tamarin as to the solved check.  The search
chases a `KU` so at most `rawChaseBound` times on a path, unless `backstops` is false (the last
tier, `backstopMoves`); it always chases a `KD` premise, which a chase of a `KU` leads to.  Where
the `KU` is of an application with a table of variants, the function splits it on them first
(`kuSplit?`).  Where an entry of the source table applies to a `KU`, the function logs the `KU`
instead, and the entry solves it (`tableKuLog?`).  `next` is the supply of `ctx`, which the gates
read. -/
def rawAttackerMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply)
    (bounded : Bool := true) (backstops : Bool := true) : List (Reduction Sig) :=
  let worth := lastResortWorth registry ctx
  let rawBounded := backstops && rawChaseBound ≤ memo.rawChases
  (openPremises registry ctx).filterMap fun (F, s) =>
    if rawBounded && (match F with | .KU _ => true | _ => false) then none else
    let goal := match premiseGate registry refs D ctx memo F next bounded backstops with
      | .noSource => true
      | .lastResort =>
          (lastResortGate registry refs D ctx memo worth F next bounded backstops matches .trivial)
      | _ => false
    if !goal then none else
    match rawAttackerMove? registry refs D ctx F s, F with
    | some r, .KU t =>
        match kuSplit? registry ctx memo t with
        | some split => some split
        | none => (tableKuLog? registry D next ctx t s).getD (some r)
    | r?, _ => r?

/-- Rename every metavariable of `F` except `keep` to a fresh one at `off` and above: the
chain top that `consumerCollide` matches consumed facts against. -/
def generalizeExcept (keep : TermMetaId) (off : Nat) (F : GFactPattern Sig) : GFactPattern Sig :=
  let others := (F.metas.filter (· ≠ keep)).eraseDups
  F.subst fun m =>
    if m = keep then .metaVar m
    else match others.findIdx? (· == m) with
      | some i => .metaVar ⟨off + i⟩
      | none => .metaVar m

/-- `F` with every argument that is an application of a function symbol replaced by a new
metavariable, above `off` and above the names a chase gives a rule's unbound parameters
(`chaseLevelF`).  A lineage certificate reads a fact pattern below argument-wise symbols only
(`certFactGate`), and the collision of two consumers asks nothing of the other arguments. -/
def generalizeApplications (registry : GRuleRegistry Sig) (off : Nat) :
    GFactPattern Sig → GFactPattern Sig
  | .ProtoFact f as =>
      let base := off + registry.rules.foldl (fun k lr => max k (Node.paramCeil lr)) 0
      .ProtoFact f (as.zipIdx.map fun (a, i) => match a with
        | .func _ _ => .metaVar ⟨base + i⟩
        | a => a)
  | F => F

/-- `consumerCollide` for two consumed (`premiseAt`) instances of one linear fact, at
distinct slots, whose lineage bottoms at a fresh name they share.  Skipped for
constructor-structural carriers (free, or destructor equations only), where `chainUnique`
reads the nonce off the actions directly.

With `substituted`, the context has its definitions substituted (`substitutionMove?`), so an
argument of a consumed fact may be the application a metavariable was defined as, `'g'^~x` for
`?X`, where the fact as the step consumed it had the metavariable.  The lineage is then that of
the fact with such arguments as metavariables again (`generalizeApplications`).  The chain's
metavariables are named from the supply `next` of the context up. -/
def consumerCollideMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (next : Supply)
    (substituted : Bool := false) : List (Reduction Sig) :=
  if registry.theory.constructorStructural then [] else
  let prems := (readCtx ctx).filterMap fun c => match c with
    | .premiseAt F s => if F.isLinear then some (F, s) else none
    | _ => none
  let off := next.term
  -- the two consumed facts must already share a metavariable at one argument position:
  -- the collision needs a common nonce, and this keeps the chain search off most nodes
  let args : GFactPattern Sig → List Sig.GTermPattern := fun F => match F with
    | .ProtoFact _ as => as
    | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  let sharesMeta := fun (F G : GFactPattern Sig) =>
    (List.zip (args F) (args G)).any fun (p, q) => match p, q with
      | .metaVar a, .metaVar b => a == b
      | _, _ => false
  let found := prems.filterMap fun (F, s) =>
    if prems.any (fun (G, t) => t ≠ s && G.sameHead F && sharesMeta F G) then
      let F := if substituted then generalizeApplications registry off F else F
      (factChainToFr registry F off 8).map fun (mval, tail) =>
        let top := generalizeExcept ⟨mval⟩ off F
        ((mval, top), Reduction.consumerCollide (.metaVar ⟨mval⟩)
          (top :: buildChainF registry off top tail) off)
    else none
  (dedupFirst found).map (·.2)

/-- `splitEq a b` for two fresh-sorted metavariables of an equation the open comparison
cannot settle, not yet known equal or distinct: a binary counterpart of Tamarin's split on
the unifiers of an equation between terms over nonces (used when `splitAtoms` has too
many nonces).  Only an equation whose sides are fully resolved to fresh names qualifies,
so a split happens once both sides are known.  So does a sort condition on a term of a group
the carrier records whose metavariables are all fresh names, `~a·~b·~c⁻¹` or
`~a ⊕ <~b, ~c> ⊕ <~d, ~e>` sorted fresh: it is a name only where some of them are one, and where
they are pairwise distinct the closers refute it (`atomDistinctClash`).  Skipped for
constructor-structural carriers (free, or destructor equations only), where equations decompose
instead. -/
def splitEqMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if registry.theory.constructorStructural then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let neqs := negEqs ctx
  let decided := fun (a b : TermMetaId) =>
    decide (resolveN defs n (.metaVar a) = resolveN defs n (.metaVar b))
      || knownDistinct defs n neqs a b
  let pairsOf := fun (ms : List TermMetaId) =>
    ms.flatMap fun a => (ms.filter (fun b => a.val < b.val && !decided a b)).map fun b => (a, b)
  let pairs := (ctxEqPairs registry.theory ctx).flatMap fun (l, r) =>
    let l' := resolveN defs n l
    let r' := resolveN defs n r
    let ms := (l'.metas ++ r'.metas).eraseDups
    if openEq registry.theory l' r' || !(ms.all (fresh.contains ·))
        || l'.freshCeil != 0 || r'.freshCeil != 0 then []
    else pairsOf ms
  let sorted := (sortConds ctx).flatMap fun c =>
    let p := resolveN defs n (condPattern c)
    let ms := p.metas.eraseDups
    if !registry.theory.groups.any (groupShaped · p) || !(ms.all (fresh.contains ·))
        || p.freshCeil != 0 then []
    else pairsOf ms
  (pairs ++ sorted).eraseDups.map fun (a, b) => .splitEq a b

/-- The most nonces `splitAtoms` splits an equation on (its cases grow as the Bell numbers;
beyond this the binary `splitEq` takes over). -/
def maxSplitAtoms : Nat := 6

/-- `splitAtoms l r` for each equation of the context whose sides, after substituting the
definitions, are over fresh-sorted metavariables only (at most `maxSplitAtoms`) and still
differ under the open comparison. -/
def splitAtomsMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if registry.theory.constructorStructural then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let eqs := (ctxEqPairs registry.theory ctx).filter fun (l, r) =>
    let l' := resolveN defs n l
    let r' := resolveN defs n r
    let ms := (l'.metas ++ r'.metas).eraseDups
    !(openEq registry.theory l' r' || !(ms.all (fresh.contains ·))
        || decide (maxSplitAtoms < ms.length) || l'.freshCeil != 0 || r'.freshCeil != 0)
  eqs.eraseDups.map fun (l, r) => .splitAtoms l r

/-- The move is not on what a sending step that `inLog` added already solved: the chase of an
`In t` it sent, or the origin of its `K t`. -/
def notSent (memo : Memo Sig) : Reduction Sig → Bool
  | .producer (.In t) => !memo.inLogged.any (·.1 == t)
  | .solveAction s (.K _) => !memo.inLogSlots.contains s
  | _ => true

/-- The **chase** moves, in priority order.  **The ranking is this
concatenation** — reorder the lines to experiment.  The saturation families
(`freshUnique`/`chainUnique`/`nodeEq`/`decomposeTermEq`/
`rewriteObserved`) are NOT chase moves: applied blindly they feed each other
(each rewrite spawns new pair-equations spawning new rewrites), so they live
in the closing-suffix pipeline below, mirroring the hand plans'
discipline; the collisions among them are also taken before any chase move, where they end
(`collisionMoves`).  The chases of last-resort schemas are not among them (`lastResortMoves`).

The order:
* a `⊥` of the context first, closed by its instance with no binding (`falsumMoves`): it has no
  case, so it is an immediate win, as Tamarin's contradiction `FormulasFalse` closes the system
  before any goal;
* then the chain goals (`chainMoves`), as Tamarin ranks them;
* then formula moves: Tamarin's simplifier splits conjunctions and opens existentials at once,
  and ranks a disjunction right after the chain goals;
* then the goal's own constraints: the action goals (their origins), a `KU` of a fresh
  value among them (`kuDiscipline`), then the premises (`producer`);
* then the other origins on `KU`;
* then the moves on what instances added;
* last, the disjunctions instances left whose split genuinely branches (`deferSplit`).
Within each class, moves come in context order, newest first.

This is not yet Tamarin's smart ranking (`smartRanking` in
`Theory/Constraint/Solver/ProofMethod.hs`), which sorts goals by class (`sortDecisionTree`):
chain goals, disjunctions, the protocol's premises, its action goals, `In` premises, then the
`KU` goals, a fresh value's among the first; and by age, oldest first, only within a class.  In
Tamarin every constraint-solving step is complete, so the order of goals can change only the
size of a proof and whether the search terminates, never whether a proof exists.  A goal that
this search proves under one order but not under another therefore shows that its sources or
closers are still incomplete on the path the other order takes.  The departures below are
temporary workarounds for that incompleteness, not design choices; the ranking is to be
re-evaluated, and ideally returned to Tamarin's order, once the completeness work (exact
sources, chain goals, a solved-form theorem) lands.  Measured on the corpus's certified goals,
each departure undone on its own (step counts of the synthesized plans; for a failure, where
measured, the dead end its report names, `SearchGoals`):
* **A fresh value's `KU` with the action goals, before the premises.**  In Tamarin's position,
  after the protocol's and the `In` premises and before the other `KU` goals, nothing fails,
  but the guided nonce-secrecy leaves of `TacticShowcase` grow from 22 and 21 steps to 36 and
  53, a `certify_leaf` leaf of `InteractiveRefutation` from 56 to 141, and `secrecy_KU` from 52
  to 56.
  After every premise, `KU` premises included, as this search ranked it before,
  `secrecy_KU_ordered` fails, at the chase bound on the `Fr` of a third `initA`, and so does
  `secrecy_KU_ordered_honest`: at the last-resort bound on `KU(h(n))` with `secrecy_KU` seeded,
  at the chase bound without; `secrecy_KU` grows from 52 to 91 and `Equalities.secrecy_KU_eq`
  from 55 to 92.  (These failures were first recorded as a missing source for `KU` of a public
  name; that was the earlier report, which named any attacker fact without a source.  `KU` of a
  public name is a trivial goal, as in Tamarin, and the dead ends are the search's bounds.)
* **The action goals before the protocol's premises.**  With the protocol's premises first
  nothing fails; the first guided nonce-secrecy leaf grows from 22 to 36 steps, DH's
  `iAgreementInit_base` from 89 to 90 and `iAgreementResp_base` from 116 to 117.  With every
  premise first, `KU` premises included, `secrecy_KU_ordered` and `secrecy_KU_ordered_honest`
  fail too, the other guided leaf grows from 21 to 53, `iAgreementInit_base` to 94 and
  `iAgreementResp_base` to 121.
* **Moves on what instances added after the other origins on `KU`, and newest first within a
  class.**  Without the tier nothing fails, but `secrecy_KU_ordered_honest` grows from 27 to 51
  steps (the responder's agreement with `first_message_KU` seeded shrinks from 27 to 25).  Oldest
  first within each class, as Tamarin orders by age, `secrecy_KU_ordered` and
  `secrecy_KU_ordered_honest` fail, with and without `secrecy_KU` seeded, at the last-resort
  bound on `KU(h(n))`, the hashed nonce, and the others grow:
  `iAgreementInit_base` from 89 to 115, `iAgreementResp_base` from 116 to 124, `secrecy_KU` from
  52 to 83, the guided leaves from 22 and 21 to 46 and 49 (nonce secrecy shrinks from 88 to 84).
* **A disjunction an instance left that genuinely branches split last.**  Split right after the
  chain goals, as Tamarin ranks it, nothing fails, but the responder's agreement with
  `first_message_KU` seeded grows from 27 steps to 53: a split taken early is paid for once per
  branch by every later step.
With Tamarin's order for the premises, the action goals and the `KU` goals at once, nothing
fails, and the plans are those of the first item's Tamarin position, except DH's two injective
agreements, one step larger each. -/
def chaseMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) : List (Reduction Sig) :=
  -- a disjunction an instance left that genuinely branches waits (`deferSplit`)
  let (late, early) := (formulaMoves ctx memo).partition (deferSplit registry next ctx memo)
  -- origins on `KU` as Tamarin ranks them (`kuDiscipline`)
  let (origins, freshKU, kuOrigins) :=
    kuDiscipline registry ctx
      (actionOriginMoves (kuSettled registry D ctx) ctx (kdForbidden D)
        (tableApplies := fun t s =>
          (tableSolveActionCases? registry D.table next ctx s (.KU t)).isSome))
  let main :=
    origins
    ++ freshKU
    -- under a carrier with equations the leaf closers substitute equations themselves, so a
    -- renaming copy of a fact would only be chased again; so would one along the two names of a
    -- merged step's parameter, and so would the copy of a fact the path has explained
    ++ rewriteFactMoves ctx (renames := registry.theory.constructorStructural)
      (ρ := if registry.theory.constructorStructural then mergeRenaming registry ctx else [])
      (explained := memo.explained ctx)
    ++ producerMoves registry refs D ctx memo next
  let main := main.filter (notSent memo)
  -- moves on what an instance led to come after the goal's own
  let (derivedMoves, goalMoves) := main.partition (memo.derivedTarget ctx)
  falsumMoves ctx ++ chainMoves registry ctx ++ early ++ goalMoves ++ kuOrigins ++ derivedMoves
    ++ late

/-- The context has taken no step yet: it holds the goal's own constraints (observations,
formulas, term conditions) and nothing a protocol or attacker step added. -/
def beforeFirstStep (ctx : Ctx Sig) : Bool :=
  let ctx := readCtx ctx
  ctx.all fun c => match c with
    | .formula _ | .termCondition _ => true
    | _ => false

/-- **The goal's equations, solved first.**  Before the first step, the equations of the
context — its antecedent's `s = t`, and those the negated consequent or an instance adds —
are applied to its observations, as Tamarin's simplifier solves the equations of a constraint
system by unification and substitutes the unifier before it solves any goal: an equation
between same-headed constructor applications is decomposed (`decomposeTermEq`), and an
observation is rewritten along an equation that defines a metavariable (one of `ctxDefs`,
which are acyclic), toward the definition (`rewriteObserved`).  A context without equations,
or past its first step, has none of these moves. -/
def equationMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if !beforeFirstStep ctx then [] else
  let eqs := eqTermList ctx
  if eqs.isEmpty then [] else
  let defs := ctxDefs registry.theory ctx
  let rewrites := (observedList ctx).flatMap fun (A, _) =>
    eqs.filterMap fun (a, b) =>
      let defines := fun (p q : Sig.GTermPattern) => match p with
        | .metaVar m => defs.contains (m, q)
        | _ => false
      let oriented : Option (Sig.GTermPattern × Sig.GTermPattern) :=
        if defines a b then some (a, b) else if defines b a then some (b, a) else none
      match oriented with
      | some (src, dst) =>
          if A.replaceP src dst ≠ A then some (.rewriteObserved A src dst) else none
      | none => none
  decomposeTermEqMoves ctx ++ rewrites

/-! ## Equations solved by the variants of a symbol

An equation that the closers neither refute nor solve, and whose side is an application of a
symbol with a table of variants in the carrier (`GTheory.variants`; Diffie–Hellman's
exponentiation), is solved as Tamarin solves it: by the variants of the application, with the
normal-form condition (`Reduction.variants`), and then by decomposing an equation between two
irreducible applications of one symbol (`Reduction.irreducibleEq`).  An equation that no table
reaches (Diffie–Hellman's between exponents: `mult`, `inv`, `one`) is one for the group the
carrier records (below).

The moves are proposed where the search has no other move (`acceptedMoves`), so a search that
finds a proof without them takes the steps it took before, and a carrier without tables gets
none. -/

/-- The irreducible pattern of the context that `t` denotes, after the definitions `res`. -/
def irreducibleCover (T : GTheory Sig) (irrs : List Sig.GTermPattern)
    (res : Sig.GTermPattern → Sig.GTermPattern) (t : Sig.GTermPattern) :
    Option Sig.GTermPattern :=
  irrs.find? fun p => match p with
    | .func _ _ => sameValue T (res t) (res p)
    | _ => false

/-- **The moves on the equations the variants solve**: for every equation of the context
(`ctxEqPairs`) whose sides the definitions and the open comparison do not equate,
`irreducibleEq` when both sides denote irreducible applications of one symbol, and otherwise
`variants` on each side that resolves to an
application with a table of variants that no irreducible pattern covers yet, once per path and
side (`Memo.variantSplit`).  None under a carrier without tables. -/
def variantEquationMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig) :=
  let T := registry.theory
  if T.variants.isEmpty then [] else
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    let res := resolveN defs n
    let irrs := irreducibles ctx
    let hasTable : Sig.GTermPattern → Bool := fun t => match res t with
      | .func g as => (variantsOf T g as.length).isSome
      | _ => false
    let pending := (ctxEqPairs T ctx).eraseDups.filter fun (l, r) =>
      !(res l == res r || openEq T (res l) (res r))
    let decompositions := pending.filterMap fun (l, r) =>
      match irreducibleCover T irrs res l, irreducibleCover T irrs res r with
      | some (.func f as), some (.func g bs) =>
          if f == g && as.length == bs.length then
            some (Reduction.irreducibleEq l r (.func f as) (.func g bs))
          else none
      | _, _ => none
    let splits := pending.flatMap fun (l, r) =>
      (if hasTable l && (irreducibleCover T irrs res l).isNone
          && !memo.variantSplit.contains (l, r)
        then [Reduction.variants l r] else [])
      ++ (if hasTable r && (irreducibleCover T irrs res r).isNone
          && !memo.variantSplit.contains (r, l)
        then [Reduction.variants r l] else [])
    decompositions ++ splits

/-! ## Terms the variants of a symbol evaluate

An equation that defines a metavariable is solved, for the moves above: its sides are one term
once the definition is substituted.  Two constraints still ask what the normal form of a term is,
when it is an application of a symbol with a table of variants:

* a **sort condition**: `~x` with `~x = ('g'^~a)^?y`, the end of a chain of deconstruction steps
  equated with a fresh name (the search keeps such an equation unsubstituted, `substitutable`);
  or the condition on the application itself, `isFresh(('g'^~a)^?y)`, where a source case
  instantiates a rule's fresh parameter with it.  No closer decides an application with a
  variable in it;
* a **normal-form condition** whose pattern mentions a metavariable so defined:
  `irreducible (?b^?e)` with `?b = ('g'^~a)^~c`, where a split on the variants of an
  exponentiation named an argument that need not be a normal form.  The test on irreducible
  applications (`rewritingVariant`) asks whether `?b` is an irreducible exponentiation, and the
  context does not say.

The move is the split that replaces what asks: the definition (`Reduction.defVariants`), after
which the metavariable is defined by a variant's result, an irreducible application, a part of
an argument or a constant; or the sort condition on an application (`Reduction.sortVariants`),
after which the result is sorted.  The closers and the moves above then read that.  Tamarin's
sorted unification and its normal-form condition N1 leave neither question open; its solver also
rejects a chain whose end cannot be what it is unified with (`hasImpossibleChain`).

It is proposed where the search has no move on an equation (`acceptedMoves`), so a search that
finds a proof without it takes the steps it took before, and a carrier without tables gets
none.  It ends: a case has the constraint no more, and what it names instead are arguments of
the application. -/

/-- `ms`, with the metavariables the definitions `defs` rename them to, link by link. -/
def renamedTo (defs : List (TermMetaId × Sig.GTermPattern)) :
    Nat → List TermMetaId → List TermMetaId
  | 0, ms => ms
  | k + 1, ms =>
      let more := (ms.filterMap fun m => match defsSubst defs m with
        | .metaVar m' => if ms.contains m' then none else some m'
        | _ => none).eraseDups
      if more.isEmpty then ms else renamedTo defs k (ms ++ more)

/-- **The terms to evaluate**: an application `t` that resolves to one of a symbol with a table
of variants, and to no irreducible pattern of the context as that resolves, where

* the context records the equation of a metavariable `?x` with `t`, which is its definition
  (`ctxDefs`), and asks for the normal form of `?x`: it sorts `?x` (the expansion's sort
  conditions, `atomMetas`), or an irreducible pattern mentions it, or a metavariable of either
  kind is renamed to it (`renamedTo`): `defVariants x t`;
* or the context records a sort condition `c` on `t`: `sortVariants c`.

A definition by an irreducible application is evaluated, and so is a sorted one.  An irreducible
pattern that denotes the same term only modulo the theory, `exp('g', ?z)` with `?z = ?y·~c` next
to `?x = exp(exp('g', ?y), ~c)`, does not make it one: the closers compare patterns as they
stand.  None under a carrier without tables. -/
def evaluationMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let T := registry.theory
  if T.variants.isEmpty then [] else
    let defs := ctxDefs T ctx
    let res := resolveN defs (defs.length + 1)
    let irrs := irreducibles ctx
    let rirrs := irrs.map res
    let tabled : Sig.GTermPattern → Bool := fun t => match t, res t with
      | .func _ _, .func g as =>
          (variantsOf T g as.length).isSome && !rirrs.contains (.func g as)
      | _, _ => false
    let asked := renamedTo defs defs.length
      (atomMetas (readCtx ctx) ++ irrs.flatMap (·.metas)).eraseDups
    let definitions := defs.reverse.filterMap fun (x, t) =>
      if tabled t && asked.contains x && ctx.any (isEquationOf t (.metaVar x)) then
        some (Reduction.defVariants x t)
      else none
    let sorts := ((sortConds ctx).eraseDups.filter fun c => tabled (condPattern c)).map
      Reduction.sortVariants
    definitions ++ sorts

/-- **The term the search evaluates**, with its cases: among the moves of `evaluationMoves` the
checker accepts, the one with the fewest cases (the first of those).  A case replaces a
constraint, so the progress test does not apply; every case differs from the context, which has
the constraint.  A case the syntactic closer closes is pruned, as every reduction's is
(`prunedCases`).  `next` is the supply of `ctx`. -/
def evaluationMove? (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (evaluationMoves registry ctx).foldl (init := none) fun best r =>
    match prunedCases registry refs next ctx r with
    | some cases =>
        match best with
        | some (_, least) => if cases.length < least.length then some (r, cases) else best
        | none => some (r, cases)
    | none => best

/-! ## Equations solved in a group

An equation that the variants leave between the arguments of two irreducible exponentiations is
an equation between exponents: `?E·~y = ?F·~x`, from the keys `X^~y` and `Y^~x` of two parties.
Where a metavariable occurs in it once, at the level of a group the carrier records
(`GTheory.groups`: Diffie–Hellman's exponents, xor's sums), with coefficient `1` or `-1`, the
equation is solved for it (`Reduction.solveFor`): the equation is replaced by the definition,
which the substitution then applies.  Tamarin unifies such an equation modulo AC after its
variants; in a group the unifier is one definition.  Under xor the equation is one between two
sums, `?m ⊕ ~k = ~n ⊕ ~k` from a ciphertext read by the pattern `m ⊕ k`, and a coefficient is a
multiplicity modulo 2.

The solution is the normalizer's: `t` is the normal form of `?x · r · l⁻¹` (`normPat`), from which
`?x` cancels exactly when its coefficient in `l · r⁻¹` is `1`, and that of `?x · l · r⁻¹` for
`-1`, with the equation named the other way round.  A coefficient of another size, or an
occurrence of `?x` inside an application of another symbol, leaves `?x` in both: no move.  The
equations taken are those of the context with a side headed by a symbol of the group that are not
already a definition of an unsorted metavariable; the metavariable solved for is the newest such
one.

**Sorted metavariables.**  A metavariable with a sort condition (`~x`, `$A`), or one the
context's definitions identify with such a metavariable, is never solved for: it would be defined
as a product, which a fresh or public name is not, as `unifyTerm` keeps a sorted parameter's
equation with an application and `substitutable` keeps such a definition unsubstituted; that
equation, `~z = ?e·~y`, is solved for `?e` instead.  An equation whose only metavariables of
coefficient `±1` are sorted stays as it is, for the closers and the leaf tactics (`~z = ~x·~y`
has no solution, which the coefficients of the Diffie–Hellman group's lemma set show), or for the
split on the ways to identify its nonces (`splitAtoms`) when every metavariable in it is a fresh
name.

The case replaces an equation of the context, so it is not `newStuff ++ ctx` and the progress test
does not apply: the move is taken by a test of its own, that the case differs from the context.
It is proposed where the search has no other move, before the variants (`acceptedMoves`), so a
search that finds a proof without it takes the steps it took before, and a carrier without
groups gets none. -/

/-- The pattern is an application of a symbol of the group. -/
def groupHeaded (G : SymbolGroup Sig.toGTermSignature) : Sig.GTermPattern → Bool
  | .func f _ => f == G.op || G.inv == some f || f == G.unit
  | _ => false

/-- The equation defines one of its sides' metavariables already, one that is not sorted
(`sorted`): a side is such a metavariable, which the other side does not mention.  The
substitution takes such a definition; that of a sorted metavariable by a product it leaves
(`substitutable`), and the equation is solved for another metavariable. -/
def isDefinition (sorted : TermMetaId → Bool) : Sig.GTermPattern × Sig.GTermPattern → Bool
  | (.metaVar x, r) => !sorted x && !r.metas.contains x
  | (l, .metaVar x) => !sorted x && !l.metas.contains x
  | _ => false

/-- **The solutions of an equation in a group**, for its unsorted metavariables, newest first:
`solveFor l r x t` where `?x` has coefficient `1` in `l · r⁻¹`, and `solveFor r l x t` where it
has `-1`, with `t` read off the normalizer (`normPat`). -/
def groupSolutions (T : GTheory Sig) (sorted : TermMetaId → Bool)
    (G : SymbolGroup Sig.toGTermSignature) (l r : Sig.GTermPattern) : List (Reduction Sig) :=
  let xs := ((l.metas ++ r.metas).eraseDups.filter (!sorted ·)).mergeSort
    (fun a b => b.val ≤ a.val)
  xs.filterMap fun x =>
    let t := normPat T (G.divP (.func G.op [.metaVar x, r]) l)
    if !t.metas.contains x then some (.solveFor l r x t) else
    let t' := normPat T (G.divP (.func G.op [.metaVar x, l]) r)
    if !t'.metas.contains x then some (.solveFor r l x t') else none

/-- **The moves on the equations a group solves**: for every equation of the context with a side
headed by a symbol of a group the carrier records, that is not already a definition of an unsorted
metavariable (`isDefinition`) and whose sides the open comparison does not equate, its solutions
for its unsorted metavariables (`groupSolutions`).  None under a carrier without groups. -/
def groupEquationMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let T := registry.theory
  if T.groups.isEmpty then [] else
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    -- the sorted metavariables, and those the definitions identify with one
    let atoms := closeUnderDefs defs n (atomMetas ctx)
    let sorted := fun m => atoms.contains m || match resolveN defs n (.metaVar m) with
      | .metaVar m' => atoms.contains m'
      | _ => false
    let eqs := (eqTermList ctx).filter fun e => !isDefinition sorted e && !openEq T e.1 e.2
    T.groups.flatMap fun G =>
      eqs.flatMap fun (l, r) =>
        if groupHeaded G l || groupHeaded G r then groupSolutions T sorted G l r else []

/-- **The first solution the checker accepts**, with its case: one that changes the context
(the case replaces an equation, so the progress test does not apply).  `next` is the supply of
`ctx`; the case keeps it at least, whatever metavariable leaves the context with the equation. -/
def groupSolveMove? (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (groupEquationMoves registry ctx).findSome? fun r => match r with
    | .solveFor l r' x t =>
        match checkSolveForReduction registry next ctx l r' x t with
        | some [c] =>
            if c.2 == ctx then none
            else some (r, if prunedCase registry c.2 then [] else [c])
        | _ => none
    | _ => none

/-! ## Eager collisions of fresh values

A fresh name is generated once, and its `Fr` fact is linear, so two steps that consume `Fr(~n)`
are one step.  Tamarin enforces that in its simplifier, before every proof step
(`Theory/Constraint/Solver/Simplify.hs`): a rule instance with a premise `Fr(~n)` gets a `Fresh`
node for it when it is added (`exploitPrem`, `Reduction.hs`); the simplifier merges the `Fresh`
nodes that conclude one `Fr(~n)` (`enforceNodeUniqueness`, the constraint rule DG4), then the
nodes at the ends of the edges that leave that linear conclusion (`enforceEdgeUniqueness`, DG3),
and unifies the rule instances of two nodes so merged (`setNodes`, `Reduction.hs`).  It
substitutes the equations it has solved first (`substSystem`), so it compares the names after
them, and it keeps one node of the two: the merged node has one set of premises.

The search does the same at every node, before any other move (`collisionMoves`).  A collision
is pending when two fresh premises of the context have one nonce, compared after the context's
definitions are substituted, at steps the context does not identify (`pendingFresh`).  It is
taken with the checker's reductions: `freshUnique` identifies the steps; `chainUnique` and
`consumerCollide` identify two steps that consume one linear fact whose lineage ends at a fresh
name; and `nodeEq` equates the nodes of two steps so identified, parameter by parameter, which
gives the equations between their instances.  Under a constructor-structural carrier the
checker's `freshUnique` compares the recorded patterns as they stand, so a fresh premise whose
metavariable those equations define as another is restated under that one first (`splitEq`,
whose other case the context's equations close).

So an open leaf does not keep apart two steps that take one fresh name, unless the checker
refuses their collision there (a report lists those, `SearchGoals.pendingCollisions`): no trace
has both, and no trace can be built from a leaf that does (`SolvedForm.build`).

The moves cost no fuel (`Memo.freeStep`) and end: none of them adds a slot, a metavariable, a
recorded conclusion or an observation, each is taken only when it adds a constraint the context
does not hold, and what they can add is a finite set — the equations between the slots of the
context, the equations between the arguments of its recorded conclusions, premises and observed
actions, and the copies of its consumption constraints under renamings of its metavariables by
one another.

**After a merge.**  The checker keeps equations and does not substitute them, so the younger of
two merged steps stays in the context, with the facts that mention its parameters, under its own
names.  The search reads facts up to the renaming the merges give (`mergeRenaming`: the two
names of a parameter of a merged step are one).  A fact that is another fact of the context
under a younger name is that fact, and gets no chase of its own (`openPremises`): so the
premises of the younger step are the older step's, as in Tamarin.  And no fact is renamed along
the renaming (`rewriteFactMoves`): the copy would be the same premise of the same step.

**Two instances of one rule at one step.**  Two steps so identified each came with a rule
instance, and the step has one.  Tamarin unifies the two (`setNodes`, `solveRuleEqs`): their
premises, their actions and their conclusions, position by position.  Here `nodeEq` equates
the two instances parameter by parameter, as part of the same eager moves (`nodeEqMoves`):
every step a reduction adds is a node, its rule with its instance.  It adds equations between the
parameters of nodes the context records, and nothing else, so the moves still end.

**Where this departs from Tamarin.**  Tamarin closes a branch in which one `Fr` fact is consumed
at two different premise positions (`enforceEdgeUniqueness` wants the premise indices of two
merged edges equal); here `freshUnique` identifies the two steps, and no closer sees that
contradiction. -/

/-- **The collisions of fresh values pending at `ctx`**: its fresh premises `Fr n` at `#s`,
grouped by nonce, the nonces compared after substituting the context's definitions (`ctxDefs`);
a group is pending when two of its steps are at slots the context does not identify (the same
slot, or `#s = #t`).  Each comes as the nonce its patterns resolve to, with its premises as the
context records them.  The eager collision moves (`collisionMoves`) and the report of a dead end
(`SearchGoals.pendingCollisions`) both read this. -/
def pendingFresh (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (Sig.GTermPattern × List (Sig.GTermPattern × TimeMetaId)) :=
  let ctx := readCtx ctx
  let frs := frPremiseList ctx
  if frs.length < 2 then [] else
  let defs := ctxDefs registry.theory ctx
  let k := defs.length + 1
  let resolved := frs.map fun (n, s) => (resolveN defs k n, n, s)
  let teqs := ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq s t)) => some (s, t)
    | _ => none
  let apart : TimeMetaId → TimeMetaId → Bool := fun s t =>
    s ≠ t && !teqs.contains (s, t) && !teqs.contains (t, s)
  ((resolved.map (·.1)).eraseDups).filterMap fun r =>
    let members := (resolved.filter (·.1 == r)).map (·.2)
    if members.any fun (_, s) => members.any fun (_, t) => apart s t then some (r, members)
    else none

/-- The equation `a = b` is one the context has: its sides are one term once its definitions
`defs` are substituted, or equal modulo the theory then (the open comparison). -/
def equated (registry : GRuleRegistry Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (k : Nat) (a b : Sig.GTermPattern) : Bool :=
  let a' := resolveN defs k a
  let b' := resolveN defs k b
  a' == b' || openEq registry.theory a' b'

/-- **The pairs of rule instances of one step**: two slots with a rule that are one time point
of the context (one class of its slot equations, `slotClasses`), the older first; and a slot at
which it records a rule twice, with itself. -/
def identifiedInstances (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  let ctx := readCtx ctx
  let ruled := ctx.filterMap fun c => match c with
    | .ruleAt _ s => some s
    | _ => none
  if ruled.length < 2 then [] else
  let slots := ruled.eraseDups
  let twice := (slots.filter fun s => 1 < ruled.count s).map fun s => (s, s)
  match slotClasses ctx with
  | [] => twice
  | cls =>
      twice ++ slots.flatMap fun s => slots.filterMap fun t =>
        if s.val < t.val && classRep cls s.val == classRep cls t.val then some (s, t) else none

/-- `nodeEq s t`, when the nodes the context `ctx` records at `s` and at `t` (`nodePairs`) have
two rules, which the checker closes with no case (a step fires one rule), or have one rule and
their equations parameter by parameter (`Node.paramEquations`) include one the context does not
have yet (`equated`, under the definitions `defs` of its expansion).  The closers read two rules
at one slot, or at the two slots of one equality, and not at two slots a third identifies. -/
def nodeEqMove? (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (defs : List (TermMetaId × Sig.GTermPattern)) (s t : TimeMetaId) :
    Option (Reduction Sig) :=
  match nodePairs ctx s t with
  | [] => none
  | ps =>
      if !ps.all (fun p => decide (p.1.rule = p.2.rule)) ||
          ps.any fun p => (p.1.paramEquations p.2).any fun (a, b) =>
            !equated registry defs (defs.length + 1) a b
      then some (.nodeEq s t) else none

/-- **The instance moves**: `nodeEq s t` for two nodes of one step (`identifiedInstances`) that
the context does not equate yet (`nodeEqMove?`), which equates them parameter by parameter. -/
def nodeEqMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let rc := readCtx ctx
  match identifiedInstances rc with
  | [] => []
  | pairs =>
      let defs := ctxDefs registry.theory rc
      pairs.filterMap fun (s, t) => nodeEqMove? registry ctx defs s t

/-- **Edge uniqueness, where it says something new** (`edgeUnique`): two edges of the context into
one premise (their targets one class, one premise index) whose sources the context does not
identify yet, or two edges out of one linear conclusion (their sources one class, one conclusion
index, linear by a node there) whose targets it does not identify yet.  Each pair once.  Tamarin
enforces edge uniqueness in its simplifier, before every proof step (`enforceEdgeUniqueness`). -/
def edgeUniqueMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let edges : List EdgePos := ctx.filterMap fun c => match c with
    | .edge s k t l => some (s, k, t, l)
    | _ => none
  match edges with
  | [] | [_] => []
  | _ =>
    let cls := slotClasses ctx
    let same := fun (a b : TimeMetaId) => a == b || classRep cls a.val == classRep cls b.val
    (unorderedPairs edges).filterMap fun (e₁, e₂) =>
      let (s, k, t, l) := e₁
      let (s', k', t', l') := e₂
      if l == l' && same t t' then
        if k == k' && same s s' then none else some (.edgeUnique e₁ e₂)
      else if k == k' && same s s'
          && (linearConclusionAt ctx s k || linearConclusionAt ctx s' k) then
        some (.edgeUnique e₁ e₂)
      else none

/-- **The eager collision moves**, in the order they are tried.  For each pending collision of
fresh values (`pendingFresh`): `freshUnique` on its nonce; before it, under a
constructor-structural carrier, where the checker compares the recorded patterns as they stand,
`splitEq a b` for a premise recorded under `?a` that the context's definitions define as `?b`,
and that is not yet restated under `?b` (one definition at a time, so that the equation the
split adds is one the context has).  Then the collisions through a linear lineage
(`chainUniqueMoves`, `consumerCollideMoves`).  Then `nodeEq` on two nodes of one step, which
closes the branch where their rules differ (`nodeEqMoves`).
Last, edge uniqueness (`edgeUniqueMoves`). -/
def collisionMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (next : Supply)
    (substituted : Bool := false) : List (Reduction Sig) :=
  -- the context as it is read; the collisions through a lineage name their chain's
  -- metavariables from the context's supply up
  let rc := readCtx ctx
  let fresh := (pendingFresh registry rc).flatMap fun (r, members) =>
    if registry.theory.constructorStructural then
      let defs := ctxDefs registry.theory rc
      let renamed := (members.filterMap fun (n, s) => match n with
        | .metaVar a =>
            match defsSubst defs a with
            | .metaVar b =>
                if a != b && !rc.contains (Constraint.frPremise (.metaVar b) s) then some (a, b)
                else none
            | _ => none
        | _ => none).eraseDups
      renamed.map (fun (a, b) => Reduction.splitEq a b) ++ [.freshUnique r]
    else match members with
      | (n, _) :: _ => [.freshUnique n]
      | [] => []
  fresh ++ chainUniqueMoves registry ctx next
    ++ consumerCollideMoves registry ctx next substituted
    ++ nodeEqMoves registry ctx ++ edgeUniqueMoves ctx

/-- `splitEq a b` only restates: the context's definitions already equate `?a` and `?b`, so its
case `?a ≠ ?b` is contradictory. -/
def restates (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (a b : TermMetaId) : Bool :=
  let ctx := readCtx ctx
  let defs := ctxDefs registry.theory ctx
  let k := defs.length + 1
  resolveN defs k (.metaVar a) == resolveN defs k (.metaVar b)

/-! ## Substituting definitions before any other move

The checker keeps the equations of a context, and every reader resolves the definitions among
them when it looks (`ctxDefs`).  A context with the definition `?X = 'g'^~x` still mentions `?X`
in its facts, its nodes and its formulas.  Without substitution the search restates a fact or an
observation along such an equation, one at a time (`rewriteFactMoves`, `equationMoves`): a
search step each, and a restated copy is a fact of its own, an occurrence in a state that no edge
solves, which is why a fact the path has explained is not restated (`Memo.explained`).

Tamarin applies the substitution of its equation store to the whole constraint system, in its
simplifier, before every proof step (`substSystem`, `Theory/Constraint/Solver/Reduction.hs`;
`simplifySystem`, `Simplify.hs`): to the nodes, the edges, the formulas and the goals, and a goal
keeps its status (`substGoals`).  With `CriteriaData.eagerSubstitution` the search does the same
at every node, before any other move (`substitutionMove?`): it substitutes the first definition
of the context (`ctxDefs`, oldest first) whose metavariable the context still mentions outside the
defining equation, with the checker's reduction (`Reduction.substitute`).  A node's premise is
then the same position of the same rule under the substituted instance, so the edge that solves
it still does; and the path's bookkeeping follows (`Memo.substitute`), so what it has explained
stays explained under the new spelling.  The moves that restate along an equation propose
nothing for a definition so substituted: no fact or observation mentions its metavariable.

**One exception.**  A metavariable with a sort condition (`~x`, `$A`) whose definition is an
application of a function symbol keeps its equation (`substitutable`).  Tamarin's sorted
unification rejects that pair for a term in normal form; here the closers decide it, and the ones
that compare a name with a term modulo the theory read a sorted metavariable and its equation,
not a sort condition on an application (`atomMetas`, `freshMetas`).  The reductions that add a
node keep that equation for the same reason (`unifyTerm`, `NodeBinding.lean`).

The steps end: a substitution adds no metavariable and leaves its own in its defining equation
only (or in a constraint the checker leaves as it is, a formula that would capture it or a
normal-form condition, where the search does not take it again: `substitutionMove?` takes a
substitution only when it changes the context).  So a path substitutes each metavariable of its
context once at most, and a substitution costs no fuel while the path has taken fewer than the
context has metavariable names (`Memo.freeStep`); the paths of the Diffie–Hellman corpus take
seven at most.

**Collisions through a lineage.**  A lineage certificate reads a fact or an action below
argument-wise symbols only (`certFactGate`), and a substituted context has `'g'^~x` where the
step had `?X`.  For two consumed facts the lineage is taken of the fact with such arguments as
metavariables again (`consumerCollideMoves`, `generalizeApplications`).  For two observations
of one action (`chainUniqueMoves`) there is no such form, the reduction naming the action as the
context has it: an action with an application of a symbol of the theory inside gets no such
collision under substitution, where it had one while a metavariable stood there.

The flag is set model by model, by the theory (`Leaf.LeafTheory.eagerSubstitution`):
Diffie–Hellman's models first, then xor's and multiset union's.  Without it the search takes
the steps it took before. -/

mutual
/-- Some metavariable of the pattern satisfies `p`. -/
def patAnyMeta (p : TermMetaId → Bool) : Sig.GTermPattern → Bool
  | .metaVar m => p m
  | .concrete _ => false
  | .func _ args => patAnyMetaList p args
/-- `patAnyMeta`, on one of the patterns. -/
def patAnyMetaList (p : TermMetaId → Bool) : List Sig.GTermPattern → Bool
  | [] => false
  | q :: qs => patAnyMeta p q || patAnyMetaList p qs
end

/-- Some metavariable of the formula, bound ones included, satisfies `p`. -/
def formulaAnyMeta (p : TermMetaId → Bool) : NNFFormula Sig → Bool
  | .tt | .ff => false
  | .atom _ (.action (.Fresh a) _) | .atom _ (.action (.K a) _) | .atom _ (.action (.KU a) _) =>
      patAnyMeta p a
  | .atom _ (.action (.ProtoAction _ as) _) => patAnyMetaList p as
  | .atom _ (.mEq a b) => patAnyMeta p a || patAnyMeta p b
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) => false
  | .and l r | .or l r => formulaAnyMeta p l || formulaAnyMeta p r
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => formulaAnyMeta p b

/-- Some metavariable of the constraint's patterns satisfies `p`. -/
def constraintAnyMeta (p : TermMetaId → Bool) : Constraint Sig → Bool
  | .formula φ => formulaAnyMeta p φ
  | .frPremise a _ | .termCondition (.isFresh a) | .termCondition (.isConst a)
  | .irreducible a => patAnyMeta p a
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ =>
      match F with
      | .In a | .Out a | .Fr a | .KD a | .KU a => patAnyMeta p a
      | .ProtoFact _ as => patAnyMetaList p as
  | .node _ n => patAnyMetaList p n.inst
  | .ruleAt _ _ | .edge _ _ _ _ | .chain _ _ _ _ => false

/-- The pattern is an application of a function symbol, as a pattern or as a ground term. -/
def appliesSymbol : Sig.GTermPattern → Bool
  | .func _ _ | .concrete (.func _ _) => true
  | _ => false

/-- **The definitions of `ctx` the search substitutes** (`ctxDefs`, newest first): all but that
of a metavariable with a sort condition whose definition is an application of a function symbol,
which the closers read as a sorted metavariable and its equation. -/
def substitutable (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (TermMetaId × Sig.GTermPattern) :=
  match ctxDefs registry.theory ctx with
  | [] => []
  | defs =>
      let sorted := atomMetas ctx
      defs.filter fun (x, t) => !(appliesSymbol t && sorted.contains x)

/-- The constraint is the equation of `?x` with `t`, in either orientation. -/
def definesIn (x : TermMetaId) (t : Sig.GTermPattern) : Constraint Sig → Bool
  | .formula φ => definesAt x t φ
  | _ => false

/-- **The substitution move**, with its cases, when the criteria's data asks for eager
substitution (`CriteriaData.eagerSubstitution`): `substitute x t` for the oldest definition
`?x = t` of the context (`substitutable`) whose metavariable the context mentions outside the
defining equation, and whose substitution changes the context.  A case the syntactic closer
closes is pruned, as every reduction's is (`prunedCase`).

Most nodes have no such definition: one pass over the context finds that no metavariable with a
definition occurs outside it, and nothing is substituted or compared.  `next` is the supply of
`ctx`, which the case keeps. -/
def substitutionMove? (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  if !D.eagerSubstitution then none else
  match substitutable registry ctx with
  | [] => none
  | defs =>
      -- a metavariable with a definition, in a constraint that is not its defining equation
      let pending := fun (c : Constraint Sig) (m : TermMetaId) =>
        match defs.find? (·.1 == m) with
        | some (x, t) => !definesIn x t c
        | none => false
      if !ctx.any (fun c => constraintAnyMeta (pending c) c) then none else
      defs.reverse.findSome? fun (x, t) =>
        if !ctx.any (fun c => !definesIn x t c && constraintAnyMeta (· == x) c) then none else
        match checkSubstituteReduction registry next ctx x t with
        | some [c] =>
            if c.2 == ctx then none
            else some (.substitute x t, if prunedCase registry c.2 then [] else [c])
        | _ => none

/-! ## Rewriting what a substitution leaves into its normal form

A substitution leaves its terms as they are.  Where an equation between exponents was solved for
a metavariable (`groupSolveMove?`), the solution is a product with an inverse, and a later
substitution leaves `'g'^(~a·((~b·~c)·~a⁻¹)·~b⁻¹)` in the facts where `'g'^~c` is meant.  The
fact a step recorded under the one spelling and the premise its node has under the other are
then two patterns, and every comparison of patterns as written misses that they are one.

Tamarin keeps every term of a constraint system in normal form: a substitution that would
create a term that is not is dropped from its equation store (`substCreatesNonNormalTerms`,
`Theory/Constraint/Solver/Contradictions.hs`).  Here the term is rewritten, with the checker's
reduction (`Reduction.normalize`), after a step that rewrote the context (a substitution, the
solution of an equation in a group, or such a rewriting: `Memo.rewritten`), once no substitution
is pending and before any other move (`normalizationMove?`).  The contexts of other paths are
not looked at, so a search that substitutes nothing takes the steps it took before.

**Which term.**  The subterms of the context's patterns that are not normal (`openNormal`),
looked for below the symbols at which the carrier normalizes argument-wise (`redexes`): below a
pair or a hash a term is reducible only where an argument is.  **Innermost first**: a term is
rewritten after its arguments.  Two patterns of one value then meet at one spelling from the
inside out, and whether a term above is rewritten is decided once, of that one spelling.  Taken
the other way round, `('g'^(~a·((~b·~c)·~a⁻¹)·~b⁻¹))^~x` in a fact would be rewritten whole into
`'g'^(~c·~x)`, next to a node that has it as `('g'^~c)^~x`, and the two would stay apart.

**Not into a rearrangement.**  A product whose factors are out of the normalizer's order, or
bracketed another way, is no normal form, and its normal form has the same symbols and leaves
(`rearranges`).  It is left as it is: nothing in it cancels, and a product that a rule's pattern
builds cannot be reordered, so the order of the factors is not one spelling across a context
whatever is rewritten.

**Not a term a rule's own pattern builds.**  A node's premise is its rule's pattern under its
instance, which the context stores nowhere, so the checker's reduction reaches the entries of
the instance and no term that the rule builds over them: with `Y^~x` in the rule and `'g'^~b`
for `Y`, the fact reads `('g'^~b)^~x` whatever is rewritten.  A fact recorded next to the node
is spelled as the node reads it.  Rewriting that term where the context does record it would
spell the two apart, which is what the rewriting is there to mend.  So a term is rewritten only
where rewriting each node's facts gives what rewriting its instance gives (`commutesAt`), and
where it is not, its arguments are tried.  Above, the product inside `Y`'s pattern is rewritten
to `~c`, in the instance and in the facts alike, and the tower `('g'^~c)^~x` stays in both.

The path's bookkeeping follows (`Memo.replaceP`), as under a substitution.  The step costs no
fuel while the path has taken fewer than its context has constraints (`Memo.freeStep`). -/

/-- The patterns of a fact. -/
def factPatterns : GFactPattern Sig → List Sig.GTermPattern
  | .In a | .Out a | .Fr a | .KD a | .KU a => [a]
  | .ProtoFact _ as => as

/-- The patterns of a formula's atoms, under its binders too. -/
def formulaPatterns : NNFFormula Sig → List Sig.GTermPattern
  | .tt | .ff => []
  | .atom _ (.action (.Fresh a) _) | .atom _ (.action (.K a) _) | .atom _ (.action (.KU a) _) =>
      [a]
  | .atom _ (.action (.ProtoAction _ as) _) => as
  | .atom _ (.mEq a b) => [a, b]
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) => []
  | .and l r | .or l r => formulaPatterns l ++ formulaPatterns r
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => formulaPatterns b

/-- **The patterns a constraint records, which a rewriting reaches** (`Constraint.replaceP`): all
but that of a normal-form condition, which is left as it is written. -/
def constraintPatterns : Constraint Sig → List Sig.GTermPattern
  | .formula φ => formulaPatterns φ
  | .frPremise a _ | .termCondition (.isFresh a) | .termCondition (.isConst a) => [a]
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => factPatterns F
  | .node _ n => n.inst
  | .irreducible _ | .ruleAt _ _ | .edge _ _ _ _ | .chain _ _ _ _ => []

mutual
/-- **The subterms of a pattern to rewrite**, innermost first: those of its arguments, followed
by the pattern itself where it is not normal (`openNormal`) and the carrier does not normalize
argument-wise at its head; those of its arguments alone at an argument-wise head; none where it
is normal. -/
def redexes (T : GTheory Sig) : Sig.GTermPattern → List Sig.GTermPattern
  | .metaVar _ => []
  | .concrete t => if decide (T.normTerm t = t) then [] else [.concrete t]
  | .func f args =>
      if openNormal T (.func f args) then []
      else if T.argwise f then redexesList T args
      else redexesList T args ++ [.func f args]
/-- `redexes`, of each of the patterns. -/
def redexesList (T : GTheory Sig) : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | p :: ps => redexes T p ++ redexesList T ps
end

mutual
/-- The symbols and the leaves of a pattern, each as often as it occurs. -/
def patTokens : Sig.GTermPattern → List Sig.GTermPattern
  | .func f args => .func f [] :: patTokensList args
  | p => [p]
/-- `patTokens`, of each of the patterns. -/
def patTokensList : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | p :: ps => patTokens p ++ patTokensList ps
end

/-- **`q` is a rearrangement of `p`**: the two have the same symbols and leaves, each as often.
The normal form of a product whose factors are out of the normalizer's order is one, and so is
that of a product bracketed another way; that of a product in which two factors cancel, or of a
tower of exponentiations, is not. -/
def rearranges (p q : Sig.GTermPattern) : Bool :=
  (patTokens p).isPerm (patTokens q)

/-- **Rewriting `p` into `q` in the node's facts gives what rewriting its instance gives**: no
occurrence of `p` in a premise, a conclusion, an action or a side condition of the node is one
that the rule's own pattern builds over the instance. -/
def commutesAt (p q : Sig.GTermPattern) (n : Node Sig) : Bool :=
  let n' := n.replaceP p q
  n.premises.map (·.replaceP p q) == n'.premises
    && n.conclusions.map (·.replaceP p q) == n'.conclusions
    && n.actions.map (·.replaceP p q) == n'.actions
    && n.sides.map (fun c => (condPattern c).replaceP p q) == n'.sides.map condPattern

/-- **The rewriting move**, with its case, after a step that rewrote the context
(`Memo.rewritten`): `normalize p q` for the first subterm `p` of the context's patterns that is
not normal (`redexes`, innermost first), with its normal form `q` read off the normalizer
(`normPat`), where `q` is no rearrangement of `p` (`rearranges`) and the rewriting commutes with
every node of the context (`commutesAt`) and changes the context.  A case the syntactic closer
closes is pruned, as every reduction's is (`prunedCase`).  `next` is the supply of `ctx`, which
the case keeps. -/
def normalizationMove? (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  let T := registry.theory
  if !memo.rewritten then none else
  let nodes := ctx.filterMap fun c => match c with
    | .node _ n => some n
    | _ => none
  ((ctx.flatMap constraintPatterns).eraseDups.flatMap (redexes T)).eraseDups.findSome? fun p =>
    let q := normPat T p
    -- a normal form that applies a destructor its source does not is skipped
    -- (`Reduction.dataConstructorOnly`)
    if rearranges p q || !nodes.all (commutesAt p q)
        || !(Reduction.normalize p q).dataConstructorOnly then none else
    match checkNormalizeReduction registry next ctx p q with
    | some [c] =>
        if c.2 == ctx then none
        else some (.normalize p q, if prunedCase registry c.2 then [] else [c])
    | _ => none

/-! ## Moves for a leaf that is not yet a trace

A leaf without a move is a candidate attack, and `certify` builds a trace from it
(`SolvedForm.build`).  The moves above leave four things undone that a trace needs, each of
which Tamarin's constraint solving does:

* **an equation whose sides differ once the definitions are substituted**
  (`resolvedEquationMoves`): `?y = h(h(?x))` next to the definition `?y = h(?x)`, say.  Tamarin
  keeps its equations solved by unification; here `decomposeTermEq` reads such an equation on
  its substituted sides;
* **an action observed at a step that is none of its instance's** (`stepActionMoves`): the
  search takes the origin of an observation only at a slot without a rule.  Tamarin solves an
  action goal at a node that has a rule by unifying it with an action of that node's instance
  (`solveAction`, `Theory/Constraint/Solver/Goals.hs`).  Here too: `solveAction` takes it at
  the slot, one case per action of the node that it can be, with their equations;
* **a negated ordering `¬(#i < #j)` that the context leaves open** (`notBeforeMoves`): the
  trace's layout follows the orderings, and reads no negated one.  Tamarin splits it when it
  is inserted (`S_{¬,⋖}`); the search splits it only here, where it is still undecided;
* **an occurrence of a fact that no step supplies** (`producerAtMoves`): the search chases a
  fact pattern once, at its frontmost occurrence.  Tamarin solves every premise of every node.
  Each occurrence is chased once per path: one that a chase left without a supplier is not
  chased again.  An open premise position of a node is solved in any case, as Tamarin solves
  it.

They are proposed only at a node where no other move is accepted (`acceptedMoves`), in this
order, so a search that succeeds without them takes the steps it took before they existed. -/

/-- **The equations to solve on their substituted sides**: `decomposeTermEq l r` for an
equation of the context whose sides differ once its definitions are substituted (and modulo the
theory), when the substituted sides are two applications of one symbol, or one of them is a
metavariable. -/
def resolvedEquationMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let ctx := readCtx ctx
  match eqTermList ctx with
  | [] => []
  | eqs =>
      let defs := ctxDefs registry.theory ctx
      let n := defs.length + 1
      eqs.eraseDups.filterMap fun (l, r) =>
        if equated registry defs n l r then none else
        match resolveN defs n l, resolveN defs n r with
        | .func f as, .func g bs =>
            if f = g && as.length == bs.length then some (.decomposeTermEq l r) else none
        | .metaVar _, _ | _, .metaVar _ => some (.decomposeTermEq l r)
        | _, _ => none

/-- **The actions the rule instances of a context brought**, each at its slot: its nodes'
instances' (`Node.actions`).  It reads the context itself, not its expansion. -/
def ownActions (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.flatMap fun c => match c with
    | .node p n => n.actions.map (·, p)
    | _ => []

/-- The actions `A` and `B` are one for the context: argument by argument, the context has
their equation (`equated`, or as a constraint). -/
def sameActionIn (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (defs : List (TermMetaId × Sig.GTermPattern)) (A B : GActionPattern Sig) : Bool :=
  match actionArgEquations A B with
  | some eqs => eqs.all fun (a, b) =>
      equated registry defs (defs.length + 1) a b || ctx.contains (Constraint.eqTerm a b)
        || ctx.contains (Constraint.eqTerm b a)
  | none => false

/-- **The moves for an action observed at a step that is none of its instance's**: the
observations at a slot with a rule that no action a rule instance brought to that step is
(`ownActions`, `sameActionIn`), each solved at its slot (`solveAction`).  An attacker's step has
one action: an action its rule can log gets no origin there. -/
def stepActionMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let own := ownActions ctx
  let ctx := readCtx ctx
  let obs := (observedList ctx).eraseDups.filter fun (_, s) => hasRuleAt ctx s
  if obs.isEmpty then [] else
  let defs := ctxDefs registry.theory ctx
  let cls := slotClasses ctx
  let foreign := obs.filter fun (A, s) =>
    !own.any fun (B, p) =>
      classRep cls p.val == classRep cls s.val && sameActionIn registry ctx defs A B
  foreign.filterMap fun (A, s) =>
    match ruleAtSlot? ctx s with
    | some R =>
        if R.role matches .attacker
            && R.rule.actions.any (fun ap => !registry.theory.clashAction ap A) then none
        else some (.solveAction s A)
    | none => none

/-- **The negated orderings to split**: `splitNotBefore i j` for a `¬(#i < #j)` of the context
that it leaves undecided: its slot equations do not identify the two slots, and its orderings
put neither before the other (`before`). -/
def notBeforeMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  let negs := ctx.filterMap fun c => match c with
    | .formula (.atom false (.tLt i j)) => some (i, j)
    | _ => none
  match negs with
  | [] => []
  | negs =>
      let cls := slotClasses ctx
      negs.eraseDups.filterMap fun (i, j) =>
        if classRep cls i.val == classRep cls j.val || before ctx j i || before ctx i j then none
        else some (.splitNotBefore i j)

/-- A fact that a step of the leaf must conclude: a protocol fact, or an output.  (The
attacker's knowledge is derived once for each message, by the source case that solved it, and
the trace's construction supplies a `Fr` or an `In` itself.) -/
def stepConcluded : GFactPattern Sig → Bool
  | .ProtoFact _ _ | .Out _ => true
  | _ => false

/-- A fact pattern with the definitions substituted. -/
def resolveFact (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (F : GFactPattern Sig) :
    GFactPattern Sig :=
  F.subst fun m => resolveN defs n (.metaVar m)

/-- **The occurrences of facts that no step of the context supplies**, among the facts a step
must conclude (`stepConcluded`):

* **by edges**, a linear protocol fact that a node of the context has as a premise: the
  occurrences at the premise positions no edge of the context ends at (in the class of their
  slot).  Tamarin: every premise has an incoming edge, and a linear conclusion one outgoing edge
  (`DG2`, `DG3`), which edge uniqueness enforces;
* **by counting**, the others, read after the definitions are substituted and between the
  classes of the slots:
  * a linear fact that steps consume (`premiseAt`), when more steps consume it than conclude it
    (`conclusionAt`): its consumed occurrences, those no producer of it is ordered right before
    first;
  * any other occurrence (a persistent fact, or a fact a source case needs in a state), when no
    step concludes the fact that the context's orderings let come before it.

  A step that consumes or concludes one fact twice is counted once.

The positions and the edges are read off the context `raw` (`ctx`, by default), whose nodes the
expansion `ctx` is read by; the counting reads `ctx`. -/
def unsuppliedOccurrences (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (raw : Ctx Sig := ctx) :
    List (GFactPattern Sig × TimeMetaId) :=
  -- by edges: the premise positions of linear protocol facts of the nodes
  let positions := (nodePremisePositions raw).filter fun (_, _, P) =>
    (P matches .ProtoFact _ _) && P.isLinear
  let (byEdge, edged) :
      List (GFactPattern Sig × TimeMetaId) × List (GFactPattern Sig × TimeMetaId) :=
    if positions.isEmpty then ([], []) else
    let cls := slotClasses raw
    let targets := edgeTargets raw cls
    ((positions.filterMap fun (t, l, P) =>
        if targets.contains (classRep cls t.val, l) then none else some (P, t)).eraseDups,
      positions.map fun (t, _, P) => (P, t))
  let ctx := readCtx ctx
  let occs := ((factInStateList ctx).filter fun (F, s) =>
    stepConcluded F && !edged.contains (F, s)).eraseDups
  if occs.isEmpty then byEdge else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let cls := slotClasses ctx
  let rep := fun (s : TimeMetaId) => classRep cls s.val
  -- the conclusions the context records: the fact, the class of its step, and its slot
  let concluded := ctx.filterMap fun c => match c with
    | .conclusionAt G p => some (resolveFact defs n G, rep p, p)
    | _ => none
  let consumed := ctx.filterMap fun c => match c with
    | .premiseAt G q => if G.isLinear && stepConcluded G then some (resolveFact defs n G, rep q)
        else none
    | _ => none
  let producersOf := fun (F : GFactPattern Sig) =>
    let f := resolveFact defs n F
    concluded.filter (·.1 == f)
  let (consumedOccs, others) := occs.partition fun (F, s) =>
    F.isLinear && ctx.contains (.premiseAt F s)
  -- the consumed occurrences of a linear fact with more consumers than producers
  let short := consumedOccs.filter fun (F, _) =>
    let f := resolveFact defs n F
    (((producersOf F).map (·.2.1)).eraseDups).length
      < (((consumed.filter (·.1 == f)).map (·.2)).eraseDups).length
  let (fed, unfed) := short.partition fun (F, s) =>
    (producersOf F).any fun (_, _, p) => ctx.contains (Constraint.ltIdx p s)
  byEdge ++ unfed
    ++ (others.filter fun (F, s) =>
      !(producersOf F).any fun (_, c, p) => c != rep s && !before ctx s p)
    ++ fed

/-- **The occurrence moves**: `producerAt F s` for the occurrences no step supplies
(`unsuppliedOccurrences`) of a fact pattern this path has chased: the frontmost occurrence of
a pattern is `producerMoves`' to chase, under its gates, and the others are chased here.  They
are not chased through a last-resort schema, and **an occurrence is chased once per path**: one
this path has chased already (`Memo.chasedAt`: by `producer`, at the frontmost occurrence, or
here) is not chased again.

**A premise position is solved once per path**, whether or not the path chased its occurrence.
A protocol fact that the search solves by position (`positional`) is chased at an open position
of a node (`openPosition?`), by `solvePremise`, and the case's edge closes the position.  So a
node with two premises of one linear fact, `[St(x), St(x)]`, gets both positions solved: the
bookkeeping keeps the occurrence by fact and slot, and the solution of the first position does
not withhold the second.  The solved check counts each position without an edge as unsupplied
(`unsuppliedOccurrences`, by edges), so the search reads what the check reads.

A chase gives an occurrence a producer in each of its source cases.  An occurrence that still
has no supplier after it lacks something else, which another chase, adding the same cases at
fresh names, does not give it either: a path that chased it again would do so until the fuel
ran out.  Two such cases:
* an equation between the producer's conclusion and the fact that holds only modulo the
  theory, which no move solves: under xor, one between two sums with no metavariable among the
  summands, as for the output of a covering exposure case
  (`Tamalean/Test/Attacker/XorGap.lean`); or `Out(~x' ++ $A)` against `Out(~x ++ ?y)` under
  multiset union.  Tamarin unifies the two modulo the theory;
* two steps that consume one linear fact that one step concludes, with no fresh name to
  identify the two: the new producer is identified with the first.  Tamarin identifies the two
  consumers (a linear conclusion has one outgoing edge, `enforceEdgeUniqueness`).
Such a leaf gives no trace: no step of it supplies the occurrence. -/
def producerAtMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  if memo.chased.isEmpty then [] else
  (unsuppliedOccurrences registry ctx).filterMap fun (F, s) =>
    if memo.chased.contains F && !chasedLast refs F then
      match (if positional refs F then openPosition? ctx F s else none) with
      | some l => some (.solvePremise s l)
      | none => if memo.chasedAt.contains (F, s) then none else some (.producerAt F s)
    else none

/-- **The moves for a leaf that is not yet a trace**, in the order they are tried: the
equations on their substituted sides, the negated orderings, the actions observed at a step,
and the occurrences without a supplier. -/
def completionMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  resolvedEquationMoves registry ctx ++ notBeforeMoves ctx ++ stepActionMoves registry ctx
    ++ producerAtMoves registry refs ctx memo

/-- **The moves the loop backstops deferred**, the search's last tier.  The search consults this
tier only where no other tier offers a move.  The tier proposes, in this order, and returns the
first group in which `accept` keeps a move:
* an instance of a guarded universal past `reuseChainBound`, or an instance whose guard matches
  modulo AC only past `dealCap` (`saturationStep?` with `chainBound := false`); the tier takes it
  alone, as the saturation tier does;
* the next step of a chain past `chainDepthBound` (`chainMoves` with `backstops := false`);
* the chase of a protocol state fact past `protoChaseBound` (`producerMoves` and
  `lastResortMoves` with `backstops := false`);
* the chase of a `KU` by the rules past `rawChaseBound` (`rawAttackerMoves`, likewise).
An earlier tier has already refused every move that these generators propose with the backstops,
so a move that this tier accepts is one that a backstop deferred.  So no bound of the search
withholds a move: past each bound, this tier takes the move, and a search that takes a move in
another tier takes the move it took before.  Every such move costs fuel (`Memo.freeStep`; an
instance costs fuel after the first `freeSaturation` saturation steps of its path), so a path that
keeps taking these moves ends when its fuel does. -/
def backstopMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply)
    (accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  match (saturationStep? registry ctx memo next (chainBound := false)).bind fun r =>
      (prunedCases registry refs next ctx r).map fun ctxs => (r, ctxs) with
  | some m => [m]
  | none =>
  match (chainMoves registry ctx (backstops := false)).filterMap accept with
  | [] =>
      match ((producerMoves registry refs D ctx memo next (bounded := false)
          (backstops := false)).filter (notSent memo)).filterMap accept with
      | [] =>
          match (lastResortMoves registry refs D ctx memo next (bounded := false)
              (backstops := false)).filterMap accept with
          | [] => (rawAttackerMoves registry refs D ctx memo next (bounded := false)
              (backstops := false)).filterMap accept
          | ms => ms
      | ms => ms
  | ms => ms

/-- **The chases the bounds deferred** (`PremiseGate.deferred`): the moves of `producerMoves`
(those `notSent` keeps, as `chaseMoves` keeps them), else of `lastResortMoves`, else of
`rawAttackerMoves`, with `bounded := false`, where neither `chaseBound` nor `lastResortBound`
applies: the first of the three of which `accept` keeps a move.  Where `accept` keeps none, the
function returns the moves the loop backstops deferred (`backstopMoves`), the last tier.
`acceptedMoves` asks for these moves only where it accepts no other move, so a move it accepts
here is a deferred one: `acceptedMoves` has already refused every move that the three generators
propose with the bounds.  Every chase costs fuel (`Memo.freeStep`), so a path that keeps chasing
past the bounds ends when its fuel does. -/
def deferredMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply)
    (accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  match ((producerMoves registry refs D ctx memo next (bounded := false)).filter
      (notSent memo)).filterMap accept with
  | [] =>
      match (lastResortMoves registry refs D ctx memo next (bounded := false)).filterMap
          accept with
      | [] =>
          match (rawAttackerMoves registry refs D ctx memo next (bounded := false)).filterMap
              accept with
          -- the moves the loop backstops deferred, last
          | [] => backstopMoves registry refs D ctx memo next accept
          | ms => ms
      | ms => ms
  | ms => ms

/-! ## Driver -/

/-- Progress guard: at least one successor contributes a constraint the context does not
have: a node it does not have, or another constraint that is not in its expansion, where a node
is its loose record (`readCtx`, which a caller that has it passes as `rc`).  A loose fact a node
of the context records is no progress.  Sound because every checker branch has the shape
`newStuff ++ ctx`, but that of `substitute`, which the search takes by a test of its own
(`substitutionMove?`: the case differs from the context). -/
def progresses (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) (rc : Ctx Sig := readCtx ctx) :
    Bool :=
  cases.any fun c => (c.2.take (c.2.length - ctx.length)).any fun k =>
    if k.isNode then k ∉ ctx else k ∉ rc

/-- The cases of the eager collision move `r` at `ctx`, when the search takes it: the checker
accepts it, and it adds a constraint the context does not hold.  A restating `splitEq` is taken
only when its case `?a ≠ ?b` closes at once. -/
def collisionCases (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (rc : Ctx Sig := readCtx ctx) : Option (List (Supply × Ctx Sig)) :=
  let closes := match r with
    | .splitEq _ _ =>
        match checkReductionFrom registry refs next ctx r with
        | some [_, distinct] => leafCloses registry distinct.2
        | _ => false
    | _ => true
  if !closes then none else
  match prunedCasesR registry refs D next ctx r with
  | some [] => some []
  | some cases => if progresses ctx cases rc then some cases else none
  | none => none

/-- Apply each (single-case) move once, in order, keeping those the checker
accepts with progress.  Returns the final context, with its supply, and the applied moves. -/
def applyPhase (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (node : Supply × Ctx Sig)
    (moves : List (Reduction Sig)) : (Supply × Ctx Sig) × List (Reduction Sig) :=
  moves.foldl (init := (node, [])) fun (cur, acc) r =>
    match checkReductionFrom registry refs cur.1 cur.2 r with
    | some [c] => if progresses cur.2 [c] then (c, acc ++ [r]) else (cur, acc)
    | _ => (cur, acc)

/-- Iterate a phase, recomputing its candidates each round (bounded by `fuel`).
Used for observation rewriting: a chain `Running(?10,?8) → Running(?0,?8) →
Running(?0,?1)` needs the once-rewritten observation as the next round's
candidate.  Termination is structural (`fuel`); the rewrites themselves are
oriented toward strictly lower metavariable ids, so a small fuel suffices. -/
def applyPhaseIter (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    (gen : Ctx Sig → List (Reduction Sig)) :
    Nat → Supply × Ctx Sig → (Supply × Ctx Sig) × List (Reduction Sig)
  | 0, node => (node, [])
  | fuel + 1, node =>
      match applyPhase registry refs node (gen node.2) with
      | (c, []) => (c, [])
      | (c, ms) =>
          let (c', ms') := applyPhaseIter registry refs gen fuel c
          (c', ms ++ ms')

/-! The closing-suffix pipeline: a reveal-escape chase followed by three
saturation phases.

Phase 0 (**reveal escape**) applies every *single-branch* producer move —
notably `psk → registerPsk`, which surfaces the second protocol registration
whose fresh premise `freshUnique` needs to collide with the antecedent's.
`applyPhase` keeps only single-successor moves, so branching producers
(`Out`, `KU`/`KD`) are skipped and this stays a linear, terminating pass over
finite protocol-fact producers.

Phases 1–3 then saturate the bookkeeping families — collisions first (adding
the `eqIdx` links), then step-action / term-equation decomposition (adding the
`eqTerm`s), then observation rewriting (toward antecedent metas).  Each phase's
candidates are computed once from its entry context, so rewritten copies can
never breed further saturation.  Commits only if the leaf closer fires at the end.
The syntactic closer is monotone in the context; the open-equality disjunct reads
definitions oldest first, so added constraints only add definitions, and the final check
suffices in practice (a miss only costs this shortcut, never soundness).  `tryCloseSuffixMin`
(below) runs this pipeline and minimizes the chain it builds. -/

/-- Assemble a pruned linear chain from the applied suffix moves: walk them again,
stopping at the first context the leaf closer discharges.  If the syntactic closer
discharges it, branch pruning drops it and that reduce node carries **no** sub-plan (the
checker infers the closure); otherwise it carries one explicit `.close` leaf.
Kernel-reducible (structural). -/
def buildSuffixChain (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Supply → Ctx Sig → List (Reduction Sig) → Option (Plan Sig)
  | _, _, [] => none
  | next, ctx, r :: rest =>
    match checkReductionFrom registry refs next ctx r with
    | some [c] =>
        -- the leaf test first, and the pruning closer only on a branch it closes: the pruning
        -- closer is the leaf test's first disjunct, which every step of the chain would
        -- otherwise run twice (`leafCloses` is pinned to the checker's closer by the tripwire
        -- above).  A branch the pruning closer discharges is dropped by `prunedCases`; one only
        -- the full leaf closer discharges keeps an explicit leaf
        if leafCloses registry c.2 then
          if prunedCase registry c.2 then some (.reduce r []) else some (.reduce r [.close .contra])
        else (buildSuffixChain registry refs c.1 c.2 rest).map (fun p => .reduce r [p])
    | _ => none

/-! ## Search outcome

A search that fails returns every leaf it could not close, with the path of moves that led
there.  Whether a leaf is solved is the solved check's to say (`SolvedCheck`), and what keeps the
search from a leaf that is not — a missing source, a bound, the fuel, or nothing it has a move
for — the goal table's (`SearchGoals`), which reads the gates of the move generators above; the
report names the most telling one. -/

/-- One step of a path from the root: the move taken at `ctx`, whose supply is `next`, and which
of its `cases` successor cases (0-based) the path follows. -/
structure PathStep (Sig : GProtocolSignature) where
  next : Supply
  ctx : Ctx Sig
  move : Reduction Sig
  case : Nat
  cases : Nat

/-- A leaf the search could not close: the search accepts no move there, or the fuel ran out
(`fuelOut`).  The flag `unexplored` says that the search did not explore the leaf further.  This
happens below an attacker move by the rules or a chain, once the subtree has left `rawLeafBound`
open leaves:
* `certify`'s search explores each later case by the steps that cost no fuel, and fails at the
  first step that costs some, out of fuel;
* `refute`'s outline leaves the later case itself open.
`next` is the leaf's supply, `memo` its path's bookkeeping, `path` the moves from the root to
it. -/
structure OpenLeaf (Sig : GProtocolSignature) where
  next : Supply
  ctx : Ctx Sig
  memo : Memo Sig
  fuelOut : Bool
  path : List (PathStep Sig) := []
  unexplored : Bool := false

/-- The ranked chase moves at `ctx`, whose supply is `next`: those `checkReductionFrom` admits
with progress, paired with their successor contexts and supplies, in ranking order.  The
substitution of a definition (`substitutionMove?`, where the criteria's data `D` asks for it) is
returned first and alone; then the rewriting of a term that a substitution left reducible
(`normalizationMove?`), alone; then a collision of fresh values
(`collisionMoves`), alone; then a merge or an eager split the
criteria's data `D` enables (`eagerMoves`); then,
before the first step, a
move that applies the goal's equations (`equationMoves`); then a saturation move
(`saturationStep?`).  The solution of an equation in a group (`groupSolveMove?`, alone), then the
moves on an equation the variants of a symbol solve (`variantEquationMoves`), and then the
term those variants evaluate (`evaluationMove?`, alone), come only
when nothing else is accepted, the chases of last-resort schemas only when none of those is,
the moves for a leaf that is not yet a trace (`completionMoves`) only when none of those is,
the moves on attacker facts no source abstracts (`rawAttackerMoves`) only when none of those
is, the chases that `chaseBound` and `lastResortBound` deferred (`deferredMoves`) only when
none of those is either, and the moves that the loop backstops deferred (`backstopMoves`) last: a
search that succeeds without them takes the moves it took before them. -/
def rankedMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  -- a definition of the context, substituted, first and alone: Tamarin's simplifier applies the
  -- substitution of its equation store before anything else
  match substitutionMove? registry D ctx next with
  | some m => [m]
  | none =>
  -- then a term that the last rewriting step left reducible, into its normal form, and alone:
  -- Tamarin's constraint systems have every term in normal form
  match normalizationMove? registry ctx memo next with
  | some m => [m]
  | none =>
  -- the context's expansion, which the progress test reads, computed once
  let rc := readCtx ctx
  -- collisions of fresh values next, and alone: Tamarin's simplifier merges the steps that
  -- take one fresh name before every proof step
  let collided := (collisionMoves registry ctx next D.eagerSubstitution).findSome? fun r =>
    (collisionCases registry refs D next ctx r rc).map fun ctxs => [(r, ctxs)]
  match collided with
  | some m => m
  | none =>
  -- then merges, orderings and eager splits, and alone: Tamarin merges repeated knowledge and
  -- orders deconstruction before construction in its simplifier, and splits a pair's `KU` as
  -- soon as it appears
  let eager := (eagerMoves registry D ctx).findSome? fun r =>
    match prunedCasesR registry refs D next ctx r with
    | some [] => some [(r, [])]
    | some ctxs => if progresses ctx ctxs rc then some [(r, ctxs)] else none
    | none => none
  match eager with
  | some m => m
  | none =>
  -- the goal's equations first, and alone: Tamarin solves them before any goal
  let solved := (equationMoves registry ctx).findSome? fun r =>
    match prunedCases registry refs next ctx r with
    | some [] => some [(r, [])]
    | some ctxs => if progresses ctx ctxs rc then some [(r, ctxs)] else none
    | none => none
  match solved with
  | some m => m
  | none =>
  -- a matching universal first, and alone: instantiation does not branch (Tamarin's simplifier)
  let saturated := (saturationStep? registry ctx memo next).bind fun r =>
    (prunedCases registry refs next ctx r).map fun ctxs => [(r, ctxs)]
  match saturated with
  | some m => m
  | none =>
  -- the cases with the criteria's data, whose source table `solveAction` reads; the moves here
  -- are none the criteria's evidence alone allows, which come first (`eagerMoves`)
  let accept := fun r =>
    match prunedCasesR registry refs D next ctx r with
    | some [] => some (r, [])   -- every branch closes syntactically: an immediate win
    | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
    | none => none
  let all := (chaseMoves registry refs D ctx memo next).filterMap accept
  let wins := all.filter (·.2.isEmpty)
  if !wins.isEmpty then wins ++ all.filter (fun m => !m.2.isEmpty)
  else
    -- an equation fully resolved to nonces is split before chasing further facts: on all
    -- the ways to identify its nonces at once, or pairwise when it has too many
    let splits := match (splitAtomsMoves registry ctx).filterMap accept with
      | [] => (splitEqMoves registry ctx).filterMap accept
      | s => s
    match splits ++ all with
    | [] =>
        -- an equation in a group with a metavariable of coefficient `1` or `-1`: its solution,
        -- alone (the case replaces the equation, which the progress test does not see)
        match groupSolveMove? registry ctx next with
        | some m => [m]
        | none =>
        -- an equation with a side the variants of its symbol solve, that nothing else
        -- solves: its variants, or its decomposition under irreducibility
        match (variantEquationMoves registry ctx memo).filterMap accept with
        | [] =>
            -- a term whose normal form a sort or a normal-form condition asks for, evaluated
            -- by the variants of its symbol, alone (its case replaces what asks)
            match evaluationMove? registry refs ctx next with
            | some m => [m]
            | none =>
            match (lastResortMoves registry refs D ctx memo next).filterMap accept with
            | [] =>
                -- what a leaf with no other move still lacks to be a trace
                match (completionMoves registry refs ctx memo).filterMap accept with
                | [] =>
                    -- an attacker fact no source abstracts, by the rules and by chains
                    match (rawAttackerMoves registry refs D ctx memo next).filterMap accept with
                    -- the chases the bounds deferred, and last those the backstops deferred
                    | [] => deferredMoves registry refs D ctx memo next accept
                    | ms => ms
                | ms => ms
            | ms => ms
        | ms => ms
    | ms => ms

/-- **The accepted chase moves** at `ctx`, whose supply is `next`: the ranked ones
(`rankedMoves`) whose data apply no destructor (`Reduction.dataConstructorOnly`).  The two
generators that supply data of their own skip such data already (`saturationMove?`,
`normalizationMove?`), so the filter drops nothing they propose; it is what the completeness
statements read (`Search.SearchReachable.reached`). -/
def acceptedMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  (rankedMoves registry refs D ctx memo next).filter (·.1.dataConstructorOnly)

/-- Fold sibling branch results (AND): all must succeed; otherwise the open leaves of every
branch that fails, with the step `r` taken at `ctx`, whose supply is `next` (with `n` cases),
prepended to their paths.  `k` is the index of the first result. -/
def combineBranches (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat) :
    Nat → List (Except (List (OpenLeaf Sig)) (Plan Sig)) →
      Except (List (OpenLeaf Sig)) (List (Plan Sig))
  | _, [] => .ok []
  | k, res :: rest =>
      match res, combineBranches next ctx r n (k + 1) rest with
      | .ok p, .ok ps => .ok (p :: ps)
      | .ok _, .error ls => .error ls
      | .error ls, .ok _ =>
          .error (ls.map fun l => { l with path := ⟨next, ctx, r, k, n⟩ :: l.path })
      | .error ls, .error ls' =>
          .error (ls.map (fun l => { l with path := ⟨next, ctx, r, k, n⟩ :: l.path }) ++ ls')

/-! ## Fuel -/

/-- **The longest run of steps that cost no fuel**: a path takes at most this many in a row, and
the next step costs fuel, whatever it is (`Memo.freeStep`).  Each kind of step that costs none
ends by itself, as `Memo.freeStep` argues kind by kind; the bound makes every run end by
construction, so that a path that goes on spends fuel, and the search is a total function,
structural on its fuel and on this run (`goGreedyBudget`). -/
def freeRunBound : Nat := 1024

/-- A saturation step (an instance, the `kuLog`/`inLog` a match needs first, or a step
applying the goal's equations, `equationMoves`) that costs no search fuel: one of the first
`freeSaturation` on the path.  Instantiating a universal and solving an equation are
simplification, as in Tamarin's simplifier, not proof steps.  (A search takes `decomposeTermEq`
and `rewriteObserved` only from `equationMoves`; the closing suffix builds its own.)  The eager
splits, merges and orderings cost none either, nor do the collisions of fresh values, at the
context `ctx` where the step is taken.  None costs none once the path has taken `freeRunBound`
such steps in a row (`Memo.freeRun`). -/
def Memo.freeStep (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (r : Reduction Sig) : Bool :=
  decide (memo.freeRun < freeRunBound) && match r with
  | .instantiate _ _ _ | .kuLog _ _ | .inLog _ _ | .decomposeTermEq _ _
  | .rewriteObserved _ _ _ => memo.saturationSteps < freeSaturation
  -- eager splitting, merging and ordering are simplification too, and end: every split logs the
  -- `KU` of smaller terms, and is taken only when one of them is not logged yet (a union's again
  -- for a part that became an element, at most once per part), every merge equates two slots
  -- the context has, and every ordering gives a slot without a step its `coerce`
  | .kuImplicit _ _ | .kuUnique _ _ _ | .kdUnique _ _ _ | .kdBeforeKu _ _ _ => true
  -- so are the collisions of fresh values (`collisionMoves`), the only moves of these kinds a
  -- search takes, and they end too: each equates two slots, or two arguments of recorded
  -- conclusions, that the context has
  | .freshUnique _ | .chainUnique _ _ _ _ | .consumerCollide _ _ _ => true
  -- and the equations between what the context records of one step, at two slots or twice at
  -- one: each equates arguments of facts, or parameters of nodes, the context has
  | .nodeEq _ _ => true
  -- and edge uniqueness: it equates two slots the context has, or closes the branch
  | .edgeUnique _ _ => true
  -- and the substitution of a definition (`substitutionMove?`): it leaves `?x` in its defining
  -- equation only and adds no metavariable, so a path needs one per metavariable of its
  -- context at most.  It is free while the path has taken fewer than the context has
  -- metavariable names (`ctxTermCeil`: here a measure of the context, read where a substitution
  -- is taken, and no name), so a path that kept substituting would run out of fuel
  | .substitute _ _ => memo.substitutions < ctxTermCeil ctx
  -- and the solution of an equation in a group (`groupSolveMove?`): it replaces an equation of
  -- the context by a definition, and adds no metavariable
  | .solveFor _ _ _ _ => true
  -- and the rewriting of a term into its normal form (`normalizationMove?`): it adds nothing,
  -- and is taken only where it changes the context.  That a carrier's normal form is one the
  -- search finds normal again is not proved of it, so it is free while the path has taken
  -- fewer than the context has constraints: a path that kept rewriting would run out of fuel
  | .normalize _ _ => memo.normalizations < ctx.length
  -- a `splitEq` that restates a fresh premise for a collision, not one that splits an equation
  -- (`splitEqMoves`, on metavariables the context does not equate)
  | .splitEq a b => restates registry ctx a b
  | _ => false

/-- **The path's bookkeeping after the move `r`** at `ctx`, whose supply is `next`: what the move
records (`Memo.update`), and the run of steps that cost no fuel, which the move extends where it
costs none and ends where it costs some (`Memo.freeStep`).  The search takes it, and so does
`SearchReachable`. -/
def Memo.step (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) (next : Supply) : Memo Sig :=
  { Memo.update registry refs ctx memo r next with
    freeRun := if memo.freeStep registry ctx r then memo.freeRun + 1 else 0 }

/-- **The fuel left after a step**: all of it after one that costs none (`free`), one less after
one that costs some, and `none` where such a step finds none left: the search stops there, out
of fuel. -/
def fuelAfter (free : Bool) (fuel : Nat) : Option Nat :=
  if free then some fuel else
  match fuel with
  | 0 => none
  | f + 1 => some f

/-- **Each step of the search goes down**, in its fuel, and else in what is left of its run of
steps that cost no fuel (`freeRunBound`): the measure the search is a total function by, the
first two of four (the drivers order a step's cases by the last two). -/
theorem Memo.step_lt {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig} {next : Supply} {fuel fuel' : Nat}
    (h : fuelAfter (memo.freeStep registry ctx r) fuel = some fuel') (c c' d d' : Nat) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (fuel', freeRunBound - (Memo.step registry refs ctx memo r next).freeRun, c', d')
      (fuel, freeRunBound - memo.freeRun, c, d) := by
  unfold fuelAfter at h
  cases hf : memo.freeStep registry ctx r with
  | true =>
      rw [hf] at h
      cases h
      have hlt : memo.freeRun < freeRunBound := by
        simp only [Memo.freeStep, Bool.and_eq_true, decide_eq_true_eq] at hf
        exact hf.1
      refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
      simp only [Memo.step, hf, ite_true]
      omega
  | false =>
      rw [hf] at h
      cases fuel with
      | zero => cases h
      | succ f =>
          cases h
          exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

/-! ## Debug aids (test-file only) -/

mutual
/-- Node count of a plan. -/
def planSize : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => 1 + planSizeList cases
def planSizeList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => planSize p + planSizeList ps
end

mutual
/-- Depth of a plan. -/
def planDepth : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => 1 + planDepthList cases
def planDepthList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => max (planDepth p) (planDepthList ps)
end

/-- One-word tag per reduction, for compact plan rendering. -/
def reductionTag : Reduction Sig → String
  | .producer _ => "producer"
  | .freshUnique _ => "freshUnique"
  | .openExistsAction _ => "openExistsAction"
  | .decomposeFormula _ => "decomposeFormula"
  | .rewriteObserved _ _ _ => "rewriteObserved"
  | .rewriteFact _ _ _ => "rewriteFact"
  | .decomposeTermEq _ _ => "decomposeTermEq"
  | .openExistsFormula _ => "openExistsFormula"
  | .chainUnique _ _ _ _ => "chainUnique"
  | .splitEq _ _ => "splitEq"
  | .consumerCollide _ _ _ => "consumerCollide"
  | .splitAtoms _ _ => "splitAtoms"
  | .instantiate _ _ _ => "instantiate"
  | .openExistsMsg _ => "openExistsMsg"
  | .kuLog _ _ => "kuLog"
  | .kuFact _ _ => "kuFact"
  | .inLog _ _ => "inLog"
  | .kuImplicit _ _ => "kuImplicit"
  | .kuUnique _ _ _ => "kuUnique"
  | .kdUnique _ _ _ => "kdUnique"
  | .kdBeforeKu _ _ _ => "kdBeforeKu"
  | .producerAt _ _ => "producerAt"
  | .splitNotBefore _ _ => "splitNotBefore"
  | .chainStep _ _ _ _ => "chainStep"
  | .nodeEq _ _ => "nodeEq"
  | .solvePremise _ _ => "solvePremise"
  | .solveAction _ _ => "solveAction"
  | .edgeUnique _ _ => "edgeUnique"
  | .variants _ _ => "variants"
  | .irreducibleEq _ _ _ _ => "irreducibleEq"
  | .substitute _ _ => "substitute"
  | .solveFor _ _ _ _ => "solveFor"
  | .defVariants _ _ => "defVariants"
  | .sortVariants _ => "sortVariants"
  | .normalize _ _ => "normalize"

mutual
/-- Compact structural rendering: reduction tags with nested branch lists. -/
def planRender : Plan Sig → String
  | .close _ => "•"
  | .reduce r [sub] => s!"{reductionTag r} → {planRender sub}"
  | .reduce r cases => s!"{reductionTag r} [{planRenderList cases}]"
def planRenderList : List (Plan Sig) → String
  | [] => ""
  | [p] => planRender p
  | p :: ps => s!"{planRender p} | {planRenderList ps}"
end

mutual
/-- The tags of a plan's steps, in pre-order. -/
def planTags : Plan Sig → List String
  | .close _ => []
  | .reduce r cases => reductionTag r :: planTagsList cases
def planTagsList : List (Plan Sig) → List String
  | [] => []
  | p :: ps => planTags p ++ planTagsList ps
end

/-! ## Emitting a minimal plan

The greedy driver commits to the first applicable move at every node, and the
closing suffix applies every saturation move that sticks.  Both overshoot: on
nonce secrecy the plan comes out at 217 nodes where 61 suffice, and the kernel's
cost grows steeply with plan length.  Rather than shrink the result afterwards,
the two places that *create* the slack decide it as they build:

* a step whose continuation already checks without it is not emitted at all —
  at any position in a chain, tail first, so dropping one exposes the next
  (`minimizeChain`);
* the greedy driver applies that to every node as it returns, and because
  children are finished first a single bottom-up pass reaches the fixpoint
  (`goGreedyMin`).

Measured on this corpus: nonce secrecy 217 nodes → 61, injective agreement
51 → 24 (the hand-written plan has 27 nodes), which is exactly what a separate
post-hoc minimizer finds — but produced directly, in one pass.

Both tests are the *verified* checker run on the candidate, so this is choice,
not trust: whatever is emitted is checked again. -/

/-- Drop every step a linear chain does not need — at any position, not just at
the head: the tail is minimized first, then this step is tested against the
minimized tail.  The tail is not minimized again once the step is dropped: a tail
step needed with the step's constraints present is still needed without them (the
checker only accepts more with more constraints), so that pass would find nothing,
and repeating it after each drop made the cost grow with every dropped step.
(`goGreedyMin` applies `dropStep` at every node; a suffix chain is assembled by
`buildSuffixChain` and needs this.) -/
partial def minimizeChain (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (next : Supply) (ctx : Ctx Sig) :
    Plan Sig → Plan Sig
  | .reduce r [sub] =>
      match prunedCases registry refs next ctx r with
      | some [c] =>
          let sub' := minimizeChain registry refs c.1 c.2 sub
          if planChecks registry refs next ctx sub' then sub' else .reduce r [sub']
      | _ => .reduce r [sub]
  | p => p

/-- **A plan the search keeps where it minimises one** at `ctx`, whose supply is `next`: one the
checker over the traces the criteria keep, with their data `D`, accepts there (`planChecksR`), and
whose steps' data apply no destructor (`Plan.dataConstructorOnly`), as those of the moves the
search takes do.  The test by which a minimised plan is kept (`tryCloseSuffixMin`, `dropStep`),
so that the minimisation needs no proof. -/
def planKept (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (p : Plan Sig) : Bool :=
  planChecksR registry refs D next ctx p && p.dataConstructorOnly

/-- **The plans the closing suffix proposes** at `ctx`, whose supply is `next`: none where it does
not close the leaf, the leaf closed where it closes without a move, and else the chain it builds,
minimised (`minimizeChain`), and then as built.  Untrusted: `tryCloseSuffixMin` keeps the first
the search keeps (`planKept`). -/
def suffixCandidates (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (next : Supply) (ctx : Ctx Sig)
    (substituted : Bool := false) : List (Plan Sig) :=
  -- the closing suffix is the same over every trace and over non-redundant traces
  let (n0, ms0) := applyPhase registry refs (next, ctx)
    (producerMoves registry refs {} ctx {} next)
  let (n1a, ms1a) := applyPhase registry refs n0
    (freshUniqueMovesE registry n0.2 ++ chainUniqueMoves registry n0.2 n0.1
      ++ consumerCollideMoves registry n0.2 n0.1 substituted)
  -- steps the collisions identified are merged: their nodes are one instance
  let (n1, ms1b) := applyPhase registry refs n1a (nodeEqMoves registry n1a.2)
  let ms1 := ms1a ++ ms1b
  let (n2, ms2) := applyPhaseIter registry refs decomposeTermEqMoves 4 n1
  -- under a carrier with equations the leaf closers compare actions after substituting the
  -- definitions, so renaming observations along equations adds nothing
  let (n3, ms3) := if registry.theory.constructorStructural
    then applyPhaseIter registry refs rewriteObservedMoves 4 n2 else (n2, [])
  if leafCloses registry n3.2 then
    let ms := ms0 ++ ms1 ++ ms2 ++ ms3
    if ms.isEmpty then [.close .contra]
    else match buildSuffixChain registry refs next ctx ms with
      | some chain => [minimizeChain registry refs next ctx chain, chain]
      | none => []
  else []

/-- **The closing suffix** at `ctx`, whose supply is `next`, if it closes the leaf, emitting only
the moves the closure needs: the first plan the suffix proposes (`suffixCandidates`: its chain
minimised, then as built) that the search keeps at `ctx` (`planKept`: the checker over the traces
the criteria keep, with their data `D`, accepts it, the test by which the search drops a step,
`dropStep`, and its steps' data apply no destructor).  So the minimisation needs no proof, and
stays untrusted: a minimised chain the test refuses gives way to the chain as built, and the plan
is one the test accepts by construction (`tryCloseSuffixMin_kept`).  `D` also says whether the
context's definitions are substituted (`CriteriaData.eagerSubstitution`). -/
def tryCloseSuffixMin (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Option (Plan Sig) :=
  (suffixCandidates registry refs next ctx D.eagerSubstitution).find?
    (planKept registry refs D next ctx)

/-- **The closing suffix's plan is one the checker accepts** at the context, over the traces the
criteria keep, and its steps' data apply no destructor: it is chosen by that test. -/
theorem tryCloseSuffixMin_kept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {p : Plan Sig} (h : tryCloseSuffixMin registry refs D next ctx = some p) :
    planKept registry refs D next ctx p = true :=
  List.find?_some h

/-! ### A substitution the kernel does not need

The search substitutes a definition as soon as the context has it, and finds the rest of its
plan on the substituted context, so the steps below name what they are about under the new
spelling: `KU('g'^~x)` where the context had `KU(?X)`.  As a plan, the substitution is then
needed by every such step, and each definition would cost a node, where Tamarin's substitution
costs none.  Most of those steps do the same on the context as it was, named under the old
spelling: the checker's readers resolve definitions themselves.  So a substitution is dropped
from the plan when the plan below it checks without it, once each step that the context then
refuses is spelled with `?x` for `t` again (`respell`).  The substitution stays where a step
needs the substituted context itself: the chase of `KU('g'^~x)`, which the context has only as
`KU(?X)`.  The test is the checker's, as for every step the search drops (`dropStep`). -/

/-- The formula with the pattern `t` spelled `?x`. -/
def respellFormula (x : TermMetaId) (t : Sig.GTermPattern) : NNFFormula Sig → NNFFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom b (.action A i) => .atom b (.action (A.replaceP t (.metaVar x)) i)
  | .atom b (.mEq p q) => .atom b (.mEq (p.replaceP t (.metaVar x)) (q.replaceP t (.metaVar x)))
  | .atom b a => .atom b a
  | .and l r => .and (respellFormula x t l) (respellFormula x t r)
  | .or l r => .or (respellFormula x t l) (respellFormula x t r)
  | .allM s y b => .allM s y (respellFormula x t b)
  | .exM s y b => .exM s y (respellFormula x t b)
  | .allT i b => .allT i (respellFormula x t b)
  | .exT i b => .exT i (respellFormula x t b)

/-- **The reduction with the pattern `t` spelled `?x`**, in every pattern it names: the step a
plan found after `substitute x t` takes, as it is named before the substitution. -/
def respellReduction (x : TermMetaId) (t : Sig.GTermPattern) : Reduction Sig → Reduction Sig :=
  let rp := fun (p : Sig.GTermPattern) => p.replaceP t (.metaVar x)
  let rf := fun (F : GFactPattern Sig) => F.replaceP t (.metaVar x)
  let ra := fun (A : GActionPattern Sig) => A.replaceP t (.metaVar x)
  let rφ := respellFormula x t
  let rm := fun (m : TermMetaId) => match rp (.metaVar m) with
    | .metaVar m' => m'
    | _ => m
  fun r => match r with
  | .producer F => .producer (rf F)
  | .freshUnique n => .freshUnique (rp n)
  | .openExistsAction φ => .openExistsAction (rφ φ)
  | .decomposeFormula φ => .decomposeFormula (rφ φ)
  | .rewriteObserved A src dst => .rewriteObserved (ra A) (rp src) (rp dst)
  | .rewriteFact F src dst => .rewriteFact (rf F) (rp src) (rp dst)
  | .decomposeTermEq l r => .decomposeTermEq (rp l) (rp r)
  | .openExistsFormula φ => .openExistsFormula (rφ φ)
  | .chainUnique A n chain off => .chainUnique (ra A) (rp n) (chain.map rf) off
  | .splitEq a b => .splitEq (rm a) (rm b)
  | .consumerCollide n chain off => .consumerCollide (rp n) (chain.map rf) off
  | .splitAtoms l r => .splitAtoms (rp l) (rp r)
  | .instantiate φ σ ρ => .instantiate (rφ φ) (σ.map fun (m, p) => (m, rp p)) ρ
  | .openExistsMsg φ => .openExistsMsg (rφ φ)
  | .kuLog p s => .kuLog (rp p) s
  | .kuFact p j => .kuFact (rp p) j
  | .inLog p s => .inLog (rp p) s
  | .kuImplicit p j => .kuImplicit (rp p) j
  | .kuUnique p i j => .kuUnique (rp p) i j
  | .kdUnique p i j => .kdUnique (rp p) i j
  | .kdBeforeKu p i j => .kdBeforeKu (rp p) i j
  | .producerAt F s => .producerAt (rf F) s
  | .chainStep s k u l => .chainStep s k u l
  | .solveAction s A => .solveAction s (ra A)
  | .variants l r => .variants (rp l) (rp r)
  | .irreducibleEq l r p q => .irreducibleEq (rp l) (rp r) (rp p) (rp q)
  | .substitute y u => .substitute (rm y) (rp u)
  | .solveFor l r y u => .solveFor (rp l) (rp r) (rm y) (rp u)
  | .defVariants y u => .defVariants (rm y) (rp u)
  | .sortVariants (.isFresh u) => .sortVariants (.isFresh (rp u))
  | .sortVariants (.isConst u) => .sortVariants (.isConst (rp u))
  | .normalize p q => .normalize (rp p) (rp q)
  | .splitNotBefore i j => .splitNotBefore i j
  | .nodeEq s u => .nodeEq s u
  | .solvePremise s l => .solvePremise s l
  | .edgeUnique e₁ e₂ => .edgeUnique e₁ e₂

mutual
/-- **A plan found after `substitute x t`, as a plan of `ctx`, which lacks the substitution**:
each step as the plan has it where the checker takes it at the context reached, with as many
cases as the plan has sub-plans, and otherwise with `t` spelled `?x` (`respellReduction`); each
leaf closed as the search closes one.  `none` when a step is taken neither way, or a leaf does
not close: the plan needs the substitution.  A plan that checks at `ctx` as it is, is returned
as it is.  Below a substitution `substitute y u` that the plan keeps, `t` is spelled with `?y`
replaced too. -/
partial def respell (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (next : Supply) (ctx : Ctx Sig) : Plan Sig → Option (Plan Sig)
  | .close c => if leafCloses registry ctx || patternCloses D ctx then some (.close c) else none
  | .reduce r cases =>
      let attempt := fun (r : Reduction Sig) =>
        match prunedCasesR registry refs D next ctx r with
        | some ctxs => if ctxs.length == cases.length then some (r, ctxs) else none
        | none => none
      match (attempt r).orElse fun _ => attempt (respellReduction x t r) with
      | none => none
      | some (r', ctxs) =>
          let t' := match r' with
            | .substitute y u => t.subst (substAt y u)
            | _ => t
          (respellList registry refs D x t' ctxs cases).map (.reduce r' ·)
/-- Companion of `respell`. -/
partial def respellList (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) :
    List (Supply × Ctx Sig) → List (Plan Sig) → Option (List (Plan Sig))
  | [], [] => some []
  | c :: ctxs, plan :: plans =>
      match respell registry refs D x t c.1 c.2 plan with
      | some p => (respellList registry refs D x t ctxs plans).map (p :: ·)
      | none => none
  | _, _ => none
end

/-- Drop a single-branch step whose continuation checks without it.  One test per node:
the continuation is already minimal where it stands, so re-minimizing it here (as
`minimizeChain` does for a closing suffix) would re-check the same subtree once per
ancestor, which on a deep plan costs more than the search.  The test is the checker over the
traces the criteria keep, with the data `D` it is given: `goGreedyMin`, which closes a leaf by a
pattern, passes the criteria's data, and `outline`, which does not, passes it without the
patterns (`CriteriaData.withoutPatterns`).  A substitution is tested with the steps below it
spelled as before it where the context without it refuses them (`respell`), and the respelled
plan is kept only where the same test accepts it at `ctx`, its steps' data applying no destructor
(`planKept`): so every plan `dropStep` returns in place of its argument is one that test accepts,
and the minimisation, `respell` too, stays untrusted. -/
def dropStep (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Plan Sig → Plan Sig
  -- a substitution is dropped when the plan below it checks without it, its steps spelled as
  -- before the substitution where they have to be (`respell`)
  | .reduce (.substitute x t) [sub] =>
      ((respell registry refs D x t next ctx sub).filter (planKept registry refs D next ctx)).getD
        (.reduce (.substitute x t) [sub])
  | .reduce r [sub] =>
      if planChecksR registry refs D next ctx sub then sub else .reduce r [sub]
  | p => p

/-- The number of open leaves that one subtree below an attacker move by the rules or a chain may
leave before the search explores the subtree's later cases by the steps that cost no fuel only
(`goGreedyBudget`).  Such a subtree explores sessions that a source would have summarized.  A
search that fails in such a subtree fails with leaves in the hundreds as the fuel grows (on
LAK06's reader agreement, over xor, 146 leaves at fuel 10 and 322 at fuel 14, by the search
alone).  A search that succeeds leaves no open leaf, so the budget changes no plan. -/
def rawLeafBound : Nat := 8

/-- The move works on an attacker fact no source abstracts, by the rules or by a chain
(`rawAttackerMoves`, `chainMoves`), at `ctx` whose supply is `next`. -/
def rawMove (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (next : Supply) : Reduction Sig → Bool
  | .producer F | .producerAt F _ =>
      (match F with | .KU _ | .KD _ => true | _ => false) &&
        match (registry.resolveSources refs F).refined with
        | some rs => (rs.alternatives next (readCtx ctx)).isNone
        | none => true
  | .solvePremise t l =>
      match ((nodesAt ctx t).head?).bind (·.premise? l) with
      | some (.KD _) | some (.Out _) => true
      | _ => false
  | .chainStep _ _ _ _ => true
  | _ => false

/-- **The fuel with which the search explores a case**, under the budget of open leaves `budget`
(`goGreedyBudget`): the fuel that the step left, or none once the budget is spent. -/
def caseFuel (budget : Option Nat) (fuel : Nat) : Nat :=
  if budget == some 0 then 0 else fuel

/-- The search explores a case with no more fuel than its step left. -/
theorem caseFuel_le (budget : Option Nat) (fuel : Nat) : caseFuel budget fuel ≤ fuel := by
  unfold caseFuel
  split <;> omega

/-- **A case is smaller than its step's list of cases** in the measure that makes the search a
total function: its fuel is smaller, or its fuel is equal and the last two components are
smaller. -/
theorem caseFuel_lex (budget : Option Nat) (fuel x n : Nat) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (caseFuel budget fuel, x, 0, 0) (fuel, x, 1, n) := by
  rcases Nat.lt_or_ge (caseFuel budget fuel) fuel with h | h
  · exact Prod.Lex.left _ _ h
  · rw [show caseFuel budget fuel = fuel from Nat.le_antisymm (caseFuel_le budget fuel) h]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ Nat.zero_lt_one))

/-- **What the search does at a leaf**, the context `ctx` with its supply `next` and its path's
bookkeeping `memo`: it closes it at once, by a plan; it has no move there; or it takes a move,
and goes to each of its cases. -/
inductive SearchStep (Sig : GProtocolSignature) where
  /-- It closes the leaf at once, by this plan. -/
  | closes (plan : Plan Sig)
  /-- No move is accepted there. -/
  | stuck
  /-- It takes the move `r`, whose cases, each with its supply, are `cases`. -/
  | move (r : Reduction Sig) (cases : List (Supply × Ctx Sig))

/-- **The search's step at a leaf**: it closes the leaf at once, by its leaf test or a forbidden
pattern of the criteria (`patternCloses`), and else by the closing suffix (`tryCloseSuffixMin`);
or it takes the first move `acceptedMoves` offers; or it has none.  One function for the search
(`goGreedyBudget`) and for its model (`SearchReachable`, `searchStep_eq_move`): the model takes
the same steps. -/
def searchStep (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) : SearchStep Sig :=
  -- the leaf closer reads the expansion, which it computes, and the nodes; a pattern is given
  -- the context, with its nodes
  if leafCloses registry ctx || patternCloses D ctx then .closes (.close .contra)
  else match tryCloseSuffixMin registry refs D next ctx with
    | some suffix => .closes suffix
    | none =>
      match acceptedMoves registry refs D ctx memo next with
      | [] => .stuck
      | (r, cases) :: _ => .move r cases

/-- **What a step's cases give it**: the plan of the move `r` at `ctx`, whose supply is `next`,
with the `n` plans of its cases, minimal (`dropStep`); or the open leaves of the cases that fail,
each with the step on its path (`combineBranches`); or none, where a case was not explored. -/
def stepResult (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat)
    (results : List (Except (List (OpenLeaf Sig)) (Plan Sig))) :
    Except (List (OpenLeaf Sig)) (Plan Sig) :=
  match combineBranches next ctx r n 0 results with
  | .error ls => .error ls
  | .ok subs =>
      if subs.length == n then .ok (dropStep registry refs D next ctx (.reduce r subs))
      else .error []

mutual
/-- **The greedy search**, emitting a minimal plan: steps its own continuation does not need are
dropped as the node returns.  At a context with its supply and its path's bookkeeping it takes
the search's step (`searchStep`): a leaf it closes at once is closed; at one where it has no move
it fails with the leaf; else it takes the move, with the fuel the move leaves (`fuelAfter`: a
step that costs none, `Memo.freeStep`, is taken with none left too, and one that costs some,
without any, is not: the search fails with the leaf, out of fuel), records it (`Memo.step`), and
goes to each case of the move with the case's supply, as the plan checker will.

**A budget of open leaves.**  Below an attacker move by the rules or a chain (`rawMove`) the
cases share a budget of `rawLeafBound` open leaves, which `budget` is (`none` outside such a
subtree): they are explored in turn, each with what the earlier ones left of it; once it is
spent, the search still explores the later cases, but by the steps that cost no fuel only
(`goGreedyCases`).  The search drops no case.  Each later case ends in one of three ways: the
search closes it; it reaches a leaf with no move; or it reaches a leaf whose move costs fuel, and
the search fails there, out of fuel, and marks the leaf as not explored (`OpenLeaf.unexplored`).
Returns what is left of the budget.

The search is a total function: each step goes down in its fuel, and else in what is left of its
run of steps that cost none (`Memo.step_lt`). -/
def goGreedyBudget (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) :
    Except (List (OpenLeaf Sig)) (Plan Sig) × Option Nat :=
  match searchStep registry refs D next ctx memo with
  | .closes plan => (.ok plan, budget)
  | .stuck => (.error [{ next, ctx, memo, fuelOut := false }], budget.map (· - 1))
  | .move r cases =>
      -- a simplification is not a proof step and costs no fuel (`Memo.freeStep`), so it is
      -- taken without any left too
      match h : fuelAfter (memo.freeStep registry ctx r) fuel with
      | none =>
          -- past the budget, the search explores a case with no fuel and does not take its move
          (.error [{ next, ctx, memo, fuelOut := true, unexplored := budget == some 0 }],
            budget.map (· - 1))
      | some fuel' =>
          -- below an attacker move by the rules or a chain, the cases share a budget of open
          -- leaves, unless they share one already
          let inner := if budget.isNone && rawMove registry refs ctx next r then some rawLeafBound
            else budget
          let res := goGreedyCases registry refs D inner fuel'
            (Memo.step registry refs ctx memo r next) cases
          (stepResult registry refs D next ctx r cases.length res.1,
            -- a budget this step opened is its cases' alone
            if budget.isNone then none else res.2)
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt h _ _ _ _

/-- The search explores the cases of a step, each with its supply, in turn, under the budget of
`goGreedyBudget`.  Once the budget is spent, it explores a case with no fuel (`caseFuel`), that is,
by the steps that cost none. -/
def goGreedyCases (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (memo : Memo Sig) :
    List (Supply × Ctx Sig) → List (Except (List (OpenLeaf Sig)) (Plan Sig)) × Option Nat
  | [] => ([], budget)
  | c :: cs =>
      let res := goGreedyBudget registry refs D budget (caseFuel budget fuel) c.1 c.2 memo
      let rest := goGreedyCases registry refs D res.2 fuel memo cs
      (res.1 :: rest.1, rest.2)
termination_by cs => (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  · exact caseFuel_lex budget fuel _ _
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **The greedy search `certify` runs** (`synthPlanE`): `goGreedyBudget` with no budget, which
it opens below an attacker move by the rules or a chain. -/
def goGreedyMin (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat) (next : Supply)
    (ctx : Ctx Sig) (memo : Memo Sig) : Except (List (OpenLeaf Sig)) (Plan Sig) :=
  (goGreedyBudget registry refs D none fuel next ctx memo).1

/-- The plan `certify` and `certify_leaf` hand to the kernel: the one greedy search, from the empty
memo and the context's ceilings, the supply the plan checker starts from (`checkLeafPlan`),
emitting a minimal plan (`goGreedyMin`).  Every guarded universal of the context is
instantiated as soon as its guard matches, the negated goal's and the seeded lemmas' alike, as
Tamarin's simplifier does.  The search runs once: when it fails, it returns the leaves it could
not close, the report names the most telling (`SearchGoals.pickFailure`), and no other search
runs.  A lemma can cost plan size: every useful instance is taken, and one that the proof turns
out not to need stays in the plan when later steps open what it added. -/
def synthPlanE (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Except (List (OpenLeaf Sig)) (Plan Sig) :=
  goGreedyMin registry refs D fuel (Supply.ofCtx ctx) ctx {}

/-- `synthPlanE`'s plan, minimal and encoded. -/
def synthPlanData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Option Checker.PlanD :=
  match synthPlanE registry refs D fuel ctx with
  | .ok plan => Checker.encodePlan registry plan
  | .error _ => none

/-- The plan `synthPlanE` finds, if any. -/
def synthPlan? (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Option (Plan Sig) :=
  (synthPlanE registry refs D fuel ctx).toOption

/-! ## What the step tactics ask

The step tactics take one step at a time, or build a refutation whose stuck leaves stay open.
Each asks the search, compiled, what to do at its leaf, and puts only the answer into the
proof, rebuilt as a literal term: a reduction, which the kernel re-derives with
`checkReductionR_step`, or a plan, which it checks, with an explicit leaf for every case,
with `checkLeafPlan_sound` (`LeafHints`).  The answers are encoded (`Checker.RedD`,
`Search.LeafPlanData`) in `LeafHints` (`closingPlanData`) and, with the reports of their dead ends,
in `SearchGoals` (`nodeStep`, `outlineData`, `certifyData`). -/

/-- The plan that closes the leaf `ctx`, whose supply is `next`, at once, if there is one: the
checker's leaf closer, or else the closing suffix, chosen with the criteria's data `D`. -/
def closingPlan? (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Option (Plan Sig) :=
  if leafCloses registry ctx then some (.close .contra)
  else tryCloseSuffixMin registry refs D next ctx

/-- A refutation whose stuck leaves stay open: what `refute` builds.  A subtree the search
closes is one plan, which the kernel checks at once; the steps above an open leaf are taken one
by one. -/
inductive Outline (Sig : GProtocolSignature) where
  /-- The context, and the plan that closes it. -/
  | closed (ctx : Ctx Sig) (plan : Plan Sig)
  | stuck (leaf : OpenLeaf Sig)
  | step (r : Reduction Sig) (cases : List (Outline Sig))

instance : Inhabited (Outline Sig) :=
  ⟨.stuck { next := ⟨0, 0⟩, ctx := [], memo := {}, fuelOut := false }⟩

/-- The plans of `os`, if every one is closed. -/
def Outline.allClosed : List (Outline Sig) → Option (List (Plan Sig))
  | [] => some []
  | .closed _ p :: os => (allClosed os).map (p :: ·)
  | _ :: _ => none

/-- `outline` with an optional budget of stuck leaves, as `goGreedyBudget` has below an attacker
move by the rules or a chain: once it is spent, a later case is left stuck, unexplored, for the
step tactics to continue from by hand.  Returns what is left of the budget.  Every node, the
unexplored ones too, starts from its context's ceilings, as in `outline`. -/
def outlineB (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (outer : Option Nat)
    (fuel : Nat) (ctx : Ctx Sig) (memo : Memo Sig) : Outline Sig × Option Nat :=
    let spend := outer.map (· - 1)
    let next := Supply.ofCtx ctx
    match closingPlan? registry refs D.withoutPatterns next ctx with
    | some p => (.closed ctx p, outer)
    | none =>
      match acceptedMoves registry refs D ctx memo next with
      | [] => (.stuck { next, ctx, memo, fuelOut := false }, spend)
      | (r, cases) :: _ =>
        match _h : fuelAfter (memo.freeStep registry ctx r) fuel with
        | none => (.stuck { next, ctx, memo, fuelOut := true }, spend)
        | some fuel' =>
        let memo' := Memo.step registry refs ctx memo r next
        let budget := if outer.isNone && rawMove registry refs ctx next r then some rawLeafBound
          else outer
        let (subs, left) := cases.foldl (fun (acc : List (Outline Sig) × Option Nat) c =>
          match acc.2 with
          | some 0 =>
              (acc.1 ++ [.stuck { next := Supply.ofCtx c.2, ctx := c.2, memo := memo',
                                  fuelOut := false, unexplored := true }],
                some 0)
          | b =>
              let (o, b') := outlineB registry refs D b fuel' c.2 memo'
              (acc.1 ++ [o], b')) ([], budget)
        -- a budget this step opened is its cases' alone
        let left := if outer.isNone then none else left
        let plans := (Outline.allClosed subs).filter fun _ =>
          cases.all fun c => c.1 == Supply.ofCtx c.2
        match plans with
        | some ps =>
            (.closed ctx (dropStep registry refs D.withoutPatterns next ctx (.reduce r ps)), left)
        | none => (.step r subs, left)
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt _h _ _ _ _

/-- `goGreedyMin`, keeping the leaves it cannot close open instead of failing: a leaf where no
move is accepted, or where the fuel runs out, is `stuck` (the path of an outline's leaf is the
outline itself, so it is not recorded), and a node whose cases all close is
one minimal plan (so when every leaf closes, the whole outline is `goGreedyMin`'s plan, but for
the leaves `goGreedyMin` closes by a forbidden pattern of the criteria: an outline closes a leaf
by the checker's closer only, and minimizes without the patterns, so that each of its plans
checks where the step tactics check it).  Fuel is spent as there: the first `freeSaturation`
saturation steps on a path cost none, and below an attacker move by the rules or a chain the
stuck leaves share a budget (`outlineB`).

**New names.**  A step tactic checks one reduction on a context by itself, from the context's
ceilings (`checkReductionR`), and a closed subtree's plan from its root's (`checkLeafPlan`).  So
every node of an outline starts from its context's ceilings, and a node whose cases all close
becomes one plan only where each case's supply, as the plan checker will carry it, is the case's
ceilings, from which the case's plan was found: that is so unless the step dropped the last
occurrence of a name.  Otherwise the node stays a step, and its cases are checked one by one. -/
def outline (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) :
    Nat → Ctx Sig → Memo Sig → Outline Sig
  | fuel, ctx, memo => (outlineB registry refs D none fuel ctx memo).1

end Tamalean.Core.Refutation.Search
