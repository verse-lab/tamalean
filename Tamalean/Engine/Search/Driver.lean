module

public import Tamalean.Engine.Search.Goals
public import Tamalean.Engine.Search.Injective
public import Tamalean.Engine.Search.PlanEncoding

/-!
# The search's driver: its tiers, its fuel and its loop

The move generators and the readers of a context are in `RefutationSearch.lean`; the open goals
of a leaf, which the solved check reports, in `Goals.lean`.  This module is above both: it gives
the moves of a leaf (`acceptedMoves`): the simplification tiers' (`simplificationMove?`), else
the goal moves, from the splits and the chases to the moves a leaf that is not yet a trace still
needs (`completionMoves`), the chases the bounds deferred and the moves the loop backstops
deferred (`goalTiers`); it ranks the goal moves by the heuristic and takes the first whose cases
the checker gives, computing the cases of no other (`pickedMove?`); it counts
the fuel (`Memo.freeStep`, `Memo.step`); it gives the search's step at a leaf as its model reads
it (`contradiction?`, `searchStep`); and it settles the plan the search hands up from a step
(`stepResult`).  The search itself, step by step, is in `Step.lean` (`goUntil`, `synthPlanE`,
`synthPlanUntil`).  It also runs the step tactics' outline (`outline`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The later tiers: a leaf that is not yet a trace, and the deferred moves -/

/-- **The occurrence moves**, for the goals of the reader at a premise position that no edge ends
at (`SolvedForm.unsuppliedGoals`, which the solved check reports from), of a fact pattern this path
has chased: the frontmost occurrence of a pattern is `producerMoves`' to chase, under its gates,
and the others are solved here, at their positions.

**A premise position is solved once per path**, whether or not the path chased its occurrence:
by `solvePremise`, whose case's edge closes the position.  So a node with two premises of one
linear fact, `[St(x), St(x)]`, gets both positions solved: they are two goals.  The search's last
tier solves every such position, whatever the path chased (`supplyMoves`). -/
@[expose] def producerAtMoves (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  if memo.chased.isEmpty then [] else
  (SolvedForm.unsuppliedGoals ctx).filterMap fun g => match g with
    | .unsupplied F s l => if memo.chased.contains F then some (.solvePremise s l) else none
    | _ => none

/-- **The moves for a leaf that is not yet a trace**, in the order they are tried: the
equations on their substituted sides, the negated orderings, the actions observed at a step,
the premise positions without a supplier, and two atoms of an equation in a group, split into
equal or apart (`groupAtomMoves`). -/
@[expose] def completionMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig) :=
  resolvedEquationMoves registry ctx ++ notBeforeMoves ctx ++ stepActionMoves registry ctx
    ++ producerAtMoves ctx memo ++ groupAtomMoves registry ctx memo

/-- **The moves for every premise position that no edge ends at**, one for each goal of the
reader (`SolvedForm.unsuppliedGoals`), whatever the path's bookkeeping says: its solution there
(`solvePremise`), whose every case adds the edge into it.  The search's last tier proposes them
last: the earlier tiers propose the moves for the goals that the bookkeeping does not defer
(`producerMoves`, `producerAtMoves`), so these are the goals that it defers: a position whose
fact the path chased already, and a fact that the search does not track (`openPremises`: an edge
solves every occurrence of the fact as the search reads the edges, or the fact is a copy under
the renaming that the merges give). -/
@[expose] def supplyMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  (SolvedForm.unsuppliedGoals ctx).filterMap fun g => match g with
    | .unsupplied _ s l => some (.solvePremise s l)
    | _ => none

/-- **The search's last tier takes the origin of the action `A` at a slot without a rule**
(`actionMoves`): `A` is a `KU` or a `K`, and the criteria's data `D` merge two loggings of one
`KU` (`CriteriaData.kuUnique`). -/
@[expose] def knowledgeOrigin (D : CriteriaData Sig) : GActionPattern Sig → Bool
  | .KU _ | .K _ => D.kuUnique
  | _ => false

/-- **The moves for the observed actions at a step that no instance of the step's class logs**,
one for each such goal of the reader (`SolvedForm.actionGoals`): its origin (`solveAction`).  At
a slot with a rule, the origin's cases equate the action with one of the slot's node.  The
earlier tiers propose the origin of such an action (`stepActionMoves`), except where an
attacker's rule at its slot could log it; the search's last tier proposes these moves last.

At a slot without a rule, a `KU` or a `K` gets its origin here too, where the criteria's data
`D` merge two loggings of one `KU` (`CriteriaData.kuUnique`, which the built-in criteria have):
the cases of the rules that log it, or of the entry of the source table that applies, each with
a step at the slot.  The earlier tiers take the origin of such a `KU` only where a source applies
to it (`originMove?`), as Tamarin does.  Where the criteria do not merge, the search does not
propose it, and keeps the attacks it finds: on `known_late` (`Test/Search/ReportedTraces.lean`),
whose criteria are not the built-in ones, the origin would close the case whose leaf the attack
is built from, and the attack would come from the leaf of the other case, which logs one `KU`
twice with no merge, a longer trace that derives the name twice.  The reader reads no
certificate for these goals but the instances of the context's nodes. -/
@[expose] def actionMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let rc := readCtx ctx
  (SolvedForm.actionGoals registry
      (SolvedForm.View.of registry rc (({} : SolvedForm.Certificate Sig).withNodes ctx)) rc).filterMap
    fun g => match g with
      | .foreignAction A s =>
          if hasRuleAt ctx s || knowledgeOrigin D A then some (.solveAction s A) else none
      | _ => none

/-- **The solutions of the premise `F` of the nodes at `#s`**, at each of their positions with it,
whether an edge ends there or not (`nodePremisePositions`): the move for a fact in a state at `#s`
that nothing explains, where the fact is a node's premise. -/
@[expose] def positionMoves (ctx : Ctx Sig) (F : GFactPattern Sig) (s : TimeMetaId) :
    List (Reduction Sig) :=
  (nodePremisePositions ctx).filterMap fun (t, l, P) =>
    if t == s && P == F then some (.solvePremise s l) else none

/-- **The moves for a `KU` that nothing explains**, which the leaf needs at `#s`: for the `KU t`
that a node of `ctx` has as a premise at `#s` (`rc` is the expansion of `ctx`), the origin of its
logging before `#s` (`loggedKUBefore?`, `solveAction`), as the search solves it
(`rawAttackerMove?`), then its solution at the premise positions of the nodes there
(`positionMoves`); the same solution for the `In t` it places there; and, at a slot where the
expansion records no rule, the origin of the `KU t` and of the `K t` of a sending step logged there
(`solveAction`). -/
@[expose] def explainKUMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx rc : Ctx Sig) (t : Sig.GTermPattern)
    (s : TimeMetaId) : List (Reduction Sig) :=
  (if ctx.hasPremise (.KU t) s then
      (let defs := ctxDefs registry.theory rc
       match loggedKUBefore? ctx rc (resolveN defs (defs.length + 1)) t s with
       | some (p, t') => [Reduction.solveAction p (.KU t')]
       | none => []) ++ positionMoves ctx (.KU t) s
    else []) ++
    (if ctx.hasPremise (.In t) s then positionMoves ctx (.In t) s else []) ++
    if hasRuleAt ctx s then [] else
      (if rc.contains (.observed (.KU t) s) then [.solveAction s (.KU t)] else []) ++
        (if rc.contains (.observed (.K t) s) then [.solveAction s (.K t)] else [])

/-- The solution of the `KD t` in a state at `#s` at an open position of a step there whose premise
it is (`openPosition?`), by its chain. -/
@[expose] def kdPositionMoves (ctx : Ctx Sig) (t : Sig.GTermPattern) (s : TimeMetaId) :
    List (Reduction Sig) :=
  match openPosition? ctx (.KD t) s with
  | some l => [.solvePremise s l]
  | none => []

/-- **The moves for a `KD` that nothing explains**, which the leaf needs at `#s` as `need` says:
for the premise `l` of the step at `#s`, its solution by a chain (`solvePremise`), as
`rawAttackerMoves` solves it; then, for the `KD t` that a node of `ctx` has as a premise at `#s`,
its solution by a chain at an open position of a step at `#s` whose premise it is
(`kdPositionMoves`), then at every position of a node there with it (`positionMoves`). -/
@[expose] def explainKDMoves (ctx : Ctx Sig) (t : Sig.GTermPattern) (s : TimeMetaId)
    (need : SolvedForm.Need) : List (Reduction Sig) :=
  let chase := if ctx.hasPremise (.KD t) s then
      kdPositionMoves ctx t s ++ positionMoves ctx (.KD t) s
    else []
  match need with
  | .premise l => .solvePremise s l :: chase
  | _ => chase

/-- **The moves for every `KU` and `KD` that nothing explains**, one group for each such goal of
the reader (`SolvedForm.attackerGoals`), read as the solved check reads the leaf, whatever the
bookkeeping says (`explainKUMoves`, `explainKDMoves`).  The search's last tier proposes them last: the earlier
tiers propose the moves for the goals that the bookkeeping, the criteria and the search's readings
do not defer, so these are the goals that they defer: a fact the path chased already, or that the
search does not track (`openPremises`), a `KU` that the search reads as trivial or concluded
where the check does not, a `KD` in a state at no open position of a node, and a source table,
whose entries the earlier tiers take instead. -/
@[expose] def explainMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let rc := readCtx ctx
  let cert := ({} : SolvedForm.Certificate Sig).withNodes ctx
  let v := SolvedForm.View.of registry rc cert
  (SolvedForm.attackerGoals registry D v ctx cert).flatMap fun g => match g with
    | .unexplained (.KU t) s _ => explainKUMoves registry ctx rc t s
    | .unexplained (.KD t) s need => explainKDMoves ctx t s need
    | _ => []

/-- **The moves that record where a message variable comes from**, at a leaf with a `KD` of a
message variable that nothing constrains: the reader's goals of that kind
(`SolvedForm.orderGoals`, where the criteria order deconstruction before construction).  In a
model whose rules bind the variables of their conclusions in their premises
(`GRuleRegistry.Grounded`), such a variable came into the protocol in a message the attacker
sent, so a `KU` of it comes before the step that concludes its `KD`.  Once the leaf records that
way, the ordering moves close it: they order the step before the `KU`, and the orderings have a
cycle (Tamarin's forbidden chain from a message variable).  The check does not need the whole
way, so the leaf can lack it.  For every variable of these goals, the search proposes
* the solution (`solvePremise`) of a premise of a step that carries the variable, where no edge
  and no chain ends at the premise: an output, a persistent protocol fact, an `Fr` or a `KD`.
  Each case adds the edge, which orders the supplier before the step.
A received message has its sending step already, which the checker adds with the step that
receives it (`withExploit`), with its `KU` logged before it.
The search's last tier proposes these moves after every other move (`goalTiers`). -/
@[expose] def provenanceMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let rc := readCtx ctx
  let v := SolvedForm.View.of registry rc (({} : SolvedForm.Certificate Sig).withNodes ctx)
  -- the variables of the reader's goals of a `KD` of a message variable
  let vars := (SolvedForm.orderGoals registry D v ctx (Resolved.of registry rc)).filterMap
    fun g => match g with
      | .kdOfVariable t _ =>
          match v.res t with
          | .metaVar m => some m
          | _ => none
      | _ => none
  if vars.isEmpty then [] else
  let carries := fun (F : GFactPattern Sig) => (v.resFact F).metas.any vars.contains
  let cls := slotClasses rc
  -- an edge or a chain ends at premise `l` of the step at `#s`
  let linked := fun (s : TimeMetaId) (l : Nat) => rc.any fun c => match c with
    | .edge _ _ t l' | .chain _ _ t l' => l' == l && classRep cls t.val == classRep cls s.val
    | _ => false
  (nodePremisePositions ctx).filterMap fun (s, l, P) =>
    let kind := match P with
      | .Out _ | .Fr _ | .KD _ => true
      | .ProtoFact _ _ => !P.isLinear
      | _ => false
    if kind && carries P && !linked s l then some (Reduction.solvePremise s l) else none

-- moves compared by their data: the search offers a heuristic that ranks across tiers one copy
-- of a move that two generators propose (`goalMovesAcross`); the test compares the constructors
-- first, as `Constraint`'s does
set_option deriving.decEq.linear_construction_threshold 0 in
deriving instance DecidableEq for Reduction

/-- **The members of `l` not in `seen`, each once**, in their order: the first copy of each. -/
def keepFirst [BEq α] (seen : List α) : List α → List α
  | [] => []
  | a :: as => if seen.contains a then keepFirst seen as else a :: keepFirst (a :: seen) as

/-- `keepFirst` keeps every member of its list that is not in `seen`. -/
theorem mem_keepFirst [DecidableEq α] {seen l : List α} {a : α} (h : a ∈ l) :
    a ∈ keepFirst seen l ∨ a ∈ seen := by
  induction l generalizing seen with
  | nil => cases h
  | cons b bs ih =>
      unfold keepFirst
      split
      · rename_i hb
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.contains_iff_mem.mp hb)
        · exact ih h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · rcases ih (seen := b :: seen) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inl List.mem_cons_self
            · exact Or.inr h

/-- `keepFirst` keeps members of its list. -/
theorem mem_of_mem_keepFirst [BEq α] {seen l : List α} {a : α} (h : a ∈ keepFirst seen l) :
    a ∈ l := by
  induction l generalizing seen with
  | nil => cases h
  | cons b bs ih =>
      unfold keepFirst at h
      split at h
      · exact List.mem_cons_of_mem _ (ih h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)

/-- **The moves of the later tiers, as their generators propose them**, unchecked: the splits by
variants (`variantEquationMoves`), the moves for a leaf that is not yet a trace
(`completionMoves`), those on attacker facts no source abstracts (`rawAttackerMoves`), the chases
past the bounds, and the generators of the last tier but its instance (`goalTiers`).  What a
heuristic that ranks across tiers sees of them (`goalMovesAcross`). -/
@[expose] def laterTierMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    List (Reduction Sig) :=
  variantEquationMoves registry ctx memo ++ completionMoves registry ctx memo
    ++ rawAttackerMoves registry D ctx memo next
    ++ producerMoves registry D ctx memo (bounded := false)
    ++ rawAttackerMoves registry D ctx memo next (bounded := false)
    ++ chainMoves registry ctx (backstops := false)
    ++ producerMoves registry D ctx memo (bounded := false) (backstops := false)
    ++ rawAttackerMoves registry D ctx memo next (bounded := false) (backstops := false)
    ++ supplyMoves ctx ++ actionMoves registry D ctx ++ explainMoves registry D ctx
    ++ provenanceMoves registry D ctx

/-! ### The later tiers' moves, read once per node

`laterTierMoves` calls its generators one after the other, and each reads the context afresh:
the attacker moves three times, once per pair of flags (`rawAttackerMoves`), the chases twice
(`producerMoves`), each with the open premises (`openPremises`); the goals of the premise
positions without a supplier twice (`SolvedForm.unsuppliedGoals`); the reader's view of the
leaf three times (`SolvedForm.View.of`); and for each fact it chases, its open position, with the
context's slot classes and premise positions computed afresh (`openPosition?`).
`laterTierMovesFast` reads each once and gives the same moves (`laterTierMovesFast_eq`). -/

/-- `producerAtMoves` with the reader's goals of the premise positions without a supplier,
`goals` (`SolvedForm.unsuppliedGoals`), read once by the caller, and only where the path chased a
fact. -/
@[expose] def producerAtMovesWith (goals : Thunk (List (SolvedForm.Goal Sig))) (memo : Memo Sig) :
    List (Reduction Sig) :=
  if memo.chased.isEmpty then [] else
  goals.get.filterMap fun g => match g with
    | .unsupplied F s l => if memo.chased.contains F then some (.solvePremise s l) else none
    | _ => none

/-- `supplyMoves` with the reader's goals `goals`, read once by the caller. -/
@[expose] def supplyMovesWith (goals : List (SolvedForm.Goal Sig)) : List (Reduction Sig) :=
  goals.filterMap fun g => match g with
    | .unsupplied _ s l => some (.solvePremise s l)
    | _ => none

/-- `actionMoves` with the context's expansion `rc` and the reader's view `v` of it, read once by
the caller. -/
@[expose] def actionMovesWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx rc : Ctx Sig) (v : SolvedForm.View Sig) : List (Reduction Sig) :=
  (SolvedForm.actionGoals registry v rc).filterMap fun g => match g with
    | .foreignAction A s =>
        if hasRuleAt ctx s || knowledgeOrigin D A then some (.solveAction s A) else none
    | _ => none

/-- `explainMoves` with the context's expansion `rc`, the certificate `cert` of its nodes and the
reader's view `v`, read once by the caller. -/
@[expose] def explainMovesWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx rc : Ctx Sig) (cert : SolvedForm.Certificate Sig) (v : SolvedForm.View Sig) :
    List (Reduction Sig) :=
  (SolvedForm.attackerGoals registry D v ctx cert).flatMap fun g => match g with
    | .unexplained (.KU t) s _ => explainKUMoves registry ctx rc t s
    | .unexplained (.KD t) s need => explainKDMoves ctx t s need
    | _ => []

/-- `provenanceMoves` with the context's expansion `rc` and the reader's view `v`, read once by the
caller. -/
@[expose] def provenanceMovesWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx rc : Ctx Sig) (v : SolvedForm.View Sig) : List (Reduction Sig) :=
  let vars := (SolvedForm.orderGoals registry D v ctx (Resolved.of registry rc)).filterMap
    fun g => match g with
      | .kdOfVariable t _ =>
          match v.res t with
          | .metaVar m => some m
          | _ => none
      | _ => none
  if vars.isEmpty then [] else
  let carries := fun (F : GFactPattern Sig) => (v.resFact F).metas.any vars.contains
  let cls := slotClasses rc
  let linked := fun (s : TimeMetaId) (l : Nat) => rc.any fun c => match c with
    | .edge _ _ t l' | .chain _ _ t l' => l' == l && classRep cls t.val == classRep cls s.val
    | _ => false
  (nodePremisePositions ctx).filterMap fun (s, l, P) =>
    let kind := match P with
      | .Out _ | .Fr _ | .KD _ => true
      | .ProtoFact _ _ => !P.isLinear
      | _ => false
    if kind && carries P && !linked s l then some (Reduction.solvePremise s l) else none

/-- **The later tiers' moves, each reading of the context once** (`laterTierMovesFast_eq`). -/
@[expose] def laterTierMovesFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    List (Reduction Sig) :=
  let facts := openPremises registry ctx
  let pos := positionView ctx
  let raw := rawView registry D ctx memo next facts pos
  let wide := !registry.theory.constructorStructural
  let goals := Thunk.mk fun _ => SolvedForm.unsuppliedGoals ctx
  let rc := readCtx ctx
  let cert := ({} : SolvedForm.Certificate Sig).withNodes ctx
  let v := SolvedForm.View.of registry rc cert
  variantEquationMoves registry ctx memo
    ++ (resolvedEquationMoves registry ctx ++ notBeforeMoves ctx ++ stepActionMoves registry ctx
      ++ producerAtMovesWith goals memo ++ groupAtomMoves registry ctx memo)
    ++ rawMovesOf raw memo wide true true
    ++ producerMovesWith registry memo facts pos false true
    ++ rawMovesOf raw memo wide false true
    ++ chainMoves registry ctx (backstops := false)
    ++ producerMovesWith registry memo facts pos false false
    ++ rawMovesOf raw memo wide false false
    ++ supplyMovesWith goals.get ++ actionMovesWith registry D ctx rc v
    ++ explainMovesWith registry D ctx rc cert v ++ provenanceMovesWith registry D ctx rc v

/-- **The later tiers' moves, each reading of the context once, are the later tiers' moves.** -/
theorem laterTierMovesFast_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    laterTierMovesFast registry D ctx memo next = laterTierMoves registry D ctx memo next := by
  simp only [laterTierMovesFast, laterTierMoves, rawMovesOf_eq,
    producerMovesWith_eq registry (D := D)]
  rfl

/-! ## Driver -/

/-- Progress guard: at least one successor contributes a constraint the context does not
have: a node it does not have, or another constraint that is not in its expansion (`readCtx`,
which a caller that has it passes as `rc`).  Sound because every checker branch has the shape
`newStuff ++ ctx`, but that of `substitute`, which the search takes by a test of its own
(`substitutionMove?`: the case differs from the context). -/
@[expose] def progresses (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) (rc : Ctx Sig := readCtx ctx) :
    Bool :=
  cases.any fun c => (c.2.take (c.2.length - ctx.length)).any fun k =>
    if k.isNode then k ∉ ctx else k ∉ rc

/-- The cases of the eager collision move `r` at `ctx`, when the search takes it: the checker
accepts it, and it adds a constraint the context does not hold. -/
@[expose] def collisionCases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (rc : Ctx Sig := readCtx ctx) : Option (List (Supply × Ctx Sig)) :=
  match prunedCasesR registry D next ctx r with
  | some [] => some []
  | some cases => if progresses ctx cases rc then some cases else none
  | none => none

/-- **The collision the search takes** at `ctx`, with its cases: the first eager collision move
whose cases it takes (`collisionCases`), asked kind by kind (`collisionKinds`), so that a kind is
computed only where the earlier kinds have no such move.  It is the first such move of
`collisionMoves` (`collisionMove?_eq`).  The kinds read the view of the leaf `v` and the lineage
chains `first`. -/
@[expose] def collisionMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (next : Supply) (ctx : Ctx Sig) (rc : Ctx Sig := readCtx ctx)
    (v : LeafView Sig := LeafView.of ctx) (first : LineageFirst Sig := lineageFirst registry) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (collisionKinds registry ctx next D.eagerSubstitution D.heuristic.tamarinLineage v
      first).findSome? fun k => k.get.findSome? fun r =>
    (collisionCases registry D next ctx r rc).map fun ctxs => (r, ctxs)

/-- **Asked kind by kind, the collision is the first of all the eager collision moves.** -/
theorem collisionMove?_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (next : Supply) (ctx : Ctx Sig) (rc : Ctx Sig) (v : LeafView Sig) (first : LineageFirst Sig) :
    collisionMove? registry D next ctx rc v first =
      (collisionMoves registry ctx next D.eagerSubstitution D.heuristic.tamarinLineage v
        first).findSome? fun r =>
        (collisionCases registry D next ctx r rc).map fun ctxs => (r, ctxs) := by
  rw [collisionMove?, ← collisionKinds_flatMap]
  induction collisionKinds registry ctx next D.eagerSubstitution D.heuristic.tamarinLineage v
    first with
  | nil => rfl
  | cons k ks ih =>
      rw [List.findSome?_cons, List.flatMap_cons, List.findSome?_append, ih]
      cases List.findSome? _ k.get <;> rfl

/-- Apply each (single-case) move once, in order, keeping those the checker
accepts with progress.  Returns the final context, with its supply, and the applied moves. -/
@[expose] def applyPhase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (node : Supply × Ctx Sig)
    (moves : List (Reduction Sig)) : (Supply × Ctx Sig) × List (Reduction Sig) :=
  moves.foldl (init := (node, [])) fun (cur, acc) r =>
    match checkReductionFrom registry cur.1 cur.2 r with
    | some [c] => if progresses cur.2 [c] then (c, acc ++ [r]) else (cur, acc)
    | _ => (cur, acc)

/-- Iterate a phase, recomputing its candidates each round (bounded by `fuel`).
Used for observation rewriting: a chain `Running(?10,?8) → Running(?0,?8) →
Running(?0,?1)` needs the once-rewritten observation as the next round's
candidate.  Termination is structural (`fuel`); the rewrites themselves are
oriented toward strictly lower metavariable ids, so a small fuel suffices. -/
@[expose] def applyPhaseIter (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (gen : Ctx Sig → List (Reduction Sig)) :
    Nat → Supply × Ctx Sig → (Supply × Ctx Sig) × List (Reduction Sig)
  | 0, node => (node, [])
  | fuel + 1, node =>
      match applyPhase registry node (gen node.2) with
      | (c, []) => (c, [])
      | (c, ms) =>
          let (c', ms') := applyPhaseIter registry gen fuel c
          (c', ms ++ ms')

/-! The closing-suffix pipeline: a reveal-escape chase followed by three
saturation phases.

Phase 0 (**reveal escape**) applies every *single-branch* chase move —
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
@[expose] def buildSuffixChain (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    Supply → Ctx Sig → List (Reduction Sig) → Option (Plan Sig)
  | _, _, [] => none
  | next, ctx, r :: rest =>
    match checkReductionFrom registry next ctx r with
    | some [c] =>
        -- the leaf test first, and the pruning closer only on a branch it closes: the pruning
        -- closer is the leaf test's first disjunct, which every step of the chain would
        -- otherwise run twice (`leafCloses` is pinned to the checker's closer by the tripwire
        -- above).  A branch the pruning closer discharges is dropped by `prunedCases`; one only
        -- the full leaf closer discharges keeps an explicit leaf
        if leafCloses registry c.2 then
          if prunedCase registry c.2 then some (.reduce r []) else some (.reduce r [.close .contra])
        else (buildSuffixChain registry c.1 c.2 rest).map (fun p => .reduce r [p])
    | _ => none

/-! ## The moves of a leaf

The search's step at a leaf it does not close at once has two parts, as Tamarin's has
(`rankProofMethods`, `lib/theory/src/Theory/Constraint/Solver/ProofMethod.hs:523-545`).

* **The simplification tiers** (`simplificationMove?`): a substitution, a solution in a group, a
  collision of fresh values or a slot made the last position, a merge, an ordering or an eager
  split, the goal's equations, an instance of a universal.  Each tier takes its first move it
  accepts, alone, as Tamarin's simplifier runs before its heuristic.
* **The goal tiers**: the moves on the leaf's goals, from the splits and the chases to the moves
  the loop backstops deferred.  Each is a `GoalMove`: the move, and its cases, which the search
  computes only for the move it takes.  The heuristic ranks the moves by what they are, as
  Tamarin ranks its goals by predicates on the goal alone (`smartRanking`,
  `ProofMethod.hs:1051-1100`), and the search takes the first in that order whose cases the
  checker gives with progress (`searchAccept`), as Tamarin maps `execProofMethod` over its ranked
  goals and takes the first that applies (`mapMaybe execMethod`, `ProofMethod.hs:535-538`;
  `proveSystemDFS`, `lib/theory/src/Theory/Proof.hs:1065-1075`): by laziness, Tamarin computes
  the cases of that goal only.

The completeness statements read every move the search may take (`acceptedMoves`): the move of
the simplification tiers, else every goal move whose cases the checker gives with progress
(`acrossTierMoves`).  The search takes one of them (`pickedMove?`). -/

/-- **The search accepts the move `r`** at `ctx`, whose supply is `next`, as it accepts the
moves of the goal tiers and of the eager tier: the checker's cases over the traces the criteria
keep, without those the syntactic closer closes (`prunedCasesR`), with progress, or none left. -/
@[expose] def searchAccept (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  match prunedCasesR registry D next ctx r with
  | some [] => some (r, [])
  | some ctxs => if progresses ctx ctxs (readCtx ctx) then some (r, ctxs) else none
  | none => none

/-- **A move of the goal tiers, before the search computes its cases**: the move, and its cases
with the move, or none where the search does not take it, computed where first read (`run`). -/
structure GoalMove (Sig : GProtocolSignature) where
  /-- The move. -/
  move : Reduction Sig
  /-- The move with its cases, where the search takes it; computed where first read. -/
  run : Thunk (Option (Reduction Sig × List (Supply × Ctx Sig)))

/-- The goal move `r`, whose cases are the search's acceptance (`searchAccept`). -/
@[expose] def acceptedGoal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) : GoalMove Sig :=
  { move := r, run := Thunk.mk fun _ => searchAccept registry D next ctx r }

/-- **The goal moves of the splits of equations**: the identifications of nonces
(`splitAtomsMoves`), each with the search's acceptance, and the binary splits (`splitEqMoves`),
each taken only where no identification is: the search splits an equation fully resolved to
nonces on all the ways to identify its nonces at once, or pairwise only where it cannot. -/
@[expose] def splitGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : List (GoalMove Sig) :=
  let atoms := (splitAtomsMoves registry ctx).map (acceptedGoal registry D next ctx)
  atoms ++ (splitEqMoves registry ctx).map fun r =>
    { move := r, run := Thunk.mk fun _ =>
        if atoms.any (·.run.get.isSome) then none else searchAccept registry D next ctx r }

/-- The goal move of a generator that computes its move with its cases (`nameTermMove?`,
`evaluationMove?`), if it has one. -/
@[expose] def readyGoal : Option (Reduction Sig × List (Supply × Ctx Sig)) → List (GoalMove Sig)
  | some m => [{ move := m.1, run := Thunk.pure (some m) }]
  | none => []

/-- The goal move of the instance past `reuseChainBound` (`saturationStep?` with
`chainBound := false`), if there is one: its cases, which the checker gives without a progress
test, as the saturation's. -/
@[expose] def instGoal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) :
    Option (Reduction Sig) → List (GoalMove Sig)
  | some r =>
      [{ move := r, run := Thunk.mk fun _ => (prunedCases registry next ctx r).map (r, ·) }]
  | none => []

/-- **The moves of every goal tier, at once**, for a heuristic that ranks across tiers
(`Heuristic.acrossTiers`): Tamarin has no tiers, and ranks every open goal.  In the search's own
order: the splits of equations (`splitGoals`), the chases, the linear moves in a group and the
naming of a sorted group term (`nameTermMove?`), the evaluation of a term by the variants of its
symbol, the instance past
`reuseChainBound`, and every move of the later tiers that is no chase, once each
(`laterTierMoves`, each reading of the context once: `laterTierMovesFast`).  The heuristic
orders them (`orderGoalMoves`). -/
@[expose] def goalMovesAcross (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    List (GoalMove Sig) :=
  let chases := chaseMoves registry D ctx memo next
  splitGoals registry D next ctx ++ chases.map (acceptedGoal registry D next ctx)
    ++ readyGoal (nameTermMove? registry ctx next) ++ readyGoal (evaluationMove? registry ctx next)
    ++ instGoal registry next ctx (saturationStep? registry ctx memo next (chainBound := false))
    ++ (keepFirst chases (laterTierMovesFast registry D ctx memo next)).map
      (acceptedGoal registry D next ctx)

/-- **The goal moves the search may take**: those of every goal tier whose cases the checker
gives (`goalMovesAcross`), each with them.  What the completeness statements read
(`acceptedMoves`), whatever the heuristic. -/
@[expose] def acrossTierMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  (goalMovesAcross registry D ctx memo next).filterMap (·.run.get)

/-- **The goal tiers in the search's own order**, each computed where first read, for a heuristic
that keeps the tiers: the search takes a move of a tier only where no earlier tier has one it
takes.  In this order:
* the splits of equations (`splitGoals`) and the chases (`chaseMoves`);
* the linear moves in a group and the naming of a sorted group term (`nameTermMove?`);
* the splits by the variants of a symbol (`variantEquationMoves`);
* the evaluation of a term by the variants of its symbol (`evaluationMove?`);
* the moves for a leaf that is not yet a trace (`completionMoves`);
* the moves on attacker facts no source abstracts (`rawAttackerMoves`);
* the chases `chaseBound` deferred (`producerMoves`, then `rawAttackerMoves`, with
  `bounded := false`);
* the moves the loop backstops deferred: an instance of a guarded universal past
  `reuseChainBound`, or whose guard matches modulo AC only past `dealCap` (`saturationStep?` with
  `chainBound := false`); the next step of a chain past `chainDepthBound` (`chainMoves`), the
  chase of a protocol state fact past `protoChaseBound` (`producerMoves`) and of a `KU` by the
  rules past `rawChaseBound` (`rawAttackerMoves`), each with `backstops := false`; the move for
  each occurrence that no step supplies (`supplyMoves`); the origin of each action observed at a
  step that no instance of the step's class logs (`actionMoves`); the move for each `KU` and `KD`
  that nothing explains (`explainMoves`); the moves that record where a message variable comes
  from (`provenanceMoves`).
So no bound of the search withholds a move: past each bound, a later tier offers it.  Every move
past a bound costs fuel (`Memo.freeStep`), so a path that keeps taking them ends when its fuel
does.  The tiers hold the moves of `goalMovesAcross`, in another order. -/
@[expose] def goalTiers (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    List (Thunk (List (GoalMove Sig))) :=
  let acc := fun (rs : List (Reduction Sig)) => rs.map (acceptedGoal registry D next ctx)
  [Thunk.mk fun _ => splitGoals registry D next ctx ++ acc (chaseMoves registry D ctx memo next),
    Thunk.mk fun _ => readyGoal (nameTermMove? registry ctx next),
    Thunk.mk fun _ => acc (variantEquationMoves registry ctx memo),
    Thunk.mk fun _ => readyGoal (evaluationMove? registry ctx next),
    Thunk.mk fun _ => acc (completionMoves registry ctx memo),
    Thunk.mk fun _ => acc (rawAttackerMoves registry D ctx memo next),
    Thunk.mk fun _ => acc (producerMoves registry D ctx memo (bounded := false)),
    Thunk.mk fun _ => acc (rawAttackerMoves registry D ctx memo next (bounded := false)),
    Thunk.mk fun _ =>
      instGoal registry next ctx (saturationStep? registry ctx memo next (chainBound := false)),
    Thunk.mk fun _ => acc (chainMoves registry ctx (backstops := false)),
    Thunk.mk fun _ => acc (producerMoves registry D ctx memo (bounded := false)
      (backstops := false)),
    Thunk.mk fun _ => acc (rawAttackerMoves registry D ctx memo next (bounded := false)
      (backstops := false)),
    Thunk.mk fun _ => acc (supplyMoves ctx),
    Thunk.mk fun _ => acc (actionMoves registry D ctx),
    Thunk.mk fun _ => acc (explainMoves registry D ctx),
    Thunk.mk fun _ => acc (provenanceMoves registry D ctx)]

/-- **The goal tiers, each reading of the context once** (`goalTiersFast_eq`), each computed where
first read, as `laterTierMovesFast` reads them for every tier at once: the open premises, the
open positions and the attacker facts' view (`rawView`), which three tiers read; the goals of the
premise positions without a supplier, which two read; and the reader's view of the leaf, which
the last three read. -/
@[expose] def goalTiersFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    List (Thunk (List (GoalMove Sig))) :=
  let acc := fun (rs : List (Reduction Sig)) => rs.map (acceptedGoal registry D next ctx)
  let facts := Thunk.mk fun _ => openPremises registry ctx
  let pos := positionView ctx
  let raw := Thunk.mk fun _ => rawView registry D ctx memo next facts.get pos
  let wide := !registry.theory.constructorStructural
  let goals := Thunk.mk fun _ => SolvedForm.unsuppliedGoals ctx
  let rc := Thunk.mk fun _ => readCtx ctx
  let cert := Thunk.mk fun _ => ({} : SolvedForm.Certificate Sig).withNodes ctx
  let v := Thunk.mk fun _ => SolvedForm.View.of registry rc.get cert.get
  [Thunk.mk fun _ => splitGoals registry D next ctx ++ acc (chaseMoves registry D ctx memo next),
    Thunk.mk fun _ => readyGoal (nameTermMove? registry ctx next),
    Thunk.mk fun _ => acc (variantEquationMoves registry ctx memo),
    Thunk.mk fun _ => readyGoal (evaluationMove? registry ctx next),
    Thunk.mk fun _ => acc (resolvedEquationMoves registry ctx ++ notBeforeMoves ctx
      ++ stepActionMoves registry ctx ++ producerAtMovesWith goals memo
      ++ groupAtomMoves registry ctx memo),
    Thunk.mk fun _ => acc (rawMovesOf raw.get memo wide true true),
    Thunk.mk fun _ => acc (producerMovesWith registry memo facts.get pos false true),
    Thunk.mk fun _ => acc (rawMovesOf raw.get memo wide false true),
    Thunk.mk fun _ =>
      instGoal registry next ctx (saturationStep? registry ctx memo next (chainBound := false)),
    Thunk.mk fun _ => acc (chainMoves registry ctx (backstops := false)),
    Thunk.mk fun _ => acc (producerMovesWith registry memo facts.get pos false false),
    Thunk.mk fun _ => acc (rawMovesOf raw.get memo wide false false),
    Thunk.mk fun _ => acc (supplyMovesWith goals.get),
    Thunk.mk fun _ => acc (actionMovesWith registry D ctx rc.get v.get),
    Thunk.mk fun _ => acc (explainMovesWith registry D ctx rc.get cert.get v.get),
    Thunk.mk fun _ => acc (provenanceMovesWith registry D ctx rc.get v.get)]

/-- **The goal tiers, each reading of the context once, are the goal tiers.** -/
theorem goalTiersFast_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    goalTiersFast registry D ctx memo next = goalTiers registry D ctx memo next := by
  simp only [goalTiersFast, goalTiers, Thunk.get, rawMovesOf_eq,
    producerMovesWith_eq registry (D := D)]
  rfl

/-- **The move of the simplification tiers after the substitution's** (`simplificationMove?`).
The collisions read the view of the leaf `v` and the lineage chains `first`. -/
@[expose] def laterSimplificationMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply)
    (v : LeafView Sig := LeafView.of ctx) (first : LineageFirst Sig := lineageFirst registry) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  -- an equation in a group with a metavariable of coefficient `1` or `-1`, solved, and
  -- alone (the case replaces the equation): Tamarin solves an equation when it is added
  match groupSolveMove? registry ctx next with
  | some m => some m
  | none =>
  -- then a group's solution the definitions skip, substituted, and alone: Tamarin applies the
  -- unifier of an equation to the whole system
  match skippedSolutionMove? registry ctx next with
  | some m => some m
  | none =>
  -- the context's expansion, which the progress test reads, computed once
  let rc := readCtx ctx
  -- collisions of fresh values next, and alone: Tamarin's simplifier merges the steps that
  -- take one fresh name before every proof step; and a slot made the last position, which
  -- Tamarin's insertion of `last` does (`lastEqualityMoves`)
  match collisionMove? registry D next ctx rc v first with
  | some m => some m
  | none =>
  -- then a merged step's two slots made one, and alone: Tamarin applies a node equation as a
  -- substitution, and keeps one node per id
  match substituteSlotMove? registry ctx next with
  | some m => some m
  | none =>
  -- then merges, orderings and eager splits, and alone: Tamarin merges repeated knowledge and
  -- orders deconstruction before construction in its simplifier, and splits a pair's `KU` as
  -- soon as it appears
  match (eagerMoves registry D ctx).findSome? fun r =>
      match prunedCasesR registry D next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none with
  | some m => some m
  | none =>
  -- the goal's equations first, and alone: Tamarin solves them before any goal; past the first
  -- step, an equation between pairs a substitution made that hides a definition, decomposed:
  -- Tamarin's equation store splits it after every substitution
  match (equationMoves registry ctx).findSome? fun r =>
      match prunedCases registry next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none with
  | some m => some m
  | none =>
  -- then a conjunction split or an existential opened, and alone: Tamarin does both when it
  -- inserts a formula (`insertFormula`); a disjunction stays a goal
  match (formulaInsertMoves registry.theory ctx memo).findSome? (searchAccept registry D next ctx) with
  | some m => some m
  | none =>
  -- a matching universal, and alone: instantiation does not branch (Tamarin's simplifier)
  (saturationStep? registry ctx memo next).bind fun r =>
    (prunedCases registry next ctx r).map fun ctxs => (r, ctxs)

/-- **The move of the simplification tiers** at `ctx`, whose supply is `next`, if one has a
move: the substitution of a definition (`substitutionMove?`, where the criteria's data `D` asks for
it); then the solution of an equation in a group (`groupSolveMove?`); then the substitution of a
group's solution the definitions skip (`skippedSolutionMove?`); then a collision
(`collisionMove?`, the first of `collisionMoves` the search takes); then the substitution of a slot
a merge identified with another (`substituteSlotMove?`); then a merge or an eager split
the criteria's data `D` enables (`eagerMoves`); then, before the first step, a move that applies
the goal's equations, and past it the decomposition of an equation between pairs that hides a
definition (`equationMoves`); then the split of a conjunction or the opening of an existential
the search accepts (`formulaInsertMoves`); then an instance of a guarded universal
(`saturationStep?`).  Each
tier takes the first move it accepts, alone, as Tamarin's simplifier runs before its heuristic. -/
@[expose] def simplificationMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  -- a definition of the context, substituted, first and alone: Tamarin's simplifier applies the
  -- substitution of its equation store before anything else
  match substitutionMove? registry D ctx next with
  | some m => some m
  | none => laterSimplificationMove? registry D ctx memo next

/-- **The move of the simplification tiers, with the definitions a round takes after it**: where
the substitution tier has the move, the definitions after the one it takes, in its order
(`substitutionRound?`); else none.  The move is the simplification tiers' (`simplificationRound?_fst`).
The collisions read the view of the leaf `v` and the lineage chains `first`. -/
@[expose] def simplificationRound? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply)
    (v : LeafView Sig := LeafView.of ctx) (first : LineageFirst Sig := lineageFirst registry) :
    Option ((Reduction Sig × List (Supply × Ctx Sig)) × List (TermMetaId × Sig.GTermPattern)) :=
  match substitutionRound? registry D ctx next with
  | some r => some r
  | none => (laterSimplificationMove? registry D ctx memo next v first).map (·, [])

/-- **The round's first move is the move of the simplification tiers.** -/
theorem simplificationRound?_fst (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    (simplificationRound? registry D ctx memo next).map (·.1) =
      simplificationMove? registry D ctx memo next := by
  have h := substitutionRound?_fst registry D ctx next
  unfold simplificationRound? simplificationMove?
  cases hr : substitutionRound? registry D ctx next with
  | some r => rw [hr] at h; rw [← h]; rfl
  | none =>
      rw [hr] at h
      simp only [Option.map_none] at h
      rw [← h]
      cases laterSimplificationMove? registry D ctx memo next <;> rfl

/-- **The moves the search may take** at `ctx`, whose supply is `next`, with their cases: the move
of the simplification tiers (`simplificationMove?`), alone, where one has a move; else every goal
move whose cases the checker gives with progress (`acrossTierMoves`).  The search takes one of
them, the first in its heuristic's order (`pickedMove?`). -/
@[expose] def rankedMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  match simplificationMove? registry D ctx memo next with
  | some m => [m]
  | none => acrossTierMoves registry D ctx memo next

/-- **The accepted chase moves** at `ctx`, whose supply is `next`: the ranked ones
(`rankedMoves`) whose data apply no destructor and have every application at its symbol's arity
(`Reduction.dataChecked`).  The generators that supply data of their own skip other data already
(`saturationMove?`, `groupSolveMove?`, and the splits by variants:
`variantEquationMoves`, `kuSplit?`), so the filter drops nothing they propose; it is what the
completeness statements read (`Search.SearchReachable.reached`). -/
@[expose] def acceptedMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  (rankedMoves registry D ctx memo next).filter (·.1.dataChecked)


/-! ## The heuristic's order

The search takes the goal moves in the order its heuristic gives (`CriteriaData.heuristic`,
`Refutation.Heuristic`), sorted stably by the heuristic's keys (`orderGoalMoves`).  The default
keeps the search's own order and computes nothing.  A heuristic sees each move as a
`Candidate`: the goal it answers (`moveGoalView`), the same goal in Tamarin's syntax
(`tamarinGoalText`, a first version), the goal's age (`goalAge`), the move's place, and its cases
after and before the checker prunes the closed ones, which the search computes only where the
heuristic reads them.  Tamarin's heuristics read the goal alone (`smartRanking`,
`lib/theory/src/Theory/Constraint/Solver/ProofMethod.hs:1051-1100`); a split's size is the one
number of cases they read, off the equation store (`splitSize`). -/


/-- A term pattern as a heuristic reads it. -/
def termView : Sig.GTermPattern → TermView
  | .metaVar m => .var s!"?{m.val}"
  | .fresh n => .fresh s!"~{n}"
  | .const c => .pub c
  | .func f args => .app (Sig.funName f) (args.attach.map fun ⟨a, _⟩ => termView a)

/-- A term in Tamarin's syntax, roughly: `'c'` for a public name, `<a, b>` for a pair. -/
partial def _root_.Tamalean.Engine.Refutation.TermView.text : TermView → String
  | .fresh n | .var n => n
  | .pub c => s!"'{c}'"
  | .app "pair" [a, b] => s!"<{a.text}, {b.text}>"
  | .app f [] => s!"{f}"
  | .app f args => s!"{f}({", ".intercalate (args.map TermView.text)})"

/-- A term pattern as `termView` reads it, with each metavariable marked by `sigil`, as Tamarin
marks a variable's sort: `~` fresh, `$` public, nothing for a message. -/
def sortedTermView (sigil : TermMetaId → String) : Sig.GTermPattern → TermView
  | .metaVar m => .var s!"{sigil m}?{m.val}"
  | .fresh n => .fresh s!"~{n}"
  | .const c => .pub c
  | .func f args => .app (Sig.funName f) (args.attach.map fun ⟨a, _⟩ => sortedTermView sigil a)

/-- **The goal the move `r` answers at `ctx`**, as a heuristic reads it, with its terms read by
`tv`: the fact of a premise it solves, the action whose origin it finds, a chain, a split, or its
kind.  The naming of a sorted group term is no goal of Tamarin's, whose unification answers a sort
condition on a product (`nameTermMove?`), nor are a change of variables and a root in a group,
which Tamarin's unification of exponents makes: each has its kind. -/
def moveGoalViewWith (tv : Sig.GTermPattern → TermView) (ctx : Ctx Sig) :
    Reduction Sig → GoalView
  | .solvePremise t l =>
      let F? : Option (GFactPattern Sig) :=
        (nodesAt ctx t).findSome? fun (n : Checker.Node Sig) => n.premise? l
      match F? with
      | some (.ProtoFact f args) =>
          .premise (Sig.factName f) (Sig.persistent f) (args.map tv) l
      | some (.KU p) => .ku (tv p)
      | some (.KD p) => .kd (tv p)
      | some (.In p) => .premise "In" false [tv p] l
      | some (.Fr p) => .premise "Fr" false [tv p] l
      | some (.Out p) => .premise "Out" false [tv p] l
      | some (.K _) | none => .other "premise"
  | .solveAction _ (.ProtoAction a args) => .action (Sig.actionName a) (args.map tv)
  | .solveAction _ (.KU p) => .ku (tv p)
  | .solveAction _ (.K p) => .action "K" [tv p]
  | .solveAction _ (.Fresh p) => .action "Fresh" [tv p]
  | .chainStep .. => .chain
  | .decomposeFormula _ => .disjunction
  | .splitEq .. | .splitAtoms .. | .variants .. | .irreducibleEq .. | .solveFor ..
  | .splitGroupAtoms .. | .defVariants .. | .sortVariants _ => .split
  | .openExistsAction _ | .openExistsFormula _ | .openExistsMsg _ => .other "exists"
  | .instantiate .. => .other "instantiate"
  | .nameTerm _ => .other "nameTerm"
  | .changeVar .. => .other "changeVar"
  | .root .. => .other "root"
  | _ => .other "other"

/-- The goal the move `r` answers at `ctx`, with its terms as `termView` reads them
(`moveGoalViewWith`). -/
def moveGoalView (ctx : Ctx Sig) : Reduction Sig → GoalView :=
  moveGoalViewWith termView ctx

/-- The slot of the step whose goal the move `r` answers, if it is one. -/
def goalSlot : Reduction Sig → Option TimeMetaId
  | .solvePremise t _ | .solveAction t _ | .chainStep _ _ t _ => some t
  | _ => none

/-- **The goal in Tamarin's syntax**, a first version: the kind, the names and the terms, with
Tamalean's names for slots and variables. -/
def tamarinGoalText (view : GoalView) (slot : Option TimeMetaId) : String :=
  let at_ := match slot with
    | some t => s!" @ #{t.val}"
    | none => ""
  let args := fun (ts : List TermView) => ", ".intercalate (ts.map TermView.text)
  match view with
  | .premise f p ts i =>
      s!"{if p then "!" else ""}{f}( {args ts} ) ▶{i}{(slot.map fun t => s!" #{t.val}").getD ""}"
  | .action a ts => s!"{a}( {args ts} ){at_}"
  | .ku t => s!"!KU( {t.text} ){at_}"
  | .kd t => s!"!KD( {t.text} )"
  | .chain => "(#vl, 0) ~~> (#vr, 1)"
  | .disjunction => "(φ)  ∥ (ψ)"
  | .split => "splitEqs(0)"
  | .other k => k

/-- **The age of the goal the move `r` answers at `ctx`** (`Candidate.age`): the place, oldest
first, of the constraint the goal is about among the context's constraints, which the checker
adds in front of a context as a step adds them, so that their order is the order of their
creation, as Tamarin numbers its goals (`gsNr`): the node whose premise `r` solves, the
observation whose origin it finds (or the node at its slot), the chain it unfolds, the formula it
decomposes, opens or instantiates, the equation it splits or solves, the sort condition it
evaluates or names, the negated ordering.  A goal of none of these is the newest. -/
def goalAge (ctx : Ctx Sig) (r : Reduction Sig) : Nat :=
  let n := ctx.length
  let pos := fun (p : Constraint Sig → Bool) => (ctx.findIdx? p).map fun i => n - 1 - i
  let eqn := fun (l r : Sig.GTermPattern) (c : Constraint Sig) =>
    c == .formula (.atom true (.mEq l r)) || c == .formula (.atom true (.mEq r l))
  let nodeAt := fun (t : TimeMetaId) (c : Constraint Sig) => match c with
    | .node s _ => s == t
    | _ => false
  let found : Option Nat := match r with
    | .solvePremise t _ => pos (nodeAt t)
    | .solveAction s A => (pos (· == Constraint.observed A s)).orElse fun _ => pos (nodeAt s)
    | .chainStep s k t l => pos (· == .chain s k t l)
    | .decomposeFormula φ | .openExistsAction φ | .openExistsFormula φ | .openExistsMsg φ
    | .instantiate φ _ _ => pos (· == .formula φ)
    | .splitEq a b => pos fun c => match c with
        | .formula (.atom true (.mEq l r)) =>
            let ms := l.metas ++ r.metas
            ms.contains a && ms.contains b
        | _ => false
    | .splitAtoms l r | .variants l r | .irreducibleEq l r _ _ | .solveFor l r _ _
    | .splitGroupAtoms l r _ _ | .root l r _ _ _ => pos (eqn l r)
    | .defVariants x t => pos (eqn (.metaVar x) t)
    | .sortVariants c | .nameTerm c => pos (· == .termCondition c)
    | .splitNotBefore i j => pos (· == .formula (.atom false (.tLt i j)))
    | _ => none
  found.getD n

/-- The move `r`, the `i`-th of the moves ranked, whose cases number `cases`, at `ctx`, whose supply
is `next`, on the path whose bookkeeping is `memo`, as a heuristic sees it, with the criteria's
data `D`: what it reads off the move and the leaf, and its cases, computed only where the
heuristic reads them (`Candidate.cases`, `Candidate.rawCases`); whose heuristic may ask whether the
move unifies a source case with its use (`Candidate.sourceCase`). -/
def candidateOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (memo : Memo Sig)
    (ctx : Ctx Sig) (next : Supply) (r : Reduction Sig) (cases : Thunk Nat) (i : Nat) :
    Candidate Sig :=
  let view := moveGoalView ctx r
  { move := r, view, text := Thunk.mk fun _ => tamarinGoalText view (goalSlot r), cases,
    rawCases := Thunk.mk fun _ =>
      ((checkReductionFromG registry D next ctx r).map (·.length)).getD cases.get,
    age := goalAge ctx r, order := i, hypothesis := memo.hypothesisTarget ctx r,
    sourceCase := D.heuristic.readsSourceCases && memo.caseTarget registry.theory r }

/-- The number of cases of the goal move `g`, where the search takes it, else `0`; computed where
first read. -/
@[expose] def GoalMove.caseCount (g : GoalMove Sig) : Thunk Nat :=
  Thunk.mk fun _ => (g.run.get.map (·.2.length)).getD 0

/-- **The goal moves `gs` at the leaf `ctx`, in the heuristic's order**: sorted stably by the
heuristic's keys, which it computes from what the moves are, not from their cases.  The search's
own order (`Heuristic.searchOrder`) leaves them as they are. -/
@[expose] def orderGoalMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply) (gs : List (GoalMove Sig)) : List (GoalMove Sig) :=
  match D.heuristic.keys with
  | none => gs
  | some keys =>
      let cands := gs.zipIdx.map fun (g, i) =>
        candidateOf registry D memo ctx next g.move g.caseCount i
      let info : LeafInfo Sig :=
        { lemma := D.heuristic.lemma, depth := memo.depth, ctx := ctx,
          symbolCases := D.heuristic.symbolCases, transparent := D.transparent.map (·.1),
          unions := D.unions }
      let ks := keys info cands
      let keyed := gs.zipIdx.map fun (g, i) => (g, ks.getD i [])
      (keyed.mergeSort fun a b => keyGE a.2 b.2).map (·.1)

/-- **The goal moves in the heuristic's order, by tier**: for a heuristic that ranks across
tiers (`Heuristic.acrossTiers`), one group, every goal move (`goalMovesAcross`), ranked; for one
that keeps the tiers, each tier (`goalTiers`), ranked, the tiers in the search's own order, each
computed where first read. -/
@[expose] def goalGroups (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply) : List (Thunk (List (GoalMove Sig))) :=
  if D.heuristic.acrossTiers then
    [Thunk.mk fun _ =>
      orderGoalMoves registry D ctx memo next (goalMovesAcross registry D ctx memo next)]
  else (goalTiersFast registry D ctx memo next).map fun t =>
    Thunk.mk fun _ => orderGoalMoves registry D ctx memo next t.get

/-- The move with its cases, where the search takes it and its data pass the search's tests
(`Reduction.dataChecked`). -/
@[expose] def GoalMove.taken (g : GoalMove Sig) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  g.run.get.filter (·.1.dataChecked)

/-- The members of `l` whose move no earlier member has, in their order. -/
def firstOfEach {α : Type} : List (Reduction Sig × α) → List (Reduction Sig × α) :=
  go []
where
  go (seen : List (Reduction Sig)) : List (Reduction Sig × α) → List (Reduction Sig × α)
    | [] => []
    | m :: ms => if seen.contains m.1 then go seen ms else m :: go (m.1 :: seen) ms

/-- **The moves the search may take, in the heuristic's order**: the move of the simplification
tiers, else the goal moves the search takes (`GoalMove.taken`), group by group, each group in the
heuristic's order (`goalGroups`), each move once: the moves of `acceptedMoves`, with the cases of
each, the listing of `steps?` and `visualize`.  The search computes the first only
(`pickedMove?`). -/
def pickedMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  match simplificationMove? registry D ctx memo next with
  | some m => [m].filter (·.1.dataChecked)
  | none => firstOfEach ((goalGroups registry D ctx memo next).flatMap fun t =>
      t.get.filterMap GoalMove.taken)

/-- **The move the search takes** at `ctx`, whose supply is `next`, with its cases: the first of
`pickedMoves`, which it computes alone.  The move of the simplification tiers, where one has a
move; else the first goal move in the heuristic's order that the search takes: the heuristic
ranks the goal moves by what they are, and the search computes the cases of each in that order,
up to the first whose cases the checker gives with progress, as Tamarin maps `execProofMethod`
over its ranked goals and takes the first that applies (`rankProofMethods`,
`lib/theory/src/Theory/Constraint/Solver/ProofMethod.hs:523-545`).  A heuristic that keeps the
tiers reaches a tier only where no earlier one has a move it takes. -/
@[expose] def pickedMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  match simplificationMove? registry D ctx memo next with
  | some m => if m.1.dataChecked then some m else none
  | none => (goalGroups registry D ctx memo next).findSome? fun t => t.get.findSome? GoalMove.taken

/-! ## The closer that closed a leaf

The search's leaf test (`leafCloses`, with the criteria's forbidden patterns, `patternCloses`) is
a disjunction of reflected closers, and where the search closes a leaf, the first of them that
holds is the closer that closed it (`leafCloser?`).  Settling walks the plan below a chain again,
at contexts that lack some of its steps, and tests each leaf again (`draftWalk`, `draftProbe`,
`fixedWalk`, `chainSteps`).  The found plan keeps the closer of each of its leaves
(`FoundPlan.hints`), and settling leaves a step out only where every leaf below it is still closed
by that closer (`sameCloserCloses`): the search dictates which closer closes each leaf, and
settling runs no other.  A leaf whose closer is not known counts as not closed, so the step above
it stays.  The plans may keep steps that the whole test would let go; each closer that holds
closes the leaf for the search too (`closerTest_sound`), so every plan settling returns is one the
search keeps, as before. -/

/-- **The disjunct `c` of the search's leaf test**, as `leafCloses` runs it at `ctx`: the
syntactic closer by `closerFast` on the context with its nodes (`Ctx.sourceView`), the fresh name
taken twice on the context itself, the step after the last position on the context with its
nodes, the others on its expansion (`readCtx`); or the criteria's `k`-th forbidden pattern
(`patternCloses`).  `false` for the comparison of an irreducible application's head, which is no
disjunct of the search's test. -/
def closerTest (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    NamedCloser → Bool
  | .syntactic =>
      closerFast registry.theory.freshSafe ctx.sourceView registry.theory.constructorStructural
  | .clashEquation => Checker.clashEquation registry (readCtx ctx)
  | .openContra => Checker.openContra registry (readCtx ctx)
  | .timeGuard => Checker.timeGuardClash registry (readCtx ctx)
  | .order => Checker.orderClash (readCtx ctx)
  | .cyclic => Checker.cyclicOrder (readCtx ctx)
  | .slotEq => Checker.slotEqClash (readCtx ctx)
  | .adjacent => Checker.adjacentClash (readCtx ctx)
  | .occurs => Checker.occursClash registry (readCtx ctx)
  | .sortConflict => sortConflict registry (readCtx ctx)
  | .variantSort => Checker.variantSortClash registry (readCtx ctx)
  | .freshTwice => Checker.freshTwiceClash registry ctx
  | .last => Checker.lastClash ctx.sourceView
  | .sortedClash => Checker.sortedClash registry (readCtx ctx)
  | .atomDistinct => Checker.atomDistinctClash registry (readCtx ctx)
  | .irreducible => Checker.irreducibleClash registry (readCtx ctx)
  | .groupConflict => groupConflict registry (readCtx ctx)
  | .atomConflict => Checker.atomConflict registry (readCtx ctx)
  | .pattern k =>
      match D.patterns[k]? with
      | some p => p (LeafView.of ctx) ctx
      | none => false
  | .irreducibleHead => false

/-- **A disjunct of the search's leaf test that holds closes the leaf for the search**: its leaf
test or a forbidden pattern of the criteria holds. -/
theorem closerTest_sound {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {c : NamedCloser} (h : closerTest registry D ctx c = true) :
    (leafCloses registry ctx || patternCloses D ctx) = true := by
  cases c with
  | pattern k =>
      simp only [closerTest] at h
      split at h
      · rename_i p hp
        simp only [patternCloses, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨p, List.mem_of_getElem? hp, h⟩
      · cases h
  | irreducibleHead => simp [closerTest] at h
  | _ => simp only [closerTest, slotClasses_readCtx] at h; simp [leafCloses, h]

/-- **The closer that closes the leaf `ctx` for the search**: the first disjunct of its leaf test
that holds, in its order (`leafCloses`), then the first forbidden pattern of the criteria that
matches (`patternCloses`); `none` where neither closes the leaf.  What the found plan keeps of
each of its leaves (`FoundPlan.hints`). -/
def leafCloser? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Option NamedCloser :=
  let whole := ctx
  let view := whole.sourceView
  let rc := readCtx ctx
  if closerFast registry.theory.freshSafe view registry.theory.constructorStructural then
    some .syntactic
  else if Checker.clashEquation registry rc then some .clashEquation
  else if Checker.openContra registry rc then some .openContra
  else if Checker.timeGuardClash registry rc then some .timeGuard
  else if Checker.orderClash rc then some .order
  else if Checker.cyclicOrder rc then some .cyclic
  else if Checker.slotEqClash rc then some .slotEq
  else if Checker.adjacentClash rc then some .adjacent
  else if Checker.occursClash registry rc then some .occurs
  else if sortConflict registry rc then some .sortConflict
  else if Checker.variantSortClash registry rc then some .variantSort
  else if Checker.freshTwiceClash registry whole then some .freshTwice
  else if Checker.lastClash view then some .last
  else if Checker.sortedClash registry rc then some .sortedClash
  else if Checker.atomDistinctClash registry rc then some .atomDistinct
  else if Checker.irreducibleClash registry rc then some .irreducible
  else if groupConflict registry rc then some .groupConflict
  else if Checker.atomConflict registry rc then some .atomConflict
  else (D.patterns.findIdx? (· (LeafView.of ctx) ctx)).map NamedCloser.pattern

/-- **The leaf is still closed by the closer `h` that closed it in the found plan**: that closer's
test, and no other; `false` where the closer is not known. -/
@[inline] def sameCloserCloses (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (h : Option NamedCloser) (ctx : Ctx Sig) : Bool :=
  match h with
  | some c => closerTest registry D ctx c
  | none => false

/-- **A leaf the same closer closes is closed for the search**: its leaf test or a forbidden
pattern of the criteria holds (`closerTest_sound`). -/
theorem sameCloserCloses_sound {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {h : Option NamedCloser} {ctx : Ctx Sig} (hc : sameCloserCloses registry D h ctx = true) :
    (leafCloses registry ctx || patternCloses D ctx) = true := by
  cases h with
  | none => cases hc
  | some c => exact closerTest_sound hc

mutual
/-- The number of leaves of a plan. -/
def planLeaves : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => planLeavesList cases
/-- The number of leaves of the plans of the list. -/
def planLeavesList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => planLeaves p + planLeavesList ps
end

mutual
/-- **The closers of the leaves of a plan that closes `ctx` at once**, whose supply is `next`, in
the plan's order: the closer of each leaf (`leafCloser?`), at the context the search's judgement
gives it (`prunedCasesR`), for the leaf the search closed at once and for the leaves of the
closing suffix's plan; `none` for each leaf below a step whose cases are not the plan's. -/
def planHints (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Plan Sig → List (Option NamedCloser)
  | .close _ => [leafCloser? registry D ctx]
  | .reduce r cases =>
      match prunedCasesR registry D next ctx r with
      | some cs =>
          if cs.length == cases.length then planHintsList registry D cs cases
          else List.replicate (planLeavesList cases) none
      | none => List.replicate (planLeavesList cases) none
/-- Companion of `planHints`: the plans of the cases, each at its case. -/
def planHintsList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) : List (Supply × Ctx Sig) → List (Plan Sig) → List (Option NamedCloser)
  | c :: cs, p :: ps => planHints registry D c.1 c.2 p ++ planHintsList registry D cs ps
  | _, ps => List.replicate (planLeavesList ps) none
end

/-- The plan of the chain of one-case steps `rs` above the plan `q`. -/
@[expose] def chainPlan : List (Reduction Sig) → Plan Sig → Plan Sig
  | [], q => q
  | r :: rs, q => .reduce r [chainPlan rs q]

/-- **The plan the search found below a step, as it hands it up** (`stepResult`): the chain of
one-case steps at its top (`chain`, the topmost first), each with its case, the supply and the
context the search went on with below it, which the step above settles (`settleChain`); and the
plan below them (`below`), minimised.  The plan below a chain is a leaf the search closed at once,
by the leaf closer, a forbidden pattern or the closing suffix, whose steps are not tested, as
before, or a step with another number of cases than one.  With them, the closer that closed each
leaf of the plan below the chain (`hints`), which the walks that settle a chain test first
(`sameCloserCloses`). -/
structure FoundPlan (Sig : GProtocolSignature) where
  chain : List (Reduction Sig × (Supply × Ctx Sig))
  below : Plan Sig
  /-- The closer that closed each leaf of `below`, in the plan's order (`leafCloser?`); `none`
  for a plan the search closed at once, until the step above reads them at its case
  (`FoundPlan.withHints`).  Settling leaves out steps and respells them, but keeps every leaf,
  in its order, so a leaf is found by its position among the plan's leaves. -/
  hints : Option (List (Option NamedCloser)) := none

/-- The steps of a found plan's chain. -/
@[expose] def FoundPlan.steps (p : FoundPlan Sig) : List (Reduction Sig) := p.chain.map (·.1)

/-- The plan a found plan is, every step of its chain kept. -/
@[expose] def FoundPlan.toPlan (p : FoundPlan Sig) : Plan Sig := chainPlan p.steps p.below

/-- **The found plan with the closers of its leaves**, at its case `c`: a plan the search closed
at once, whose closers it has not read yet, has them read at the case (`planHints`); the chain
and the plan stay as they are.  Only settling reads the closers, so a search that does not settle
(`CriteriaData.settle`) reads none. -/
@[expose] def FoundPlan.withHints (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (c : Supply × Ctx Sig) (p : FoundPlan Sig) : FoundPlan Sig :=
  match p.hints with
  | some _ => p
  | none => if D.settle then { p with hints := some (planHints registry D c.1 c.2 p.below) } else p

/-- Reading the closers keeps the chain. -/
@[simp] theorem FoundPlan.withHints_chain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (c : Supply × Ctx Sig) (p : FoundPlan Sig) : (p.withHints registry D c).chain = p.chain := by
  unfold FoundPlan.withHints
  split <;> (try split) <;> rfl

/-- Reading the closers keeps the plan below the chain. -/
@[simp] theorem FoundPlan.withHints_below (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (c : Supply × Ctx Sig) (p : FoundPlan Sig) : (p.withHints registry D c).below = p.below := by
  unfold FoundPlan.withHints
  split <;> (try split) <;> rfl

/-- Reading the closers keeps the plan. -/
theorem FoundPlan.withHints_toPlan (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (c : Supply × Ctx Sig) (p : FoundPlan Sig) : (p.withHints registry D c).toPlan = p.toPlan := by
  unfold FoundPlan.withHints
  split <;> (try split) <;> rfl

/-- Fold sibling branch results (AND): all must succeed; otherwise the open leaves of every
branch that fails, with the step `r` taken at `ctx`, whose supply is `next` (with `n` cases),
prepended to their paths.  `k` is the index of the first result. -/
@[expose] def combineBranches (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat) :
    Nat → List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig))) →
      Except (List (OpenLeaf Sig)) (List (Thunk (FoundPlan Sig)))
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
structural on its fuel and on this run (`goUntil`, in `Step.lean`). -/
@[expose] def freeRunBound : Nat := 1024

/-- A saturation step (an instance, or a step applying the goal's equations, `equationMoves`)
that costs no search fuel: one of the first
`freeSaturation` on the path.  Instantiating a universal and solving an equation are
simplification, as in Tamarin's simplifier, not proof steps.  (A search takes `decomposeTermEq`
and `rewriteObserved` only from `equationMoves`; the closing suffix builds its own.)  The eager
splits, merges and orderings cost none either, nor do the collisions of fresh values, at the
context `ctx` where the step is taken.  None costs none once the path has taken `freeRunBound`
such steps in a row (`Memo.freeRun`). -/
@[expose] def Memo.freeStep (ctx : Ctx Sig) (memo : Memo Sig)
    (r : Reduction Sig) : Bool :=
  decide (memo.freeRun < freeRunBound) && match r with
  | .instantiate _ _ _ | .decomposeTermEq _ _
  | .rewriteObserved _ _ _ => memo.saturationSteps < freeSaturation
  -- eager splitting, merging and ordering are simplification too, and end: every split logs the
  -- `KU` of smaller terms, and is taken only when one of them is not logged yet (a union's again
  -- for a part that became an element, at most once per part), every merge equates two slots
  -- the context has, and every ordering gives a slot without a step its `coerce`
  | .kuImplicit _ _ | .kuUnique _ _ _ | .kdUnique _ _ _ | .kdBeforeKu _ _ _ => true
  -- and the normal-form condition of a construction node (`constructionNormalMove?`): the
  -- search takes it at a node whose condition the context does not have, so once per node
  | .constructionNormal _ => true
  -- so are the collisions of fresh values (`collisionMoves`), the only moves of these kinds a
  -- search takes, and they end too: each equates two slots, or two arguments of recorded
  -- conclusions, that the context has
  | .freshUnique _ | .chainUnique _ _ _ _ | .consumerCollide _ _ _ => true
  -- and the equations between what the context records of one step, at two slots or twice at
  -- one: each equates arguments of facts, or parameters of nodes, the context has
  | .nodeEq _ _ => true
  -- and edge uniqueness: it equates two slots the context has, or closes the branch
  | .edgeUnique _ _ => true
  -- and a slot made the last position (`lastEqualityMoves`), where the ordering with the last
  -- position leaves the split one case: it equates two slots the context has, or closes the
  -- branch.  A split with two cases costs fuel
  | .splitNotBefore i j => atOrBeforeLast ctx.sourceView i j
  -- and the substitution of a slot (`substituteSlotMove?`): it leaves the renamed slot in its
  -- time equation only, or nowhere where the equation goes, and adds no slot, so a path needs
  -- one per slot of its context at most
  | .substituteSlot _ _ => true
  -- and the substitution of a definition (`substitutionMove?`): it leaves `?x` in its defining
  -- equation only and adds no metavariable, so a path needs one per metavariable of its
  -- context at most.  It is free while the path has taken fewer than the context has
  -- metavariable names (`ctxTermCeil`: here a measure of the context, read where a substitution
  -- is taken, and no name), so a path that kept substituting would run out of fuel
  | .substitute _ _ _ => memo.substitutions < ctxTermCeil ctx
  -- and the solution of an equation in a group (`groupSolveMove?`): it replaces an equation of
  -- the context by a definition, and adds no metavariable
  | .solveFor _ _ _ _ => true
  -- and the naming of a sorted group term (`nameTermMove?`): it moves the sort condition onto a
  -- new metavariable.  What bounds a run of free steps, this one among them, is `freeRunBound`
  -- (the check above); the search is a total function by it
  | .nameTerm _ => true
  -- and the root of an equation in a group (`nameTermMove?`): it replaces an equation of the
  -- context by its root, and adds no metavariable.  A change of variables adds one, and costs fuel
  | .root _ _ _ _ _ => true
  -- and the split of a conjunction and the opening of an existential (`formulaInsertMoves`):
  -- each adds the parts of a formula the context has, and opens it once
  | .decomposeFormula (.and _ _) | .openExistsAction _ | .openExistsFormula _
  | .openExistsMsg _ => true
  | _ => false

/-- **The path's bookkeeping after the move `r`** at `ctx`, whose supply is `next`: what the move
records (`Memo.update`), and the run of steps that cost no fuel, which the move extends where it
costs none and ends where it costs some (`Memo.freeStep`).  The search takes it, and so does
`SearchReachable`, each case with its own equations added (`Memo.atCase`). -/
@[expose] def Memo.step (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) (next : Supply) :
    Memo Sig :=
  { Memo.update registry D ctx memo r next with
    freeRun := if memo.freeStep ctx r then memo.freeRun + 1 else 0
    depth := if memo.freeStep ctx r then memo.depth else memo.depth + 1 }

/-- **The fuel left after a step**: all of it after one that costs none (`free`), one less after
one that costs some, and `none` where such a step finds none left: the search stops there, out
of fuel. -/
@[expose] def fuelAfter (free : Bool) (fuel : Nat) : Option Nat :=
  if free then some fuel else
  match fuel with
  | 0 => none
  | f + 1 => some f

/-- **Each step of the search goes down**, in its fuel, and else in what is left of its run of
steps that cost no fuel (`freeRunBound`): the measure the search is a total function by, the
first two of four (the drivers order a step's cases by the last two). -/
theorem Memo.step_lt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig} {next : Supply} {fuel fuel' : Nat}
    (h : fuelAfter (memo.freeStep ctx r) fuel = some fuel') (c c' d d' : Nat) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (fuel', freeRunBound - (Memo.step registry D ctx memo r next).freeRun, c', d')
      (fuel, freeRunBound - memo.freeRun, c, d) := by
  unfold fuelAfter at h
  cases hf : memo.freeStep ctx r with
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
@[expose] def reductionTag : Reduction Sig → String
  | .freshUnique _ => "freshUnique"
  | .openExistsAction _ => "openExistsAction"
  | .decomposeFormula _ => "decomposeFormula"
  | .rewriteObserved _ _ _ => "rewriteObserved"
  | .decomposeTermEq _ _ => "decomposeTermEq"
  | .openExistsFormula _ => "openExistsFormula"
  | .chainUnique _ _ _ _ => "chainUnique"
  | .splitEq _ _ => "splitEq"
  | .consumerCollide _ _ _ => "consumerCollide"
  | .splitAtoms _ _ => "splitAtoms"
  | .instantiate _ _ _ => "instantiate"
  | .openExistsMsg _ => "openExistsMsg"
  | .kuImplicit _ _ => "kuImplicit"
  | .kuUnique _ _ _ => "kuUnique"
  | .kdUnique _ _ _ => "kdUnique"
  | .kdBeforeKu _ _ _ => "kdBeforeKu"
  | .splitNotBefore _ _ => "splitNotBefore"
  | .injectiveEdge _ _ _ _ _ => "injectiveEdge"
  | .injectiveMono _ _ _ _ _ => "injectiveMono"
  | .chainStep _ _ _ _ => "chainStep"
  | .constructionNormal _ => "constructionNormal"
  | .nodeEq _ _ => "nodeEq"
  | .solvePremise _ _ => "solvePremise"
  | .solveAction _ _ => "solveAction"
  | .edgeUnique _ _ => "edgeUnique"
  | .variants _ _ => "variants"
  | .irreducibleEq _ _ _ _ => "irreducibleEq"
  | .substitute _ _ _ => "substitute"
  | .solveFor _ _ _ _ => "solveFor"
  | .splitGroupAtoms _ _ _ _ => "splitGroupAtoms"
  | .nameTerm _ => "nameTerm"
  | .changeVar _ _ _ => "changeVar"
  | .root _ _ _ _ _ => "root"
  | .defVariants _ _ => "defVariants"
  | .sortVariants _ => "sortVariants"
  | .substituteSlot _ _ => "substituteSlot"

mutual
/-- Compact structural rendering: reduction tags with nested branch lists. -/
@[expose] def planRender : Plan Sig → String
  | .close _ => "•"
  | .reduce r [sub] => s!"{reductionTag r} → {planRender sub}"
  | .reduce r cases => s!"{reductionTag r} [{planRenderList cases}]"
@[expose] def planRenderList : List (Plan Sig) → String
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
* the greedy driver applies that to every node of the plan it returns, and because
  children are finished first a single bottom-up pass reaches the fixpoint
  (`synthPlanE`).  It does so when the plan is asked for (`stepResult`), so that a
  search that fails, whose plans nobody asks for, spends nothing on them: on WireGuard's
  forward secrecy at fuel 64, which runs out of fuel, the test of the steps of subtrees
  that closed took three quarters of the search's time before.  A chain of one-case steps
  is settled at once, by the step above it or at the root (`settleChain`).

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
(`synthPlanE` applies `dropStep` at every node; a suffix chain is assembled by
`buildSuffixChain` and needs this.) -/
partial def minimizeChain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) :
    Plan Sig → Plan Sig
  | .reduce r [sub] =>
      match prunedCases registry next ctx r with
      | some [c] =>
          let sub' := minimizeChain registry c.1 c.2 sub
          if planChecks registry next ctx sub' then sub' else .reduce r [sub']
      | _ => .reduce r [sub]
  | p => p

/-- **A plan the search keeps where it minimises one** at `ctx`, whose supply is `next`: one the
checker over the traces the criteria keep, with their data `D`, accepts there (`planChecksR`), and
whose steps' data apply no destructor, have no public name with a prime and have every
application at its symbol's arity (`Plan.dataPasses`, each test on its own), as those of the moves
the search takes do, the second where the context has no such name.  The test by which a minimised plan is kept (`tryCloseSuffixMin`,
`dropStep`), so that the minimisation needs no proof. -/
@[expose] def planKept (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (p : Plan Sig) : Bool :=
  planChecksR registry D next ctx p && p.dataPasses .noDestructor &&
    p.dataPasses (.concrete GTerm.unprimed) && p.dataPasses .wellFormed

/-- **The plans the closing suffix proposes** at `ctx`, whose supply is `next`: none where it does
not close the leaf, the leaf closed where it closes without a move, and else the chain it builds,
minimised (`minimizeChain`), and then as built.  Untrusted: `tryCloseSuffixMin` keeps the first
the search keeps (`planKept`). -/
@[expose] def suffixCandidates (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) (substituted : Bool := false) (tamarin : Bool := false) :
    List (Plan Sig) :=
  -- the closing suffix is the same over every trace and over non-redundant traces
  let (n0, ms0) := applyPhase registry (next, ctx)
    (producerMoves registry {} ctx {})
  let (n1a, ms1a) := applyPhase registry n0
    (freshUniqueMovesE registry n0.2 ++ chainUniqueMoves registry (lineageFirst registry) n0.2 n0.1
        tamarin
      ++ consumerCollideMoves registry (lineageFirst registry) n0.2 n0.1 substituted tamarin)
  -- steps the collisions identified are merged: their nodes are one instance
  let (n1, ms1b) := applyPhase registry n1a (nodeEqMoves registry n1a.2)
  let ms1 := ms1a ++ ms1b
  let (n2, ms2) := applyPhaseIter registry decomposeTermEqMoves 4 n1
  -- under a carrier with equations the leaf closers compare actions after substituting the
  -- definitions, so renaming observations along equations adds nothing
  let (n3, ms3) := if registry.theory.constructorStructural
    then applyPhaseIter registry rewriteObservedMoves 4 n2 else (n2, [])
  if leafCloses registry n3.2 then
    let ms := ms0 ++ ms1 ++ ms2 ++ ms3
    if ms.isEmpty then [.close .contra]
    else match buildSuffixChain registry next ctx ms with
      | some chain => [minimizeChain registry next ctx chain, chain]
      | none => []
  else []

/-- **The construction nodes the context can mark irreducible**: `constructionNormal s` for each
slot `s` with a node of the construction rule of a symbol the criteria's data name
(`CriteriaData.constructionNormal`, and `CriteriaData.constructionNormalAC` for the condition up
to the arrangement of AC factors), whose normal-form condition the context does not have yet
(`Checker.constructionNormalAt?`).  None over a carrier without a table of variants and without
a group, where the checker refuses the reduction. -/
@[expose] def constructionNormalMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  if (D.constructionNormal.isEmpty && D.constructionNormalAC.isEmpty)
    || (registry.theory.variants.isEmpty && registry.theory.groups.isEmpty) then [] else
  let slots := (ctx.filterMap fun c => match c with
    | .node s _ => some s
    | _ => none).eraseDups
  slots.filterMap fun s =>
    match Checker.constructionNormalAt? registry D.constructionNormal D.constructionNormalAC ctx
        s with
    | some c => if ctx.contains c then none else some (Reduction.constructionNormal s)
    | none => none

/-- **The plans that close `ctx` by marking a construction node irreducible**, Tamarin's
normal-form condition N1 for the instances of a construction rule: `constructionNormal s`
(`constructionNormalMoves`) where the leaf closer closes its one case.  The node then concludes
an irreducible application of its symbol, or one up to the arrangement of AC factors, which the
context equates with a term of another head (`Checker.irreducibleHead`): a `ku_inv` or a `ku_mult`
node that would conclude `KU(exp(?0, ?1))`, say.  A node at the head of a table's normal-form
pattern (`exp`) that `solveAction` or `solvePremise` inserts has its condition from the insertion
(`Checker.withConstructionNormal`), so the marks here are at the other symbols the data name, and
at a node such a head that another reduction placed. -/
@[expose] def constructionNormalCandidates (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : List (Plan Sig) :=
  (constructionNormalMoves registry D ctx).filterMap fun r =>
    match checkReductionFromR registry D next ctx r with
    | some [c] => if leafCloses registry c.2 then some (.reduce r [.close .contra]) else none
    | _ => none

/-- **The closing suffix** at `ctx`, whose supply is `next`, if it closes the leaf, emitting only
the moves the closure needs: the first plan the suffix proposes (`suffixCandidates`: its chain
minimised, then as built) that the search keeps at `ctx` (`planKept`: the checker over the traces
the criteria keep, with their data `D`, accepts it, the test by which the search drops a step,
`dropStep`, and its steps' data apply no destructor); where it proposes none, a plan that marks a
construction node irreducible (`constructionNormalCandidates`).  So the minimisation needs no
proof, and stays untrusted: a minimised chain the test refuses gives way to the chain as built,
and the plan is one the test accepts by construction (`tryCloseSuffixMin_kept`).  `D` also says
whether the context's definitions are substituted (`CriteriaData.eagerSubstitution`), and its
heuristic which lineages the collisions take (`Heuristic.tamarinLineage`). -/
@[expose] def tryCloseSuffixMin (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Option (Plan Sig) :=
  match (suffixCandidates registry next ctx D.eagerSubstitution D.heuristic.tamarinLineage).find?
      (planKept registry D next ctx) with
  | some p => some p
  | none => (constructionNormalCandidates registry D next ctx).find?
      (planKept registry D next ctx)

/-- **The closing suffix's plan is one the checker accepts** at the context, over the traces the
criteria keep, and its steps' data apply no destructor: it is chosen by that test. -/
theorem tryCloseSuffixMin_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {p : Plan Sig} (h : tryCloseSuffixMin registry D next ctx = some p) :
    planKept registry D next ctx p = true := by
  unfold tryCloseSuffixMin at h
  split at h
  · rename_i q hq
    cases h
    exact List.find?_some hq
  · exact List.find?_some h

/-- **The plans of the contradiction to injective fact instances** at `ctx`, whose supply is
`next`: each reduction `injectiveEdges` and `injectiveMonos` propose, with each case the checker
leaves closed (the
syntactic closer prunes the others, `prunedCasesR`, as the checker does). -/
@[expose] def injectivePlans (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : List (Plan Sig) :=
  (injectiveEdges registry ctx ++ injectiveMonos registry ctx).filterMap fun r =>
    (prunedCasesR registry D next ctx r).map fun cs => Plan.reduce r (cs.map fun _ => .close .contra)

/-- **The closing suffix as the search tries it** at `ctx`, whose supply is `next`: first
Tamarin's contradiction to injective fact instances (`injectivePlans`: an edge of an injective fact
and a node with an instance of the same first argument strictly between its ends), which Tamarin
asks with its other contradictions (`nonInjectiveFactInstances`, `Contradictions.hs:185-210`);
then the plans that mark a construction node irreducible where the leaf closer closes its one case
(`constructionNormalCandidates`); each the first the search keeps (`planKept`).  The chain of
collisions, merges and single-case chases that the step tactics try first (`tryCloseSuffixMin`) is
not tried here: it closes a leaf where a collision of fresh values is pending, and the step's
simplification takes the pending collisions (`collisionMoves`) before it asks for a contradiction,
as Tamarin's simplifier merges the steps that take one fresh name (`enforceNodeUniqueness`,
`lib/theory/src/Theory/Constraint/Solver/Simplify.hs:179`) before its next step asks
(`isFinished`).  Once the step took the collisions, the chain closed no leaf of the test suite or
the examples (measured 2026-12-07). -/
@[expose] def closingSuffix (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Option (Plan Sig) :=
  match (injectivePlans registry D next ctx).find? (planKept registry D next ctx) with
  | some p => some p
  | none => (constructionNormalCandidates registry D next ctx).find?
      (planKept registry D next ctx)

/-- **The search's closing suffix gives a plan the checker accepts** at the context, over the traces
the criteria keep, whose steps' data apply no destructor: it is chosen by that test. -/
theorem closingSuffix_kept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {p : Plan Sig} (h : closingSuffix registry D next ctx = some p) :
    planKept registry D next ctx p = true := by
  unfold closingSuffix at h
  split at h
  · rename_i q hq
    cases h
    exact List.find?_some hq
  · exact List.find?_some h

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
  | .freshUnique n => .freshUnique (rp n)
  | .openExistsAction φ => .openExistsAction (rφ φ)
  | .decomposeFormula φ => .decomposeFormula (rφ φ)
  | .rewriteObserved A src dst => .rewriteObserved (ra A) (rp src) (rp dst)
  | .decomposeTermEq l r => .decomposeTermEq (rp l) (rp r)
  | .openExistsFormula φ => .openExistsFormula (rφ φ)
  | .chainUnique A n chain off => .chainUnique (ra A) (rp n) (chain.map rf) off
  | .splitEq a b => .splitEq (rm a) (rm b)
  | .consumerCollide n chain off => .consumerCollide (rp n) (chain.map rf) off
  | .splitAtoms l r => .splitAtoms (rp l) (rp r)
  | .instantiate φ σ ρ => .instantiate (rφ φ) (σ.map fun (m, p) => (m, rp p)) ρ
  | .openExistsMsg φ => .openExistsMsg (rφ φ)
  | .kuImplicit p j => .kuImplicit (rp p) j
  | .kuUnique p i j => .kuUnique (rp p) i j
  | .kdUnique p i j => .kdUnique (rp p) i j
  | .kdBeforeKu p i j => .kdBeforeKu (rp p) i j
  | .chainStep s k u l => .chainStep s k u l
  | .constructionNormal s => .constructionNormal s
  | .solveAction s A => .solveAction s (ra A)
  | .variants l r => .variants (rp l) (rp r)
  | .irreducibleEq l r p q => .irreducibleEq (rp l) (rp r) (rp p) (rp q)
  | .substitute y u pos => .substitute (rm y) (rp u) pos
  | .solveFor l r y u => .solveFor (rp l) (rp r) (rm y) (rp u)
  | .splitGroupAtoms l r u v => .splitGroupAtoms (rp l) (rp r) (rp u) (rp v)
  | .nameTerm (.isFresh u) => .nameTerm (.isFresh (rp u))
  | .nameTerm (.isConst u) => .nameTerm (.isConst (rp u))
  | .changeVar y f u => .changeVar (rm y) f (rp u)
  | .root l r a b g => .root (rp l) (rp r) (rp a) (rp b) g
  | .defVariants y u => .defVariants (rm y) (rp u)
  | .sortVariants (.isFresh u) => .sortVariants (.isFresh (rp u))
  | .sortVariants (.isConst u) => .sortVariants (.isConst (rp u))
  | .splitNotBefore i j => .splitNotBefore i j
  | .injectiveEdge s k u l j => .injectiveEdge s k u l j
  | .injectiveMono i l j l' p => .injectiveMono i l j l' p
  | .nodeEq s u => .nodeEq s u
  | .solvePremise s l => .solvePremise s l
  | .edgeUnique e₁ e₂ => .edgeUnique e₁ e₂
  | .substituteSlot s u => .substituteSlot s u

/-- The reduction `r`, a substitution named where the context `ctx` has its equation, which a
context without an earlier step may have elsewhere. -/
@[expose] def substituteHere (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) :
    Reduction Sig → Reduction Sig
  | .substitute y u _ => .substitute y u (substitutePos registry.theory ctx y u)
  | r => r

/-- The cases of `r` at `ctx`, whose supply is `next`, as the search takes them
(`prunedCasesR`), with `r`, where they are `n`. -/
@[expose] def casesOfLength (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (n : Nat) (r : Reduction Sig) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  match prunedCasesR registry D next ctx r with
  | some ctxs => if ctxs.length == n then some (r, ctxs) else none
  | none => none

/-- **A step of a plan found after `substitute x t`, as `ctx` takes it**, which lacks the
substitution: the step `r` as the plan has it, and else with `t` spelled `?x`
(`respellReduction`), each named where `ctx` has its equations (`substituteHere`); with its
cases at `ctx`, where they are `n`, as many as the plan has sub-plans. -/
@[expose] def respellStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (x : TermMetaId) (t : Sig.GTermPattern) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (casesOfLength registry D next ctx n (substituteHere registry ctx r)).orElse fun _ =>
    casesOfLength registry D next ctx n (substituteHere registry ctx (respellReduction x t r))

mutual
/-- **A plan found after `substitute x t`, as a plan of `ctx`, which lacks the substitution**:
each step as the plan has it where the checker takes it at the context reached, with as many
cases as the plan has sub-plans, and otherwise with `t` spelled `?x` (`respellStep`); each
leaf closed as the search closes one.  `none` when a step is taken neither way, or a leaf does
not close: the plan needs the substitution.  A plan that checks at `ctx` as it is, is returned
as it is.  Below a substitution `substitute y u` that the plan keeps, `t` is spelled with `?y`
replaced too.  Each step is taken at its context with the cases the search's judgement reads
(`prunedCasesR`), so a plan returned is one that judgement accepts at `ctx` (`respell_checks`,
in `Metatheory/Search/CertifyData.lean`). -/
@[expose] def respell (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (next : Supply) (ctx : Ctx Sig) : Plan Sig → Option (Plan Sig)
  | .close c => if leafCloses registry ctx || patternCloses D ctx then some (.close c) else none
  | .reduce r cases =>
      match respellStep registry D x t next ctx r cases.length with
      | none => none
      | some (r', ctxs) =>
          let t' := match r' with
            | .substitute y u _ => t.subst (substAt y u)
            | _ => t
          (respellList registry D x t' ctxs cases).map (.reduce r' ·)
/-- Companion of `respell`. -/
@[expose] def respellList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    List (Supply × Ctx Sig) → List (Plan Sig) → Option (List (Plan Sig))
  | [], [] => some []
  | c :: ctxs, plan :: plans =>
      match respell registry D x t c.1 c.2 plan with
      | some p => (respellList registry D x t ctxs plans).map (p :: ·)
      | none => none
  | _, _ => none
end

/-- **The tests a plan the search keeps passes in its data** (`planKept` but its judgement): its
steps' data apply no destructor, have no public name with a prime, and have every application at
its symbol's arity. -/
@[expose] def dataKept (p : Plan Sig) : Bool :=
  p.dataPasses .noDestructor && p.dataPasses (.concrete GTerm.unprimed) &&
    p.dataPasses .wellFormed

/-- Drop a single-branch step whose continuation checks without it.  One test per node:
the continuation is already minimal where it stands, so re-minimizing it here (as
`minimizeChain` does for a closing suffix) would re-check the same subtree once per
ancestor, which on a deep plan costs more than the search.  The test is the checker over the
traces the criteria keep, with the data `D` it is given: `synthPlanE`, which closes a leaf by a
pattern, passes the criteria's data, and `outline`, which does not, passes it without the
patterns (`CriteriaData.withoutPatterns`).  A substitution is tested with the steps below it
spelled as before it where the context without it refuses them (`respell`), which takes each
step with the cases that test reads, so that a plan it returns is one the test accepts at `ctx`
(`respell_checks`); the respelled plan is kept where its steps' data apply no destructor too
(`dataKept`): so every plan `dropStep` returns in place of its argument is one the search keeps
(`planKept`, `dropStep_kept`), and the minimisation, `respell` too, stays untrusted. -/
@[expose] def dropStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Plan Sig → Plan Sig
  -- a substitution is dropped when the plan below it checks without it, its steps spelled as
  -- before the substitution where they have to be (`respell`); the walk that respells it is
  -- that check, so the plan it returns is not checked again
  | .reduce (.substitute x t pos) [sub] =>
      ((respell registry D x t next ctx sub).filter dataKept).getD
        (.reduce (.substitute x t pos) [sub])
  | .reduce r [sub] =>
      if planChecksR registry D next ctx sub then sub else .reduce r [sub]
  | p => p

/-! ### A chain of one-case steps settled with one walk

`dropStep` tests a one-case step by walking the whole plan below it without the step, so a chain
of `k` one-case steps that go walks the plan below them `k` times; a test that keeps a step fails
within a few nodes, at the first step below that needs it.  The search takes one-case steps in
chains: it substitutes the definitions a step adds one at a time, right after it, and merges,
collides, splits and instantiates before it chases further.  On WireGuard's `auth_init` ten
steps dropped one after another above one subtree of about 300 nodes cost half a second each,
where only the runs of substitutions were settled with one walk.

So the search hands up, from each step, the chain of one-case steps at the top of its plan, each
with the case the search went on with, and the plan below them, minimised (`FoundPlan`); the step
above the chain, one with another number of cases, or the root, settles the whole chain at once
(`settleChain`): one walk of the plan below the chain without any of its steps (`draftWalk`), each
step below spelled as before the substitutions left out where it has to be; where that walk
fails, a step of the chain is needed: each is probed from the bottom, at the context the search
took it at, by the first few nodes of the walk `dropStep` would make (`draftProbe`,
`chainProbed`), which find the failure of a test that keeps the step, most of the time.  Where the
probes leave none out, the chain is kept as it is; else the chain without those they leave out is
walked once (`chainWalk`), and where it fails below a step they left out for want of it, the step
the failure needs is found by walking the way down to the failure again, and only that way
(`blame`, `retrace`), taken, and the walk goes on below it.  The steps above a step taken back so
were probed while it was left out, so the chain can keep one of them that a test at a time, made
with the step present, would drop.  Where that walk fails anyway, each step is tested on its own,
from the bottom (`chainSteps`).  The walks are the search's judgement
(`planChecksR`), so the plan is one the search keeps either way (`settleChain_kept`, in
`Metatheory/Search/CertifyData.lean`), and the minimisation, the probes too, stays untrusted. -/

/-- **A plan the minimisation is deciding**: a plan in which a one-case step it leaves out is
marked (`left r sub`), not taken: the steps of `sub` are spelled as the search found them after
`r`, and, where `r` is a substitution `substitute x t`, are spelled with `?x` for `t` again where
the context without the substitution refuses them (`draftWalk`).  Each leaf has the closer that
closed it in the found plan (`hint`, `FoundPlan.hints`), which the walks test first. -/
inductive DraftPlan (Sig : GProtocolSignature) where
  | close (c : Closer) (hint : Option NamedCloser)
  | reduce (r : Reduction Sig) (cases : List (DraftPlan Sig))
  | left (r : Reduction Sig) (sub : DraftPlan Sig)

mutual
/-- **A plan as a draft, with no step left out**, each leaf with its closer from `hints`, in the
plan's order (a leaf past the end of `hints` with none); with the closers left over. -/
@[expose] def DraftPlan.ofPlanH : Plan Sig → List (Option NamedCloser) →
    DraftPlan Sig × List (Option NamedCloser)
  | .close c, hs => (.close c hs.head?.join, hs.tail)
  | .reduce r cases, hs =>
      let (ds, hs') := DraftPlan.ofPlanListH cases hs
      (.reduce r ds, hs')
/-- Companion of `DraftPlan.ofPlanH`. -/
@[expose] def DraftPlan.ofPlanListH : List (Plan Sig) → List (Option NamedCloser) →
    List (DraftPlan Sig) × List (Option NamedCloser)
  | [], hs => ([], hs)
  | p :: ps, hs =>
      let (d, hs₁) := DraftPlan.ofPlanH p hs
      let (ds, hs₂) := DraftPlan.ofPlanListH ps hs₁
      (d :: ds, hs₂)
end

/-- **The plan below a chain as a draft**, each leaf with the closer that closed it in the found
plan (`FoundPlan.hints`). -/
@[expose] def FoundPlan.belowDraft (p : FoundPlan Sig) : DraftPlan Sig :=
  (DraftPlan.ofPlanH p.below (p.hints.getD [])).1

/-- The spellings of `r` after it below the dropped substitutions `pend` (`pendingStep`), each one
that differs from the one before. -/
@[expose] def respellings (pend : List (TermMetaId × Sig.GTermPattern)) (r : Reduction Sig) :
    List (Reduction Sig) :=
  match pend with
  | [] => []
  | (x, t) :: rest =>
      let r' := respellReduction x t r
      if r' == r then respellings rest r else r' :: respellings rest r'

/-- **A step of a draft, as `ctx` takes it** below the dropped substitutions `pend`, the innermost
first: the first spelling the search's judgement takes at `ctx` with `n` cases, named where `ctx`
has its equations (`substituteHere`), with those cases (`casesOfLength`).  The spellings are the
step as the plan has it, then with the innermost substitution's term spelled as its
metavariable, then the next one's too, and so on: the spellings `respell` reaches when it drops
the substitutions one at a time, from the innermost (`respellReduction`).  The step as the plan
has it is tried first, and in most nodes it is taken; a spelling the same as the one before is not
tried again (`respellings`). -/
@[expose] def pendingStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (casesOfLength registry D next ctx n (substituteHere registry ctx r)).orElse fun _ =>
    (respellings pend r).findSome? fun r' =>
      casesOfLength registry D next ctx n (substituteHere registry ctx r')

/-- The dropped substitutions below a step the plan keeps: below `substitute y u`, every term is
spelled with `u` for `?y`, as the steps the search found after it are (`respell`). -/
@[expose] def pendingAfter (r : Reduction Sig) (pend : List (TermMetaId × Sig.GTermPattern)) :
    List (TermMetaId × Sig.GTermPattern) :=
  match r with
  | .substitute y u _ => pend.map fun (x, t) => (x, t.subst (substAt y u))
  | _ => pend

/-- The dropped substitutions below a step left out: the step's, where it is a substitution, in
front. -/
@[expose] def leftPend (r : Reduction Sig) (pend : List (TermMetaId × Sig.GTermPattern)) :
    List (TermMetaId × Sig.GTermPattern) :=
  match r with
  | .substitute x t _ => (x, t) :: pend
  | _ => pend

mutual
/-- **The plan a draft stands for, if the search's judgement takes it at `ctx`**, whose supply is
`next`, below the dropped substitutions `pend` (innermost first): each step left out left out of
the plan, each other step in the first spelling the judgement takes with as many cases as the
draft has sub-drafts (`pendingStep`), each leaf closed by the closer that closed it in the found
plan (`sameCloserCloses`).  `none` where a step is taken in no
spelling, or a leaf does not close.  So a plan it returns is one that judgement
accepts at `ctx` (`draftWalk_checks`, in `Metatheory/Search/CertifyData.lean`). -/
@[expose] def draftWalk (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply)
    (ctx : Ctx Sig) : DraftPlan Sig → Option (Plan Sig)
  | .left r sub => draftWalk registry D (leftPend r pend) next ctx sub
  | .close c h => if sameCloserCloses registry D h ctx then some (.close c) else none
  | .reduce r cases =>
      match pendingStep registry D pend next ctx r cases.length with
      | none => none
      | some (r', ctxs) =>
          (draftWalkList registry D (pendingAfter r' pend) ctxs cases).map (.reduce r' ·)
/-- Companion of `draftWalk`: the sub-drafts, each at its case. -/
@[expose] def draftWalkList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (pend : List (TermMetaId × Sig.GTermPattern)) :
    List (Supply × Ctx Sig) → List (DraftPlan Sig) → Option (List (Plan Sig))
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | c :: ctxs, p :: ps =>
      match draftWalk registry D pend c.1 c.2 p with
      | some q => (draftWalkList registry D pend ctxs ps).map (q :: ·)
      | none => none
end

mutual
/-- **The first nodes of a draft check at `ctx`**: `draftWalk`, depth first, until it has taken
`b` steps or closed `b` leaves (a step left out counting as none): `none` where it fails before,
else what is left of `b`.  A test `dropStep` makes that keeps a step fails within a few nodes
nearly always, at the first step below that needs it; one that drops it walks the whole plan
below.  Every step it takes counts, a substitution too: in a chain of thirty one-case steps, most
of them substitutions, a probe that passed over the substitutions walked the chain below it,
every probe of the chain. -/
@[expose] def draftProbe (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (pend : List (TermMetaId × Sig.GTermPattern)) (b : Nat)
    (next : Supply) (ctx : Ctx Sig) : DraftPlan Sig → Option Nat
  | .left r sub => draftProbe registry D (leftPend r pend) b next ctx sub
  | .close _ h =>
      if b == 0 then some 0
      else if sameCloserCloses registry D h ctx then some (b - 1) else none
  | .reduce r cases =>
      if b == 0 then some 0 else
      match pendingStep registry D pend next ctx r cases.length with
      | none => none
      | some (r', ctxs) => draftProbeList registry D (pendingAfter r' pend) (b - 1) ctxs cases
/-- Companion of `draftProbe`: the sub-drafts in turn, each with what the earlier ones left. -/
@[expose] def draftProbeList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (pend : List (TermMetaId × Sig.GTermPattern)) (b : Nat) :
    List (Supply × Ctx Sig) → List (DraftPlan Sig) → Option Nat
  | [], [] => some b
  | c :: ctxs, p :: ps =>
      match draftProbe registry D pend b c.1 c.2 p with
      | some b' => draftProbeList registry D pend b' ctxs ps
      | none => none
  | _, _ => none
end

/-- **The nodes the probe of a step walks** (`draftProbe`, `chainProbed`): few, since a test
that keeps a step nearly always fails within a few nodes, and the walk that confirms the probes'
choices takes back a step whose probe stopped before the failure (`chainWalk`). -/
@[expose] def probeBudget : Nat := 4

/-- **The draft of a chain of one-case steps above the draft `below`**, the plan below the chain
(`FoundPlan.belowDraft`): each step with whether it is left out (`true`), the topmost first. -/
@[expose] def chainDraft (steps : List (Reduction Sig × Bool)) (below : DraftPlan Sig) :
    DraftPlan Sig :=
  steps.foldr (fun (r, l) d => if l then .left r d else .reduce r [d]) below

/-- **The chain of one-case steps `rs` above the plan `below` with each step probed**, from the
bottom, at the context the search took it at (`ctx`, whose supply is `next`, for the top one, and
the case of the step above for the others, as the search handed them up): left out (`true`) where
the probe of the draft below it, without it, finds no failure in its first nodes (`draftProbe`),
as `dropStep` drops it where the walk of the whole plan below finds none; taken where it finds
one, as `dropStep` keeps it. -/
@[expose] def chainProbed (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : List (Reduction Sig × (Supply × Ctx Sig)) → DraftPlan Sig →
      List (Reduction Sig × Bool)
  | [], _ => []
  | (r, c) :: rs, below =>
      let sub := chainProbed registry D c.1 c.2 rs below
      (r, (draftProbe registry D (leftPend r []) probeBudget next ctx
        (chainDraft sub below)).isSome) :: sub

/-- **A step on the walk's way down from the top of a chain to where it stands**
(`chainWalk`). -/
inductive WalkFrame (Sig : GProtocolSignature) where
  /-- A step of the chain, as the plan has it, that the walk leaves out, with the walk's supply
  and context where the step stands, and the substitutions left out above it, the innermost
  first. -/
  | left (r : Reduction Sig) (next : Supply) (ctx : Ctx Sig)
      (pend : List (TermMetaId × Sig.GTermPattern))
  /-- A step the walk took, as the plan has it, with its number of cases, and the case the way
  goes on in. -/
  | taken (r : Reduction Sig) (n k : Nat)

/-- **Where the walk failed**: at a step of the plan, as the plan has it, with its number of
cases, which the context refuses; or at a leaf the search's test does not close, with the closer
that closed it in the found plan. -/
inductive WalkStop (Sig : GProtocolSignature) where
  | step (r : Reduction Sig) (n : Nat)
  | leaf (hint : Option NamedCloser)

/-- **The walk's way, again**, from the substitutions left out `pend`, the supply `next` and the
context `ctx` where its first step stands, the outermost first: each step the walk took, taken
again, with as many cases, in the case the way goes on in; each step it left out, taken where
`keep` is set, and else left out again.  Where the way ends, what the walk has there; `none` where
a step is refused. -/
@[expose] def retrace (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (keep : Bool) :
    List (TermMetaId × Sig.GTermPattern) → Supply → Ctx Sig → List (WalkFrame Sig) →
      Option (List (TermMetaId × Sig.GTermPattern) × Supply × Ctx Sig)
  | pend, next, ctx, [] => some (pend, next, ctx)
  | pend, next, ctx, .left r _ _ _ :: fs =>
      if keep then
        match pendingStep registry D pend next ctx r 1 with
        | some (r', [c]) => retrace registry D keep (pendingAfter r' pend) c.1 c.2 fs
        | _ => none
      else retrace registry D keep (leftPend r pend) next ctx fs
  | pend, next, ctx, .taken r n k :: fs =>
      match pendingStep registry D pend next ctx r n with
      | some (r', cs) =>
          match cs[k]? with
          | some c => retrace registry D keep (pendingAfter r' pend) c.1 c.2 fs
          | none => none
      | none => none

/-- **The walk's failure is mended** where the walk has `pend`, `next` and `ctx`: the step is
taken there, or the leaf closes there. -/
@[expose] def stopMended (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply)
    (ctx : Ctx Sig) : WalkStop Sig → Bool
  | .step r n => (pendingStep registry D pend next ctx r n).isSome
  | .leaf h => sameCloserCloses registry D h ctx

/-- **The failure is mended by taking the step the walk left out at `trail[i]`** (the way, the
innermost first): taken where it stands, then the way below it walked again (`retrace`), the
steps left out below it taken too where `keep` is set; the failure is mended where the way ends
(`stopMended`). -/
@[expose] def mendedAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (trail : List (WalkFrame Sig)) (stop : WalkStop Sig) (keep : Bool)
    (i : Nat) : Bool :=
  match trail[i]? with
  | some (.left r next ctx pend) =>
      match pendingStep registry D pend next ctx r 1 with
      | some (r', [c]) =>
          match retrace registry D keep (pendingAfter r' pend) c.1 c.2 (trail.take i).reverse with
          | some (pend', next', ctx') => stopMended registry D pend' next' ctx' stop
          | none => false
      | _ => false
  | _ => false

/-- **The first of `xs` that `t` holds of**, by bisection, where `t` holds of every element after
one it holds of: `t` is asked of the last, and then of the middle of what is left, as many times
as `xs` has elements at most.  `none` where it does not hold of the last. -/
@[expose] def bisect (t : Nat → Bool) (xs : Array Nat) : Option Nat :=
  if xs.isEmpty || !t (xs.getD (xs.size - 1) 0) then none else go xs.size 0 (xs.size - 1)
where
  /-- The search between `lo` and `hi`, where `t` holds of `xs[hi]`. -/
  go : Nat → Nat → Nat → Option Nat
    | 0, _, hi => some (xs.getD hi 0)
    | fuel + 1, lo, hi =>
        if hi ≤ lo then some (xs.getD hi 0) else
        let mid := (lo + hi) / 2
        if t (xs.getD mid 0) then go fuel lo mid else go fuel (mid + 1) hi

/-- **The step of the chain the walk's failure needs**, among the steps it left out on its way
`trail` (the innermost first), by its depth, the number of steps above it on the way: the first of
the three deepest whose taking mends the failure (`mendedAt`); else the deepest from which taking
every step left out mends it, found by bisection (`bisect`); `none` where none does. -/
@[expose] def blame (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (trail : List (WalkFrame Sig)) (stop : WalkStop Sig) : Option Nat :=
  let lefts := (List.range trail.length).filter fun i => match trail[i]? with
    | some (.left ..) => true
    | _ => false
  let depth := fun i => trail.length - 1 - i
  match (lefts.take 3).find? (mendedAt registry D trail stop false) with
  | some i => some (depth i)
  | none => (bisect (mendedAt registry D trail stop true) lefts.toArray).map depth

mutual
/-- **The walk of the plan below a chain**, at `ctx`, whose supply is `next`, below the steps of its
way `trail` (the innermost first) and the substitutions left out `pend` (the innermost first):
each step taken in the first spelling the context takes with as many cases (`pendingStep`), and
the walk at each of its cases; each leaf closed by the search's test.  Where a step is refused,
or a leaf does not close, the failure, with the step of the chain it needs (`blame`). -/
@[expose] def fixedWalk (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (trail : List (WalkFrame Sig))
    (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) :
    DraftPlan Sig → Except (Option Nat) (Plan Sig)
  -- the plan below a chain has no step left out; one would be left out, as `draftWalk` does
  | .left r sub => fixedWalk registry D trail (leftPend r pend) next ctx sub
  | .close c h =>
      if sameCloserCloses registry D h ctx then .ok (.close c)
      else .error (blame registry D trail (.leaf h))
  | .reduce r cases =>
      match pendingStep registry D pend next ctx r cases.length with
      | none => .error (blame registry D trail (.step r cases.length))
      | some (r', cs) =>
          (fixedWalkList registry D trail (pendingAfter r' pend) r cases.length 0 cs cases).map
            (.reduce r' ·)
/-- Companion of `fixedWalk`: the plans of the cases of the step `r` with `n` cases, each at its
case, from the `k`-th. -/
@[expose] def fixedWalkList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (trail : List (WalkFrame Sig))
    (pend : List (TermMetaId × Sig.GTermPattern)) (r : Reduction Sig) (n k : Nat) :
    List (Supply × Ctx Sig) → List (DraftPlan Sig) → Except (Option Nat) (List (Plan Sig))
  | [], [] => .ok []
  | [], _ :: _ => .error none
  | _ :: _, [] => .error none
  | c :: cs, p :: ps =>
      match fixedWalk registry D (.taken r n k :: trail) pend c.1 c.2 p with
      | .ok q => (fixedWalkList registry D trail pend r n (k + 1) cs ps).map (q :: ·)
      | .error e => .error e
end

/-- **The walk that confirms the probes' choices on a chain**, the steps `steps` with whether
the probes left them out, above the plan `below`: at `ctx`, whose supply is `next`, below the
steps of its way `trail` (the innermost first) and the substitutions left out `pend`, a step the
probes left out is left out, and a step they kept is taken; where the walk fails below a step left
out for want of it, as a probe that ends before the failure misses it (the failure's `blame` is
the step's depth, the length of the way above it), the step is taken, and the walk goes on below it
again.  Below the chain, the plan is walked (`fixedWalk`).  A failure that needs a step above is
handed up, with its depth. -/
@[expose] def chainWalk (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (below : DraftPlan Sig) (trail : List (WalkFrame Sig))
    (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) :
    List (Reduction Sig × Bool) → Except (Option Nat) (Plan Sig)
  | [] => fixedWalk registry D trail pend next ctx below
  | (r, true) :: rs =>
      match chainWalk registry D below (.left r next ctx pend :: trail) (leftPend r pend) next ctx
          rs with
      | .ok q => .ok q
      | .error (some d) =>
          if d == trail.length then
            -- the step is needed: taken, and the walk goes on below it
            match pendingStep registry D pend next ctx r 1 with
            | some (r', [c]) =>
                (chainWalk registry D below (.taken r 1 0 :: trail) (pendingAfter r' pend) c.1 c.2
                  rs).map (.reduce r' [·])
            | _ => .error (blame registry D trail (.step r 1))
          else .error (some d)
      | .error none => .error none
  | (r, false) :: rs =>
      match pendingStep registry D pend next ctx r 1 with
      | some (r', [c]) =>
          (chainWalk registry D below (.taken r 1 0 :: trail) (pendingAfter r' pend) c.1 c.2
            rs).map (.reduce r' [·])
      | _ => .error (blame registry D trail (.step r 1))

/-- **Each step of a chain tested on its own**, at the context the search took it at, from the
bottom, as `dropStep` tests it: the plan below it, settled, walked without it (`draftWalk`), each
leaf closed by the closer that closed it in the found plan, `hints` in the plan's order
(`sameCloserCloses`), as the other walks close it.  What the search did before it settled a chain
with one walk. -/
@[expose] def chainSteps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (hints : List (Option NamedCloser)) (next : Supply) (ctx : Ctx Sig) :
    List (Reduction Sig) → Plan Sig → Plan Sig
  | [], below => below
  | r :: rs, below =>
      match casesOfLength registry D next ctx 1 r with
      | some (_, [c]) =>
          let sub := chainSteps registry D hints c.1 c.2 rs below
          match (draftWalk registry D [] next ctx
              (.left r (DraftPlan.ofPlanH sub hints).1)).filter dataKept with
          | some q => q
          | none => .reduce r [sub]
      | _ => chainPlan (r :: rs) below

/-- **The chain at the top of a plan the search found at `ctx` settled**, whose supply is `next`:
the plan below the chain without any of its steps, walked once from `ctx` (`draftWalk`), where
that walk accepts it and its steps' data pass the search's tests (`dataKept`); else, a step of the
chain being needed, each step probed from the bottom (`chainProbed`): the found plan as it is,
where the probes leave no step out, and else the chain without those the probes leave out, walked
once from `ctx`, a step the walk fails for want of taken where it fails (`chainWalk`); else each
step tested on its own (`chainSteps`).  A plan it returns is one the search keeps where
the found plan is (`settleChain_kept`, in `Metatheory/Search/CertifyData.lean`). -/
@[expose] def settleChain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (p : FoundPlan Sig) : Plan Sig :=
  -- a search that does not settle (`CriteriaData.settle`) keeps every step of the chain
  if !D.settle then p.toPlan else
  match p.steps with
  | [] => p.below
  | r :: rs =>
      -- the plan below the chain, each leaf with the closer that closed it in the found plan
      let below := p.belowDraft
      match (draftWalk registry D [] next ctx
          (chainDraft ((r :: rs).map ((·, true))) below)).filter dataKept with
      | some q => q
      | none =>
          let steps := chainProbed registry D next ctx p.chain below
          if !steps.any (·.2) then p.toPlan else
          match chainWalk registry D below [] [] next ctx steps with
          | .ok q =>
              if dataKept q then q else chainSteps registry D (p.hints.getD []) next ctx (r :: rs) p.below
          | .error _ => chainSteps registry D (p.hints.getD []) next ctx (r :: rs) p.below

/-- `settleChain` on each found plan, at its case. -/
@[expose] def settleChains (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) :
    List (Supply × Ctx Sig) → List (FoundPlan Sig) → List (Plan Sig)
  | c :: cs, p :: ps => settleChain registry D c.1 c.2 p :: settleChains registry D cs ps
  | [], ps => ps.map FoundPlan.toPlan
  | _ :: _, [] => []

/-- **The plan the search found at a step**, the move `r` at `ctx`, whose supply is `next`, with
its cases `cs` and the plans of its cases: a one-case step joins the chain at the top of its case's
plan, with its case, to be settled by the step above it, or at the root; at a step with another
number of cases, the chain at the top of each case is settled at its case (`settleChains`), and
the step stands below the chain above it.  A plan the search closed at once has the closers of its
leaves read at its case first (`FoundPlan.withHints`), and the step's plan keeps those of its
cases, in order: settling keeps every leaf. -/
@[expose] def foundStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (r : Reduction Sig) :
    List (Supply × Ctx Sig) → List (FoundPlan Sig) → FoundPlan Sig
  | [c], [sub] =>
      let sub := sub.withHints registry D c
      { sub with chain := (r, c) :: sub.chain }
  | cs, subs =>
      let subs := List.zipWith (FoundPlan.withHints registry D) cs subs
      { chain := [], below := .reduce r (settleChains registry D cs subs),
        hints := some (subs.flatMap (·.hints.getD [])) }

/-- The number of open leaves that one subtree below an attacker move by the rules or a chain may
leave before the search explores the subtree's later cases by the steps that cost no fuel only
(`goUntil`).  Such a subtree explores sessions that a source would have summarized.  A
search that fails in such a subtree fails with leaves in the hundreds as the fuel grows (on
LAK06's reader agreement, over xor, 146 leaves at fuel 10 and 322 at fuel 14, by the search
alone).  A search that succeeds leaves no open leaf, so the budget changes no plan. -/
@[expose] def rawLeafBound : Nat := 8

/-- The move works on an attacker fact no source abstracts, by the rules or by a chain
(`rawAttackerMoves`, `chainMoves`), at `ctx` whose supply is `next`: the origin of a logged `KU`
at a slot without a rule, where no source of the data `D` solves it (`sourceApplies`), is one. -/
def rawMove (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (next : Supply) : Reduction Sig → Bool
  | .solveAction s (.KU t) =>
      !hasRuleAt ctx s && !sourceApplies registry D next ctx s t
  | .solvePremise t l =>
      match ((nodesAt ctx t).head?).bind (·.premise? l) with
      | some (.KD _) | some (.Out _) => true
      | _ => false
  | .chainStep _ _ _ _ => true
  | _ => false

/-- **The fuel with which the search explores a case**, under the budget of open leaves `budget`
(`goUntil`): the fuel that the step left, or none once the budget is spent. -/
@[expose] def caseFuel (budget : Option Nat) (fuel : Nat) : Nat :=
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

/-- **The contradiction the search finds at a leaf** `ctx`, whose supply is `next`, with the plan
that closes it: its leaf test or a forbidden pattern of the criteria (`patternCloses`), which
close the leaf at once, and else the closing suffix: Tamarin's contradiction to injective fact
instances, then a construction node marked irreducible whose one case the leaf test closes
(`closingSuffix`).  Tamarin's `contradictions`
(`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:93`), which its step asks first
(`isFinished`, `lib/theory/src/Theory/Constraint/Solver/ProofMethod.hs:508`).  The leaf test
and the patterns read the view of the leaf `v`. -/
@[expose] def contradiction? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (v : LeafView Sig := LeafView.of ctx) :
    Option (Plan Sig) :=
  -- the leaf closer reads the expansion, which it computes, and the nodes; a pattern is given
  -- the context, with its nodes
  if leafCloses registry ctx v || patternCloses D ctx v then some (.close .contra)
  else closingSuffix registry D next ctx

/-- **The search's step at a leaf**, as its model takes it: it closes the leaf at once, where it
finds a contradiction (`contradiction?`); or it takes the move it picks among those of
`acceptedMoves` (`pickedMove?`); or it has none.  The search asks the same at every state it
reaches (`Step.lean`: `decideStep`, `decideStep_toStep`), and its model reads it
(`SearchReachable`, `searchStep_eq_move`). -/
@[expose] def searchStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) : SearchStep Sig :=
  match contradiction? registry D next ctx with
  | some plan => .closes plan
  | none =>
      match pickedMove? registry D ctx memo next with
      | none => .stuck
      | some (r, cases) => .move r cases

/-- **What a step's cases give it**: the plan of the move `r` at `ctx`, whose supply is `next`,
with its cases `cases` and their plans, as the search hands it up (`foundStep`: the step joins
the chain at the top of its case's plan where it has one case, and else settles the chain at the
top of each case's plan, at the case, `settleChain`); or the open leaves of the cases that fail,
each with the step on its path (`combineBranches`); or none, where a case was not explored.

The search asks its leaf test and the forbidden patterns of the criteria before every move it
takes (`decideStep` before a step's move, `Red.applyInside` before each move inside a step), so
no move stands at a context they close, and the step asks them no more here.

The plan is computed when it is asked for (a `Thunk`), and its cases' plans with it: a search
that fails anywhere fails at its root, with its leaves, and its plans are never asked for, so a
subtree that closes below a step whose other case fails costs no minimisation.  A search that
succeeds asks for its plan once, at its root (`synthPlanE`), and so minimises every chain of
one-case steps as the search found it, the chains of each case first, and settles the chain at
its root (`settleChain`). -/
@[expose] def stepResult (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (cases : List (Supply × Ctx Sig))
    (results : List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)))) :
    Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) :=
  match combineBranches next ctx r cases.length 0 results with
  | .error ls => .error ls
  | .ok subs =>
      if subs.length == cases.length then
        .ok (Thunk.mk fun _ => foundStep registry D r cases (subs.map (·.get)))
      else .error []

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
@[expose] def closingPlan? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Option (Plan Sig) :=
  if leafCloses registry ctx then some (.close .contra)
  else tryCloseSuffixMin registry D next ctx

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

/-- `outline` with an optional budget of stuck leaves, as `goUntil` has below an attacker
move by the rules or a chain: once it is spent, a later case is left stuck, unexplored, for the
step tactics to continue from by hand.  Returns what is left of the budget.  Every node, the
unexplored ones too, starts from its context's ceilings, as in `outline`. -/
@[expose] def outlineB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (outer : Option Nat)
    (fuel : Nat) (ctx : Ctx Sig) (memo : Memo Sig) : Outline Sig × Option Nat :=
    let spend := outer.map (· - 1)
    let next := Supply.ofCtx ctx
    match closingPlan? registry D.withoutPatterns next ctx with
    | some p => (.closed ctx p, outer)
    | none =>
      match pickedMove? registry D ctx memo next with
      | none => (.stuck { next, ctx, memo, fuelOut := false }, spend)
      | some (r, cases) =>
        match _h : fuelAfter (memo.freeStep ctx r) fuel with
        | none => (.stuck { next, ctx, memo, fuelOut := true }, spend)
        | some fuel' =>
        let memo' := Memo.step registry D ctx memo r next
        let record := memo'.recordsCases registry D next ctx r
        let budget := if outer.isNone && rawMove registry D ctx next r then some rawLeafBound
          else outer
        let (subs, left) := cases.foldl
          (fun (acc : List (Outline Sig) × Option Nat) c =>
          match acc.2 with
          | some 0 =>
              (acc.1 ++ [.stuck { next := Supply.ofCtx c.2, ctx := c.2,
                                  memo := memo'.atCaseIf record ctx c,
                                  fuelOut := false, unexplored := true }],
                some 0)
          | b =>
              let (o, b') := outlineB registry D b fuel' c.2 (memo'.atCaseIf record ctx c)
              (acc.1 ++ [o], b')) ([], budget)
        -- a budget this step opened is its cases' alone
        let left := if outer.isNone then none else left
        let plans := (Outline.allClosed subs).filter fun _ =>
          cases.all fun c => c.1 == Supply.ofCtx c.2
        match plans with
        | some ps =>
            (.closed ctx (dropStep registry D.withoutPatterns next ctx (.reduce r ps)), left)
        | none => (.step r subs, left)
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by
  simp only [Memo.atCaseIf_freeRun]
  exact Memo.step_lt (D := D) (next := next) _h _ _ _ _

/-- The plan search (`synthPlanE`), keeping the leaves it cannot close open instead of failing,
one move at a time: a leaf where no
move is accepted, or where the fuel runs out, is `stuck` (the path of an outline's leaf is the
outline itself, so it is not recorded), and a node whose cases all close is
one minimal plan (so when every leaf closes, the whole outline is `synthPlanE`'s plan, but for
the leaves `synthPlanE` closes by a forbidden pattern of the criteria: an outline closes a leaf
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
@[expose] def outline (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) :
    Nat → Ctx Sig → Memo Sig → Outline Sig
  | fuel, ctx, memo => (outlineB registry D none fuel ctx memo).1

end Tamalean.Engine.Refutation.Search
