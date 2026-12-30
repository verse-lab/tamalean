module

public import Tamalean.Engine.Search.LeafIndex

/-!
# The search's step, shaped like Tamarin's

A Tamarin step solves one goal (`rankProofMethods` and `execProofMethod`,
`lib/theory/src/Theory/Constraint/Solver/ProofMethod.hs:283-545`): it checks the system for a
contradiction (`isFinished`, `:508`), ranks the open goals (`rankGoals`, `:483`), solves the first
one that applies, runs the simplifier on every case (`runReduction (solve g <* simplifySystem)`,
`:306`, `simplifySystem` in `Constraint/Solver/Simplify.hs:57`), and cleans each case up
(`cleanup`, `:311`).  The proof search goes depth first through the cases (`proveSystemDFS`,
`lib/theory/src/Theory/Proof.hs:1065`).

The search here has that shape, with today's moves as its callees:

* **`contradiction?`**: the leaf test, the forbidden patterns of the criteria and the closing
  suffix (`Search.contradiction?`, in `Driver.lean`);
* **the open goals, ranked**: the goal tiers with the heuristic (`goalGroups`), of which the step
  takes the first goal move whose cases the checker gives (`GoalMove.taken`);
* **`simplify`**: the moves of the simplification tiers (`simplificationMove?`) while they cost
  no fuel, a substitution followed by the rest of its round, the definitions after it in the
  substitution tier's order, each where the tier takes it (`substRound`), as Tamarin's simplifier
  applies its whole substitution in each of its rounds, the round taken as one move, its
  bookkeeping updated once (`roundFirst`, `roundGo`); and where the tiers have no move and the
  step's move costs fuel, the unification of the equations the step's cases add (`unifyMove?`),
  as Tamarin unifies them when it inserts them (`solveTermEqs`).  Before each of these moves the
  step asks the cheap part of the contradiction test, the leaf test and the forbidden patterns
  (`closesInside`, `Red.applyInside`), and ends the case there, closed, where it closes; the whole
  test, with the closing suffix, is asked where the moves end, at the next step's start, as
  Tamarin asks it (`isFinished`);
* **`cleanup`**: nothing yet.

A callee returns the checker reductions it took as a tree (`Steps`), with the search's state at
every case it leaves open.  A tree with no open case is a plan of today's reductions, so the
kernel's plan and the checker do not change.  The callees compose in the reduction monad `Red`,
whose one primitive takes a move with its cases (`Red.apply`), as Tamarin's `Reduction` does.

**The state is parametric** (`StateSpec`): the search carries its context, its supply and its
path's bookkeeping (`SearchState`), and the fields a specification adds: their value at the root,
their update after each case of a move, and an invariant that ties them to the rest of the state,
kept by the root and by every update.  The callees read the fields through one interface, a view
of the leaf (`LeafView`: the classes of its slots, its nodes and the terms it logs `KU` of by
slot), which the specification gives at each state (`StateSpec.view`), with its law: under the
invariant, it is the context's own view (`LeafView.of`, `StateSpec.view_eq`); and the chains of
the lineages a collision takes (`StateSpec.lineage`), with the law that they are the computed ones
(`lineageFirst`, `StateSpec.lineage_eq`).  Every callee is today's function, given that view and
those chains: the contradiction test, the move of the simplification tiers and the leaf test
before each move inside a step (`StateSpec.contradiction?`, `StateSpec.simplification?`,
`StateSpec.closesInside`), and through them the collision moves, the leaf closer's tests of slot
classes and the forbidden patterns.  So there is one search, and one set of readers: the checker
and the completeness proofs read them at the context's view and the computed chains, and a
specification that carries more gives them a faster view of the same leaf, and the same chains
from a table.  Today's search is the specification with no fields (`StateSpec.none`), whose view
is the context's.  The search `certify` runs carries an index of the leaf (`StateSpec.indexed`,
`LeafIndex.lean`), whose view looks up what the context's finds by a pass, and a table of the
lineage chains of the facts it met (`LineageTable.lean`), which the collisions through a lineage
look up instead of chasing; it answers what today's search answers (`goUntil_indexed`, in
`Metatheory/Search/Driver.lean`), because the index's view is the context's (`LeafIndex.view_build`) and
a correct table's chains are the computed ones (`LineageTable.first_eq`).

**The driver** (`goUntil`, `goUntilTree`, `goUntilTreeCases`) takes steps depth first: at a state
it asks the step, and where the step takes a move it charges the move's fuel (`Memo.freeStep`,
`fuelAfter`) and walks the step's tree, case by case, under the budget of open leaves below an
attacker move by the rules (`rawLeafBound`), recording each move on the paths of the leaves it
fails with, and settling the plan as it hands it up (`stepResult`).  It stops at the first leaf
with no move that its stop `take` takes.  No move inside a step is charged, so a step whose move
costs fuel costs one unit, Tamarin's proof depth (`Memo.freeStep`, `runFloor`).  The step leaves
each case open with the next step's decision there (`settle`: the contradiction test, then the
move of the simplification tiers it asked already, else the ranked goals, `decideOpen`), and the
driver hands it to the next step, so that nothing is computed twice.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tree of a step -/

/-- **The checker reductions a callee took, as a tree, with the search's state at every case it
leaves open** (`σ`): Tamarin's `DisjT`, written out with the reductions that justify its
branches.  A case goes on with its state (`open`); a case the search closes has the plan that
closes it (`closed`); a reduction taken at the context `ctx`, whose supply is `next`, has the
cases the checker gives (`cases`, each with its supply), and below each the tree of what the
search did there (`subs`, one for each case, in their order).  A case the checker prunes is no
case at all: it vanishes inside the reduction, as a Tamarin branch that meets a contradiction
does.  A tree with no open case is a plan of today's reductions. -/
inductive Steps (Sig : GProtocolSignature) (σ : Type) where
  /-- The case goes on, with this state. -/
  | «open» (s : σ)
  /-- The search closes the case, by this plan. -/
  | closed (p : Plan Sig)
  /-- The reduction `r` at `ctx`, whose supply is `next`, with its cases and a tree for each. -/
  | reduce (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) (cases : List (Supply × Ctx Sig))
      (subs : List (Steps Sig σ))

mutual
/-- **The tree with a callee grafted at every open case.** -/
@[expose] def Steps.bind {σ τ : Type} : Steps Sig σ → (σ → Steps Sig τ) → Steps Sig τ
  | .open s, f => f s
  | .closed p, _ => .closed p
  | .reduce next ctx r cases subs, f => .reduce next ctx r cases (Steps.bindList subs f)
/-- `Steps.bind` on each tree of the list. -/
@[expose] def Steps.bindList {σ τ : Type} : List (Steps Sig σ) → (σ → Steps Sig τ) →
    List (Steps Sig τ)
  | [], _ => []
  | t :: ts, f => t.bind f :: Steps.bindList ts f
end

/-- `Steps.bindList` is `Steps.bind` on each tree. -/
theorem Steps.bindList_eq {σ τ : Type} (f : σ → Steps Sig τ) :
    ∀ ts : List (Steps Sig σ), Steps.bindList ts f = ts.map (·.bind f)
  | [] => rfl
  | t :: ts => by rw [Steps.bindList, Steps.bindList_eq f ts]; rfl

/-- **Every open case of the tree has the property `P`**; its closed cases and reductions say
nothing. -/
inductive Steps.AllOpen {σ : Type} (P : σ → Prop) : Steps Sig σ → Prop
  | «open» {s : σ} : P s → AllOpen P (.open s)
  | closed {p : Plan Sig} : AllOpen P (.closed p)
  | reduce {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
      {subs : List (Steps Sig σ)} :
      (∀ t ∈ subs, AllOpen P t) → AllOpen P (.reduce next ctx r cases subs)

/-- **The property of the open cases is weakened** to one each case with it has. -/
theorem Steps.AllOpen.mono {σ : Type} {P Q : σ → Prop} {t : Steps Sig σ} (ht : t.AllOpen P)
    (h : ∀ s, P s → Q s) : t.AllOpen Q := by
  induction ht with
  | «open» hs => exact .open (h _ hs)
  | closed => exact .closed
  | reduce _ ih => exact .reduce ih

/-- An open case has the property. -/
theorem Steps.AllOpen.open_inv {σ : Type} {P : σ → Prop} {s : σ}
    (h : (Steps.open s : Steps Sig σ).AllOpen P) : P s := by
  cases h
  assumption

/-- The trees below a reduction have the property. -/
theorem Steps.AllOpen.subs {σ : Type} {P : σ → Prop} {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {subs : List (Steps Sig σ)}
    (h : (Steps.reduce next ctx r cases subs).AllOpen P) : ∀ t ∈ subs, t.AllOpen P := by
  cases h
  assumption

/-- **A tree with a callee grafted at its open cases** has the property where every graft has it
at the cases it grafts at. -/
theorem Steps.AllOpen.bind {σ τ : Type} {P : σ → Prop} {Q : τ → Prop} {t : Steps Sig σ}
    {f : σ → Steps Sig τ} (ht : t.AllOpen P) (hf : ∀ s, P s → (f s).AllOpen Q) :
    (t.bind f).AllOpen Q := by
  induction ht with
  | «open» h => exact hf _ h
  | closed => exact .closed
  | reduce _ ih =>
      rw [Steps.bind, Steps.bindList_eq]
      exact .reduce fun t' ht' => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        exact ih t ht

/-! ## The state -/

/-- **The search's state at a context**: the context, its supply, the path's bookkeeping, and the
fields of a specification (`StateSpec`), of type `T`. -/
structure SearchState (Sig : GProtocolSignature) (T : Type) where
  next : Supply
  ctx : Ctx Sig
  memo : Memo Sig
  extra : T

/-- **The leaf at the state**, with no flag set and no path. -/
@[expose] def SearchState.leaf {T : Type} (S : SearchState Sig T) : OpenLeaf Sig :=
  { next := S.next, ctx := S.ctx, memo := S.memo, fuelOut := false }

/-- **The leaf test a step asks before each move inside it**: the leaf closer and the forbidden
patterns of the criteria (`leafCloses`, `patternCloses`), the cheap part of the contradiction test
(`Search.contradiction?`), without the closing suffix.  Both read the view of the leaf `v`, by
default the context's. -/
@[expose, nospecialize] def closesInside (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) {T : Type} (S : SearchState Sig T)
    (v : LeafView Sig := LeafView.of S.ctx) : Bool :=
  leafCloses registry S.ctx v || patternCloses D S.ctx v

/-- **What the search carries beyond the context, and the view of the leaf it gives its
callees**, with the registry and the criteria's data `D`:
* the fields' type `T`, their value at the root (`root`) and at each case of a move (`update`, from
  the state where the move is taken, the move, the path's bookkeeping after it and the case);
* the invariant that ties them to the context and the path (`Inv`), which the root has and which
  every update keeps, for a move the search may take (`acceptedMoves`, or a substitution of a
  round, `RoundMove`) and any of its cases;
* the view of the leaf at a state (`view`), which every callee that reads the leaf's slots reads,
  with its law: under the invariant, it is the context's own view (`view_eq`).  Its default is the
  context's, whose law is `rfl`;
* the chains of the lineages a collision takes at a state (`lineage`), with its law: under the
  invariant, they are the computed ones (`lineage_eq`).  Its default is the computation
  (`lineageFirst`), whose law is `rfl`;
* the open goals in the heuristic's order (`rankedGoals`), with the lemma that, under the
  invariant, they are today's; its default is today's function.
So a faster view is its fields, their value at the root, their update, the proof that they keep
the invariant, and the view they give, with its law; the callees, the driver and its proofs stay
as they are. -/
structure StateSpec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) where
  /-- The fields' type. -/
  T : Type
  /-- Their value at the root, the context `ctx` with its supply `next` and the bookkeeping
  `memo`. -/
  root : Supply → Ctx Sig → Memo Sig → T
  /-- Their value at the case `c` of the move `r` taken at the state, where the path's bookkeeping
  is `memo` (`Memo.step`, with the case's own equations: `Memo.atCase`). -/
  update : SearchState Sig T → Reduction Sig → Memo Sig → Supply × Ctx Sig → T
  /-- What ties them to the context and the path. -/
  Inv : SearchState Sig T → Prop
  /-- The root has the invariant. -/
  inv_root : ∀ next ctx memo, Inv ⟨next, ctx, memo, root next ctx memo⟩
  /-- Each case of a move the search may take keeps it: of a move `acceptedMoves` offers, or of
  a substitution of a round (`RoundMove`). -/
  inv_update : ∀ (S : SearchState Sig T) (r : Reduction Sig) (cases : List (Supply × Ctx Sig))
    (c : Supply × Ctx Sig), Inv S →
    ((r, cases) ∈ acceptedMoves registry D S.ctx S.memo S.next ∨
      RoundMove registry S.next S.ctx (r, cases)) → c ∈ cases →
    Inv ⟨c.1, c.2,
      Memo.atCase registry D S.next S.ctx (Memo.step registry D S.ctx S.memo r S.next) r c,
      update S r
        (Memo.atCase registry D S.next S.ctx (Memo.step registry D S.ctx S.memo r S.next) r c) c⟩
  /-- The view of the leaf at the state, which the callees read (`LeafView`). -/
  view : SearchState Sig T → LeafView Sig := fun S => LeafView.of S.ctx
  /-- It is the context's own. -/
  view_eq : ∀ S, Inv S → view S = LeafView.of S.ctx := by intros; rfl
  /-- The chain of a fact a collision through a lineage takes, at the state (`LineageFirst`). -/
  lineage : SearchState Sig T → LineageFirst Sig := fun _ => lineageFirst registry
  /-- It is the computed one. -/
  lineage_eq : ∀ S, Inv S → lineage S = lineageFirst registry := by intros; rfl
  /-- The open goals at the state, as goal moves, in the heuristic's order, group by group. -/
  rankedGoals : SearchState Sig T → List (Thunk (List (GoalMove Sig))) :=
    fun S => goalGroups registry D S.ctx S.memo S.next
  /-- They are today's. -/
  rankedGoals_eq : ∀ S, Inv S →
    rankedGoals S = goalGroups registry D S.ctx S.memo S.next := by intros; rfl

/-- **The contradiction test at the state**, given its view of the leaf. -/
@[expose] def StateSpec.contradiction? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (X : StateSpec registry D) (S : SearchState Sig X.T) :
    Option (Plan Sig) :=
  Search.contradiction? registry D S.next S.ctx (X.view S)

/-- **The move of the simplification tiers at the state**, given its view of the leaf and its
lineage chains, with the definitions a round of substitutions takes after it
(`simplificationRound?`). -/
@[expose] def StateSpec.simplification? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (X : StateSpec registry D) (S : SearchState Sig X.T) :
    Option ((Reduction Sig × List (Supply × Ctx Sig)) × List (TermMetaId × Sig.GTermPattern)) :=
  simplificationRound? registry D S.ctx S.memo S.next (X.view S) (X.lineage S)

/-- **The leaf test a step asks before each move inside it** (`Red.applyInside`), given the
state's view of the leaf. -/
@[expose] def StateSpec.closesInside {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (X : StateSpec registry D) (S : SearchState Sig X.T) : Bool :=
  Search.closesInside registry D S (X.view S)

/-- **Under the invariant, the contradiction test is today's**: the view is the context's. -/
theorem StateSpec.contradiction?_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (X : StateSpec registry D) (S : SearchState Sig X.T) (h : X.Inv S) :
    X.contradiction? S = Search.contradiction? registry D S.next S.ctx := by
  rw [StateSpec.contradiction?, X.view_eq S h]

/-- **Under the invariant, the move of the simplification tiers is today's**, with the
definitions after its move. -/
theorem StateSpec.simplification?_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (X : StateSpec registry D) (S : SearchState Sig X.T) (h : X.Inv S) :
    X.simplification? S = simplificationRound? registry D S.ctx S.memo S.next := by
  rw [StateSpec.simplification?, X.view_eq S h, X.lineage_eq S h]

/-- **Under the invariant, the leaf test before a move is today's.** -/
theorem StateSpec.closesInside_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (X : StateSpec registry D) (S : SearchState Sig X.T) (h : X.Inv S) :
    X.closesInside S = Search.closesInside registry D S := by
  rw [StateSpec.closesInside, X.view_eq S h]

/-- **Today's search carries nothing beyond the context**: the specification with no fields, whose
view of the leaf is the context's. -/
@[expose] def StateSpec.none (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) :
    StateSpec registry D where
  T := Unit
  root _ _ _ := ()
  update _ _ _ _ := ()
  Inv _ := True
  inv_root _ _ _ := trivial
  inv_update _ _ _ _ _ _ _ := trivial

/-- **The search with the leaf's index** (`LeafIndex`) **and the lineage table**
(`LineageTable`).  The index: the classes of the context's slots, its nodes by slot and the terms
it logs `KU` of by slot, carried from state to state, the new constraints of a case inserted where
it extends its move's context (`LeafIndex.after`); its invariant: the field is the index of the
context (`LeafIndex.build`), which every update keeps (`LeafIndex.after_build`), whatever the
move.  The table: the lineage chains of each fact shape met, computed where first read, with the
keys of the model's rule premises from the root and those of the facts each case adds
(`LineageTable.addCase`); its invariant: every entry is the chains of its key
(`LineageTable.Correct`).  Its view of the leaf is the index's (`LeafIndex.view`), which is then
the context's (`LeafIndex.view_build`); its lineage chains are the table's (`LineageTable.first`),
which are then the computed ones (`LineageTable.first_eq`). -/
@[expose] def StateSpec.indexed (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) :
    StateSpec registry D where
  T := LeafIndex Sig × LineageTable Sig
  root next ctx _ := (LeafIndex.build ctx, lineageTable registry D.eagerSubstitution next ctx)
  update S r _ c :=
    (S.extra.1.after S.ctx r c.2, S.extra.2.addCase registry D.eagerSubstitution S.ctx r c)
  Inv S := S.extra.1 = LeafIndex.build S.ctx ∧ S.extra.2.Correct registry
  inv_root next ctx _ := ⟨rfl, lineageTable_correct registry D.eagerSubstitution next ctx⟩
  inv_update S r _ c h _ _ := by
    refine ⟨?_, LineageTable.addCase_correct h.2 _ _ _ _⟩
    show S.extra.1.after S.ctx r c.2 = LeafIndex.build c.2
    rw [h.1]
    exact LeafIndex.after_build _ _ _
  view S := S.extra.1.view
  view_eq S h := by
    show S.extra.1.view = _
    rw [h.1, LeafIndex.view_build]
  lineage S := S.extra.2.first registry
  lineage_eq S h := LineageTable.first_eq h.2

/-- **Every update keeps the invariant of the index and the table**, whatever the move and the
bookkeeping. -/
theorem StateSpec.indexed_inv {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (S : SearchState Sig (StateSpec.indexed registry D).T)
    (r : Reduction Sig) (memo : Memo Sig) (c : Supply × Ctx Sig) (memo' : Memo Sig)
    (h : (StateSpec.indexed registry D).Inv S) :
    (StateSpec.indexed registry D).Inv
      ⟨c.1, c.2, memo', (StateSpec.indexed registry D).update S r memo c⟩ := by
  refine ⟨?_, LineageTable.addCase_correct h.2 _ _ _ _⟩
  show S.extra.1.after S.ctx r c.2 = LeafIndex.build c.2
  rw [h.1]
  exact LeafIndex.after_build _ _ _

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : CriteriaData Sig}

/-- **The state at the root**: the context `ctx` with its supply `next` and the bookkeeping
`memo`, the fields at their root value. -/
@[expose] def StateSpec.start (X : StateSpec registry D) (next : Supply) (ctx : Ctx Sig)
    (memo : Memo Sig) : SearchState Sig X.T :=
  ⟨next, ctx, memo, X.root next ctx memo⟩

/-- **The state at the case `c` of the move `r`** taken at `S`, where the move leaves the path's
bookkeeping `memo` (`Memo.step`, which the move computes once for all its cases): the case's
bookkeeping has the equations the case added among the source cases' (`Memo.atCase`). -/
@[expose] def StateSpec.after (X : StateSpec registry D) (S : SearchState Sig X.T)
    (r : Reduction Sig) (memo : Memo Sig) (c : Supply × Ctx Sig) : SearchState Sig X.T :=
  let memo := Memo.atCase registry D S.next S.ctx memo r c
  ⟨c.1, c.2, memo, X.update S r memo c⟩

/-! ## The reduction monad -/

/-- **The search's reduction monad**, Tamarin's `Reduction`: a state in, a tree of checker
reductions out, with a value and the state at each case the tree leaves open. -/
@[expose] def Red (Sig : GProtocolSignature) (T : Type) (α : Type) : Type :=
  SearchState Sig T → Steps Sig (α × SearchState Sig T)

instance {T : Type} : Monad (Red Sig T) where
  pure a := fun S => .open (a, S)
  bind m f := fun S => (m S).bind fun p => f p.1 p.2

/-- **The one primitive: the move `m` taken at the state's context**, with its cases as the checker
gave them to the search (`m.2`, which the checker computed for the step's decision: today's
`prunedCasesR`, or `prunedCases` for the moves that do not read the criteria): one case of the
tree for each, open, with the state at the case (`StateSpec.after`), the path's bookkeeping
updated once (`Memo.step`), and whether the cases record their equations decided once
(`Memo.recordsCases`).  A case the checker closes is not among them. -/
@[expose] def Red.apply (X : StateSpec registry D) (m : Reduction Sig × List (Supply × Ctx Sig)) :
    Red Sig X.T Unit := fun S =>
  let memo := Memo.step registry D S.ctx S.memo m.1 S.next
  let record := memo.recordsCases registry D S.next S.ctx m.1
  .reduce S.next S.ctx m.1 m.2 (m.2.map fun c =>
    let memo := memo.atCaseIf record S.ctx c
    .open ((), ⟨c.1, c.2, memo, X.update S m.1 memo c⟩))

/-- **A callee that reads the state of the case it starts at** (`k S`, at the state `S`): what a
callee after a move needs of the case it is grafted at. -/
@[expose] def Red.atCase {T α : Type} (k : SearchState Sig T → Red Sig T α) : Red Sig T α :=
  fun S => k S S

/-- **A move inside a step, then `k`**: closed where the leaf test closes the state
(`StateSpec.closesInside`), by the leaf closer's plan, which is what the contradiction test gives
there; else the move `m`, then `k` at each of its cases. -/
@[expose] def Red.applyInside {α : Type} (X : StateSpec registry D)
    (m : Reduction Sig × List (Supply × Ctx Sig)) (k : Red Sig X.T α) : Red Sig X.T α := fun S =>
  if X.closesInside S then .closed (.close .contra)
  else (Red.apply X m *> k) S

/-- **A substitution of a round, then `k`**: `Red.applyInside` with today's leaf test
(`closesInside`), which a round as one move asks at the contexts it passes through, where it
keeps no state (`roundGo`). -/
@[expose] def Red.applyInRound {α : Type} (X : StateSpec registry D)
    (m : Reduction Sig × List (Supply × Ctx Sig)) (k : Red Sig X.T α) : Red Sig X.T α := fun S =>
  if closesInside registry D S then .closed (.close .contra)
  else (Red.apply X m *> k) S

/-! ## The step -/

/-- **What a step finds at a state**, in the order it asks its callees: a contradiction, with the
plan that closes the state (`closes`); else the move of the simplification tiers
(`simplification`); else the first goal move in the heuristic's order whose cases the checker
gives (`goal`); else nothing (`stuck`).  A move of the simplification tiers whose data fail the
search's tests is no move: the step is stuck there.  With a substitution, the definitions a round
takes after it (`rest`, `substRound`). -/
inductive Decision (Sig : GProtocolSignature) where
  | closes (p : Plan Sig)
  | stuck
  | simplification (r : Reduction Sig) (cases : List (Supply × Ctx Sig))
      (rest : List (TermMetaId × Sig.GTermPattern))
  | goal (r : Reduction Sig) (cases : List (Supply × Ctx Sig))

/-- The decision as the search's model reads it (`searchStep`): a move of either kind is a move. -/
@[expose] def Decision.toStep : Decision Sig → SearchStep Sig
  | .closes p => .closes p
  | .stuck => .stuck
  | .simplification r cases _ | .goal r cases => .move r cases

/-- **What the step finds at the state `S` where the contradiction test does not close it**, and
where the move of the simplification tiers there is `simp?`, with the definitions a round takes
after it: that move, where it has one; else the open goals in the heuristic's order
(`StateSpec.rankedGoals`), of which it takes the first whose cases the checker gives with progress
and whose data pass the search's tests (`GoalMove.taken`), computing the cases of no other.  The
simplification asks the simplification tiers before it leaves a state, so the step there passes
their answer on. -/
@[expose] def decideOpen (X : StateSpec registry D) (S : SearchState Sig X.T)
    (simp? : Option ((Reduction Sig × List (Supply × Ctx Sig)) ×
      List (TermMetaId × Sig.GTermPattern))) : Decision Sig :=
  match simp? with
  | some (m, rest) => if m.1.dataChecked then .simplification m.1 m.2 rest else .stuck
  | none =>
    match (X.rankedGoals S).findSome? fun t => t.get.findSome? GoalMove.taken with
    | some m => .goal m.1 m.2
    | none => .stuck

/-- **What the step finds at the state `S`**: Tamarin's `isFinished` and `rankProofMethods`
(`ProofMethod.hs:508-545`).  The contradiction test first (`StateSpec.contradiction?`), then the
move of the simplification tiers (`StateSpec.simplification?`), then the open goals in the
heuristic's order (`decideOpen`).  Under the invariant, the model's step (`searchStep`,
`decideStep_toStep`). -/
@[expose] def decideStep (X : StateSpec registry D) (S : SearchState Sig X.T) : Decision Sig :=
  match X.contradiction? S with
  | some p => .closes p
  | none => decideOpen X S (X.simplification? S)

/-- **What a step leaves of a case**: Tamarin renames the case and drops its substitution
(`cleanup`, `ProofMethod.hs:311`); here names come from the supply and definitions stay, so it
leaves the state as it is. -/
@[expose] def cleanup {T : Type} (S : SearchState Sig T) : SearchState Sig T := S

/-- **Where the simplification leaves a state**, Tamarin's `isFinished` at the next step's start
(`ProofMethod.hs:508`): closed where the contradiction test closes it, and else open with the next
step's decision there (`decideOpen`, with the move of the simplification tiers `simp?` the
simplification asked already). -/
@[expose] def settleWith (X : StateSpec registry D) (S : SearchState Sig X.T)
    (simp? : Option ((Reduction Sig × List (Supply × Ctx Sig)) ×
      List (TermMetaId × Sig.GTermPattern))) :
    Steps Sig (Decision Sig × SearchState Sig X.T) :=
  match X.contradiction? S with
  | some p => .closed p
  | none => .open (decideOpen X S simp?, cleanup S)

/-- **Where the simplification leaves a state at its bound**: `settleWith`, the simplification
tiers asked there. -/
@[expose] def settle (X : StateSpec registry D) (S : SearchState Sig X.T) :
    Steps Sig (Decision Sig × SearchState Sig X.T) :=
  settleWith X S (X.simplification? S)

/-- **The metavariables of the definitions `ds` that a round may find pending**: those the context
`ctx₀` mentions outside their defining equation (`definesIn`), as the substitution tier asks of
each (`substitutionFor?`), read in one pass.  A substitution brings into a constraint the
metavariables of its right side only, so a round that adds those of each right side it
substitutes (`substRound`) passes over only definitions the tier would not take. -/
@[expose] def roundLive (ctx₀ : Ctx Sig) (ds : List (TermMetaId × Sig.GTermPattern)) :
    List TermMetaId :=
  match ds with
  | [] => []
  | _ => ctx₀.foldl (fun acc c => c.termMetas.foldl (fun acc m =>
      if acc.contains m then acc else
      match ds.find? (·.1 == m) with
      | some (x, t) => if definesIn x t c then acc else m :: acc
      | none => acc) acc) []

/-- The metavariables a substitution brings into the context: its right side's. -/
@[expose] def substMetas : Reduction Sig → List TermMetaId
  | .substitute _ t _ => t.metas
  | _ => []

/-! ### The step's own equations

Tamarin unifies the equations a goal's case inserts when it inserts them (`solveTermEqs`,
`Constraint/Solver/Reduction.hs:732`, called by `insertEdges`, `:282`, and by `conjoinSystem`,
`:683`, for a source's case): a case's own equations are split inside the step that adds them,
not left to the ranking of a later step.  The step does so with the moves the search has for an
equation: the identification of its nonces and the binary splits (`splitGoals`), the splits by the
variants of a symbol and the irreducible equations (`variantEquationMoves`, a split by variants
only after a source's case, as Tamarin's `splitEqs` goal is a rule instance's), and the splits of
two atoms of an equation in a group (`groupAtomMoves`), each on an equation the step's move or one
of these moves added (`Memo.caseTarget` over the step's own equations), in the heuristic's
order. -/

/-- **The unification of the step's own equations** `eqs` at `S`, if one is taken there: the first
move on one of them in the heuristic's order whose cases the checker gives with progress and whose
data pass the search's tests (`GoalMove.taken`), the splits by variants only where the step's move
used a source (`fromSource`). -/
@[expose] def unifyMove? (X : StateSpec registry D) (S : SearchState Sig X.T)
    (eqs : List (Constraint Sig)) (fromSource : Bool) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  if eqs.isEmpty then none else
  let m0 : Memo Sig := { caseEqs := eqs }
  let T := registry.theory
  let target := fun (r : Reduction Sig) => match r with
    | .variants .. | .defVariants .. | .sortVariants .. | .nameTerm .. =>
        fromSource && m0.caseTarget T r
    | _ => m0.caseTarget T r
  let splits := (splitGoals registry D S.next S.ctx).filter (target ·.move)
  let later := ((variantEquationMoves registry S.ctx S.memo ++
    groupAtomMoves registry S.ctx S.memo).filter target).map (acceptedGoal registry D S.next S.ctx)
  let gs := splits ++ later
  if gs.isEmpty then none else
  (orderGoalMoves registry D S.ctx S.memo S.next gs).findSome? GoalMove.taken

/-- **The step's own equations after a substitution**: rewritten by it, as the path's source-case
equations are (`Memo.caseEqs`); after any other move, as they were. -/
@[expose] def substEqs (T : GTheory Sig) (r : Reduction Sig) (eqs : List (Constraint Sig)) :
    List (Constraint Sig) :=
  match r with
  | .substitute x t _ => eqs.map (Constraint.substituteNormal T x t)
  | _ => eqs

/-- **The step's own equations at the case `c` of the move `r` taken at `ctx`**: a substitution
rewrites them (`substEqs`); a unification move (`unify`), or a move on one of them
(`Memo.caseTarget`), adds the equations and sort conditions its case adds (`addedEqs`). -/
@[expose] def stepEqsAfter (T : GTheory Sig) (ctx : Ctx Sig) (r : Reduction Sig) (unify : Bool)
    (eqs : List (Constraint Sig)) (c : Ctx Sig) : List (Constraint Sig) :=
  match r with
  | .substitute .. => substEqs T r eqs
  | _ => if unify || ({ caseEqs := eqs } : Memo Sig).caseTarget T r then addedEqs ctx c ++ eqs
      else eqs

/-- **The rest of a round of substitutions, then `k`**: the definitions `ds` the substitution tier
read at the round's first context `ctx₀`, after the one it took there, each in turn
(`roundMove?`): substituted where the tier takes it at the context the earlier ones leave and it
costs no fuel (`Memo.freeStep`), passed over where the tier would not take it, at once where its
metavariable is not among those the round may find pending (`live`, `roundLive`); the round ends
at the first that it cannot read where `ctx₀` has it, or whose substitution costs fuel.  Tamarin's
simplifier applies its whole substitution before it looks at the system again (`substSystem`,
`Reduction.hs:569`, in `simplifySystem`, `Simplify.hs:83`); the round takes it one definition at a
time, and asks the leaf test before each substitution (`Red.applyInRound`), so that a case the
substitutions so far close ends there, closed, instead of taking the rest of the round; `k` goes on
at each case the round leaves, with the step's own equations `eqs` rewritten by the round's
substitutions (`substEqs`). -/
@[expose] def substRound {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α) (live : List TermMetaId)
    (eqs : List (Constraint Sig)) :
    List (TermMetaId × Sig.GTermPattern) → Red Sig X.T α
  | [] => k eqs
  | (x, t) :: ds => fun S =>
      if !live.contains x then substRound X ctx₀ k live eqs ds S else
      match roundMove? registry ctx₀ S.next S.ctx x t with
      | .stop => k eqs S
      | .skip => substRound X ctx₀ k live eqs ds S
      | .move m =>
          if S.memo.freeStep S.ctx m.1 then
            Red.applyInRound X m (substRound X ctx₀ k (live ++ substMetas m.1)
              (substEqs registry.theory m.1 eqs) ds) S
          else k eqs S

/-! ### A round as one move

Tamarin applies its whole substitution in one pass, and looks at the system again after it
(`substSystem`, `Reduction.hs:569`).  The search takes a round as one move (`roundGo`): it goes
through the round's definitions as `substRound` does, each substituted where the tier takes it at
the context the earlier ones leave, with its case as the checker gives it, and asks nothing else
between them; it updates the path's bookkeeping once, where the round ends (`roundState`), and the
next decision is taken there.  The test that a substitution costs no fuel reads the path's
counts, which a round's substitutions raise by one each, and the context's ceiling of
metavariable names without building their list (`belowTermCeil`).  The round's tree is
`substRound`'s (`roundGo_eq`): one checker reduction for each substitution, so the plan keeps one
`substitute` for each definition it needs, and the search's model takes the round's
substitutions one after another, as before. -/

/-- **`n` is below the context's ceiling of metavariable names** (`ctxTermCeil`), read without
building the list of their values: some constraint has a metavariable at `n` or above
(`belowTermCeil_eq`). -/
@[expose] def belowTermCeil (n : Nat) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => c.termMetas.any fun m => n ≤ m.val

/-- **A substitution costs no fuel** (`Memo.freeStep`), read with `belowTermCeil`. -/
@[expose] def Memo.substFree (memo : Memo Sig) (ctx : Ctx Sig) : Bool :=
  decide (memo.freeRun < freeRunBound) && belowTermCeil memo.substitutions ctx

/-- **`Memo.freeStep`, a substitution's read with `belowTermCeil`** (`Memo.freeStepFast_eq`). -/
@[expose] def Memo.freeStepFast (memo : Memo Sig) (ctx : Ctx Sig) (r : Reduction Sig) : Bool :=
  match r with
  | .substitute _ _ _ => memo.substFree ctx
  | _ => memo.freeStep ctx r

/-- **The path's bookkeeping after a move that costs no fuel**: `Memo.step`, without asking again
whether it costs none (`Memo.stepFree_eq`). -/
@[expose] def Memo.stepFree (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (r : Reduction Sig) (next : Supply) : Memo Sig :=
  { Memo.update registry D ctx memo r next with freeRun := memo.freeRun + 1, depth := memo.depth }

/-- **The state a round ends at**, from the state `S₀` where it started, with its substitutions
`done`, the last first, each with the supply and the context it was taken at, and its case: the
path's bookkeeping updated once for them all, as `StateSpec.after` updates it for each in turn,
none of them charged fuel (`Memo.stepFree`). -/
@[expose] def roundState (X : StateSpec registry D) (S₀ : SearchState Sig X.T) :
    List (Supply × Ctx Sig × Reduction Sig × (Supply × Ctx Sig)) → SearchState Sig X.T
  | [] => S₀
  | (_, _, r, c) :: done =>
      let S := roundState X S₀ done
      X.after S r (Memo.stepFree registry D S.ctx S.memo r S.next) c

/-- **The checker reductions of a round's substitutions `done`**, the last first, above the tree
`t` of what follows them: each with its one case. -/
@[expose] def roundWrap {σ : Type} :
    List (Supply × Ctx Sig × Reduction Sig × (Supply × Ctx Sig)) → Steps Sig σ → Steps Sig σ
  | [], t => t
  | (next, ctx, r, c) :: done, t => roundWrap done (.reduce next ctx r [c] [t])

/-- **A round's substitution `m`, then `k`**, at the context `ctx` with its supply `next`, where
the round has taken `done`: where the checker closes its case, the round ends there; where it
gives one case, `k` goes on at it with the substitution among those taken; with more, the move
and the rest of the round as `substRound` takes them (no substitution has more). -/
@[expose] def roundTake {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α) (S₀ : SearchState Sig X.T)
    (done : List (Supply × Ctx Sig × Reduction Sig × (Supply × Ctx Sig)))
    (live : List TermMetaId) (eqs : List (Constraint Sig)) (next : Supply) (ctx : Ctx Sig)
    (m : Reduction Sig × List (Supply × Ctx Sig)) (ds : List (TermMetaId × Sig.GTermPattern))
    (cont : List (Supply × Ctx Sig × Reduction Sig × (Supply × Ctx Sig)) → Supply → Ctx Sig →
      Steps Sig (α × SearchState Sig X.T)) :
    Steps Sig (α × SearchState Sig X.T) :=
  match m.2 with
  | [] => roundWrap done (.reduce next ctx m.1 [] [])
  | [c] => cont ((next, ctx, m.1, c) :: done) c.1 c.2
  | _ => roundWrap done ((Red.apply X m *> substRound X ctx₀ k live eqs ds) (roundState X S₀ done))

/-- **A round as one move**: the definitions `ds` the round has still to read, at the context
`ctx` with its supply `next` that the substitutions `done` leave, from the state `S₀` where the
round started, `subs` and `run` the counts of the path's bookkeeping there (`Memo.substitutions`,
`Memo.freeRun`); as `substRound` takes them (`roundGo_eq`), the bookkeeping updated once, where
the round ends (`roundState`), and `k` taken there. -/
@[expose] def roundGo {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α) (S₀ : SearchState Sig X.T) :
    List (Supply × Ctx Sig × Reduction Sig × (Supply × Ctx Sig)) → List TermMetaId →
      List (Constraint Sig) → Supply → Ctx Sig → Nat → Nat →
      List (TermMetaId × Sig.GTermPattern) → Steps Sig (α × SearchState Sig X.T)
  | done, _, eqs, _, _, _, _, [] => roundWrap done (k eqs (roundState X S₀ done))
  | done, live, eqs, next, ctx, subs, run, (x, t) :: ds =>
      if !live.contains x then roundGo X ctx₀ k S₀ done live eqs next ctx subs run ds else
      match roundMove? registry ctx₀ next ctx x t with
      | .stop => roundWrap done (k eqs (roundState X S₀ done))
      | .skip => roundGo X ctx₀ k S₀ done live eqs next ctx subs run ds
      | .move m =>
          if decide (run < freeRunBound) && belowTermCeil subs ctx then
            if leafCloses registry ctx || patternCloses D ctx then
              roundWrap done (.closed (.close .contra)) else
            roundTake X ctx₀ k S₀ done (live ++ substMetas m.1)
              (substEqs registry.theory m.1 eqs) next ctx m ds
              fun done' next' ctx' => roundGo X ctx₀ k S₀ done' (live ++ substMetas m.1)
                (substEqs registry.theory m.1 eqs) next' ctx' (subs + 1) (run + 1) ds
          else roundWrap done (k eqs (roundState X S₀ done))

/-- **The rest of a round, then `k`, as one move**: `substRound` (`substRoundFast_eq`). -/
@[expose] def substRoundFast {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α) (live : List TermMetaId)
    (eqs : List (Constraint Sig)) (ds : List (TermMetaId × Sig.GTermPattern)) : Red Sig X.T α :=
  fun S => roundGo X ctx₀ k S [] live eqs S.next S.ctx S.memo.substitutions S.memo.freeRun ds

/-- **A round as one move from its first substitution `m`**, which costs no fuel at the state `S`
where it is taken: `m`, then the rest of the round, then `k` (`roundFirst_eq`). -/
@[expose] def roundFirst {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α) (live : List TermMetaId)
    (eqs : List (Constraint Sig)) (m : Reduction Sig × List (Supply × Ctx Sig))
    (ds : List (TermMetaId × Sig.GTermPattern)) : Red Sig X.T α := fun S =>
  roundTake X ctx₀ k S [] live eqs S.next S.ctx m ds fun done' next' ctx' =>
    roundGo X ctx₀ k S done' live eqs next' ctx' (S.memo.substitutions + 1) (S.memo.freeRun + 1) ds

/-- Whether the move is a substitution of a definition. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Reduction.isSubstitute : Reduction Sig → Bool
  | .substitute _ _ _ => true
  | _ => false

/-- **A move `m` of the simplification tiers that costs no fuel, at the state `S`, then `k`**: a
substitution starts a round, taken as one move with the definitions `rest` after it
(`roundFirst`); any other move is taken, then `k`, its round empty (`simpMove_eq`). -/
@[expose] def simpMove {α : Type} (X : StateSpec registry D) (S : SearchState Sig X.T)
    (k : List (Constraint Sig) → Red Sig X.T α) (eqs : List (Constraint Sig))
    (m : Reduction Sig × List (Supply × Ctx Sig)) (rest : List (TermMetaId × Sig.GTermPattern)) :
    Steps Sig (α × SearchState Sig X.T) :=
  if X.closesInside S then .closed (.close .contra) else
  if m.1.isSubstitute then
    roundFirst X S.ctx k (roundLive S.ctx rest) (substEqs registry.theory m.1 eqs) m rest S
  else
    (Red.apply X m *> Red.atCase fun S' =>
      substRound X S.ctx k (roundLive S.ctx rest)
        (stepEqsAfter registry.theory S.ctx m.1 false eqs S'.ctx) rest) S

/-- **The simplification of a case, with at most `n` decisions**, Tamarin's `simplifySystem`: the
moves of the simplification tiers while they cost no fuel (`Memo.freeStep`), a substitution with
the rest of its round, as one move (`simpMove`, `roundFirst`), and where the tiers have no move and the step's move costs
fuel (`paid`), the unification of the step's own equations `eqs` (`unifyMove?`), which is charged
nothing inside the step, the splits by variants only where the step's move used a source (`src`).
Before each of these moves, the leaf test and the forbidden patterns (`Red.applyInside`): the case
ends where they close it, closed by the plan the contradiction test gives there.  Where the moves
end, the case is closed where the whole contradiction test closes it, and else left open with the
next step's decision there (`settleWith`), which the driver hands to that step.  Tamarin asks for a
contradiction at the start of a step (`isFinished`, `ProofMethod.hs:508`), and its simplifier asks
none between its passes (`simplifySystem`, `Simplify.hs:60-120`) and keeps no case that its
unification refuses (`solveTermEqs`, `Reduction.hs:741`), as the checker prunes them
(`prunedCasesR`); the step here takes a substitution one definition at a time where Tamarin takes
it in one pass, and the test spares it the moves it would take at a context already closed. -/
@[expose] def simplifyN (X : StateSpec registry D) (paid : Bool) :
    Nat → List (Constraint Sig) → Bool → Red Sig X.T (Decision Sig)
  | 0, _, _ => fun S => settle X S
  | n + 1, eqs, src => fun S =>
    match X.simplification? S with
    | some (m, rest) =>
        if m.1.dataChecked && S.memo.freeStepFast S.ctx m.1 then
          simpMove X S (fun eqs' => simplifyN X paid n eqs' src) eqs m rest
        else settleWith X S (some (m, rest))
    | none =>
        match (if paid then unifyMove? X S eqs src else none) with
        | some m =>
            Red.applyInside X m (Red.atCase fun S' =>
              simplifyN X paid n (stepEqsAfter registry.theory S.ctx m.1 true eqs S'.ctx) src) S
        | none => settleWith X S none

/-- **The simplification of a case**, with as many decisions as the path may still take moves
without fuel (`freeRunBound`), which bounds it: each move of the simplification tiers it takes,
a round's too, extends the path's run of moves that cost none (`Memo.step`), and none costs none
once the run reaches the bound. -/
@[expose] def simplify (X : StateSpec registry D) (paid : Bool) (eqs : List (Constraint Sig))
    (fromSource : Bool) : Red Sig X.T (Decision Sig) := fun S =>
  simplifyN X paid (freeRunBound - S.memo.freeRun) eqs fromSource S

/-- **What a step does at a state**: it closes it, by a plan; it has no move there; or it takes the
move `r`, whose cases are `cases`, and its tree is that of the move followed by the
simplification of each case (`tree`), computed when it is asked for, so that a move the fuel does
not allow costs no simplification. -/
inductive StepResult (Sig : GProtocolSignature) (σ : Type) where
  | closed (p : Plan Sig)
  | stuck
  | move (r : Reduction Sig) (cases : List (Supply × Ctx Sig)) (tree : Thunk (Steps Sig σ))

/-- **The move `r` with its cases, and the simplification of each case**, as a step inserts them,
Tamarin's `solve g <* simplifySystem`: where the move costs fuel (`Memo.freeStep`), each case's
own equations, those its case adds (`addedEqs`), are unified inside the step, the splits by
variants only where the move used a source (where it records its cases' equations among the path's
source-case equations, `Memo.recordsCases`); a move that costs none, the root's simplification or
the naming of a sorted term, is followed by the moves of the simplification tiers alone.  After a
substitution, the rest of its round first, as one move (`substRoundFast`, with the definitions
`rest`). -/
@[expose] def insertMove (X : StateSpec registry D) (S : SearchState Sig X.T) (r : Reduction Sig)
    (cases : List (Supply × Ctx Sig)) (rest : List (TermMetaId × Sig.GTermPattern)) :
    Steps Sig (Decision Sig × SearchState Sig X.T) :=
  (Red.apply X (r, cases) *> Red.atCase fun S' =>
    substRoundFast X S.ctx
      (fun eqs => simplify X (!S.memo.freeStep S.ctx r) eqs
        (S.memo.recordsCases registry D S.next S.ctx r))
      (roundLive S.ctx rest) (if S.memo.freeStep S.ctx r then [] else addedEqs S.ctx S'.ctx)
      rest) S

/-- **One step** from the state `S`, Tamarin's `rankProofMethods` with `execProofMethod (SolveGoal
g)` (`ProofMethod.hs:285-311`): the decision at `S` (`decideStep`, which the step before computed
already where it left `S` open, and the driver passes on), and where it is a move, the move
followed by the simplification of each of its cases (`insertMove`). -/
@[expose] def step (X : StateSpec registry D) (S : SearchState Sig X.T)
    (d : Decision Sig := decideStep X S) : StepResult Sig (Decision Sig × SearchState Sig X.T) :=
  match d with
  | .closes p => .closed p
  | .stuck => .stuck
  | .simplification r cases rest =>
      .move r cases (Thunk.mk fun _ => insertMove X S r cases rest)
  | .goal r cases => .move r cases (Thunk.mk fun _ => insertMove X S r cases [])

/-! ### What the driver's termination reads of a step -/

/-- The move's cases, with a callee at each, unfolded. -/
theorem Red.apply_seqRight {α : Type} (X : StateSpec registry D)
    (m : Reduction Sig × List (Supply × Ctx Sig)) (k : Red Sig X.T α)
    (S : SearchState Sig X.T) :
    (Red.apply X m *> k) S = .reduce S.next S.ctx m.1 m.2
      (m.2.map fun c => k (X.after S m.1 (Memo.step registry D S.ctx S.memo m.1 S.next) c)) := by
  show ((Red.apply X m >>= fun _ => k) S) = _
  show (Red.apply X m S).bind (fun p => k p.2) = _
  simp only [Red.apply, Steps.bind, Steps.bindList_eq, List.map_map]
  rfl

/-! ### A round as one move is `substRound` -/

/-- `n` is below the ceiling of the metavariables `ms` exactly where one of them is at `n` or
above. -/
theorem lt_metaCeil_iff (n : Nat) :
    ∀ ms : List TermMetaId, n < metaCeil ms ↔ ∃ m ∈ ms, n ≤ m.val
  | [] => by simp [metaCeil]
  | m :: ms => by
      have ih := lt_metaCeil_iff n ms
      show n < max (m.val + 1) (metaCeil ms) ↔ _
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [← ih]
      omega

/-- **`belowTermCeil` is the comparison with the context's ceiling** (`ctxTermCeil`). -/
theorem belowTermCeil_eq (n : Nat) (ctx : Ctx Sig) :
    belowTermCeil n ctx = decide (n < ctxTermCeil ctx) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ctxTermCeil, lt_metaCeil_iff]
  simp only [belowTermCeil, List.any_eq_true, decide_eq_true_eq, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, m, hm, hle⟩
    exact ⟨m, ⟨c, hc, hm⟩, hle⟩
  · rintro ⟨m, ⟨c, hc, hm⟩, hle⟩
    exact ⟨c, hc, m, hm, hle⟩

/-- **`Memo.freeStepFast` is `Memo.freeStep`.** -/
@[simp] theorem Memo.freeStepFast_eq (memo : Memo Sig) (ctx : Ctx Sig) (r : Reduction Sig) :
    memo.freeStepFast ctx r = memo.freeStep ctx r := by
  cases r <;> simp [Memo.freeStepFast, Memo.substFree, Memo.freeStep, belowTermCeil_eq]

/-- **`Memo.stepFree` is `Memo.step`** for a move that costs no fuel. -/
theorem Memo.stepFree_eq {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig} {next : Supply}
    (h : memo.freeStep ctx r = true) :
    Memo.stepFree registry D ctx memo r next = Memo.step registry D ctx memo r next := by
  simp [Memo.stepFree, Memo.step, h]

/-- A substitution counts one among the path's substitutions. -/
theorem Memo.update_substitute_substitutions (ctx : Ctx Sig) (memo : Memo Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (p : Nat) (next : Supply) :
    (Memo.update registry D ctx memo (.substitute x t p) next).substitutions =
      memo.substitutions + 1 := by
  simp [Memo.update, Memo.updateBase, Memo.substitute, Memo.derivedTarget,
    Memo.hypothesisTarget]

/-- **A round's move is a substitution.** -/
theorem roundMove?_substitute {ctx₀ : Ctx Sig} {next : Supply} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : roundMove? registry ctx₀ next ctx x t = .move m) : m.1.isSubstitute = true := by
  obtain ⟨y, u, hm⟩ := roundMove?_move h
  unfold substitutionFor? at hm
  split at hm
  · cases hm
  · dsimp only at hm
    split at hm
    · cases hm
      rfl
    · cases hm

/-- The state after a round's substitution `r`, which is one: its counts are one up. -/
theorem roundState_cons_counts (X : StateSpec registry D) (S₀ : SearchState Sig X.T)
    (done : List (Supply × Ctx Sig × Reduction Sig × (Supply × Ctx Sig))) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) (c : Supply × Ctx Sig) (hr : r.isSubstitute = true) :
    (roundState X S₀ ((next, ctx, r, c) :: done)).memo.substitutions =
        (roundState X S₀ done).memo.substitutions + 1 ∧
      (roundState X S₀ ((next, ctx, r, c) :: done)).memo.freeRun =
        (roundState X S₀ done).memo.freeRun + 1 := by
  cases r <;> simp [Reduction.isSubstitute] at hr
  refine ⟨?_, rfl⟩
  simp only [roundState, StateSpec.after, Memo.atCase, Memo.atCaseIf, Memo.stepFree,
    Memo.update_substitute_substitutions]

/-- **A round as one move is `substRound`**: at every point of the round, the tree `roundGo` builds
is the substitutions taken so far above `substRound`'s tree, at the state they leave. -/
theorem roundGo_eq {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α) (S₀ : SearchState Sig X.T) :
    ∀ (ds : List (TermMetaId × Sig.GTermPattern))
      (done : List (Supply × Ctx Sig × Reduction Sig × (Supply × Ctx Sig)))
      (live : List TermMetaId) (eqs : List (Constraint Sig)),
      roundGo X ctx₀ k S₀ done live eqs (roundState X S₀ done).next (roundState X S₀ done).ctx
          (roundState X S₀ done).memo.substitutions (roundState X S₀ done).memo.freeRun ds =
        roundWrap done (substRound X ctx₀ k live eqs ds (roundState X S₀ done))
  | [], done, live, eqs => by
      simp only [roundGo, substRound]
  | (x, t) :: ds, done, live, eqs => by
      simp only [roundGo, substRound]
      split
      · exact roundGo_eq X ctx₀ k S₀ ds done live eqs
      split
      · rfl
      · exact roundGo_eq X ctx₀ k S₀ ds done live eqs
      · rename_i m hm
        have hs := roundMove?_substitute hm
        have hfree : (decide ((roundState X S₀ done).memo.freeRun < freeRunBound) &&
            belowTermCeil (roundState X S₀ done).memo.substitutions (roundState X S₀ done).ctx) =
            (roundState X S₀ done).memo.freeStep (roundState X S₀ done).ctx m.1 := by
          obtain ⟨r, cs⟩ := m
          cases r <;> simp [Reduction.isSubstitute] at hs
          simp [Memo.freeStep, belowTermCeil_eq]
        rw [hfree]
        split
        · rename_i hf
          unfold Red.applyInRound closesInside
          by_cases hcl : (leafCloses registry (roundState X S₀ done).ctx ||
              patternCloses D (roundState X S₀ done).ctx) = true
          · simp only [hcl, ↓reduceIte]
          simp only [hcl, ↓reduceIte, Bool.false_eq_true]
          unfold roundTake
          split
          · rename_i hnil
            rw [Red.apply_seqRight, hnil]
            rfl
          · rename_i c hc
            rw [Red.apply_seqRight, hc]
            obtain ⟨h1, h2⟩ := roundState_cons_counts X S₀ done (roundState X S₀ done).next
              (roundState X S₀ done).ctx m.1 c hs
            rw [← h1, ← h2]
            have ih := roundGo_eq X ctx₀ k S₀ ds
              (((roundState X S₀ done).next, (roundState X S₀ done).ctx, m.1, c) :: done)
              (live ++ substMetas m.1) (substEqs registry.theory m.1 eqs)
            refine ih.trans ?_
            simp only [roundWrap, roundState, List.map_cons, List.map_nil, Memo.stepFree_eq hf]
          · rfl
        · rfl

/-- **The rest of a round as one move is `substRound`.** -/
theorem substRoundFast_eq {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α) (live : List TermMetaId)
    (eqs : List (Constraint Sig)) (ds : List (TermMetaId × Sig.GTermPattern)) :
    substRoundFast X ctx₀ k live eqs ds = substRound X ctx₀ k live eqs ds := by
  funext S
  exact roundGo_eq X ctx₀ k S ds [] live eqs

/-- **A round as one move from its first substitution** is that substitution, then
`substRound`. -/
theorem roundFirst_eq {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α) (live : List TermMetaId)
    (eqs : List (Constraint Sig)) (m : Reduction Sig × List (Supply × Ctx Sig))
    (ds : List (TermMetaId × Sig.GTermPattern)) (S : SearchState Sig X.T)
    (hs : m.1.isSubstitute = true) (hf : S.memo.freeStep S.ctx m.1 = true) :
    roundFirst X ctx₀ k live eqs m ds S = (Red.apply X m *> substRound X ctx₀ k live eqs ds) S := by
  unfold roundFirst roundTake
  split
  · rename_i hnil
    rw [Red.apply_seqRight, hnil]
    rfl
  · rename_i c hc
    rw [Red.apply_seqRight, hc]
    obtain ⟨h1, h2⟩ := roundState_cons_counts X S [] S.next S.ctx m.1 c hs
    have ih := roundGo_eq X ctx₀ k S ds [(S.next, S.ctx, m.1, c)] live eqs
    rw [h1, h2] at ih
    refine ih.trans ?_
    simp only [roundWrap, roundState, List.map_cons, List.map_nil, Memo.stepFree_eq hf]
  · rfl

/-- **A move of the simplification tiers that costs no fuel, then `k`**, is the move, then the
rest of its round, then `k`, each where the leaf test does not close the context, as before
rounds were one move. -/
theorem simpMove_eq {α : Type} (X : StateSpec registry D) (S : SearchState Sig X.T)
    (k : List (Constraint Sig) → Red Sig X.T α) (eqs : List (Constraint Sig))
    (m : Reduction Sig × List (Supply × Ctx Sig)) (rest : List (TermMetaId × Sig.GTermPattern))
    (hf : S.memo.freeStep S.ctx m.1 = true) :
    simpMove X S k eqs m rest =
      Red.applyInside X m (Red.atCase fun S' =>
        substRound X S.ctx k (roundLive S.ctx rest)
          (stepEqsAfter registry.theory S.ctx m.1 false eqs S'.ctx) rest) S := by
  unfold simpMove Red.applyInside
  split
  · rfl
  split
  · rename_i hs
    rw [roundFirst_eq X _ k _ _ m rest S hs hf, Red.apply_seqRight, Red.apply_seqRight]
    obtain ⟨r, cs⟩ := m
    cases r <;> simp [Reduction.isSubstitute] at hs
    simp only [Red.atCase, stepEqsAfter]
  · rfl

/-- **A substitution of a round leaves open what the move, then `k`, leaves open**: where the leaf
test closes the state, it leaves nothing open. -/
theorem Red.applyInRound_allOpen {α : Type} {X : StateSpec registry D}
    {m : Reduction Sig × List (Supply × Ctx Sig)} {k : Red Sig X.T α} {S : SearchState Sig X.T}
    {P : α × SearchState Sig X.T → Prop} (h : ((Red.apply X m *> k) S).AllOpen P) :
    (Red.applyInRound X m k S).AllOpen P := by
  unfold Red.applyInRound
  split
  · exact .closed
  · exact h

/-- **A move inside a step leaves open what the move, then `k`, leaves open**: where the leaf test
closes the state, it leaves nothing open. -/
theorem Red.applyInside_allOpen {α : Type} {X : StateSpec registry D}
    {m : Reduction Sig × List (Supply × Ctx Sig)} {k : Red Sig X.T α} {S : SearchState Sig X.T}
    {P : α × SearchState Sig X.T → Prop} (h : ((Red.apply X m *> k) S).AllOpen P) :
    (Red.applyInside X m k S).AllOpen P := by
  unfold Red.applyInside
  split
  · exact .closed
  · exact h

mutual
/-- **A property every state has** holds at every open case of a tree. -/
theorem Steps.allOpen_of_forall {σ : Type} {P : σ → Prop} (h : ∀ s, P s) :
    ∀ t : Steps Sig σ, t.AllOpen P
  | .open s => .open (h s)
  | .closed _ => .closed
  | .reduce _ _ _ _ subs => .reduce (Steps.allOpenList_of_forall h subs)
/-- `Steps.allOpen_of_forall` on each tree of a list. -/
theorem Steps.allOpenList_of_forall {σ : Type} {P : σ → Prop} (h : ∀ s, P s) :
    ∀ ts : List (Steps Sig σ), ∀ t ∈ ts, t.AllOpen P
  | [] => fun _ ht => nomatch ht
  | t :: ts => fun t' ht => (List.mem_cons.mp ht).elim
      (fun e => e ▸ Steps.allOpen_of_forall h t)
      (fun ht' => Steps.allOpenList_of_forall h ts t' ht')
end

/-- Where the simplification settles a state, it leaves that state open, if any. -/
theorem settleWith_allOpen {X : StateSpec registry D} {S : SearchState Sig X.T}
    {simp? : Option ((Reduction Sig × List (Supply × Ctx Sig)) ×
      List (TermMetaId × Sig.GTermPattern))}
    {P : Decision Sig × SearchState Sig X.T → Prop} (h : ∀ d, P (d, S)) :
    (settleWith X S simp?).AllOpen P := by
  unfold settleWith
  split
  · exact .closed
  · exact .open (h _)

/-- **A round takes moves that cost no fuel only**: at every case it leaves open, the path's run of
such moves is at least what it was where it started, where `k`'s cases have it. -/
theorem substRound_allOpen {α : Type} (X : StateSpec registry D) (ctx₀ : Ctx Sig)
    (k : List (Constraint Sig) → Red Sig X.T α)
    (hk : ∀ eqs (S : SearchState Sig X.T),
      (k eqs S).AllOpen fun p => S.memo.freeRun ≤ p.2.memo.freeRun) :
    ∀ (live : List TermMetaId) (eqs : List (Constraint Sig))
      (ds : List (TermMetaId × Sig.GTermPattern)) (S : SearchState Sig X.T),
      (substRound X ctx₀ k live eqs ds S).AllOpen fun p => S.memo.freeRun ≤ p.2.memo.freeRun
  | _, eqs, [], S => hk eqs S
  | live, eqs, (x, t) :: ds, S => by
      simp only [substRound]
      split
      · exact substRound_allOpen X ctx₀ k hk live eqs ds S
      split
      · exact hk eqs S
      · exact substRound_allOpen X ctx₀ k hk live eqs ds S
      · split
        · rename_i m _ hf
          refine Red.applyInRound_allOpen ?_
          rw [Red.apply_seqRight]
          refine .reduce fun t ht => ?_
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
          refine (substRound_allOpen X ctx₀ k hk _ _ ds _).mono fun p hp => Nat.le_trans ?_ hp
          simp only [StateSpec.after, Memo.atCase_freeRun, Memo.step, hf, ite_true]
          omega
        · exact hk eqs S

/-- **A simplification that takes no unification takes moves that cost no fuel only**: at every case
it leaves open, the path's run of such moves is at least what it was where it started. -/
theorem simplifyN_allOpen (X : StateSpec registry D) :
    ∀ (n : Nat) (eqs : List (Constraint Sig)) (src : Bool) (S : SearchState Sig X.T),
      (simplifyN X false n eqs src S).AllOpen fun p => S.memo.freeRun ≤ p.2.memo.freeRun
  | 0, _, _, S => settleWith_allOpen fun _ => Nat.le_refl _
  | n + 1, eqs, src, S => by
      simp only [simplifyN]
      split
      · split
        · rename_i m rest _ hf
          rw [Memo.freeStepFast_eq] at hf
          rw [simpMove_eq X S _ eqs m rest (Bool.and_eq_true _ _ ▸ hf).2]
          refine Red.applyInside_allOpen ?_
          rw [Red.apply_seqRight]
          refine .reduce fun t ht => ?_
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
          simp only [Red.atCase]
          refine (substRound_allOpen X _ _ (fun eqs' S' => simplifyN_allOpen X n eqs' src S')
            _ _ _ _).mono fun p hp => Nat.le_trans ?_ hp
          simp only [Bool.and_eq_true] at hf
          simp only [StateSpec.after, Memo.atCase_freeRun, Memo.step, hf.2, ite_true]
          omega
        · exact settleWith_allOpen fun _ => Nat.le_refl _
      · exact settleWith_allOpen fun _ => Nat.le_refl _

/-- **The run of moves that cost no fuel that every case a step leaves open keeps**, at least: the
one the step's move `r` leaves, where `r` costs none (its simplification then takes no move that
costs some); nothing, where `r` costs fuel (the fuel goes down instead). -/
@[expose] def runFloor (X : StateSpec registry D) (S : SearchState Sig X.T) (r : Reduction Sig) :
    Nat :=
  if S.memo.freeStep S.ctx r then (Memo.step registry D S.ctx S.memo r S.next).freeRun else 0

/-- **Below the step's move, every case it leaves open** keeps the run of moves that cost no fuel
`runFloor` says. -/
theorem step_allOpen {X : StateSpec registry D} {S : SearchState Sig X.T} {d : Decision Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {t : Thunk (Steps Sig (Decision Sig × SearchState Sig X.T))}
    (h : step X S d = .move r cases t) :
    t.get.AllOpen fun p => runFloor X S r ≤ p.2.memo.freeRun := by
  unfold step at h
  split at h <;> cases h
  all_goals
    show (insertMove X S _ _ _).AllOpen _
    unfold insertMove runFloor
    simp only [substRoundFast_eq]
    rw [Red.apply_seqRight]
    refine .reduce fun t ht => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
    simp only [Red.atCase]
    by_cases hf : S.memo.freeStep S.ctx r = true
    · simp only [hf, Bool.not_true, ite_true]
      exact substRound_allOpen X S.ctx _ (fun eqs' S' => by
        simp only [simplify]; exact simplifyN_allOpen X _ eqs' _ S') _ _ _
        (X.after S r (Memo.step registry D S.ctx S.memo r S.next) c)
    · simp only [hf, Bool.false_eq_true, ite_false]
      exact Steps.allOpen_of_forall (fun _ => Nat.zero_le _) _

/-- **A step's move goes down** in the measure that makes the driver a total function: in the
fuel where it costs some, and else in what is left of the run of moves that cost none
(`Memo.step_lt`). -/
theorem runFloor_lt {X : StateSpec registry D} {S : SearchState Sig X.T} {r : Reduction Sig}
    {fuel fuel' : Nat} (h : fuelAfter (S.memo.freeStep S.ctx r) fuel = some fuel')
    (c d c' d' : Nat) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (fuel', freeRunBound - runFloor X S r, c', d')
      (fuel, freeRunBound - S.memo.freeRun, c, d) := by
  unfold runFloor
  split
  · exact Memo.step_lt h _ _ _ _
  · rename_i hf
    simp only [Bool.not_eq_true] at hf
    rw [hf] at h
    unfold fuelAfter at h
    cases fuel with
    | zero => cases h
    | succ f =>
        cases h
        exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

/-- **An open case of a step's tree is below the tree** in the measure that makes the driver a
total function, where its run of moves that cost no fuel is at least `k`. -/
theorem open_lex (fuel k f s : Nat) (h : k ≤ f) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (fuel, freeRunBound - f, 0, 0) (fuel, freeRunBound - k, 1, s) := by
  rcases Nat.lt_or_ge (freeRunBound - f) (freeRunBound - k) with h' | h'
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ h')
  · rw [show freeRunBound - f = freeRunBound - k by omega]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ Nat.zero_lt_one))

/-- **A case's tree is below its move's list of cases** in that measure: its fuel is at most the
move's, and it is smaller. -/
theorem caseFuel_lex_size (budget : Option Nat) (fuel x a b : Nat) (h : a < b) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (caseFuel budget fuel, x, 1, a) (fuel, x, 1, b) := by
  rcases Nat.lt_or_ge (caseFuel budget fuel) fuel with h' | h'
  · exact Prod.Lex.left _ _ h'
  · rw [show caseFuel budget fuel = fuel from Nat.le_antisymm (caseFuel_le budget fuel) h']
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h))

/-! ## The driver

One driver runs the search, for every tactic.  Tamarin runs one proof search for an all-traces
lemma and for an exists-trace lemma: it turns either into the question whether a trace exists
(`toSystemTraceQuantifier`, `lib/theory/src/Lemma.hs:58`), stops at the first solved constraint
system (`cutOnSolvedDFS`, `lib/theory/src/Theory/Proof.hs:893`), and reads the answer by the
lemma's kind (`src/Web/Theory.hs:2278`).  So the driver takes a stop, `take`, which it asks at
each leaf with no move, and stops at the first leaf `take` takes: `certify` asks whether the
leaf's trace is accepted (`SearchGoals.leafTake`), and a tactic that builds no trace on a lemma
(`certify_all_traces`, and `certify` where it asks for no attack) takes the first leaf
(`firstLeafStop`).  The plan search is the driver with a stop that never fires (`goGreedy`,
`noStop`).  Where the driver stops nowhere, its answer is the plan search's, plan or leaves
(`goUntil_eq`, in `Metatheory/Search/Driver.lean`): a leaf it passes over, where the fuel ran out or one
`take` declines, is one of the plan search's leaves, in the same order. -/

/-! ## Cases on several threads -/

mutual
/-- **The state at the first case a tree leaves open**, if it leaves one open. -/
@[expose] def Steps.firstOpen? {σ : Type} : Steps Sig σ → Option σ
  | .open s => some s
  | .closed _ => none
  | .reduce _ _ _ _ subs => Steps.firstOpenList? subs

/-- The state at the first case the trees `ts` leave open, in their order. -/
@[expose] def Steps.firstOpenList? {σ : Type} : List (Steps Sig σ) → Option σ
  | [] => none
  | t :: ts =>
      match Steps.firstOpen? t with
      | some s => some s
      | none => Steps.firstOpenList? ts
end

/-- **The search explores the later cases `ts` of a move as a task** (`goUntilTreeCases`): where
it may run on more than one thread (`CriteriaData.searchThreads`); where the cases share no budget
of open leaves (`budget`, `none` outside an attacker move by the rules or a chain), so that each
case's search is the one it has alone; and where the first of these cases it leaves open is at
most `searchTaskDepth` steps that cost fuel below the root (`Memo.depth`), so that the task has
some work.  A move whose later cases are all closed starts none.  Below a budget the cases stay in
turn: a case that leaves an open leaf changes what the next one starts from, which is where a
search fails, and a task started from the budget before it would be explored for nothing. -/
@[expose] def laterTask? {T : Type} (D : CriteriaData Sig) (budget : Option Nat)
    (ts : List (Steps Sig (Decision Sig × SearchState Sig T))) : Bool :=
  decide (1 < D.searchThreads) && budget.isNone &&
    match Steps.firstOpenList? ts with
    | some p => decide (p.2.memo.depth ≤ D.searchTaskDepth)
    | none => false

/-- **`f ()`, once the task `t` is started**: the search explores a move's first case after it
has started the task of the later cases (`goUntilTreeCases`), and not inside the branch that reads
the task's result, where the compiler would otherwise move the task's start. -/
@[noinline, expose] def afterStarting {α β : Type} (_t : Option (Task α)) (f : Unit → β) : β :=
  f ()

mutual
/-- **The search from a state**, `S`, at which the step's decision is `d`, emitting a minimal plan:
the steps its own continuation does not need are dropped, a chain of one-case steps at once by the
step above it (`stepResult`, `settleChain`), when the plan is asked for.  It takes the step
(`step`): a state it closes is closed; at one where it has no move it asks the stop `take`, and
stops there with the leaf and what `take` gives (`.error`), or else fails with the leaf; else it
charges the step's move its fuel (`fuelAfter`: a move that costs none, `Memo.freeStep`, is taken
with none left too, and one that costs some, without any, is not: the search fails with the leaf,
out of fuel), and walks the step's tree (`goUntilTree`).  Where it stops in a case, it stops, and
records the moves on the leaf's path, as it records the leaves of a failure (`combineBranches`); so
`take` sees the leaf without its path, as a step tactic's leaf is, whose certificate is read off
its nodes (`SolvedForm.certificate`).

**A budget of open leaves.**  Below an attacker move by the rules or a chain (`rawMove`) the cases
share a budget of `rawLeafBound` open leaves, which `budget` is (`none` outside such a subtree):
they are explored in turn, each with what the earlier ones left of it; once it is spent, the
search still explores the later cases, but by the moves that cost no fuel only (`caseFuel`).  The
search drops no case.  Each later case ends in one of three ways: the search closes it; it reaches
a leaf with no move; or it reaches a leaf whose move costs fuel, and the search fails there, out
of fuel, and marks the leaf as not explored (`OpenLeaf.unexplored`).  Returns what is left of the
budget, where it stops nowhere.

The search is a total function: a step's move goes down in the fuel, and else in what is left of
the run of moves that cost none (`Memo.step_lt`, `runFloor_lt`); below a move that costs none,
the moves inside the step cost none (`step_allOpen`), and the walk goes down in the tree. -/
@[expose] def goUntil {α : Type} (X : StateSpec registry D) (take : OpenLeaf Sig → Option α)
    (budget : Option Nat) (fuel : Nat) (S : SearchState Sig X.T) (d : Decision Sig) :
    Except (OpenLeaf Sig × α)
      (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) × Option Nat) :=
  match hs : step X S d with
  | .closed p => .ok (.ok (Thunk.pure ⟨[], p, none⟩), budget)
  | .stuck =>
      let l := S.leaf
      match take l with
      | some a => .error (l, a)
      | none => .ok (.error [l], budget.map (· - 1))
  | .move r _ t =>
      match h : fuelAfter (S.memo.freeStep S.ctx r) fuel with
      | none =>
          -- past the budget, the search explores a case with no fuel and does not take its move
          .ok (.error [{ S.leaf with fuelOut := true, unexplored := budget == some 0 }],
            budget.map (· - 1))
      | some fuel' =>
          goUntilTree X take budget fuel' (runFloor X S r) t.get (step_allOpen hs)
termination_by (fuel, freeRunBound - S.memo.freeRun, 0, 0)
decreasing_by exact runFloor_lt h _ _ _ _

/-- **The search through a step's tree** `t`, with the fuel the step's move left: at an open case,
the next step, with the decision the step found there (`goUntil`); a closed case gives its plan;
at a move, the cases in turn (`goUntilTreeCases`), under the budget below the move, which the
move opens where it is an attacker move by the rules or a chain and none is open (`rawMove`), and
the step's result (`stepResult`), the move on the path of a leaf where the search stops.  Every
open case of `t` has a run of moves that cost no fuel of at least `k` (`ht`), the measure the
search goes down in. -/
@[expose] def goUntilTree {α : Type} (X : StateSpec registry D) (take : OpenLeaf Sig → Option α)
    (budget : Option Nat) (fuel : Nat) (k : Nat)
    (t : Steps Sig (Decision Sig × SearchState Sig X.T))
    (ht : t.AllOpen fun p => k ≤ p.2.memo.freeRun) :
    Except (OpenLeaf Sig × α)
      (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) × Option Nat) :=
  match t with
  | .open p =>
      have _hk : k ≤ p.2.memo.freeRun := ht.open_inv
      goUntil X take budget fuel p.2 p.1
  | .closed p => .ok (.ok (Thunk.pure ⟨[], p, none⟩), budget)
  | .reduce next ctx r cases subs =>
      -- below an attacker move by the rules or a chain, the cases share a budget of open
      -- leaves, unless they share one already
      let inner := if budget.isNone && rawMove registry D ctx next r then some rawLeafBound
        else budget
      match goUntilTreeCases X take inner fuel k subs ht.subs with
      | .error (i, l, a) =>
          .error ({ l with path := ⟨next, ctx, r, i, cases.length⟩ :: l.path }, a)
      | .ok res =>
          .ok (stepResult registry D next ctx r cases res.1,
            -- a budget this move opened is its cases' alone
            if budget.isNone then none else res.2)
termination_by (fuel, freeRunBound - k, 1, sizeOf t)
decreasing_by
  · rcases Nat.lt_or_ge (freeRunBound - p.2.memo.freeRun) (freeRunBound - k) with h | h
    · exact Prod.Lex.right _ (Prod.Lex.left _ _ h)
    · rw [show freeRunBound - p.2.memo.freeRun = freeRunBound - k by omega]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ Nat.zero_lt_one))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
      (by simp only [Steps.reduce.sizeOf_spec]; omega)))

/-- The search through the trees of a move's cases, in turn, under the budget of `goUntilTree`.
Once the budget is spent, it explores a case with no fuel (`caseFuel`), that is, by the moves that
cost none.  It stops in the first case that stops, and says which (`.error`, with the case's
index).

**On several threads** (`laterTask?`, where the cases share no budget), the later cases are
explored as a task of Lean's thread pool while the first case is explored here, and the results
are read in the cases' order.  The task's result is taken where the first case gives the budget
back as it found it, which, with no budget, it always does; else the later cases are explored
again, here, from what the first case left.  So the result is the one of exploring the cases in
turn (`goUntilTreeCases_cons`), and where the first case stops, the task's result is not read. -/
@[expose] def goUntilTreeCases {α : Type} (X : StateSpec registry D)
    (take : OpenLeaf Sig → Option α) (budget : Option Nat) (fuel : Nat) (k : Nat) :
    (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T))) →
      (∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun) →
      Except (Nat × OpenLeaf Sig × α)
        (List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig))) × Option Nat)
  | [], _ => .ok ([], budget)
  | t :: ts, h =>
      let later := if laterTask? D budget ts then
          some (Task.spawn fun _ => goUntilTreeCases X take budget fuel k ts
            (fun t ht => h t (List.mem_cons_of_mem _ ht)))
        else none
      match afterStarting later fun _ =>
          goUntilTree X take budget (caseFuel budget fuel) k t (h t List.mem_cons_self) with
      | .error (l, a) => .error (0, l, a)
      | .ok res =>
          let rest := match later with
            | some task =>
                if res.2 = budget then task.get
                else goUntilTreeCases X take res.2 fuel k ts
                  (fun t ht => h t (List.mem_cons_of_mem _ ht))
            | none => goUntilTreeCases X take res.2 fuel k ts
                (fun t ht => h t (List.mem_cons_of_mem _ ht))
          match rest with
          | .error (i, l, a) => .error (i + 1, l, a)
          | .ok rest => .ok (res.1 :: rest.1, rest.2)
termination_by ts _ => (fuel, freeRunBound - k, 1, sizeOf ts)
decreasing_by
  all_goals first
    | (rcases Nat.lt_or_ge (caseFuel budget fuel) fuel with h | h
       · exact Prod.Lex.left _ _ h
       · rw [show caseFuel budget fuel = fuel from Nat.le_antisymm (caseFuel_le budget fuel) h]
         exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
           (by simp only [List.cons.sizeOf_spec]; omega))))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [List.cons.sizeOf_spec]; omega)))
end

/-- **The search through a move's cases explores them in turn**: the first with the budget given,
the later ones with what it left; on several threads too, where the later cases' task is read only
where the first case left the budget as it found it (`goUntilTreeCases`). -/
theorem goUntilTreeCases_cons {α : Type} (X : StateSpec registry D)
    (take : OpenLeaf Sig → Option α) (budget : Option Nat) (fuel : Nat) (k : Nat)
    (t : Steps Sig (Decision Sig × SearchState Sig X.T))
    (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T)))
    (h : ∀ t' ∈ t :: ts, t'.AllOpen fun p => k ≤ p.2.memo.freeRun) :
    goUntilTreeCases X take budget fuel k (t :: ts) h =
      match goUntilTree X take budget (caseFuel budget fuel) k t (h t List.mem_cons_self) with
      | .error (l, a) => .error (0, l, a)
      | .ok res =>
          match goUntilTreeCases X take res.2 fuel k ts
              (fun t ht => h t (List.mem_cons_of_mem _ ht)) with
          | .error (i, l, a) => .error (i + 1, l, a)
          | .ok rest => .ok (res.1 :: rest.1, rest.2) := by
  rw [goUntilTreeCases]
  simp only [afterStarting]
  cases laterTask? D budget ts with
  | false =>
      cases goUntilTree X take budget (caseFuel budget fuel) k t (h t List.mem_cons_self) <;> rfl
  | true =>
      cases goUntilTree X take budget (caseFuel budget fuel) k t (h t List.mem_cons_self) with
      | error x => rfl
      | ok res =>
          dsimp only
          by_cases hb : res.2 = budget
          · simp only [hb, ↓reduceIte]
            rfl
          · simp only [hb, ↓reduceIte]
            try rfl

/-- **The stop that never fires**: the plan search's. -/
@[expose] def noStop : OpenLeaf Sig → Option Empty := fun _ => none

/-- **The stop that takes every leaf it is asked at**, so that the driver stops at the first leaf
with no move: the stop of a tactic that builds no trace on a lemma
(`SearchGoals.allTracesData`). -/
@[expose] def firstLeafStop : OpenLeaf Sig → Option Unit := fun _ => some ()

/-- **The plan search** from a state (`goUntil` with `noStop`): the plan, computed when it is asked
for (`stepResult`), or the leaves it fails with, and what is left of the budget. -/
@[expose] def goGreedy (X : StateSpec registry D) (budget : Option Nat) (fuel : Nat)
    (S : SearchState Sig X.T) (d : Decision Sig) :
    Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) × Option Nat :=
  match goUntil X noStop budget fuel S d with
  | .ok res => res
  | .error (_, e) => e.elim

/-- The plan search through a step's tree (`goUntilTree` with `noStop`). -/
@[expose] def goGreedyTree (X : StateSpec registry D) (budget : Option Nat) (fuel : Nat) (k : Nat)
    (t : Steps Sig (Decision Sig × SearchState Sig X.T))
    (ht : t.AllOpen fun p => k ≤ p.2.memo.freeRun) :
    Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) × Option Nat :=
  match goUntilTree X noStop budget fuel k t ht with
  | .ok res => res
  | .error (_, e) => e.elim

/-- The plan search through the trees of a move's cases (`goUntilTreeCases` with `noStop`). -/
@[expose] def goGreedyTreeCases (X : StateSpec registry D) (budget : Option Nat) (fuel : Nat)
    (k : Nat) (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T)))
    (h : ∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun) :
    List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig))) × Option Nat :=
  match goUntilTreeCases X noStop budget fuel k ts h with
  | .ok res => res
  | .error (_, _, e) => e.elim

/-- **The plan search from a context** `ctx`, whose supply is `next`, on a path whose bookkeeping is
`memo`, under the budget `budget`: the plan search from the root state (`StateSpec.start`), with
the step's decision there. -/
@[expose] def goGreedyFrom (X : StateSpec registry D) (budget : Option Nat) (fuel : Nat)
    (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) :
    Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) × Option Nat :=
  let S := X.start next ctx memo
  goGreedy X budget fuel S (decideStep X S)

/-- The plan `certify`, `certify_leaf` and `certify_all_traces` hand to the kernel: the one search,
over today's state (`StateSpec.none`), from the empty memo and the context's ceilings, the supply
the plan checker starts from (`checkLeafPlan`), emitting a minimal plan, the chain of one-case
steps at its root settled (`settleChain`); the tactics run it as `synthPlanUntil`, which stops at
the first leaf with no move whose trace is accepted, where a trace is asked for, or at the first
leaf with no move, where none is built from a lemma's seed (`certify_all_traces`, and `certify`
without an attack), and else answers the same.  Every guarded universal of the context is
instantiated as soon as its guard matches, the negated goal's and the seeded lemmas' alike, as
Tamarin's simplifier does.  The search runs once: when it fails, it returns the leaves it could
not close, the report names the most telling (`SearchGoals.pickFailure`), and no other search
runs.  A lemma can cost plan size: every useful instance is taken, and one that the proof turns
out not to need stays in the plan when later steps open what it added. -/
@[expose] def synthPlanE (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : Except (List (OpenLeaf Sig)) (Plan Sig) :=
  (goGreedyFrom (StateSpec.none registry D) none fuel (Supply.ofCtx ctx) ctx {}).1.map fun p =>
    settleChain registry D (Supply.ofCtx ctx) ctx p.get

/-- The plan `synthPlanE` finds, if any. -/
def synthPlan? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : Option (Plan Sig) :=
  (synthPlanE registry D fuel ctx).toOption

/-- **The search `certify` and `certify_all_traces` run** (`goUntil`), over the state with the
leaf's index (`StateSpec.indexed`), from the empty memo and the context's ceilings, as `synthPlanE`
starts: the first leaf with no move that `take` takes, with what it gives; else `synthPlanE`'s
answer (`synthPlanUntil_eq`, in `Metatheory/Search/Driver.lean`, through `goUntil_indexed`: the index
changes no answer). -/
@[expose] def synthPlanUntil {α : Type} (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (take : OpenLeaf Sig → Option α) (fuel : Nat) (ctx : Ctx Sig) :
    Except (OpenLeaf Sig × α) (Except (List (OpenLeaf Sig)) (Plan Sig)) :=
  let X := StateSpec.indexed registry D
  let S := X.start (Supply.ofCtx ctx) ctx {}
  (goUntil X take none fuel S (decideStep X S)).map
    (·.1.map fun p => settleChain registry D (Supply.ofCtx ctx) ctx p.get)

end Tamalean.Engine.Refutation.Search
