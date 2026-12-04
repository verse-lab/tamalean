module

public import Tamalean.Engine.Search.Driver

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
* **`simplify`**: the moves of the simplification tiers (`simplificationMove?`), one at a time,
  while they cost no fuel, and where the step's move costs fuel, the unification of the equations
  the step's cases add (`unifyMove?`), as Tamarin unifies them when it inserts them
  (`solveTermEqs`); the contradiction test before each of these moves, where Tamarin asks for one
  at the start of a step only (`isFinished`), since in that order the closing shortcut comes too
  late (`simplifyN`);
* **`cleanup`**: nothing yet.

A callee returns the checker reductions it took as a tree (`Steps`), with the search's state at
every case it leaves open.  A tree with no open case is a plan of today's reductions, so the
kernel's plan and the checker do not change.  The callees compose in the reduction monad `Red`,
whose one primitive takes a move with its cases (`Red.apply`), as Tamarin's `Reduction` does.

**The state is parametric** (`StateSpec`): the search carries its context, its supply and its
path's bookkeeping (`SearchState`), and the fields a specification adds: their value at the root,
their update after each case of a move, and an invariant that ties them to the rest of the state,
kept by the root and by every update.  A callee that reads the fields is a field of the
specification, with a lemma that, under the invariant, it answers what today's function of the
context answers; its default is today's function.  So the checker and the completeness proofs read
the context only, and the search can carry from one step to the next what it would otherwise
compute again, field by field.  Today's search is the specification with no fields
(`StateSpec.none`).

**The driver** (`goUntil`, `goUntilTree`, `goUntilTreeCases`) takes steps depth first: at a state
it asks the step, and where the step takes a move it charges the move's fuel (`Memo.freeStep`,
`fuelAfter`) and walks the step's tree, case by case, under the budget of open leaves below an
attacker move by the rules (`rawLeafBound`), recording each move on the paths of the leaves it
fails with, and settling the plan as it hands it up (`stepResult`).  It stops at the first leaf
with no move that its stop `take` takes.  No move inside a step is charged, so a step whose move
costs fuel costs one unit, Tamarin's proof depth (`Memo.freeStep`, `runFloor`).  The step leaves
each case open with the next step's decision there (`decideOpen`: the move of the simplification
tiers it asked already, else the ranked goals), and the driver hands it to the next step, so that
nothing is computed twice.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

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

/-- **What the search carries beyond the context, and the callees that read it**, with the
registry and the criteria's data `D`:
* the fields' type `T`, their value at the root (`root`) and at each case of a move (`update`, from
  the state where the move is taken, the move, the path's bookkeeping after it and the case);
* the invariant that ties them to the context and the path (`Inv`), which the root has and which
  every update keeps, for a move the search may take (`acceptedMoves`) and any of its cases;
* each callee that may read the fields, with a lemma that, under the invariant, it answers what
  today's function of the context answers: the contradiction test (`contradiction?`), the move of
  the simplification tiers (`simplification?`), and the open goals in the heuristic's order
  (`rankedGoals`).  Their defaults are today's functions, whose lemmas are `rfl`.
So a new field is its type, its value at the root, its update, the proof that they keep the
invariant, and the callee that reads it, with its lemma; the driver and its proofs stay as they
are. -/
structure StateSpec (registry : GRuleRegistry Sig) (D : CriteriaData Sig) where
  /-- The fields' type. -/
  T : Type
  /-- Their value at the root, the context `ctx` with its supply `next` and the bookkeeping
  `memo`. -/
  root : Supply → Ctx Sig → Memo Sig → T
  /-- Their value at the case `c` of the move `r` taken at the state, where the move leaves the
  path's bookkeeping `memo` (`Memo.step`). -/
  update : SearchState Sig T → Reduction Sig → Memo Sig → Supply × Ctx Sig → T
  /-- What ties them to the context and the path. -/
  Inv : SearchState Sig T → Prop
  /-- The root has the invariant. -/
  inv_root : ∀ next ctx memo, Inv ⟨next, ctx, memo, root next ctx memo⟩
  /-- Each case of a move the search may take keeps it. -/
  inv_update : ∀ (S : SearchState Sig T) (r : Reduction Sig) (cases : List (Supply × Ctx Sig))
    (c : Supply × Ctx Sig), Inv S →
    (r, cases) ∈ acceptedMoves registry D S.ctx S.memo S.next → c ∈ cases →
    Inv ⟨c.1, c.2, Memo.step registry D S.ctx S.memo r S.next,
      update S r (Memo.step registry D S.ctx S.memo r S.next) c⟩
  /-- The contradiction test at the state. -/
  contradiction? : SearchState Sig T → Option (Plan Sig) :=
    fun S => Search.contradiction? registry D S.next S.ctx
  /-- It is today's. -/
  contradiction?_eq : ∀ S, Inv S →
    contradiction? S = Search.contradiction? registry D S.next S.ctx := by intros; rfl
  /-- The move of the simplification tiers at the state. -/
  simplification? : SearchState Sig T → Option (Reduction Sig × List (Supply × Ctx Sig)) :=
    fun S => simplificationMove? registry D S.ctx S.memo S.next
  /-- It is today's. -/
  simplification?_eq : ∀ S, Inv S →
    simplification? S = simplificationMove? registry D S.ctx S.memo S.next := by intros; rfl
  /-- The open goals at the state, as goal moves, in the heuristic's order, group by group. -/
  rankedGoals : SearchState Sig T → List (Thunk (List (GoalMove Sig))) :=
    fun S => goalGroups registry D S.ctx S.memo S.next
  /-- They are today's. -/
  rankedGoals_eq : ∀ S, Inv S →
    rankedGoals S = goalGroups registry D S.ctx S.memo S.next := by intros; rfl

/-- **Today's search carries nothing beyond the context**: the specification with no fields. -/
@[expose] def StateSpec.none (registry : GRuleRegistry Sig) (D : CriteriaData Sig) :
    StateSpec registry D where
  T := Unit
  root _ _ _ := ()
  update _ _ _ _ := ()
  Inv _ := True
  inv_root _ _ _ := trivial
  inv_update _ _ _ _ _ _ _ := trivial

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}

/-- **The state at the root**: the context `ctx` with its supply `next` and the bookkeeping
`memo`, the fields at their root value. -/
@[expose] def StateSpec.start (X : StateSpec registry D) (next : Supply) (ctx : Ctx Sig)
    (memo : Memo Sig) : SearchState Sig X.T :=
  ⟨next, ctx, memo, X.root next ctx memo⟩

/-- **The state at the case `c` of the move `r`** taken at `S`, where the move leaves the path's
bookkeeping `memo` (`Memo.step`, which the move computes once for all its cases). -/
@[expose] def StateSpec.after (X : StateSpec registry D) (S : SearchState Sig X.T)
    (r : Reduction Sig) (memo : Memo Sig) (c : Supply × Ctx Sig) : SearchState Sig X.T :=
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
tree for each, open, with the state at the case, the path's bookkeeping updated once
(`Memo.step`).  A case the checker closes is not among them. -/
@[expose] def Red.apply (X : StateSpec registry D) (m : Reduction Sig × List (Supply × Ctx Sig)) :
    Red Sig X.T Unit := fun S =>
  let memo := Memo.step registry D S.ctx S.memo m.1 S.next
  .reduce S.next S.ctx m.1 m.2 (m.2.map fun c => .open ((), X.after S m.1 memo c))

/-- **A callee that reads the state of the case it starts at** (`k S`, at the state `S`): what a
callee after a move needs of the case it is grafted at. -/
@[expose] def Red.atCase {T α : Type} (k : SearchState Sig T → Red Sig T α) : Red Sig T α :=
  fun S => k S S

/-! ## The step -/

/-- **What a step finds at a state**, in the order it asks its callees: a contradiction, with the
plan that closes the state (`closes`); else the move of the simplification tiers
(`simplification`); else the first goal move in the heuristic's order whose cases the checker
gives (`goal`); else nothing (`stuck`).  A move of the simplification tiers whose data fail the
search's tests is no move: the step is stuck there. -/
inductive Decision (Sig : GProtocolSignature) where
  | closes (p : Plan Sig)
  | stuck
  | simplification (r : Reduction Sig) (cases : List (Supply × Ctx Sig))
  | goal (r : Reduction Sig) (cases : List (Supply × Ctx Sig))

/-- The decision as the search's model reads it (`searchStep`): a move of either kind is a move. -/
@[expose] def Decision.toStep : Decision Sig → SearchStep Sig
  | .closes p => .closes p
  | .stuck => .stuck
  | .simplification r cases | .goal r cases => .move r cases

/-- **What the step finds at the state `S` where the contradiction test does not close it**, and
where the move of the simplification tiers there is `simp?`: that move, where it has one; else the
open goals in the heuristic's order (`StateSpec.rankedGoals`), of which it takes the first whose
cases the checker gives with progress and whose data pass the search's tests (`GoalMove.taken`),
computing the cases of no other.  The simplification asks the contradiction test and the
simplification tiers before it leaves a state, so the step there passes their answers on. -/
@[expose] def decideOpen (X : StateSpec registry D) (S : SearchState Sig X.T)
    (simp? : Option (Reduction Sig × List (Supply × Ctx Sig))) : Decision Sig :=
  match simp? with
  | some m => if m.1.dataChecked then .simplification m.1 m.2 else .stuck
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

/-- **The step's own equations at the case `c` of the move `r` taken at `ctx`**: a substitution
rewrites them (as the path's `Memo.caseEqs`); a unification move (`unify`), or a move on one of
them (`Memo.caseTarget`), adds the equations and sort conditions its case adds (`addedEqs`). -/
@[expose] def stepEqsAfter (T : GTheory Sig) (ctx : Ctx Sig) (r : Reduction Sig) (unify : Bool)
    (eqs : List (Constraint Sig)) (c : Ctx Sig) : List (Constraint Sig) :=
  match r with
  | .substitute x t _ => eqs.map (Constraint.substituteNormal T x t)
  | _ => if unify || ({ caseEqs := eqs } : Memo Sig).caseTarget T r then addedEqs ctx c ++ eqs
      else eqs

/-- **Where the simplification leaves a state at its bound**: closed where the contradiction test
closes it, and else open with the next step's decision there. -/
@[expose] def settle (X : StateSpec registry D) (S : SearchState Sig X.T) :
    Steps Sig (Decision Sig × SearchState Sig X.T) :=
  match decideStep X S with
  | .closes p => .closed p
  | d => .open (d, cleanup S)

/-- **The simplification of a case, with at most `n` moves**, Tamarin's `simplifySystem`: the
moves of the simplification tiers, one at a time, while they cost no fuel (`Memo.freeStep`), and
where they have none and the step's move costs fuel (`paid`), the unification of the step's own
equations `eqs` (`unifyMove?`), which costs none inside the step.  Before each move it asks the
contradiction test, and closes the case where the test closes it.  Tamarin asks for one at the
start of a step only (`isFinished`, `ProofMethod.hs:508`); in that order the search no longer
proves WireGuard's `auth_resp` in reasonable time: the closing shortcut (`closingSuffix`) closes
contexts inside a step by chases no simplification move takes, which the search otherwise goes on
from.  Where it has no move left, it leaves the case open with the next step's decision there
(`decideOpen`, with the answers of the contradiction test and the simplification tiers it asked
already), which the driver hands to that step. -/
@[expose] def simplifyN (X : StateSpec registry D) (paid : Bool) :
    Nat → List (Constraint Sig) → Bool → Red Sig X.T (Decision Sig)
  | 0, _, _ => fun S => settle X S
  | n + 1, eqs, src => fun S =>
    match X.contradiction? S with
    | some p => .closed p
    | none =>
    match X.simplification? S with
    | some m =>
        if m.1.dataChecked && S.memo.freeStep S.ctx m.1 then
          (Red.apply X m *> Red.atCase fun S' =>
            simplifyN X paid n (stepEqsAfter registry.theory S.ctx m.1 false eqs S'.ctx) src) S
        else .open (decideOpen X S (some m), cleanup S)
    | none =>
        match (if paid then unifyMove? X S eqs src else none) with
        | some m =>
            (Red.apply X m *> Red.atCase fun S' =>
              simplifyN X paid n (stepEqsAfter registry.theory S.ctx m.1 true eqs S'.ctx) src) S
        | none => .open (decideOpen X S none, cleanup S)

/-- **The simplification of a case**, with as many moves as the path may still take without fuel
(`freeRunBound`), which bounds it: each move of the simplification tiers it takes extends the
path's run of moves that cost none (`Memo.step`), and none costs none once the run reaches the
bound. -/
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
variants only where the move used a source (its case added equations to the path's source-case
equations, `Memo.caseEqs`); a move that costs none, the root's simplification or the naming of a
sorted term, is followed by the moves of the simplification tiers alone. -/
@[expose] def insertMove (X : StateSpec registry D) (S : SearchState Sig X.T) (r : Reduction Sig)
    (cases : List (Supply × Ctx Sig)) : Steps Sig (Decision Sig × SearchState Sig X.T) :=
  (Red.apply X (r, cases) *> Red.atCase fun S' =>
    simplify X (!S.memo.freeStep S.ctx r)
      (if S.memo.freeStep S.ctx r then [] else addedEqs S.ctx S'.ctx)
      (S'.memo.caseEqs.length != S.memo.caseEqs.length)) S

/-- **One step** from the state `S`, Tamarin's `rankProofMethods` with `execProofMethod (SolveGoal
g)` (`ProofMethod.hs:285-311`): the decision at `S` (`decideStep`, which the step before computed
already where it left `S` open, and the driver passes on), and where it is a move, the move
followed by the simplification of each of its cases (`insertMove`). -/
@[expose] def step (X : StateSpec registry D) (S : SearchState Sig X.T)
    (d : Decision Sig := decideStep X S) : StepResult Sig (Decision Sig × SearchState Sig X.T) :=
  match d with
  | .closes p => .closed p
  | .stuck => .stuck
  | .simplification r cases | .goal r cases =>
      .move r cases (Thunk.mk fun _ => insertMove X S r cases)

/-! ### What the driver's termination reads of a step -/

/-- The move's cases, with a callee at each, unfolded. -/
theorem Red.apply_seqRight {α : Type} (X : StateSpec registry D)
    (m : Reduction Sig × List (Supply × Ctx Sig)) (k : Red Sig X.T α) (S : SearchState Sig X.T) :
    (Red.apply X m *> k) S = .reduce S.next S.ctx m.1 m.2
      (m.2.map fun c => k (X.after S m.1 (Memo.step registry D S.ctx S.memo m.1 S.next) c)) := by
  show ((Red.apply X m >>= fun _ => k) S) = _
  show (Red.apply X m S).bind (fun p => k p.2) = _
  simp only [Red.apply, Steps.bind, Steps.bindList_eq, List.map_map]
  rfl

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
theorem settle_allOpen {X : StateSpec registry D} {S : SearchState Sig X.T}
    {P : Decision Sig × SearchState Sig X.T → Prop} (h : ∀ d, P (d, S)) :
    (settle X S).AllOpen P := by
  unfold settle
  split
  · exact .closed
  · exact .open (h _)

/-- **A simplification that takes no unification takes moves that cost no fuel only**: at every case
it leaves open, the path's run of such moves is at least what it was where it started. -/
theorem simplifyN_allOpen (X : StateSpec registry D) :
    ∀ (n : Nat) (eqs : List (Constraint Sig)) (src : Bool) (S : SearchState Sig X.T),
      (simplifyN X false n eqs src S).AllOpen fun p => S.memo.freeRun ≤ p.2.memo.freeRun
  | 0, _, _, S => settle_allOpen fun _ => Nat.le_refl _
  | n + 1, eqs, src, S => by
      simp only [simplifyN]
      split
      · exact .closed
      · split
        · rename_i m _
          split
          · rename_i hf
            rw [Red.apply_seqRight]
            refine .reduce fun t ht => ?_
            obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
            simp only [Red.atCase]
            refine (simplifyN_allOpen X n _ src _).mono fun p hp => Nat.le_trans ?_ hp
            simp only [Bool.and_eq_true] at hf
            simp only [StateSpec.after, Memo.step, hf.2, ite_true]
            omega
          · exact .open (Nat.le_refl _)
        · exact .open (Nat.le_refl _)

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
    show (insertMove X S _ _).AllOpen _
    unfold insertMove runFloor
    rw [Red.apply_seqRight]
    refine .reduce fun t ht => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
    simp only [Red.atCase, simplify]
    by_cases hf : S.memo.freeStep S.ctx r = true
    · simp only [hf, Bool.not_true, ite_true]
      exact simplifyN_allOpen X _ _ _ (X.after S r (Memo.step registry D S.ctx S.memo r S.next) c)
    · simp only [hf, Bool.false_eq_true, ite_false]
      exact Steps.allOpen_of_forall (fun _ => Nat.zero_le _) _

/-- **A step's move goes down** in the measure that makes the driver a total function: in the
fuel where it costs some, and else in what is left of the run of moves that cost none
(`Memo.step_lt`). -/
theorem runFloor_lt {X : StateSpec registry D} {S : SearchState Sig X.T} {r : Reduction Sig}
    {fuel fuel' : Nat} (h : fuelAfter (S.memo.freeStep S.ctx r) fuel = some fuel')
    (c d c' d' : Nat) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (fuel', freeRunBound - runFloor X S r, c', d') (fuel, freeRunBound - S.memo.freeRun, c, d) := by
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
(`goUntil_eq`, in `Core/Search/Driver.lean`): a leaf it passes over, where the fuel ran out or one
`take` declines, is one of the plan search's leaves, in the same order. -/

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
the run of moves that cost none (`Memo.step_lt`); the moves inside a step cost none
(`step_allOpen`), and the walk goes down in the tree. -/
@[expose] def goUntil {α : Type} (X : StateSpec registry D) (take : OpenLeaf Sig → Option α)
    (budget : Option Nat) (fuel : Nat) (S : SearchState Sig X.T) (d : Decision Sig) :
    Except (OpenLeaf Sig × α)
      (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig)) × Option Nat) :=
  match hs : step X S d with
  | .closed p => .ok (.ok (Thunk.pure ⟨[], p⟩), budget)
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
  | .closed p => .ok (.ok (Thunk.pure ⟨[], p⟩), budget)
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
index). -/
@[expose] def goUntilTreeCases {α : Type} (X : StateSpec registry D)
    (take : OpenLeaf Sig → Option α) (budget : Option Nat) (fuel : Nat) (k : Nat) :
    (ts : List (Steps Sig (Decision Sig × SearchState Sig X.T))) →
      (∀ t ∈ ts, t.AllOpen fun p => k ≤ p.2.memo.freeRun) →
      Except (Nat × OpenLeaf Sig × α)
        (List (Except (List (OpenLeaf Sig)) (Thunk (FoundPlan Sig))) × Option Nat)
  | [], _ => .ok ([], budget)
  | t :: ts, h =>
      match goUntilTree X take budget (caseFuel budget fuel) k t (h t List.mem_cons_self) with
      | .error (l, a) => .error (0, l, a)
      | .ok res =>
          match goUntilTreeCases X take res.2 fuel k ts
              (fun t ht => h t (List.mem_cons_of_mem _ ht)) with
          | .error (i, l, a) => .error (i + 1, l, a)
          | .ok rest => .ok (res.1 :: rest.1, rest.2)
termination_by ts _ => (fuel, freeRunBound - k, 1, sizeOf ts)
decreasing_by
  · rcases Nat.lt_or_ge (caseFuel budget fuel) fuel with h | h
    · exact Prod.Lex.left _ _ h
    · rw [show caseFuel budget fuel = fuel from Nat.le_antisymm (caseFuel_le budget fuel) h]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
        (by simp only [List.cons.sizeOf_spec]; omega)))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
      (by simp only [List.cons.sizeOf_spec]; omega)))
end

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
@[expose] def synthPlanE (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : Except (List (OpenLeaf Sig)) (Plan Sig) :=
  (goGreedyFrom (StateSpec.none registry D) none fuel (Supply.ofCtx ctx) ctx {}).1.map fun p =>
    settleChain registry D (Supply.ofCtx ctx) ctx p.get

/-- The plan `synthPlanE` finds, if any. -/
def synthPlan? (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : Option (Plan Sig) :=
  (synthPlanE registry D fuel ctx).toOption

/-- **The search `certify` and `certify_all_traces` run** (`goUntil`), over today's state, from the
empty memo and the context's ceilings, as `synthPlanE` starts: the first leaf with no move that
`take` takes, with what it gives; else `synthPlanE`'s answer (`synthPlanUntil_eq`, in
`Core/Search/Driver.lean`). -/
@[expose] def synthPlanUntil {α : Type} (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (take : OpenLeaf Sig → Option α) (fuel : Nat) (ctx : Ctx Sig) :
    Except (OpenLeaf Sig × α) (Except (List (OpenLeaf Sig)) (Plan Sig)) :=
  let X := StateSpec.none registry D
  let S := X.start (Supply.ofCtx ctx) ctx {}
  (goUntil X take none fuel S (decideStep X S)).map
    (·.1.map fun p => settleChain registry D (Supply.ofCtx ctx) ctx p.get)

end Tamalean.Core.Refutation.Search
