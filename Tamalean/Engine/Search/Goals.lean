module

public import Tamalean.Engine.Search.SolvedForm
import Tamalean.Engine.Proof.Checker.RedundancyFresh

/-!
# The open goals of a leaf

A leaf that the search leaves open describes a trace only when nothing is left to do at it.  This
module reads what is left to do: the **open goals** of a leaf (`openGoals`), each a `Goal`.  The
solved check (`SolvedCheck.lean`) reports the first goal of each condition that reads goals.  The
search is to take its moves from the same goals, so that the search and the check read a leaf
alike.  The reader depends on neither of them.  It decides nothing about the search, and it calls
no move generator of the search except those whose reading the check already shares
(`unsuppliedOccurrences`, `edgeUniqueMoves`, `saturationMove?`, and the generators of the eager
moves of the criteria).

**How the reader reads a leaf.**  It reads a context as the check does: through its expansion
(`readCtx`), after its definitions (`ctxDefs`, `resolveN`), between the classes of its slots
(`slotClasses`), and with the instances of its nodes (`Certificate`).  It reads the steps' facts in
normal form, and compares the facts it looks for with them in normal form (`View.normFact`,
`GFactPattern.normNode`): a definition put into a step's fact can build a redex the context has
nowhere.  What the steps conclude and the fresh names they take are read once per leaf
(`View.concl`, `View.taken`).  The leaf as the reader sees it is a `View`.

**The goals, by kind**, in the order the solved check tests its conditions; each reader lists
every goal of its kind, in the order the check finds them:

* **the constraint graph** (`classGoals`, `layoutGoals`): two steps of one class with two rules,
  or with two instances of one rule (the move `nodeEq` answers both), and a negated ordering that
  the leaf leaves undecided (`splitNotBefore`);
* **supplies** (`supplyGoals`): a premise position of a node that no edge ends at
  (`unsuppliedGoals`, from `unsuppliedOccurrences`), two edges that edge uniqueness makes one
  and the leaf does not (`sharedEdgeGoals`, from `edgeUniqueMoves`), and a fresh name that steps
  of two classes take or generate (`freshGoals`).  The search takes its moves for the positions
  from these goals (`Search.producerAtMoves`, `Search.supplyMoves`);
* **observed actions** (`actionGoals`): an action that the step of its slot's class does not
  log, and an action other than a `KU` or a `K` at a class without a step.  The search's last
  tier takes the origin of every action of the first kind at a slot with a rule from these goals,
  and of a `KU` or a `K` at a slot without one where the criteria merge two loggings of one `KU`
  (`Search.actionMoves`);
* **attacker facts** (`attackerGoals`): a `KU` or a `KD` that nothing explains, with where the
  leaf needs it (`Need`), and a chain that is open: one that has not ended and was not unfolded,
  and, where the criteria order deconstruction before construction, does not start at a message
  variable, which the last condition reports;
* **formulas** (`formulaGoals`): a conjunction, a disjunction or an existential that the leaf has
  not opened, and the next instance of a guarded universal (`saturationMove?`, read as the check
  reads it: from an empty path, with the seeded lemmas no candidates);
* **the normal forms of the criteria** (`pairingGoals`, `mergeGoals`, `orderGoals`): a pending
  eager split, merge or ordering, and a `KD` of a message variable that nothing constrains, in a
  state, recorded as a conclusion, or at the start of a chain.

**What no move answers.**  The check reports three kinds in the same pass as goals of their
condition, so the reader lists them with the goals, and the check keeps its order:
* a negated action that the step of its slot's class logs, or that the class observes
  (`negatedLogged`); the closer `openContra` closes it;
* a universal guarded by the built-in `Fresh` (`unrecordedGuard`), which no leaf that the search
  reaches has: the `fr` steps the construction adds in front of the leaf's steps log `Fresh`
  actions the leaf does not observe.  A universal guarded by `KU` is read like any other guarded
  universal: the trace read off a solved leaf logs a `KU` only where the leaf observes it;
* a `KD` of a message variable (`kdOfVariable`), for which the search's last tier proposes only
  the moves that record where the variable comes from (`Search.provenanceMoves`); where those are
  done, no move answers it.  At the start of a chain it is Tamarin's chain from a message
  variable, which a solved system does not have: Tamarin closes it where a `KU` of the variable
  comes before (`hasForbiddenChain`), and the variable came in through a message the attacker
  sent, whose `KU` does.

**What is not a goal.**  The reader does not read the check's other conditions: the equations
and the sorts (the condition on them also tests contradictions that the closers answer), the
agreement of the steps' records with their instances, and the trace read off the graph.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Search Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The leaf as the reader reads it -/

/-- **A leaf as the reader and the check read it**, computed once: its definitions, the classes
of its slots, its steps (the class, the rule, the slot and the instance of each node), the
variables it sorts, the carrier it reads terms under, and what the steps conclude and the fresh
names they take, read once (`concl`, `taken`). -/
structure View (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature] where
  defs : List (TermMetaId × Sig.GTermPattern)
  cls : List (Nat × Nat)
  steps : List (Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig)
  /-- The metavariables the context sorts fresh, after its definitions. -/
  fresh : List TermMetaId
  /-- The metavariables the context sorts public, after its definitions. -/
  pub : List Nat
  /-- The carrier whose normal forms the view reads terms in (`res`). -/
  theory : GTheory Sig
  /-- The conclusions of the steps, one step per class, after the definitions
  (`View.stepConclusions`). -/
  concl : List (GFactPattern Sig) := []
  /-- The fresh names the steps take, one step per class, after the definitions, each with the
  slot of its step (`View.takenNames`). -/
  taken : List (Sig.GTermPattern × TimeMetaId) := []

namespace View

/-- The steps of a context with their instances: its nodes', in the order the context records
them (the certificate has them oldest first, `Certificate.withNodes`). -/
def instances (cert : Certificate Sig) : List (GLawfulProtocolRule Sig × TimeMetaId × Node Sig) :=
  cert.nodes.reverse.map fun n => (n.rule, n.slot, n)

variable (v : View Sig)

/-- A term after the definitions. -/
def res (p : Sig.GTermPattern) : Sig.GTermPattern := resolveN v.defs (v.defs.length + 1) p

/-- A fact after the definitions. -/
def resFact (F : GFactPattern Sig) : GFactPattern Sig := resolveFact v.defs (v.defs.length + 1) F

/-- An action after the definitions. -/
def resAct (A : GActionPattern Sig) : GActionPattern Sig :=
  resolveAct v.defs (v.defs.length + 1) A

/-- **A fact after the definitions, read in normal form** (`GFactPattern.normNode`), as the view
reads a node's facts: Tamarin keeps the terms of a constraint system normal, and a definition put
into a node's fact can build a redex, `exp(?y, ~x)` with `'g'^~b` for `?y`. -/
def normFact (F : GFactPattern Sig) : GFactPattern Sig := (v.resFact F).normNode v.theory

/-- An action after the definitions, read in normal form. -/
def normAct (A : GActionPattern Sig) : GActionPattern Sig := (v.resAct A).normNode v.theory

/-- The class of a slot. -/
def rep (s : TimeMetaId) : Nat := classRep v.cls s.val

/-- The step of the class of `#s`: its first, with its instance. -/
def stepAt (s : TimeMetaId) : Option (GLawfulProtocolRule Sig × Node Sig) :=
  (v.steps.find? fun x => x.1 == v.rep s).map fun (_, R, _, n) => (R, n)

/-- The steps of the class of `#s`, each with its instance: one rule instance up to the theory,
where the condition on classes and instances holds (`sameInstance`). -/
def stepsAt (s : TimeMetaId) : List (GLawfulProtocolRule Sig × Node Sig) :=
  v.steps.filterMap fun (r, R, _, n) => if r == v.rep s then some (R, n) else none

/-- One step for each class that has one: its first, with its slot and its instance. -/
def distinctSteps : List (TimeMetaId × GLawfulProtocolRule Sig × Node Sig) :=
  (v.steps.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × Node Sig)) x =>
    match x with
    | (r, R, s, n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]) []).map (·.2)

/-- The premises of an instance, after the definitions, in normal form. -/
def premises (R : GLawfulProtocolRule Sig) (n : Node Sig) : List (GFactPattern Sig) :=
  R.rule.premises.map fun F => v.normFact (F.subst n.inst)

/-- The conclusions of an instance, after the definitions, in normal form. -/
def conclusions (R : GLawfulProtocolRule Sig) (n : Node Sig) : List (GFactPattern Sig) :=
  R.rule.conclusions.map fun F => v.normFact (F.subst n.inst)

/-- The actions of an instance, after the definitions, in normal form. -/
def actions (R : GLawfulProtocolRule Sig) (n : Node Sig) : List (GActionPattern Sig) :=
  R.rule.actions.map fun A => v.normAct (A.subst n.inst)

/-- The conclusions of the steps of the leaf, one step per class, after the definitions: what
the view reads once (`concl`). -/
def stepConclusions : List (GFactPattern Sig) :=
  v.distinctSteps.flatMap fun (_, R, n) => v.conclusions R n

/-- The fresh names the steps of the leaf take, one step per class, after the definitions, each
with the slot of its step: what the view reads once (`taken`). -/
def takenNames : List (Sig.GTermPattern × TimeMetaId) :=
  v.distinctSteps.flatMap fun (s, R, n) => (v.premises R n).filterMap fun F => match F with
    | .Fr t => some (t, s)
    | _ => none

/-- A step of the leaf concludes the fact `F`, given after the definitions: both read in normal
form. -/
def concluded (F : GFactPattern Sig) : Bool := v.concl.contains (F.normNode v.theory)

end View

/-- **The view of a context with its certificate**: what the steps conclude and the fresh names
they take are read once, here. -/
def View.of (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (cert : Certificate Sig) : View Sig :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let cls := slotClasses ctx
  let v : View Sig :=
    { defs, cls
      steps := (View.instances cert).map fun (lr, s, n) => (classRep cls s.val, lr, s, n)
      fresh := freshMetasR defs n ctx
      pub := publicVars defs n ctx
      theory := registry.theory }
  { v with concl := v.stepConclusions, taken := v.takenNames }

/-- The actions the context observes at the slots of the class of `#s`. -/
def loggedAt (v : View Sig) (ctx : Ctx Sig) (s : TimeMetaId) : List (GActionPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A t)) => if v.rep t == v.rep s then some A else none
    | _ => none

/-- Two instances of the rule `R` are one, after the definitions: parameter by parameter, as the
search equates two nodes (`Search.equated`, which `nodeEq` tests): one term after the
definitions, or equal modulo the theory then. -/
def sameInstance (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) (R : GLawfulProtocolRule Sig)
    (a b : Node Sig) : Bool :=
  R.rule.params.all fun m => equated registry v.defs (v.defs.length + 1) (a.inst m) (b.inst m)

/-- **The instance `n` of `R` logs the action `A`**, as the search reads the actions its steps
bring (`Search.sameActionIn`): one of the rule's actions, under the instance, has `A`'s head,
and its arguments are `A`'s, each `equated` after the definitions. -/
def logsAction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) (R : GLawfulProtocolRule Sig)
    (n : Node Sig) (A : GActionPattern Sig) : Bool :=
  R.rule.actions.any fun P => match actionArgEquations (P.subst n.inst) A with
    | some eqs => eqs.all fun (a, b) => equated registry v.defs (v.defs.length + 1) a b
    | none => false

/-! ## How an attacker fact stands -/

/-- How an attacker fact stands at a leaf. -/
inductive Standing where
  /-- A step concludes it, or it is trivial. -/
  | settled
  /-- Nothing explains it. -/
  | unexplained

/-- **How the fact `F` stands**, `F` given after the definitions: a step of the leaf concludes
it, or nothing explains it. -/
def recordedStanding (v : View Sig) (_ctx : Ctx Sig) (_cert : Certificate Sig)
    (F : GFactPattern Sig) : Standing :=
  if v.concluded F then .settled else .unexplained

/-- **How `KU r` stands**, `r` given after the definitions: as the leaf records
(`recordedStanding`), or else trivial: a public name or a variable the leaf sorts public (`pub`);
a variable it does not sort, which is a name of the attacker's own unless a step takes it; an
application of a head the criteria split (`split`: a transparent constructor, a union), whose
arguments' `KU` stand so (at most `fuel` deep).

Tamarin's `openGoals` leaves out the `KU` of a public name, of a message variable, and of a
pair, whose components' `KU` it inserts.  An application of another constructor it keeps as a
goal, which its construction rule or a `coerce` with a chain solves, and so does the check: the
leaf must have taken one of those cases. -/
def kuStanding (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (split : Sig.FunSym → Nat → Bool) (v : View Sig)
    (ctx : Ctx Sig) (cert : Certificate Sig) : Nat → Sig.GTermPattern → Standing
  | 0, _ => .unexplained
  | fuel + 1, r =>
      match recordedStanding v ctx cert (.KU r) with
      | .settled => .settled
      | recorded =>
          match r with
          | .const _ => .settled
          | .metaVar m =>
              if v.pub.contains m.val then .settled
              else if v.fresh.contains m || v.taken.any (·.1 == r) then recorded
              else .settled
          | .func f args =>
              if split f args.length &&
                  registry.rules.any (fun R => R.rule = AttackerRules.kuApplyRule Sig f) &&
                  args.all (fun a => kuStanding registry split v ctx cert fuel a matches .settled)
              then .settled else recorded
          | _ => recorded

/-- **The term of the `KD` conclusion a chain starts at**, by position: conclusion `k` of the step
of the class of `#s`, under its instance, before the definitions. -/
def chainStartTerm? (v : View Sig) (s : TimeMetaId) (k : Nat) : Option Sig.GTermPattern :=
  (v.stepAt s).bind fun (R, n) =>
    match (R.rule.conclusions[k]?).map (fun C => C.subst n.inst) with
    | some (GFactPattern.KD t) => some t
    | _ => none

/-- **`t` is a message variable that nothing constrains**, after the definitions: the leaf sorts
it neither fresh nor public. -/
def View.unconstrained (v : View Sig) (t : Sig.GTermPattern) : Bool :=
  match v.res t with
  | .metaVar m => !v.fresh.contains m && !v.pub.contains m.val
  | _ => false

/-- **The chain from conclusion `k` of `#s` starts at a message variable**: the term of the `KD`
it starts at (`chainStartTerm?`), where that term is a variable nothing constrains.  Tamarin's
`openGoals` leaves out such a chain, and a solved system has none: Tamarin's forbidden chain from
a message variable (`hasForbiddenChain`) closes it where a `KU` of the variable comes before. -/
def chainWaits (v : View Sig) (s : TimeMetaId) (k : Nat) : Option Sig.GTermPattern :=
  (chainStartTerm? v s k).filter v.unconstrained

/-- **A chain is no open goal of the attacker facts**: it has ended, an edge from its start to its
end; or it was unfolded, an edge from its start into a premise of a step and the chain from that
step's conclusion to its end.  Where the criteria order deconstruction before construction
(`kdBeforeKu`), a chain that starts at a message variable (`chainWaits`) is none either: the
last condition of the check reports its start as a `KD` of a message variable (`orderGoals`). -/
def chainSettled (kdBeforeKu : Bool) (v : View Sig) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat)
    (t : TimeMetaId) (l : Nat) : Bool :=
  Search.chainUnfolded ctx s k t l || kdBeforeKu && (chainWaits v s k).isSome

/-- The formula is a universal. -/
def isUniversal : NNFFormula Sig → Bool
  | .allM _ _ _ | .allT _ _ => true
  | _ => false

/-! ## Goals -/

/-- **Where a leaf needs an attacker fact.** -/
inductive Need where
  /-- The leaf places the fact in the state at the slot. -/
  | state
  /-- The leaf places an `In` in the state at the slot, and no step concludes it: the attacker
  must know what is received there. -/
  | received
  /-- The leaf logs the `KU`, or the `K` of a sending step, at a slot whose class has no step. -/
  | logged
  /-- The step at the slot has the fact as its premise `l`. -/
  | premise (l : Nat)
  deriving BEq, Repr

/-- **An open goal of a leaf**: one thing the leaf lacks to describe a trace, with what the
reader keys it by. -/
inductive Goal (Sig : GProtocolSignature) where
  /-- The slots `#s` and `#t` are one step, with the rules `R` and `R'`. -/
  | twoRules (R R' : GLawfulProtocolRule Sig) (s t : TimeMetaId)
  /-- The slots `#s` and `#t` are one step, with two instances of `R` whose parameters are not
  all `equated`. -/
  | twoInstances (R : GLawfulProtocolRule Sig) (s t : TimeMetaId)
  /-- The negated ordering `¬(#i < #j)` is undecided. -/
  | notBefore (i j : TimeMetaId)
  /-- No edge ends at the premise `F` at `position` of the node at `#s`. -/
  | unsupplied (F : GFactPattern Sig) (s : TimeMetaId) (position : Nat)
  /-- The edges `e₁` and `e₂` are one by edge uniqueness, and the leaf does not identify them:
  two edges into one premise from two conclusions, or two edges out of one linear conclusion
  into two premises. -/
  | sharedEdge (e₁ e₂ : EdgePos)
  /-- Steps of two classes, at `#s` and at `#t`, take or generate the fresh name `n`. -/
  | freshTwice (n : Sig.GTermPattern) (s t : TimeMetaId)
  /-- The leaf observes `A` at `#s`, and the step of the slot's class does not log it; or `A` is
  a `KU` or a `K` at a class without a step that logs another action. -/
  | foreignAction (A : GActionPattern Sig) (s : TimeMetaId)
  /-- The leaf observes `A` at `#s`, a slot whose class has no step, and `A` is neither a `KU`
  nor a `K`. -/
  | actionWithoutStep (A : GActionPattern Sig) (s : TimeMetaId)
  /-- The leaf negates `A` at `#s`, and the step of the slot's class logs it, or the class
  observes it. -/
  | negatedLogged (A : GActionPattern Sig) (s : TimeMetaId)
  /-- Nothing explains `F`, which the leaf needs at `#s` as `need` says. -/
  | unexplained (F : GFactPattern Sig) (s : TimeMetaId) (need : Need)
  /-- The chain from conclusion `k` of `#s` to premise `l` of `#t` has not ended and was not
  unfolded (`chainSettled`). -/
  | openChain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
  /-- The leaf has not opened the conjunction, the disjunction or the existential `φ`, or `φ` is
  `⊥`. -/
  | unopened (φ : NNFFormula Sig)
  /-- A guarded universal has a new instance: the saturation move `r` is pending. -/
  | uninstantiated (r : Reduction Sig)
  /-- The universal `φ` is guarded by the built-in `Fresh`. -/
  | unrecordedGuard (φ : NNFFormula Sig)
  /-- The eager split `r` is pending. -/
  | unsplit (r : Reduction Sig)
  /-- The merge `r` is pending. -/
  | unmerged (r : Reduction Sig)
  /-- The ordering `r` is pending. -/
  | unordered (r : Reduction Sig)
  /-- The leaf has `KD t` at `#s`, for a message variable `t` that nothing constrains: in a state,
  as a node's conclusion, or at the start of a chain from conclusion `k` of `#s`. -/
  | kdOfVariable (t : Sig.GTermPattern) (s : TimeMetaId)

/-! ## The constraint graph -/

/-- **The steps of one class that are not one rule instance**: every pair of steps of one class
with two rules, or with two instances of one rule whose parameters are not all `equated`. -/
def classGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) : List (Goal Sig) :=
  (unorderedPairs v.steps).filterMap fun ((r₁, R₁, s₁, n₁), (r₂, R₂, s₂, n₂)) =>
    if r₁ != r₂ then none
    else if R₁ ≠ R₂ then some (Goal.twoRules R₁ R₂ s₁ s₂)
    else if sameInstance registry v R₁ n₁ n₂ then none
    else some (.twoInstances R₁ s₁ s₂)

/-- **The negated orderings that the leaf leaves undecided**: the slots are two classes, and the
context orders neither before the other (`before`). -/
def layoutGoals (v : View Sig) (ctx : Ctx Sig) : List (Goal Sig) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom false (.tLt i j)) =>
        if v.rep i == v.rep j || before ctx j i || before ctx i j then none
        else some (Goal.notBefore i j)
    | _ => none

/-! ## Supplies -/

/-- **The premise positions that no step supplies**, one goal per position of
`unsuppliedOccurrences`: a premise of a node of `raw`, the context with its nodes, that the check
reads by its edge and that no edge ends at.  The reader reads no certificate here, so the search
reads these goals as the check does. -/
def unsuppliedGoals (raw : Ctx Sig) : List (Goal Sig) :=
  (unsuppliedOccurrences raw).map fun (F, s, l) => Goal.unsupplied F s l

/-- **The edges that edge uniqueness makes one and the leaf does not**, one goal per pending move
of `edgeUniqueMoves` on `raw`, the context with its nodes: two edges into one premise from two
conclusions, or two edges out of one linear conclusion into two premises.  Tamarin enforces edge
uniqueness in its simplifier (`enforceEdgeUniqueness`), so its solved systems have no such
pair. -/
def sharedEdgeGoals (raw : Ctx Sig) : List (Goal Sig) :=
  (edgeUniqueMoves raw).filterMap fun r => match r with
    | .edgeUnique e₁ e₂ => some (Goal.sharedEdge e₁ e₂)
    | _ => none

/-- **The fresh names taken twice**: the fresh names that steps of two classes take
(`View.taken`), or that two `fr` steps generate. -/
def freshGoals (v : View Sig) : List (Goal Sig) :=
  -- the fresh names the steps generate: the `Fr` an `fr` step concludes
  let generated := v.distinctSteps.flatMap fun (s, R, n) =>
    if R ≠ TextbookAttacker.fr Sig then [] else
    (v.conclusions R n).filterMap fun F => match F with
      | .Fr t => some (t, s)
      | _ => none
  (unorderedPairs v.taken ++ unorderedPairs generated).filterMap fun ((t, s), (u, s')) =>
    if t == u && s != s' then some (Goal.freshTwice t s s') else none

/-- **The premise positions that no step supplies, the edges that edge uniqueness makes one, and
the fresh names taken twice** (`unsuppliedGoals`, `sharedEdgeGoals`, `freshGoals`). -/
def supplyGoals (v : View Sig) (raw : Ctx Sig) : List (Goal Sig) :=
  unsuppliedGoals raw ++ sharedEdgeGoals raw ++ freshGoals v

/-! ## Observed actions -/

/-- **The observed actions that the steps do not account for**, and the negated actions that
they log: an action observed at a step that no instance of its class logs (`logsAction`); a `KU`
at a class without a step that logs another action; any other action at a class without a step
(a `K t` among them: the search takes its origin, `solveAction`, whose case is the node of
`isend` that sends `t`, with its `KU t` logged before it); and a negated action that the class's
step logs, or that the class observes.  A negated action at a class with neither a step nor an
observed action is no goal: the construction gives the class a dummy `fr` of a name of its own
(`dummyStep`), which logs no action of the leaf, and a solved system of Tamarin has no goal
there. -/
def actionGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) (ctx : Ctx Sig) : List (Goal Sig) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A s)) =>
        match v.stepAt s with
        | some _ =>
            if (v.stepsAt s).any fun (R, n) => logsAction registry v R n A then none
            else some (Goal.foreignAction A s)
        | none =>
            match A with
            | .KU _ =>
                if (loggedAt v ctx s).all fun B => v.normAct B == v.normAct A then none
                else some (.foreignAction A s)
            | _ => some (.actionWithoutStep A s)
    | .formula (.atom false (.action A s)) =>
        match v.stepAt s with
        | some (R, n) =>
            if (v.actions R n).contains (v.normAct A) then some (.negatedLogged A s) else none
        | none =>
            if (loggedAt v ctx s).any fun B => v.normAct B == v.normAct A then
              some (.negatedLogged A s)
            else none
    | _ => none

/-! ## Attacker facts -/

/-- The goal of the fact `F`, which the leaf needs at `#s` as `need` says, given how it stands:
none for a settled fact. -/
def standingGoal (F : GFactPattern Sig) (s : TimeMetaId) (need : Need) :
    Standing → Option (Goal Sig)
  | .settled => none
  | .unexplained => some (.unexplained F s need)

/-- **The attacker facts that nothing explains, and the open chains**: first what the context
places in a state, logs at a slot without a step, or records as a chain, in its order; then the
premises of the steps, step by step, position by position.  A `KD` premise of a step is
explained only by an edge or a chain into it, as in Tamarin, where a `KD` premise is solved by a
chain: that a step of the leaf concludes the `KD` somewhere does not order that step before the
premise.  So the `coerce` that deconstruction before construction puts at a logged `KU`
(`coerceAtSlot`) leaves its premise a goal, which the search solves by its chain, and the merges
identify the chain's last step with the step that concludes the `KD`.  Any other fact stands as
`recordedStanding` and `kuStanding` say, with the heads that the criteria split (`D`). -/
def attackerGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
    (whole : Ctx Sig) (cert : Certificate Sig) : List (Goal Sig) :=
  let ctx := readCtx whole
  let split := fun (f : Sig.FunSym) (n : Nat) =>
    D.transparent.contains (f, n) || D.unions.contains f
  let ku := fun (t : Sig.GTermPattern) =>
    kuStanding registry split v ctx cert ensureFuel (v.res t)
  -- an edge or a chain into premise `l` of the step at `#s`
  let linked := fun (s : TimeMetaId) (l : Nat) => ctx.any fun c => match c with
    | .edge _ _ t l' | .chain _ _ t l' => l' == l && v.rep t == v.rep s
    | _ => false
  -- what the context places in a state (the premises of its nodes), logs at a slot without a
  -- step, or records as a chain
  (whole.flatMap fun c => match c with
    | .node s n => n.premises.filterMap fun F => match F with
        | .KU t => standingGoal (.KU t) s .state (ku t)
        | .KD t => standingGoal (.KD t) s .state (recordedStanding v ctx cert (v.resFact (.KD t)))
        | .In t =>
            if v.concluded (v.resFact (.In t)) then none
            else standingGoal (.KU t) s .received (ku t)
        | _ => none
    | .formula (.atom true (.action (.KU t) s)) | .formula (.atom true (.action (.K t) s)) =>
        (if (v.stepAt s).isSome then none else standingGoal (.KU t) s .logged (ku t)).toList
    | .chain s k t l =>
        (if chainSettled D.kdBeforeKu v ctx s k t l then none else some (.openChain s k t l)).toList
    | _ => []) ++
  -- the premises of the steps
  v.distinctSteps.flatMap fun (s, R, n) =>
    (R.rule.premises.map (·.subst n.inst)).zipIdx.filterMap fun (F, l) => match F with
      | .KU t => standingGoal F s (.premise l) (ku t)
      | .KD _ => if linked s l then none else some (.unexplained F s (.premise l))
      | .In t =>
          if v.concluded (v.resFact F) then none else standingGoal (.KU t) s (.premise l) (ku t)
      | _ => none

/-! ## Formulas -/

/-- **The formulas left to open, and the next instance**: the conjunctions, disjunctions and
existentials of the context that it has not opened (`openedIn`), and `⊥`; the universals guarded
by the built-in `Fresh`; then the next instance of a guarded universal, which `saturationMove?`
finds as from an empty path (`{}`), without `reuseChainBound`.  The seeded lemmas `lemmas` are exempt:
they hold on every valid trace, so the check neither opens them nor instantiates them.  They are
still formulas of the leaf: an instance whose result is a seeded lemma, or one of whose
disjuncts a seeded lemma makes true, adds nothing, as the search reads it (`exempt`).  `next` is
the supply of the context. -/
def formulaGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (lemmas : List (NNFFormula Sig))
    (ctx : Ctx Sig) (next : Supply) : List (Goal Sig) :=
  let slots := (ctx.flatMap Constraint.timeMetas).eraseDups
  -- the context without the seeded lemmas
  let own := ctx.filter fun c => match c with
    | .formula φ => !lemmas.contains φ
    | _ => true
  (own.filterMap fun c => match c with
    | .formula φ =>
        if openedIn registry.theory ctx slots φ then none else some (Goal.unopened φ)
    | _ => none) ++
  (own.filterMap fun c => match c with
    | .formula φ =>
        if !isUniversal φ then none else
        match guardedOf φ with
        | some g =>
            if g.guards.any fun (G, _) => match G with
              | .Fresh _ => true
              | _ => false
            then some (.unrecordedGuard φ) else none
        | none => none
    | _ => none) ++
  ((saturationMove? registry ctx {} (chainBound := false) (next := next) (exempt := lemmas)).map
    Goal.uninstantiated).toList

/-! ## The normal forms of the criteria -/

/-- **The pending eager splits** (`eagerSplitMoves`), for criteria that split transparent heads
or unions; `r` is the leaf's logged `KU` after its definitions. -/
def pairingGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (r : Resolved Sig) : List (Goal Sig) :=
  if D.transparent.isEmpty && D.unions.isEmpty then [] else
  (eagerSplitMoves registry D ctx r).map Goal.unsplit

/-- **The pending merges**: those of the criteria (`mergeMoves`); and, whatever
the criteria, the merge of two classes of slots without a step that log one `KU`.  It is given the
context itself, whose nodes the merges of `KD` read. -/
def mergeGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : List (Goal Sig) :=
  let logged := r.loggedN.filter fun (_, _, s) => (v.stepAt s).isNone
  (mergeMoves registry D ctx r).map Goal.unmerged ++
    (unorderedPairs logged).filterMap fun ((t, _, s), (t', p', s')) =>
      if t == t' && v.rep s != v.rep s' then
        some (.unmerged (if s.val < s'.val then .kuUnique p' s s' else .kuUnique p' s' s))
      else none

/-- **The goal of a `KD` of a message variable that nothing sorts**, at `#s`: of a fact `KD t`
whose term resolves to a metavariable neither fresh nor public. -/
def kdOfVariableGoal (v : View Sig) (F : GFactPattern Sig) (s : TimeMetaId) : Option (Goal Sig) :=
  match F with
  | .KD t =>
      match v.res t with
      | .metaVar m =>
          if v.fresh.contains m || v.pub.contains m.val then none
          else some (.kdOfVariable t s)
      | _ => none
  | _ => none

/-- **The `KD` of message variables that nothing sorts** (`kdOfVariableGoal`): in a state (a
premise of a node), or as a conclusion of a node, whatever its rule, in the context's order. -/
def kdOfVariableGoals (v : View Sig) (ctx : Ctx Sig) : List (Goal Sig) :=
  ctx.flatMap fun c => match c with
    | .node s n => n.premises.filterMap (kdOfVariableGoal v · s) ++
        n.conclusions.filterMap (kdOfVariableGoal v · s)
    | _ => []

/-- **The pending orderings, and the `KD` of a variable**, for criteria that order deconstruction
before construction: the orderings (`kdBeforeKuMoves`); then every `KD` of a message variable that
nothing sorts, in a state or as a conclusion (`kdOfVariableGoals`); then every chain that
starts at a message variable (`chainWaits`), its start read by position.  It is given the context
itself, and reads its expansion (`readCtx`), and its nodes. -/
def orderGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : List (Goal Sig) :=
  if !D.kdBeforeKu then [] else
  let rc := readCtx ctx
  (kdBeforeKuMoves registry D ctx r).map Goal.unordered ++ kdOfVariableGoals v ctx ++
    rc.filterMap fun c => match c with
      | .chain s k _ _ => (chainWaits v s k).map (Goal.kdOfVariable · s)
      | _ => none

/-! ## The reader -/

/-- **The open goals of the context `ctx`**, with its certificate `cert`, the criteria's data `D`
and the seeded lemmas `lemmas`, in the order the solved check tests its conditions.  The reader
reads the context through its expansion (`readCtx`), with the instances its nodes give
(`Certificate.withNodes`).  `next` is the supply of `ctx`: a leaf's as the search carried it, or
the ceilings of a context by itself. -/
def openGoals (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) : List (Goal Sig) :=
  let cert := cert.withNodes ctx
  let raw := ctx
  let ctx := readCtx ctx
  let v := View.of registry ctx cert
  let r := Resolved.of registry ctx
  classGoals registry v ++ layoutGoals v ctx ++ supplyGoals v raw ++
    actionGoals registry v ctx ++ attackerGoals registry D v raw cert ++
    formulaGoals registry lemmas ctx next ++ pairingGoals registry D ctx r ++
    mergeGoals registry D v raw r ++ orderGoals registry D v raw r

end Tamalean.Engine.Refutation.SolvedForm
