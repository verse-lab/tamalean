import Tamalean.Engine.Search.SolvedForm
import Tamalean.Engine.Proof.Checker.RedundancyFresh

/-!
# The open goals of a leaf

A leaf that the search leaves open describes a trace only when nothing is left to do at it.  This
module reads what is left to do: the **open goals** of a leaf (`openGoals`), each a `Goal`.  The
solved check (`SolvedCheck.lean`) reports the first goal of each condition that reads goals.  The
search is to take its moves from the same goals, so that the search and the check read a leaf
alike.  The reader depends on neither of them.  It decides nothing about the search, and it calls
no move generator of the search except those whose reading the check already shares
(`unsuppliedOccurrences`, `saturationMove?`, and the generators of the eager moves of the
criteria).

**How the reader reads a leaf.**  It reads a context as the check does: through its expansion
(`readCtx`), after its definitions (`ctxDefs`, `resolveN`), between the classes of its slots
(`slotClasses`), with the instances of its nodes, and with the source cases of the certificate
that its path replays into (`Certificate`).  The leaf as the reader sees it is a `View`.

**The goals, by kind**, in the order the solved check tests its conditions; each reader lists
every goal of its kind, in the order the check finds them:

* **the constraint graph** (`classGoals`, `layoutGoals`): two steps of one class with two rules,
  or with two instances of one rule (the move `nodeEq` answers both), and a negated ordering that
  the leaf leaves undecided (`splitNotBefore`);
* **supplies** (`supplyGoals`): an occurrence of a fact that no step supplies
  (`unsuppliedGoals`, from `unsuppliedOccurrences`), keyed by its premise position where the
  check reads it by edges, and a fresh name that steps of two classes take or generate
  (`freshGoals`).  The search takes its moves for the occurrences from these goals
  (`Search.producerAtMoves`, `Search.supplyMoves`);
* **observed actions** (`actionGoals`): an action that the step of its slot's class does not
  log, and an action other than a `KU` or a `K` at a class without a step.  The search's last
  tier takes the origin of every action of the first kind at a slot with a rule from these goals
  (`Search.actionMoves`);
* **attacker facts** (`attackerGoals`): a `KU` or a `KD` that nothing explains, with where the
  leaf needs it (`Need`), and a chain that is open;
* **formulas** (`formulaGoals`): a conjunction, a disjunction or an existential that the leaf has
  not opened, and the next instance of a guarded universal (`saturationMove?`, read as the check
  reads it: from an empty path, with the seeded lemmas no candidates);
* **the normal forms of the criteria** (`pairingGoals`, `mergeGoals`, `orderGoals`): a pending
  eager split, merge or ordering, and a `KD` of a message variable that nothing constrains.

**What no move answers.**  The check reports four kinds in the same pass as goals of their
condition, so the reader lists them with the goals, and the check keeps its order:
* a negated action that the step of its slot's class logs (`negatedLogged`); the closer
  `openContra` closes it at a class with a step or an observed action;
* a fact that only a source case without a derivation solved (`inexact`);
* a universal guarded by `KU` or `Fresh` (`unrecordedGuard`), which no leaf that the search
  reaches has;
* a `KD` of a message variable (`kdOfVariable`), for which the search's last tier proposes only
  the moves that record where the variable comes from (`Search.provenanceMoves`); where those are
  done, no move answers it.

**What is not a goal.**  The reader does not read the check's other conditions: the equations
and the sorts (the condition on them also tests contradictions that the closers answer), the
agreement of the steps' records with their instances, and the assembly.
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The leaf as the reader reads it -/

/-- **A leaf as the reader and the check read it**, computed once: its definitions, the classes
of its slots, its steps (the class, the rule, the slot and the instance of each node), and the
variables it sorts. -/
structure View (Sig : GProtocolSignature) where
  defs : List (TermMetaId × Sig.GTermPattern)
  cls : List (Nat × Nat)
  steps : List (Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig)
  /-- The metavariables the context sorts fresh, after its definitions. -/
  fresh : List TermMetaId
  /-- The metavariables the context sorts public, after its definitions. -/
  pub : List Nat

namespace View

/-- The steps of a context with their instances: its nodes', in the order the context records
them (the certificate has them oldest first, `Certificate.withNodes`). -/
def instances (cert : Certificate Sig) : List (GLawfulProtocolRule Sig × TimeMetaId × Node Sig) :=
  cert.nodes.reverse.map fun n => (n.rule, n.slot, n)

/-- The view of a context with its certificate. -/
def of (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cert : Certificate Sig) : View Sig :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let cls := slotClasses ctx
  { defs, cls
    steps := (instances cert).map fun (lr, s, n) => (classRep cls s.val, lr, s, n)
    fresh := freshMetasR defs n ctx
    pub := publicVars defs n ctx }

variable (v : View Sig)

/-- A term after the definitions. -/
def res (p : Sig.GTermPattern) : Sig.GTermPattern := resolveN v.defs (v.defs.length + 1) p

/-- A fact after the definitions. -/
def resFact (F : GFactPattern Sig) : GFactPattern Sig := resolveFact v.defs (v.defs.length + 1) F

/-- An action after the definitions. -/
def resAct (A : GActionPattern Sig) : GActionPattern Sig :=
  resolveAct v.defs (v.defs.length + 1) A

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

/-- The premises of an instance, after the definitions. -/
def premises (R : GLawfulProtocolRule Sig) (n : Node Sig) : List (GFactPattern Sig) :=
  R.rule.premises.map fun F => v.resFact (F.subst n.inst)

/-- The conclusions of an instance, after the definitions. -/
def conclusions (R : GLawfulProtocolRule Sig) (n : Node Sig) : List (GFactPattern Sig) :=
  R.rule.conclusions.map fun F => v.resFact (F.subst n.inst)

/-- The actions of an instance, after the definitions. -/
def actions (R : GLawfulProtocolRule Sig) (n : Node Sig) : List (GActionPattern Sig) :=
  R.rule.actions.map fun A => v.resAct (A.subst n.inst)

/-- A step of the leaf concludes the fact `F`, given after the definitions. -/
def concluded (F : GFactPattern Sig) : Bool :=
  v.distinctSteps.any fun (_, R, n) => (v.conclusions R n).contains F

/-- The fresh names the steps of the leaf take, after the definitions, each with the slot of
its step. -/
def taken : List (Sig.GTermPattern × TimeMetaId) :=
  v.distinctSteps.flatMap fun (s, R, n) => (v.premises R n).filterMap fun F => match F with
    | .Fr t => some (t, s)
    | _ => none

end View

/-- The actions the context observes at the slots of the class of `#s`. -/
def loggedAt (v : View Sig) (ctx : Ctx Sig) (s : TimeMetaId) : List (GActionPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A t)) => if v.rep t == v.rep s then some A else none
    | _ => none

/-- Two instances of the rule `R` are one, after the definitions: parameter by parameter, as the
search equates two nodes (`Search.equated`, which `nodeEq` tests): one term after the
definitions, or equal modulo the theory then. -/
def sameInstance (registry : GRuleRegistry Sig) (v : View Sig) (R : GLawfulProtocolRule Sig)
    (a b : Node Sig) : Bool :=
  R.rule.params.all fun m => equated registry v.defs (v.defs.length + 1) (a.inst m) (b.inst m)

/-! ## What the source cases record -/

/-- The context records what the explanation says: the fact at its slot, and the case's
ingredient facts but those its building step logs (`FactSourceCase.exploited`), the steps it
records and its equations (`FactSourceCase.checked`).  `ctx` is read as an expansion, where the
node of the step the case builds its fact with is its record, which has the node's rule at its
slot. -/
def Explanation.recordedIn (e : Explanation Sig) (ctx : Ctx Sig) : Bool :=
  ctx.contains (.factInState e.fact e.slot) &&
    (e.case.ingredientFacts.zipIdx.all fun (G, i) =>
      e.case.exploited G || ctx.contains (.factInState G ⟨e.first + i⟩) &&
        ctx.contains (Constraint.ltIdx ⟨e.first + i⟩ e.slot)) &&
    (e.case.concluded.zipIdx.all fun (G, i) =>
      ctx.contains (.conclusionAt G (e.concludedSlot i)) &&
        ctx.contains (Constraint.ltIdx (e.concludedSlot i) e.slot)) &&
    (e.case.built.all fun n =>
      let s := e.concludedSlot e.case.concluded.length
      ctx.contains (.ruleAt n.rule s) && ctx.contains (Constraint.ltIdx s e.slot)) &&
    e.case.equations.all fun (a, b) => ctx.contains (Constraint.eqTerm a b)

/-- **A source case of the certificate that the context records concludes `F` on its way**, `F`
given after the definitions: one of the conclusions it records (`FactSourceCase.concluded`),
which the part of its derivation that makes it derives (`Explanation.steps`).  At the slot `s`,
if given: the recorded conclusion's slot is of the class of `s`. -/
def concludedOnTheWay (v : View Sig) (ctx : Ctx Sig) (cert : Certificate Sig)
    (F : GFactPattern Sig) (s : Option TimeMetaId := none) : Bool :=
  cert.explanations.any fun e => e.recordedIn ctx &&
    e.steps.any fun (G, _, t) => v.resFact G == F && s.all fun s => v.rep t == v.rep s

/-- **The instance `n` of `R` logs the action `A`**, as the search reads the actions its steps
bring (`Search.sameActionIn`): one of the rule's actions, under the instance, has `A`'s head,
and its arguments are `A`'s, each `equated` after the definitions. -/
def logsAction (registry : GRuleRegistry Sig) (v : View Sig) (R : GLawfulProtocolRule Sig)
    (n : Node Sig) (A : GActionPattern Sig) : Bool :=
  R.rule.actions.any fun P => match actionArgEquations (P.subst n.inst) A with
    | some eqs => eqs.all fun (a, b) => equated registry v.defs (v.defs.length + 1) a b
    | none => false

/-! ## How an attacker fact stands -/

/-- How an attacker fact stands at a leaf. -/
inductive Standing where
  /-- A step concludes it, a source case with a derivation solved it, or it is trivial. -/
  | settled
  /-- Nothing explains it. -/
  | unexplained
  /-- Only the source case `case`, which records no derivation, solved it. -/
  | inexact (case : String)

/-- **How the fact `F` stands**, `F` given after the definitions: a step of the leaf concludes
it, or a source case of the certificate that the context records solved it or concludes it on
its way (`concludedOnTheWay`). -/
def recordedStanding (v : View Sig) (ctx : Ctx Sig) (cert : Certificate Sig)
    (F : GFactPattern Sig) : Standing :=
  if v.concluded F || concludedOnTheWay v ctx cert F then .settled
  else
    let es := cert.explanations.filter fun e => v.resFact e.fact == F && e.recordedIn ctx
    match es.find? (·.case.derivation.isSome), es with
    | some _, _ => .settled
    | none, e :: _ => .inexact e.case.description
    | none, [] => .unexplained

/-- **How `KU r` stands**, `r` given after the definitions: as the leaf records
(`recordedStanding`), or else trivial: a public name or a variable the leaf sorts public (`pub`);
a variable it does not sort, which is a name of the attacker's own unless a step takes it; an
application of a head the criteria split (`split`: a transparent constructor, a union), whose
arguments' `KU` stand so (at most `fuel` deep).

Tamarin's `openGoals` leaves out the `KU` of a public name, of a message variable, and of a
pair, whose components' `KU` it inserts.  An application of another constructor it keeps as a
goal, which its construction rule or a `coerce` with a chain solves, and so does the check: the
leaf must have taken one of those cases. -/
def kuStanding (registry : GRuleRegistry Sig) (split : Sig.FunSym → Nat → Bool) (v : View Sig)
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

/-- **A chain is no open goal**: it has ended, an edge from its start to its end; it was unfolded,
an edge from its start into a premise of a step and the chain from that step's conclusion to its
end; or its start, the `KD` conclusion of the step at `#s` after the definitions, is a message
variable, which the leaf sorts neither fresh nor public: Tamarin's `openGoals` leaves out such a
chain, which waits until the variable has a value. -/
def chainSettled (v : View Sig) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : Bool :=
  Search.chainUnfolded ctx s k t l ||
    match v.stepAt s with
    | some (R, n) =>
        match (R.rule.conclusions[k]?).map fun C => v.resFact (C.subst n.inst) with
        | some (.KD (.metaVar m)) => !v.fresh.contains m && !v.pub.contains m.val
        | _ => false
    | none => false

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
  /-- No step supplies the occurrence of `F` at `#s`: the premise `position` of the node at `#s`,
  for a fact the check reads by edges, or none, for a fact it counts. -/
  | unsupplied (F : GFactPattern Sig) (s : TimeMetaId) (position : Option Nat)
  /-- Steps of two classes, at `#s` and at `#t`, take or generate the fresh name `n`. -/
  | freshTwice (n : Sig.GTermPattern) (s t : TimeMetaId)
  /-- The leaf observes `A` at `#s`, and the step of the slot's class does not log it; or `A` is
  a `KU` or a `K` at a class without a step that logs another action. -/
  | foreignAction (A : GActionPattern Sig) (s : TimeMetaId)
  /-- The leaf observes `A` at `#s`, a slot whose class has no step, and `A` is neither a `KU`
  nor a `K`. -/
  | actionWithoutStep (A : GActionPattern Sig) (s : TimeMetaId)
  /-- The leaf negates `A` at `#s`, and the step of the slot's class logs it, or the class has
  neither a step nor an observed action. -/
  | negatedLogged (A : GActionPattern Sig) (s : TimeMetaId)
  /-- Nothing explains `F`, which the leaf needs at `#s` as `need` says. -/
  | unexplained (F : GFactPattern Sig) (s : TimeMetaId) (need : Need)
  /-- Only the source case `case`, which records no derivation, solved `F`, which the leaf needs
  at `#s` as `need` says. -/
  | inexact (F : GFactPattern Sig) (s : TimeMetaId) (case : String) (need : Need)
  /-- The chain from conclusion `k` of `#s` to premise `l` of `#t` has not ended, was not
  unfolded, and starts at no message variable. -/
  | openChain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
  /-- The leaf has not opened the conjunction, the disjunction or the existential `φ`, or `φ` is
  `⊥`. -/
  | unopened (φ : NNFFormula Sig)
  /-- A guarded universal has a new instance: the saturation move `r` is pending. -/
  | uninstantiated (r : Reduction Sig)
  /-- The universal `φ` is guarded by `KU` or by the built-in `Fresh`. -/
  | unrecordedGuard (φ : NNFFormula Sig)
  /-- The eager split `r` is pending. -/
  | unsplit (r : Reduction Sig)
  /-- The merge `r` is pending. -/
  | unmerged (r : Reduction Sig)
  /-- The ordering `r` is pending. -/
  | unordered (r : Reduction Sig)
  /-- The leaf has `KD t` at `#s`, for a message variable `t` that nothing constrains. -/
  | kdOfVariable (t : Sig.GTermPattern) (s : TimeMetaId)

/-! ## The constraint graph -/

/-- **The steps of one class that are not one rule instance**: every pair of steps of one class
with two rules, or with two instances of one rule whose parameters are not all `equated`. -/
def classGoals (registry : GRuleRegistry Sig) (v : View Sig) : List (Goal Sig) :=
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

/-- **The occurrences that no step supplies**, one goal per occurrence of
`unsuppliedOccurrences`: by edges, one per premise position of a node of `raw` (the context of
which `ctx` is the expansion) that no edge ends at, with the position; by counting otherwise.
The reader reads no certificate here, so the search reads these goals as the check does. -/
def unsuppliedGoals (registry : GRuleRegistry Sig) (ctx raw : Ctx Sig) : List (Goal Sig) :=
  (unsuppliedOccurrences registry ctx raw).map fun (F, s, l) => Goal.unsupplied F s l

/-- **The fresh names taken twice**: the fresh names that steps of two classes take
(`View.taken`), or that two `fr` steps generate. -/
def freshGoals (v : View Sig) : List (Goal Sig) :=
  -- the fresh names the steps generate: the `Fr` an `fr` step concludes
  let generated := v.distinctSteps.flatMap fun (s, R, n) =>
    if R ≠ AttackerRules.fr Sig then [] else
    (v.conclusions R n).filterMap fun F => match F with
      | .Fr t => some (t, s)
      | _ => none
  (unorderedPairs v.taken ++ unorderedPairs generated).filterMap fun ((t, s), (u, s')) =>
    if t == u && s != s' then some (Goal.freshTwice t s s') else none

/-- **The occurrences that no step supplies, and the fresh names taken twice**
(`unsuppliedGoals`, `freshGoals`). -/
def supplyGoals (registry : GRuleRegistry Sig) (v : View Sig) (ctx raw : Ctx Sig) :
    List (Goal Sig) :=
  unsuppliedGoals registry ctx raw ++ freshGoals v

/-! ## Observed actions -/

/-- **The observed actions that the steps do not account for**, and the negated actions that
they log: an action observed at a step that no instance of its class logs (`logsAction`); a `KU`
at a class without a step that logs another action; any other action at a class without a step
(a `K t` among them: the search takes its origin, `solveAction`, whose case is the node of
`isend` that sends `t`, with its `KU t` logged before it); and a negated action that the class's
step logs, or at a class that has neither a step nor an observed action. -/
def actionGoals (registry : GRuleRegistry Sig) (v : View Sig) (ctx : Ctx Sig) : List (Goal Sig) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A s)) =>
        match v.stepAt s with
        | some _ =>
            if (v.stepsAt s).any fun (R, n) => logsAction registry v R n A then none
            else some (Goal.foreignAction A s)
        | none =>
            match A with
            | .KU _ =>
                if (loggedAt v ctx s).all fun B => v.resAct B == v.resAct A then none
                else some (.foreignAction A s)
            | _ => some (.actionWithoutStep A s)
    | .formula (.atom false (.action A s)) =>
        match v.stepAt s with
        | some (R, n) =>
            if (v.actions R n).contains (v.resAct A) then some (.negatedLogged A s) else none
        | none =>
            match loggedAt v ctx s with
            | [] => some (.negatedLogged A s)
            | Bs =>
                if Bs.any fun B => v.resAct B == v.resAct A then some (.negatedLogged A s)
                else none
    | _ => none

/-! ## Attacker facts -/

/-- The goal of the fact `F`, which the leaf needs at `#s` as `need` says, given how it stands:
none for a settled fact. -/
def standingGoal (F : GFactPattern Sig) (s : TimeMetaId) (need : Need) :
    Standing → Option (Goal Sig)
  | .settled => none
  | .unexplained => some (.unexplained F s need)
  | .inexact case => some (.inexact F s case need)

/-- **The attacker facts that nothing explains, and the open chains**: first what the context
places in a state, logs at a slot without a step, or records as a chain, in its order; then the
premises of the steps, step by step, position by position.  A `KD` premise of a step into which
the leaf has an edge or a chain is explained by it.  A fact stands as `recordedStanding` and
`kuStanding` say, with the heads that the criteria split (`D`). -/
def attackerGoals (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (cert : Certificate Sig) : List (Goal Sig) :=
  let split := fun (f : Sig.FunSym) (n : Nat) =>
    D.transparent.contains (f, n) || D.unions.contains f
  let ku := fun (t : Sig.GTermPattern) =>
    kuStanding registry split v ctx cert ensureFuel (v.res t)
  -- an edge or a chain into premise `l` of the step at `#s`
  let linked := fun (s : TimeMetaId) (l : Nat) => ctx.any fun c => match c with
    | .edge _ _ t l' | .chain _ _ t l' => l' == l && v.rep t == v.rep s
    | _ => false
  -- what the context places in a state, logs at a slot without a step, or records as a chain
  (ctx.filterMap fun c => match c with
    | .factInState (.KU t) s => standingGoal (.KU t) s .state (ku t)
    | .factInState (.KD t) s =>
        standingGoal (.KD t) s .state (recordedStanding v ctx cert (v.resFact (.KD t)))
    | .factInState (.In t) s =>
        if v.concluded (v.resFact (.In t)) then none else standingGoal (.KU t) s .received (ku t)
    | .formula (.atom true (.action (.KU t) s)) | .formula (.atom true (.action (.K t) s)) =>
        if (v.stepAt s).isSome then none else standingGoal (.KU t) s .logged (ku t)
    | .chain s k t l => if chainSettled v ctx s k t l then none else some (.openChain s k t l)
    | _ => none) ++
  -- the premises of the steps
  v.distinctSteps.flatMap fun (s, R, n) =>
    (R.rule.premises.map (·.subst n.inst)).zipIdx.filterMap fun (F, l) => match F with
      | .KU t => standingGoal F s (.premise l) (ku t)
      | .KD _ =>
          if linked s l then none
          else standingGoal F s (.premise l) (recordedStanding v ctx cert (v.resFact F))
      | .In t =>
          if v.concluded (v.resFact F) then none else standingGoal (.KU t) s (.premise l) (ku t)
      | _ => none

/-! ## Formulas -/

/-- **The formulas left to open, and the next instance**: the conjunctions, disjunctions and
existentials of the context that it has not opened (`openedIn`), and `⊥`; the universals guarded
by `KU` or `Fresh`; then the next instance of a guarded universal, which `saturationMove?` finds
as from an empty path (`{}`), without `reuseChainBound`.  The seeded lemmas `lemmas` are exempt:
they hold on every valid trace, so the check neither opens them nor instantiates them.  They are
still formulas of the leaf: an instance whose result is a seeded lemma, or one of whose
disjuncts a seeded lemma makes true, adds nothing, as the search reads it (`exempt`).  `next` is
the supply of the context. -/
def formulaGoals (registry : GRuleRegistry Sig) (lemmas : List (NNFFormula Sig))
    (ctx : Ctx Sig) (next : Supply) : List (Goal Sig) :=
  let slots := (ctx.flatMap Constraint.timeMetas).eraseDups
  -- the context without the seeded lemmas
  let own := ctx.filter fun c => match c with
    | .formula φ => !lemmas.contains φ
    | _ => true
  (own.filterMap fun c => match c with
    | .formula φ => if openedIn ctx slots φ then none else some (Goal.unopened φ)
    | _ => none) ++
  (own.filterMap fun c => match c with
    | .formula φ =>
        if !isUniversal φ then none else
        match guardedOf φ with
        | some g =>
            if g.guards.any fun (G, _) => match G with
              | .KU _ | .Fresh _ => true
              | _ => false
            then some (.unrecordedGuard φ) else none
        | none => none
    | _ => none) ++
  ((saturationMove? registry ctx {} (chainBound := false) (next := next) (exempt := lemmas)).map
    Goal.uninstantiated).toList

/-! ## The normal forms of the criteria -/

/-- **The pending eager splits** (`eagerSplitMoves`), for criteria that split transparent heads
or unions; `r` is the leaf's logged `KU` after its definitions. -/
def pairingGoals (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (r : Resolved Sig) : List (Goal Sig) :=
  if D.transparent.isEmpty && D.unions.isEmpty then [] else
  (eagerSplitMoves registry D ctx r).map Goal.unsplit

/-- **The pending merges**: those of the criteria (`mergeMoves`, `mergeLogMoves`); and, whatever
the criteria, the merge of two classes of slots without a step that log one `KU`. -/
def mergeGoals (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : List (Goal Sig) :=
  let logged := r.logged.filter fun (_, _, s) => (v.stepAt s).isNone
  (mergeMoves registry D ctx r).map Goal.unmerged ++
    (mergeLogMoves registry D ctx r).map Goal.unmerged ++
    (unorderedPairs logged).filterMap fun ((t, _, s), (t', p', s')) =>
      if t == t' && v.rep s != v.rep s' then
        some (.unmerged (if s.val < s'.val then .kuUnique p' s s' else .kuUnique p' s' s))
      else none

/-- **The pending orderings, and the `KD` of a variable**, for criteria that order deconstruction
before construction: the orderings (`kdBeforeKuMoves`, `orderLogMoves`); then every `KD` of a
message variable that nothing sorts, in a state or as a recorded conclusion. -/
def orderGoals (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : List (Goal Sig) :=
  if !D.kdBeforeKu then [] else
  (kdBeforeKuMoves registry D ctx r).map Goal.unordered ++
    (orderLogMoves registry D ctx r).map Goal.unordered ++
    ctx.filterMap fun c => match c with
      | .factInState (.KD t) s | .conclusionAt (.KD t) s =>
          match v.res t with
          | .metaVar m =>
              if v.fresh.contains m || v.pub.contains m.val then none
              else some (Goal.kdOfVariable t s)
          | _ => none
      | _ => none

/-! ## The reader -/

/-- **The open goals of the context `ctx`**, with its certificate `cert`, the criteria's data `D`
and the seeded lemmas `lemmas`, in the order the solved check tests its conditions.  The reader
reads the context through its expansion (`readCtx`), with the instances its nodes give
(`Certificate.withNodes`).  `next` is the supply of `ctx`: a leaf's as the search carried it, or
the ceilings of a context by itself. -/
def openGoals (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) : List (Goal Sig) :=
  let cert := cert.withNodes ctx
  let raw := ctx
  let ctx := readCtx ctx
  let v := View.of registry ctx cert
  let r := Resolved.of registry ctx
  classGoals registry v ++ layoutGoals v ctx ++ supplyGoals registry v ctx raw ++
    actionGoals registry v ctx ++ attackerGoals registry D v ctx cert ++
    formulaGoals registry lemmas ctx next ++ pairingGoals registry D ctx r ++
    mergeGoals registry D v ctx r ++ orderGoals registry D v ctx r

end Tamalean.Core.Refutation.SolvedForm
