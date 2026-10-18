import Tamalean.Engine.Search.SolvedForm
import Tamalean.Engine.Proof.Checker.RedundancyFresh

/-!
# Reading a leaf as the solved check reads it

The solved check (`SolvedCheck.lean`) reads a leaf through a `View`: the context through its
expansion (`readCtx`), after its definitions (`ctxDefs`, `resolveN`), between the classes of its
slots (`slotClasses`), with the instances of its nodes, and with the source cases of the
certificate that its path replays into (`Certificate`).  This module has that view and the
readers of a leaf that the check's conditions share: what the context observes at a class
(`loggedAt`), when two instances are one (`sameInstance`), what a source case records
(`Explanation.recordedIn`, `concludedOnTheWay`), whether an instance logs an action
(`logsAction`), how an attacker fact stands (`recordedStanding`, `kuStanding`), and when a chain
is no open goal (`chainSettled`).
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The leaf as the check reads it -/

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
ingredient facts, the steps it records and its equations (`FactSourceCase.materialize`).  `ctx`
is read as an expansion, where the node of the step the case builds its fact with is its record,
which has the node's rule at its slot. -/
def Explanation.recordedIn (e : Explanation Sig) (ctx : Ctx Sig) : Bool :=
  ctx.contains (.factInState e.fact e.slot) &&
    (e.case.ingredientFacts.zipIdx.all fun (G, i) =>
      ctx.contains (.factInState G ⟨e.first + i⟩) &&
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
          | .concrete (.const _) => .settled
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

end Tamalean.Core.Refutation.SolvedForm
