import Tamalean.Engine.Search.SolvedForm
import Tamalean.Engine.Proof.Checker.RedundancyFresh

/-!
# The solved check: when an open leaf describes a trace

A search that fails ends in leaves it could not close, and a trace is built from a leaf
(`SolvedForm.lean`).  This module says when a leaf is **solved**: when it describes a
non-redundant trace that the construction builds.  `firstFailure` tests the conditions below on
a leaf's context and its certificate, in order, and returns the first that fails, as data
(`Failure`); `solvedB` says that none does.  Both are total and structural, and decide nothing
about the search: the dead-end reports are built on them (`SearchGoals.lean`), and so are two
theorems, that a solved leaf yields an attack, a valid non-redundant trace that realizes it, and
that a leaf that is neither solved nor closed has a move the search takes.  Nothing is proved
here.  The theorems are stated in `Tamalean/Core/Search/Completeness.lean`, over the leaves the
search reaches, each proved from hypotheses, one for each gap that remains (`SolvedGaps`,
`ProgressGaps`).  Of the first, the last step is proved (`Builtin.realized_of_realizesB`,
`SolvedFormSound.lean`): the trace the construction builds, if it replays, generates each fresh
name once, passes the criteria and realizes the context under the valuations the construction
records, is such a trace.  That it does so on every solved leaf is what the gaps of the first
leave open.

Tamarin calls a constraint system solved when no constraint-reduction rule applies to it and it
has no open goal (`openGoals`, `Theory/Constraint/Solver/Goals.hs`; the contradictions of
`Contradictions.hs` aside).  A context here keeps its equations and its slot equalities instead
of substituting them, has an edge into some premises only (those a reduction solved by their
position), and does not name the source case that solved a fact.
So the conditions read the context **after its definitions** (`ctxDefs`, `resolveN`) and
**between the classes of its slots** (`slotClasses`), and take the instances and the source
cases from the leaf's **certificate** (`SolvedForm.Certificate`), which they validate against the
context: a wrong certificate fails a condition.

**Nodes.**  The conditions read a context through its expansion (`readCtx`, `Ctx.expand`), as the
search does: a step a node records (`Constraint.node`) is read as a step recorded loosely, its
rule, side conditions, actions, premises and conclusions, and its instance is the node's
(`Certificate.withNodes`).

**The instances of one step.**  Two steps a leaf identifies are one step of a trace, and Tamarin
equates their rule instances, fact by fact in the rule's order (`solveRuleEqs`).  The search
equates two nodes of one step parameter by parameter (`Reduction.nodeEq`), and two steps recorded
loosely where the rule has a single pattern for a fact (`Reduction.instanceEq`); the
construction equates the rest, parameter by parameter (`instanceEquations`).  The conditions read
the context as the construction does, with these equations: two instances they make one are one,
and a condition that fails only once they are one fails.

**The conditions**, in the order they are tested (each later one assumes the earlier ones), with
Tamarin's counterpart:

1. **Equations and sorts.**  An equation of the context has equal sides after its definitions,
   and a negated one different sides (`Search.equated`); a sort condition is met by what its
   term resolves to; and the instance of an irreducible pattern (`Constraint.irreducible`),
   under the values its variables resolve to, is a normal form.  Tamarin: the equation store is solved (`S_≈`), no negated equation is
   false (`S_{¬,≈}`), and unification is sorted.
2. **Classes and instances.**  No negated equality of two slots of one class; the steps of a
   class have one rule, and one instance of it, once their instances are equated parameter by
   parameter: equal as the search equates two nodes (`Search.equated`), which, where the
   carrier compares open terms, is modulo the theory.  Tamarin: time-point equalities are
   substituted (`S_≐`, `S_{¬,≐}`), and a node has one rule instance (`U_lbl`:
   `solveRuleEqs`).
3. **The layout.**  The order the construction lays the classes out in (`layoutOrder`) follows
   every ordering of the context; every negated ordering is decided, by its slots being one
   class or by the context's orderings (`before`); and no slot lies between two the context says
   no step lies between.  Tamarin: no cycle (the contradiction `Cyclic`), and `S_{¬,⋖}`.
   The last has no counterpart: Tamarin solves a `KU` action at its own node.
4. **The steps' instances.**  Every step has an instance (the certificate's, or the one its
   actions give) of a rule of the registry; every premise, conclusion and state fact the context
   records at a step is one of an instance's of its class, after the definitions, and a
   conclusion at a slot without a step is one that a source case's derivation makes there
   (`concludedOnTheWay`); and the instance meets its rule's side conditions, and its actions,
   and those of its premises that a step must conclude, are recorded at the step.  Tamarin: a
   node is a rule instance, and its premises and actions are goals.
5. **Supplies.**  Every premise of a linear protocol fact of a node has an edge into it, and
   every other occurrence of a protocol fact or an output has a step that concludes it
   (`Search.unsuppliedOccurrences`: by counting, a linear fact needs as many steps that conclude
   it as steps that consume it); and a fresh name is generated by one step and taken by one
   step, once.  Tamarin: a premise goal is solved by an edge (`DG2_2`), a linear conclusion has
   one outgoing edge (`DG2` and `DG3`, `enforceEdgeUniqueness`), and a fresh name one `Fresh`
   node (`DG4`, `enforceNodeUniqueness`).  Where the leaf has no edge, this is weaker than
   Tamarin's: the construction's layout finds the matching, and is blocked where there is
   none.
6. **Observed actions.**  An action observed at a step is one an instance of its class logs,
   its arguments equal as the search reads a step's own actions (`Search.sameActionIn`); at a
   slot without a step it is a `KU`, which a step of the attacker's derivation logs, or the `K` of
   the sending step an `In` premise stands for, and the only action there.  A negated action is
   not one its slot's step logs.  Tamarin: `S_@`, `S_{¬,@}`.
7. **Attacker facts.**  Every `KU` and `KD` the leaf needs (in a state, as a premise of a step,
   logged at a slot without a step, or for an `In` premise no step concludes) is concluded by a
   step of the leaf, or solved by a source case of the certificate that records a derivation,
   or concluded on the way by one (a step it records, `FactSourceCase.concluded`), or, for `KU`,
   trivial: a public name, a message variable that nothing constrains, or an
   application of a head the criteria split (a transparent constructor, a union) whose
   arguments' `KU` stand so; a `KD` premise of a step into which the leaf has an edge or a chain
   is explained by it.  Every chain between two positions (`Constraint.chain`) has ended (the
   edge from its start to its end), was unfolded (an edge from its start into a step, and the
   chain from that step), or starts at a message variable after the definitions, which it waits
   at; otherwise it is open (`openChainAt`).  Tamarin: no open `KU` goal (`openGoals`, which
   leaves out the first two, and a pair, whose components' `KU` it inserts) and no open chain
   (a chain from a message variable is none).  An application of another constructor is a goal,
   which a step of its construction rule, or a `coerce` with a chain, solves, as in Tamarin.  A
   fact solved only by a case without a derivation is `inexact`: the leaf is unverifiable there.
   A chain between two terms (`Constraint.kdChain`) fails the condition as it stands
   (`openChain`): the search does not unfold such chains, and the condition under which one is
   solved is not stated.
8. **Formulas.**  A conjunction has both parts in the context, a disjunction one, an
   existential an instance; and no guarded universal has a new instance at a match of its guards
   (`Search.saturationMove?`, from an empty path).  The seeded lemmas are exempt: they hold on
   every valid trace.  Tamarin: `S_∧`, `S_∨`, `S_∃`, `S_∀`; Tamarin saturates its reuse lemmas
   too, which a model does not need.  A universal guarded by `KU`, or by the built-in `Fresh`,
   is not decided: the steps the construction adds log these actions, and the leaf does not
   record them.  Such a leaf fails here.
9. **Pairing.**  No recorded `coerce` of an application of a transparent constructor, and every
   `KU` of one is logged and split (`Search.eagerSplitMoves`).  Tamarin: `N2` (`illegalCoerce`,
   `insertAction`).  For criteria with union elements, the same moves split every logged `KU` of
   a union on its elements, as Tamarin's `insertAction` does; the criterion itself, that the
   elements of a union are known before it, is not tested here.
10. **Fresh names.**  No `KD` in a state, or recorded as a step's conclusion, of a term no
    instance of which has a fresh name (`kdFreshShape`).  Tamarin: `hasForbiddenKD`.
11. **Merges.**  No two slots log one `KU`, or conclude one `KD`, that the context does not
    identify (`Search.mergeMoves`, `Search.mergeLogMoves`).  Tamarin: `N5`.  Two slots without a
    step that log one `KU` fail it whatever the criteria: the construction derives a message
    once.
12. **Deconstruction before construction.**  Every `KD` of a term is ordered before every
    logging of its `KU`, which is a `coerce` (`Search.kdBeforeKuMoves`), and the `KU` of a
    message whose `KD` a step concludes is logged for that (`Search.orderLogMoves`); and no `KD`
    of a message variable that nothing constrains: such a variable is a name of the attacker's
    own, whose `KU` comes first.  Tamarin: `N6`, and the forbidden chain from a message variable
    (`hasForbiddenChain`).
13. **The assembly.**  The construction runs (`SolvedForm.buildFrom`): the layout ends, every
    step fires, and every derivation the source cases record exists at the leaf's instance.
    Tamarin has no counterpart: its solved systems contain every node.

The four conditions of the criteria are tested for the criteria the data `D` names; with the
data of no criteria (`certify_all_traces`) only the last sentence of the one on merges is left
of them.

**Where the check is stricter than the construction.**  The construction also builds a trace
from a leaf the check rejects: it inserts a step for a `Fresh` action at a slot without one, and
it derives a `KU` of a term without a fresh name from public names whatever the leaf records for
it.

**What the check does not test.**  That no closer of the checker fires: a solved leaf has a
trace, so none does.  And the fragment the theorems are stated for (`Search.SolvedCheckFragment`:
a model without an equational builtin, the four built-in criteria, sources that record
derivations, a lemma without a `KU` guard): outside it the conditions are tested as they are,
and a report says which of these a leaf is outside of (`Search.scopeNotes`).
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## Failures -/

/-- **Why a leaf is not solved**: one constructor for each way a condition of the solved check
fails, with what a report names. -/
inductive Failure (Sig : GProtocolSignature) where
  /-- The leaf's path does not replay (`why`): there is no certificate to check it with. -/
  | noCertificate (why : String)
  /-- Equations and sorts: the equation `l = r` has different sides after the definitions. -/
  | equation (l r : Sig.GTermPattern)
  /-- Equations and sorts: the negated equation `l ≠ r` has equal sides after the definitions. -/
  | disequation (l r : Sig.GTermPattern)
  /-- Equations and sorts: what the term of the sort condition `c` resolves to is not of its
  sort. -/
  | sort (c : GTermCondition Sig.toGTermSignature)
  /-- Equations and sorts: the instance of the irreducible pattern `p` is not a normal form,
  under the values its variables resolve to, normalized, with a name of its own for each
  variable the definitions leave open. -/
  | reducible (p : Sig.GTermPattern)
  /-- Classes and instances: the context negates the equality of `#a` and `#b`, two slots of
  one class. -/
  | sameSlot (a b : TimeMetaId)
  /-- Classes and instances: `#s` and `#t` are one step, with the rules `R` and `R'`. -/
  | twoRules (R R' : GLawfulProtocolRule Sig) (s t : TimeMetaId)
  /-- Classes and instances: `#s` and `#t` are one step, with two instances of `R`, which the
  equations between the instances of one step (`instanceEquations`) do not make one. -/
  | twoInstances (R : GLawfulProtocolRule Sig) (s t : TimeMetaId)
  /-- The layout: the context orders the class of slot `a` before that of slot `b`, and the
  layout does not: its orderings have a cycle. -/
  | cycle (a b : Nat)
  /-- The layout: the negated ordering `¬(#i < #j)` is undecided, or refuted by the context. -/
  | notBefore (i j : TimeMetaId)
  /-- The layout: a slot lies between `#a` and `#b`, between which no step lies. -/
  | between (a b : TimeMetaId)
  /-- The steps' instances: the step of `R` at `#s` has no instance, or `R` is no rule of the
  registry. -/
  | noInstance (R : GLawfulProtocolRule Sig) (s : TimeMetaId)
  /-- The steps' instances: the constraint `c` is at a step whose instance does not have it (a
  premise, a conclusion or a state fact), or at a slot without a step (a premise or a
  conclusion). -/
  | notOfStep (c : Constraint Sig)
  /-- The steps' instances: the instance of the step at `#s` has the action `A`, or the premise
  `F`, which the context does not record there. -/
  | unrecorded (s : TimeMetaId) (A : Option (GActionPattern Sig)) (F : Option (GFactPattern Sig))
  /-- Supplies: no step supplies the occurrence of `F` at `#s`. -/
  | unsupplied (F : GFactPattern Sig) (s : TimeMetaId)
  /-- Supplies: the fresh name `n` is taken at `#s` and at `#t`, two steps or two premises of
  one, or generated at both. -/
  | freshTwice (n : Sig.GTermPattern) (s t : TimeMetaId)
  /-- Observed actions: `A` is observed at `#s`, whose step does not log it. -/
  | foreignAction (A : GActionPattern Sig) (s : TimeMetaId)
  /-- Observed actions: `A` is observed at `#s`, a slot without a step, and is neither a `KU`
  nor the `K` of a sending step. -/
  | actionWithoutStep (A : GActionPattern Sig) (s : TimeMetaId)
  /-- Observed actions: the context negates `A` at `#s`, whose step logs it, or which has no
  step whose label the leaf fixes. -/
  | negatedLogged (A : GActionPattern Sig) (s : TimeMetaId)
  /-- Attacker facts: nothing explains `F`, needed at `#s`. -/
  | unexplained (F : GFactPattern Sig) (s : TimeMetaId)
  /-- Attacker facts: `F`, needed at `#s`, is solved only by the source case `case`, which
  records no derivation. -/
  | inexact (F : GFactPattern Sig) (s : TimeMetaId) (case : String)
  /-- Attacker facts: the context has the chain from `KD t` at `#c` to `KD u` before `#s`.  No
  condition says yet when a chain is solved, so a leaf with one is not. -/
  | openChain (t : Sig.GTermPattern) (c : TimeMetaId) (u : Sig.GTermPattern) (s : TimeMetaId)
  /-- Attacker facts: the context has the chain from conclusion `k` of `#s` to premise `l` of
  `#t`.  No condition says yet when a chain is solved, so a leaf with one is not. -/
  | openChainAt (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
  /-- Formulas: `φ` is a conjunction, a disjunction or an existential that is not opened, or
  `⊥`. -/
  | unopened (φ : NNFFormula Sig)
  /-- Formulas: a guarded universal has a new instance: the saturation move `r` is pending. -/
  | uninstantiated (r : Reduction Sig)
  /-- Formulas: the universal `φ` is guarded by `KU` or by the built-in `Fresh`, which steps
  the leaf does not record log. -/
  | unrecordedGuard (φ : NNFFormula Sig)
  /-- Formulas: the universal `φ` has no guard. -/
  | unguarded (φ : NNFFormula Sig)
  /-- Pairing: the `coerce` at `#s` is of `t`, an application of a transparent constructor. -/
  | coerceOfTransparent (t : Sig.GTermPattern) (s : TimeMetaId)
  /-- Pairing: a `KU` of an application of a transparent constructor, or of a union the criteria
  split, is not logged, or not split: the move `r` is pending. -/
  | unsplit (r : Reduction Sig)
  /-- Fresh names: `KD t` is in the state at `#s`, and no instance of `t` has a fresh name. -/
  | kdWithoutFreshName (t : Sig.GTermPattern) (s : TimeMetaId)
  /-- Merges: two slots log one `KU`, or conclude one `KD`: the move `r` is pending. -/
  | unmerged (r : Reduction Sig)
  /-- Deconstruction before construction: a `KD` and a logged `KU` of one term are not
  ordered, or the `KU` of a term whose `KD` a step concludes is not logged: the move `r` is
  pending. -/
  | unordered (r : Reduction Sig)
  /-- Deconstruction before construction: `KD t` is at `#s`, for a message variable `t` that
  nothing constrains: a name of the attacker's own. -/
  | kdOfVariable (t : Sig.GTermPattern) (s : TimeMetaId)
  /-- The assembly: the construction does not run (`why`). -/
  | blocked (why : String)

/-- The condition a failure is of, by name. -/
def Failure.condition : Failure Sig → String
  | .noCertificate _ => "the certificate"
  | .equation .. | .disequation .. | .sort _ | .reducible _ => "equations and sorts"
  | .sameSlot .. | .twoRules .. | .twoInstances .. => "classes and instances"
  | .cycle .. | .notBefore .. | .between .. => "the layout"
  | .noInstance .. | .notOfStep _ | .unrecorded .. => "the steps' instances"
  | .unsupplied .. | .freshTwice .. => "supplies"
  | .foreignAction .. | .actionWithoutStep .. | .negatedLogged .. => "observed actions"
  | .unexplained .. | .inexact .. | .openChain .. | .openChainAt .. => "attacker facts"
  | .unopened _ | .uninstantiated _ | .unrecordedGuard _ | .unguarded _ => "formulas"
  | .coerceOfTransparent .. | .unsplit _ => "pairing"
  | .kdWithoutFreshName .. => "fresh names"
  | .unmerged _ => "merges"
  | .unordered _ | .kdOfVariable .. => "deconstruction before construction"
  | .blocked _ => "the assembly"

/-! ## What the conditions read -/

/-- **A leaf as the conditions read it**, computed once: its definitions, the classes of its
slots, its steps (the class, the rule, the slot and the instance of each `ruleAt`), and the
variables it sorts. -/
structure View (Sig : GProtocolSignature) where
  defs : List (TermMetaId × Sig.GTermPattern)
  cls : List (Nat × Nat)
  steps : List (Nat × GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig))
  /-- The metavariables the context sorts fresh, after its definitions. -/
  fresh : List TermMetaId
  /-- The metavariables the context sorts public, after its definitions. -/
  pub : List Nat

namespace View

/-- The instances of the steps a context names.  A context that names a rule twice at one
slot has two instances of it there: the `k`-th oldest `ruleAt` of a rule at a slot has the
`k`-th instance the certificate records for them (it has the context's nodes oldest first), and
where the certificate has none, the instance of `nodeAt`. -/
def instances (ctx : Ctx Sig) (cert : Certificate Sig) :
    List (GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig)) :=
  ((ruledSlots ctx).reverse.foldl (fun acc (lr, s) =>
    let k := acc.countP fun (lr', s', _) => s' == s && decide (lr' = lr)
    let recorded := cert.nodes.filter fun n => n.slot == s && decide (n.rule = lr)
    acc ++ [(lr, s, recorded[k]?.orElse fun _ => nodeAt ctx cert lr s)]) []).reverse

/-- The view of a context with its certificate. -/
def of (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cert : Certificate Sig) : View Sig :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let cls := slotClasses ctx
  { defs, cls
    steps := (instances ctx cert).map fun (lr, s, n) => (classRep cls s.val, lr, s, n)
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
  (v.steps.find? fun x => x.1 == v.rep s).bind fun (_, R, _, n) => n.map (R, ·)

/-- The steps of the class of `#s` that have an instance, each with it: one rule instance up to
the theory, where the condition on classes and instances holds (`sameInstance`). -/
def stepsAt (s : TimeMetaId) : List (GLawfulProtocolRule Sig × Node Sig) :=
  v.steps.filterMap fun (r, R, _, n) => if r == v.rep s then n.map (R, ·) else none

/-- One step for each class that has one: its first, with its slot and its instance. -/
def distinctSteps : List (TimeMetaId × GLawfulProtocolRule Sig × Node Sig) :=
  (v.steps.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × Node Sig)) x =>
    match x with
    | (r, R, s, some n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]
    | _ => acc) []).map (·.2)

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

/-- The first of the tests that fails. -/
def firstOf {α : Type} : List (Unit → Option α) → Option α
  | [] => none
  | t :: ts =>
      match t () with
      | some a => some a
      | none => firstOf ts

/-! ## Equations and sorts -/

/-- What the term of a sort condition resolves to is of its sort: a fresh name, or a variable
the leaf does not sort public, for `isFresh`; a public name, or a variable the leaf sorts
public, for `isConst`.  (The valuation gives a variable a public name when the leaf sorts it
public, and a fresh name otherwise.) -/
def sortMet (v : View Sig) : GTermCondition Sig.toGTermSignature → Bool
  | .isFresh p => match v.res p with
    | .metaVar m => !v.pub.contains m.val
    | .concrete (.fresh _) => true
    | _ => false
  | .isConst p => match v.res p with
    | .metaVar m => v.pub.contains m.val
    | .concrete (.const _) => true
    | _ => false

/-- **Equations and sorts.**  Tamarin: a solved equation store, no false negated equation, and
sorted unification. -/
def equationFailure (registry : GRuleRegistry Sig) (v : View Sig) (ctx : Ctx Sig) :
    Option (Failure Sig) :=
  let n := v.defs.length + 1
  ctx.findSome? fun c => match c with
    | .formula (.atom true (.mEq l r)) =>
        if equated registry v.defs n l r then none else some (.equation l r)
    | .formula (.atom false (.mEq l r)) =>
        if equated registry v.defs n l r then some (.disequation l r) else none
    | .termCondition cond => if sortMet v cond then none else some (.sort cond)
    -- the instance of the pattern under the leaf's valuation, its values normalized first, as
    -- the constraint reads it: a variable has the value its definition resolves to, and one the
    -- definitions leave open a name of its own (encoded here as a fresh name)
    | .irreducible p =>
        let off := (p.metas.map fun m => (v.res (.metaVar m)).freshCeil).foldl max p.freshCeil
        let nv : Sig.TermValuation := fun m =>
          registry.theory.normTerm ((v.res (.metaVar m)).encodeMetas off)
        if registry.theory.normTerm (p.eval nv) == p.eval nv then none else some (.reducible p)
    | _ => none

/-! ## Classes and instances -/

/-- Two instances of the rule `R` are one, after the definitions: parameter by parameter, as the
search equates two nodes (`Search.equated`, which `nodeEq` tests): one term after the
definitions, or, where the carrier compares open terms, equal modulo the theory.  The
construction takes them for one step, whose values have their normal forms (`sameStep`). -/
def sameInstance (registry : GRuleRegistry Sig) (v : View Sig) (R : GLawfulProtocolRule Sig)
    (a b : Node Sig) : Bool :=
  R.rule.params.all fun m => equated registry v.defs (v.defs.length + 1) (a.inst m) (b.inst m)

/-- **Classes and instances.**  Tamarin: time-point equalities are substituted, and a node has
one rule instance. -/
def classFailure (registry : GRuleRegistry Sig) (v : View Sig) (ctx : Ctx Sig) :
    Option (Failure Sig) :=
  (ctx.findSome? fun c => match c with
    | .formula (.atom false (.tEq a b)) =>
        if v.rep a == v.rep b then some (Failure.sameSlot a b) else none
    | _ => none).orElse fun _ =>
  (unorderedPairs v.steps).findSome? fun ((r₁, R₁, s₁, n₁), (r₂, R₂, s₂, n₂)) =>
    if r₁ != r₂ then none
    else if R₁ ≠ R₂ then some (.twoRules R₁ R₂ s₁ s₂)
    else match n₁, n₂ with
      | some a, some b =>
          if sameInstance registry v R₁ a b then none else some (.twoInstances R₁ s₁ s₂)
      | _, _ => none

/-! ## The layout -/

/-- **The layout.**  The order the construction lays the classes out in is computed
(`layoutOrder`), and checked against the context's orderings; the negated orderings and the
adjacencies are read off the context.  Tamarin: no cycle, and `S_{¬,⋖}`. -/
def layoutFailure (v : View Sig) (ctx : Ctx Sig) : Option (Failure Sig) :=
  let edges := classEdges ctx
  let order := layoutOrder (classReps ctx v.cls) edges
  (edges.findSome? fun (a, b) =>
    if order.idxOf a < order.idxOf b then none else some (Failure.cycle a b)).orElse fun _ =>
  (ctx.findSome? fun c => match c with
    | .formula (.atom false (.tLt i j)) =>
        if v.rep i == v.rep j || before ctx j i then none else some (Failure.notBefore i j)
    | _ => none).orElse fun _ =>
  (adjEdges ctx).findSome? fun (a, b) =>
    if before ctx a a || before ctx b b then some (.between a b) else none

/-! ## What the source cases record -/

/-- The context records what the explanation says: the fact at its slot, and the case's
ingredient facts, recorded steps and equations (`FactSourceCase.materialize`).  `ctx` is read as
an expansion, where the node of the step the case builds with is its record, which has the
node's rule at its slot. -/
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
given after the definitions: one of its recorded conclusions (`FactSourceCase.concluded`), which
the part of its derivation that makes it derives (`Explanation.steps`).  At the slot `s`, if
given: the recorded conclusion's slot is of the class of `s`. -/
def concludedOnTheWay (v : View Sig) (ctx : Ctx Sig) (cert : Certificate Sig)
    (F : GFactPattern Sig) (s : Option TimeMetaId := none) : Bool :=
  cert.explanations.any fun e => e.recordedIn ctx &&
    e.steps.any fun (G, _, t) => v.resFact G == F && s.all fun s => v.rep t == v.rep s

/-! ## The steps' instances -/

/-- A fact that a step of the leaf must conclude and a step records as its premise: a protocol
fact (an output is no premise of a rule). -/
def protocolFact : GFactPattern Sig → Bool
  | .ProtoFact _ _ => true
  | _ => false

/-- **The steps' instances.**  Tamarin: a node is a rule instance, whose premises and actions
are goals. -/
def instanceFailure (registry : GRuleRegistry Sig) (v : View Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) : Option (Failure Sig) :=
  (v.steps.findSome? fun (_, R, s, n) =>
    if n.isNone || !registry.rules.contains R then some (Failure.noInstance R s)
    else none).orElse fun _ =>
  (ctx.findSome? fun c =>
    -- a premise or a conclusion is one of an instance's of the slot's class: the instances of a
    -- class are one up to the theory, and each node records its own
    let ofStep := fun (s : TimeMetaId)
        (has : GLawfulProtocolRule Sig → Node Sig → Bool) =>
      if (v.stepsAt s).any fun (R, n) => has R n then none else some (Failure.notOfStep c)
    match c with
    | .premiseAt F s => ofStep s fun R n => (v.premises R n).contains (v.resFact F)
    | .frPremise t s => ofStep s fun R n => (v.premises R n).contains (v.resFact (.Fr t))
    | .conclusionAt F s =>
        -- at a slot without a step, a conclusion a source case's derivation makes there
        if (v.stepAt s).isNone && concludedOnTheWay v ctx cert (v.resFact F) (some s) then none
        else ofStep s fun R n => (v.conclusions R n).contains (v.resFact F)
    | .factInState F s =>
        match v.stepAt s with
        | some _ => ofStep s fun R n => (v.premises R n).contains (v.resFact F)
        | none => none
    | _ => none).orElse fun _ =>
  v.distinctSteps.findSome? fun (s, R, n) =>
    -- the instance meets its rule's side conditions, whatever the context records of them
    (R.rule.sideConditions.findSome? fun c =>
      let c' := c.subst n.inst
      if sortMet v c' then none else some (Failure.sort c')).orElse fun _ =>
    let logged := (loggedAt v ctx s).map v.resAct
    let inState := ctx.filterMap fun c => match c with
      | .factInState F t => if v.rep t == v.rep s then some (v.resFact F) else none
      | _ => none
    ((R.rule.actions.zip (v.actions R n)).findSome? fun (A, A') =>
      if logged.contains A' then none
      else some (Failure.unrecorded s (some (A.subst n.inst)) none)).orElse fun _ =>
    (R.rule.premises.zip (v.premises R n)).findSome? fun (F, F') =>
      if !protocolFact F' || inState.contains F' then none
      else some (.unrecorded s none (some (F.subst n.inst)))

/-! ## Supplies -/

/-- **Supplies.**  Tamarin: every premise has an incoming edge, a linear conclusion one
outgoing edge, and a fresh name one `Fresh` node.  The premise positions of the nodes of `raw`
(the context, of which `ctx` is read through its expansion) are read off it with its edges. -/
def supplyFailure (registry : GRuleRegistry Sig) (v : View Sig) (ctx raw : Ctx Sig) :
    Option (Failure Sig) :=
  ((unsuppliedOccurrences registry ctx raw).head?.map fun (F, s) =>
    Failure.unsupplied F s).orElse fun _ =>
  -- the fresh names the steps generate: the `Fr` an `fr` step concludes
  let generated := v.distinctSteps.flatMap fun (s, R, n) =>
    if R ≠ AttackerRules.fr Sig then [] else
    (v.conclusions R n).filterMap fun F => match F with
      | .Fr t => some (t, s)
      | _ => none
  (unorderedPairs v.taken ++ unorderedPairs generated).findSome? fun ((t, s), (u, s')) =>
    if t == u then some (.freshTwice t s s') else none

/-! ## Observed actions -/

/-- **The instance `n` of `R` logs the action `A`**, as the search reads the actions its steps
bring (`Search.sameActionIn`): one of the rule's actions, under the instance, has `A`'s head,
and its arguments are `A`'s, each `equated` after the definitions. -/
def logsAction (registry : GRuleRegistry Sig) (v : View Sig) (R : GLawfulProtocolRule Sig)
    (n : Node Sig) (A : GActionPattern Sig) : Bool :=
  R.rule.actions.any fun P => match actionArgEquations (P.subst n.inst) A with
    | some eqs => eqs.all fun (a, b) => equated registry v.defs (v.defs.length + 1) a b
    | none => false

/-- **Observed actions.**  Tamarin: `S_@`, `S_{¬,@}`.  An action observed at a step is one that
an instance of its class logs (`logsAction`): the instances of a class are one up to the theory,
and the search reads an action as its step's modulo the theory too. -/
def actionFailure (registry : GRuleRegistry Sig) (v : View Sig) (ctx : Ctx Sig) :
    Option (Failure Sig) :=
  ctx.findSome? fun c => match c with
    | .formula (.atom true (.action A s)) =>
        match v.stepAt s with
        | some _ =>
            if (v.stepsAt s).any fun (R, n) => logsAction registry v R n A then none
            else some (.foreignAction A s)
        | none =>
            match A with
            | .KU _ | .K _ =>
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

/-- **Attacker facts.**  Tamarin: no open `KU` goal, and no open chain.  A `KD` premise of a step
into which the leaf has an edge or a chain is explained by it; the chain condition is the
chain's own. -/
def explainedFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (cert : Certificate Sig) : Option (Failure Sig) :=
  let fail := fun (F : GFactPattern Sig) (s : TimeMetaId) (st : Standing) => match st with
    | .settled => none
    | .unexplained => some (Failure.unexplained F s)
    | .inexact case => some (Failure.inexact F s case)
  let split := fun (f : Sig.FunSym) (n : Nat) => D.transparent.contains (f, n) || D.unions.contains f
  let ku := fun (t : Sig.GTermPattern) =>
    kuStanding registry split v ctx cert ensureFuel (v.res t)
  -- an edge or a chain into premise `l` of the step at `#s`
  let linked := fun (s : TimeMetaId) (l : Nat) => ctx.any fun c => match c with
    | .edge _ _ t l' | .chain _ _ t l' => l' == l && v.rep t == v.rep s
    | _ => false
  -- what the context places in a state, or logs at a slot without a step
  (ctx.findSome? fun c => match c with
    | .factInState (.KU t) s => fail (.KU t) s (ku t)
    | .factInState (.KD t) s => fail (.KD t) s (recordedStanding v ctx cert (v.resFact (.KD t)))
    | .factInState (.In t) s =>
        if v.concluded (v.resFact (.In t)) then none else fail (.KU t) s (ku t)
    | .formula (.atom true (.action (.KU t) s)) | .formula (.atom true (.action (.K t) s)) =>
        if (v.stepAt s).isSome then none else fail (.KU t) s (ku t)
    -- a chain between two terms is an open goal: nothing says when one is solved
    | .kdChain t c u s => some (.openChain t c u s)
    | .chain s k t l => if chainSettled v ctx s k t l then none else some (.openChainAt s k t l)
    | _ => none).orElse fun _ =>
  -- the premises of the steps
  v.distinctSteps.findSome? fun (s, R, n) =>
    (R.rule.premises.map (·.subst n.inst)).zipIdx.findSome? fun (F, l) => match F with
      | .KU t => fail F s (ku t)
      | .KD _ =>
          if linked s l then none else fail F s (recordedStanding v ctx cert (v.resFact F))
      | .In t => if v.concluded (v.resFact F) then none else fail (.KU t) s (ku t)
      | _ => none

/-! ## Formulas -/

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

/-- The universal `φ` is a statement that no step lies between two slots (`Constraint.adjacent`),
which the layout reads. -/
def isAdjacency (φ : NNFFormula Sig) : Bool :=
  !(adjEdges [Constraint.formula φ]).isEmpty

/-- The formula is a universal. -/
def isUniversal : NNFFormula Sig → Bool
  | .allM _ _ _ | .allT _ _ => true
  | _ => false

/-- **Formulas.**  Tamarin: `S_∧`, `S_∨`, `S_∃`, `S_∀`.  The seeded lemmas `lemmas` are
exempt.  `next` is the supply of the context, for the instance the search would take next. -/
def formulaFailure (registry : GRuleRegistry Sig) (lemmas : List (NNFFormula Sig))
    (ctx : Ctx Sig) (next : Supply) : Option (Failure Sig) :=
  let slots := (ctx.flatMap Constraint.timeMetas).eraseDups
  -- the context without the seeded lemmas
  let own := ctx.filter fun c => match c with
    | .formula φ => !lemmas.contains φ
    | _ => true
  (own.findSome? fun c => match c with
    | .formula φ => if openedIn ctx slots φ then none else some (Failure.unopened φ)
    | _ => none).orElse fun _ =>
  (own.findSome? fun c => match c with
    | .formula φ =>
        if !isUniversal φ then none else
        match guardedOf φ with
        | some g =>
            if g.guards.any fun (G, _) => match G with
              | .KU _ | .Fresh _ => true
              | _ => false
            then some (Failure.unrecordedGuard φ) else none
        | none => if isAdjacency φ then none else some (.unguarded φ)
    | _ => none).orElse fun _ =>
  (saturationMove? registry own {} (chainBound := false) (next := next)).map .uninstantiated

/-! ## The redundancy criteria -/

/-- **Pairing.**  Tamarin: `N2`.  And the split of a union, for criteria with union elements
(`insertAction`).  A `coerce` is read as pairing's forbidden pattern reads it
(`illegalCoerceShape`): the `KD` the context records as its premise, and the `KU` it records as
its conclusion. -/
def pairingFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : Option (Failure Sig) :=
  if D.transparent.isEmpty && D.unions.isEmpty then none else
  (ctx.findSome? fun c => match c with
    | .ruleAt R j =>
        if R ≠ AttackerRules.coerce Sig then none else
        ((ForbiddenPattern.premisesAt ctx j).filterMap (fun F => match F with
            | .KD p => some p
            | _ => none) ++
          (ForbiddenPattern.conclusionsAt ctx j).filterMap fun F => match F with
            | .KU p => some p
            | _ => none).findSome? fun p =>
          if transparentApp registry D (v.res p) then some (Failure.coerceOfTransparent p j)
          else none
    | _ => none).orElse fun _ =>
  (eagerSplitMoves registry D ctx r).head?.map .unsplit

/-- **Fresh names.**  Tamarin: `hasForbiddenKD`. -/
def freshNamesFailure (D : CriteriaData Sig) (v : View Sig) (ctx : Ctx Sig) :
    Option (Failure Sig) :=
  if !D.freshNames then none else
  let pub := closeUnderDefs v.defs (v.defs.length + 1) (ForbiddenPattern.constMetas ctx)
  ctx.findSome? fun c => match c with
    | .factInState (.KD t) s | .conclusionAt (.KD t) s =>
        if kdFreshShape v.res (fun m => pub.contains m) (.KD t) then
          some (.kdWithoutFreshName t s)
        else none
    | _ => none

/-- **Merges.**  Tamarin: `N5`.  The moves the criteria's merges leave pending
(`mergeMoves`, `mergeLogMoves`); and, whatever the criteria, two classes of slots without a step
that log one `KU`: the construction derives a message once, so it has one step for the two. -/
def mergeFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : Option (Failure Sig) :=
  (((mergeMoves registry D ctx r).head?.orElse fun _ =>
    (mergeLogMoves registry D ctx r).head?).map Failure.unmerged).orElse fun _ =>
  let logged := r.logged.filter fun (_, _, s) => (v.stepAt s).isNone
  (unorderedPairs logged).findSome? fun ((t, _, s), (t', p', s')) =>
    if t == t' && v.rep s != v.rep s' then
      some (.unmerged (if s.val < s'.val then .kuUnique p' s s' else .kuUnique p' s' s))
    else none

/-- **Deconstruction before construction.**  Tamarin: `N6`, and the forbidden chain from a
message variable.  The moves the ordering leaves pending (`kdBeforeKuMoves`, `orderLogMoves`);
and a `KD` of a message variable that nothing sorts. -/
def orderFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) : Option (Failure Sig) :=
  if !D.kdBeforeKu then none else
  (((kdBeforeKuMoves registry D ctx r).head?.orElse fun _ =>
    (orderLogMoves registry D ctx r).head?).map Failure.unordered).orElse fun _ =>
  ctx.findSome? fun c => match c with
    | .factInState (.KD t) s | .conclusionAt (.KD t) s =>
        match v.res t with
        | .metaVar m =>
            if v.fresh.contains m || v.pub.contains m.val then none
            else some (.kdOfVariable t s)
        | _ => none
    | _ => none

/-! ## The check -/

/-- **The first condition of the solved check that the context `ctx` fails**, with its
certificate `cert`, the criteria's data `D` and the seeded lemmas `lemmas` (as the context has
them); `none` when it is solved.  The conditions are tested in the order of the module's
description, on the context as the construction reads it: its expansion (`readCtx`), with the
instances its nodes give (`Certificate.withNodes`), and with the equations that make the
instances of one step agree (`instanceEquations`).  Those equations are not the leaf's, and
the first condition does not test them: two instances they leave two fail the second.  `next` is
the supply of `ctx`: a leaf's as the search carried it (`leafFailure`), the ceilings of a context
by itself. -/
def firstFailure (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Failure Sig) :=
  -- a node's instance is the certificate's, and every other fact of it is read off the
  -- context's expansion
  let cert := cert.withNodes ctx
  let raw := ctx
  let ctx := readCtx ctx
  -- the context as the construction reads it: the instances of one step are one
  let read := instanceEquations registry ctx cert ++ ctx
  let v := View.of registry read cert
  firstOf
    [fun _ => equationFailure registry v ctx,
     fun _ => classFailure registry v read,
     fun _ => layoutFailure v read,
     fun _ => instanceFailure registry v read cert,
     fun _ => supplyFailure registry v read raw,
     fun _ => actionFailure registry v read,
     fun _ => explainedFailure registry D v read cert,
     fun _ => formulaFailure registry lemmas read next,
     fun _ =>
       let r := Resolved.of registry read
       firstOf
         [fun _ => pairingFailure registry D v read r,
          fun _ => freshNamesFailure D v read,
          fun _ => mergeFailure registry D v read r,
          fun _ => orderFailure registry D v read r],
     fun _ => match buildFrom registry D ctx cert with
       | .ok _ => none
       | .error why => some (.blocked why)]

/-- **The context is solved**: it fails no condition of the solved check. -/
def solvedB (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) : Bool :=
  (firstFailure registry D lemmas ctx cert next).isNone

/-- **The first condition an open leaf fails**, with the certificate recovered from its path
(`certificate`). -/
def leafFailure (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (l : OpenLeaf Sig) :
    Option (Failure Sig) :=
  match certificate registry refs l with
  | .error why => some (.noCertificate why)
  | .ok cert => firstFailure registry D lemmas l.ctx cert l.next

end Tamalean.Core.Refutation.SolvedForm
