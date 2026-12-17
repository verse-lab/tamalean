module

public import Tamalean.Engine.Syntax.Evaluated
public import Tamalean.Engine.Search.Goals
public import Tamalean.Engine.Normalized.ConstraintEval

/-!
# The trace of a leaf, read off its constraint graph

A leaf records every step as a node (`Constraint.node`), with edges between the nodes' facts,
chains, the actions it observes at its slots, and orderings.  The construction reads a trace off
it, as Meier's thesis (Theorem 5) and Schmidt's (Theorem 3.36) read a trace off a solved
constraint system: every class of slots (`slotClasses`) becomes one step, the classes are laid
out in an order of the leaf's orderings, and nothing is searched for.  The construction is a
total function: it cannot fail, and whether its trace is one is decided afterwards, by the solved
check's last condition (`SolvedCheck.lean`) and by the witness check.

* **One step for each class** (`classStep`):
  * a class with a node gets the node's step: its rule, with the values of its instance under the
    valuation (`nodeStep`);
  * a class without a node that observes an action, which the solved check asks to be one `KU`,
    gets a step that logs it: the attacker's step that derives it from what it is made of
    (`kuStep`: `pub` for a public name, `gen_fresh` for a name of the attacker's own, the
    construction rule of an application), or else the step of a node of the leaf that logs it;
    Tamarin's trivial goals (`openGoals`, `Goals.hs`), which Meier's construction instantiates
    so;
  * a class with neither gets a dummy step: `fr` of a name of its own above every name the leaf
    has (`dummyBase`), Meier's "some instance of the Fresh rule not occurring in Γ".
  A class whose step the registry has no rule for gets a step of a rule index past the
  registry's (`ruleIndex`), which no replay fires: the trace is then no trace, and the check says
  so.  So the steps at positions that a replay fires are what the classes ask, which is what the
  proofs read.
* **The order** (`laidOrder`): first, an `fr` for each name of the attacker's own that a
  `gen_fresh` of a class consumes, in the order of the names (`prefixSteps`); then the classes, in
  the depth-first order of the leaf's orderings (`layoutOrder`), which an edge and a chain add to
  the leaf's expansion.  So every class has a position of its own (`laidPos`), and positions are
  one to one with classes.
* **The realization** (`laidRealization`): the valuation's value for every variable of the leaf,
  every slot at its class's position, and the providers read off the graph: a premise with an
  edge into it is supplied by the edge's source; any other premise, a persistent `KU` or `KD` or
  the `Fr` of a name generated in front, by the first earlier conclusion of its fact.  Untrusted
  data: `Witness.realizesB` decides it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Search Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The steps of the classes -/

/-- **The solved check's view** of the leaf `X` with the certificate `cert`: its expansion, with
the instances of its nodes. -/
abbrev leafView (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (cert : Certificate Sig) :
    View Sig :=
  View.of registry (readCtx X) (cert.withNodes X)

/-- **The index of the first rule of the registry that `p` accepts**, or, where none does, the
number of rules: an index that no replay fires (`replayD`). -/
def ruleIndex (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (p : GLawfulProtocolRule Sig → Bool) : Nat :=
  (registry.rules.findIdx? p).getD registry.rules.length

/-- **The step `st` logs the action `a`**: its rule is one of the registry's, and `a` is in its
label. -/
def logsB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (st : StepD Sig) (a : GAction Sig) : Bool :=
  match registry.rules[st.rule]? with
  | some r => (stepView registry.theory r st).label.contains a
  | none => false

/-- **The step of the instance `n` of the rule `R`**, under the valuation `tv`: the rule's index
in the registry, and the values of the instance's parameters. -/
def nodeStep (registry : GRuleRegistry Sig) [RegistryCarrier registry] (tv : Sig.TermValuation)
    (R : GLawfulProtocolRule Sig) (n : Node Sig) : StepD Sig :=
  ⟨ruleIndex registry (decide <| · = R), n.params.map (·.eval tv)⟩

/-- **The attacker's step that derives `KU t` from what `t` is made of**: `pub` for a public name,
`gen_fresh` for a fresh name, and the construction rule of `f` for an application of `f`. -/
def kuStep (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Sig.GTerm → StepD Sig
  | .const c => ⟨ruleIndex registry (decide <| · = AttackerRules.pub Sig), [.const c]⟩
  | .fresh n => ⟨ruleIndex registry (decide <| · = AttackerRules.genFresh Sig), [.fresh n]⟩
  | .func f args =>
      ⟨ruleIndex registry (fun r => decide (r.rule = AttackerRules.kuApplyRule Sig f)), args⟩

/-- The first action the context observes at a slot of the class `r` (`cls` its classes). -/
def classAction? (ctx : Ctx Sig) (cls : List (Nat × Nat)) (r : Nat) :
    Option (GActionPattern Sig) :=
  ctx.findSome? fun c => match c with
    | .formula (.atom true (.action A s)) => if classRep cls s.val == r then some A else none
    | _ => none

/-- A step whose rule index no replay fires: the step of a class the construction has none
for. -/
def noStep (registry : GRuleRegistry Sig) [RegistryCarrier registry] : StepD Sig :=
  ⟨registry.rules.length, []⟩

/-- **A step that logs the action `a`**, for a class without a node that observes it: the first
of the candidates that logs it (`logsB`): the attacker's derivation of `KU t` from what `t` is
made of (`kuStep`), unless `t` is a name a step of the leaf generates (`taken`), then the steps
`copies` of the leaf's nodes.  None if no candidate logs it. -/
def loggingStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (copies : List (StepD Sig))
    (taken : List Sig.GTerm) (a : GAction Sig) : StepD Sig :=
  let own := match a with
    | .KU t => if taken.contains t then [] else [kuStep registry t]
    | _ => []
  ((own ++ copies).find? (logsB registry · a)).getD (noStep registry)

/-- **The dummy step of a class with neither a node nor an observed action**: `fr` of the name
`~(base + r)`, which no other step has (`dummyBase`), so that the class has a position of its
own; Meier's "some instance of the Fresh rule not occurring in Γ". -/
def dummyStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (base r : Nat) : StepD Sig :=
  ⟨ruleIndex registry (decide <| · = TextbookAttacker.fr Sig), [.fresh (base + r)]⟩

/-! ## The layout of a leaf

What the layout reads of a leaf is computed once (`layoutData`): the check's view of it, with the
instances of its nodes, its valuation (that of its expansion, `valuation`), the steps of its
nodes, the names they generate, the dummy names' base, and the order of its classes.  The
functions after it read the leaf `X` with the certificate `cert` through it. -/

/-- **What the layout reads of a leaf.** -/
structure LayoutData (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature] where
  /-- The check's view of the leaf. -/
  view : View Sig
  /-- The leaf's expansion. -/
  read : Ctx Sig
  /-- The leaf's valuation. -/
  tv : Sig.TermValuation
  /-- The steps of the leaf's nodes. -/
  copies : List (StepD Sig)
  /-- The fresh names those steps generate. -/
  taken : List Sig.GTerm
  /-- The first fresh index above every name of the leaf's values. -/
  base : Nat
  /-- The classes, in the order they are laid out. -/
  order : List Nat

/-- The steps of the nodes of the view `v`, under the valuation `tv`, in the order of the view. -/
def nodeStepsOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) (tv : Sig.TermValuation) :
    List (StepD Sig) :=
  v.steps.map fun (_, R, _, n) => nodeStep registry tv R n

/-- The fresh names the steps `copies` generate (their built-in `Fresh`). -/
def nodeNamesOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (copies : List (StepD Sig)) : List Sig.GTerm :=
  copies.flatMap fun st => match registry.rules[st.rule]? with
    | some r => (stepView registry.theory r st).label.filterMap fun a => match a with
        | .Fresh t => some t
        | _ => none
    | none => []

/-- **The first fresh index above every name of the values of the leaf `X`** under `tv`: above the
fresh names of the values, normalized, of every pattern of the leaf. -/
def dummyBaseOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (tv : Sig.TermValuation) : Nat :=
  (X.flatMap constraintArgs).foldl (fun b p =>
    max b (registry.theory.normTerm (p.eval tv)).freshCeil) 0

/-- **What the layout reads of the leaf `X`** with the certificate `cert`, computed once. -/
def layoutData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (cert : Certificate Sig) :
    LayoutData Sig :=
  let read := readCtx X
  let view := View.of registry read (cert.withNodes X)
  let tv := valuation registry X
  let copies := nodeStepsOf registry view tv
  { view, read, tv, copies
    taken := nodeNamesOf registry copies
    base := dummyBaseOf registry X tv
    order := layoutOrder (classReps X (slotClasses read)) (classEdges read) }

/-- **The step of the class `r`**: its node's (`nodeStep`); for a class without a node that
observes an action, a step that logs it (`loggingStep`); for a class with neither, a dummy `fr`
(`dummyStep`). -/
def classStepOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (d : LayoutData Sig) (r : Nat) : StepD Sig :=
  match d.view.steps.find? (·.1 == r) with
  | some (_, R, _, n) => nodeStep registry d.tv R n
  | none =>
      match classAction? d.read d.view.cls r with
      | some A => loggingStep registry d.copies d.taken (A.evalT registry.theory d.tv)
      | none => dummyStep registry d.base r

/-- **The names of the attacker's own that the classes' steps generate with `gen_fresh`**, each
once, in the order of the names: a class without a node whose step is `gen_fresh`. -/
def ownNamesOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (d : LayoutData Sig) : List Nat :=
  let gen := ruleIndex registry (decide <| · = AttackerRules.genFresh Sig)
  ((d.order.filter fun r => (d.view.steps.find? (·.1 == r)).isNone).filterMap fun r =>
    let st := classStepOf registry d r
    if st.rule == gen then
      match st.vals with
      | [.fresh n] => some n
      | _ => none
    else none).eraseDups |> sortLE

/-- **The steps in front**: `fr` of each name of the attacker's own a class consumes. -/
def prefixOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (d : LayoutData Sig) : List (StepD Sig) :=
  (ownNamesOf registry d).map fun n =>
    ⟨ruleIndex registry (decide <| · = TextbookAttacker.fr Sig), [.fresh n]⟩

/-- **The providers of a witness's premises, read off the graph**: a premise into which `edges`
has an edge takes its source; any other premise the first earlier conclusion with its fact. -/
def readProviders (registry : GRuleRegistry Sig) [RegistryCarrier registry] (w : List (StepD Sig))
    (edges : List ((Nat × Nat) × (Nat × Nat))) : List ((Nat × Nat) × (Nat × Nat)) :=
  let T := registry.theory
  let steps := (instances registry w).zipIdx
  let concs : List ((Nat × Nat) × GFact Sig) := steps.flatMap fun ((r, ρ), i) =>
    (conclusionsOf T r ρ).zipIdx.map fun (f, k) => ((i, k), f)
  steps.flatMap fun ((r, ρ), j) =>
    (premisesOf T r ρ).zipIdx.filterMap fun (f, l) =>
      match edges.find? (·.1 == (j, l)) with
      | some e => some e
      | none => (concs.find? fun ((i, _), g) => i < j && g == f).map fun (p, _) => ((j, l), p)

section Leaf

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (cert : Certificate Sig)

/-- The steps of the leaf's nodes, under its valuation, in the order of the view. -/
def nodeSteps : List (StepD Sig) :=
  nodeStepsOf registry (leafView registry X cert) (valuation registry X)

/-- The fresh names the steps of the leaf's nodes generate (their built-in `Fresh`). -/
def nodeNames : List Sig.GTerm :=
  nodeNamesOf registry (nodeSteps registry X cert)

/-- **The first fresh index above every name of the leaf's values** (`dummyBaseOf`). -/
def dummyBase : Nat :=
  dummyBaseOf registry X (valuation registry X)

/-- **The step of the class `r`** of the leaf (`classStepOf`). -/
def classStep (r : Nat) : StepD Sig :=
  classStepOf registry (layoutData registry X cert) r

/-- **The classes of the leaf, in the order they are laid out**: depth-first over the orderings
of its expansion (`layoutOrder`), which has the ordering of every edge and every chain. -/
def laidOrder : List Nat :=
  layoutOrder (classReps X (slotClasses (readCtx X))) (classEdges (readCtx X))

/-- **The steps in front** (`prefixOf`). -/
def prefixSteps : List (StepD Sig) :=
  prefixOf registry (layoutData registry X cert)

/-- **The trace read off the leaf**: the steps in front, then the step of each class, in the
order of the classes. -/
def laidTrace : List (StepD Sig) :=
  let d := layoutData registry X cert
  prefixOf registry d ++ d.order.map (classStepOf registry d)

/-- **The position of the class `r`** in the trace: after the steps in front, at its place in the
order of the classes. -/
def laidPos (r : Nat) : Nat :=
  (prefixSteps registry X cert).length + (laidOrder X).idxOf r

/-- **How the trace realizes the leaf**, as data: the valuation's value of every variable of the
leaf, every slot it names (`Constraint.freeSlots`) at the position of its class, and the
providers read off the leaf's edges (`readProviders`). -/
def laidRealization : Realization Sig :=
  let d := layoutData registry X cert
  let pre := prefixOf registry d
  let cls := slotClasses d.read
  let pos := fun (t : TimeMetaId) => pre.length + d.order.idxOf (classRep cls t.val)
  let edges := X.filterMap fun c => match c with
    | .edge src k tgt l => some ((pos tgt, l), (pos src, k))
    | _ => none
  { terms := (X.flatMap Constraint.termMetas).eraseDups.map fun m => (m, d.tv m)
    times := (X.flatMap Constraint.freeSlots).eraseDups.map fun t => (t, pos t)
    providers := readProviders registry (pre ++ d.order.map (classStepOf registry d)) edges }

end Leaf

end Tamalean.Engine.Refutation.SolvedForm
