module

public import Tamalean.Engine.Proof.Invariants.InvariantCover
public import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant
public import Tamalean.Engine.Normalized.RegistryEvidence
public import Tamalean.Engine.Proof.Sources.GraphSourceCases
import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Engine.Proof.Sources.GraphSources
public import Tamalean.Engine.Normalized.StandardRegistry

/-!
# Where a keyed term comes from, derived from the rules

A signed protocol message `sign(m, k)` is attacker knowledge only if an honest role sent it, or
the attacker built it, knowing `m` and the key `k`.  Tamarin's precomputed sources leave such a
message partially deconstructed when a role echoes a part it received (Alice's `Y` in
`dh.spthy`), and the model resolves that with a protocol-specific sources lemma, `types`, which
Tamarin proves by induction over the trace.  This file derives a source that plays the same
role from the rules, for any binary keyed symbol `sym` (key in the second position) and any
model whose rules pass a decidable check:

  if `sym(m, k)` is attacker knowledge after `q` steps, then before `q` the attacker received an
  honest output `Out(sym(m, k))`, or he built `sym(m, k)` by a step of Tamarin's construction
  rule for `sym`, `[KU(m), KU(k)] → KU(sym(m, k))` (`source_steps`).

The source is a graph source of `KU(sym(m, k))` (see below); it has no schema for
`KD(sym(m, k))`, which falls to the model's other sources.

## The invariant

`origin` proves, by `KnowledgeInvariant.knowledge_induction_steps`, that whatever the attacker
knows that contains `sym(m, k)` makes the source hold.  The attacker's cases are generic:

* **construction** at an argument-wise head: the constructed term is `sym(m, k)` itself, built
  by that step, or the term sits in an argument; at a head of the equational builtin it sits in
  an argument by the carrier's alien law (`Carrier.alien`);
* **deconstruction**: a destructor rule projects a variable reached from its carrier through
  argument-wise heads (`axiomOK`), so the result is a subterm of the carrier;
* **theory deconstruction**, as construction at a theory head;
* **atoms** contain no application.

The protocol's case is the network receipt of an `Out(t)`: a check on the rules (`ruleOK`)
walks every output pattern, through argument-wise and theory heads, and asks that each
metavariable under which `sym(m, k)` could sit be **safe** (`safe`): received inside an `In`
premise (so known before the step: induction), or free of `sym` altogether.  The output may be
`sym(…)` itself at the root, which is the honest case: the step of `irecv` received it, and
concluded its `KD`; `sym` below the root is rejected.

Which metavariables are free of `sym` is itself an invariant of every reachable state, one class
per protocol-fact position: an instance of `InvariantCover` with the classes `free` and `top`
(`domain`), checked by `coverCheck` against a table the untrusted `leastTable` computes.  Fresh
names, public names, and applications of other symbols to free terms (at argument-wise heads or
the builtin's) are free.

Everything the model supplies is decided (`Checked`); nothing here is a proof about a protocol.

## As a graph source

The source is also a graph source of `KU(sym(?0, ?1))` (`graphSource`), whose cases are parts of
a constraint graph.  The step at the goal is the construction of `sym` itself
(`constructedCase`), or another step that can log the keyed term (`keyedStep`): a `coerce`,
whose `KD` premise is left open, or a construction at a symbol of the builtin, whose application
can normalize to the keyed term.  For such a step the invariant gives a witness before it: the
step that sent an honest output of the keyed term, a node of a rule with an output that can be
the keyed term (`keyedOutput`), with the equation of the two (`senderWitness`), one case per such
output (`senderCase`); or the construction of the keyed term, a node of `sym`'s construction
rule (`builtWitness`).  The invariant says that the attacker received the output; the case says
only that its sender comes before the goal, as the exposure analysis's cases do.  The witness
need not supply the `coerce`'s `KD` premise: the attacker can extract the keyed term from another
output that carries it (Alice's signed message carries the `Y` she received), or take it apart
with a key it knew.  So in front of those cases is the one where the receipt of an honest output,
a node of `irecv` whose `Out` premise the search solves (`irecvWitness`), supplies that premise,
by an edge (`directCase`): it says no more than the sender's cases, which cover it, and it is the
case an honest run takes.  Without the
constructions at the builtin's symbols at the goal (`collapse := false`) the source is the one for
the traces normal construction keeps, where no construction at a symbol of the theory logs the
keyed term (`keyedCollapseStep`).

The proofs about these definitions are in `KeyedOriginSound.lean`, and the graph source's
certificate in `KeyedOriginGraphSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.KeyedOrigin

open Tamalean.Core Tamalean.Core.KnowledgeInvariant Tamalean.Core.InvariantCover

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The view and the carrier -/

/-- What the analysis reads off a model: the keyed symbol, the heads at which the carrier is
argument-wise, and the heads of the equational builtin. -/
structure View (Sig : GProtocolSignature) where
  sym : Sig.FunSym
  argw : Sig.FunSym → Bool
  thy : Sig.FunSym → Bool

/-- What the analysis needs of a carrier. -/
structure Carrier (T : GTheory Sig) (V : View Sig) : Prop where
  argw : ∀ f, V.argw f = true → ∀ as : List Sig.GTerm,
    T.normTerm (.func f as) = .func f (as.map T.normTerm)
  alien : ∀ f, V.thy f = true → ∀ (as bs : List Sig.GTerm),
    (GTerm.func V.sym bs).IsSubterm (T.normTerm (.func f as)) →
      ∃ a ∈ as, (GTerm.func V.sym bs).IsSubterm (T.normTerm a)
  sym_argw : V.argw V.sym = true
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c

variable {T : GTheory Sig} {V : View Sig}

/-! ## The classes of the position table -/

/-- The classes: nothing, free of `sym`, anything. -/
inductive SF | bot | free | top deriving DecidableEq, Repr, Inhabited

def SF.le : SF → SF → Bool
  | .bot, _ => true
  | .free, .free | .free, .top => true
  | .top, .top => true
  | _, _ => false

def SF.meet : SF → SF → SF
  | .bot, _ | _, .bot => .bot
  | .free, _ | _, .free => .free
  | .top, .top => .top

def SF.join : SF → SF → SF
  | .bot, a | a, .bot => a
  | .top, _ | _, .top => .top
  | .free, .free => .free

/-- Free when every class is, `bot` when one is. -/
def allFree (vs : List SF) : SF :=
  if vs.any (· = .bot) then .bot else if vs.all (· = .free) then .free else .top

variable (V)

mutual
/-- The class of a pattern, from its metavariables' classes. -/
def sv (env : TermMetaId → SF) : Sig.GTermPattern → SF
  | .metaVar m => env m
  | .fresh _ | .const _ => .free
  | .func f ps =>
      if f = V.sym then .top
      else if V.argw f || V.thy f then allFree (svL env ps) else .top
def svL (env : TermMetaId → SF) : List Sig.GTermPattern → List SF
  | [] => []
  | p :: ps => sv env p :: svL env ps
end

mutual
/-- What a premise's class says about its metavariables: a free term is free all the way down
its argument-wise heads. -/
def sdec (a : SF) : Sig.GTermPattern → List (TermMetaId × SF)
  | .metaVar m => [(m, a)]
  | .fresh _ | .const _ => []
  | .func f ps => if a = .free && V.argw f then sdecL ps else []
def sdecL : List Sig.GTermPattern → List (TermMetaId × SF)
  | [] => []
  | p :: ps => sdec .free p ++ sdecL ps
end

/-- The domain: attacker knowledge is `top`, fresh and public names are `free`. -/
def domain : CoverDomain Sig SF where
  top := .top
  bot := .bot
  le := SF.le
  meet := SF.meet
  join := SF.join
  know := .top
  pubC := .free
  frIn := .free
  frOut := .free
  eval := fun env p => sv V env p
  dec := fun p a => sdec V a p

variable {V}

/-! ## The check on the rules -/

variable (V)

mutual
/-- `x` is reached in the pattern through argument-wise heads only. -/
def reach (x : TermMetaId) : Sig.GTermPattern → Bool
  | .metaVar y => decide (y = x)
  | .fresh _ | .const _ => false
  | .func f ps => V.argw f && reachL x ps
def reachL (x : TermMetaId) : List Sig.GTermPattern → Bool
  | [] => false
  | p :: ps => reach x p || reachL x ps
end

/-- A metavariable of rule `R` is **safe**: its value was received inside an `In` premise,
through argument-wise heads, or it is free of `sym` by the table `P`. -/
def safe (P : PosTable Sig SF) (R : GLawfulProtocolRule Sig) (x : TermMetaId) : Bool :=
  R.rule.premises.any (fun F => match F with
    | .In p => reach V x p
    | _ => false) ||
  decide (envOf (domain V) [] P R x = .free)

mutual
/-- Every place where `sym(…)` can sit in the normal form of the pattern is under a safe
metavariable: `sym` itself does not occur, and heads are argument-wise or of the builtin. -/
def inner (sf : TermMetaId → Bool) : Sig.GTermPattern → Bool
  | .metaVar x => sf x
  | .fresh _ | .const _ => true
  | .func f ps => !decide (f = V.sym) && (V.argw f || V.thy f) && innerL sf ps
def innerL (sf : TermMetaId → Bool) : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => inner sf p && innerL sf ps
end

/-- An output pattern passes: it is `sym(…)` at its root (the honest case), whose arguments
pass `inner`, or it passes `inner` itself. -/
def outOK (sf : TermMetaId → Bool) : Sig.GTermPattern → Bool
  | .func f ps => if f = V.sym then innerL V sf ps else inner V sf (.func f ps)
  | p => inner V sf p

/-- Every output of a protocol rule passes. -/
def ruleOK (P : PosTable Sig SF) (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F => match F with
    | .Out p => outOK V (safe V P R) p
    | _ => true

/-- A destructor rule projects a variable reached from a carrier argument through
argument-wise heads, and from the carrier of each of its destruction rules below the root
(`AttackerRules.pathDestructions`, none for every builtin's equation). -/
def axiomOK (ax : GLawfulRewriteRule Sig.toGTermSignature) : Bool :=
  match ax.rule.rhs with
  | .metaVar x => (ax.rule.args.any fun c => ax.rule.rhs.occursIn c && reach V x c) &&
      (AttackerRules.pathDestructions Sig ax.rule).all fun d => reach V x d.carrier
  | _ => false

variable {V}

/-! ## The invariant -/

/-- Everything the analysis needs of a model, each part decided. -/
structure Checked (V : View Sig) (registry : GRuleRegistry Sig) (thys : List Sig.FunSym)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (P : PosTable Sig SF) : Prop where
  std : registry.StandardWith thys
  split : ProtocolSplit registry axioms ps thys
  carrier : Carrier registry.theory V
  funs : ∀ f, Sig.isDestructor f = false → V.argw f = true ∨ V.thy f = true
  thys_ok : thys.all (fun f => V.thy f || (V.argw f && !decide (f = V.sym))) = true
  axioms_ok : axioms.all (axiomOK V) = true
  frFromFresh : registry.frFromFresh
  table : coverCheck (domain V) [] P registry.rules = true
  outs : ps.all (ruleOK V P) = true

section Origin

variable {registry : GRuleRegistry Sig} {thys : List Sig.FunSym}
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {P : PosTable Sig SF}

/-- The pattern variable `?i`. -/
abbrev mv (i : Nat) : Sig.GTermPattern := .metaVar ⟨i⟩

end Origin

/-! ## As a graph source -/

/-- **An action `KU p` of the rule `R` that can log the keyed term `sym(m, k)`**, other than
the construction of `sym`, whose step at the goal is a case of its own (`constructedCase`): a
metavariable that the rule neither sorts public nor takes `Fr` of (both make it a name); an
application of `sym`, or, where `collapse`, of a symbol at which the carrier is not argument-wise
(the builtin's, whose normal form can be the keyed term, `Carrier.alien`, but not one of no
argument, or a destructor); no name. -/
def keyedStep (V : View Sig) (collapse : Bool) (R : GLawfulProtocolRule Sig) :
    Sig.GTermPattern → Bool
  | .metaVar x =>
      !decide (GTermCondition.isConst (.metaVar x) ∈ R.rule.sideConditions) &&
        !decide (GFactPattern.Fr (.metaVar x) ∈ R.rule.premises)
  | .func f ps =>
      !decide (R = AttackerRules.kuApplyLawful Sig V.sym) &&
        (decide (f = V.sym) || collapse && !V.argw f) && !(ps.isEmpty && V.thy f)
  | .fresh _ | .const _ => false

/-- **The steps at the goal that only the collapsing symbols add** (`keyedStep` with
`collapse`, not without): an action `KU(f(…))`, of a rule other than `sym`'s construction, of a
symbol other than `sym` at which the carrier is not argument-wise.  The source without them is
certified over the traces normal construction keeps (`graphSource_optimized_extendsOn`), where
every such step is a construction at a symbol of the theory (`stepsAreTheoryConstructions`). -/
def keyedCollapseStep (V : View Sig) (R : GLawfulProtocolRule Sig) : Sig.GTermPattern → Bool
  | .func f ps =>
      !decide (R = AttackerRules.kuApplyLawful Sig V.sym) && !decide (f = V.sym) && !V.argw f &&
        !(ps.isEmpty && V.thy f)
  | _ => false

/-- The keyed term of the goal, `sym(?0, ?1)`. -/
abbrev keyedTerm (V : View Sig) : Sig.GTermPattern := .func V.sym [mv 0, mv 1]

/-- **The receipt of a keyed term**: the step of `irecv` at `#1`, before the goal, that received
the honest output `Out(sym(?0, ?1))`, whose premise the case leaves open; its node concludes
`KD(sym(?0, ?1))`, as a chain's step does (`stepRecord`).  The witness of `directCase`. -/
def irecvWitness (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig) :
    Ctx Sig :=
  witnessCase registry (AttackerRules.irecv Sig) (fun _ => keyedTerm V) ⟨1⟩ 2

/-- **A metavariable of the rule `R` whose value is a name**: the rule sorts it fresh or public, or
takes `Fr` of it.  A name has no application of `sym` in it. -/
def nameVar (R : GLawfulProtocolRule Sig) (x : TermMetaId) : Bool :=
  decide (GTermCondition.isFresh (.metaVar x) ∈ R.rule.sideConditions) ||
    decide (GTermCondition.isConst (.metaVar x) ∈ R.rule.sideConditions) ||
    decide (GFactPattern.Fr (.metaVar x) ∈ R.rule.premises)

/-- **An output `Out p` of the rule `R` that can send the keyed term**: an application of `sym`;
a metavariable that is no name; or an application of another symbol at which the carrier is not
argument-wise, unless its normal form can hold no application of `sym` (`inner`, with only the
rule's names safe; `Carrier.alien`).  A name, and an application of another symbol at which the
carrier is argument-wise, which keeps its head, are no keyed term.  On `dh.spthy`: the signed
messages of `Alice_recvAndSend` and `Bob_recvAndSend`, and not Alice's `'g'^~x`. -/
def keyedOutput (V : View Sig) (R : GLawfulProtocolRule Sig) : Sig.GTermPattern → Bool
  | .func f ps => decide (f = V.sym) || (!V.argw f && !inner V (nameVar R) (.func f ps))
  | .metaVar x => !nameVar R x
  | .fresh _ | .const _ => false

/-- **The outputs that can send the keyed term**: each rule of the registry with each of its
outputs `Out p` that `keyedOutput` keeps, in the registry's order. -/
def keyedSenders (registry : GRuleRegistry Sig) (V : View Sig) :
    List (GLawfulProtocolRule Sig × Sig.GTermPattern) :=
  registry.rules.flatMap fun R => R.rule.conclusions.filterMap fun F => match F with
    | .Out p => if keyedOutput V R p then some (R, p) else none
    | _ => none

/-- **The witness of a sent keyed term**: the step of the rule `R` at `#1`, before the goal, whose
output `Out p` is the keyed term, its premises exploited from `#2` (`witnessCase`).  Its instance
is the one of a step at the goal (`goalStepSubst`): the keyed term for `p` where `p` is a
metavariable, and a new metavariable from `?2` up for every other parameter, with the equation
of the keyed term with `p`'s instance where `p` is no metavariable (`goalStepEquations`). -/
def senderWitness (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig)
    (snd : GLawfulProtocolRule Sig × Sig.GTermPattern) : Ctx Sig :=
  witnessCase registry snd.1 (goalStepSubst (keyedTerm V) snd.2 2) ⟨1⟩ 2 ++
    goalStepEquations (keyedTerm V) snd.2 2

/-- **The keyed term sent before the step at the goal**: the step at the goal
(`goalStepCase`), its parameters above the sender's and its premises exploited above the
sender's, and the sender's step (`senderWitness`), as the exposure analysis puts a terminal
site's step before the goal (`Exposure.siteGraphCase`). -/
def senderCase (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig)
    (st snd : GLawfulProtocolRule Sig × Sig.GTermPattern) : Ctx Sig :=
  goalStepCase registry (keyedTerm V) st.2 st.1 (2 + Node.paramCeil snd.1)
      (2 + 2 * snd.1.rule.premises.length) ++
    senderWitness registry V snd

/-- **The witness of a built keyed term**: the step of `sym`'s construction rule at `#1`, before
the goal, at `?0` and `?1`, its `KU` premises logged before it. -/
def builtWitness (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig) :
    Ctx Sig :=
  witnessCase registry (AttackerRules.kuApplyLawful Sig V.sym) (fun x => .metaVar x) ⟨1⟩ 2

/-- **The keyed term built at the goal**: the step of `sym`'s construction rule at `#0`, at `?0`
and `?1`, its `KU` premises logged before it. -/
def constructedCase (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig) :
    Ctx Sig :=
  withExploit registry (nodeBody (Node.ofSubst (AttackerRules.kuApplyLawful Sig V.sym)
    fun x => .metaVar x) ⟨0⟩) 1

/-- **The edges from the witness's receipt** at `#1` into the `KD` premises of the rule `R`'s
step at the goal. -/
def directEdges (R : GLawfulProtocolRule Sig) : Ctx Sig :=
  R.rule.premises.zipIdx.filterMap fun (P, l) => match P with
    | .KD _ => some (.edge ⟨1⟩ 0 ⟨0⟩ l)
    | _ => none

/-- **The keyed term received and coerced at the goal**, for a step at the goal with a `KD`
premise (the `coerce`): the step (`goalStepCase`), the receipt of an honest output of the keyed
term at `#1` (`irecvWitness`), and the edge from that receipt's conclusion into the premise
(`directEdges`), the chain into it solved to its one link; no case for a step without a `KD`
premise.  The sender's cases of `keyedGraphCases` contain it: the received output has a sender
before the receipt. -/
def directCase (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig)
    (st : GLawfulProtocolRule Sig × Sig.GTermPattern) : List (Ctx Sig) :=
  match directEdges st.1 with
  | [] => []
  | es => [goalStepCase registry (keyedTerm V) st.2 st.1 2 6 ++ irecvWitness registry V ++ es]

/-- **The cases of the graph source**: for every step at the goal that `keyedStep` keeps, the
`directCase` where it has a `KD` premise, one case for each output that can send the keyed term
with its sender's step before it (`senderCase`), and one with the construction of the keyed term
before it, the step's parameters from `?2` up and its premises exploited from `#6` up (above the
witness's); and the construction of the keyed term at the goal. -/
def keyedGraphCases (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig)
    (collapse : Bool) : List (Ctx Sig) :=
  ((goalSteps registry (keyedStep V collapse)).flatMap fun st =>
    directCase registry V st ++
    ((keyedSenders registry V).map (senderCase registry V st) ++
     [goalStepCase registry (keyedTerm V) st.2 st.1 2 6 ++ builtWitness registry V])) ++
  [constructedCase registry V]

/-- **The keyed origin as a graph source** of `KU(sym(?0, ?1))`: the cases of `keyedGraphCases`,
where the registry logs every `KU` it concludes (`RegistryEvidence.kuConcluded`).  Its
certificate is `graphSource_extendsOn` (`KeyedOriginGraphSound.lean`), over every trace; without
the collapsing symbols (`collapse := false`), `graphSource_optimized_extendsOn`, over the traces
normal construction keeps. -/
def graphSource (registry : GRuleRegistry Sig) [E : RegistryEvidence registry] (V : View Sig)
    (collapse : Bool := true) : GraphSource Sig where
  goal := kuGoal (keyedTerm V)
  cases := fun _ _ => if E.kuConcluded then some (keyedGraphCases registry V collapse) else none

end Tamalean.Core.KeyedOrigin
