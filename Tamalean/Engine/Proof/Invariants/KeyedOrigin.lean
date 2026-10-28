import Tamalean.Engine.Proof.Invariants.InvariantCover
import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant
import Tamalean.Engine.Normalized.RegistryEvidence
import Tamalean.Engine.Proof.Sources.GraphSourceCases
import Tamalean.Engine.Theory.DestructorLayer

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
  rule for `sym`, `[KU(m), KU(k)] → KU(sym(m, k))` (`source`).

**The source refines `KU(sym(m, k))` only.**  Its cases record how the attacker gets the keyed
term, so that a trace can be built from a leaf they solved: the honest case records the
derivation that receives the output and lifts it (`extractLift []`) and the receipt's conclusion
`KD(sym(m, k))`; the construction case records the derivation `construct` and the step of the
construction rule at `m` and `k`.  The certificate proves every recorded conclusion and step.

The source has no schema for `KD(sym(m, k))`.  Where the attacker built the term, its `KD` comes
from an output that echoes it, and a construction case of `KD` could not name that output: it
would record no derivation, and no trace could be built through it.  A `KD` of a keyed term
falls to the model's other sources instead.  A model whose attacker takes the keyed term apart
(a destructor such as `getMessage(sign(m, k)) = m`) has generic `KD` sources that explain the
echo through the `KU` schema, and they record their derivations.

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
receipt of an honest output of the keyed term, a node of `irecv` whose `Out` premise the search
solves (`irecvWitness`), or the construction of the keyed term, a node of `sym`'s construction
rule (`builtWitness`).  Without the constructions at the builtin's symbols at the goal
(`collapse := false`) the source is the one for the traces normal construction keeps, where no
construction at a symbol of the theory logs the keyed term (`keyedCollapseStep`).

The proofs about these definitions are in `KeyedOriginSound.lean`, that the cases record their
steps in `KeyedOriginExact.lean`, and the graph source's certificate in
`KeyedOriginGraphSound.lean`.
-/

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

/-! ## Packaged as source refinements -/

/-- The case of an honest output of the keyed term: the attacker received the output
`Out(sym(m, k))` and lifted it to `KU` (`extractLift []`).  The receipt (`irecv`) concludes
`KD(sym(m, k))`, which the case records (`pathSteps` of the empty path). -/
def sentCase (sym : Sig.FunSym) (m k : Sig.GTermPattern) : FactSourceCase Sig :=
  { description := "sent by an honest role"
    ingredientFacts := [.Out (.func sym [m, k])]
    derivation := some (.extractLift [])
    concluded := pathSteps (.func sym [m, k]) [] }

/-- The case of a keyed term the attacker built from its message and its key: the ingredients
`KU(m)` and `KU(k)`, the derivation `construct`, and the step of Tamarin's construction rule for
`sym` (`AttackerRules.kuApplyLawful`) at `m` and `k`, which the case records (`built`). -/
def builtCaseKU (sym : Sig.FunSym) (m k : Sig.GTermPattern) : FactSourceCase Sig :=
  { description := "built from its message and key"
    ingredientFacts := [.KU m, .KU k]
    derivation := some .construct
    built := some ⟨AttackerRules.kuApplyLawful Sig sym, [m, k]⟩ }

/-- The cases of `KU(sym(m, k))`: an honest output of the keyed term, received and lifted to
`KU` (`extractLift []`), or built by the attacker from its message and its key. -/
def casesKU (sym : Sig.FunSym) (m k : Sig.GTermPattern) : List (FactSourceCase Sig) :=
  [sentCase sym m k, builtCaseKU sym m k]

/-- The refined sources of `KU(sym(m, k))`. -/
def refinedKU (_hk : Checked V registry thys axioms ps P) (m k : Sig.GTermPattern) :
    RefinedSources registry (.KU (.func V.sym [m, k])) where
  alternatives := fun _ _ => some (casesKU V.sym m k)

abbrev mv (i : Nat) : Sig.GTermPattern := .metaVar ⟨i⟩

/-- The refinement schema for `KU(sym(?0, ?1))`.  The query it gives the refinement is the
pattern under the matcher's substitution, unfolded (`GTermPattern.substList`), so that a proof
about the refinement needs no cast. -/
def originKU (hk : Checked V registry thys axioms ps P) : SourceRefinement registry where
  pattern := .KU (.func V.sym [mv 0, mv 1])
  sourcesFor := fun σ =>
    { registry.rawSources (.KU (.func V.sym (GTermPattern.substList σ.toSubst [mv 0, mv 1])))
      with refined := some (refinedKU hk (σ.toSubst ⟨0⟩) (σ.toSubst ⟨1⟩)) }

/-- **The keyed-origin sources** of a checked model: `KU` of `sym(?0, ?1)`. -/
def sources (hk : Checked V registry thys axioms ps P) : List (SourceRefinement registry) :=
  [originKU hk]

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

/-- **The witness of a received keyed term**: the step of `irecv` at `#1`, before the goal, that
received the honest output `Out(sym(?0, ?1))`, whose premise the case leaves open, and its
conclusion `KD(sym(?0, ?1))` next to it, as a chain's step records it (`stepRecord`). -/
def irecvWitness (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig) :
    Ctx Sig :=
  witnessCase registry (AttackerRules.irecv Sig) (fun _ => keyedTerm V) ⟨1⟩ 2 ++
    [.conclusionAt (.KD (keyedTerm V)) ⟨1⟩]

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

/-- **The cases of the graph source**: for every step at the goal that `keyedStep` keeps, with its
parameters from `?2` up and its premises exploited from `#6` up (above the witness's), one case
with the receipt of an honest output before it, and one with the construction of the keyed term
before it; and the construction of the keyed term at the goal. -/
def keyedGraphCases (registry : GRuleRegistry Sig) [RegistryEvidence registry] (V : View Sig)
    (collapse : Bool) : List (Ctx Sig) :=
  ((goalSteps registry (keyedStep V collapse)).flatMap fun st =>
    [goalStepCase registry (keyedTerm V) st.2 st.1 2 6 ++ irecvWitness registry V,
     goalStepCase registry (keyedTerm V) st.2 st.1 2 6 ++ builtWitness registry V]) ++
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
