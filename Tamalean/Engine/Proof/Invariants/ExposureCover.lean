module

public import Tamalean.Engine.Proof.Sources.AtomicSources
public import Tamalean.Engine.Proof.Sources.GraphSourceCases
import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Proof.Sources.GraphSources

/-!
# Where an honest fresh name can reach the attacker

Tamarin's precomputed source for `KU(~k)`, a key registered by

    rule Register_key: [ Fr(~k) ] --> [ !Sk($A, ~k), !Pubk($A, pk(~k)), Out(pk(~k)) ]

has the single case `Corrupt_Ltk` (the rule that outputs `~k`): `pk(~k)` hides the key, and
no other rule outputs it.  This file derives such sources generically, from the rules.

## Exposure

A fresh name `~n` is **exposed** in a term when it is reachable from the root through
*open* argument positions (`OpenTable`): the positions an attacker's deconstruction or the
theory's collapse can bring to the root, such as a signature's message or every argument of
a DH symbol, but not the argument of `pk` or a signature's key.  One law of the carrier is
assumed (`ExposureLaw`): normalizing an application never exposes what no normalized
argument exposes.  At the heads the analysis reads as argument-wise (`argw`) it assumes more,
that exposure passes through exactly the open positions (`ArgwiseExposure`): the carrier's
argument-wise heads, and the head of a ground equation (`verify`) that the table closes at every
position, whose normal form exposes no name whether the equation applies or not
(`groundArgwise`).

## The analysis

The attacker learns `~n` only by learning some term that exposes it.  Tracing such knowledge
backwards (`CyclicFactCover`-style, by strong induction on the trace), every step concluding
an exposing fact is examined through its rule, *uniformly* for protocol and attacker rules.
An exposing conclusion exposes `~n` in the value of some metavariable at a **site**
(`sites`), and each site is either

* a public name (an `isConst` side condition) — impossible;
* exposed in a premise the analysis follows (`strictSites`) — a back-edge;
* the name of an `Fr` premise of a rule other than the one that consumed `Fr(~n)` — ruled out
  by fresh-name uniqueness;
* otherwise **terminal**: a protocol output, which a case of the source then has.

The facts followed are the attacker's (`KU`, `KD`, `In`, `Out`) and the positions of protocol
facts that never carry an exposing value (`cleanPositions`, a greatest fixpoint), so that
state-carried public names and other rules' nonces do not become terminal.  The check that
every site is classified (`coverCheck`) is what the proofs read; it also checks that the
positions followed are closed, the one property of them the proofs need.  So a model computes
the analysis once, with compiled code, and the kernel checks its result at the positions it
followed, given as data (`entryValidAt`), without computing the fixpoint again.

## Through a union

A site is a back-edge when a followed premise certainly inherits its exposure.  The analysis
knows that along argument-wise heads, at their open positions, and along a union symbol of the
model applied to two arguments, at both (`strictSites`, which takes the model's union symbols).
The second is what follows the attacker's union deconstruction, `[KD (x ++ y)] --> [KD x]`
(`AttackerRules.kdUnionRule`, in every model over multiset union): its conclusion's site `x` is
a site of its premise.  It rests on a second law of the carrier, the converse of `ExposureLaw`
at a union (`UnionExposure`): the normal form of `x ++ y` exposes what the normal form of `x` or
of `y` exposes.  A union cancels nothing, so its carrier has the law
(`GTheory.UnionCarrier.unionExposure`, from the elements of the normal form); xor and the
Diffie-Hellman symbols do not, and are no union symbols.  Without union symbols the analysis is
what it was, and its check fails at a union deconstruction, whose site is then neither a
back-edge nor an output's.

## As a graph source

The analysis is also a graph source of `KU(?0)` (`graphSource`, `GraphSources.lean`), whose cases
are parts of a constraint graph: where the context pins `?0` as a name that an honest rule `Rs`
consumed, one case per step that can log the `KU` of a fresh name at the goal and per terminal
site of `Rs`'s analysis (`graphCases`).  The step at the goal is a `coerce`, whose `KD` premise
is left open, or a construction whose application can normalize to a fresh name, which the
carrier says (`CollapseLaw`: a symbol it leaves out never does; under xor `x ⊕ y` can be `~n`).
The witness is the site's step, as a node before the goal (`siteGraphCase`): the rule of the
site, with the queried name at the site where the rule pins it fresh.  The `coerce`'s `KD`
premise stays open: what solves it is left to the search, and a leaf where it stays open is not
solved.

The proofs about these definitions are in `ExposureCoverSound.lean`, and those about the graph
source in `ExposureGraphSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Exposure

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- `opn f i k`: argument `i` of an application of `f` to `k` arguments exposes. -/
abbrev OpenTable (Sig : GProtocolSignature) := Sig.FunSym → Nat → Nat → Bool

/-! ## Exposure of ground terms -/

mutual

/-- `~n` is reachable from the root of `t` through open positions. -/
def exposes (opn : OpenTable Sig) (n : Nat) : Sig.GTerm → Bool
  | .fresh m => decide (m = n)
  | .const _ => false
  | .func f args => exposesArgs opn n f args.length 0 args

/-- Some argument, from index `i` on, exposes at an open position. -/
def exposesArgs (opn : OpenTable Sig) (n : Nat) (f : Sig.FunSym) (k : Nat) :
    Nat → List Sig.GTerm → Bool
  | _, [] => false
  | i, a :: as => (opn f i k && exposes opn n a) || exposesArgs opn n f k (i + 1) as

end

/-- **The carrier's exposure law**: normalizing an application exposes a name only if some
normalized argument does. -/
def ExposureLaw (T : GTheory Sig) (opn : OpenTable Sig) : Prop :=
  ∀ n f ts, exposes opn n (T.normTerm (.func f ts)) = true →
    ∃ t ∈ ts, exposes opn n (T.normTerm t) = true

/-- **The converse of the exposure law at a union**: the normal form of an application of a union
symbol to two arguments exposes what the normal form of either argument exposes.  A model without
union symbols has it trivially (`unionExposure_nil`). -/
def UnionExposure (T : GTheory Sig) (opn : OpenTable Sig) (unions : List Sig.FunSym) : Prop :=
  ∀ u ∈ unions, ∀ (n : Nat) (x y : Sig.GTerm),
    exposes opn n (T.normTerm x) = true ∨ exposes opn n (T.normTerm y) = true →
      exposes opn n (T.normTerm (.func u [x, y])) = true

/-- The carrier fixes constants. -/
def ConstsFixed (T : GTheory Sig) : Prop := ∀ c, T.normTerm (.const c) = .const c

/-- **The carrier's law at the heads the analysis reads as argument-wise** (`argw`): the normal
form of an application exposes a name exactly when the application of the normalized arguments
does, through the open positions.  A head at which the carrier is argument-wise has it
(`argwiseExposure_argwise`).  So does the head of a ground equation (`verify`) that the table
closes at every position: its normal form is the equation's right-hand side or the application
itself, and neither exposes a name (`argwiseExposure_groundArgwise`). -/
def ArgwiseExposure (T : GTheory Sig) (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) : Prop :=
  ∀ f, argw f = true → ∀ n args,
    exposes opn n (T.normTerm (.func f args)) = exposes opn n (.func f (args.map T.normTerm))

/-! ## Sites of a pattern -/

section Sites

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)

mutual

/-- The metavariables through which `p`'s normalized value can expose a name: at a head `argw`
reads as argument-wise the open positions (`ArgwiseExposure`), elsewhere every position
(`ExposureLaw`). -/
def sites : Sig.GTermPattern → List TermMetaId
  | .metaVar m => [m]
  | .fresh _ | .const _ => []
  | .func f ps => sitesArgs f (argw f) ps.length 0 ps

def sitesArgs (f : Sig.FunSym) (strict : Bool) (k : Nat) :
    Nat → List Sig.GTermPattern → List TermMetaId
  | _, [] => []
  | i, p :: ps => (if !strict || opn f i k then sites p else []) ++ sitesArgs f strict k (i + 1) ps

end

mutual

/-- The metavariables whose exposure `p`'s normalized value certainly inherits: along the heads
`argw` reads as argument-wise, at open positions (`ArgwiseExposure`), and along a union symbol
(`unions`) applied to two arguments, at both (`UnionExposure`). -/
def strictSites (unions : List Sig.FunSym) : Sig.GTermPattern → List TermMetaId
  | .metaVar m => [m]
  | .fresh _ | .const _ => []
  | .func f ps =>
      if argw f then strictArgs unions f false ps.length 0 ps
      else if unions.contains f && ps.length == 2 then strictArgs unions f true 2 0 ps
      else []

/-- The strict sites of the arguments at the open positions, or at every position (`all`). -/
def strictArgs (unions : List Sig.FunSym) (f : Sig.FunSym) (all : Bool) (k : Nat) :
    Nat → List Sig.GTermPattern → List TermMetaId
  | _, [] => []
  | i, p :: ps =>
      (if all || opn f i k then strictSites unions p else []) ++
        strictArgs unions f all k (i + 1) ps

end

mutual

/-- Every name of the pattern is a public name. -/
def concretesConst : Sig.GTermPattern → Bool
  | .metaVar _ | .const _ => true
  | .fresh _ => false
  | .func _ ps => concretesConstList ps

def concretesConstList : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => concretesConst p && concretesConstList ps

end

end Sites

/-! ## The facts the analysis follows -/

/-- The terms through which a fact pattern is followed: an attacker fact's term, and the
positions `P` lists of a protocol fact. -/
def focusArgs (P : List (Sig.FactSym × Nat)) : GFactPattern Sig → List Sig.GTermPattern
  | .KU t | .KD t | .K t | .In t | .Out t => [t]
  | .Fr _ => []
  | .ProtoFact s args =>
      (args.zipIdx).filterMap fun (a, j) => if (s, j) ∈ P then some a else none

/-- The same on ground facts. -/
def focusTerms (P : List (Sig.FactSym × Nat)) : GFact Sig → List Sig.GTerm
  | .KU t | .KD t | .K t | .In t | .Out t => [t]
  | .Fr _ => []
  | .ProtoFact s args =>
      (args.zipIdx).filterMap fun (a, j) => if (s, j) ∈ P then some a else none

/-! ## Classifying sites -/

/-- How a site of a conclusion of a rule is accounted for. -/
inductive SiteKind
  /-- a public name: its value exposes nothing -/
  | pub
  /-- exposed in a followed premise: a back-edge -/
  | backEdge
  /-- the name of an `Fr` premise of a rule other than the registering one -/
  | freshOther
  /-- none of the above: an output the source records -/
  | terminal
  deriving DecidableEq

section Check

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
  (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)

/-- The kind of the site `m` of a conclusion of `R`, with `Rs` the rule that consumed the
name. -/
def classify (R : GLawfulProtocolRule Sig) (m : TermMetaId) : SiteKind :=
  if GTermCondition.isConst (.metaVar m) ∈ R.rule.sideConditions then .pub
  else if R.rule.premises.any (fun G =>
      (focusArgs P G).any fun q => decide (m ∈ strictSites argw opn unions q)) then .backEdge
  else if GFactPattern.Fr (.metaVar m) ∈ R.rule.premises ∧ R ≠ Rs then .freshOther
  else .terminal

/-- Whether a fact pattern is an output. -/
def isOut : GFactPattern Sig → Bool
  | .Out _ => true
  | _ => false

/-- Whether a rule concludes no attacker knowledge. -/
def noKnowledge (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F => match F with
    | .KU _ | .KD _ | .K _ => false
    | _ => true

/-- Every followed conclusion of `R` has only accounted-for sites; terminal ones only in
outputs of a rule that concludes no attacker knowledge. -/
def ruleCheck (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F =>
    (focusArgs P F).all fun q => concretesConst q &&
      (sites argw opn q).all fun m =>
        classify argw opn unions P Rs R m != .terminal || (isOut F && noKnowledge R)

/-- **The cover check**, over every rule of the registry. -/
def coverCheck (rules : List (GLawfulProtocolRule Sig)) : Bool :=
  rules.all (ruleCheck argw opn unions P Rs)

/-- The terminal sites: an output pattern of a rule and its site. -/
def terminalSites (rules : List (GLawfulProtocolRule Sig)) :
    List (GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId) :=
  rules.flatMap fun R => R.rule.conclusions.flatMap fun F => match F with
    | .Out q => (sites argw opn q).filterMap fun m =>
        if classify argw opn unions P Rs R m = .terminal then some (R, q, m) else none
    | _ => []

end Check

/-! ## The protocol positions that never carry an exposing value -/

section Clean

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
  (Rs : GLawfulProtocolRule Sig) (rules : List (GLawfulProtocolRule Sig))

/-- Every protocol fact position some rule concludes. -/
def protoPositions : List (Sig.FactSym × Nat) :=
  (rules.flatMap fun R => R.rule.conclusions.flatMap fun F => match F with
    | .ProtoFact s args => (List.range args.length).map (s, ·)
    | _ => []).eraseDups

/-- Every rule concluding the position has only accounted-for, non-terminal sites there,
assuming the positions `P` clean. -/
def positionClean (P : List (Sig.FactSym × Nat)) (sj : Sig.FactSym × Nat) : Bool :=
  rules.all fun R => R.rule.conclusions.all fun F => match F with
    | .ProtoFact s args =>
        if s = sj.1 then
          match args[sj.2]? with
          | some q => concretesConst q &&
              (sites argw opn q).all fun m => classify argw opn unions P Rs R m != .terminal
          | none => true
        else true
    | _ => true

/-- Drop the positions not clean under the current assumption, until nothing changes. -/
def cleanIter : Nat → List (Sig.FactSym × Nat) → List (Sig.FactSym × Nat)
  | 0, P => P
  | k + 1, P =>
      let P' := P.filter (positionClean argw opn unions Rs rules P)
      if P'.length = P.length then P else cleanIter k P'

/-- **The clean positions**: the greatest set of protocol fact positions that only ever
receive values exposing no name of `Rs`'s class, as far as the site analysis can tell.
(Untrusted: `coverCheck` re-checks that the result is closed, which is all the proofs need of
it; the greatest closed set has the fewest terminal sites.) -/
def cleanPositions : List (Sig.FactSym × Nat) :=
  let all := protoPositions rules
  cleanIter argw opn unions Rs rules (all.length + 1) all

end Clean

/-! ## The rule the context records at a slot -/

/-- The rule of the first node the context records at `slot`. -/
def ruleAtSlot? (ctx : Ctx Sig) (slot : TimeMetaId) : Option (GLawfulProtocolRule Sig) :=
  (ctx.filterMap fun c => match c with
    | .node s n => if s = slot then some n.rule else none
    | _ => none).head?

/-! ## Precomputed analyses

The analysis depends on the registry and on the rule that consumed the name, not on the
query's context, so a model can compute it once (Tamarin's precomputed sources): one entry
per registering rule.  What the proofs read of a table is that every entry is the analysis's at
some positions (`TableValid`): its cover check passes with them followed, and its sites are the
terminal ones.  A table written by hand is checked by `decide` with the positions computed
(`entryValid`).  A table the frontend emits comes with the positions the compiled analysis
followed, as data (`exposureAnalysis`), and the kernel checks the entries at them
(`tableValidAt`): the cover check needs the positions closed, not greatest, so the kernel does
not compute the fixpoint again. -/

/-- The analysis for the names one rule consumes: its terminal sites. -/
structure ExposureEntry (Sig : GProtocolSignature) where
  rule : GLawfulProtocolRule Sig
  sites : List (GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId)

/-- **An entry is the analysis's at the protocol fact positions `P`**: its cover check passes
with `P` followed, and its sites are the terminal ones.  The check passes only where `P` is
closed: a position of `P` that a rule's conclusion fills with a value that may expose the name is
a terminal site of a protocol fact, which the check rejects.  The proofs need no more of `P`;
the greatest closed set, `cleanPositions`, gives the fewest terminal sites. -/
def entryValidAt (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) (P : List (Sig.FactSym × Nat))
    (e : ExposureEntry Sig) : Bool :=
  coverCheck argw opn unions P e.rule rules &&
    decide (e.sites = terminalSites argw opn unions P e.rule rules)

/-- An entry is the analysis's: valid at the clean positions of its rule, which this check
computes. -/
def entryValid (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) (e : ExposureEntry Sig) : Bool :=
  entryValidAt argw opn unions rules (cleanPositions argw opn unions e.rule rules) e

/-- **The check of a table with the positions each entry's analysis followed**, `Ps`, one list
per entry, in the table's order: every entry is valid at its positions (`entryValidAt`).  The
positions are untrusted data; the check needs them closed only, so it does not compute the
fixpoint that produced them. -/
def tableValidAt (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) :
    List (ExposureEntry Sig) → List (List (Sig.FactSym × Nat)) → Bool
  | [], [] => true
  | e :: es, P :: Ps =>
      entryValidAt argw opn unions rules P e && tableValidAt argw opn unions rules es Ps
  | _, _ => false

/-- **What the proofs read of a table**: every entry is the analysis's at some positions
(`entryValidAt`).  A table checked with its positions computed (`entryValid`) or given
(`tableValidAt`) has it (`TableValid.of_entryValid`, `TableValid.of_tableValidAt`). -/
def TableValid (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) (table : List (ExposureEntry Sig)) : Prop :=
  ∀ e ∈ table, ∃ P, entryValidAt argw opn unions rules P e = true

/-- **The analysis**: for every non-attacker rule consuming an `Fr` fact whose check passes, its
entry and the positions it followed (`cleanPositions`), which the check of an emitted table reads
(`tableValidAt`). -/
def exposureAnalysis (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) :
    List (ExposureEntry Sig × List (Sig.FactSym × Nat)) :=
  (rules.filter fun R => R.rule.premises.any fun F => match F with
    | .Fr _ => true
    | _ => false).filterMap fun R =>
      let P := cleanPositions argw opn unions R rules
      if coverCheck argw opn unions P R rules then
        some (⟨R, terminalSites argw opn unions P R rules⟩, P)
      else none

/-- Compute the table: the analysis's entries. -/
def exposureTable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) : List (ExposureEntry Sig) :=
  (exposureAnalysis argw opn unions rules).map (·.1)

/-! ## The analysis as a graph source -/

/-- **The collapse law of a carrier**: an application of a symbol that `collapse` leaves out
never normalizes to a fresh name.  Every constructor of a carrier without a collapsing
constructor law has it (`collapseLaw_of_freshSafeOnConstructors`).  The symbols of xor and of
Diffie-Hellman do not: `x ⊕ y` and `inv(inv(x))` can be a fresh name. -/
def CollapseLaw (T : GTheory Sig) (collapse : Sig.FunSym → Bool) : Prop :=
  ∀ f, collapse f = false → ∀ args, ¬ (T.normTerm (.func f args)).IsFresh

/-- **An action `KU p` of the rule `R` that can log a fresh name that the rule `Rs` consumed**,
by the collapse law `collapse`: a metavariable the rule sorts no public name, and whose `Fr` it
takes only if it is `Rs` (two steps that take one fresh name are one, `fresh_consumed_unique`);
an application of arguments of a symbol `collapse` names (one without arguments exposes no name,
`ExposureLaw`); a fresh name; no public name. -/
def nameStep (collapse : Sig.FunSym → Bool) (Rs R : GLawfulProtocolRule Sig) :
    Sig.GTermPattern → Bool
  | .metaVar x =>
      !decide (GTermCondition.isConst (.metaVar x) ∈ R.rule.sideConditions) &&
        !(decide (GFactPattern.Fr (.metaVar x) ∈ R.rule.premises) && !decide (R = Rs))
  | .func f ps => collapse f && !ps.isEmpty
  | .fresh _ => true
  | .const _ => false

/-- **The instance of a site's witness**: the queried name, `?0`, at the site where the rule pins
it fresh (`pinned`), and a new metavariable `?(1 + x)` for every other parameter `x`. -/
def siteWitnessSubst (pinned : Bool) (m : TermMetaId) : TermMetaId → Sig.GTermPattern :=
  fun x => if pinned && decide (x = m) then .metaVar ⟨0⟩ else .metaVar ⟨1 + x.val⟩

/-- **The graph case of a step at the goal and a terminal site**: the step at `#0` that logs
`KU(?0)` (`goalStepCase`), its parameters above the site's, its premises exploited above the
site's; and the site's step at `#1`, before it, its premises exploited from `#2`
(`witnessCase`), with the instance `siteWitnessSubst`. -/
def siteGraphCase (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (step : GLawfulProtocolRule Sig × Sig.GTermPattern)
    (site : GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId) : Ctx Sig :=
  let pinned := decide (GTermCondition.isFresh (.metaVar site.2.2) ∈ site.1.rule.sideConditions)
  goalStepCase registry (.metaVar ⟨0⟩) step.2 step.1 (1 + Node.paramCeil site.1)
      (2 + 2 * site.1.rule.premises.length) ++
    witnessCase registry site.1 (siteWitnessSubst pinned site.2.2) ⟨1⟩ 2

/-- **The cases of the graph source at `KU(t)`**, in the context `ctx`: where the registry logs
every `KU` it concludes (`RegistryEvidence.kuConcluded`) and the context pins `t` as a name that
an honest rule `Rs` consumed (`AtomicSources.honestFreshSlot?`, read on the context's source view
as the fact-state source reads it), the cases of every step that can log the name at the goal
(`goalSteps` by `nameStep`) and every terminal site of `Rs`'s entry of the table, step by step;
`none` where the context pins no such name or the table has no entry for `Rs`. -/
def graphCases (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (collapse : Sig.FunSym → Bool) (table : List (ExposureEntry Sig)) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) : Option (List (Ctx Sig)) :=
  if !E.kuConcluded then none else
  let view := ctx.sourceView
  match AtomicSources.honestFreshSlot? t view with
  | none => none
  | some s =>
    match ruleAtSlot? view s with
    | none => none
    | some Rs =>
      -- the name comparison first: cheap, and it fails for every entry but one
      match table.find? (fun e => e.rule.rule.name == Rs.rule.name && decide (e.rule = Rs)) with
      | none => none
      | some e =>
          some ((goalSteps registry (nameStep collapse Rs)).flatMap fun st =>
            e.sites.map (siteGraphCase registry st))

/-- **The exposure analysis as a graph source** of `KU(?0)`, from a precomputed table: the cases
of `graphCases` at the use's term for `?0`.  Its certificate is `graphSource_extendsOn`
(`ExposureGraphSound.lean`). -/
def graphSource (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (collapse : Sig.FunSym → Bool) (table : List (ExposureEntry Sig)) : GraphSource Sig where
  goal := kuGoal (.metaVar ⟨0⟩)
  cases := fun u ctx => graphCases registry collapse table (u.termOf ⟨0⟩) ctx

end Tamalean.Core.Exposure
