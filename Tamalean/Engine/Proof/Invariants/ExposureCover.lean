module

public import Tamalean.Engine.Proof.Sources.AtomicSources
public import Tamalean.Engine.Proof.Sources.GraphSourceCases
import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Proof.Sources.GraphSources

/-!
# Where an honest fresh name, or an application of a protocol symbol, can reach the attacker

Tamarin's precomputed source for `KU(~k)`, a key registered by

    rule Register_key: [ Fr(~k) ] --> [ !Sk($A, ~k), !Pubk($A, pk(~k)), Out(pk(~k)) ]

has the single case `Corrupt_Ltk` (the rule that outputs `~k`): `pk(~k)` hides the key, and
no other rule outputs it.  Its precomputed source for `KU(pk(x))` has two: the attacker's
construction of `pk`, and `Register_key`'s output.  This file derives such sources generically,
from the rules, with one analysis whose **target** (`Target`) is the fresh names a rule draws or
the applications of one protocol symbol.

## Targets

The analysis follows a value `V` of the target: a fresh name `~n` a rule drew, or a term
`f(t1, …, tk)` headed by the symbol.  Everything below is stated for `V` and is the same for both
targets but three things, read off the target: the goal of the source (`KU(?0)`, or
`KU(f(?0, …, ?k-1))`, `Target.goalTerm`); the sites in a rule's conclusion where an application of
the symbol itself can be `V` (`appSites`, none for a name); and the metavariables pinned to another
fresh name, which for a name are ruled out by fresh-name uniqueness (`Target.freshOther`, none for a
symbol).

## Exposure

A value `V` is **exposed** in a term when it is reachable from the root through
*open* argument positions (`OpenTable`): the positions an attacker's deconstruction or the
theory's collapse can bring to the root, such as a signature's message or every argument of
a DH symbol, but not the argument of `pk` or a signature's key.  One law of the carrier is
assumed (`Law`): normalizing an application never exposes what no normalized
argument exposes, but where the normal form is `V` itself.  At the heads the analysis reads as
argument-wise (`argw`) it assumes more, that exposure passes through exactly the open positions (`ArgwiseExposure`): the carrier's
argument-wise heads, and the head of a ground equation (`verify`) that the table closes at every
position, whose normal form exposes no value whether the equation applies or not
(`groundArgwise`).

## The analysis

The attacker learns `V` only by learning some term that exposes it.  Tracing such knowledge
backwards (`CyclicFactCover`-style, by strong induction on the trace), every step concluding
an exposing fact is examined through its rule, *uniformly* for protocol and attacker rules.
An exposing conclusion exposes `V` in the value of some metavariable at a **site**
(`sites`), or, for a symbol, is an application of it there (`appSites`); and each metavariable site
is either

* a public name (an `isConst` side condition) — impossible;
* exposed in a premise the analysis follows (`strictSites`) — a back-edge;
* for a name, the name of an `Fr` premise of a rule other than the one that consumed `Fr(~n)` —
  ruled out by fresh-name uniqueness;
* otherwise **terminal**: a protocol output, which a case of the source then has.

An application site is a protocol output, or the attacker's construction of the symbol.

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

The analysis is also a graph source of the target's goal (`graphSource` for names,
`headGraphSource` for a symbol, `GraphSources.lean`), whose cases are parts of a constraint graph
(`entryCases`): for names, where the context pins `?0` as a name that an honest rule `Rs`
consumed, one case per step that can log the goal and per terminal site of `Rs`'s analysis
(`graphCases`); for a symbol, the same, and the attacker's construction of the symbol.  The step at
the goal is a `coerce`, whose `KD` premise is left open, the construction of the symbol, or a
construction whose application can normalize to a value of the target, which the carrier says
(`CollapseAt`: a symbol it leaves out never does; under xor `x ⊕ y` can be `~n`).
The witness is the site's step, as a node before the goal (`siteGraphCase`): the rule of the
site, with the queried name at the site where the rule pins it fresh.  The `coerce`'s `KD`
premise stays open: what solves it is left to the search, and a leaf where it stays open is not
solved.

The proofs about these definitions are in `ExposureCoverSound.lean`, and those about the graph
source in `ExposureGraphSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Exposure

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- `opn f i k`: argument `i` of an application of `f` to `k` arguments exposes. -/
abbrev OpenTable (Sig : GProtocolSignature) := Sig.FunSym → Nat → Nat → Bool

/-! ## Exposure of ground terms -/

mutual

/-- `V` is reachable from the root of `t` through open positions: a fresh name `~n` (`V = ~n`),
or a term headed by a protocol symbol. -/
def exposes (opn : OpenTable Sig) (V : Sig.GTerm) : Sig.GTerm → Bool
  | .fresh m => decide (GTerm.fresh m = V)
  | .const c => decide (GTerm.const c = V)
  | .func f args => decide (GTerm.func f args = V) || exposesArgs opn V f args.length 0 args

/-- Some argument, from index `i` on, exposes `V` at an open position. -/
def exposesArgs (opn : OpenTable Sig) (V : Sig.GTerm) (f : Sig.FunSym) (k : Nat) :
    Nat → List Sig.GTerm → Bool
  | _, [] => false
  | i, a :: as => (opn f i k && exposes opn V a) || exposesArgs opn V f k (i + 1) as

end

/-! ## The carrier's law -/

/-- **The carrier's law at a value `V` the analysis traces**: normalizing an application of `f`
exposes `V` only where the application is one of `V`'s head and its normal form is `V`, or some
normalized argument exposes `V`, at an open position where the analysis reads `f` as
argument-wise (`argw`); at such a head, an argument at an open position passes its exposure up;
and an application of a union symbol (`unions`) to two arguments exposes what either normalized
argument exposes.  At a fresh name it is the name laws below (`ExposureLaw`, `ArgwiseExposure`,
`UnionExposure`, `law_fresh`); over a certified theory with a layer of equations it holds at
every name and every application of a symbol at which the carrier is argument-wise, from the
theory's layer-atom law (`law_theoryNorm`). -/
structure Law (T : GTheory Sig) (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (unions : List Sig.FunSym) (V : Sig.GTerm) : Prop where
  exposure : ∀ f ts, exposes opn V (T.normTerm (.func f ts)) = true →
    (∃ us, V = .func f us ∧ T.normTerm (.func f ts) = V) ∨
      ∃ j t, ts[j]? = some t ∧ (!argw f || opn f j ts.length) = true ∧
        exposes opn V (T.normTerm t) = true
  argwise : ∀ f, argw f = true → ∀ ts j t, ts[j]? = some t → opn f j ts.length = true →
    exposes opn V (T.normTerm t) = true → exposes opn V (T.normTerm (.func f ts)) = true
  union : ∀ u ∈ unions, ∀ x y : Sig.GTerm,
    exposes opn V (T.normTerm x) = true ∨ exposes opn V (T.normTerm y) = true →
      exposes opn V (T.normTerm (.func u [x, y])) = true

/-- **The carrier's exposure law at names**: normalizing an application exposes a name only if
some normalized argument does. -/
def ExposureLaw (T : GTheory Sig) (opn : OpenTable Sig) : Prop :=
  ∀ n f ts, exposes opn (.fresh n) (T.normTerm (.func f ts)) = true →
    ∃ t ∈ ts, exposes opn (.fresh n) (T.normTerm t) = true

/-- **The converse of the exposure law at a union**: the normal form of an application of a union
symbol to two arguments exposes what the normal form of either argument exposes.  A model without
union symbols has it trivially (`unionExposure_nil`). -/
def UnionExposure (T : GTheory Sig) (opn : OpenTable Sig) (unions : List Sig.FunSym) : Prop :=
  ∀ u ∈ unions, ∀ (n : Nat) (x y : Sig.GTerm),
    exposes opn (.fresh n) (T.normTerm x) = true ∨ exposes opn (.fresh n) (T.normTerm y) = true →
      exposes opn (.fresh n) (T.normTerm (.func u [x, y])) = true

/-- The carrier fixes constants. -/
def ConstsFixed (T : GTheory Sig) : Prop := ∀ c, T.normTerm (.const c) = .const c

/-- **The carrier's law at the heads the analysis reads as argument-wise** (`argw`), at names:
the normal form of an application exposes a name exactly when the application of the normalized
arguments does, through the open positions.  A head at which the carrier is argument-wise has it
(`argwiseExposure_argwise`).  So does the head of a ground equation (`verify`) that the table
closes at every position: its normal form is the equation's right-hand side or the application
itself, and neither exposes a name (`argwiseExposure_groundArgwise`). -/
def ArgwiseExposure (T : GTheory Sig) (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) : Prop :=
  ∀ f, argw f = true → ∀ n args,
    exposes opn (.fresh n) (T.normTerm (.func f args)) =
      exposes opn (.fresh n) (.func f (args.map T.normTerm))

/-! ## What the analysis traces -/

/-- **The target of an analysis**: the fresh names that an honest rule `Rs` consumes (in an `Fr`
premise), or the terms headed by a protocol symbol `f`. -/
inductive Target (Sig : GProtocolSignature) where
  | name (Rs : GLawfulProtocolRule Sig)
  | head (f : Sig.FunSym)

/-- The target's head symbol, if it has one. -/
def Target.head? : Target Sig → Option Sig.FunSym
  | .name _ => none
  | .head f => some f

/-- The goal's term: `f(?0, …, ?k-1)`. -/
def headGoalTerm (f : Sig.FunSym) (k : Nat) : Sig.GTermPattern :=
  .func f ((List.range k).map fun i => .metaVar ⟨i⟩)

/-- The number of metavariables of the goal of the target's source. -/
def Target.arity : Target Sig → Nat
  | .name _ => 1
  | .head f => Sig.funArity f

/-- The term of the goal of the target's source, `KU` of it: `?0` for a name, `f(?0, …, ?k-1)`
for a head. -/
def Target.goalTerm : Target Sig → Sig.GTermPattern
  | .name _ => .metaVar ⟨0⟩
  | .head f => headGoalTerm f (Sig.funArity f)

/-- **A metavariable of `R` whose value is a fresh name other than the target's**: for a name,
the name of an `Fr` premise of a rule other than `Rs` (fresh-name uniqueness); for a head, any
fresh name. -/
def Target.freshOther (R : GLawfulProtocolRule Sig) (m : TermMetaId) : Target Sig → Bool
  | .name Rs => decide (GFactPattern.Fr (.metaVar m) ∈ R.rule.premises) && !decide (R = Rs)
  | .head _ => decide (GTermCondition.isFresh (.metaVar m) ∈ R.rule.sideConditions) ||
      decide (GFactPattern.Fr (.metaVar m) ∈ R.rule.premises)

/-- Whether the target is the names `Rs` consumes; the rules' names first, which is cheap and
fails for every rule but one. -/
def Target.isName (Rs : GLawfulProtocolRule Sig) : Target Sig → Bool
  | .name R => R.rule.name == Rs.rule.name && decide (R = Rs)
  | .head _ => false

/-! ## Sites of a pattern -/

section Sites

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)

mutual

/-- The metavariables through which `p`'s normalized value can expose a value: at a head `argw`
reads as argument-wise the open positions, elsewhere every position (`Law`). -/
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

/-- The applications of `hd` in `p` whose normalized value can be a value headed by `hd` that
`p`'s normalized value exposes: along the positions `sites` follows. -/
def headSites (hd : Sig.FunSym) : Sig.GTermPattern → List Sig.GTermPattern
  | .metaVar _ | .fresh _ | .const _ => []
  | .func g ps =>
      (if g = hd then [.func g ps] else []) ++ headSitesArgs hd g (argw g) ps.length 0 ps

def headSitesArgs (hd g : Sig.FunSym) (strict : Bool) (k : Nat) :
    Nat → List Sig.GTermPattern → List Sig.GTermPattern
  | _, [] => []
  | i, p :: ps =>
      (if !strict || opn g i k then headSites hd p else []) ++
        headSitesArgs hd g strict k (i + 1) ps

end

/-- **The application sites of `p` for a target**: none for a name, the applications of the head
otherwise (`headSites`). -/
def appSites (tgt : Target Sig) (p : Sig.GTermPattern) : List Sig.GTermPattern :=
  match tgt.head? with
  | none => []
  | some hd => headSites argw opn hd p

mutual

/-- The metavariables whose exposure `p`'s normalized value certainly inherits: along the heads
`argw` reads as argument-wise, at open positions (`Law.argwise`), and along a union symbol
(`unions`) applied to two arguments, at both (`Law.union`). -/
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
positions `P` lists of a protocol fact.  A `K` fact, the textbook attacker's knowledge, which no
rule below it concludes (`GRuleRegistry.noKB`), is not followed. -/
def focusArgs (P : List (Sig.FactSym × Nat)) : GFactPattern Sig → List Sig.GTermPattern
  | .KU t | .KD t | .In t | .Out t => [t]
  | .Fr _ | .K _ => []
  | .ProtoFact s args =>
      (args.zipIdx).filterMap fun (a, j) => if (s, j) ∈ P then some a else none

/-- The same on ground facts. -/
def focusTerms (P : List (Sig.FactSym × Nat)) : GFact Sig → List Sig.GTerm
  | .KU t | .KD t | .In t | .Out t => [t]
  | .Fr _ | .K _ => []
  | .ProtoFact s args =>
      (args.zipIdx).filterMap fun (a, j) => if (s, j) ∈ P then some a else none

/-! ## Classifying sites -/

/-- How a metavariable site of a conclusion of a rule is accounted for. -/
inductive SiteKind
  /-- a public name: its value exposes nothing -/
  | pub
  /-- exposed in a followed premise: a back-edge -/
  | backEdge
  /-- a fresh name other than the target's (`Target.freshOther`) -/
  | freshOther
  /-- none of the above: an output the source records -/
  | terminal
  deriving DecidableEq

/-- **A site the analysis stops at**, in a conclusion of a rule: a terminal metavariable site of
an output, an application site of an output, or an application site of a `KU` conclusion (a
construction). -/
inductive Site (Sig : GProtocolSignature) where
  | mvar (m : TermMetaId)
  | out (q : Sig.GTermPattern)
  | ku (q : Sig.GTermPattern)
  deriving DecidableEq

/-- Whether a site is in a `KU` conclusion: a construction. -/
def Site.isKU : Site Sig → Bool
  | .ku _ => true
  | _ => false

section Check

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
  (P : List (Sig.FactSym × Nat)) (tgt : Target Sig)

/-- The kind of the metavariable site `m` of a conclusion of `R`. -/
def classify (R : GLawfulProtocolRule Sig) (m : TermMetaId) : SiteKind :=
  if GTermCondition.isConst (.metaVar m) ∈ R.rule.sideConditions then .pub
  else if R.rule.premises.any (fun G =>
      (focusArgs P G).any fun q => decide (m ∈ strictSites argw opn unions q)) then .backEdge
  else if tgt.freshOther R m then .freshOther
  else .terminal

/-- Whether a fact pattern is an output. -/
def isOut : GFactPattern Sig → Bool
  | .Out _ => true
  | _ => false

/-- Whether a fact pattern is a `KU` fact. -/
def isKU : GFactPattern Sig → Bool
  | .KU _ => true
  | _ => false

/-- Whether a rule concludes no attacker knowledge, `KU` or `KD`.  A rule that concludes `K`, the
textbook attacker's knowledge, which no rule below it concludes (`GRuleRegistry.noKB`), fails
too. -/
def noKnowledge (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F => match F with
    | .KU _ | .KD _ | .K _ => false
    | _ => true

/-- Every followed conclusion of `R` has only accounted-for sites: terminal metavariable sites and
application sites only in outputs of a rule that concludes no attacker knowledge, and
application sites also in `KU` conclusions. -/
def ruleCheck (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F =>
    (focusArgs P F).all fun q => concretesConst q &&
      (sites argw opn q).all (fun m =>
        classify argw opn unions P tgt R m != .terminal || (isOut F && noKnowledge R)) &&
      ((appSites argw opn tgt q).isEmpty || (isOut F && noKnowledge R) || isKU F)

/-- **The cover check**, over every rule of the registry. -/
def coverCheck (rules : List (GLawfulProtocolRule Sig)) : Bool :=
  rules.all (ruleCheck argw opn unions P tgt)

/-- The sites the analysis stops at, rule by rule: the terminal metavariable sites and the
application sites of each output, and the application sites of each `KU` conclusion. -/
def terminalSites (rules : List (GLawfulProtocolRule Sig)) :
    List (GLawfulProtocolRule Sig × Site Sig) :=
  rules.flatMap fun R => R.rule.conclusions.flatMap fun F => match F with
    | .Out q =>
        ((sites argw opn q).filterMap fun m =>
          if classify argw opn unions P tgt R m = .terminal then some (R, Site.mvar m) else none) ++
        (appSites argw opn tgt q).map fun q' => (R, Site.out q')
    | .KU q => (appSites argw opn tgt q).map fun q' => (R, Site.ku q')
    | _ => []

end Check

/-! ## The protocol positions that never carry an exposing value -/

section Clean

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
  (tgt : Target Sig) (rules : List (GLawfulProtocolRule Sig))

/-- Every protocol fact position some rule concludes. -/
def protoPositions : List (Sig.FactSym × Nat) :=
  (rules.flatMap fun R => R.rule.conclusions.flatMap fun F => match F with
    | .ProtoFact s args => (List.range args.length).map (s, ·)
    | _ => []).eraseDups

/-- Every rule concluding the position has only accounted-for, non-terminal sites there, and no
application site, assuming the positions `P` clean. -/
def positionClean (P : List (Sig.FactSym × Nat)) (sj : Sig.FactSym × Nat) : Bool :=
  rules.all fun R => R.rule.conclusions.all fun F => match F with
    | .ProtoFact s args =>
        if s = sj.1 then
          match args[sj.2]? with
          | some q => concretesConst q && (appSites argw opn tgt q).isEmpty &&
              (sites argw opn q).all fun m => classify argw opn unions P tgt R m != .terminal
          | none => true
        else true
    | _ => true

/-- Drop the positions not clean under the current assumption, until nothing changes. -/
def cleanIter : Nat → List (Sig.FactSym × Nat) → List (Sig.FactSym × Nat)
  | 0, P => P
  | k + 1, P =>
      let P' := P.filter (positionClean argw opn unions tgt rules P)
      if P'.length = P.length then P else cleanIter k P'

/-- **The clean positions**: the greatest set of protocol fact positions that only ever
receive values exposing no value of the target, as far as the site analysis can tell.
(Untrusted: `coverCheck` re-checks that the result is closed, which is all the proofs need of
it; the greatest closed set has the fewest terminal sites.) -/
def cleanPositions : List (Sig.FactSym × Nat) :=
  let all := protoPositions rules
  cleanIter argw opn unions tgt rules (all.length + 1) all

end Clean

/-! ## The rule the context records at a slot -/

/-- The rule of the first node the context records at `slot`. -/
def ruleAtSlot? (ctx : Ctx Sig) (slot : TimeMetaId) : Option (GLawfulProtocolRule Sig) :=
  (ctx.filterMap fun c => match c with
    | .node s n => if s = slot then some n.rule else none
    | _ => none).head?

/-! ## Precomputed analyses

The analysis depends on the registry and its target, not on the query's context, so a model can
compute it once (Tamarin's precomputed sources): one entry per target.  What the proofs read of a
table is that every entry is the analysis's at some positions (`TableValid`): its cover check
passes with them followed, and its sites are the terminal ones.  A table written by hand is
checked by `decide` with the positions computed (`entryValid`).  A table the frontend emits comes
with the positions the compiled analysis followed, as data (`exposureAnalysis`), and the kernel
checks the entries at them (`tableValidAt`): the cover check needs the positions closed, not
greatest, so the kernel does not compute the fixpoint again. -/

/-- The analysis for one target: the sites it stops at. -/
structure ExposureEntry (Sig : GProtocolSignature) where
  target : Target Sig
  sites : List (GLawfulProtocolRule Sig × Site Sig)

/-- **An entry is the analysis's at the protocol fact positions `P`**: its cover check passes
with `P` followed, and its sites are the terminal ones.  The check passes only where `P` is
closed: a position of `P` that a rule's conclusion fills with a value that may expose the target
is a terminal site of a protocol fact, which the check rejects.  The proofs need no more of `P`;
the greatest closed set, `cleanPositions`, gives the fewest terminal sites. -/
def entryValidAt (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) (P : List (Sig.FactSym × Nat))
    (e : ExposureEntry Sig) : Bool :=
  coverCheck argw opn unions P e.target rules &&
    decide (e.sites = terminalSites argw opn unions P e.target rules)

/-- An entry is the analysis's: valid at the clean positions of its target, which this check
computes. -/
def entryValid (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) (e : ExposureEntry Sig) : Bool :=
  entryValidAt argw opn unions rules (cleanPositions argw opn unions e.target rules) e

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

/-- **The analysis of some targets**: for every target whose check passes, its entry and the
positions it followed (`cleanPositions`), which the check of an emitted table reads
(`tableValidAt`). -/
def analysis (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) (targets : List (Target Sig)) :
    List (ExposureEntry Sig × List (Sig.FactSym × Nat)) :=
  targets.filterMap fun tgt =>
    let P := cleanPositions argw opn unions tgt rules
    if coverCheck argw opn unions P tgt rules then
      some (⟨tgt, terminalSites argw opn unions P tgt rules⟩, P)
    else none

/-- **The analysis of fresh names**: one target per non-attacker rule consuming an `Fr` fact. -/
def exposureAnalysis (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) :
    List (ExposureEntry Sig × List (Sig.FactSym × Nat)) :=
  analysis argw opn unions rules ((rules.filter fun R => R.rule.premises.any fun F => match F with
    | .Fr _ => true
    | _ => false).map .name)

/-- Compute the table of fresh names: the analysis's entries. -/
def exposureTable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) : List (ExposureEntry Sig) :=
  (exposureAnalysis argw opn unions rules).map (·.1)

/-- **The analysis of the terms headed by a protocol symbol**, one target per symbol `keep`
keeps. -/
def headAnalysis (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) (keep : Sig.FunSym → Bool) :
    List (ExposureEntry Sig × List (Sig.FactSym × Nat)) :=
  analysis argw opn unions rules ((Sig.funSymbols.filter keep).map .head)

/-- Every target of the table is a symbol `argw` keeps, where the carrier is argument-wise:
checked by `decide`. -/
def headsArgwiseB (argw : Sig.FunSym → Bool) (table : List (ExposureEntry Sig)) : Bool :=
  table.all fun e => match e.target with
    | .head f => argw f
    | .name _ => false

/-! ## The analysis as a graph source -/

/-- **The collapse law of a carrier**: an application of a symbol that `collapse` leaves out
never normalizes to a fresh name.  Every constructor of a carrier without a collapsing
constructor law has it (`collapseLaw_of_freshSafeOnConstructors`).  The symbols of xor and of
Diffie-Hellman do not: `x ⊕ y` and `inv(inv(x))` can be a fresh name. -/
def CollapseLaw (T : GTheory Sig) (collapse : Sig.FunSym → Bool) : Prop :=
  ∀ f, collapse f = false → ∀ args, ¬ (T.normTerm (.func f args)).IsFresh

/-- **The collapse law at a value `V`**: an application of a symbol that `collapse` leaves out
normalizes to `V` only where it is `V`'s head.  The collapse law gives it at every name
(`collapseAt_fresh`). -/
def CollapseAt (T : GTheory Sig) (collapse : Sig.FunSym → Bool) (V : Sig.GTerm) : Prop :=
  ∀ f, collapse f = false → ∀ args, T.normTerm (.func f args) = V → ∃ us, V = .func f us

/-- **An action `KU p` of the rule `R` that can log a value of the target**, by the collapse law
`collapse`: a metavariable the rule sorts no public name, nor a fresh name other than the
target's (`Target.freshOther`); an application of the target's head, or of arguments of a symbol
`collapse` names (one without arguments exposes nothing but itself, `Law`); a fresh name, for a
name; no public name. -/
def targetStep (collapse : Sig.FunSym → Bool) (tgt : Target Sig) (R : GLawfulProtocolRule Sig) :
    Sig.GTermPattern → Bool
  | .metaVar x =>
      !decide (GTermCondition.isConst (.metaVar x) ∈ R.rule.sideConditions) &&
        !tgt.freshOther R x
  | .func f ps => decide (tgt.head? = some f) || (collapse f && !ps.isEmpty)
  | .fresh _ => tgt.head?.isNone
  | .const _ => false

/-- The metavariable a witness pins to the goal's value: a site where the rule pins the value
fresh, which is then the target's name. -/
def Site.pin (R : GLawfulProtocolRule Sig) : Site Sig → Option TermMetaId
  | .mvar m => if GTermCondition.isFresh (.metaVar m) ∈ R.rule.sideConditions then some m
      else none
  | _ => none

/-- **The instance of a site's witness**: the goal's term at the pinned metavariable, and a new
metavariable `?(k + x)` for every other parameter `x`, `k` the goal's arity. -/
def witnessSubst (tgt : Target Sig) (pin : Option TermMetaId) : TermMetaId → Sig.GTermPattern :=
  fun x => if pin = some x then tgt.goalTerm else .metaVar ⟨tgt.arity + x.val⟩

/-- The equation of a site: the goal's term is the site's application, under the witness's
instance; none for a metavariable site. -/
def Site.equations (tgt : Target Sig) : Site Sig → Ctx Sig
  | .mvar _ => []
  | .out q | .ku q => [Constraint.eqTerm tgt.goalTerm (q.subst (witnessSubst tgt none))]

/-- **The witness of a site**: the site's step at `#1`, before the goal, its premises exploited
from `#2` (`witnessCase`), and the equation of the site. -/
def siteWitness (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (tgt : Target Sig)
    (site : GLawfulProtocolRule Sig × Site Sig) : Ctx Sig :=
  witnessCase registry site.1 (witnessSubst tgt (site.2.pin site.1)) ⟨1⟩ 2 ++
    site.2.equations tgt

/-- **The graph case of a step at the goal and a site of an output**: the step at `#0` that logs
the goal (`goalStepCase`), its parameters above the site's, its premises exploited above the
site's; and the site's witness (`siteWitness`). -/
def siteGraphCase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (tgt : Target Sig)
    (step : GLawfulProtocolRule Sig × Sig.GTermPattern)
    (site : GLawfulProtocolRule Sig × Site Sig) : Ctx Sig :=
  goalStepCase registry tgt.goalTerm step.2 step.1 (tgt.arity + Node.paramCeil site.1)
      (2 + 2 * site.1.rule.premises.length) ++
    siteWitness registry tgt site

/-- Whether the entry lists a construction by `R`: a site in a `KU` conclusion of `R`. -/
def ExposureEntry.constructs (e : ExposureEntry Sig) (R : GLawfulProtocolRule Sig) : Bool :=
  e.sites.any fun s => s.2.isKU && decide (s.1 = R)

/-- **The cases of an entry**: for every step that can log the goal (`goalSteps` by
`targetStep`), the step alone where the entry lists a construction by its rule, and otherwise the
step with each site of an output; and, for each construction the entry lists, that construction
before the goal, which concludes the goal's `KU` itself.  A name's entry lists no construction,
so its cases are the steps with the sites. -/
def entryCases (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (collapse : Sig.FunSym → Bool) (e : ExposureEntry Sig) : List (Ctx Sig) :=
  ((goalSteps registry (targetStep collapse e.target)).flatMap fun st =>
    if e.constructs st.1 then
      [goalStepCase registry e.target.goalTerm st.2 st.1 e.target.arity 1]
    else (e.sites.filter fun s => !s.2.isKU).map (siteGraphCase registry e.target st)) ++
    (e.sites.filter fun s => s.2.isKU).map (siteWitness registry e.target)

/-- **The cases of the graph source of names at `KU(t)`**, in the context `ctx`: where the
registry logs every `KU` it concludes (`RegistryEvidence.kuConcluded`) and the context pins `t` as
a name that an honest rule `Rs` consumed (`AtomicSources.honestFreshSlot?`, read on the context's
source view as the fact-state source reads it), the cases of `Rs`'s entry (`entryCases`); `none`
where the context pins no such name or the table has no entry for `Rs`. -/
def graphCases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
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
      match table.find? (fun e => e.target.isName Rs) with
      | none => none
      | some e => some (entryCases registry collapse e)

/-- **The exposure analysis as a graph source of names**, `KU(?0)`, from a precomputed table: the
cases of `graphCases` at the use's term for `?0`.  Its certificate is `graphSource_extendsOn`
(`ExposureGraphSound.lean`). -/
def graphSource (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (collapse : Sig.FunSym → Bool) (table : List (ExposureEntry Sig)) : GraphSource Sig where
  goal := kuGoal (.metaVar ⟨0⟩)
  cases := fun u ctx => graphCases registry collapse table (u.termOf ⟨0⟩) ctx

/-- **The exposure analysis as a graph source of the terms headed by a symbol**,
`KU(f(?0, …, ?k-1))`, from the symbol's entry: its cases (`entryCases`), wherever the registry
logs every `KU` it concludes.  Its certificate is `headGraphSource_extendsOn`. -/
def headGraphSource (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (collapse : Sig.FunSym → Bool) (e : ExposureEntry Sig) : GraphSource Sig where
  goal := kuGoal e.target.goalTerm
  cases := fun _ _ => if !E.kuConcluded then none else some (entryCases registry collapse e)

end Tamalean.Engine.Exposure
