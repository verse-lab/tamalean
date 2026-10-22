import Tamalean.Engine.Proof.Sources.AtomicSources
import Tamalean.Engine.Proof.Sources.GraphSourceCases
import Tamalean.Engine.Proof.Constraints.OpenEquality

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
argument exposes.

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
* otherwise **terminal**: a protocol output that the source case then records.

A terminal site's case records how the attacker gets the name where that needs no key: when
the rule pins the site to the name and deconstructions that need no key lead from the output's
root to the site (the output itself, or a pair's projections), the case records the receipt,
those deconstructions and the lift to `KU` (`siteCase`).  A site under a key, or under a symbol
of the theory (an exponent under `exp`), records no derivation.

The facts followed are the attacker's (`KU`, `KD`, `In`, `Out`) and the positions of protocol
facts that never carry an exposing value (`cleanPositions`, a greatest fixpoint), so that
state-carried public names and other rules' nonces do not become terminal.  The check that
every site is classified (`coverCheck`) is decided when the source is used.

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
site, with the queried name at the site where the rule pins it fresh.  Where a case of the
fact-state source records a derivation (`siteCase`), the graph source leaves the `coerce`'s `KD`
premise open: what solves it is left to the search, and a leaf where it stays open is not solved.
With no collapsing symbol (`collapse := fun _ => false`) the source is the one for the traces
normal construction keeps, where no construction at a symbol of the theory logs a name: the
steps it leaves out are those `collapseStep` keeps.

The proofs about these definitions are in `ExposureCoverSound.lean`, and those about the graph
source in `ExposureGraphSound.lean`.
-/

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

/-! ## Sites of a pattern -/

section Sites

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)

mutual

/-- The metavariables through which `p`'s normalized value can expose a name: at an
argument-wise head the open positions, elsewhere every position (`ExposureLaw`). -/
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

/-- The metavariables whose exposure `p`'s normalized value certainly inherits: along
argument-wise heads, at open positions, and along a union symbol (`unions`) applied to two
arguments, at both (`UnionExposure`). -/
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
  | .KU t | .KD t | .In t | .Out t => [t]
  | .Fr _ => []
  | .ProtoFact s args =>
      (args.zipIdx).filterMap fun (a, j) => if (s, j) ∈ P then some a else none

/-- The same on ground facts. -/
def focusTerms (P : List (Sig.FactSym × Nat)) : GFact Sig → List Sig.GTerm
  | .KU t | .KD t | .In t | .Out t => [t]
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
    | .KU _ | .KD _ => false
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
(Untrusted: `coverCheck` re-checks the result.) -/
def cleanPositions : List (Sig.FactSym × Nat) :=
  let all := protoPositions rules
  cleanIter argw opn unions Rs rules (all.length + 1) all

end Clean

/-! ## The source refinement -/

/-- The rule the context records at `slot` (its first `ruleAt … slot`). -/
def ruleAtSlot? (ctx : Ctx Sig) (slot : TimeMetaId) : Option (GLawfulProtocolRule Sig) :=
  (ctx.filterMap fun c => match c with
    | .ruleAt R s => if s = slot then some R else none
    | _ => none).head?

/-- The renaming of a terminal site's pattern into the case: the site's metavariable is the
queried name when the rule pins it fresh, every other metavariable goes above `off`. -/
def siteSubst (t : Sig.GTermPattern) (off : Nat) (pinned : Bool) (m : TermMetaId) :
    TermMetaId → Sig.GTermPattern :=
  fun x => if pinned && decide (x = m) then t else .metaVar ⟨off + x.val⟩

/-! ## Derivations that need no key -/

section KeyFree

variable (argw : Sig.FunSym → Bool) (rules : List (GLawfulProtocolRule Sig))

/-- The index of a rule of `rules` that takes `KD` of an application of `f` to `k` arguments to
`KD` of its argument `i`, from that premise alone: a deconstruction that needs no key, such as
a pair's projection.  Its carrier's arguments are distinct metavariables, so it applies to every
such application. -/
def keyFreeRule? (f : Sig.FunSym) (k i : Nat) : Option Nat :=
  rules.findIdx? fun R =>
    R.rule.actions.isEmpty && R.rule.sideConditions.isEmpty &&
      match R.rule.premises, R.rule.conclusions with
      | [.KD (.func g ps)], [.KD (.metaVar y)] =>
          decide (g = f) && decide (ps.length = k) && decide (ps[i]? = some (.metaVar y)) &&
            ps.all (fun p => match p with
              | .metaVar _ => true
              | _ => false) && decide (ps.Nodup)
      | _, _ => false

mutual

/-- The paths to the occurrences of `m` in a pattern along deconstructions that need no key
(`keyFreeRule?`), each step the rule's index and the argument it selects: through argument-wise
heads only, where the normal form of an instance keeps the pattern's head. -/
def keyFreePaths (m : TermMetaId) : Sig.GTermPattern → List (List (Nat × Nat))
  | .metaVar x => if x = m then [[]] else []
  | .fresh _ | .const _ => []
  | .func f ps => if argw f then keyFreeArgs m f ps.length 0 ps else []

/-- The same through the arguments, from argument `i` on, of an application of `f` to `k`
arguments. -/
def keyFreeArgs (m : TermMetaId) (f : Sig.FunSym) (k : Nat) :
    Nat → List Sig.GTermPattern → List (List (Nat × Nat))
  | _, [] => []
  | i, p :: ps =>
      (match keyFreeRule? rules f k i with
        | some r => (keyFreePaths m p).map ((r, i) :: ·)
        | none => []) ++ keyFreeArgs m f k (i + 1) ps

end

end KeyFree

/-- The source case of a terminal site: its output happened earlier.  Where the rule pins the
site to the queried name and a path of deconstructions that need no key leads from the output's
root to the site (`keyFreePaths`), the case records the derivation that receives the output,
follows that path and lifts the name to `KU` (`extractLift`).  A site that only a key or an
equation of the theory brings to the root, such as an exponent under `exp`, records none. -/
def siteCase (argw : Sig.FunSym → Bool) (rules : List (GLawfulProtocolRule Sig))
    (t : Sig.GTermPattern) (off : Nat)
    (site : GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId) : FactSourceCase Sig :=
  let pinned := decide (GTermCondition.isFresh (.metaVar site.2.2) ∈ site.1.rule.sideConditions)
  { description := s!"{site.1.rule.name} outputs it"
    ingredientFacts := [.Out (site.2.1.subst (siteSubst t off pinned site.2.2))]
    derivation := if pinned then
        (keyFreePaths argw rules site.2.2 site.2.1).head?.map .extractLift
      else none }

/-- **The alternatives for `KU(t)`**, when the context pins `t` as a name an honest rule
`Rs` consumed: one case per terminal site of the exposure analysis for `Rs`'s names. -/
def exposureAlternatives (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (unions : List Sig.FunSym) (t : Sig.GTermPattern) (next : Supply) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match AtomicSources.honestFreshSlot? t ctx with
  | none => none
  | some s =>
    match ruleAtSlot? ctx s with
    | none => none
    | some Rs =>
      let argw := registry.theory.argwise
      let P := cleanPositions argw opn unions Rs registry.rules
      if coverCheck argw opn unions P Rs registry.rules then
        some ((terminalSites argw opn unions P Rs registry.rules).map
          (siteCase argw registry.rules t next.term))
      else none

/-! ## Precomputed analyses

The analysis depends on the registry and on the rule that consumed the name, not on the
query's context, so a model can compute it once (Tamarin's precomputed sources): one entry
per registering rule, checked by `decide` (`entryValid`) where the model states it. -/

/-- The analysis for the names one rule consumes: its terminal sites. -/
structure ExposureEntry (Sig : GProtocolSignature) where
  rule : GLawfulProtocolRule Sig
  sites : List (GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId)

/-- An entry is the analysis': its check passes, and its sites are the terminal ones. -/
def entryValid (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) (e : ExposureEntry Sig) : Bool :=
  let P := cleanPositions argw opn unions e.rule rules
  coverCheck argw opn unions P e.rule rules &&
    decide (e.sites = terminalSites argw opn unions P e.rule rules)

/-- Compute the table: an entry for every non-attacker rule consuming an `Fr` fact whose
analysis checks. -/
def exposureTable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (unions : List Sig.FunSym)
    (rules : List (GLawfulProtocolRule Sig)) : List (ExposureEntry Sig) :=
  (rules.filter fun R => R.rule.premises.any fun F => match F with
    | .Fr _ => true
    | _ => false).filterMap fun R =>
      let P := cleanPositions argw opn unions R rules
      if coverCheck argw opn unions P R rules then
        some ⟨R, terminalSites argw opn unions P R rules⟩
      else none

/-- The alternatives for `KU(t)` read off a precomputed table. -/
def tableAlternatives (registry : GRuleRegistry Sig) (table : List (ExposureEntry Sig))
    (t : Sig.GTermPattern) (next : Supply) (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match AtomicSources.honestFreshSlot? t ctx with
  | none => none
  | some s =>
    match ruleAtSlot? ctx s with
    | none => none
    | some Rs =>
      -- the name comparison first: cheap, and it fails for every entry but one
      match table.find? (fun e => e.rule.rule.name == Rs.rule.name && decide (e.rule = Rs)) with
      | none => none
      | some e => some (e.sites.map (siteCase registry.theory.argwise registry.rules t next.term))

/-- **The exposure refinement** for `KU(t)`, from a precomputed table. -/
def tableRefined (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (_hlaw : ExposureLaw registry.theory opn)
    (_hunion : UnionExposure registry.theory opn unions) (_hconst : ConstsFixed registry.theory)
    (_hpayload : registry.freshPayloadCheck = true) (_hwf : registry.frFromFresh)
    (table : List (ExposureEntry Sig))
    (_htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := tableAlternatives registry table t

/-- **The exposure refinement** for `KU(t)`. -/
def exposureRefined (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (_hlaw : ExposureLaw registry.theory opn)
    (_hunion : UnionExposure registry.theory opn unions) (_hconst : ConstsFixed registry.theory)
    (_hpayload : registry.freshPayloadCheck = true) (_hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := exposureAlternatives registry opn unions t

/-- Two refinements of one query, the second consulted when the first declines. -/
def _root_.Tamalean.Core.RefinedSources.orElse {registry : GRuleRegistry Sig}
    {F : GFactPattern Sig} (r₁ r₂ : RefinedSources registry F) : RefinedSources registry F where
  alternatives := fun next ctx => match r₁.alternatives next ctx with
    | some cases => some cases
    | none => r₂.alternatives next ctx

/-- A source for every `KU` query: the raw sources, with the given refinement. -/
def kuSources (registry : GRuleRegistry Sig)
    (refined : (t : Sig.GTermPattern) → RefinedSources registry (.KU t)) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    { registry.rawSources (GFactPattern.KU t) with refined := some (refined t) }

/-- **The exposure source**: every `KU` query, refined when the context pins its term as a
name an honest rule consumed and the analysis succeeds; otherwise the raw sources. -/
def exposureSources (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with
      refined := some (exposureRefined registry opn hlaw hunion hconst hpayload hwf t) }

/-- **The exposure source** from a precomputed table. -/
def tableSources (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (table : List (ExposureEntry Sig))
    (htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with
      refined :=
        some (tableRefined registry opn hlaw hunion hconst hpayload hwf table htable t) }

/-! ## The analysis as a graph source -/

/-- **The collapse law of a carrier**: an application of a symbol that `collapse` leaves out
never normalizes to a fresh name.  Every symbol at which the carrier normalizes argument-wise has
it (`collapseLaw_of_argwise`), and so has every constructor of a carrier without a collapsing
constructor law (`collapseLaw_of_freshSafeOnConstructors`).  The symbols of xor and of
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

/-- **The steps at the goal that only the collapse law adds**: an action `KU(f(…))` of an
application of arguments of a symbol `collapse` names.  The source without them
(`graphSource` with `collapse := fun _ => false`) is certified over the traces normal
construction keeps (`graphSource_optimized_extendsOn`), where every such step is a construction
at a symbol of the theory (`stepsAreTheoryConstructions`). -/
def collapseStep (collapse : Sig.FunSym → Bool) (_ : GLawfulProtocolRule Sig) :
    Sig.GTermPattern → Bool
  | .func f ps => collapse f && !ps.isEmpty
  | _ => false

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
