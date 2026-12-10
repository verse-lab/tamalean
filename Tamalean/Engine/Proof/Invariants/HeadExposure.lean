module

public import Tamalean.Engine.Proof.Invariants.ExposureCover

/-!
# Where a term headed by a protocol symbol can reach the attacker

Tamarin's precomputed sources for `KU(f(…))` and `KD(f(…))` (`precomputeSources`,
`saturateSources`, `Theory/Constraint/Solver/Sources.hs`) list where a term of that shape can come
from: the attacker's construction of `f`, or a protocol output from which it can be extracted.
For signatures,

    rule Bob_recvAndSend: [ …, In(X) ] --> [ …, Out(sign(format('0', B, A, X, 'g'^~y), skB)) ]

is such an output, and the attacker knows `sign(format('0', B, A, X, Y), k)` only by building it
from `k` or by taking it from that output.  This file derives such sources generically, from the
rules, for every symbol `f` at which the carrier is argument-wise (`GTheory.argwise`).

## Exposure of a term

A term `T` is **exposed** in a term `t` when `T` is reachable from the root of `t` through open
argument positions (`hexposes`), as a fresh name is in the exposure analysis (`exposes`,
`ExposureCover.lean`), with the same open table.  One law of the carrier is assumed (`HeadLaw`):
normalizing an application exposes a term `T` headed by `f` only if some normalized argument
exposes it (at an open position, where the carrier is argument-wise at the head), or the
application is one of `f` and its normal form is `T`.  A carrier of a certified theory with a
model's equations has it from the theory's layer-atom law, where `f` is no symbol of the theory
and heads no ground right-hand side (`HeadExposureSound.lean`).

## The analysis

As the exposure analysis does for a name, the analysis traces knowledge of `T` backwards, through
every rule.  A conclusion that exposes `T` exposes it at a **site**: the value of a metavariable
at an open position (`sites`, the exposure analysis's), or an application of `f` in the pattern
itself at an open position (`headSites`), whose normal form is `T`.  A metavariable site is

* an **atom**: a public name, a fresh name, or the name of an `Fr` premise; it exposes nothing;
* a **back-edge**: exposed in a premise the analysis follows (`strictSites`);
* otherwise **terminal**: allowed only in an output of a rule that concludes no attacker
  knowledge.

An application site is allowed in an output of such a rule, and in a `KU` conclusion: the
attacker's construction of `f`.  The facts followed are the attacker's and the protocol positions
that never carry an exposing value (`cleanPositions`, a greatest fixpoint).  A table entry, one
per symbol, lists the positions followed and the sites the analysis stops at (`HeadEntry`), and
the kernel checks it against the analysis (`headEntryValid`).

## As a graph source

The analysis is a graph source of `KU(f(?0, …, ?k-1))` (`headGraphSource`), with no condition on
the context.  Its cases:

* the step at the goal is a construction the entry lists (a rule with a `KU` site): that step,
  with its premises, the `KU` of the arguments;
* a construction of `f` the entry lists, before the goal, with the equation that `T` is its
  application: it concludes `KU(T)` itself, so the goal needs no step of its own;
* otherwise the step at the goal is any step that can log `KU(T)` (a `coerce`, or a construction
  of a symbol at which the carrier is not argument-wise), with, before it, the step of a site of
  an output of the entry: an output that carries an application of `f`, with the equation that
  `T` is that application, or an output with a terminal metavariable site.

The proofs are in `HeadExposureSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.HeadExposure

open Tamalean.Core Tamalean.Core.Exposure Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Exposure of a term -/

mutual

/-- `T` is reachable from the root of `t` through open positions. -/
def hexposes (opn : OpenTable Sig) (T : Sig.GTerm) : Sig.GTerm → Bool
  | .fresh _ => false
  | .const _ => false
  | .func f args => decide (GTerm.func f args = T) || hexposesArgs opn T f args.length 0 args

/-- Some argument, from index `i` on, exposes `T` at an open position. -/
def hexposesArgs (opn : OpenTable Sig) (T : Sig.GTerm) (f : Sig.FunSym) (k : Nat) :
    Nat → List Sig.GTerm → Bool
  | _, [] => false
  | i, a :: as => (opn f i k && hexposes opn T a) || hexposesArgs opn T f k (i + 1) as

end

/-- **The carrier's law at the symbol `hd`**: normalizing an application of `g` exposes a term
headed by `hd` only if the application is one of `hd` whose normal form is the term, or some
normalized argument exposes it, at an open position where the carrier is argument-wise at `g`
(`argw`). -/
def HeadLaw (T : GTheory Sig) (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (hd : Sig.FunSym) : Prop :=
  ∀ (us : List Sig.GTerm) (g : Sig.FunSym) (ts : List Sig.GTerm),
    hexposes opn (.func hd us) (T.normTerm (.func g ts)) = true →
      (g = hd ∧ T.normTerm (.func g ts) = .func hd us) ∨
        ∃ j t, ts[j]? = some t ∧ (!argw g || opn g j ts.length) = true ∧
          hexposes opn (.func hd us) (T.normTerm t) = true

/-! ## Application sites of a pattern -/

section Sites

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (hd : Sig.FunSym)

mutual

/-- The applications of `hd` in `p` whose normalized value can be a term `p`'s normalized value
exposes: along the positions `sites` follows. -/
def headSites : Sig.GTermPattern → List Sig.GTermPattern
  | .metaVar _ | .fresh _ | .const _ => []
  | .func g ps =>
      (if g = hd then [.func g ps] else []) ++ headSitesArgs g (argw g) ps.length 0 ps

def headSitesArgs (g : Sig.FunSym) (strict : Bool) (k : Nat) :
    Nat → List Sig.GTermPattern → List Sig.GTermPattern
  | _, [] => []
  | i, p :: ps =>
      (if !strict || opn g i k then headSites p else []) ++ headSitesArgs g strict k (i + 1) ps

end

end Sites

/-! ## Classifying sites -/

/-- How a metavariable site of a conclusion is accounted for. -/
inductive HSiteKind
  /-- a public name, a fresh name, or the name of an `Fr` premise: it exposes nothing -/
  | atom
  /-- exposed in a followed premise: a back-edge -/
  | backEdge
  /-- none of the above: an output the source records -/
  | terminal
  deriving DecidableEq

/-- A site the analysis stops at. -/
inductive HeadSite (Sig : GProtocolSignature) where
  /-- a terminal metavariable site of an output -/
  | mvar (m : TermMetaId)
  /-- an application of the symbol in an output -/
  | out (q : Sig.GTermPattern)
  /-- an application of the symbol in a `KU` conclusion: a construction -/
  | ku (q : Sig.GTermPattern)
  deriving DecidableEq

/-- Whether a fact pattern is a `KU` fact. -/
def isKU : GFactPattern Sig → Bool
  | .KU _ => true
  | _ => false

section Check

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (hd : Sig.FunSym)
  (P : List (Sig.FactSym × Nat))

/-- The kind of the metavariable site `m` of a conclusion of `R`. -/
def hclassify (R : GLawfulProtocolRule Sig) (m : TermMetaId) : HSiteKind :=
  if GTermCondition.isConst (.metaVar m) ∈ R.rule.sideConditions ∨
      GTermCondition.isFresh (.metaVar m) ∈ R.rule.sideConditions ∨
      GFactPattern.Fr (.metaVar m) ∈ R.rule.premises then .atom
  else if R.rule.premises.any (fun G =>
      (focusArgs P G).any fun q => decide (m ∈ strictSites argw opn [] q)) then .backEdge
  else .terminal

/-- Every followed conclusion of `R` has only accounted-for sites: terminal metavariable sites
and applications of `hd` only in outputs of a rule that concludes no attacker knowledge, and
applications of `hd` also in `KU` conclusions. -/
def hruleCheck (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun F =>
    (focusArgs P F).all fun q => concretesConst q &&
      (sites argw opn q).all (fun m =>
        hclassify argw opn P R m != .terminal || (isOut F && noKnowledge R)) &&
      ((headSites argw opn hd q).isEmpty || (isOut F && noKnowledge R) || isKU F)

/-- **The cover check**, over every rule of the registry. -/
def hcoverCheck (rules : List (GLawfulProtocolRule Sig)) : Bool :=
  rules.all (hruleCheck argw opn hd P)

/-- The sites the analysis stops at, rule by rule: the terminal metavariable sites and the
applications of `hd` of each output, and the applications of `hd` of each `KU` conclusion. -/
def hterminalSites (rules : List (GLawfulProtocolRule Sig)) :
    List (GLawfulProtocolRule Sig × HeadSite Sig) :=
  rules.flatMap fun R => R.rule.conclusions.flatMap fun F => match F with
    | .Out q =>
        ((sites argw opn q).filterMap fun m =>
          if hclassify argw opn P R m = .terminal then some (R, HeadSite.mvar m) else none) ++
        (headSites argw opn hd q).map fun q' => (R, HeadSite.out q')
    | .KU q => (headSites argw opn hd q).map fun q' => (R, HeadSite.ku q')
    | _ => []

end Check

/-! ## The protocol positions that never carry an exposing value -/

section Clean

variable (argw : Sig.FunSym → Bool) (opn : OpenTable Sig) (hd : Sig.FunSym)
  (rules : List (GLawfulProtocolRule Sig))

/-- Every rule concluding the position has only atoms and back-edges there, and no application of
`hd`, assuming the positions `P` clean. -/
def hpositionClean (P : List (Sig.FactSym × Nat)) (sj : Sig.FactSym × Nat) : Bool :=
  rules.all fun R => R.rule.conclusions.all fun F => match F with
    | .ProtoFact s args =>
        if s = sj.1 then
          match args[sj.2]? with
          | some q => concretesConst q && (headSites argw opn hd q).isEmpty &&
              (sites argw opn q).all fun m => hclassify argw opn P R m != .terminal
          | none => true
        else true
    | _ => true

/-- Drop the positions not clean under the current assumption, until nothing changes. -/
def hcleanIter : Nat → List (Sig.FactSym × Nat) → List (Sig.FactSym × Nat)
  | 0, P => P
  | k + 1, P =>
      let P' := P.filter (hpositionClean argw opn hd rules P)
      if P'.length = P.length then P else hcleanIter k P'

/-- **The clean positions**: the greatest set of protocol fact positions that only ever receive
values exposing no term headed by `hd`, as far as the site analysis can tell.  (Untrusted:
`hcoverCheck` re-checks the result.) -/
def hcleanPositions : List (Sig.FactSym × Nat) :=
  let all := protoPositions rules
  hcleanIter argw opn hd rules (all.length + 1) all

end Clean

/-! ## The table -/

/-- **The analysis for the terms headed by one symbol**: the symbol, its arity, the protocol
positions the analysis follows, and the sites it stops at. -/
structure HeadEntry (Sig : GProtocolSignature) where
  head : Sig.FunSym
  arity : Nat
  clean : List (Sig.FactSym × Nat)
  sites : List (GLawfulProtocolRule Sig × HeadSite Sig)

/-- The metavariables of a site, which the witness of a case instantiates. -/
def HeadSite.metas : HeadSite Sig → List TermMetaId
  | .mvar m => [m]
  | .out q | .ku q => q.metas

/-- **An entry is the analysis's**: the carrier is argument-wise at its symbol, the check passes
with its positions (any set of positions the check passes with will do: it need not be the
greatest, `hcleanPositions`, so the kernel does not iterate), its sites are the ones the analysis
stops at, and each is over its rule's parameters. -/
def headEntryValid (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (rules : List (GLawfulProtocolRule Sig)) (e : HeadEntry Sig) : Bool :=
  argw e.head && hcoverCheck argw opn e.head e.clean rules &&
    decide (e.sites = hterminalSites argw opn e.head e.clean rules) &&
    e.sites.all fun s => s.2.metas.all fun x => decide (x ∈ s.1.rule.params)

/-- Compute an entry, with the greatest clean positions. -/
def headEntry (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (rules : List (GLawfulProtocolRule Sig)) (hd : Sig.FunSym) (arity : Nat) : HeadEntry Sig :=
  let P := hcleanPositions argw opn hd rules
  ⟨hd, arity, P, hterminalSites argw opn hd P rules⟩

/-! ## The analysis as a graph source -/

/-- The goal's term: `hd(?0, …, ?k-1)`. -/
def headGoalTerm (hd : Sig.FunSym) (k : Nat) : Sig.GTermPattern :=
  .func hd ((List.range k).map fun i => .metaVar ⟨i⟩)

/-- **An action `KU p` of the rule `R` that can log a term headed by `hd`**: a metavariable the
rule does not pin as an atom (public, fresh, or the name of an `Fr` premise); an application of
`hd`, or of a symbol with arguments at which the carrier is not argument-wise (`argw`). -/
def headStep (argw : Sig.FunSym → Bool) (hd : Sig.FunSym) (R : GLawfulProtocolRule Sig) :
    Sig.GTermPattern → Bool
  | .metaVar x =>
      !decide (GTermCondition.isConst (.metaVar x) ∈ R.rule.sideConditions) &&
        !decide (GTermCondition.isFresh (.metaVar x) ∈ R.rule.sideConditions) &&
        !decide (GFactPattern.Fr (.metaVar x) ∈ R.rule.premises)
  | .func g ps => decide (g = hd) || (!argw g && !ps.isEmpty)
  | .fresh _ | .const _ => false

/-- Whether a site is in a `KU` conclusion: a construction. -/
def HeadSite.isKU : HeadSite Sig → Bool
  | .ku _ => true
  | _ => false

/-- Whether the entry lists a construction by `R`: a site in a `KU` conclusion of `R`. -/
def HeadEntry.constructs (e : HeadEntry Sig) (R : GLawfulProtocolRule Sig) : Bool :=
  e.sites.any fun s => decide (s.1 = R) && s.2.isKU

/-- The instance of a site's witness: a new metavariable `?(k + x)` for every parameter `x`. -/
def headWitnessSubst (k : Nat) : TermMetaId → Sig.GTermPattern :=
  fun x => .metaVar ⟨k + x.val⟩

/-- The equation of a site: the goal's term is the site's application, under the witness's
instance; none for a metavariable site. -/
def headSiteEquations (k : Nat) (goal : Sig.GTermPattern) : HeadSite Sig → Ctx Sig
  | .mvar _ => []
  | .out q | .ku q => [Constraint.eqTerm goal (q.subst (headWitnessSubst k))]

/-- **The witness of a site**: the site's step at `#1`, before the goal, its premises exploited
from `#2` (`witnessCase`), and the equation of the site. -/
def headWitness (registry : GRuleRegistry Sig) [RegistryEvidence registry] (e : HeadEntry Sig)
    (site : GLawfulProtocolRule Sig × HeadSite Sig) : Ctx Sig :=
  witnessCase registry site.1 (headWitnessSubst e.arity) ⟨1⟩ 2 ++
    headSiteEquations e.arity (headGoalTerm e.head e.arity) site.2

/-- **The graph case of a step at the goal and a site of an output**: the step at `#0` that logs
the goal (`goalStepCase`), its parameters above the site's, its premises exploited above the
site's; and the site's witness (`headWitness`). -/
def headSiteCase (registry : GRuleRegistry Sig) [RegistryEvidence registry] (e : HeadEntry Sig)
    (step : GLawfulProtocolRule Sig × Sig.GTermPattern)
    (site : GLawfulProtocolRule Sig × HeadSite Sig) : Ctx Sig :=
  goalStepCase registry (headGoalTerm e.head e.arity) step.2 step.1
      (e.arity + Node.paramCeil site.1) (2 + 2 * site.1.rule.premises.length) ++
    headWitness registry e site

/-- **The cases of the graph source**: where the registry logs every `KU` it concludes
(`RegistryEvidence.kuConcluded`), for every step that can log the goal (`goalSteps` by
`headStep`), the step alone where the entry lists a construction by its rule, and otherwise the
step with each site of an output; and, for each construction the entry lists, that construction
before the goal, which concludes the goal's `KU` itself. -/
def headGraphCases (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (e : HeadEntry Sig) : Option (List (Ctx Sig)) :=
  if !E.kuConcluded then none else
  some (((goalSteps registry (headStep registry.theory.argwise e.head)).flatMap fun st =>
    if e.constructs st.1 then
      [goalStepCase registry (headGoalTerm e.head e.arity) st.2 st.1 e.arity 1]
    else (e.sites.filter fun s => !s.2.isKU).map (headSiteCase registry e st)) ++
    (e.sites.filter fun s => s.2.isKU).map (headWitness registry e))

/-- **The analysis as a graph source** of `KU(hd(?0, …, ?k-1))`, from an entry.  Its certificate
is `headGraphSource_extendsOn` (`HeadExposureSound.lean`). -/
def headGraphSource (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (e : HeadEntry Sig) : GraphSource Sig where
  goal := kuGoal (headGoalTerm e.head e.arity)
  cases := fun _ _ => headGraphCases registry e

end Tamalean.Core.HeadExposure
