import Tamalean.Engine.Proof.Sources.SourceSets
import Tamalean.Engine.Proof.Sources.RawSources
import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Proof.Sources.ConsumeBridge
import Tamalean.Engine.Normalized.Freshness
import Tamalean.Engine.Normalized.StandardRegistry
import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Theory.RTheory

/-!
# The carrier gates of the derived sources

The definitions the derived sources (`Anchoring`, `KeyedExtraction`, `ConstructorSources`)
share, over a standard registry (`GRuleRegistry.Standard`, `StandardRegistry.lean`):

* **The carrier gates** (`anchorGate`, `anchoredGate`, `anchoredGateAlong`, `derivedGateAlong`)
  and the pattern-local carrier check `argwiseAlong` they rest on.

Not to be confused with Tamarin's **auto-sources** (automatic *sources-lemma generation*,
proved by induction to resolve partial deconstructions): that is deliberately out of scope.

The proofs about these definitions are in `DerivedSourcesSound.lean`.
-/

namespace Tamalean.Core

/-! ## `argwiseAlong`: the pattern-local carrier check

`t.argwiseAlong argwise` holds iff every function symbol occurring in `t` satisfies
`argwise`; metavariables and both kinds of atom pass.
Decidable by `decide`.  It is the pattern side of the pattern-local anchoring gate
(`DerivedSources.anchoredGateAlong`): where `constructorOnly` asks "no destructor anywhere",
this asks "nothing but symbols the carrier is argument-wise at". -/

namespace GTerm

variable {TSig : GTermSignature}

mutual

/-- Every function symbol in the ground term satisfies `argwise`; atoms pass. -/
def argwiseAlong (argwise : TSig.FunSym → Bool) : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => argwise f && argwiseAlongList argwise args

def argwiseAlongList (argwise : TSig.FunSym → Bool) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => argwiseAlong argwise t && argwiseAlongList argwise ts

end

end GTerm

namespace GTermPattern

variable {TSig : GTermSignature}

mutual

/-- Every function symbol in the pattern satisfies `argwise`; metavariables and atoms
pass. -/
def argwiseAlong (argwise : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => argwise f && argwiseAlongList argwise args

def argwiseAlongList (argwise : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => argwiseAlong argwise p && argwiseAlongList argwise ps

end

end GTermPattern

end Tamalean.Core

namespace Tamalean.Core.DerivedSources

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.RawSources

variable {Sig : GProtocolSignature}

/-! ## The shape of a deconstruction rule -/

/-- The term of a `KD` fact pattern. -/
def kdArg : GFactPattern Sig → Option Sig.GTermPattern
  | .KD c => some c
  | .In _ | .Out _ | .Fr _ | .KU _ | .ProtoFact _ _ => none

/-- The term of a `KU` fact pattern. -/
def kuArg : GFactPattern Sig → Option Sig.GTermPattern
  | .KU k => some k
  | .In _ | .Out _ | .Fr _ | .KD _ | .ProtoFact _ _ => none

/-! ## The carrier gate for the anchoring layer

The anchoring lemma below reads a firing step's parameters straight off its conclusion.  A
**syntactic** carrier makes that legitimate outright.  A carrier that folds a model's
`equations:` into itself does not — but it still gives the reading at the step's
**normalized** valuation, as soon as normalization is *structural at constructors*:
argument-wise at every non-destructor symbol, and the identity on both kinds of atom.

The gate is therefore the old flag **or** that one.  `true || _` reduces by iota, so every
model that used to pass passes definitionally unchanged.  This is the same disjunction the
certificate checker's gate (`certFactGate`) takes, minus its `groundedB` conjunct: unlike
there, nothing in the anchoring argument needs the trace's destructor-freeness invariant —
argument-wise normalization alone carries a constructor-built pattern through.

`GTheory.ConstructorStructural` and its laws are restated inline because `DestructorFree.lean`
and `ConstructorLaws.lean` import *this* file — the same reason `CertCheck.lean` inlines
`GRuleRegistry.groundedB` as `groundedCert`.

Both disjuncts are carrier-wide.  The **pattern-local** gate below (`anchoredGateAlong`) is the
third, sharper alternative: it asks only about the symbols that actually occur in the query and
in the registry's `KD` patterns, which is what admits `sign(format(…))` over a carrier where
`exp`/`mult` normalize. -/

/-- **The anchoring gate.**  The carrier is structural at constructors.  The free theory
sets the flag, so a free carrier still reduces the gate away by iota. -/
def anchorGate (registry : GRuleRegistry Sig) : Bool :=
  registry.theory.constructorStructural

/-! ## The pattern-local gate

`Structural` asks for argument-wise normalization at *every* non-destructor symbol — far more
than the anchoring argument uses.  What it reads off a step is one term pattern at a time, and
`normTerm (p.eval ρ) = p.eval (normTerm ∘ ρ)` holds as soon as every symbol *occurring in `p`*
is argument-wise.  Over the full DH carrier `exp`/`mult` genuinely normalize, so the carrier is
not structural — yet `sign(format(…))` never mentions them.

`ArgwiseAt T argwise` records at which symbols the carrier is argument-wise, together with the
two atom laws; for a certified rewrite theory `R.gated` supplies it verbatim at
`argwise := R.isOpaque` (`GTheory.ofRTheory_argwiseAt`, at the end of this file).  The pattern side is
`GTermPattern.argwiseAlong argwise`.  A name passes: that is sound *because* `ArgwiseAt` also
fixes both kinds of atom, so a name is its own normal form — exactly as `constructorOnly` treats
it under `Structural`.

What the anchoring induction itself consumes is abstracted as `PatternLaw`: any decidable class
of patterns, containing every metavariable, on which normalization commutes with instantiation —
plus (`KDPatternsOK`) the promise that every `KD` pattern the registry's rules carry is in the
class, since a destruction step's *carrier* is read off at the normalized valuation too.  The old
gate is the instance `ok := constructorOnly` (every rule is valid, hence constructor-only); the
pattern-local gate is `ok := argwiseAlong argwise`, with the `KD` promise decided on the registry
(`kdPatternsB`). -/

/-- Normalization fixes both kinds of atom and is argument-wise at every symbol `argwise`
admits.  `Structural` is the instance at the signature's constructor predicate;
`GTermPattern.GatedShape`'s `fresh`/`const`/`argwise` are exactly this at `R.isOpaque`. -/
structure ArgwiseAt (T : GTheory Sig) (argwise : Sig.FunSym → Bool) : Prop where
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c
  argwise : ∀ f : Sig.FunSym, argwise f = true →
    ∀ args : List Sig.GTerm, T.normTerm (.func f args) = .func f (args.map T.normTerm)

/-- `KDPatternsOK`, decided on the registry. -/
def kdPatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.premises ++ lr.rule.conclusions).all fun
      | .KD p => ok p
      | _ => true

/-! ### Fact patterns the law covers, the `KU` patterns, and argument closure

The anchoring lemma only ever reads `KD`/`Out` patterns, so `KDPatternsOK` / `OutPatternsOK`
suffice there.  A **message-deduction** derivation (`KeyedExtraction`) reads more: a `coerce` step's `KU`
conclusion, a `kuApply f` step's `KU` conclusion `f(x₁,…,xₙ)` (this is the one that really
bites — over a carrier where `f` collapses, `KU(f …)` need not have been *constructed* from
the query's own arguments, so the `construct` branch would be unsound), and a destruction
step's `KU` key premises.  `KUPatternsOK` is that promise; `kuPatternsB` decides it.  And since
the `construct` branch hands back the query's *arguments*, the class must be closed under them
(`ArgClosed`). -/

/-- A fact pattern every term pattern of which lies in the class `ok`. -/
def okFact (ok : Sig.GTermPattern → Bool) : GFactPattern Sig → Bool
  | .In p | .Out p | .Fr p | .KD p | .KU p => ok p
  | .ProtoFact _ args => args.all ok

/-- `KUPatternsOK`, decided on the registry. -/
def kuPatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.premises ++ lr.rule.conclusions).all fun
      | .KU p => ok p
      | _ => true

/-- `RulePatternsOK`, decided on the registry. -/
def rulePatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.premises ++ lr.rule.conclusions).all (okFact ok)

/-- **The pattern-local anchoring gate, registry side.**  The old gate first, so a syntactic
or structural carrier still reduces the disjunction away by iota; else every `KD` pattern the
registry's rules carry is built from symbols the carrier is argument-wise at. -/
def anchorGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool) : Bool :=
  anchorGate registry || kdPatternsB registry (GTermPattern.argwiseAlong argwise)

/-! ## Output-anchored (Tamarin-precise) received refinement -/

/-- The gate for the anchored source: a structural carrier with a constructor-built query —
the shape of `Refutation.Checker.sharpTermGate` — or the carrier's **own** pattern-local
class, on the registry's `KD` patterns and on the query.  The free theory admits every
symbol, so the second disjunct is open for every query there
(`GTermPattern.argwiseNormal_free`). -/
def anchoredGate (registry : GRuleRegistry Sig) (t : Sig.GTermPattern) : Bool :=
  (registry.theory.constructorStructural && t.constructorOnly)
    || (kdPatternsB registry
          (GTermPattern.argwiseNormal registry.theory.normTerm registry.theory.argwise)
        && t.argwiseNormal registry.theory.normTerm registry.theory.argwise)

/-- **The pattern-local gate for the anchored source.**  The old gate first (iota for the
carriers that used to pass); else every `KD` pattern of the registry *and the query* are built
from symbols the carrier is argument-wise at.  Over the full DH carrier this admits
`sign(format(…))` — no DH symbol occurs in it — although the carrier is not structural. -/
def anchoredGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool)
    (t : Sig.GTermPattern) : Bool :=
  anchoredGate registry t
    || (kdPatternsB registry (GTermPattern.argwiseAlong argwise) && t.argwiseAlong argwise)

/-! ### The pattern-local gate for a derivation -/

/-- **The gate.**  The three things a message-deduction derivation reads modulo the theory are
built from symbols the carrier is argument-wise at: every `KD` pattern of the registry (the
deconstruction carriers), every `KU` pattern of the registry (the construction conclusions and
the destruction keys), and the query itself. -/
def derivedGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool)
    (F : GFactPattern Sig) : Bool :=
  kdPatternsB registry (GTermPattern.argwiseAlong argwise)
    && kuPatternsB registry (GTermPattern.argwiseAlong argwise)
    && okFact (GTermPattern.argwiseAlong argwise) F

end Tamalean.Core.DerivedSources
