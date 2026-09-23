import TamaleanCore.TamarinFrontend
import TamaleanCore.RefutationInteractive
import TamaleanTheories.DH

/-!
# A leaf benchmark over a non-trivial equational theory

Every `check_open` user in the repo sits over `MinimalPSK`, whose carrier is the free
algebra with a destructor layer — the one carrier where `normTerm` is the *identity* on
everything a run can produce.  Tuning the leaf closer against those goals would tune it
against the degenerate case.

This model exists to produce leaf goals over a carrier that genuinely normalizes.  It is
deliberately tiny: the point is not protocol realism but that every term in a realized
leaf carries a real `exp` normalizer, which is what the closer has to cope with.

**Why the commutation fragment and not the full group.**  Over full `diffie-hellman` the
honest-fresh `KU` source does not exist at all: `exp(x, one) = x` collapses a function
application onto a fresh name, so `FreshSafeOnConstructors` is false.  That is a genuine
theory-level fact, not a gap in this model -- but it stops a refutation in *source
analysis*, one layer above the leaf closer, so no leaf is ever reached.  The fragment has
no collapse rule, so freshness is available while `normTerm` still genuinely normalizes
(exponent towers are reordered).  That is exactly the combination a leaf benchmark needs.
-/

tamarin_theory DhLeaf
builtins: diffie-hellman-commutation

rule gen:
  [ Fr(~x) ]
  -[ Gen(%A, ~x) ]->
  [ !Exp(%A, ~x), Out("g"^~x) ]

rule reveal:
  [ !Exp(%A, x) ]
  -[ Reveal(%A) ]->
  [ Out(x) ]
end

namespace TamaleanDHExample.LeafBench

open TamaleanCore DhLeaf

/- The carrier really is Tamarin's DH group, and it is NOT the identity: that is the whole
point of the benchmark. -/
example : registry.theory.constructorStructural = false := rfl
example : registry.theory.syntacticMatching = false := rfl


/-- The generated registry has the standard attacker-prefix shape the generic source
classifiers need. -/
theorem registry_standard : registry.Standard :=
  ⟨by decide, axioms, [gen, reveal], rfl, by decide, by decide⟩

/-- The one source refinement this benchmark needs: a fresh value the attacker knows was
either deconstructed out of something, or revealed.  Available here because the fragment
has no collapse rule, so its carrier is `freshSafe`. -/
def sources : List (SourceRefinement registry) :=
  [AtomicSources.honestFreshKUSources registry registry_standard
    (GRuleRegistry.frFromFresh_of_B (by decide))]

/-- **The benchmark property**: a generated exponent stays secret unless its owner is
compromised.  The refutation's compromise branch is the open leaf we want to study. -/
def expSecrecy : Prop :=
  tamarinProperty
    All A x #i #k.
    Gen(A, x) @ #i & Fresh(x) @ #k
      ==> not (Ex #j. K(x) @ #j)
        | (Ex #r. Reveal(A) @ #r)


/-! ## The leaf

`check_open` kernel-checks the plan's reduction spine and hands back whatever the
syntactic closer cannot discharge.  A deliberately *partial* plan is all this benchmark
needs: the point is not a complete refutation but a realized leaf over a carrier that
genuinely normalizes, so the leaf-closing automation can be measured against it.

Meta numbering read off the seed the tactic builds: `A = ?0`, `x = ?1`, with the observed
`Gen`/`Fresh` at slots 0/1 and the negated consequent introducing slot 2.
-/

/-- A metavariable pattern, as the examples spell it. -/
def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

def genQ : GActionPattern protocolSig := .ProtoAction .Gen [mv 0, mv 1]

def knowledge : NNFFormula protocolSig :=
  .exT ⟨2⟩ (.atom true (.action (.K (mv 1)) ⟨2⟩))

def noReveal : NNFFormula protocolSig :=
  .allT ⟨2⟩ (.atom false (.action (.ProtoAction .Reveal [mv 0]) ⟨2⟩))

/-- Reduce far enough to realize a leaf, then stop. -/
def leafPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and knowledge noReveal))
    [.reduce (.openExistsAction knowledge)
      [.close .contra]]


/-! ### Reproducing a leaf

    theorem probe : expSecrecy := by
      unfold expSecrecy
      check_open leafPlan using sources

fails with `the leaf cocktail did not close open leaf 0` and prints the realized leaf.
That is the intended use: the plan above is deliberately partial, so the leaf is one the
closer is *not* expected to discharge -- it is there to be read, and to measure the
automation against a goal whose every observation carries a real normalizer:

    henv : dt.actionAtIdx (registry.theory.normAction (GAction.K (tv {val := 1}))) (iv {val := 3})
         ∧ (∀ k, ¬dt.actionAtIdx (registry.theory.normAction (Reveal [tv {val := 0}])) k) ∧ ...
     ⊢ False

Note this leaf carries ONE spelling of the carrier.  MinimalPSK's leaves mix
`ofRTheoryCS` with `ofRTheory`, which is an artifact of its folded-destructor carrier
rather than of having a theory at all -- so canonicalizing spellings is a MinimalPSK
problem, while coping with a non-identity `normTerm` is the general one.
-/

end TamaleanDHExample.LeafBench
