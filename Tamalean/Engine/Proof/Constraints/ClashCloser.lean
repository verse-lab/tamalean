module

import Tamalean.Engine.Proof.Constraints.Constraint
public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Normalized.ConstraintLanguage

/-!
# Closing a branch on a contradictory *equation*, modulo the theory

`checkCloserF`'s seven disjuncts all read **logical** shape: complementary signed atoms,
an observed action against a universal negative, two rules at one slot, a fresh term
against a function application.  None of them reads a retained `Constraint.eqTerm`.

That is exactly the gap a non-trivial equational theory opens.  Argument-wise
decomposition at a tower symbol such as DH's `exp` is unsound (equal towers need not have
equal parts), so a theory-aware
producer or `solveAction` branch cannot discharge its match obligation by unification;
it *keeps* it, as `Constraint.eqTerm lhs rhs`.  Under the free theory those equations are
consumed by projection matching before a leaf is ever reached, which is why nothing has
needed them until now; under DH they survive to the leaf, and a branch whose retained
equations are contradictory modulo the theory was unclosable.

`clashEquation` closes it.  The decidable test is one line, because the theory carrier
already exposes the right primitive: `GTheory.clashTerm` is a **pattern**-level,
two-valuation-sound non-coincidence test (`GTheory.clashTerm_sound` is stated on
`normTerm (p.eval tv) ≠ normTerm (q.eval tv')`), and `Constraint.eqTerm a b` denotes
precisely `T.TermEq (a.eval tv) (b.eval tv)`.  Instantiating the two valuations to the
one realizing valuation matches the two statements up to `rfl`.  No new algebra is
introduced here and none is needed: the carrier of a rewrite theory, `GTheory.ofRTheory`,
installs the certified gated `GTermPattern.clashGated` with the theory's gates (pure AC and DH are
instances), a user normalizer gets `GTermPattern.clashNormalized`, and the free
theory gets `GTermPattern.clash` — each already proved.

The module sits *below* `RefutationChecker` so that the checker can consume it; the
wiring, and the closer's own soundness statement, are `checkCloserT` there.

The proofs about these definitions are in `ClashCloserSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A positive message equation whose two sides provably cannot denote the same term
modulo `T`.  Every other constraint shape declines: the test is a closer, so returning
`false` is always safe, and `clashTerm` is itself only sound in that direction. -/
def clashEqConstraint (T : GTheory Sig) : Constraint Sig → Bool
  | .formula (.atom true (.mEq lhs rhs)) => T.clashTerm lhs rhs
  | _ => false

/-- **The theory-aware leaf closer**: some retained equation of the branch is
contradictory modulo the registry's theory. -/
def clashEquation (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Bool :=
  ctx.any (clashEqConstraint registry.theory)

end Tamalean.Engine.Refutation.Checker
