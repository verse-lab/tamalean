module

public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Proof.Constraints.Irreducible

/-!
# Closing a branch on an equation no term satisfies: the occurs check

An equation `?x = t` with `?x` strictly inside `t` has no solution among free terms: a term is
no proper subterm of itself.  Tamarin's unification fails on such an equation, and the
constraint system is contradictory (`eqsIsFalse`, the contradiction `IncompatibleEqs` of
`Theory/Constraint/Solver/Contradictions.hs`).  The definitions a context supplies refuse it
(`addDef` in `OpenEquality.lean`, so that substituting them ends), which leaves it an equation
that nothing reads.  `occursClash` closes the branch on it.

**The condition.**  Modulo an equational theory a symbol on the way from the root of `t` to
`?x` may disappear.  A destructor undoes a constructor: `?x = sdec(senc(?x, k), k)` holds for
every `?x`.  A unit does the same: `?x = ?x ⊕ zero`.  So the closer follows `?x` into `t` only
below symbols at which the carrier normalizes argument-wise (`GTheory.argwise`, with its law
`argwise_sound`): every symbol of the free theory, the opaque symbols of a rewrite theory
(`RTheory.isOpaque`), the symbols an AC carrier does not declare.  Below such symbols the
normal form of `t`'s value has the normal form of `?x`'s value as a proper subterm, so it is
the larger term, and the two are not equal.  Nothing else is asked of the carrier.

**Irreducible applications.**  The closer also follows `?x` into an application the context
says is irreducible (`Constraint.irreducible`, read after the definitions: `irreducibleApps`).
Such an application's normal form is its head over its arguments' normal forms: the condition
says its instance under normal values is a normal form, and an argument of a normal form is one
(`GTheory.subtermNormal`).  So `?0 = verify(?3, ?0, pk(~?1))` with `verify(?3, ?0, pk(~?1))`
irreducible has no solution, where `verify` is a ground equation's head at which the carrier is
not argument-wise: the split on `verify`'s variants leaves that case on the signing model, for
the lemma `All z #i. Accepted(z, z) @ #i ==> z = true()`.

This is narrower than Tamarin's check, which works on terms in normal form and fails below
every symbol, an AC one included.  It is not wider: where it fires, the equation has no
solution modulo the theory.

Both sides are read after substituting the context's definitions, and the equations are those
the definitions are read from (`ctxEqPairs`: split along argument-wise heads), so
`pair(?x, a) = pair(h(?x), a)` and `?x = h(?y)` next to `?y = ?x` are found.

The closer is the search's judgement that a leaf is closed: the kernel does not evaluate it, and
a leaf it closes is closed in Lean's context, where the sizes of terms refute such an equation
(`Leaves/Lemmas.lean`).  Its soundness is proved in `OccursCheckSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Engine

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

variable {TSig : GTermSignature} [Destructors TSig]

mutual

/-- `?x` occurs in the pattern, at its root or below symbols of `argwise` only. -/
def occursBelow (argwise : TSig.FunSym → Bool) (x : TermMetaId) : GTermPattern TSig → Bool
  | .metaVar y => y == x
  | .fresh _ | .const _ => false
  | .func f args => argwise f && occursBelowList argwise x args

/-- `occursBelow` in one of the patterns. -/
def occursBelowList (argwise : TSig.FunSym → Bool) (x : TermMetaId) :
    List (GTermPattern TSig) → Bool
  | [] => false
  | p :: ps => occursBelow argwise x p || occursBelowList argwise x ps

end

mutual

/-- `?x` occurs in the pattern, at its root or below symbols of `argwise` and applications among
`irrs` only. -/
def occursInside (argwise : TSig.FunSym → Bool) (irrs : List (GTermPattern TSig))
    (x : TermMetaId) : GTermPattern TSig → Bool
  | .metaVar y => y == x
  | .fresh _ | .const _ => false
  | .func f args =>
      (argwise f || irrs.contains (.func f args)) && occursInsideList argwise irrs x args

/-- `occursInside` in one of the patterns. -/
def occursInsideList (argwise : TSig.FunSym → Bool) (irrs : List (GTermPattern TSig))
    (x : TermMetaId) : List (GTermPattern TSig) → Bool
  | [] => false
  | p :: ps => occursInside argwise irrs x p || occursInsideList argwise irrs x ps

end

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (occursBelow occursBelowList occursInside occursInsideList)
end GTerm

end Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- One side is a metavariable and the other an application that has it strictly inside, below
symbols of `argwise` only. -/
def occursPair (argwise : Sig.FunSym → Bool) : Sig.GTermPattern → Sig.GTermPattern → Bool
  | .metaVar x, .func f args | .func f args, .metaVar x =>
      argwise f && GTermPattern.occursBelowList argwise x args
  | _, _ => false

/-- One side is a metavariable and the other an application that has it strictly inside, below
symbols of `argwise` and applications among `irrs` only. -/
def occursPairIn (argwise : Sig.FunSym → Bool) (irrs : List Sig.GTermPattern) :
    Sig.GTermPattern → Sig.GTermPattern → Bool
  | .metaVar x, .func f args | .func f args, .metaVar x =>
      (argwise f || irrs.contains (.func f args)) &&
        GTermPattern.occursInsideList argwise irrs x args
  | _, _ => false

/-- **The occurs-check leaf closer.**  An equation of the context (`ctxEqPairs`) whose sides,
after substituting the context's definitions, are a metavariable and an application that has it
strictly inside, below symbols at which the carrier normalizes argument-wise and applications the
context says are irreducible, after the definitions (`irreducibleApps`).  Only an equation one
side of which is a metavariable as it stands can be one, since substitution keeps an application
an application. -/
def occursClash (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) : Bool :=
  let pairs := (ctxEqPairs registry.theory ctx).filter fun p => match p with
    | (.metaVar _, _) | (_, .metaVar _) => true
    | _ => false
  !pairs.isEmpty &&
    let defs := ctxDefs registry.theory ctx
    let irrs := (irreducibleApps ctx).map (resolveN defs (defs.length + 1))
    pairs.any fun p =>
      occursPairIn registry.theory.argwise irrs (resolveN defs (defs.length + 1) p.1)
        (resolveN defs (defs.length + 1) p.2)

end Tamalean.Engine.Refutation.Checker
