module

public import Tamalean.Engine.Proof.Uniqueness.Injective

/-!
# The monotonic positions of facts with injective instances

The instances of an injective fact with one first argument are one chain: each but the first is
concluded by a step that consumes the one before (`Injective.lean`, `InjectiveSound.lean`).  Tamarin
records, for each further argument of such a fact, how its value moves along the chain
(`MonotonicBehaviour`, `lib/theory/src/Theory/Tools/InjectiveFactInstances.hs:42, 166-187`):
`Constant` where every rule copies it from its premise, `StrictlyIncreasing` where every rule puts
the premise's term inside the conclusion's, `Increasing` where it does one or the other.  Its
simplifier then equates the arguments of two premises at a constant position, identifies their
steps where a strictly increasing position has the same term, and orders them where one term is a
subterm of the other (`simpInjectiveFactEqMon`, `Simplify.hs:539-628`).

`injectiveMonotoneB` is that analysis for one position, as the checker reads it, in the most liberal
form its proof supports: a conclusion of the fact that takes `Fr` of its first argument is
unconstrained (Tamarin's `Unspecified`), and of several premises with its first argument one that
relates suffices.  A subterm counts where it is reached through symbols the carrier normalizes
argument-wise (`GTheory.argwise`), so that it stays a subterm of the normal forms.  Argument positions
only, not the components of a tuple inside an argument (Tamarin's `getPairTerms`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- How an argument moves along the chain of an injective fact: kept, kept or put inside, or put
strictly inside.  Tamarin's `Constant`, `Increasing`, `StrictlyIncreasing`. -/
inductive MonoKind where
  | constant
  | increasing
  | strict
  deriving DecidableEq, Repr, Inhabited

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

mutual
/-- **`a` occurs strictly inside `b` through argument-wise symbols**: `b` is an application of a
symbol the carrier normalizes argument-wise, and `a` is one of its arguments or occurs so inside
one. -/
def GTermPattern.argwiseSub (T : GTheory Sig) (a : Sig.GTermPattern) :
    Sig.GTermPattern → Bool
  | .func g args => T.argwise g && GTermPattern.argwiseSubList T a args
  | _ => false
/-- `argwiseSub` of a list of arguments: `a` is one of them or occurs so inside one. -/
def GTermPattern.argwiseSubList (T : GTheory Sig) (a : Sig.GTermPattern) :
    List Sig.GTermPattern → Bool
  | [] => false
  | x :: xs => (x == a || GTermPattern.argwiseSub T a x) || GTermPattern.argwiseSubList T a xs
end

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The relation of the premise's argument `a` to the conclusion's `b` that a kind asks. -/
def MonoKind.rel (T : GTheory Sig) : MonoKind → Sig.GTermPattern → Sig.GTermPattern → Bool
  | .constant, a, b => a == b
  | .increasing, a, b => a == b || GTermPattern.argwiseSub T a b
  | .strict, a, b => GTermPattern.argwiseSub T a b

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The argument at position `p` of a protocol fact, or of a fact's pattern. -/
def GFact.argAt {V : Type} (p : Nat) : GFact Sig V → Option (GTerm Sig.toGTermSignature V)
  | .ProtoFact _ args => args[p]?
  | _ => none

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Position `p` of the injective fact `f` moves as `b` asks**: `f` passes `injectiveFactB`, and in
every rule each conclusion `f(u, …)` takes `Fr(u)` or has a premise `f(u, …)` whose argument at `p`
relates to the conclusion's as `b` asks (`MonoKind.rel`). -/
def injectiveMonotoneB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (f : Sig.FactSym) (p : Nat) (b : MonoKind) :
    Bool :=
  injectiveFactB registry f && registry.rules.all fun lr =>
    lr.rule.conclusions.all fun C => match C.firstArgOf f with
      | none => true
      | some u => lr.rule.premises.contains (.Fr u) || lr.rule.premises.any fun P =>
          P.firstArgOf f == some u && match P.argAt p, C.argAt p with
            | some x, some y => b.rel registry.theory x y
            | _, _ => false

end Tamalean.Engine

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GTerm
export Tamalean.Spec.GTermPattern (argwiseSub argwiseSubList)
end Tamalean.Spec.GTerm
