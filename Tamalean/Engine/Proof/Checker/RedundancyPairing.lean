module

import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Engine.Normalized.LawfulCarrier
import Tamalean.Engine.Normalized.ConstraintLanguage
public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Proof.Checker.RedundancyPatterns
import Tamalean.Engine.Proof.Checker.RedundancyChecker
import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant
public import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Normalized.StandardRegistry

/-!
# Pairing: the redundancy criterion of transparent constructors

Tamarin's normal-form condition N2 (CSF'12, §V-C): no `COERCE` deduces a pair.  A pair the
attacker knows by deconstruction he can as well take apart and rebuild from its components, so
a derivation that coerces `KD(<a, b>)` to `KU(<a, b>)` is redundant.  Tamarin's constraint solver
relies on it twice:

* `illegalCoerce` (in `solveChain`, `Theory/Constraint/Solver/Goals.hs`) kills a deconstruction
  chain that ends in a `coerce` of a pair ("contradicts normal form condition N2");
* `insertAction` (`Theory/Constraint/Solver/Reduction.hs`) splits a `KU` action of a pair at
  once into `KU` actions of its components at earlier nodes (`requiresKU`), and `openGoals`
  (`Goals.hs`) never solves the pair's own `KU` ("handled by `insertAction`").

This file generalizes the condition from `pair` to any **transparent constructor**: a
constructor `f` with a projection rule `[KD f(x₁, …, xₙ)] --> [KD xᵢ]` for every argument
(`TransparentHead`), such as implicit pairing's `pair` with `fst` and `snd`.

* **The criterion** (`pairingCriterion`, step-local): no `coerce` step concludes
  `KU (f(a₁, …, aₙ))` for a transparent `f`.
* **The redundancy elimination** (`pairingEliminate`, a local rewriting): each such `coerce` is
  replaced by its derivation from the components (`deriveKU`): project with the projection
  rules, derive each component the same way (split again if it is transparent, `coerce`
  otherwise), and rebuild with the construction rule `ku_f`, whose label is the replaced step's,
  `KU (f(a₁, …, aₙ))`.  The replacement concludes what the `coerce` concluded from facts it had,
  and logs only `KU` actions, so the trace stays valid with the same `kuFreeLabels`
  (`TraceSurgery`), and every step it emits meets the criterion.
* **The checker hooks.**  The forbidden pattern `illegalCoerce` (a named `coerce` step of a
  transparent application, read after the context's definitions), part of the criterion; and what
  the checker's evidence for
  eager splitting (`kuImplicit`, `ReductionEvidence`, `Builtin.evidence`) is
  proved from: on a
  non-redundant trace a logged `KU (f(a₁, …, aₙ))` has each `KU aₖ` logged earlier
  (`transparentSplit_of`).  It holds when nothing but `ku_f` builds an `f`-application: by the
  carrier (`SplitFacts`, `transparentSplit`: a split registry whose normalizer brings no
  argument-wise head to the root, `GTheory.KeepsArgwiseRoots`: a structural one, multiset union,
  or one of them with ground equations), or by an earlier
  criterion: under Diffie-Hellman or xor a construction can cancel to a pair
  (`(<a, b>^x)^(x⁻¹)`, `<a, b> ⊕ c ⊕ c`), which normal construction rules out
  (`transparentSplit_normal`, `RedundancyNormal.lean`).

The package comes among the built-in criteria after normal construction and normal deduction
(`pairingStep`, `Builtin.deductionCriteria`, whose elimination keeps them), and first among the
criteria of a model over multiset union (`UnionElements.below`), where its elimination has no
earlier criterion to keep.

The proofs about these definitions are in `RedundancyPairingSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.KnowledgeInvariant Tamalean.Engine.StandardRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Transparent constructors -/

/-- The argument patterns `?0, …, ?(n-1)` of a construction rule (`AttackerRules.kuApplyRule`). -/
def argPats (Sig : GProtocolSignature) (n : Nat) : List Sig.GTermPattern :=
  (List.range n).map fun k => .metaVar ⟨k⟩

/-- The valuation sending `?k` to the `k`-th of `args`. -/
def argVal (args : List Sig.GTerm) : Sig.TermValuation :=
  fun id => args.getD id.val (.const "")

/-- The construction rule of the constructor `f`, as the default attacker has it
(`AttackerRules.kuApplyRules`).  That `f` is a constructor (`_hf`) is what makes the rule
constructor-only (`AttackerRules.kuApplyRule_constructorOnly`); validity does not need it. -/
def AttackerRules.kuApply (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    (f : Sig.FunSym)
    (_hf : Sig.isDestructor f = false) : GLawfulProtocolRule Sig where
  rule := AttackerRules.kuApplyRule Sig f
  role := .attacker
  valid := AttackerRules.kuApplyRule_valid Sig f

/-- The requirements on a transparent head, decided once per model: the head is argument-wise
under the registry's normalizer, the registry has `coerce`, the construction rule `ku_f` and
one projection rule per argument, `[KD f(?0, …, ?(n-1))] --> [KD ?i]`, with no action and no
side condition. -/
def TransparentHead.okB (registry : GRuleRegistry Sig) [RegistryCarrier registry] (f : Sig.FunSym)
    (projs : List (GLawfulProtocolRule Sig)) (construct : GLawfulProtocolRule Sig) : Bool :=
  decide (Sig.funArity f = projs.length) && registry.theory.argwise f &&
    decide (AttackerRules.coerce Sig ∈ registry.rules) && decide (construct ∈ registry.rules) &&
    decide (construct.rule = AttackerRules.kuApplyRule Sig f) &&
    projs.zipIdx.all fun (p, i) => decide (p ∈ registry.rules) &&
      decide (p.rule.premises = [.KD (.func f (argPats Sig projs.length))]) &&
      decide (p.rule.conclusions = [.KD (.metaVar ⟨i⟩)]) &&
      p.rule.actions.isEmpty && p.rule.sideConditions.isEmpty

/-- **A transparent constructor of a registry**: a constructor `f` the attacker can take apart
completely, with a projection rule per argument, and its construction rule.  Implicit pairing's
`pair`, with `fst` and `snd`, is one in every model. -/
structure TransparentHead (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  f : Sig.FunSym
  /-- The projection rules, one per argument, in order. -/
  projs : List (GLawfulProtocolRule Sig)
  /-- The construction rule `ku_f`. -/
  construct : GLawfulProtocolRule Sig
  ok : TransparentHead.okB registry f projs construct = true

namespace TransparentHead

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] (h : TransparentHead registry)

/-- The head's arity: the number of its projections. -/
abbrev arity : Nat := h.projs.length

end TransparentHead

/-! ## The criterion -/

section Criterion

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry))

/-- The transparent head for `f` applied to `n` arguments, if any. -/
def headFor (f : Sig.FunSym) (n : Nat) : Option (TransparentHead registry) :=
  heads.find? fun h => h.f == f && h.arity == n

/-- `t` is an application of a transparent head, with its arity. -/
def transparentTerm : Sig.GTerm → Bool
  | .func f args => (headFor registry heads f args.length).isSome
  | _ => false

end Criterion

/-! ## The forbidden pattern `illegalCoerce` -/

section Pattern

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry))

/-- `p` is an application of a transparent head, with its arity. -/
def transparentPattern : Sig.GTermPattern → Bool
  | .func f as => heads.any fun h => h.f == f && h.arity == as.length
  | _ => false

/-- `p` is an application of a transparent head after the substitution `res` of a context's
definitions.  A substitution keeps the head and the arity of an application, so only a
metavariable is substituted: `?x` with `?x = <a, b>` among the context's equations. -/
def resolvesTransparent (res : Sig.GTermPattern → Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .metaVar m => transparentPattern registry heads (res (.metaVar m))
  | p => transparentPattern registry heads p

/-- The step shape Tamarin's `illegalCoerce` rejects: a `coerce` of a transparent application,
read after the context's definitions off the `KU` the context records as its conclusion, or off
the `KD` it records as its premise (a `coerce` concludes `KU` of what its premise is `KD` of; a
search records the premise of an attacker's step, not its conclusion). -/
@[noinline] def illegalCoerceShape : ForbiddenPattern.ResolvedStepShape Sig := fun res r Ps Cs =>
  decide (r = AttackerRules.coerce Sig) &&
    ((Cs.any fun C => match C with
        | .KU p => resolvesTransparent registry heads res p
        | _ => false) ||
      Ps.any fun P => match P with
        | .KD p => resolvesTransparent registry heads res p
        | _ => false)

end Pattern

end Tamalean.Engine
