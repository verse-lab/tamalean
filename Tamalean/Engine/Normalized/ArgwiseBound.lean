module

public import Tamalean.Engine.Normalized.DestructorFree
public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Syntax.Attacker

/-!
# Every term a rule concludes is built from what its premises keep

Tamarin checks of every protocol rule that each variable of its conclusions and actions occurs in
a premise, but the public ones (`unboundCheck`, `lib/theory/src/Theory/Tools/Wellformedness.hs`),
and that no rule mentions a fresh name as a constant (`freshNamesReport`).  Modulo an equational
theory a premise binds a variable only where normalization keeps it: Tamarin's abstraction of the
premises (`multRestrictedReport`) replaces every premise subterm whose head may reduce by a fresh
variable, so that `[In('g'^x)] --> [Out(x)]` has `x` unbound.

`GRuleRegistry.argwiseBoundB` asks it, in the form the proofs read, of every rule but `fr`: every
term of a conclusion is built, by applications, from public names, public variables, and subterms
that a premise has below argument-wise symbols only, or below the carrier's union, which Tamarin's
abstraction keeps too (`GProtocolRule.argwiseBound`, `GTheory.keptAt`).  A variable,
and a fresh name, occur in a conclusion only inside such a subterm.  Then a fresh name of a fact a
step concludes is one of a fact it consumes or reads, after normalization, and every fresh name of
a reachable fact but its own `Fr` was drawn by an earlier step (`fresh_drawn`,
`Metatheory/Normalized/ArgwiseBound.lean`).  A fresh variable counts as no other: `[] --> [Out(~x)]`
puts any name into the trace without its `Fr`.  The default attacker's rules pass the check but
`fr`, whose conclusion `Fr(~x)` is the name's own resource; so do a model's destruction rules
wherever the right-hand side of the equation sits below argument-wise symbols of the carrier.

The check is more liberal than Tamarin's in two places, where the proofs need no more.  It reads
conclusions only: an action carries no name into a later fact, so `[In(x)] --[A(y)]-> []` passes
it, which Tamarin rejects.  And a fresh name a premise keeps may recur in a conclusion:
`[In(~'n')] --> [Out(~'n')]` passes it, which Tamarin rejects for the constant alone.

The symbols at which normalization is known to be argument-wise (`GTheory.argwiseAt`), those
the checks descend through (`GTheory.keptAt`), and the subterms a pattern keeps below them
(`GTermPattern.argwiseSubterms`) are defined here, beside the check; their properties are in
`Metatheory/Normalized/Constructible.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {TSig : GTermSignature} [Destructors TSig]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace GTheory

/-- **The symbols at which the carrier's normalizer is known to be argument-wise**: every
constructor when the normalizer is structural, and those of its gate (`GTheory.argwise`).  The
flag comes first: the kernel evaluates it at once, and the gate of a carrier built from a rewrite
theory only by evaluating the theory's opacity. -/
def argwiseAt (T : GTheory Sig) (f : Sig.FunSym) : Bool :=
  (T.constructorStructural && !Sig.isDestructor f) || T.argwise f

/-- **The symbols the checks descend through**: those of the gate (`argwiseAt`), and the
carrier's union `union`, if it has one (`UnionGate`).  Normalizing a union keeps its parts'
elements, not the parts, so what a check reads below a union is what the elements of a part's
normal form say.  Tamarin's abstraction of a rule's premises descends through every symbol it
knows to be irreducible, and multiset union is one. -/
def keptAt (T : GTheory Sig) (union : Option Sig.FunSym) (f : Sig.FunSym) : Bool :=
  match union with
  | none => T.argwiseAt f
  | some u => T.argwiseAt f || decide (f = u)

end GTheory

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

mutual

/-- **The subterms of the pattern below gated symbols only**: the pattern itself, and those of the
arguments of an application of a gated symbol.  Tamarin's abstraction of a premise
(`abstractTerm` in `multRestrictedReport'`) keeps them: it descends through the symbols it knows
to be irreducible, and replaces each subterm with another head by a variable. -/
def argwiseSubterms (argwise : TSig.FunSym → Bool) :
    GTermPattern TSig → List (GTermPattern TSig)
  | .metaVar m => [.metaVar m]
  | .fresh n => [.fresh n]
  | .const c => [.const c]
  | .func f args => .func f args :: if argwise f then argwiseSubtermsList argwise args else []

/-- `argwiseSubterms` of each pattern of the list, one after the other. -/
def argwiseSubtermsList (argwise : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => argwiseSubterms argwise p ++ argwiseSubtermsList argwise ps

end

mutual

/-- **The pattern is built from patterns `keep` admits**: it is admitted, or a public name, or an
application whose arguments are built so.  A variable and a fresh name only where `keep` admits
them, unlike `coveredBy`, which admits every fresh name. -/
def boundBy (keep : GTermPattern TSig → Bool) : GTermPattern TSig → Bool
  | .metaVar m => keep (.metaVar m)
  | .fresh n => keep (.fresh n)
  | .const _ => true
  | .func f args => keep (.func f args) || boundByList keep args

/-- `boundBy` of every pattern of the list. -/
def boundByList (keep : GTermPattern TSig → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => boundBy keep p && boundByList keep ps

end

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (argwiseSubterms argwiseSubtermsList boundBy boundByList)
end GTerm

namespace GProtocolRule

/-- The subterms the rule's premises keep, below gated symbols only: what Tamarin's abstraction
of the premises leaves. -/
def argwisePremiseSubterms (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) :
    List Sig.GTermPattern :=
  r.premises.flatMap fun P => P.termArgs.flatMap (GTermPattern.argwiseSubterms argwise)

/-- The metavariables of the rule's public side conditions (`$x`). -/
def publicMetas (r : GProtocolRule Sig) : List TermMetaId :=
  r.sideConditions.filterMap fun c =>
    match c with
    | .isConst (.metaVar m) => some m
    | _ => none

/-- A subterm the rule's premises keep below gated symbols only, or a public variable. -/
def boundKept (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) (q : Sig.GTermPattern) :
    Bool :=
  decide (q ∈ r.argwisePremiseSubterms argwise) || decide (q ∈ r.publicMetas.map .metaVar)

/-- **Every term of a conclusion is built from what the premises keep**: from public names, public
variables, and subterms a premise has below gated symbols only (`boundKept`).  Tamarin's check of
a rule's variables (`unboundCheck`) on its abstraction of the premises, where a fresh variable is
bound only by a premise and a fresh name never.  `[Fr(~k), In(<x, y>)] --> [Out(<h(x), ~k>)]`
passes it where the pair is argument-wise; `[In(exp('g', x))] --> [Out(x)]` does not where `exp`
is not, nor do `[] --> [Out(~x)]` and `[] --> [Out(~'n')]`. -/
def argwiseBound (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Bool :=
  r.conclusions.all fun C => C.termArgs.all (GTermPattern.boundBy (r.boundKept argwise))

end GProtocolRule

end Tamalean.Spec

namespace Tamalean.Engine

variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **Every rule of the registry but `fr` has every term of its conclusions built from what its
premises keep** (`GProtocolRule.argwiseBound`), at the symbols where the carrier is argument-wise
and through its union `union` if it has one (`GTheory.keptAt`).  `fr` concludes the resource
`Fr(~x)` of the name it draws. -/
def GRuleRegistry.argwiseBoundB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (union : Option Sig.FunSym := none) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.argwiseBound (registry.theory.keptAt union) || decide (lr = TextbookAttacker.fr Sig)

end Tamalean.Engine
