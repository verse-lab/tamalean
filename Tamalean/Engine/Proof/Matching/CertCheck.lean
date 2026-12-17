module

public import Tamalean.Engine.Syntax.Pattern
import Tamalean.Engine.Proof.Matching.MatchSound
import Tamalean.Engine.Theory.Clash
public import Tamalean.Engine.Normalized.Carrier
import Tamalean.Engine.Proof.Matching.Unify

/-!
# The carrier gate

The refutation checker's case splits over producers and emitters (`RefutationChecker`,
`LineageCheck`, `ConsumeBridge`) compare a query pattern with the
registry's rule patterns syntactically.  That is complete only when a step's stored
(normalized) instance and the pattern's plain instance agree.  This module defines the gates
that decide when they do (`certActionGate`, `certFactGate`); `CertCheckSound.lean` proves what
they buy.

The proofs about these definitions are in `CertCheckSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ### The carrier gate

A case split over the registry's producers is a statement about *syntactic* matching of
patterns, so it needs the step's stored (normalized) instance and the pattern's plain
instance to agree.  A carrier that folds a model's `equations:` into itself gives that on
**destructor-free** terms, which is all a trace ever carries, provided

* the carrier is **structural at constructors** (`constructorStructural`);
* the registry is **variable-originating and constructor-only** (`groundedCert`), so a step's
  normalized valuation is destructor-free at every meta a conclusion or an action can mention; and
* the **query** is constructor-built.

Both of those are carrier-wide.  On a carrier that genuinely normalizes — the AC
carriers of the equational builtins — `constructorStructural` is `false`, and the two
disjuncts refuse *every* query, even `Gen(?0, ?1)`, which mentions no theory symbol at all.
The third disjunct is **pattern-local**: it asks only about the symbols that occur in the
query and in the registry patterns the soundness proof reads at the normalized valuation.

* The carrier is argument-wise at every symbol `argwise` admits — the carrier-side law
  `GTheory.ArgwiseFuncs`.  The
  gate reads the carrier's own `argwise`, whose law is the theory's `argwise_sound` field
  (`GTheory.argwiseFuncs_self`), so the gate stays a plain `Bool` on the registry,
  evaluated by `decide` inside stored plans with every call site and arity unchanged.
* A pattern is in the class (`GTermPattern.argwiseNormal`) when every symbol it mentions
  is admitted **and every name of it is a normal form of the carrier** — decided by
  the carrier's own `normTerm`, exactly as `clashNormalized` already does.  The second
  half is what makes the class sound without any atom law on `GTheory`: at the default it
  is the metavariable-and-normal-atom patterns, which is precisely where `Gen(?0, ?1)`,
  `K(?1)` and `Fr(?1)` live.
* The registry side is only what the proof evaluates: for an action query the **actions
  with the query's head** (the emitter of an observed instance has that head, since
  `normAction` is term-wise), for a fact query the conclusions with its head.

The gate is therefore the destructor-free triple *or* that pattern-local condition.  The
free theory is argument-wise at every symbol and normalizes to the identity, so the second
disjunct is `true` there for every query — a
free model passes exactly as it did under the deleted identity-normalizing flag.
`chainUnique` reads `certActionGate` (`actionConsumesFactCheckCS`, `ConsumeBridge`), whose
disjuncts are cashed in in `RefutationCheckerSound`, and the lineage checks read
`certFactGate` (`lineageCoverCheck`, `LineageCheck`).  The reductions that add a node for a
goal read neither: they unify the rule's pattern with the goal (`unifyTerm`, `NodeBinding`),
which asks nothing of the patterns as wholes.  The checks are re-stated here rather than
imported because `GRuleRegistry.groundedB` and `GTermPattern.argwiseAlong` are defined
downstream of this file.
-/

/-- Variable origination and constructor-only rules for a whole registry.  Definitionally
`GRuleRegistry.groundedB` (`GRuleRegistry.groundedCert_eq` in `RefutationChecker`), inlined because
`GProtocolRule.grounded` is defined in a module that imports this one. -/
def GRuleRegistry.groundedCert (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Bool :=
  (registry.rules.all fun lr =>
    (lr.rule.conclusions.flatMap GFact.metas
        ++ lr.rule.actions.flatMap GAction.metas).all fun m =>
      decide (m ∈ lr.rule.premises.flatMap GFact.metas ∨
        m ∈ lr.rule.sideConditions.filterMap fun c =>
          match c with
          | .isFresh (.metaVar m') => some m'
          | .isConst (.metaVar m') => some m'
          | _ => none))
    && registry.constructorOnly

/-! #### The pattern-local class

`GTermPattern.argwiseAlongCert`: every function symbol occurring in the pattern satisfies
`argwise`; metavariables and atoms pass.  `concreteNormal` adds the atom side, decided on the
carrier. -/

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

variable {TSig : GTermSignature} [Destructors TSig]

mutual

/-- Every function symbol in the pattern satisfies `argwise`; metavariables and atoms
pass. -/
def argwiseAlongCert (argwise : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => argwise f && argwiseAlongListCert argwise args

def argwiseAlongListCert (argwise : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => argwiseAlongCert argwise p && argwiseAlongListCert argwise ps

end

mutual

/-- Every name of the pattern is a fixed point of `nrm` — decided by running the carrier's
normalizer on it, as `clashNormalized` does.  This is the atom side of the pattern-local class:
no law about atoms is assumed of the carrier. -/
def concreteNormal (nrm : GTerm TSig → GTerm TSig) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .fresh n => decide (nrm (.fresh n) = .fresh n)
  | .const c => decide (nrm (.const c) = .const c)
  | .func _ args => concreteNormalList nrm args

def concreteNormalList (nrm : GTerm TSig → GTerm TSig) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => concreteNormal nrm p && concreteNormalList nrm ps

end

/-- **The pattern-local class**: built from symbols `argwise` admits, with every name a
normal form of `nrm`.  Under `GTheory.ArgwiseFuncs` normalization commutes with
instantiation on it (`GTermPattern.normTerm_eval_of_argwiseNormal`). -/
def argwiseNormal (nrm : GTerm TSig → GTerm TSig) (argwise : TSig.FunSym → Bool)
    (p : GTermPattern TSig) : Bool :=
  p.argwiseAlongCert argwise && p.concreteNormal nrm

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (argwiseAlongCert argwiseAlongListCert concreteNormal
  concreteNormalList argwiseNormal)
end GTerm

namespace GFactPattern

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

/-- Every term argument of the fact pattern is in the pattern-local class. -/
def argwiseNormal (nrm : Sig.GTerm → Sig.GTerm) (argwise : Sig.FunSym → Bool) :
    GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.argwiseNormal nrm argwise
  | .ProtoFact _ args => args.all (GTermPattern.argwiseNormal nrm argwise)

/-- Same constructor and, for a protocol fact, the same symbol — what an instance of one
can share with an instance of the other modulo a term-wise normalizer. -/
def sameHead : GFactPattern Sig → GFactPattern Sig → Bool
  | .In _, .In _ | .Out _, .Out _ | .Fr _, .Fr _ | .KD _, .KD _ | .KU _, .KU _ | .K _, .K _ => true
  | .ProtoFact s _, .ProtoFact t _ => decide (s = t)
  | _, _ => false

end GFactPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GFact
export Tamalean.Spec.GFactPattern (argwiseNormal sameHead)
end GFact

namespace GActionPattern

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

/-- Every term argument of the action pattern is in the pattern-local class. -/
def argwiseNormal (nrm : Sig.GTerm → Sig.GTerm) (argwise : Sig.FunSym → Bool) :
    GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.argwiseNormal nrm argwise
  | .ProtoAction _ args => args.all (GTermPattern.argwiseNormal nrm argwise)

/-- Same constructor and, for a protocol action, the same symbol. -/
def sameHead : GActionPattern Sig → GActionPattern Sig → Bool
  | .Fresh _, .Fresh _ | .K _, .K _ | .KU _, .KU _ => true
  | .ProtoAction s _, .ProtoAction t _ => decide (s = t)
  | _, _ => false

end GActionPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GAction
export Tamalean.Spec.GActionPattern (argwiseNormal sameHead)
end GAction

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Registry side, actions**: every rule action with the query's head is in the
pattern-local class.  Only those can emit an instance of the query, and the emitter's
pattern is what the soundness proof reads at the normalized valuation. -/
def GRuleRegistry.actionsArgwiseNormal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (argwise : Sig.FunSym → Bool) (Q : GActionPattern Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.actions.all fun ap =>
    !ap.sameHead Q || ap.argwiseNormal registry.theory.normTerm argwise

/-- **Registry side, facts**: every rule conclusion with the query's head is in the
pattern-local class. -/
def GRuleRegistry.conclusionsArgwiseNormal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (argwise : Sig.FunSym → Bool) (F : GFactPattern Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    !fp.sameHead F || fp.argwiseNormal registry.theory.normTerm argwise

/-- The carrier gate for an **action** query: the destructor-free triple, or the
pattern-local condition along `argwise` (see the section docstring).  The trailing parameter
defaults to the carrier's own `argwise`, which is `fun _ => true` for the free theory — so
the gate is vacuously open exactly where the deleted identity-normalizing flag used to
short-circuit it. -/
def certActionGate (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Q : GActionPattern Sig)
    (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  (registry.theory.constructorStructural && registry.groundedCert && Q.constructorOnly)
    || (Q.argwiseNormal registry.theory.normTerm argwise
          && registry.actionsArgwiseNormal argwise Q)

/-- The carrier gate for a **fact** query: the same disjunction, with the registry side
reading the same-head *conclusions*.  `lineageCoverCheck` (`LineageCheck`) consumes it. -/
def certFactGate (registry : GRuleRegistry Sig) [RegistryCarrier registry] (F : GFactPattern Sig)
    (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  (registry.theory.constructorStructural && registry.groundedCert && F.constructorOnly)
    || (F.argwiseNormal registry.theory.normTerm argwise
          && registry.conclusionsArgwiseNormal argwise F)

end Tamalean.Engine
