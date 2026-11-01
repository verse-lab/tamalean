module

import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Theory.Spine
import Tamalean.Engine.Theory.NormalizationSpec
import Tamalean.Engine.Theory.DestructorConservative
public import Tamalean.Engine.Syntax.Rule

/-!
# L2 without `ReflectsDestructorFree`

`L2.lean` proves "every term in a reachable state is destructor-free" from three
hypotheses: `registry.Grounded`, `PreservesDestructorFree` and
`ReflectsDestructorFree`.  The third is **false** for a carrier that folds a model's
destructor equations into the normalizer: with `sdec(senc(m,k),k) = m`,
`normTerm (sdec(senc(m,k),k)) = m` is destructor-free although the argument is not.

`DestructorFreeSound.lean` reproves the invariant with `ReflectsDestructorFree` replaced by a
strictly weaker law that the destructor carrier *does* satisfy, namely
`GTheory.ReflectsDestructorFreeAtMetas`: reflection is only demanded **through a constructor
context, and only up to normalization**.

The proofs about these definitions are in `DestructorFreeSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

-- ============================================================================
-- §1  Term arguments of facts / actions and their patterns   (from L2.lean)
-- ============================================================================

def GFact.terms : GFact Sig → List Sig.GTerm
  | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  | .ProtoFact _ args => args

def GAction.terms : GAction Sig → List Sig.GTerm
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

def GFactPattern.termArgs : GFactPattern Sig → List Sig.GTermPattern
  | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  | .ProtoFact _ args => args

def GActionPattern.termArgs : GActionPattern Sig → List Sig.GTermPattern
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

-- ============================================================================
-- §6  Variable origination                                  (from L2.lean)
-- ============================================================================

namespace GProtocolRule

def premiseMetas (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.premises.flatMap GFactPattern.metas

def pinnedMetas (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.sideConditions.filterMap fun c =>
    match c with
    | .isFresh (.metaVar m) => some m
    | .isConst (.metaVar m) => some m
    | _ => none

def outputMetas (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.conclusions.flatMap GFactPattern.metas ++ rule.actions.flatMap GActionPattern.metas

/-- **Variable origination** (decidable), unchanged from `L2.lean`: every meta occurring in
a conclusion or action also occurs in a premise, or is pinned by a `~`/`$` side condition. -/
def grounded (rule : GProtocolRule Sig) : Bool :=
  rule.outputMetas.all fun m => decide (m ∈ rule.premiseMetas ∨ m ∈ rule.pinnedMetas)

end GProtocolRule

end Tamalean.Core

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

variable {TSig : GTermSignature}

/-! ### Fact and action levels: the carrier is the identity on constructor-only facts -/

/-- No destructor symbol occurs anywhere in the fact. -/
def GFact.constructorOnly : GFact Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.constructorOnly
  | .ProtoFact _ args => args.all GTerm.constructorOnly

/-- No destructor symbol occurs anywhere in the action. -/
def GAction.constructorOnly : GAction Sig → Bool
  | .Fresh t | .K t | .KU t => t.constructorOnly
  | .ProtoAction _ args => args.all GTerm.constructorOnly

end Tamalean.Core
