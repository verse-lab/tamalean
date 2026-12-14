module

import Tamalean.Engine.Normalized.Carrier
import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Theory.Spine
import Tamalean.Engine.Theory.NormalizationSpec
import Tamalean.Engine.Theory.DestructorConservative
public import Tamalean.Engine.Syntax.Rule

/-!
# Destructor-freeness of reachable terms

Every term in a reachable state is destructor-free, under three hypotheses:
`registry.Grounded`, `PreservesDestructorFree` and `GTheory.ReflectsDestructorFreeAtMetas`.
The third is a weak reflection law.  The strong one, that a term whose normal form is
destructor-free is itself destructor-free, is **false** for a carrier that folds a model's
destructor equations into the normalizer: with `sdec(senc(m,k),k) = m`,
`normTerm (sdec(senc(m,k),k)) = m` is destructor-free although the argument is not.
`ReflectsDestructorFreeAtMetas` demands reflection only **through a constructor context, and
only up to normalization**, which the destructor carrier satisfies.

The proofs about these definitions are in `DestructorFreeSound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Spec.Syntax

open Tamalean.Core
variable {TSig : GTermSignature} {Sig : GProtocolSignature}

-- ============================================================================
-- §1  Term arguments of facts / actions and their patterns
-- ============================================================================

def GFact.terms : GFact Sig → List Sig.GTerm
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => [t]
  | .ProtoFact _ args => args

def GAction.terms : GAction Sig → List Sig.GTerm
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

def GFactPattern.termArgs : GFactPattern Sig → List Sig.GTermPattern
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => [t]
  | .ProtoFact _ args => args

def GActionPattern.termArgs : GActionPattern Sig → List Sig.GTermPattern
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

-- ============================================================================
-- §6  Variable origination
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

/-- **Variable origination** (decidable): every meta occurring in
a conclusion or action also occurs in a premise, or is pinned by a `~`/`$` side condition. -/
def grounded (rule : GProtocolRule Sig) : Bool :=
  rule.outputMetas.all fun m => decide (m ∈ rule.premiseMetas ∨ m ∈ rule.pinnedMetas)

end GProtocolRule

end Tamalean.Spec.Syntax

namespace Tamalean.Spec.Syntax

open Tamalean.Core
variable {Sig : GProtocolSignature}
variable {TSig : GTermSignature}

/-! ### Fact and action levels: the carrier is the identity on constructor-only facts -/

/-- No destructor symbol occurs anywhere in the fact. -/
def GFact.constructorOnly : GFact Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.constructorOnly
  | .ProtoFact _ args => args.all GTerm.constructorOnly

/-- No destructor symbol occurs anywhere in the action. -/
def GAction.constructorOnly : GAction Sig → Bool
  | .Fresh t | .K t | .KU t => t.constructorOnly
  | .ProtoAction _ args => args.all GTerm.constructorOnly

end Tamalean.Spec.Syntax
