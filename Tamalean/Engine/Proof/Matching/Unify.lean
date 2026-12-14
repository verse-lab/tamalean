module

public import Tamalean.Engine.Proof.Matching.Match
import Tamalean.Engine.Proof.Matching.MatchSound
public import Tamalean.Engine.Syntax.Pattern

/-!
# Unification chasing: introducing fresh metas for unmatched parameters

The projection search only chases a premise whose metas are *all* determined by
the matched source (`premise.metas ⊆ src.metas`).  That blocks the standard
authentication chases: a rule's session-state premise carries parameters (keys,
session ids) that the observed action does not mention — e.g. `b2Send`'s
`Running(I,R,n)` leaves `psk`/`sid` of its premise `St_R_1(R,sid,I,psk,n)`
undetermined.

This module relaxes that to a **unification** step: chase *any* premise, by
substituting the determined metas (via the match bindings `σ`) and **renaming
the undetermined ones to fresh metas** — offset above every meta currently in
scope (the query `F` and the consequent `C`), so they cannot clash.  Those fresh
metas are new existential unknowns that further chasing constrains.

This file provides the renaming substitution (`Bindings.toSubstOffset`), the bound above a
list of metas (`metaCeil`) and the valuation that reads the renamed metas back (`freshVal`),
with which the checker's reductions introduce fresh metas.

The proofs about these definitions are in `UnifySound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

-- ============================================================================
-- Fresh-meta substitution
-- ============================================================================

/-- Like `toSubst`, but unbound metas are *renamed* to a fresh meta (shifted by
`offset`) rather than left in place — so a premise's undetermined parameters
become fresh unknowns instead of clashing with the query's metas. -/
def Bindings.toSubstOffset (σ : Bindings Sig) (offset : Nat) :
    TermMetaId → Sig.GTermPattern :=
  fun id => (σ.lookup id).getD (.metaVar ⟨id.val + offset⟩)

/-- One past the largest meta value in a list (`0` if empty). -/
def metaCeil (ms : List TermMetaId) : Nat :=
  ms.foldr (fun m acc => max (m.val + 1) acc) 0

/-- The valuation extending the property valuation `qv` with the producing
step's values `val` at the renamed fresh metas (`id + off ↦ val id`).  Below
`off` it is `qv`; at `off` and above it reads `val` shifted back down. -/
def freshVal (off : Nat) (qv val : Sig.TermValuation) : Sig.TermValuation :=
  fun m => if off ≤ m.val then val ⟨m.val - off⟩ else qv m

end Tamalean.Core
