module

public import Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
import Tamalean.Metatheory.Theory.FreshSubtermSound
import Tamalean.Metatheory.Normalized.ArgwiseBound
public import Tamalean.Engine.Theory.FreshSubterm
public import Tamalean.Engine.Normalized.ArgwiseBound

/-!
# Fresh origin: a fresh name the attacker knows was drawn earlier

If a fresh name `~n` occurs in a term the attacker knows after `q` steps, then some step before
`q` consumed its freshness resource `Fr(~n)` (`fresh_origin`).  With fresh-name uniqueness, a
name consumed at step `t` occurs in nothing the attacker knew by `t`
(`not_subterm_before_consumed`).  This is the fact behind "the challenge was known before the
nonce was drawn, so it cannot contain the nonce", which agreement proofs over xor use to rule
out cancellations.

It holds of every registry whose rules but `fr` build every term of their conclusions from what
their premises keep below argument-wise symbols (`GRuleRegistry.argwiseBoundB`, Tamarin's check
of a rule's variables, `unboundCheck`, on its abstraction of the premises), over a carrier that
never invents a fresh atom as a subterm (`NormFreshSubterm`, proved once per builtin and lifted
through the destructor layer in `FreshSubterm.lean`).  The proof is a state invariant along the
trace: every fresh name of a reachable fact but its own `Fr` was drawn by an earlier step
(`fresh_drawn`, `Metatheory/Normalized/ArgwiseBound.lean`).  It asks nothing of the protocol, whose
outputs have their fresh names from their premises, nor of the destructor axioms, whose
destruction rules the check reads like every other rule.

Nothing in this file mentions a protocol or a theory.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.KnowledgeInvariant
open Tamalean.Engine Tamalean.Engine.KnowledgeInvariant

open Tamalean.Metatheory Tamalean.Engine.StandardRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- `Fr(~n)` was consumed by a step before `p`. -/
def ConsumedBefore (dt : GDetailedTrace Sig) (n : Nat) (p : Nat) : Prop :=
  ∃ j < p, Consumes dt j (.fresh n)

section FreshOrigin

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {dt : GDetailedTrace Sig}
  (htr : registry.DetailedTraces dt) (hb : registry.argwiseBoundB = true)
  (hnfs : NormFreshSubterm registry.theory.normTerm) (n : Nat)

include htr hb hnfs in
/-- **Fresh origin**: a fresh name occurring in a term the attacker knows after `q` steps was
consumed (its `Fr` resource) by a step before `q`. -/
theorem fresh_origin : ∀ q T, (GTerm.fresh n).IsSubterm T → KnownAt registry dt q T →
    ConsumedBefore dt n q := by
  intro q T hsub hK
  have hnp := NamesFromPremises.of_normFreshSubterm (union := none) (fun _ h => by simp at h) hb
    hnfs n
  rcases hK with ⟨s, hpre, hT⟩ | ⟨s, hpre, hT⟩
  · obtain ⟨j, hj, hjl, hFr⟩ :=
      fresh_drawn hnp htr q s hpre _ hT (by intro h; cases h) T (by simp [GFact.terms]) hsub
    exact ⟨j, hj, hjl, hFr⟩
  · obtain ⟨j, hj, hjl, hFr⟩ :=
      fresh_drawn hnp htr q s hpre _ hT (by intro h; cases h) T (by simp [GFact.terms]) hsub
    exact ⟨j, hj, hjl, hFr⟩

include htr hb hnfs in
include htr hb hnfs in
/-- **Nothing known by the time a name is consumed contains it.** -/
theorem not_subterm_before_consumed (hwf : registry.frFromFresh) (hfu : dt.FreshUnique)
    {t q : Nat} (hc : Consumes dt t (.fresh n)) (hq : q ≤ t) {T : Sig.GTerm}
    (hK : KnownAt registry dt q T) : ¬ (GTerm.fresh n).IsSubterm T := by
  intro hsub
  obtain ⟨j, hj, hcj⟩ := fresh_origin htr hb hnfs n q T hsub hK
  have := Consumes.unique hwf htr hfu hcj hc
  omega

end FreshOrigin

end Tamalean.Metatheory.KnowledgeInvariant
