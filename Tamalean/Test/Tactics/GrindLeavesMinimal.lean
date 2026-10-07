import Tamalean.Examples.Minimal.CertifiedProofs
import Tamalean.Test.Tactics.GrindLeaves

/-!
# MinimalPSK: every leaf of `certify`'s plans, closed in Lean's context

The regression test of the leaf tactics' lemma set.  For every lemma of
`Examples/Minimal/CertifiedProofs.lean` that `certify` or `certify_all_traces` proves by a plan
(all but the exists-trace lemma `executable`, which a trace proves), `#grind_leaves` takes the
plan the search finds, states each of its leaves as a theorem of its own (the explicit leaves,
which the reflected closer closes in `certify`, and every branch a reduction prunes) and proves
it with the leaf tactics alone: the realization of its constraints as hypotheses, then `omega`,
then `grind` with the translation lemmas `tamalean_leaf`.  The kernel checks every one, and none
depends on an axiom but `propext`, `Classical.choice` and `Quot.sound`.

All 80 leaves close.  The count is pinned: a change of the lemma set, of the realization or of
`grind` that loses a leaf fails here.
-/

namespace Tamalean.Test.Tactics.GrindLeavesMinimal

open Tamalean.Examples.Minimal.CertifiedProofs

set_option maxRecDepth 8000

/--
info: running_implies_fresh: 1 of 1 leaves closed
register_fresh_unique: 1 of 1 leaves closed
injective_agreement_A: 6 of 6 leaves closed
noninjective_agreement_A: 5 of 5 leaves closed
noninjective_agreement_B: 5 of 5 leaves closed
running_implies_fresh_full: 6 of 6 leaves closed
commit_injective_forall: 1 of 1 leaves closed
running_before_commit: 1 of 1 leaves closed
nonce_secrecy: 24 of 24 leaves closed
nonce_secrecy_wo_honesty: 23 of 23 leaves closed
first_message_payload: 3 of 3 leaves closed
first_payload_pair: 2 of 2 leaves closed
reply_payload_pair: 2 of 2 leaves closed
total: 80 leaves, 80 closed by the leaf tactics; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves
  certify [running_implies_fresh, register_fresh_unique, injective_agreement_A,
    noninjective_agreement_A, noninjective_agreement_B, running_implies_fresh_full,
    commit_injective_forall, running_before_commit, nonce_secrecy, nonce_secrecy_wo_honesty]
  certify_all_traces [first_message_payload, first_payload_pair, reply_payload_pair]

/--
info: 'Tamalean.Test.Tactics.GrindLeavesMinimal.nonce_secrecy.leaf_0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy.leaf_0

end Tamalean.Test.Tactics.GrindLeavesMinimal
