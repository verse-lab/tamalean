module

public import Tamalean.Examples.Minimal.CertifiedProofs
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Examples.Minimal.CertifiedProofs
meta import Tamalean.Test.Tactics.GrindLeaves

/-!
# MinimalPSK: every leaf of `certify`'s plans, closed in Lean's context

The regression test of the leaf tactics' lemma set and of the search's oracle.  For every lemma
of `Examples/Minimal/CertifiedProofs.lean` that `certify` or `certify_all_traces` proves by a
plan (all but the exists-trace lemma `executable`, which a trace proves), `#grind_leaves` takes
the plan the search finds, with an explicit leaf for every case as `certify` checks it, states
each of its leaves as a theorem of its own and proves it with the leaf tactics alone: the
realization of its constraints as hypotheses, then `omega`, then `grind` with the translation
lemmas `tamalean_leaf`.  The kernel checks every one, and none depends on an axiom but `propext`,
`Classical.choice` and `Quot.sound`.

The oracle sends all 80 leaves to Lean's context (MinimalPSK's carrier is a destructor layer
over a free base, so no leaf needs the normalizer), and all 80 close.  The log is pinned: a
change of the lemma set, of the realization, of `grind` or of the oracle that loses a leaf, or
that sends one elsewhere, fails here.
-/

@[expose] public section

namespace Tamalean.Test.Tactics.GrindLeavesMinimal

open Tamalean.Examples.Minimal.CertifiedProofs

/--
info: running_implies_fresh: 1 leaf, in Lean's context and closed
register_fresh_unique: 1 leaf, in Lean's context and closed
injective_agreement_A: 6 leaves, all in Lean's context and closed
noninjective_agreement_A: 5 leaves, all in Lean's context and closed
noninjective_agreement_B: 5 leaves, all in Lean's context and closed
running_implies_fresh_full: 6 leaves, all in Lean's context and closed
commit_injective_forall: 1 leaf, in Lean's context and closed
running_before_commit: 1 leaf, in Lean's context and closed
nonce_secrecy: 14 leaves, all in Lean's context and closed
nonce_secrecy_wo_honesty: 14 leaves, all in Lean's context and closed
first_message_payload: 11 leaves, all in Lean's context and closed
first_payload_pair: 6 leaves, all in Lean's context and closed
reply_payload_pair: 6 leaves, all in Lean's context and closed
total: 77 leaves; 77 in Lean's context, all closed; 0 by a reflected closer, of which the leaf tactics close 0; axioms: propext, Classical.choice, Quot.sound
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
