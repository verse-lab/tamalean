module

public import Tamalean.Examples.Minimal.CertifiedProofs
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Examples.Minimal.CertifiedProofs
meta import Tamalean.Test.Tactics.GrindLeaves

/-!
# MinimalPSK: every leaf of `certify`'s plans, closed in Lean's context too

The regression test of the leaf tactics' lemma set, which hand proofs use, and of the search's
oracle.  For every lemma
of `Examples/Minimal/CertifiedProofs.lean` that `certify` or `certify_all_traces` proves by a
plan (all but the exists-trace lemma `executable`, which a trace proves), `#grind_leaves` takes
the plan the search finds, with an explicit leaf for every case as `certify` checks it, states
each of its leaves as a theorem of its own and proves it with the leaf tactics alone: the
realization of its constraints as hypotheses, then `omega`, then `grind` with the translation
lemmas `tamalean_leaf`.  The kernel checks every one, and none depends on an axiom but `propext`,
`Classical.choice` and `Quot.sound`.

The oracle sends all 61 leaves to the reflected closer of the test that closes them, which
`certify` has the kernel evaluate: the syntactic closer, `clashEquation`, `openContra`,
`orderClash` and `freshTwiceClash`.  The leaf tactics close all 61 too (MinimalPSK's carrier is a destructor layer over
a free base, so no leaf needs the normalizer).  The log is pinned: a change of the lemma set, of
the realization, of `grind` or of the oracle that loses a leaf, or that sends one elsewhere,
fails here.
-/

public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Test.Tactics.GrindLeavesMinimal

open Tamalean.Examples.Minimal.CertifiedProofs

/--
info: running_implies_fresh: 1 leaf; 1 by a reflected closer (syntactic ×1), all closed by the leaf tactics too
register_fresh_unique: 1 leaf; 1 by a reflected closer (syntactic ×1), all closed by the leaf tactics too
injective_agreement_A: 6 leaves; 6 by a reflected closer (clashEquation ×1, openContra ×1, syntactic ×2, freshTwiceClash ×2), all closed by the leaf tactics too
noninjective_agreement_A: 5 leaves; 5 by a reflected closer (clashEquation ×1, openContra ×1, syntactic ×1, freshTwiceClash ×2), all closed by the leaf tactics too
noninjective_agreement_B: 5 leaves; 5 by a reflected closer (openContra ×1, clashEquation ×1, syntactic ×1, freshTwiceClash ×2), all closed by the leaf tactics too
running_implies_fresh_full: 6 leaves; 6 by a reflected closer (syntactic ×2, openContra ×1, clashEquation ×1, freshTwiceClash ×2), all closed by the leaf tactics too
commit_injective_forall: 1 leaf; 1 by a reflected closer (syntactic ×1), all closed by the leaf tactics too
running_before_commit: 1 leaf; 1 by a reflected closer (orderClash ×1), all closed by the leaf tactics too
nonce_secrecy: 14 leaves; 14 by a reflected closer (freshTwiceClash ×10, syntactic ×3, clashEquation ×1), all closed by the leaf tactics too
nonce_secrecy_wo_honesty: 14 leaves; 14 by a reflected closer (syntactic ×5, freshTwiceClash ×8, clashEquation ×1), all closed by the leaf tactics too
first_message_payload: 3 leaves; 3 by a reflected closer (clashEquation ×2, syntactic ×1), all closed by the leaf tactics too
first_payload_pair: 2 leaves; 2 by a reflected closer (clashEquation ×1, syntactic ×1), all closed by the leaf tactics too
reply_payload_pair: 2 leaves; 2 by a reflected closer (syntactic ×2), all closed by the leaf tactics too
total: 61 leaves; 0 in Lean's context, all closed; 61 by a reflected closer, of which the leaf tactics close 61; axioms: propext, Classical.choice, Quot.sound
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
