module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Equations between sums, solved modulo xor

`spthy/xor_pad.spthy` is a one-time pad read by a pattern with a sum.  `Encrypt` stores
`~m ⊕ k` under the pad `k` of an agent, and `Decrypt` reads the ciphertext by `m ⊕ k`, with `m`
of no sort; `Digest` reads it by `h(z)`.  Tamarin 1.10.0 verifies the four lemmas in 4, 6, 2 and
4 steps, with no wellformedness warning.

Unifying `Decrypt`'s premise with `Encrypt`'s conclusion leaves an equation between two sums,
`?m ⊕ ~k = ~m' ⊕ ~k`.  The search used to have no move for it: it was stuck at that leaf, and
built no trace from it.  It now solves it for `?m` (`Reduction.solveFor`, in the group of xor
the carrier records): `?m = ~m'`, the normal form of `~m' ⊕ ~k ⊕ ~k`, and the lemmas follow, the
exists-trace one by a trace the search builds.  For `Digest`, `h(?z) = ~m' ⊕ ~k` has no solution
once the pad is a name: the search chases the pad first, the leaf is closed as it stands, and
the summands' multiplicities of xor's lemma set refute it in Lean's context.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/xor_pad.spthy"

namespace XorPad

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation

/-- **What is decrypted was sent.** -/
theorem received_sent : Lemmas.received_sent := by
  certify

/-- **A message is decrypted for one agent only**: two decryptions of one message read one
ciphertext. -/
theorem one_recipient : Lemmas.one_recipient := by
  certify

/-- **No ciphertext is a hash.** -/
theorem no_digest : Lemmas.no_digest := by
  certify

/-- **A message can be decrypted**: the trace, of five steps, is the search's. -/
theorem receivable : Lemmas.receivable := by
  certify

/--
info: 'Tamalean.Test.Spthy.XorPad.received_sent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms received_sent

/--
info: 'Tamalean.Test.Spthy.XorPad.one_recipient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms one_recipient

/--
info: 'Tamalean.Test.Spthy.XorPad.receivable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms receivable

/-! The leaves of the plans, where the search's oracle sends them, and that the leaf tactics close
them. -/

/--
info: received_sent: 1 leaf; 1 by a reflected closer (openContra ×1), all closed by the leaf tactics too
one_recipient: 2 leaves; 2 by a reflected closer (openContra ×1, freshTwiceClash ×1), all closed by the leaf tactics too
no_digest: 0 leaves, all in Lean's context and closed
total: 3 leaves; 0 in Lean's context, all closed; 3 by a reflected closer, of which the leaf tactics close 3; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [received_sent, one_recipient, no_digest]

end XorPad

end Tamalean.Test.Spthy
