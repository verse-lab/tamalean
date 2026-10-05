import TamaleanMinimalExample.DhProperties
import TamaleanCore.Normalized.TraceReplay

/-!
# `exec` for `DhTranslated`'s model: an honest run, checked by replay

`dh.spthy`'s `exec` is an exists-trace lemma: some run makes both roles commit on one key.  There
is no trace search, so the witness is written down: the honest run of `TamaleanDHExample`'s
`Trace.lean` (the same rules, over Tamarin's full DH theory there), as a list of rule instances.
Nothing about it is proved by hand: `TraceReplay` fires the instances in order and one `decide`
checks that every one can fire (`honestRun_replays`); the commits and the uniqueness of the fresh
names are checked by `decide` too.

Each honest `Out` reaches the next role through the attacker's `irecv`, `coerce` and `isend`,
since network delivery is not implicit.  Alice computes `('g'^~y)^~x` and Bob `('g'^~x)^~y`; both
labels carry the fragment's single normal form `sharedKey`.
-/

namespace TamaleanMinimalExample.DhTrace

open TamaleanCore Dh

private abbrev Term := protocolSig.GTerm

private def A : Term := .const "A"
private def B : Term := .const "B"
private def skA : Term := .fresh 0
private def skB : Term := .fresh 1
private def ridA : Term := .fresh 2
private def ridB : Term := .fresh 3
private def x : Term := .fresh 4
private def y : Term := .fresh 5

private def exp (a b : Term) : Term := .func .exp [a, b]
private def sign (m k : Term) : Term := .func .sign [m, k]
private def format (a b c d e : Term) : Term := .func .format [a, b, c, d, e]

private def gx : Term := exp (.const "g") x
private def gy : Term := exp (.const "g") y
private def bobSignature : Term := sign (format (.const "0") B A gx gy) skB
private def aliceSignature : Term := sign (format (.const "1") A B gy gx) skA

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- **The honest run**: two key registrations, both session setups, Alice's share, Bob's signed
response and Alice's signed confirmation, each relayed by the attacker. -/
def honestRun : List (GLawfulProtocolRule protocolSig × protocolSig.TermValuation) :=
  [(AttackerRules.fr protocolSig, vals [skA]),
   (Register_key, vals [skA, A]),
   (AttackerRules.fr protocolSig, vals [skB]),
   (Register_key, vals [skB, B]),
   (AttackerRules.fr protocolSig, vals [ridA]),
   (Alice_init, vals [ridA, A, skA, B, skB]),
   (AttackerRules.fr protocolSig, vals [ridB]),
   (Bob_init, vals [ridB, B, skB, A, skA]),
   (AttackerRules.fr protocolSig, vals [x]),
   (Alice_send, vals [ridA, A, B, skA, skB, x]),
   (AttackerRules.irecv protocolSig, vals [gx]),
   (AttackerRules.coerce protocolSig, vals [gx]),
   (AttackerRules.isend protocolSig, vals [gx]),
   (AttackerRules.fr protocolSig, vals [y]),
   (Bob_recvAndSend, vals [ridB, B, A, skB, skA, y, gx]),
   (AttackerRules.irecv protocolSig, vals [bobSignature]),
   (AttackerRules.coerce protocolSig, vals [bobSignature]),
   (AttackerRules.isend protocolSig, vals [bobSignature]),
   (Alice_recvAndSend, vals [ridA, A, B, skA, skB, x, gy]),
   (AttackerRules.irecv protocolSig, vals [aliceSignature]),
   (AttackerRules.coerce protocolSig, vals [aliceSignature]),
   (AttackerRules.isend protocolSig, vals [aliceSignature]),
   (Bob_recv, vals [ridB, B, A, skB, skA, y, gx])]

/-- Every instance fires in turn, from the initial state. -/
theorem honestRun_replays : (registry.replay honestRun).isSome = true := by decide

/-- The key both roles commit on: the normal form of `('g'^~x)^~y`. -/
def sharedKey : Term := registry.theory.normTerm (exp gx y)

/-- **`lemma exec`** of `dh.spthy`, modulo the fragment: Bob commits at step 22 and Alice at
step 18 of the honest run, on the same agents and key. -/
theorem exec : DhProperties.exec :=
  ⟨registry.traceOf honestRun, GRuleRegistry.replay_traces honestRun_replays,
    GDetailedTrace.freshUnique_of_occ (by decide),
    22, 18, A, B, sharedKey, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

end TamaleanMinimalExample.DhTrace
