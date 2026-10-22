import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Attack extraction: traces built from the leaves of a failed search

When the search of `certify` fails, it ends in leaves it could not close.  `certify` builds a
trace from each of them in turn (`SolvedForm.build`), and a trace is an attack once the kernel
has run the witness check on it (`Witness.check`, as the tactic `witness` does).  This file pins
down, on MinimalPSK:

* **attacks on false lemmas**, printed by `certify`: an initiator starts a run no responder
  commits to, and, over non-redundant traces, the attacker knows a name he never sends;
* **the negations of those lemmas**, proved by bare `certify`, and **exists-trace lemmas**, proved
  by bare `certify`: no witness is written out, and the proofs use no axiom beyond Lean's.  The
  trace is searched for over non-redundant traces, and is a trace: so the negation of a lemma
  that mentions `KU` is proved over every trace too;
* **the same goals over non-redundant traces** (`SatNonRedundant`, `¬ HoldsNonRedundant`), where
  the kernel also evaluates the redundancy criteria on the trace;
* **what `certify` says when there is no trace**: the lemma holds, or holds over non-redundant
  traces, which for a formula with `KU` says nothing about every trace, or no leaf gives a trace;
* **the leaves in which two steps take one fresh name**.  The search identifies two such steps as
  soon as both are there (`Search.collisionMoves`), so an open leaf has one step for them, and a
  trace can be built from it.  Nonce secrecy without its escape (`DeadEnds.lean`) has the key
  registered for the responder and for the reveal, and in `minimal.spthy`'s `executable` the
  initiator and the responder each chase their `!Psk`: bare `certify` prints the attack on the
  first, and proves the second by the 17-step happy path;
* **the instances of one step**, which the construction makes agree where the search did not.

The redundancy criteria on a witness (`Witness.nonRedundantB`), which the kernel evaluates for an
attack on a lemma over non-redundant traces, are tested in
`Tamalean/Test/Redundancy/NonRedundantWitness.lean`.
-/

namespace Tamalean.Test.Search.AttackExtraction

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK

/-! ## Attacks, printed

An initiator starts a run, and no responder commits to it; the same lemma stated over the model's
non-redundant traces has the same attack, which must then pass the redundancy criteria too, and
the kernel checks that it does.  The attacker knows a name of his own, which he never sends: that
lemma mentions `KU`, so `certify` takes it stated over non-redundant traces (it refuses the lemma
over every trace, which the bridge does not take there; its negation is proved below). -/

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma's formula and passes the model's redundancy criteria, the built-in ones, which `Witness.nonRedundantB` decides
attack trace (2 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. gen_fresh: [Fr(~0)] --[KU(~0)]-> [KU(~0)]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  2. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  3. registerPsk: [Fr(~6)] --[Register($A', $B', ~6)]-> [Psk($A', $B', ~6)]
  4. initA: [Fr(~4), Psk($A', $B', ~6)] --[]-> [Setup_I($A', ~4, $B', ~6)]
  5. i1Send: [Setup_I($A', ~4, $B', ~6), Fr(~2)] --[Running($R, $I, pair(pair($A', $B'), ~2)), Fresh(~2)]-> [St_I_1($A', ~4, $B', ~6, ~2), Out(senc(pair($1, ~2), ~6))]
-/
#guard_msgs in
example : tamarinProperty All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
    ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j := by
  certify

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma's formula and passes the model's redundancy criteria, the built-in ones, which `Witness.nonRedundantB` decides
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  2. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  3. registerPsk: [Fr(~6)] --[Register($A', $B', ~6)]-> [Psk($A', $B', ~6)]
  4. initA: [Fr(~4), Psk($A', $B', ~6)] --[]-> [Setup_I($A', ~4, $B', ~6)]
  5. i1Send: [Setup_I($A', ~4, $B', ~6), Fr(~2)] --[Running($R, $I, pair(pair($A', $B'), ~2)), Fresh(~2)]-> [St_I_1($A', ~4, $B', ~6, ~2), Out(senc(pair($1, ~2), ~6))]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
      ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/-! ## The negation of a lemma, and exists-trace lemmas, by bare `certify` -/

-- A lemma on `KU`: stated explicitly against the registry's attacker.  An attack on it there is
-- one against the full attacker too, by the inclusion (`Tamalean/Test/FullAttacker/Frontend.lean`).
theorem attacker_name_not_sent :
    ¬ (ModuloTheory.Holds registry
      (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j)) := by
  certify

theorem initiator_alone :
    ¬ (tamarinProperty All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
      ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/-- Some initiator generates a nonce: `exists-trace "Ex n #i. Fresh(n) @ i"`. -/
theorem initiator_starts : ModuloTheory.Sat registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

/-- The same in the checker's semantics (`TraceFormula.Sat`). -/
example : TraceFormula.Sat registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

/-! ### A formula named by a definition

A lemma's formula may be a definition (`def`, which `simp` and `whnfR` do not unfold) rather
than a literal or an `abbrev`, and its patterns may be definitions too.  `certify` unfolds them
before it reads the goal (`unfoldFormulaDefinitions`), for an exists-trace lemma and for a lemma
over every trace alike. -/

/-- The nonce of `startedFormula`, a named pattern. -/
def startedNonce : protocolSig.GTermPattern := .metaVar ⟨0⟩

/-- `initiator_starts`'s formula, named. -/
def startedFormula : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [startedNonce]) ⟨0⟩))

theorem initiator_starts_named : ModuloTheory.Sat registry startedFormula := by
  certify

/-- `running_implies_fresh`'s formula, named. -/
def runningFreshFormula : TraceFormula protocolSig :=
  tamarinFormula All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j

theorem running_implies_fresh_named : ModuloTheory.Holds registry runningFreshFormula := by
  certify

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_starts_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initiator_starts_named

/--
info: 'Tamalean.Test.Search.AttackExtraction.running_implies_fresh_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms running_implies_fresh_named

/--
info: 'Tamalean.Test.Search.AttackExtraction.attacker_name_not_sent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attacker_name_not_sent

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_alone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms initiator_alone

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_starts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms initiator_starts

/-! ## The same goals over non-redundant traces

Stated over the traces the model's criteria keep (`ModuloTheory.SatNonRedundant`,
`¬ ModuloTheory.HoldsNonRedundant`), such a goal needs a trace that the criteria keep.  The
search asks its leaves for one, and the kernel evaluates the built-in criteria on it
(`Witness.nonRedundantB`) next to the witness check.  A lemma that mentions `KU` is among them:
over non-redundant traces it is no special case. -/

/-- Some initiator generates a nonce, on a trace the model's criteria keep. -/
theorem initiator_starts_nonRedundant : ModuloTheory.SatNonRedundant registry
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

/-- The same with the criteria written out (`TraceFormula.SatNonRedundant registry R φ`). -/
example : TraceFormula.SatNonRedundant registry HasRedundancyCriteria.criteria
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

theorem initiator_alone_nonRedundant :
    ¬ ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

theorem attacker_name_not_sent_nonRedundant :
    ¬ ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

open Lean Meta in
/-- The constants the proof of `thm` mentions, through the auxiliary declarations it made. -/
private partial def proofConstants (thm : Name) : MetaM NameSet := do
  let rec go (n : Name) (acc : NameSet) : MetaM NameSet := do
    let some info := (← getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

-- The proofs are the two theorems on a checked witness whose trace the criteria keep, with the
-- soundness of the criteria's check on a witness.
run_meta do
  for (thm, closer) in [(``initiator_starts_nonRedundant, ``Witness.satNonRedundant_of_check),
      (``initiator_alone_nonRedundant, ``Witness.not_holdsNonRedundant_of_check),
      (``attacker_name_not_sent_nonRedundant, ``Witness.not_holdsNonRedundant_of_check)] do
    let consts ← proofConstants thm
    for c in [closer, ``Builtin.nonRedundant_of_nonRedundantB] do
      unless consts.contains c do throwError "the proof of {thm} does not mention {c}"

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_starts_nonRedundant' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initiator_starts_nonRedundant

/--
info: 'Tamalean.Test.Search.AttackExtraction.initiator_alone_nonRedundant' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms initiator_alone_nonRedundant

/--
info: 'Tamalean.Test.Search.AttackExtraction.attacker_name_not_sent_nonRedundant' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attacker_name_not_sent_nonRedundant

/-! ## No trace

A lemma that holds has no attack, and a formula no trace satisfies has no witness: the search
proves the opposite lemma, and `certify` says so.  The search is over non-redundant traces.  For
a formula the bridge applies to, that settles every trace.  For one that mentions `KU` it does
not, and the report says so: a `KU` is logged once on a non-redundant trace, and twice on the
trace with two `pub` steps for one name, which `witness` takes. -/

/--
error: certify: no non-redundant trace violates the lemma: the search found a proof of it over
non-redundant traces.  That says nothing about every trace: the bridge to non-redundant traces does
not apply (its formula mentions `KU`), so a redundant trace may still violate the lemma.  A trace
can be supplied with `witness w`.
-/
#guard_msgs in
-- A lemma on `KU`: stated explicitly against the registry's attacker.  An attack on it there is
-- one against the full attacker too, by the inclusion (`Tamalean/Test/FullAttacker/Frontend.lean`).
example : ¬ (ModuloTheory.Holds registry
    (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j)) := by
  certify

/-!
Stated over non-redundant traces, the same goal is false, and `certify` says that the lemma
holds there.
-/

/--
error: certify: the lemma holds over non-redundant traces: the search found a proof of it, so no
non-redundant trace violates it
-/
#guard_msgs in
example : ¬ ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  certify

/--
error: certify: no non-redundant trace satisfies the formula: the search found a proof of its
negation over non-redundant traces
-/
#guard_msgs in
example : ModuloTheory.SatNonRedundant registry
    (.exT ⟨0⟩ (.and (.action (.ProtoAction .Finish []) ⟨0⟩)
      (.neg (.action (.ProtoAction .Finish []) ⟨0⟩)))) := by
  certify

/-- The attack that needs a redundant trace, by hand. -/
-- A lemma on `KU`: stated explicitly against the registry's attacker.  An attack on it there is
-- one against the full attacker too, by the inclusion (`Tamalean/Test/FullAttacker/Frontend.lean`).
theorem ku_logged_twice :
    ¬ (ModuloTheory.Holds registry
      (tamarinFormula All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j)) := by
  witness Witness.ofNamed registry [("pub", [.const "A"]), ("pub", [.const "A"])]

/--
error: certify: the lemma holds against the full attacker: the search found a proof of it against
the registry's attacker, which the bridge to the full attacker carries over, so no trace violates
it
-/
#guard_msgs in
example : ¬ (tamarinProperty All A B k #i. Register(A, B, k) @ #i
    ==> Ex #j. Register(A, B, k) @ #j) := by
  certify

/--
error: certify: no trace satisfies the formula: the search found a proof of its negation
-/
#guard_msgs in
example : ModuloTheory.Sat registry
    (.exT ⟨0⟩ (.and (.action (.ProtoAction .Finish []) ⟨0⟩)
      (.neg (.action (.ProtoAction .Finish []) ⟨0⟩)))) := by
  certify

/-! ## A witness the search does not reach

When no leaf gives a trace, the report of the failed search says why the leaf it reports gives
none.  Here the fuel bound of 3 stops the search for `minimal.spthy`'s `executable` before the
initiator's setup is found. -/

/--
error: certify: no witness trace: the search for a proof of the formula's negation failed, and none of its open leaves gives a trace.  Its report:
out of fuel: this path used up the fuel bound of 3 proof steps; the search's next move there: `chase Setup_I` — case-split the sources of Setup_I(?0, ?1, ?2, ?3)
  raise it (`certify 6`) or continue by hand
  the leaf is not solved: supplies: no edge ends at the premise Setup_I(?0, ?1, ?2, ?3) (position 0) of the step at #6
witness extraction: no trace could be built from this leaf: KU(senc(pair($2, h(~4)), ~3)) at #5: KU(~4) is not explained: no source case of the leaf derives it
path from the goal (3 steps):
  1. open the witness of (∃#0. Finish() @ #0) → Finish() @ #1
  2. `origin Finish` — the step that emitted Finish() → a2Receive at #1
  3. `chase St_I_1` — case-split the sources of St_I_1(?0, ?1, ?2, ?3, ~?4) → i1Send at #6
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #5  KU(senc(pair($2, h(~?4)), ?3))
    ⤷ before #4  [KU(senc(pair($2, h(~?4)), ?3))]
■ #9  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #6  [Fr(~?4)]
■ #4  isend
    consumes: KU(senc(pair($2, h(~?4)), ?3))
    actions:  K(senc(pair($2, h(~?4)), ?3))
    ⤷ before #1  [In(senc(pair($2, h(~?4)), ?3))]
■ #6  i1Send
    consumes: Setup_I(?0, ?1, ?2, ?3), Fr(~?4)
    actions:  Running($R, $I, pair(pair(?0, ?2), ~?4)), Fresh(~?4)
    ⤷ before #1  [St_I_1(?0, ?1, ?2, ?3, ~?4)]
■ #1  a2Receive
    consumes: St_I_1(?0, ?1, ?2, ?3, ~?4), In(senc(pair($2, h(~?4)), ?3))
    actions:  Finish(), Secret(?0, ?2, ~?4), Commit($I, $R, pair(pair(?0, ?2), ~?4)), Honest(?0), Honest(?2)
constraints: (∃#0. Finish() @ #0); ⊤
(supply the trace by hand with `witness w`.)
-/
#guard_msgs in
example : ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify 3

/-! ## Two steps that take one fresh name

Nonce secrecy without its escape (`DeadEnds.lean`): the key is registered for the responder, for
the initiator and for the reveal, and the search identifies each `registerPsk` step with the
first when it appears.  The leaf then gives the attack: an initiator sends its nonce under the
key, the key is revealed, the attacker passes the ciphertext on to the responder, who claims the
nonce secret, and the attacker decrypts it.  The key's reveal comes before the steps that the
decryption's source case records (`SolvedForm.derivationEdges`). -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (20 steps; ~n is a fresh name, $c a public name):
   0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
   1. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
   2. registerPsk: [Fr(~6)] --[Register($B', $A', ~6)]-> [Psk($B', $A', ~6)]
   3. fr: [] --[FreshBuiltin(~8)]-> [Fr(~8)]
   4. initA: [Fr(~8), Psk($B', $A', ~6)] --[]-> [Setup_I($B', ~8, $A', ~6)]
   5. i1Send: [Setup_I($B', ~8, $A', ~6), Fr(~2)] --[Running($R, $I, pair(pair($B', $A'), ~2)), Fresh(~2)]-> [St_I_1($B', ~8, $A', ~6, ~2), Out(senc(pair($1, ~2), ~6))]
   6. revealPsk: [Psk($B', $A', ~6)] --[Reveal($B'), Reveal($A')]-> [Out(~6)]
   7. irecv: [Out(~6)] --[]-> [KD(~6)]
   8. coerce: [KD(~6)] --[KU(~6)]-> [KU(~6)]
   9. irecv: [Out(senc(pair($1, ~2), ~6))] --[]-> [KD(senc(pair($1, ~2), ~6))]
  10. coerce: [KD(senc(pair($1, ~2), ~6))] --[KU(senc(pair($1, ~2), ~6))]-> [KU(senc(pair($1, ~2), ~6))]
  11. isend: [KU(senc(pair($1, ~2), ~6))] --[K(senc(pair($1, ~2), ~6))]-> [In(senc(pair($1, ~2), ~6))]
  12. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  13. initB: [Fr(~4), Psk($B', $A', ~6)] --[]-> [Setup_R($A', ~4, $B', ~6)]
  14. r1Receive: [Setup_R($A', ~4, $B', ~6), In(senc(pair($1, ~2), ~6))] --[]-> [St_R_1($A', ~4, $B', ~6, ~2)]
  15. b2Send: [St_R_1($A', ~4, $B', ~6, ~2)] --[Secret($A', $B', ~2), Running($I, $R, pair(pair($B', $A'), ~2)), Commit($R, $I, pair(pair($B', $A'), ~2)), Honest($A'), Honest($B')]-> [St_R_2($A', ~4, $B', ~6, ~2), Out(senc(pair($2, h(~2)), ~6))]
  16. kd_sdec: [KD(senc(pair($1, ~2), ~6)), KU(~6)] --[]-> [KD(pair($1, ~2))]
  17. kd_snd: [KD(pair($1, ~2))] --[]-> [KD(~2)]
  18. coerce: [KD(~2)] --[KU(~2)]-> [KU(~2)]
  19. isend: [KU(~2)] --[K(~2)]-> [In(~2)]
-/
#guard_msgs in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify

theorem nonce_not_secret_without_escape :
    ¬ (tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j)) := by
  certify

/-- `minimal.spthy`'s `executable`.  The initiator and the responder each chase their `!Psk`, and
the responder's input leads back to the initiator's send: the two `registerPsk` steps, and then
the two `i1Send` steps, are identified, and the leaf gives the happy path. -/
theorem executable :
    ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/--
info: 'Tamalean.Test.Search.AttackExtraction.nonce_not_secret_without_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonce_not_secret_without_escape

/--
info: 'Tamalean.Test.Search.AttackExtraction.executable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms executable

/-! ## The instances of one step

Two steps the leaf identifies are one step of a trace, and the certificate of the leaf has an
instance of the rule for each.  The search equates the two nodes parameter by parameter
(`Reduction.nodeEq`).  A leaf whose merges were not all taken need not have those equations, and
the later instance would leave a parameter a name of its own.  So the construction equates
the instances parameter by parameter, where the leaf's definitions do not make the two patterns
one already (`SolvedForm.instanceEquations`), and the valuation reads the equations with the
leaf's.  Here two instances of `registerPsk`, at `#0` and `#5`. -/

section Instances

open Tamalean.Examples.Minimal.Pattern

private def twoInstances : SolvedForm.Certificate protocolSig :=
  { nodes := [⟨⟨0⟩, registerPsk, [mv 0, mv 1, mv 2]⟩, ⟨⟨5⟩, registerPsk, [mv 7, mv 1, mv 8]⟩] }

/-- With `#0 = #5` in the leaf, the parameters that differ are equated. -/
example : SolvedForm.instanceEquations registry [Constraint.eqIdx ⟨5⟩ ⟨0⟩] twoInstances =
    [.eqTerm (mv 0) (mv 7), .eqTerm (mv 2) (mv 8)] := by decide +kernel

/-- Those the leaf's definitions make one are not: the leaf has them already. -/
example : SolvedForm.instanceEquations registry
    [Constraint.eqIdx ⟨5⟩ ⟨0⟩, .eqTerm (mv 7) (mv 0), .eqTerm (mv 8) (mv 2)] twoInstances =
    [] := by decide +kernel

/-- Two steps the leaf keeps apart are two instances. -/
example : SolvedForm.instanceEquations registry [] twoInstances = [] := by decide +kernel

/-- So are two steps of two rules. -/
example : SolvedForm.instanceEquations registry [Constraint.eqIdx ⟨5⟩ ⟨0⟩]
    { nodes := [⟨⟨0⟩, registerPsk, [mv 0, mv 1, mv 2]⟩, ⟨⟨5⟩, revealPsk, [mv 7, mv 1, mv 8]⟩] } =
    [] := by decide +kernel

end Instances

end Tamalean.Test.Search.AttackExtraction
