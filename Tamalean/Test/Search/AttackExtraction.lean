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
* **the leaves that need a collision of fresh values first**.  The search does not identify two
  steps that take the same fresh name at an open leaf: it tries such collisions in its closing
  suffix, and keeps them only when the leaf closes.  The leaf of nonce secrecy without its
  escape (`DeadEnds.lean`) has two `registerPsk` steps for one key, and so has every leaf of
  `minimal.spthy`'s `executable`: the initiator and the responder each chase their `!Psk`.  From
  such a leaf no trace can be built, and `certify` says so.  Here the collisions are taken by
  hand, with the checker's own reductions (`collide`), and then the traces come out: the attack on
  nonce secrecy, and the 17-step happy path;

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
error: certify: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma's formula and passes the built-in redundancy criteria (`Witness.nonRedundantB`).  The lemma, which is stated over non-redundant traces, is false if these are the model's criteria: they are unless the model has an equational builtin or criteria of its own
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
  0. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  1. registerPsk: [Fr(~6)] --[Register($A, $B, ~6)]-> [Psk($A, $B, ~6)]
  2. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  3. initA: [Fr(~4), Psk($A, $B, ~6)] --[]-> [Setup_I($A, ~4, $B, ~6)]
  4. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  5. i1Send: [Setup_I($A, ~4, $B, ~6), Fr(~2)] --[Running($R, $I, pair(pair($A, $B), ~2)), Fresh(~2)]-> [St_I_1($A, ~4, $B, ~6, ~2), Out(senc(pair($1, ~2), ~6))]
-/
#guard_msgs in
example : tamarinProperty All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
    ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j := by
  certify

/--
error: certify: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma's formula and passes the built-in redundancy criteria (`Witness.nonRedundantB`).  The lemma, which is stated over non-redundant traces, is false if these are the model's criteria: they are unless the model has an equational builtin or criteria of its own
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  1. registerPsk: [Fr(~6)] --[Register($A, $B, ~6)]-> [Psk($A, $B, ~6)]
  2. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  3. initA: [Fr(~4), Psk($A, $B, ~6)] --[]-> [Setup_I($A, ~4, $B, ~6)]
  4. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  5. i1Send: [Setup_I($A, ~4, $B, ~6), Fr(~2)] --[Running($R, $I, pair(pair($A, $B), ~2)), Fresh(~2)]-> [St_I_1($A, ~4, $B, ~6, ~2), Out(senc(pair($1, ~2), ~6))]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
      ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/-! ## The negation of a lemma, and exists-trace lemmas, by bare `certify` -/

theorem attacker_name_not_sent :
    ¬ (tamarinProperty All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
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
example : ¬ (tamarinProperty All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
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
theorem ku_logged_twice :
    ¬ (tamarinProperty All x #i #j. KU(x) @ #i & KU(x) @ #j ==> #i = #j) := by
  witness Witness.ofNamed registry [("pub", [.const "A"]), ("pub", [.const "A"])]

/--
error: certify: the lemma holds: the search found a proof of it, so no trace violates it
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

/-! ## Leaves that need a collision of fresh values first

`minimal.spthy`'s `executable`: the reported leaf has two `registerPsk` steps that take the key
`~?3`, which the leaf does not identify, so no trace is built from it, and none from the other
leaves. -/

/--
error: certify: no witness trace: the search for a proof of the formula's negation failed, and none of its open leaves gives a trace.  Its report:
the chase bound withholds Psk($?8, $?10, ~?3) at #14: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  consumed by initA at #14
witness extraction: no trace could be built from this leaf: the step at #10 (registerPsk): the fresh name ~3 is consumed a second time: two steps of the leaf take Fr(~3), and the leaf does not identify them (a pending collision of fresh values) (and none of the other 4 open leaves gives one)
path from the goal (17 steps):
  1. open the witness of (∃#0. Finish() @ #0) → Finish() @ #1
  2. `origin Finish` — the step that emitted Finish() → a2Receive at #1
  3. `chase St_I_1` — case-split the sources of St_I_1($?0, ~?1, $?2, ~?3, ~?4) → i1Send at #2
  4. `chase Setup_I` — case-split the sources of Setup_I($?0, ~?1, $?2, ~?3) → initA at #3
  5. `chase Psk` — case-split the sources of Psk($?0, $?2, ~?3) → registerPsk at #4
  6. `chase In` — case-split the sources of In(senc(pair($2, h(~?4)), ~?3)) → isend at #5
  7. `chase KU` — case-split the sources of KU(senc(pair($2, h(~?4)), ~?3)) → case 1 of 2: Out(senc(pair($2, h(~?4)), ~?3)) at #6
  8. `chase Out` — case-split the sources of Out(senc(pair($2, h(~?4)), ~?3)) → case 2 of 2: b2Send at #7
  9. `chase St_R_1` — case-split the sources of St_R_1($?5, ~?6, $?7, ~?3, ~?4) → r1Receive at #8
  10. `chase Setup_R` — case-split the sources of Setup_R($?5, ~?6, $?7, ~?3) → initB at #9
  11. `chase Psk 1` — case-split the sources of Psk($?7, $?5, ~?3) → registerPsk at #10
  12. `chase In 1` — case-split the sources of In(senc(pair($1, ~?4), ~?3)) → isend at #11
  13. `chase KU 1` — case-split the sources of KU(senc(pair($1, ~?4), ~?3)) → case 1 of 2: Out(senc(pair($1, ~?4), ~?3)) at #12
  14. `chase Out 1` — case-split the sources of Out(senc(pair($1, ~?4), ~?3)) → case 2 of 2: i1Send at #13
  15. `chase Setup_I 1` — case-split the sources of Setup_I($?8, ~?9, $?10, ~?3) → initA at #14
  16. `chase Fr 1` — case-split the sources of Fr(~?9) → fr at #15
  17. `chase Fr 2` — case-split the sources of Fr(~?4) → fr at #16
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4  registerPsk
    consumes: Fr(~?3)
    actions:  Register($?0, $?2, ~?3)
    ⤷ before #3  [Psk($?0, $?2, ~?3)]
■ #10  registerPsk
    consumes: Fr(~?3)
    actions:  Register($?7, $?5, ~?3)
    ⤷ before #9  [Psk($?7, $?5, ~?3)]
■ #15  fr
    actions:  FreshBuiltin(~?9)
    ⤷ before #14  [Fr(~?9)]
■ #16  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #13  [Fr(~?4)]
■ #3  initA
    consumes: Fr(~?1), Psk($?0, $?2, ~?3)
    ⤷ before #2  [Setup_I($?0, ~?1, $?2, ~?3)]
■ #9  initB
    consumes: Fr(~?6), Psk($?7, $?5, ~?3)
    ⤷ before #8  [Setup_R($?5, ~?6, $?7, ~?3)]
■ #14  initA
    consumes: Fr(~?9), Psk($?8, $?10, ~?3)
    ⤷ before #13  [Setup_I($?8, ~?9, $?10, ~?3)]
■ #2  i1Send
    consumes: Setup_I($?0, ~?1, $?2, ~?3), Fr(~?4)
    actions:  Running($R, $I, pair(pair($?0, $?2), ~?4)), Fresh(~?4)
    ⤷ before #1  [St_I_1($?0, ~?1, $?2, ~?3, ~?4)]
■ #13  i1Send
    consumes: Setup_I($?8, ~?9, $?10, ~?3), Fr(~?4)
    actions:  Running($R, $I, pair(pair($?8, $?10), ~?4)), Fresh(~?4)
    ⤷ before #12  [Out(senc(pair($1, ~?4), ~?3))]
■ #12  ?
    in state: Out(senc(pair($1, ~?4), ~?3))
    ⤷ before #11  [KU(senc(pair($1, ~?4), ~?3))]
■ #11  isend
    consumes: KU(senc(pair($1, ~?4), ~?3))
    actions:  K(senc(pair($1, ~?4), ~?3))
    ⤷ before #8  [In(senc(pair($1, ~?4), ~?3))]
■ #8  r1Receive
    consumes: Setup_R($?5, ~?6, $?7, ~?3), In(senc(pair($1, ~?4), ~?3))
    ⤷ before #7  [St_R_1($?5, ~?6, $?7, ~?3, ~?4)]
■ #7  b2Send
    consumes: St_R_1($?5, ~?6, $?7, ~?3, ~?4)
    actions:  Secret($?5, $?7, ~?4), Running($I, $R, pair(pair($?7, $?5), ~?4)), Commit($R, $I, pair(pair($?7, $?5), ~?4)), Honest($?5), Honest($?7)
    ⤷ before #6  [Out(senc(pair($2, h(~?4)), ~?3))]
■ #6  ?
    in state: Out(senc(pair($2, h(~?4)), ~?3))
    ⤷ before #5  [KU(senc(pair($2, h(~?4)), ~?3))]
■ #5  isend
    consumes: KU(senc(pair($2, h(~?4)), ~?3))
    actions:  K(senc(pair($2, h(~?4)), ~?3))
    ⤷ before #1  [In(senc(pair($2, h(~?4)), ~?3))]
■ #1  a2Receive
    consumes: St_I_1($?0, ~?1, $?2, ~?3, ~?4), In(senc(pair($2, h(~?4)), ~?3))
    actions:  Finish(), Secret($?0, $?2, ~?4), Commit($I, $R, pair(pair($?0, $?2), ~?4)), Honest($?0), Honest($?2)
constraints: (∃#0. Finish() @ #0); ⊤
other goals of this leaf that are not solved:
  Fr(~?3) at #10: chaseBound reached
  Fr(~?6) at #9: chaseBound reached
  Fr(~?1) at #3: chaseBound reached
4 other open leaves, in the search's order:
  - the chase bound withholds Psk(?11, ?12, ~?3) at #24: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Fr(~?8) at #22: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Fr(~?15) at #26: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  - the chase bound withholds Fr(~?15) at #34: facts of its shape were chased 2 times on this path already (chaseBound = 2)
(supply the trace by hand with `witness w`.)
-/
#guard_msgs in
example : ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/-- One round of the collisions of fresh values pending at a leaf, taken by hand with the
checker's reductions: two steps that take one fresh name are one step (`freshUnique`), their
recorded conclusions are one fact (`conclusionEq`), and a `Fr` premise whose name the equations
so obtained rename is restated under the new name (`splitEq`, whose other case the checker
closes), so that the next round sees it. -/
def collideOnce {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (leaf : OpenLeaf Sig) :
    OpenLeaf Sig :=
  let apply := fun (l : OpenLeaf Sig) (gen : Ctx Sig → List (Reduction Sig)) =>
    (gen l.ctx).foldl (fun l r =>
      match SolvedForm.stepLeaf registry refs D l r with
      | some l' => if progresses l.ctx [l'.ctx] then l' else l
      | none => l) l
  let renames := fun (ctx : Ctx Sig) =>
    let defs := ctxDefs registry.theory ctx
    (frPremiseList ctx).filterMap fun (p, _) =>
      match p, resolveN defs (defs.length + 1) p with
      | .metaVar m, .metaVar m' => if m == m' then none else some (Reduction.splitEq m m')
      | _, _ => none
  apply (apply (apply leaf (freshUniqueMovesE registry)) conclusionEqMoves) renames

/-- The rounds, until one takes no move. -/
def collideRounds {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) :
    Nat → OpenLeaf Sig → OpenLeaf Sig
  | 0, l => l
  | n + 1, l =>
      let l' := collideOnce registry refs D l
      if l'.path.length == l.path.length then l else collideRounds registry refs D n l'

/-- **The collisions of fresh values pending at a leaf, taken by hand.** -/
def collide {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (l : OpenLeaf Sig) :
    OpenLeaf Sig :=
  collideRounds registry refs D 12 l

/-- `certify`, with `collide` taken at each open leaf before a trace is built from it. -/
elab "certify_colliding" : tactic =>
  Tamalean.Core.Refutation.Interactive.certifyCore none 26 none (prepare? := some ``collide)

/-! Nonce secrecy without its escape (`DeadEnds.lean`): with the two `registerPsk` steps
identified, the leaf gives the attack.  The attacker has the key revealed, encrypts a name of his
own for the responder, who claims it secret, and sends it. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (16 steps; ~n is a fresh name, $c a public name):
   0. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
   1. registerPsk: [Fr(~6)] --[Register($B, $A, ~6)]-> [Psk($B, $A, ~6)]
   2. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
   3. initB: [Fr(~4), Psk($B, $A, ~6)] --[]-> [Setup_R($A, ~4, $B, ~6)]
   4. pub: [] --[KU($1)]-> [KU($1)]
   5. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
   6. gen_fresh: [Fr(~2)] --[KU(~2)]-> [KU(~2)]
   7. ku_pair: [KU($1), KU(~2)] --[KU(pair($1, ~2))]-> [KU(pair($1, ~2))]
   8. revealPsk: [Psk($B, $A, ~6)] --[Reveal($B), Reveal($A)]-> [Out(~6)]
   9. irecv: [Out(~6)] --[]-> [KD(~6)]
  10. coerce: [KD(~6)] --[KU(~6)]-> [KU(~6)]
  11. ku_senc: [KU(pair($1, ~2)), KU(~6)] --[KU(senc(pair($1, ~2), ~6))]-> [KU(senc(pair($1, ~2), ~6))]
  12. isend: [KU(senc(pair($1, ~2), ~6))] --[K(senc(pair($1, ~2), ~6))]-> [In(senc(pair($1, ~2), ~6))]
  13. r1Receive: [Setup_R($A, ~4, $B, ~6), In(senc(pair($1, ~2), ~6))] --[]-> [St_R_1($A, ~4, $B, ~6, ~2)]
  14. b2Send: [St_R_1($A, ~4, $B, ~6, ~2)] --[Secret($A, $B, ~2), Running($I, $R, pair(pair($B, $A), ~2)), Commit($R, $I, pair(pair($B, $A), ~2)), Honest($A), Honest($B)]-> [St_R_2($A, ~4, $B, ~6, ~2), Out(senc(pair($2, h(~2)), ~6))]
  15. isend: [KU(~2)] --[K(~2)]-> [In(~2)]
-/
#guard_msgs in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify_colliding

theorem nonce_not_secret_without_escape :
    ¬ (tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j)) := by
  certify_colliding

/-- `minimal.spthy`'s `executable`: with the collisions taken, the first leaf gives the happy
path. -/
theorem executable :
    ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify_colliding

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

end Tamalean.Test.Search.AttackExtraction
