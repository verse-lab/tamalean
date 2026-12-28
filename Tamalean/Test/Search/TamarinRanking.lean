module

import Tamalean.Metatheory
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Spthy.MinimalSpthy
import Tamalean.Examples.DH.Types
import Tamalean.Test.Frontend.DHModel
import Tamalean.Examples.Xor.Secrecy
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Spthy.MinimalSpthy
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Examples.Xor.Secrecy
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Tamarin's smart ranking, step by step against Tamarin's proofs

Tamarin's default ranking, rebuilt as `Heuristic.tamarinSmart`
(`Tamalean/Engine/Search/TamarinRanking.lean`), checked against the proofs Tamarin 1.12.0 saves
for eight lemmas both tools prove: four of `minimal.spthy` (read as written), three of `dh.spthy`
and LAK06's `helpingSecrecy`, each with the sources the model registers.  Each plan that
`certify ranked_by (.tamarinSmart registry)` finds is pinned below in Tamarin's proof syntax
(`tamalean.certifyTrace`): `solve( g )` for a move that answers a goal Tamarin's ranking sees, the
move's kind in brackets for one Tamarin's simplifier makes, and for a split whose cases, all but at
most one, close without such a goal, which Tamarin's equation store makes without one
(`Search.tamarinTraceG`); a metavariable is marked with its sort, `~?n` fresh and `$?n` public, as
Tamarin prints `~x` and `$A`.  Tamarin's proofs are in
`scripts/tamarin-ranking/proofs/`; `scripts/tamarin-ranking/compare.py` walks each plan together
with Tamarin's proof, step by step, and `comparison.txt` there is its output on this file.

**Kept in line by CI.**  After the tests, CI runs `sh scripts/tamarin-ranking/compare-all.sh
--check` on the plans pinned here, which `lake test` has just checked against what `certify`
finds.  It fails where, from the goals both tools have, the plan picks a different goal than
Tamarin (a step that differs, or a goal solved in another order), naming the lemma and the step,
and where the comparison is not the committed `comparison.txt`.  When a change to the search
re-pins a plan here and the check fails: a step that differs is a change to the ranking, so fix
the ranking; a comparison that only has steps one tool takes and the other does not (they come
from the two constraint systems) is accepted by regenerating `comparison.txt` with
`compare-all.sh` and explaining the new alignment in the pull request.

**The result.**  On every path of the eight proofs, the goals the two tools both have are solved
in the same order: no step where the two pick different goals from the same goals, and no goal
solved in another order.  51 steps agree, and 3 more up to an instance.  The other steps are where
the constraint systems differ:
* **10 steps only the plan takes.**  None is a premise of a state step that one rule supplies
  (`Setup_R`, `!Psk`): the model's table of premise goals holds that rule's step with the state
  fact's, as Tamarin's precomputed source of the state fact does.
  3 are a lemma's `K(t) @ #j`, here the attacker's `K` action, which only `isend` has; Tamarin
  reads a lemma's `K` as the `KU` that is its next goal.  1 is LAK06's `Create`, an action only
  one rule has, which Tamarin's simplifier solves.  2 are the signature Alice received, in Bob's
  branch of `forward_secrecy`, in two of the cases of Tamarin's split of `X^~y` (below), which
  Tamarin closes without it.  4 are the attacker's knowledge of a nonce below `KU('g'^(~x*~y))` in
  `forward_secrecy` (below).
* **57 steps only Tamarin takes.**  2 are Tamarin's split of `X^~y` three ways (`splitEqs`, in
  `ni_agreement_resp` and in Bob's branch of `forward_secrecy`): its unification modulo
  Diffie–Hellman has three unifiers, and the search keeps the term and has no such split.  In
  each of Tamarin's three cases the plan's next goal is Tamarin's.  54 are below
  `KU('g'^(~x*~y))` in the two branches of `forward_secrecy`: there Tamarin's precomputed source of
  the shared key has 35 cases, 32 of them `Alice_recvAndSend`'s, and the model's table 9.
  Where no rule names a case of both, the comparison pairs the cases by position, and most of
  Tamarin's end in the attacker's knowledge of a nonce, where the plan's case closes without a goal
  or is missing.  In the case both build by exponentiation (`c_exp`, `ku_exp`) the next goal is
  Tamarin's, `KU(~x)`.  1 is in `injective_agreement_A`: a second `Commit` of the same nonce is
  closed at once (`chainUnique`: both steps descend from one `Fr`), where Tamarin splits
  `#i ≠ #ii` into two orderings.
* **Splits Tamarin's equation store makes.**  In `forward_secrecy`, the split of the shared key
  `'g'^(~x*~y)` into the case of an exponent `one`, which the degrees of the group close, and its
  normal form is printed in brackets, before `KU('g'^(~x*~y))`: Tamarin's rule `Bob_recvAndSend`
  has three variants of `X^~y`, and two of them drop once `X` is `'g'^~x`, so Tamarin has no such
  goal.  So are the identifications of the nonces of the exponent below it, which Tamarin makes
  as it unifies (the cases of its source of the shared key).
* **Cases.**  The model's source tables keep cases that close at once (the attacker generating a
  fresh name, another rule's output), which Tamarin's precomputed sources drop.

**Loop breakers.**  Tamarin 1.12.0 prints none for the three models, and `loopBreakers` computes
none (below); `Test/Search/Heuristics.lean` has a model with three, Tamarin's.

**A premise Tamarin has solved** (a section below): the chase of a premise that an edge or a
chain already ends at, or of a `KU` premise whose logging has its step, is no goal in Tamarin and
comes after every open one.  Under this ranking `dh.spthy`'s `exec` needs it (end of the
`dh.spthy` section).

**The `KU` goal that deconstruction before construction leaves open** (a section below): where
the ordering of a `KD` before a `KU` of one term puts a `coerce` at the `KU`, the chase of the
`coerce`'s premise is ranked as the `KU` goal Tamarin keeps open, currently deducible; and a sent
message is compared with a goal's term in normal form.  None of the eight plans changes.

**An equation Tamarin unifies as it inserts it** (the last section): the identification of the
nonces of an equation, and the other steps of its unification, come before every goal, as
Tamarin unifies an equation inside the step that inserts it.  None of the eight plans above has
such a step.  So do all the moves of the unification of a source case with its use, a split on
the variants of a side of the case's equation included, as Tamarin unifies a source case's
substitution as it applies the source; none of the eight plans changes.

**The `KU` of an application with variants** (the last section): the `KU` of an application of a
symbol with a table of variants, not known to be irreducible, whose split leaves more than one
case, is no open goal, as Tamarin's rule modulo AC names such an application by a message
variable until it splits the rule's variants; none of the eight plans changes.
-/

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Spec

namespace Tamalean.Test.Search.TamarinRanking

/-! ## Loop breakers -/

#guard TamarinRanking.loopBreakers Tamalean.Test.Spthy.MinimalExample.registry == []
#guard TamarinRanking.loopBreakers Tamalean.Examples.DH.Dh.registry == []
#guard TamarinRanking.loopBreakers Tamalean.Examples.Xor.LAK06.registry == []

/-! ## `minimal.spthy` -/

namespace Minimal
open Tamalean.Test.Spthy.MinimalExample

/--
info: certify: the plan in Tamarin's proof syntax:
[decomposeFormula]
[openExistsAction]
solve( K( ?2 ) @ #2 )
solve( Secret( ?0, ?1, ?2 ) @ #0 )
  case 1/2 B_2_send
    solve( St_R_1( ?0, ~?5, ?1, ?7, ?2 ) ▶0 #0 )
    solve( !KU( senc(<'1', ?2>, ~?7) ) @ #8 )
      case 1/3 Register_psk+fr+Init_A+I_1_send+irecv+coerce
        [substitute]
        [substitute]
        [substitute]
        [freshUnique]
        [nodeEq]
        [substitute]
        [substitute]
        [substituteSlot]
        [substituteSlot]
        solve( !KU( ~?15 ) @ #3 )
          case 1/3 Register_psk+fr+Reveal_psk+irecv+coerce
            by contradiction
          case 2/3 kd_snd+kd_sdec+Register_psk+fr+Init_A+I_1_send+irecv+coerce
            [substitute]
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [freshUnique]
            [freshUnique]
            [edgeUnique]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            solve( !KU( ~?7 ) @ #34 )
              case 1/3 Register_psk+fr+Reveal_psk+irecv+coerce
                [substitute]
                [freshUnique]
                [nodeEq]
                [substitute]
                by contradiction
              case 2/3 kd_snd+kd_sdec+Register_psk+fr+Init_A+I_1_send+irecv+coerce
                by contradiction
              case 3/3 gen_fresh+fr
                by contradiction
          case 3/3 gen_fresh+fr
            by contradiction
      case 2/3 Register_psk+fr+Init_B+R_1_receive+isend+B_2_send+irecv+coerce
        by contradiction
      case 3/3 ku_senc
        [kuImplicit]
        [kuUnique]
        [substituteSlot]
        solve( !KU( ~?7 ) @ #15 )
          case 1/3 Register_psk+fr+Reveal_psk+irecv+coerce
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            by contradiction
          case 2/3 kd_snd+kd_sdec+Register_psk+fr+Init_A+I_1_send+irecv+coerce
            by contradiction
          case 3/3 gen_fresh+fr
            by contradiction
  case 2/2 A_2_receive+isend
    solve( St_I_1( ?0, ~?5, ?1, ?7, ~?2 ) ▶0 #0 )
    solve( !KU( ~?2 ) @ #3 )
      case 1/3 Register_psk+fr+Reveal_psk+irecv+coerce
        by contradiction
      case 2/3 kd_snd+kd_sdec+Register_psk+fr+Init_A+I_1_send+irecv+coerce
        [substitute]
        [substitute]
        [freshUnique]
        [nodeEq]
        [substitute]
        [substitute]
        [substitute]
        [substitute]
        [freshUnique]
        [freshUnique]
        [substituteSlot]
        [substituteSlot]
        [substituteSlot]
        [substituteSlot]
        [substituteSlot]
        [substituteSlot]
        solve( !KU( ~?7 ) @ #28 )
          case 1/3 Register_psk+fr+Reveal_psk+irecv+coerce
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            by contradiction
          case 2/3 kd_snd+kd_sdec+Register_psk+fr+Init_A+I_1_send+irecv+coerce
            by contradiction
          case 3/3 gen_fresh+fr
            by contradiction
      case 3/3 gen_fresh+fr
        by contradiction
-/
#guard_msgs in
set_option tamalean.certifyTrace true in
example : Lemmas.nonce_secrecy := by
  certify ranked_by (.tamarinSmart registry)

/--
info: certify: the plan in Tamarin's proof syntax:
[decomposeFormula]
solve( Running( ?0, ?1, <?2, <?3, ?4>> ) @ #0 )
  case 1/2 I_1_send+fr
    by contradiction
  case 2/2 B_2_send
    [substitute]
    [substitute]
    solve( St_R_1( ?3, ~?7, ?2, ?9, ?4 ) ▶0 #0 )
    solve( !KU( senc(<'1', ?4>, ~?9) ) @ #6 )
      case 1/3 Register_psk+fr+Init_A+I_1_send+irecv+coerce
        by contradiction
      case 2/3 Register_psk+fr+Init_B+R_1_receive+isend+B_2_send+irecv+coerce
        by contradiction
      case 3/3 ku_senc
        [kuImplicit]
        solve( !KU( ~?9 ) @ #13 )
          case 1/3 Register_psk+fr+Reveal_psk+irecv+coerce
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            by contradiction
          case 2/3 kd_snd+kd_sdec+Register_psk+fr+Init_A+I_1_send+irecv+coerce
            by contradiction
          case 3/3 gen_fresh+fr
            by contradiction
-/
#guard_msgs in
set_option tamalean.certifyTrace true in
example : Lemmas.runningImpliesFreshLemma := by
  certify ranked_by (.tamarinSmart registry)

/--
info: certify: the plan in Tamarin's proof syntax:
[decomposeFormula]
solve( Commit( 'I', 'R', <?0, <?1, ?2>> ) @ #0 )
solve( St_I_1( ?0, ~?5, ?1, ?7, ~?2 ) ▶0 #0 )
solve( !KU( senc(<'2', h(~?2)>, ~?7) ) @ #5 )
  case 1/3 Register_psk+fr+Init_A+I_1_send+irecv+coerce
    by contradiction
  case 2/3 Register_psk+fr+Init_B+R_1_receive+isend+B_2_send+irecv+coerce
    [substitute]
    [substitute]
    [substitute]
    [freshUnique]
    [nodeEq]
    by contradiction
  case 3/3 ku_senc
    [kuImplicit]
    solve( !KU( ~?7 ) @ #16 )
      case 1/3 Register_psk+fr+Reveal_psk+irecv+coerce
        [substitute]
        [freshUnique]
        [nodeEq]
        [substitute]
        by contradiction
      case 2/3 kd_snd+kd_sdec+Register_psk+fr+Init_A+I_1_send+irecv+coerce
        by contradiction
      case 3/3 gen_fresh+fr
        by contradiction
-/
#guard_msgs in
set_option tamalean.certifyTrace true in
example : Lemmas.noninjective_agreement_A := by
  certify ranked_by (.tamarinSmart registry)

/--
info: certify: the plan in Tamarin's proof syntax:
[decomposeFormula]
solve( (φ)  ∥ (ψ) )
  case 1/2 
    solve( Commit( 'I', 'R', <?0, <?1, ?2>> ) @ #0 )
    solve( St_I_1( ?0, ~?5, ?1, ?7, ~?2 ) ▶0 #0 )
    solve( !KU( senc(<'2', h(~?2)>, ~?7) ) @ #5 )
      case 1/3 Register_psk+fr+Init_A+I_1_send+irecv+coerce
        by contradiction
      case 2/3 Register_psk+fr+Init_B+R_1_receive+isend+B_2_send+irecv+coerce
        [substitute]
        [substitute]
        [substitute]
        [freshUnique]
        [nodeEq]
        by contradiction
      case 3/3 ku_senc
        [kuImplicit]
        solve( !KU( ~?7 ) @ #16 )
          case 1/3 Register_psk+fr+Reveal_psk+irecv+coerce
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            by contradiction
          case 2/3 kd_snd+kd_sdec+Register_psk+fr+Init_A+I_1_send+irecv+coerce
            by contradiction
          case 3/3 gen_fresh+fr
            by contradiction
  case 2/2 
    [openExistsFormula]
    [chainUnique]
    by contradiction
-/
#guard_msgs in
set_option tamalean.certifyTrace true in
example : Lemmas.injective_agreement_A := by
  certify ranked_by (.tamarinSmart registry)

end Minimal

/-! ## `dh.spthy` -/

namespace DH
open Tamalean.Examples.DH Tamalean.Test.Frontend

/--
info: certify: the plan in Tamarin's proof syntax:
[decomposeFormula]
[decomposeFormula]
solve( Commit( 'I', 'R', <?0, <?1, ?2>> ) @ #0 )
[substitute]
solve( St_Alice_1( ?3, ?0, ?1, ?6, ?7, ?8 ) ▶0 #0 )
solve( !KU( sign(format('0', $?1, $?0, exp('g', ~?8), ?9), ~?7) ) @ #5 )
  case 1/3 Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
    by contradiction
  case 2/3 Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
    by contradiction
  case 3/3 ku_sign
    solve( !KU( ~?7 ) @ #20 )
      case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
        [substitute]
        [freshUnique]
        [nodeEq]
        by contradiction
      case 2/2 gen_fresh+fr
        by contradiction
-/
#guard_msgs in
set_option tamalean.certifyTrace true in
example : ModuloTheory.Holds Dh.registry DHModel.niAgreementInitFormula := by
  certify ranked_by (.tamarinSmart Dh.registry)

/--
info: certify: the plan in Tamarin's proof syntax:
[decomposeFormula]
[decomposeFormula]
solve( Commit( 'R', 'I', <?0, <?1, ?2>> ) @ #0 )
[substitute]
solve( St_Bob_1( ?3, ?1, ?0, ?6, ?7, ?8, ?9 ) ▶0 #0 )
solve( !KU( sign(format('1', $?0, $?1, exp('g', ~?8), ?9), ~?7) ) @ #5 )
  case 1/3 Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
    by contradiction
  case 2/3 Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
    by contradiction
  case 3/3 ku_sign
    solve( !KU( ~?7 ) @ #23 )
      case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
        [substitute]
        [freshUnique]
        [nodeEq]
        by contradiction
      case 2/2 gen_fresh+fr
        by contradiction
-/
#guard_msgs in
set_option tamalean.certifyTrace true in
example : ModuloTheory.Holds Dh.registry DHModel.niAgreementRespFormula := by
  certify ranked_by (.tamarinSmart Dh.registry)

/-! `forward_secrecy`, which Tamarin proves in 117 steps: under the smart ranking, the default, the
plan has 140 nodes (`Examples/DH/Lemmas.lean`), against 207 in the search's own order. -/

/--
info: certify: the plan in Tamarin's proof syntax:
[decomposeFormula]
[decomposeFormula]
[openExistsAction]
solve( K( ?2 ) @ #2 )
solve( Secret( ?0, ?1, ?2 ) @ #0 )
  case 1/2 Alice_recvAndSend+isend
    [substitute]
    solve( St_Alice_1( ?3, ?0, ?1, ?6, ?7, ?8 ) ▶0 #0 )
    solve( !KU( sign(format('0', $?1, $?0, exp('g', ~?8), ?9), ~?7) ) @ #7 )
      case 1/3 Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
        by contradiction
      case 2/3 Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
        [substitute]
        [substitute]
        [substitute]
        [substitute]
        [substitute]
        [substitute]
        [freshUnique]
        [substituteSlot]
        [substituteSlot]
        [variants]
        [variants]
        [substitute]
        solve( !KU( exp('g', mult(~?8, ~?20)) ) @ #3 )
          case 1/9 Register_key+fr+Alice_init+Alice_send+irecv+coerce
            by contradiction
          case 2/9 d_exp_0+Register_key+fr+Alice_init+Alice_send+irecv+coerce
            [substitute]
            [substitute]
            [solveFor]
            [substitute]
            [splitEq]
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [freshUnique]
            [freshUnique]
            [freshUnique]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [kdBeforeKu]
            solve( !KU( ~?20 ) @ #50 )
              case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                by contradiction
              case 2/2 gen_fresh+fr
                by contradiction
          case 3/9 Register_key+fr+Bob_init+Bob_recvAndSend+isend+kd_ex4+kd_extract+Alice_init+Alice_send+Alice_recvAndSend+irecv+coerce
            by contradiction
          case 4/9 d_exp_0+Register_key+fr+Bob_init+Bob_recvAndSend+isend+kd_ex4+kd_extract+Alice_init+Alice_send+Alice_recvAndSend+irecv+coerce
            [substitute]
            [substitute]
            [substitute]
            [solveFor]
            [substitute]
            [splitEq]
            [splitEq]
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [freshUnique]
            [freshUnique]
            [freshUnique]
            [edgeUnique]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [splitAtoms]
            [substitute]
            [freshUnique]
            [consumerCollide]
            [nodeEq]
            [substitute]
            [substitute]
            [substitute]
            [freshUnique]
            [freshUnique]
            [freshUnique]
            [edgeUnique]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [kuUnique]
            [substituteSlot]
            [kuUnique]
            [substituteSlot]
            solve( !KU( ~?8 ) @ #70 )
              case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                by contradiction
              case 2/2 gen_fresh+fr
                by contradiction
          case 5/9 kd_ex5+kd_extract+Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
            by contradiction
          case 6/9 d_exp_0+kd_ex5+kd_extract+Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
            [substitute]
            [substitute]
            [solveFor]
            by contradiction
          case 7/9 kd_ex5+kd_extract+Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
            by contradiction
          case 8/9 d_exp_0+kd_ex5+kd_extract+Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
            [substitute]
            [substitute]
            [solveFor]
            [substitute]
            [splitEq]
            [splitEq]
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [freshUnique]
            [freshUnique]
            [freshUnique]
            [edgeUnique]
            [edgeUnique]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [kuUnique]
            [substituteSlot]
            solve( !KU( ~?8 ) @ #55 )
              case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                by contradiction
              case 2/2 gen_fresh+fr
                by contradiction
          case 9/9 ku_exp
            [substitute]
            [substitute]
            [kuImplicit]
            solve( !KU( ~?20 ) @ #40 )
              case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                by contradiction
              case 2/2 gen_fresh+fr
                by contradiction
      case 3/3 ku_sign
        solve( !KU( ~?7 ) @ #22 )
          case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
            [substitute]
            [freshUnique]
            [nodeEq]
            by contradiction
          case 2/2 gen_fresh+fr
            by contradiction
  case 2/2 Bob_recv+isend
    [substitute]
    solve( St_Bob_1( ?3, ?1, ?0, ?6, ?7, ?8, ?9 ) ▶0 #0 )
    solve( !KU( sign(format('1', $?0, $?1, exp('g', ~?8), ?9), ~?7) ) @ #7 )
      case 1/3 Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
        [substitute]
        [substitute]
        [substitute]
        [substitute]
        [substitute]
        [substitute]
        [freshUnique]
        [substituteSlot]
        [substituteSlot]
        [variants]
        [variants]
        [substitute]
        solve( !KU( sign(format('0', $?1, $?0, exp('g', ~?20), exp('g', ~?8)), ~?19) ) @ #28 )
          case 1/3 Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
            by contradiction
          case 2/3 Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [substitute]
            [freshUnique]
            [substituteSlot]
            [substituteSlot]
            [kuUnique]
            [substituteSlot]
            [splitAtoms]
            [substitute]
            [freshUnique]
            [nodeEq]
            [substitute]
            [substitute]
            [substitute]
            [freshUnique]
            [freshUnique]
            [freshUnique]
            [edgeUnique]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            [substituteSlot]
            solve( !KU( exp('g', mult(~?8, ~?20)) ) @ #3 )
              case 1/9 Register_key+fr+Alice_init+Alice_send+irecv+coerce
                by contradiction
              case 2/9 d_exp_0+Register_key+fr+Alice_init+Alice_send+irecv+coerce
                [substitute]
                [substitute]
                [solveFor]
                [substitute]
                [splitEq]
                [splitEq]
                [substitute]
                [freshUnique]
                [nodeEq]
                [substitute]
                [substitute]
                [substitute]
                [substitute]
                [substitute]
                [freshUnique]
                [freshUnique]
                [freshUnique]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [kdBeforeKu]
                solve( !KU( ~?8 ) @ #71 )
                  case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                    by contradiction
                  case 2/2 gen_fresh+fr
                    by contradiction
              case 3/9 Register_key+fr+Bob_init+Bob_recvAndSend+isend+kd_ex4+kd_extract+Alice_init+Alice_send+Alice_recvAndSend+irecv+coerce
                by contradiction
              case 4/9 d_exp_0+Register_key+fr+Bob_init+Bob_recvAndSend+isend+kd_ex4+kd_extract+Alice_init+Alice_send+Alice_recvAndSend+irecv+coerce
                [substitute]
                [substitute]
                [substitute]
                [solveFor]
                [substitute]
                [splitEq]
                [substitute]
                [freshUnique]
                [nodeEq]
                [substitute]
                [substitute]
                [substitute]
                [substitute]
                [substitute]
                [freshUnique]
                [freshUnique]
                [freshUnique]
                [edgeUnique]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [splitAtoms]
                [substitute]
                [freshUnique]
                [consumerCollide]
                [nodeEq]
                [substitute]
                [substitute]
                [substitute]
                [freshUnique]
                [freshUnique]
                [freshUnique]
                [edgeUnique]
                [edgeUnique]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [kuUnique]
                [substituteSlot]
                [kuUnique]
                [substituteSlot]
                solve( !KU( ~?20 ) @ #91 )
                  case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                    by contradiction
                  case 2/2 gen_fresh+fr
                    by contradiction
              case 5/9 kd_ex5+kd_extract+Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
                by contradiction
              case 6/9 d_exp_0+kd_ex5+kd_extract+Register_key+fr+Alice_init+Alice_send+Alice_recvAndSend+isend+irecv+coerce
                [substitute]
                [substitute]
                [solveFor]
                by contradiction
              case 7/9 kd_ex5+kd_extract+Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
                by contradiction
              case 8/9 d_exp_0+kd_ex5+kd_extract+Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
                [substitute]
                [substitute]
                [solveFor]
                [substitute]
                [splitEq]
                [substitute]
                [freshUnique]
                [nodeEq]
                [substitute]
                [substitute]
                [substitute]
                [substitute]
                [substitute]
                [substitute]
                [freshUnique]
                [freshUnique]
                [freshUnique]
                [edgeUnique]
                [edgeUnique]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [substituteSlot]
                [kuUnique]
                [substituteSlot]
                solve( !KU( ~?20 ) @ #76 )
                  case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                    by contradiction
                  case 2/2 gen_fresh+fr
                    by contradiction
              case 9/9 ku_exp
                [substitute]
                [substitute]
                [kuImplicit]
                solve( !KU( ~?20 ) @ #61 )
                  case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                    by contradiction
                  case 2/2 gen_fresh+fr
                    by contradiction
          case 3/3 ku_sign
            solve( !KU( ~?19 ) @ #43 )
              case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
                [substitute]
                [freshUnique]
                [nodeEq]
                by contradiction
              case 2/2 gen_fresh+fr
                by contradiction
      case 2/3 Register_key+fr+Bob_init+Bob_recvAndSend+isend+irecv+coerce
        by contradiction
      case 3/3 ku_sign
        solve( !KU( ~?7 ) @ #25 )
          case 1/2 Register_key+fr+Corrupt_Ltk+irecv+coerce
            [substitute]
            [freshUnique]
            [nodeEq]
            by contradiction
          case 2/2 gen_fresh+fr
            by contradiction
-/
#guard_msgs in
set_option tamalean.certifyTrace true in
example : ModuloTheory.Holds Dh.registry DHModel.forwardSecrecyFormula := by
  certify ranked_by (.tamarinSmart Dh.registry)

/-! `exec`, the exists-trace lemma, at the fuel `Examples/DH/Lemmas.lean` gives it: `certify` builds the
honest run's trace, 23 steps, as it does in the search's own order.  This needs the chase of a
premise Tamarin has solved to come after the open goals (the last section).  Ranked as an open
goal, the `KD` premise of the attacker's `coerce` of a share `'g'^x`, whose chain had ended, was
chased again before the equation of its edge was split, and the search gave no verdict. -/
example : Dh.Lemmas.exec := by
  certify 52 ranked_by (.tamarinSmart Dh.registry)

end DH

/-! ## LAK06 -/

namespace LAK06
open Tamalean.Examples.Xor

/--
info: certify: the plan in Tamarin's proof syntax:
[openExistsAction]
solve( Create( ?0 ) @ #0 )
solve( K( ~?0 ) @ #2 )
solve( !KU( ~?0 ) @ #4 )
  case 1/3 setup+fr+initiatereader+irecv+coerce
    by contradiction
  case 2/3 kd_fst+setup+fr+tag1+isend+irecv+coerce
    by contradiction
  case 3/3 gen_fresh+fr
    by contradiction
-/
#guard_msgs in
set_option tamalean.certifyTrace true in
example : Properties.helpingSecrecy := by
  unfold Properties.helpingSecrecy
  certify ranked_by (.tamarinSmart LAK06.registry)

end LAK06

/-! ## A premise Tamarin has solved

Tamarin solves a premise goal by inserting the edge into it, or the chain of a `KD` premise, and
turns a `KU` premise into the `KU` action just before its step, which a step at that slot solves.
The chase of such a premise is no goal in Tamarin, and the ranking puts it after every open goal
(`TamarinRanking.premiseSolved`).  On small contexts of `minimal.spthy`'s attacker: a `coerce`
step at `#3`, whose premise is `KD(?0)`, and an `isend` step at `#0`, whose premise `KU(?0)` is
logged at `#1`. -/

namespace Solved
open Tamalean.Test.Spthy.MinimalExample

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `premiseSolved` at `ctx`, with no definitions. -/
private def solved (ctx : Ctx S) (r : Reduction S) : Bool :=
  let rc := Search.readCtx ctx
  TamarinRanking.premiseSolved ctx rc (slotClasses rc) id r

private def coerceAt3 : Ctx S := [.node ⟨3⟩ ⟨AttackerRules.coerce S, [mv 0]⟩]

-- no edge and no chain ends at the premise: an open goal
#guard !solved coerceAt3 (.solvePremise ⟨3⟩ 0)
-- an edge ends at it, at its step or at a step of the same class
#guard solved (.edge ⟨2⟩ 0 ⟨3⟩ 0 :: coerceAt3) (.solvePremise ⟨3⟩ 0)
#guard solved (.edge ⟨2⟩ 0 ⟨4⟩ 0 :: Constraint.eqIdx ⟨3⟩ ⟨4⟩ :: coerceAt3) (.solvePremise ⟨3⟩ 0)
#guard !solved (.edge ⟨2⟩ 0 ⟨4⟩ 0 :: coerceAt3) (.solvePremise ⟨3⟩ 0)
-- a chain ends at it
#guard solved (.chain ⟨1⟩ 0 ⟨3⟩ 0 :: coerceAt3) (.solvePremise ⟨3⟩ 0)

private def isendAt0 : Ctx S :=
  [.observed (.KU (mv 0)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩, .node ⟨0⟩ ⟨AttackerRules.isend S, [mv 0]⟩]

-- the `KU` premise's logging at `#1` has no step: an open goal (Tamarin's `KU` goal at `#1`)
#guard !solved isendAt0 (.solvePremise ⟨0⟩ 0)
-- a step at `#1` solves it
#guard solved (.node ⟨1⟩ ⟨AttackerRules.coerce S, [mv 0]⟩ :: isendAt0) (.solvePremise ⟨0⟩ 0)

/-- Tamarin's ranking's key of the chase of `coerce`'s premise at `ctx`. -/
private def chaseKey (ctx : Ctx S) : List Int :=
  let D : Checker.CriteriaData S := { heuristic := Heuristic.tamarinSmart registry }
  let c := Search.candidateOf registry D {} ctx (Supply.ofCtx ctx) (.solvePremise ⟨3⟩ 0)
    (Thunk.pure 1) 0
  match D.heuristic.keys with
  | some keys => (keys { «lemma» := "", depth := 0, ctx } [c]).headD []
  | none => []

-- the chase of an open `KD` premise has the class of a `KD` premise (`6`); once an edge ends at
-- the premise it is no open goal (the first component)
#guard chaseKey coerceAt3 == [0, 0, 0, -6, 0, 0]
#guard chaseKey (.edge ⟨2⟩ 0 ⟨3⟩ 0 :: coerceAt3) == [-1, 0, 0, -6, 0, 0]

end Solved

/-! ## The `KU` goal that deconstruction before construction leaves open

Tamarin's simplifier orders a step concluding `KD(m)` before the step with the action `KU(m)`,
and adds nothing else (`exploitUniqueMsgOrder`): the `KU` stays an open goal, which the step
before it deduces, and the ranking puts it after every useful goal.  Here the ordering also puts
a `coerce` at the `KU`'s slot, whose premise `KD(m)` is left, and the ranking reads the chase of
that premise as the `KU` goal (`TamarinRanking.coerceGoal?`).  On contexts of `minimal.spthy`'s
attacker: an `isend` at `#0` whose premise `KU(senc(?0, ?1))` is logged at `#1`, the `coerce` of
`senc(?0, ?1)` at `#1`, and an `irecv` at `#2` that concludes `KD(m)`; next to them `KU(h(?5))`
logged at `#6`, with `?5` a fresh value, an open goal of class `13`. -/

namespace Deducible
open Tamalean.Test.Spthy.MinimalExample

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def c : S.GTermPattern := .func Fun.senc [mv 0, mv 1]
private def hashed : S.GTermPattern := .func Fun.h [mv 5]

/-- The `isend` at `#0` whose premise `KU(c)` is logged at `#1`, after `KU(h(?5))` logged at
`#6`. -/
private def sending : Ctx S :=
  [.observed (.KU c) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩, .node ⟨0⟩ ⟨AttackerRules.isend S, [c]⟩,
    .observed (.KU hashed) ⟨6⟩, .termCondition (.isFresh (mv 5))]

/-- The `irecv` at `#2` concluding `KD(m)`, the ordering `order` between `#1` and `#2`, and the
`coerce` of `c` at `#1`, which deconstruction before construction adds. -/
private def coerced (m : S.GTermPattern) (order : Ctx S) : Ctx S :=
  .node ⟨1⟩ ⟨AttackerRules.coerce S, [c]⟩ :: order ++
    .node ⟨2⟩ ⟨AttackerRules.irecv S, [m]⟩ :: sending

/-- Tamarin's ranking's keys at `ctx` of the origin of `KU(h(?5))` and of the chase of the
`coerce`'s premise, with implicit pairing's `pair` transparent. -/
private def keys (ctx : Ctx S) : List (List Int) :=
  let D : Checker.CriteriaData S := { heuristic := Heuristic.tamarinSmart registry }
  let cs := [Reduction.solveAction ⟨6⟩ (.KU hashed), .solvePremise ⟨1⟩ 0].zipIdx.map fun (r, i) =>
    Search.candidateOf registry D {} ctx (Supply.ofCtx ctx) r (Thunk.pure 1) i
  match D.heuristic.keys with
  | some ks => ks { «lemma» := "", depth := 0, ctx, transparent := [Fun.pair] } cs
  | none => []

-- the `irecv` comes before the `coerce`: the chase is the `KU(c)` goal, open (the first
-- component), currently deducible (usefulness `2`), of class `13`, with the age of the logging at
-- `#1` (`4`), and it comes after `KU(h(?5))`, useful, of class `13`
#guard keys (coerced c [Constraint.ltIdx ⟨2⟩ ⟨1⟩]) ==
  [[0, 0, 0, -13, -1, 0], [0, -2, 0, -13, -4, 0]]
#guard match keys (coerced c [Constraint.ltIdx ⟨2⟩ ⟨1⟩]) with
  | [ku, chase] => keyGE ku chase && !keyGE chase ku
  | _ => false
-- so where `c` is a top-level part of what the `irecv` concludes, and where the two steps are not
-- ordered: Tamarin's `extractible` asks for a step that is not after the goal
#guard keys (coerced (.func Fun.pair [c, .const "x"]) [Constraint.ltIdx ⟨2⟩ ⟨1⟩]) ==
  [[0, 0, 0, -13, -1, 0], [0, -2, 0, -13, -4, 0]]
#guard keys (coerced c []) == [[0, 0, 0, -13, -1, 0], [0, -2, 0, -13, -4, 0]]
-- where the `irecv` comes after the `coerce`, or is the last step, no step before the `coerce`
-- deduces `c`: the chase keeps the key of a `KD` premise (class `6`, the age of the `coerce`), and
-- comes before `KU(h(?5))`
#guard keys (coerced c [Constraint.ltIdx ⟨1⟩ ⟨2⟩]) == [[0, 0, 0, -13, -1, 0], [0, 0, 0, -6, -7, 0]]
#guard keys (coerced c [.last ⟨2⟩]) == [[0, 0, 0, -13, -1, 0], [0, 0, 0, -6, -7, 0]]

end Deducible

/-! ## An equation Tamarin unifies as it inserts it

Tamarin unifies an equation where it inserts it, with a case for each unifier, before it ranks
any goal (`solveTermEqs SplitNow`): the two facts of an edge, a chain's end, a precomputed
source's case, an action with an action of its node, a formula's equation.  The moves of that
unification come first, with the moves Tamarin's simplifier makes
(`TamarinRanking.unifiesOnInsertion`); a split on the variants of a symbol is Tamarin's split of
a rule's variants, a goal it ranks by its size.  On a context of a model over Diffie–Hellman: the
nonces `~?0` and `~?1` with `'g'^~?0 = 'g'^~?1`, and a disjunction added after the equation. -/

namespace Unify

tamarin_theory EdgeKeys
builtins: diffie-hellman
rule Init:
  [ Fr(~x), In(Y) ] --[ Key(Y^~x) ]-> [ Out('g'^~x) ]
end

open EdgeKeys

private abbrev S := protocolSig
private def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
private def gExp (a : S.GTermPattern) : S.GTermPattern := .func Fun.exp [.const "g", a]

/-- `#0 < #1 ∨ #1 < #0`. -/
private def either : NNFFormula S := .or (.atom true (.tLt ⟨0⟩ ⟨1⟩)) (.atom true (.tLt ⟨1⟩ ⟨0⟩))

/-- The nonces `~?0` and `~?1` with `'g'^~?0 = 'g'^~?1`, and the disjunction `either`, newer. -/
private def keys : Ctx S :=
  [.formula either, Constraint.eqTerm (gExp (mv 0)) (gExp (mv 1)),
    .termCondition (.isFresh (mv 0)), .termCondition (.isFresh (mv 1))]

/-- The criteria's data with Tamarin's ranking. -/
private def smart : CriteriaData S := { heuristic := Heuristic.tamarinSmart registry }

/-- The tags of the moves the search offers at `keys`, in Tamarin's ranking's order. -/
private def ordered : List String :=
  (Search.pickedMoves registry smart keys {}).map (Search.reductionTag ·.1)

/-- Tamarin's ranking's key of the move `r` at `keys`. -/
private def key (r : Reduction S) : List Int :=
  let c := Search.candidateOf registry smart {} keys (Supply.ofCtx keys) r (Thunk.pure 1) 0
  match smart.heuristic.keys with
  | some keys' => (keys' { «lemma» := "", depth := 0, ctx := keys } [c]).headD []
  | none => []

-- the search offers the identification of the two nonces (one case, `~?0 = ~?1`), the split of
-- the disjunction, and the variants of either side; the identification comes first
#guard (Search.acceptedMoves registry smart keys {}).map
    (fun m => (Search.reductionTag m.1, m.2.length)) ==
  [("splitAtoms", 1), ("decomposeFormula", 2), ("variants", 1), ("variants", 1)]
#guard ordered == ["splitAtoms", "decomposeFormula", "variants", "variants"]
-- the identification has class `0`, with the moves Tamarin's simplifier makes, before the
-- disjunction (`2`); the variants keep the class of a split of at most three cases (`9`), which
-- the identification had too before it was ranked as a step of the unification
#guard key (.splitAtoms (gExp (mv 0)) (gExp (mv 1))) == [0, 0, 0, 0, -2, 0]
#guard key (.decomposeFormula either) == [0, 0, 0, -2, -3, 0]
#guard key (.variants (gExp (mv 0)) (gExp (mv 1))) == [0, 0, 0, -9, -2, 0]

/-! **A model's oracle** (`tamarinSmart … (oracle := some o)`, Tamarin's `O`): the open goals the
oracle ranks come first, by its priority, after the moves that are no goal in Tamarin; the others
follow in the smart order.  On `keys`, an oracle that ranks the variants of an application puts
them before the disjunction, and the identification of the nonces, which Tamarin's unification
makes before it ranks any goal, stays first.  An oracle that ranks nothing, or every goal alike,
leaves the smart order. -/

/-- The tags of the moves at `keys`, in the order of Tamarin's ranking with the oracle `o`. -/
private def orderedBy (o : TamarinRanking.GoalOracle S) : List String :=
  (Search.pickedMoves registry { heuristic := Heuristic.tamarinSmart registry (oracle := some o) }
    keys {}).map (Search.reductionTag ·.1)

#guard orderedBy (fun _ g => match g.candidate.move with
    | .variants .. => some 0
    | _ => none) == ["splitAtoms", "variants", "variants", "decomposeFormula"]
#guard orderedBy (fun _ _ => none) == ordered
-- the oracle never puts a goal before a move that is no goal in Tamarin
#guard orderedBy (fun _ _ => some 7) == ordered

/-! A source case's equations, all the moves of their unification.  A graph source of
`KU(exp(?0, ?1))` whose one case is `exp('g', ?2) = exp(?0, ?1)`, the shape of a table entry's
case (the term of a step of the case equated with the goal's), used where the attacker knows
`'g'^?0`: the case adds `exp('g', ?1) = exp('g', ?0)`.  Tamarin unifies a source case with its
use as it applies the source (`solveSubstEqs SplitNow`), and its terms are normal forms, so the
split on the variants of either side, which says that the side is a normal form, belongs to that
unification: class `0`.  The same split on the `KU`'s own term keeps the class of a small split,
and so does a split on the case's equation where the path has no record of the case. -/

/-- A graph source of `KU(exp(?0, ?1))` whose one case is `exp('g', ?2) = exp(?0, ?1)`. -/
private def expSource : GraphSource S where
  goal := [.observed (.KU (.func Fun.exp [mv 0, mv 1])) ⟨0⟩]
  cases := fun _ _ => some [[Constraint.eqTerm (gExp (mv 2)) (.func Fun.exp [mv 0, mv 1])]]

/-- The attacker's knowledge of `'g'^?0` at `#0`. -/
private def knows : Ctx S := [.observed (.KU (gExp (mv 0))) ⟨0⟩]

/-- The criteria's data with the source and the heuristic `h`. -/
private def sourced (h : Heuristic S) : CriteriaData S :=
  { heuristic := h, graphSources := [expSource] }

/-- The origin of `KU('g'^?0)` at `#0`, which the source solves. -/
private def origin : Reduction S := .solveAction ⟨0⟩ (.KU (gExp (mv 0)))

/-- The source's one case at `knows`, with its supply. -/
private def theCase : Supply × Ctx S :=
  match Search.sourceCases? registry (sourced (.tamarinSmart registry)) (Supply.ofCtx knows) knows
      origin with
  | some [c] => c
  | _ => (Supply.ofCtx knows, [])

/-- The source's one case at `knows`. -/
private def caseCtx : Ctx S := theCase.2

/-- The path's bookkeeping at the case after the origin, under the heuristic `h`: the move's
(`Memo.update`), with the case's equations (`Memo.atCase`). -/
private def memoAtCase (h : Heuristic S) : Search.Memo S :=
  Search.Memo.atCase registry (sourced h) (Supply.ofCtx knows) knows
    (Search.Memo.update registry (sourced h) knows {} origin) origin theCase

/-- The path's bookkeeping at the case after the origin, under Tamarin's ranking. -/
private def caseMemo : Search.Memo S := memoAtCase (.tamarinSmart registry)

/-- Tamarin's ranking's key of the move `r` at `caseCtx`, on the path whose bookkeeping is
`memo`. -/
private def caseKey (memo : Search.Memo S) (r : Reduction S) : List Int :=
  let D := sourced (.tamarinSmart registry)
  let c := Search.candidateOf registry D memo caseCtx (Supply.ofCtx caseCtx) r
    (Thunk.pure 1) 0
  match D.heuristic.keys with
  | some keys' => (keys' { «lemma» := "", depth := 0, ctx := caseCtx } [c]).headD []
  | none => []

-- the case adds `exp('g', ?3) = exp('g', ?0)`, its local `?2` renamed above the context's names;
-- the case's path records it under Tamarin's ranking, and not under the search's own order; the
-- move records no case's equations, each case records its own
#guard caseCtx == Constraint.eqTerm (gExp (mv 3)) (gExp (mv 0)) :: knows
#guard caseMemo.caseEqs == [Constraint.eqTerm (gExp (mv 3)) (gExp (mv 0))]
#guard (memoAtCase .searchOrder).caseEqs == []
#guard
  (Search.Memo.update registry (sourced (.tamarinSmart registry)) knows {} origin).caseEqs == []
-- the splits on the variants of either side of the case's equation have class `0`; that on the
-- `KU`'s own term, where it stands, keeps the class of a small split (`9`), as they would with no
-- record of the case
#guard caseKey caseMemo (.variants (gExp (mv 3)) (gExp (mv 0))) == [0, 0, 0, 0, -1, 0]
#guard caseKey caseMemo (.variants (gExp (mv 0)) (gExp (mv 3))) == [0, 0, 0, 0, -1, 0]
#guard caseKey caseMemo (.variants (gExp (mv 0)) (gExp (mv 0))) == [0, 0, 0, -9, -2, 0]
#guard caseKey {} (.variants (gExp (mv 3)) (gExp (mv 0))) == [0, 0, 0, -9, -1, 0]
-- the equations a move on the case's equation adds are the case's too: the split on the variants
-- of `'g'^?3` adds `?3 = 1` and `'g' = 'g'^?0` in its case for the neutral exponent, and that
-- case's path records them
#guard
  let D := sourced (.tamarinSmart registry)
  let r : Reduction S := .variants (gExp (mv 3)) (gExp (mv 0))
  let next := Supply.ofCtx caseCtx
  let neutral := Constraint.eqTerm (.const "g") (gExp (mv 0))
  match ((Search.prunedCasesR registry D next caseCtx r).getD []).find? (·.2.contains neutral) with
  | some c =>
      let memo := Search.Memo.atCase registry D next caseCtx
        (Search.Memo.update registry D caseCtx caseMemo r) r c
      memo.caseEqs.length == 3 && memo.caseEqs.contains neutral
  | none => false
-- and that case's alone: the path of another case of the split does not record them
#guard
  let D := sourced (.tamarinSmart registry)
  let r : Reduction S := .variants (gExp (mv 3)) (gExp (mv 0))
  let next := Supply.ofCtx caseCtx
  let neutral := Constraint.eqTerm (.const "g") (gExp (mv 0))
  match ((Search.prunedCasesR registry D next caseCtx r).getD []).find? (!·.2.contains neutral) with
  | some c =>
      let memo := Search.Memo.atCase registry D next caseCtx
        (Search.Memo.update registry D caseCtx caseMemo r) r c
      !memo.caseEqs.contains neutral
  | none => false

/-- The moves at `ctx` (`caseCtx` unless given), on the path whose bookkeeping is `memo`, in the
order of Tamarin's ranking with an oracle that ranks the attacker's knowledge and nothing else:
each move's tag, and, for a split on variants, whether it splits a term where it stands. -/
private def oracleOrder (memo : Search.Memo S) (ctx : Ctx S := caseCtx) : List (String × Bool) :=
  let o : TamarinRanking.GoalOracle S := fun _ g => match g.candidate.move with
    | .solveAction .. => some 5
    | _ => none
  let D : CriteriaData S :=
    { heuristic := Heuristic.tamarinSmart registry (oracle := some o), graphSources := [expSource] }
  (Search.pickedMoves registry D ctx memo).map fun m => (Search.reductionTag m.1, match m.1 with
    | .variants l r => l == r
    | _ => false)

-- `KU('g'^?0)`, with `?0` any message, is no open goal (the `KU` of an application with variants,
-- last section): Tamarin hands its oracle open goals only, so it comes after every move
#guard oracleOrder caseMemo ==
  [("variants", false), ("variants", false), ("variants", true), ("solveAction", false)]
#guard oracleOrder {} ==
  [("variants", false), ("variants", false), ("variants", true), ("solveAction", false)]
-- where the context says `'g'^?0` is irreducible, its `KU` is open: with a model's oracle, the
-- move of the case's unification is no goal in Tamarin, and stays before the goal the oracle
-- ranks; with no record of the case it is a split, which comes after it
#guard oracleOrder caseMemo (.irreducible (gExp (mv 0)) :: caseCtx) ==
  [("variants", false), ("solveAction", false)]
#guard oracleOrder {} (.irreducible (gExp (mv 0)) :: caseCtx) ==
  [("solveAction", false), ("variants", false)]

end Unify

/-! ## A sent message, in normal form

Tamarin's terms are normal forms, so its `extractible` compares a goal's term with a sent message
in normal form; the ranking does too (`resolveNorm`).  On `Unify.EdgeKeys`, over Diffie–Hellman:
an `irecv` at `#2` that concludes `KD(('g'^~?0)^~?1)`, and `KU('g'^(~?0·~?1))` logged at `#1`,
two terms with one normal form. -/

namespace NormalSent

open Unify.EdgeKeys

private abbrev S := protocolSig
private def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
private def expP (a b : S.GTermPattern) : S.GTermPattern := .func Fun.exp [a, b]
private def nested : S.GTermPattern := expP (expP (.const "g") (mv 0)) (mv 1)
private def flat : S.GTermPattern := expP (.const "g") (.func Fun.mult [mv 0, mv 1])

#guard nested != flat && normNodeTerm registry.theory nested == normNodeTerm registry.theory flat

/-- The `irecv` at `#2` concluding `KD(nested)`, the ordering `order` between `#1` and `#2`, and
`KU(flat)` logged at `#1`. -/
private def received (order : Ctx S) : Ctx S :=
  .observed (.KU flat) ⟨1⟩ :: order ++
    [.node ⟨2⟩ ⟨AttackerRules.irecv S, [nested]⟩, .termCondition (.isFresh (mv 0)),
      .termCondition (.isFresh (mv 1))]

/-- The usefulness component of Tamarin's ranking's key of the origin of `KU(flat)` at `ctx`. -/
private def usefulness (ctx : Ctx S) : Option Int :=
  let D : CriteriaData S := { heuristic := Heuristic.tamarinSmart registry }
  let c := Search.candidateOf registry D {} ctx (Supply.ofCtx ctx)
    (.solveAction ⟨1⟩ (.KU flat)) (Thunk.pure 1) 0
  match D.heuristic.keys with
  | some keys => ((keys { «lemma» := "", depth := 0, ctx } [c]).headD [])[1]?
  | none => none

-- the step before the `KU` sends its term in normal form: currently deducible (`2`); after it, the
-- `KU` of a term with fresh values is useful (`0`)
#guard usefulness (received [Constraint.ltIdx ⟨2⟩ ⟨1⟩]) == some (-2)
#guard usefulness (received [Constraint.ltIdx ⟨1⟩ ⟨2⟩]) == some 0

end NormalSent

/-! ## The `KU` of an application with variants

Tamarin turns a protocol rule into its variants by naming each application of a symbol that may
reduce with a message variable, and keeps the variable where the variants differ
(`variantsProtoRule`); the split of the rule's variants is a goal of its own.  The `KU` of a
message variable at a slot without a step is no open goal, so Tamarin solves the `KU` of such an
application only after a split has given it a term.  The ranking puts the `KU` of an application
of a symbol with a table of variants, which no irreducible application of the context denotes and
whose split leaves more than one case, after every open goal (`TamarinRanking.variantVar`).  On
`Unify.EdgeKeys`, over Diffie–Hellman: `?0^?1`, with `?1` a fresh value and `?0` any message; and
on a model with `signing`, the head of its ground equation. -/

namespace Variants

open Unify.EdgeKeys

private abbrev S := protocolSig
private def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
private def expP (a b : S.GTermPattern) : S.GTermPattern := .func Fun.exp [a, b]

/-- The attacker's knowledge of `?0^?1` at `#0`, with `?1` a fresh value. -/
private def knowsExp : Ctx S :=
  [.observed (.KU (expP (mv 0) (mv 1))) ⟨0⟩, .termCondition (.isFresh (mv 1))]

/-- `variantVar` at `ctx`, which has no definitions. -/
private def unsplit (ctx : Ctx S) (p : S.GTermPattern) : Bool :=
  let rc := Search.readCtx ctx
  TamarinRanking.variantVar registry.theory (atomMetas rc) (irreducibleApps rc) p

-- `?0^?1` has four cases left (`?0` is `DH-neutral`, a collapsing tower, a tower, or none of
-- them); `'g'^?1` has one, its own; and once the context says `?0^?1` is irreducible, it is no
-- variable
#guard unsplit knowsExp (expP (mv 0) (mv 1))
#guard !unsplit knowsExp (expP (.const "g") (mv 1))
#guard !unsplit (.irreducible (expP (mv 0) (mv 1)) :: knowsExp) (expP (mv 0) (mv 1))

/-- Tamarin's ranking's key of the origin of `KU(?0^?1)` at `#0`, at `ctx`. -/
private def originKey (ctx : Ctx S) : List Int :=
  let D : CriteriaData S := { heuristic := Heuristic.tamarinSmart registry }
  let r : Reduction S := .solveAction ⟨0⟩ (.KU (expP (mv 0) (mv 1)))
  let c := Search.candidateOf registry D {} ctx (Supply.ofCtx ctx) r (Thunk.pure 1) 0
  match D.heuristic.keys with
  | some keys => (keys { «lemma» := "", depth := 0, ctx } [c]).headD []
  | none => []

-- no open goal (the first component), until the context says `?0^?1` is irreducible, or `#0` has
-- a step, as Tamarin counts the `KU` of a message variable where its node exists
#guard (originKey knowsExp).head? == some (-1)
#guard (originKey (.irreducible (expP (mv 0) (mv 1)) :: knowsExp)).head? == some 0
#guard (originKey (.node ⟨0⟩ ⟨AttackerRules.coerce S, [expP (mv 0) (mv 1)]⟩ :: knowsExp)).head? ==
  some 0

end Variants

namespace GroundVariants

tamarin_theory SignedMessages
builtins: signing
rule Sign:
  [ Fr(~k), In(m) ] --[ Signed(m) ]-> [ Out(sign(m, ~k)), Out(pk(~k)) ]
end

open SignedMessages

private abbrev S := protocolSig
private def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
private def verifyP (s m k : S.GTermPattern) : S.GTermPattern := .func Fun.verify [s, m, k]

/-- `variantVar` where `?2` is a fresh value. -/
private def unsplit (p : S.GTermPattern) : Bool :=
  TamarinRanking.variantVar registry.theory [⟨2⟩] [] p

-- `verify(?0, ?1, pk(?2))` is `true()` or itself, two cases; `verify(?0, ?1, ?2)` with `?2` a
-- fresh value is no `pk(…)`, so only the case that keeps it is left
#guard unsplit (verifyP (mv 0) (mv 1) (.func Fun.pk [mv 2]))
#guard !unsplit (verifyP (mv 0) (mv 1) (mv 2))

end GroundVariants

end Tamalean.Test.Search.TamarinRanking
