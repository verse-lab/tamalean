import TamaleanCore.TamarinFrontend
import TamaleanTheories.DH

/-!
# The Diffie–Hellman model (viperproject/protocol-verification-refinement) via `tamarin_theory`

A near-verbatim translation of `dh/model/dh.spthy` — every `rule` block, including the
three with `let … in` DH-key bindings, in native `.spthy` spelling: Tamarin's `$x`,
arbitrary-length single-quoted public names (`'g'`), and the rule arrows `-->` and
`--[…]->`.  The `.spthy` says `builtins: diffie-hellman`, which in the frontend means
Tamarin's FULL DH theory (`TamaleanTheories.DHGroup.theory`).  Here we write
`builtins: diffie-hellman-commutation` — the certified exponent-commutation fragment
`TamaleanTheories.DH.theory` — because the downstream demos (`DhProperties`,
`DHNormalizeDemo`) are stated for that fragment; results here are modulo the fragment, not
Tamarin's DH theory.  (Stage M of the AC-engine plan moves the DH example to the full
theory.)  Every instantiated fact/action is normalized before it reaches a trace or state.

Like `TamaleanDHExample/Model.lean`, the block predates implicit pairing and keeps its registry
with `set_option tamarin.pairProjections false`, the frontend's legacy (non-Tamarin) mode: no
`fst`/`snd`, and `pair` declared at its first use.
-/

open TamaleanCore.Frontend

set_option tamarin.pairProjections false in
tamarin_theory Dh

builtins: diffie-hellman-commutation

functions: sign/2, pk/1, extract/1
equations: extract(sign(m, k)) = m

functions: format/5, ex1/1, ex2/1, ex3/1, ex4/1, ex5/1
equations:
  ex1(format(x1, x2, x3, x4, x5)) = x1,
  ex2(format(x1, x2, x3, x4, x5)) = x2,
  ex3(format(x1, x2, x3, x4, x5)) = x3,
  ex4(format(x1, x2, x3, x4, x5)) = x4,
  ex5(format(x1, x2, x3, x4, x5)) = x5

rule Register_key:
  [ Fr(~skA) ]
  -->
  [ !Sk($A, ~skA), !Pubk($A, pk(~skA)), Out(pk(~skA)) ]

rule Corrupt_Ltk:
  [ !Sk($A, ~skA) ]
  --[ Corrupt($A) ]->
  [ Out(~skA) ]

rule Alice_init:
  [ Fr(~rid), !Sk(A, skA), !Pubk(B, pk(skB)) ]
  -->
  [ Setup_Alice(~rid, A, B, skA, skB) ]

rule Alice_send:
  [ Setup_Alice(ridA, A, B, skA, skB), Fr(~x) ]
  -->
  [ St_Alice_1(ridA, A, B, skA, skB, ~x), Out('g'^~x) ]

rule Alice_recvAndSend:
  let
    msgIn = format('0', B, A, 'g'^x, Y)
    mOut = format('1', A, B, Y, 'g'^x)
    key = Y^x
  in
  [ St_Alice_1(ridA, A, B, skA, skB, x), In(sign(msgIn, skB)) ]
  --[IN_ALICE(Y, msgIn), Secret(A, B, key), Running('R', 'I', <A, B, key>),
    Commit('I', 'R', <A, B, key>) ]->
  [ St_Alice_2(ridA, A, B, skA, skB, x, Y), Out(sign(mOut, skA)) ]

rule Bob_init:
  [ Fr(~rid), !Sk(B, skB), !Pubk(A, pk(skA)) ]
  -->
  [ Setup_Bob(~rid, B, A, skB, skA) ]

rule Bob_recvAndSend:
  let
    mOut = format('0', B, A, X, 'g'^~y)
    key = X^~y
  in
  [ Setup_Bob(ridB, B, A, skB, skA), Fr(~y), In(X) ]
  --[ OUT_BOB(mOut), Running('I', 'R', <A, B, key>) ]->
  [ St_Bob_1(ridB, B, A, skB, skA, ~y, X), Out(sign(mOut, skB)) ]

rule Bob_recv:
  let
    msgIn = format('1', A, B, 'g'^y, X)
    key = X^y
  in
  [ St_Bob_1(ridB, B, A, skB, skA, y, X), In(sign(msgIn, skA)) ]
  --[ Commit('R', 'I', <A, B, key>), Secret(A, B, key) ]->
  [ St_Bob_2(ridB, B, A, skB, skA, y, X) ]

end

/-! The whole model translated to a valid `GRuleRegistry`. -/
#eval Dh.registry.names

open TamaleanCore in
example : Dh.Alice_recvAndSendRule.valid .protocol = true := rfl
open TamaleanCore in
example : Dh.Bob_recvRule.valid .protocol = true := rfl
/-- Tripwire: `diffie-hellman-commutation` selects the exponent-commutation fragment. -/
example : Dh.registry.theory = TamaleanCore.GTheory.ofRTheory Dh.rtheory := rfl
example : Dh.rtheory.equations
    = (TamaleanCore.RTheory.ofAC (TamaleanCore.AC.towerSpec₁ Dh.Fun.exp)).equations
        ++ Dh.destructors.equations := rfl

/-! Equations become subterm-convergent destructor axioms; the intruder gets the
matching `kd_*` deduction rules. -/
#eval Dh.axioms.length      -- 6: extract, ex1..ex5
open TamaleanCore in
example : Dh.extractAxiom.rule.valid = true := rfl
