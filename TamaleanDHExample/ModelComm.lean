import TamaleanCore.TamarinFrontend
import TamaleanTheories.DH

/-!
# Signed Diffie--Hellman model, over the exponent-commutation FRAGMENT

**Which theory this file is about.**  `Model.lean` is the same protocol over Tamarin's
full `diffie-hellman` theory.  This copy selects `builtins: diffie-hellman-commutation`
(`TamaleanTheories.DH.theory`, the single equation `(b^x)^y = (b^y)^x`) and exists only
because the source and agreement development (`Sources.lean`, `Agreement.lean`) is so far
established for that fragment: its one-step `KU` source analysis is false for a theory
with collapse rules such as `exp(x, one) = x` (the attacker can apply `exp` with exponent
`one` and gain nothing, so "either learned via KD or built from the arguments" fails).
Carrying that analysis to the full theory needs theory-aware source lemmas, which is open
work.  **Every theorem stated against this model holds modulo the fragment only.**


This is a frontend translation of
[`dh/model/dh.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/99938516dfd3612fbb6ec25d43ea88d06822453e/dh/model/dh.spthy)
from `viperproject/protocol-verification-refinement` (main at commit
`99938516dfd3612fbb6ec25d43ea88d06822453e`).  Rule names, premises, actions,
conclusions, and `let`-bound messages follow that file, in its native `.spthy`
spelling: `'c'` public constants, `$A` public variables, and the rule arrows `-->` and
`--[...]->`.

The upstream signature also declares `verify/2` and `true/0` together with

    verify(sign(m, k), pk(k)) = true.

Those two symbols are retained below, but that equation is deliberately not
registered as a rewrite axiom.  Tamalean currently accepts only
subterm-convergent destructor equations whose right-hand side is a variable
from the left-hand side; a rewrite to the constant `true` is outside that
fragment.  No protocol rule uses `verify` or `true`: signature verification in
this model is expressed by matching `In(sign(message, signingKey))`.  Thus the
omission does not change any protocol step or any property stated by the
upstream model.

The upstream model says `builtins: diffie-hellman`, which in the frontend means
Tamarin's FULL DH theory (`TamaleanTheories.DHGroup.theory`: `^`, `*`, `inv`, `one`,
`DH_neutral`, AC `mult` plus thirteen rules).  This model deliberately uses
`builtins: diffie-hellman-commutation` instead — the exponent-commutation fragment
`TamaleanTheories.DH.theory` (only `(b^x)^y = (b^y)^x`) — because the proofs downstream
(`Trace`, `Modulo`, `Sources`, `Agreement`) are so far established only for that
fragment.  Every theorem about this model is therefore a theorem modulo the fragment,
NOT modulo Tamarin's DH theory.  Stage M of the AC-engine plan flips this model to
`builtins: diffie-hellman` and re-proves them against the full theory.  Under the
fragment, the two honest spellings of the shared key, `("g"^x)^y` and `("g"^y)^x`,
become identical at every semantic boundary.
-/

namespace TamaleanDHExample

open TamaleanCore.Frontend

tamarin_theory DHComm

builtins: diffie-hellman-commutation

functions: sign/2, pk/1, verify/2, extract/1, true/0
equations: extract(sign(m, k)) = m

/- `format` is the transparent constructor used for wire messages. -/
functions: format/5, ex1/1, ex2/1, ex3/1, ex4/1, ex5/1
equations:
  ex1(format(x1, x2, x3, x4, x5)) = x1,
  ex2(format(x1, x2, x3, x4, x5)) = x2,
  ex3(format(x1, x2, x3, x4, x5)) = x3,
  ex4(format(x1, x2, x3, x4, x5)) = x4,
  ex5(format(x1, x2, x3, x4, x5)) = x5

/- Environment rules. -/

rule Register_key:
  [ Fr(~skA) ]
  -->
  [ !Sk($A, ~skA), !Pubk($A, pk(~skA)), Out(pk(~skA)) ]

rule Corrupt_Ltk:
  [ !Sk($A, ~skA) ]
  --[ Corrupt($A) ]->
  [ Out(~skA) ]

/- Alice (initiator). -/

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
  --[ IN_ALICE(Y, msgIn), Secret(A, B, key),
     Running('R', 'I', <A, B, key>), Commit('I', 'R', <A, B, key>) ]->
  [ St_Alice_2(ridA, A, B, skA, skB, x, Y), Out(sign(mOut, skA)) ]

/- Bob (responder). -/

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

namespace DHComm

open TamaleanCore

/-- Protocol rules in the order in which they occur in the upstream model. -/
def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [Register_key, Corrupt_Ltk, Alice_init, Alice_send, Alice_recvAndSend,
   Bob_init, Bob_recvAndSend, Bob_recv]

/- The whole translated model is a lawful registry using the DH theory. -/
example : registry.rules = defaultAttackerRules protocolSig axioms builtinSymbols ++ protocolRules :=
  rfl
/- The attacker gets the theory-deconstruction rules (`d_exp`, …) of the builtin's symbols. -/
example : builtinSymbols = [Fun.exp] := rfl
example : registry.theory = GTheory.ofRTheory rtheory := rfl
/- No equation mentions a fresh name: the open-equality closer's gate is on. -/
example : registry.theory.openSubst = true := by decide
example : rtheory.equations
    = (RTheory.ofAC (AC.towerSpec₁ Fun.exp)).equations ++ destructors.equations := rfl
example : Alice_recvAndSendRule.valid .protocol = true := rfl
example : Bob_recvAndSendRule.valid .protocol = true := rfl

/- The six supported upstream destructor equations are present. -/
example : axioms.length = 6 := rfl
example : extractAxiom.rule.valid = true := rfl
example : ex5Axiom.rule.valid = true := rfl

end DHComm
end TamaleanDHExample
