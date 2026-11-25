module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Signed Diffie--Hellman model

This is a frontend translation of
[`dh/model/dh.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/99938516dfd3612fbb6ec25d43ea88d06822453e/dh/model/dh.spthy)
from `viperproject/protocol-verification-refinement` (main at commit
`99938516dfd3612fbb6ec25d43ea88d06822453e`).  Rule names, premises, actions,
conclusions, and `let`-bound messages follow that file, in its native `.spthy`
spelling: `'c'` public constants, `$A` public variables, and the rule arrows `-->` and
`--[...]->`.

Every upstream equation is registered, including the ground one

    verify(sign(m, k), pk(k)) = true.

The frontend handles it as Tamarin does.  `verify` and `true` stay attacker constructors
(`c_verify`, `c_true`), and a ground public right-hand side gives no deconstruction rule.
The equation joins the six destructor equations in the one layer of the model's equations
over the DH group (`DestructorRules.addGround`, `RTheory.withDestructors`).  The block therefore emits two registries with the **same
rules**:

* `registry` over `rtheory`, the whole upstream theory.  This is the model, and every
  statement in `Properties.lean` is about it.
* `baseRegistry` over `baseRtheory`, the same model without the verify equation.

The checker-level proofs run over `baseRegistry`.  `GroundConservative.lean` transfers
them to `registry` (`Modulo.groundExtension`).

`builtins: diffie-hellman` selects Tamarin's own DH theory,
`Tamalean.Theories.DHGroup.theory`: AC multiplication of exponents with `inv`, `one` and
`DH_neutral`, certified against Lankford's thirteen rules (`DHGroup.top_cert`).  So the
theorems below are theorems modulo the same equations Tamarin uses for this model.

All seven lemmas of `dh.spthy` are proved over this model (`Lemmas.lean`), and the plan
search certifies the security lemmas over it (`Certified.lean`).

Under this theory the two honest spellings of the shared key, `("g"^x)^y` and `("g"^y)^x`,
both normalize to `"g"^(x*y)`, so they are identical at every semantic boundary.

Tamarin's implicit pairing is part of the model, as in Tamarin: the frontend declares `pair`,
`fst` and `snd` and registers `fst(<x, y>) = x` and `snd(<x, y>) = y` after the upstream
destructor equations, so the attacker has Tamarin's two pair-projection rules.
-/

@[expose] public section

namespace Tamalean.Examples.DH

open Tamalean.Core.Frontend

tamarin_theory DH

builtins: diffie-hellman

functions: sign/2, pk/1, verify/2, extract/1, true/0
equations: extract(sign(m, k)) = m
equations: verify(sign(m, k), pk(k)) = true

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

namespace DH

open Tamalean.Core

-- The model's namespace `DH`, after the theory's name, sits in the library's namespace
-- `Tamalean.Examples.DH`; Mathlib's linter for repeated namespace components would ask for
-- another name.
set_option linter.dupNamespace false in
/-- Protocol rules in the order in which they occur in the upstream model. -/
def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [Register_key, Corrupt_Ltk, Alice_init, Alice_send, Alice_recvAndSend,
   Bob_init, Bob_recvAndSend, Bob_recv]

end DH
end Tamalean.Examples.DH
