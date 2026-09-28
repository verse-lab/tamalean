import TamaleanCore.TamarinFrontend
import TamaleanTheories.DHGroup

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
The equation is a `GroundRules` layer (`RTheory.withGround`) on top of the DH group and
the six destructor equations.  The block therefore emits two registries with the **same
rules**:

* `registry` over `rtheory`, the whole upstream theory.  This is the model, and every
  statement in `Properties.lean` is about it.
* `baseRegistry` over `baseRtheory`, the same model without the verify equation.

The checker-level proofs run over `baseRegistry`.  `GroundConservative.lean` transfers
them to `registry` (`Modulo.groundExtension`).

`builtins: diffie-hellman` selects Tamarin's own DH theory,
`TamaleanTheories.DHGroup.theory`: AC multiplication of exponents with `inv`, `one` and
`DH_neutral`, certified against Lankford's thirteen rules (`DHGroup.top_cert`).  So the
theorems below are theorems modulo the same equations Tamarin uses for this model.

All seven lemmas of `dh.spthy` are proved over this model (`Lemmas.lean`), and the plan
search certifies the security lemmas over it (`Certified.lean`).

Under this theory the two honest spellings of the shared key, `("g"^x)^y` and `("g"^y)^x`,
both normalize to `"g"^(x*y)`, so they are identical at every semantic boundary.

**Not yet Tamarin's pairing.**  The block is elaborated with
`set_option tamarin.pairProjections false`, the frontend's legacy mode.  Tamarin (and the
frontend by default) gives every theory the projections `fst`/`snd` with their equations; this
model, and every result and stored plan about it, predates implicit pairing and is about the
registry without them.  So its attacker lacks Tamarin's two pair-projection rules (the pairs of
`dh.spthy` occur only inside action facts).  Dropping the option adds them; that changes the
registry, and the proofs and plans over it must then be redone.
-/

namespace TamaleanDHExample

open TamaleanCore.Frontend

set_option tamarin.pairProjections false in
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

open TamaleanCore

/-- Protocol rules in the order in which they occur in the upstream model. -/
def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [Register_key, Corrupt_Ltk, Alice_init, Alice_send, Alice_recvAndSend,
   Bob_init, Bob_recvAndSend, Bob_recv]

/- The whole translated model is a lawful registry using the DH theory. -/
example : registry.rules = defaultAttackerRules protocolSig axioms builtinSymbols ++ protocolRules :=
  rfl
/- The attacker gets the theory-deconstruction rules (`d_exp`, …) of the builtin's symbols. -/
example : builtinSymbols = [Fun.exp, Fun.mult, Fun.inv, Fun.one, Fun.DH_neutral] := rfl
/- The carrier is Tamarin's full DH theory.  The model's destructor equations are layered on
top of it (`baseRtheory`), and the ground verify equation on top of that (`rtheory`).  So `E`
is the union of the three. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl
example : baseRtheory.equations
    = (TamaleanTheories.DHGroup.rtheory theorySymbols).equations ++ destructors.equations := rfl
example : rtheory.equations = baseRtheory.equations ++ groundRules.equations :=
  withGround_equations _ _ _ _
/- The ground layer holds exactly the upstream equation, and nothing else. -/
example : groundRules.rules = [verifyGroundAxiom] := rfl
example : groundRules.equations =
    [(.func Fun.verify [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func Fun.pk [.metaVar ⟨1⟩]],
      .func Fun.«true» [])] := rfl
/- The base registry is the same model without the verify equation: same rules, and the
previous carrier. -/
example : baseRegistry.rules = registry.rules := rfl
example : baseRegistry.theory = GTheory.ofRTheory baseRtheory := rfl
/- No equation mentions a fresh name, so the checker may compare open terms modulo `E`
(`GTheory.openSubst`, the gate of the open-equality closer). -/
example : registry.theory.openSubst = true := by decide
example : baseRegistry.theory.openSubst = true := by decide
/- `verify` and `true` stay constructors: the attacker keeps `c_verify` and `c_true`. -/
example : protocolSig.isDestructor Fun.verify = false := rfl
example : protocolSig.isDestructor Fun.«true» = false := rfl
example : theorySymbols
    = ⟨Fun.exp, Fun.mult, Fun.inv, Fun.one, Fun.DH_neutral, by decide⟩ := rfl
example : Alice_recvAndSendRule.valid .protocol = true := rfl
example : Bob_recvAndSendRule.valid .protocol = true := rfl

/- The six upstream destructor equations are the attacker's `axioms`.  The ground equation is
not one of them, so it gives no deconstruction rule. -/
example : axioms.length = 6 := rfl
example : extractAxiom.rule.valid = true := rfl
example : ex5Axiom.rule.valid = true := rfl

end DH
end TamaleanDHExample
