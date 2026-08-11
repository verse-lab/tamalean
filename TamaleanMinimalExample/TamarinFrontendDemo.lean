import TamaleanCore.TamarinFrontend

/-!
# `tamarin_theory` demo — a MinimalPSK fragment translated near-verbatim

Exercises the embedded frontend: fresh/pub/msg variables, tuples, function
application, persistent facts, and the `--[…]->` / `-->` arrows.  The generated
`DemoPSK.registry` and its rules' validity are checked by `rfl` below.
-/

open TamaleanCore.Frontend

tamarin_theory DemoPSK

rule registerPsk:
  [ Fr(~psk) ]
  -[ Register(%A, %B, ~psk) ]->
  [ !Psk(%A, %B, ~psk) ]

rule initA:
  [ Fr(~sid), !Psk(%I, %R, psk) ]
  ==>
  [ Setup_I(%I, ~sid, %R, psk) ]

rule i1Send:
  [ Setup_I(I, sid, R, psk), Fr(~n) ]
  -[ Running("R", "I", <I, R, ~n>) ]->
  [ St_I_1(I, sid, R, psk, ~n), Out(senc(<"1", ~n>, psk)) ]

end

-- The generated protocol type-checks and its rules are valid.
open TamaleanCore in
example : DemoPSK.i1SendRule.valid .protocol = true := rfl

#check (DemoPSK.registry : TamaleanCore.GRuleRegistry DemoPSK.protocolSig)
#eval DemoPSK.registry.names

/-! ## DH fragment: exponentiation and persistent facts (no `let` yet) -/

tamarin_theory DhFrag

rule Register_key:
  [ Fr(~skA) ]
  ==>
  [ !Sk(%A, ~skA), !Pubk(%A, pk(~skA)), Out(pk(~skA)) ]

rule Alice_send:
  [ Setup_Alice(ridA, A, B, skA, skB), Fr(~x) ]
  ==>
  [ St_Alice_1(ridA, A, B, skA, skB, ~x), Out("g"^~x) ]

end

#eval DhFrag.registry.names
open TamaleanCore in
example : DhFrag.Alice_sendRule.valid .protocol = true := rfl

/-! ## Term-level `let … in` expressions (readability) -/

tamarin_theory LetExprDemo

rule mkMsg:
  [ Fr(~n) ]
  -[ Emit(let k = h(~n) in senc(~n, k)) ]->
  [ St(let k = h(~n) in <~n, k>) ]

end

-- `let k = h(~n) in senc(~n, k)` inlines to `senc(~n, h(~n))`; the rule is valid.
open TamaleanCore in
example : LetExprDemo.mkMsgRule.valid .protocol = true := rfl
#eval LetExprDemo.mkMsgRule.conclusions
