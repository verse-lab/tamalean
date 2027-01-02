module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Theories

/-!
# Signed Diffie–Hellman with addition in the exponent

The protocol of `Examples/DH/dh.spthy` (signed Diffie–Hellman, from the artifact of Arquint et
al., IEEE S&P 2023), over a richer equational theory, the builtin `diffie-hellman-additive`
(`Tamalean.Metatheory.Theories.DHModule`): Diffie–Hellman with addition in the exponent (no Tamarin builtin)
and a product of group elements, the module of group elements over the ring of exponents, without
inverses of exponents.  Exponents form a commutative ring (`add`, `-`, `DH_zero`, `*`, `one`,
integer coefficients), group elements multiply (`·`, with unit `DH_neutral`), and exponentiation
is the scalar action:

    (x^y)^z = x^(y * z)          x^one = x
    (x · y)^z = x^z · y^z        x^y · x^z = x^add(y, z)
    x^DH_zero = DH_neutral       DH_neutral^x = DH_neutral

Terms are untyped, there is no inverse of exponents, and no generator is singled out.

**How the model differs from `dh.spthy`.**  Only in the theory: the file's `builtins:
diffie-hellman` (Tamarin's abelian group of exponents with `inv`) is replaced by the module.  The
block below is the file's theory with that one line changed and the comments left out: its
function symbols, its destructor equations (`extract`, `ex1`…`ex5`, and implicit pairing's `fst`
and `snd`), its ground equation `verify(sign(m, k), pk(k)) = true` and its eight rules.  The
module is no Tamarin builtin, so the model is written in Lean with `tamarin_theory`, and Tamarin
cannot load it.

**What the frontend makes of it**, as for any model over the builtin
(`Tamalean/Engine/Frontend/TamarinFrontend.lean`, LIMITATIONS §7.3):

* the registry's attacker (`defaultAttackerRules`): a construction rule for every constructor, the
  module's eight symbols among them, a deconstruction rule per destructor equation, and the
  theory-deconstruction rule `[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(x₁, …, xₙ)]` at every position of
  every symbol of the module (Tamarin's `d_exp` and its counterparts);
* the carrier: the module with the model's equations in one layer on top
  (`RTheory.withDestructors`), faithful to all of them (`registry_faithful`);
* the sources over every trace: the exposure analysis with a fresh name as its target
  (`registry_exposureGraphSource`), and with each protocol symbol, `sign`, `pk` and `format`
  (`registry_headSources`), certified from the module's layer-atom law;
* the built-in criteria through its table's parts: the table is one part, a ring acting on a group
  merged over its powers, whose slice's checks the kernel decides at the model
  (`registryTheoryCriteriaOk`, `TableCriteria.ofTableParts`), under which `certify` proves `ni_agreement_init` too (`Agreement.lean`); forward secrecy still needs
  `certify_all_traces` with its helper;
* the bridge from the textbook attacker (`registryTextbook`), whose swap of stuck terms reads the
  law of a composable theory (`GTheory.destructorNormal_addGround_of_swapAtEach`) and the model's
  normal-construction evidence (`registryNormalConstruction`).

**The statements** (`Dh.Lemmas`) are the file's lemmas as the reader states them: against the
textbook attacker, over every trace, modulo every equation of the model (the model's statements
`model.Holds φ` and `model.Sat φ`, which the tactics take through the model's bridge to the
normalized traces of the registry's attacker, `TraceFormula.Holds registry φ` and
`TraceFormula.Sat registry φ`), with the formulas written in Tamarin's syntax (`tamarinFormula`)
and the grouping of `|` made explicit; `types`, which mentions `KU`, against the registry's
attacker, over its normalized traces (`TraceFormula.Holds registry φ`).
All are proved: `types` by `refute_enter` and the step tactics (`Types.lean`), the others by
`certify_all_traces` and `witness`, which cross the bridge themselves.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DHModule

tamarin_theory Dh
builtins: diffie-hellman-additive

functions: sign/2, pk/1, verify/2, extract/1, true/0

equations: extract(sign(m, k)) = m

equations: verify(sign(m, k), pk(k)) = true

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
  --[ IN_ALICE(Y, msgIn),
      Secret(A, B, key),
      Running('R', 'I', <A, B, key>),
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
  --[ OUT_BOB(mOut),
      Running('I', 'R', <A, B, key>) ]->
  [ St_Bob_1(ridB, B, A, skB, skA, ~y, X), Out(sign(mOut, skB)) ]

rule Bob_recv:
  let
    msgIn = format('1', A, B, 'g'^y, X)
    key = X^y
  in
  [ St_Bob_1(ridB, B, A, skB, skA, y, X), In(sign(msgIn, skA)) ]
  --[ Commit('R', 'I', <A, B, key>),
      Secret(A, B, key) ]->
  [ St_Bob_2(ridB, B, A, skB, skA, y, X) ]
end

namespace Dh

open Tamalean.Metatheory Tamalean.Engine

/-! ## The equational theory the statements mention -/

/-- **All the model's equations**: the module's (AC of `add`, `mult` and `gmult`, the ring's,
exponentiation's and the module's), the destructor equations and the ground equation. -/
abbrev dhmE : Equations protocolSig.toGTermSignature := rtheory.equations

/-- They are the module's, then the model's own. -/
example : dhmE =
    (Tamalean.Metatheory.Theories.NormalizedEquationalTheory.rtheory theorySymbols).equations ++
      equationRules.equations := rfl

/-- **The registry's carrier is faithful to them**: two terms have the same normal form exactly
when they are equal modulo `dhmE`. -/
theorem registry_faithful :
    Normalization.IsNormalizingFor dhmE registry.theory.normTerm :=
  fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm

/-! ## What the frontend registered

The sources over every trace that `certify_all_traces` reads: the exposure analysis with a fresh
name as its target, then with each protocol symbol of at least one argument but `pair`.  Each is
the analysis's result, emitted as data and checked by the kernel, and certified from the module's
layer-atom law. -/

example : Refutation.Checker.DefaultGraphSources.sources (registry := registry) =
    [registry_exposureGraphSource] ++ registry_headSources := rfl

/-- The rules that draw a fresh name, and the outputs through which it can reach the attacker:
`Register_key`'s key only through `Corrupt_Ltk`'s output (`pk(~k)` hides it), the session
identifiers through none, and the exponents through the outputs that carry them. -/
example : registry_exposureTable =
    [⟨.name Register_key, [(Corrupt_Ltk, .mvar ⟨1⟩)]⟩,
     ⟨.name Alice_init, []⟩,
     ⟨.name Alice_send, [(Alice_send, .mvar ⟨5⟩), (Alice_recvAndSend, .mvar ⟨5⟩)]⟩,
     ⟨.name Bob_init, []⟩,
     ⟨.name Bob_recvAndSend, [(Bob_recvAndSend, .mvar ⟨5⟩)]⟩] := rfl

/-- The protocol symbols with a source: `sign`, `pk` and `format`. -/
example : registry_headTable.map (·.target) = [.head Fun.sign, .head Fun.pk, .head Fun.format] := rfl

/-! ## The lemmas

The seven lemmas of `dh.spthy`, over every trace, modulo `dhmE`: the model's statements
(`model.Holds`, `model.Sat`), against the textbook attacker, but `types`, which mentions `KU`,
against the registry's attacker. -/

namespace Lemmas

/-- `lemma types [sources]: "All y m #i. IN_ALICE(y, m) @ i ==> (Ex #j. KU(y) @ j & j < i) |
(Ex #j. OUT_BOB(m) @ j)"`, over every trace. -/
abbrev typesFormula : TraceFormula protocolSig :=
  tamarinFormula All y m #i. IN_ALICE(y, m) @ #i
    ==> (Ex #j. KU(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j)

/-- `types` stated over every trace, against the registry's attacker.  This is not Tamarin's
reading of the lemma: Tamarin reads a lemma about `KU` over its normal dependency graphs, the
model's non-redundant traces (`Examples/DH/Types.lean`).  Over every trace it is the stronger
lemma, and it holds (`Types.lean`); the other lemmas are proved without it. -/
abbrev types : Prop := typesFormula.Holds registry

/-- `lemma exec: exists-trace "Ex #i #j A B k. Commit('R', 'I', <A, B, k>)@i &
Commit('I', 'R', <A, B, k>)@j"` -/
abbrev execFormula : TraceFormula modelSig :=
  .exT ⟨0⟩ <| .exT ⟨1⟩ <| .exM .msg ⟨0⟩ <| .exM .msg ⟨1⟩ <| .exM .msg ⟨2⟩ <| .and
    (.action (.ProtoAction .Commit [.const "R", .const "I",
      .func ModelFun.pair [.metaVar ⟨0⟩, .func ModelFun.pair [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]]) ⟨0⟩)
    (.action (.ProtoAction .Commit [.const "I", .const "R",
      .func ModelFun.pair [.metaVar ⟨0⟩, .func ModelFun.pair [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]]) ⟨1⟩)

abbrev exec : Prop := model.Sat execFormula

/-- `lemma ni_agreement_init: "All A B x #i. Commit('I', 'R', <A, B, x>)@i ==>
((Ex #j. Running('I', 'R', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l))"` -/
abbrev niAgreementInitFormula : TraceFormula modelSig :=
  tamarinFormula All A B x #i. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j) | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l)

abbrev ni_agreement_init : Prop := model.Holds niAgreementInitFormula

/-- `lemma i_agreement_init: "All A B x #i. Commit('I', 'R', <A, B, x>)@i ==>
(((Ex #j. Running('I', 'R', <A, B, x>)@j) & (All #ii. Commit('I', 'R', <A, B, x>)@ii ==> #i = #ii))
| (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l))"` -/
abbrev iAgreementInitFormula : TraceFormula modelSig :=
  tamarinFormula All A B x #i. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> (((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
          & (All #ii. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
        | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l)

abbrev i_agreement_init : Prop := model.Holds iAgreementInitFormula

/-- `lemma ni_agreement_resp: "All A B x #i. Commit('R', 'I', <A, B, x>)@i ==>
((Ex #j. Running('R', 'I', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l))"` -/
abbrev niAgreementRespFormula : TraceFormula modelSig :=
  tamarinFormula All A B x #i. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> ((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j) | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l)

abbrev ni_agreement_resp : Prop := model.Holds niAgreementRespFormula

/-- `lemma i_agreement_resp`, as `i_agreement_init` with the roles swapped. -/
abbrev iAgreementRespFormula : TraceFormula modelSig :=
  tamarinFormula All A B x #i. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> (((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
          & (All #ii. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
        | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l)

abbrev i_agreement_resp : Prop := model.Holds iAgreementRespFormula

/-- `lemma forward_secrecy: "All #i A B m. Secret(A, B, m)@i ==> ((not (Ex #j. K(m)@j)) |
(Ex #j. Corrupt(A)@j & j < i) | (Ex #j. Corrupt(B)@j & j < i))"` -/
abbrev forwardSecrecyFormula : TraceFormula modelSig :=
  tamarinFormula All A B m #i. Secret(A, B, m) @ #i
    ==> ((not (Ex #j. K(m) @ #j)) | (Ex #j. Corrupt(A) @ #j & #j < #i))
      | (Ex #j. Corrupt(B) @ #j & #j < #i)

abbrev forward_secrecy : Prop := model.Holds forwardSecrecyFormula

end Lemmas

end Dh

end Tamalean.Examples.DHModule
