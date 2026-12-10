module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Theories
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Theories

/-!
# Signed Diffie–Hellman with addition in the exponent

The protocol of `Examples/DH/dh.spthy` (signed Diffie–Hellman, from the artifact of Arquint et
al., IEEE S&P 2023), over a richer equational theory: the module of group elements over the ring
of exponents (`Tamalean.Theories.DHModule`).  Exponents form a commutative ring (`add`, `neg`,
`zero`, `mult`, `one`, integer coefficients), group elements multiply (`gmult`, with unit
`DH_neutral`), and exponentiation is the scalar action:

    exp(exp(x, y), z) = exp(x, y * z)       exp(x, one) = x
    exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))
    gmult(exp(x, y), exp(x, z)) = exp(x, y + z)
    exp(x, zero) = DH_neutral               exp(DH_neutral, x) = DH_neutral

Terms are untyped, there is no inverse of exponents, and no generator is singled out.

**How the model differs from `dh.spthy`.**  Only in the theory: the file's `builtins:
diffie-hellman` (Tamarin's abelian group of exponents with `inv`) is replaced by the module above.
The function symbols of the file, its destructor equations (`extract`, `ex1`…`ex5`, and implicit
pairing's `fst` and `snd`), its ground equation `verify(sign(m, k), pk(k)) = true`, its eight
rules and its seven lemmas are the file's, unchanged; the rules and the lemmas are written here in
Lean exactly as `tamarin_theory_file` reads them from `dh.spthy` (the same parameters in the same
order).  The theory has no Tamarin counterpart: Tamarin's user equations cannot mention its
associative-commutative symbols, so the model is written by hand, not read from a file.

**The attacker** is the registry's (`defaultAttackerRules`), as the frontend builds it for an
equational builtin: a construction rule for every constructor, the eight theory symbols among
them (`c_add`, `c_neg`, `c_zero`, `c_mult`, `c_one`, `c_exp`, `c_DH_neutral`, `c_gmult`), a
deconstruction rule per destructor equation, and the theory-deconstruction rule
`[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(x₁, …, xₙ)]` at every position of every theory symbol
(`AttackerRules.kdTheoryRule`, Tamarin's `d_exp` and its counterparts), with `fr`, `coerce`,
`pub`, `gen_fresh`, `isend`, `irecv` and `iequality`.

**The statements** (`Lemmas`) are the file's lemmas against the registry's attacker, over every
trace, modulo every equation of the model (`ModuloTheory.Holds registry φ`,
`ModuloTheory.Sat registry φ`): every trace of these rules modulo the equations, with none of
Tamarin's normal-form conditions.  The model declares no redundancy criteria, so the step tactics
and `certify_all_traces` work over every trace.

The carrier is the module's normalizer with the model's equations layered on top
(`RTheory.withDestructors`), and it is faithful to all of them (`registry_faithful`).
-/

@[expose] public section

namespace Tamalean.Examples.DHModule

open Tamalean.Core

/-! ## The signature -/

/-- The module's eight symbols, then the file's own, then implicit pairing's. -/
inductive Fun
  | add | neg | zero | mult | one | exp | DH_neutral | gmult
  | sign | pk | verify | extract | «true» | format | ex1 | ex2 | ex3 | ex4 | ex5
  | pair | fst | snd
  deriving DecidableEq

inductive Fact
  | Sk | Pubk | Setup_Alice | St_Alice_1 | St_Alice_2 | Setup_Bob | St_Bob_1 | St_Bob_2
  deriving DecidableEq

inductive Action
  | Corrupt | IN_ALICE | Secret | Running | Commit | OUT_BOB
  deriving DecidableEq

@[implicit_reducible] def protocolSig : GProtocolSignature where
  FunSym := Fun
  deqFun := (Tamalean.Core.enumDecEqBox inferInstance).eq
  deqFact := (Tamalean.Core.enumDecEqBox inferInstance).eq
  deqAction := (Tamalean.Core.enumDecEqBox inferInstance).eq
  funArity
    | .add => 2 | .neg => 1 | .zero => 0 | .mult => 2 | .one => 0 | .exp => 2 | .DH_neutral => 0
    | .gmult => 2 | .sign => 2 | .pk => 1 | .verify => 2 | .extract => 1 | .«true» => 0
    | .format => 5 | .ex1 => 1 | .ex2 => 1 | .ex3 => 1 | .ex4 => 1 | .ex5 => 1 | .pair => 2
    | .fst => 1 | .snd => 1
  funName
    | .add => "add" | .neg => "neg" | .zero => "zero" | .mult => "mult" | .one => "one"
    | .exp => "exp" | .DH_neutral => "DH_neutral" | .gmult => "gmult" | .sign => "sign"
    | .pk => "pk" | .verify => "verify" | .extract => "extract" | .«true» => "true"
    | .format => "format" | .ex1 => "ex1" | .ex2 => "ex2" | .ex3 => "ex3" | .ex4 => "ex4"
    | .ex5 => "ex5" | .pair => "pair" | .fst => "fst" | .snd => "snd"
  funSymbols := [.add, .neg, .zero, .mult, .one, .exp, .DH_neutral, .gmult, .sign, .pk, .verify,
    .extract, .«true», .format, .ex1, .ex2, .ex3, .ex4, .ex5, .pair, .fst, .snd]
  isDestructor
    | .extract | .ex1 | .ex2 | .ex3 | .ex4 | .ex5 | .fst | .snd => true
    | _ => false
  FactSym := Fact
  ActionSym := Action
  factArity
    | .Sk => 2 | .Pubk => 2 | .Setup_Alice => 5 | .St_Alice_1 => 6 | .St_Alice_2 => 7
    | .Setup_Bob => 5 | .St_Bob_1 => 7 | .St_Bob_2 => 7
  actionArity
    | .Corrupt => 1 | .IN_ALICE => 2 | .Secret => 3 | .Running => 3 | .Commit => 3 | .OUT_BOB => 1
  persistent
    | .Sk | .Pubk => true
    | _ => false
  factName
    | .Sk => "Sk" | .Pubk => "Pubk" | .Setup_Alice => "Setup_Alice" | .St_Alice_1 => "St_Alice_1"
    | .St_Alice_2 => "St_Alice_2" | .Setup_Bob => "Setup_Bob" | .St_Bob_1 => "St_Bob_1"
    | .St_Bob_2 => "St_Bob_2"
  actionName
    | .Corrupt => "Corrupt" | .IN_ALICE => "IN_ALICE" | .Secret => "Secret"
    | .Running => "Running" | .Commit => "Commit" | .OUT_BOB => "OUT_BOB"

/-! ## The rules

Each rule as `tamarin_theory_file` reads it from `dh.spthy`: its variables numbered in the order
of their first occurrence in the premises, the actions and the conclusions, `let` bindings
inlined, a side condition for each fresh (`~x`) and public (`$x`) variable. -/

/-- `rule Register_key: [ Fr(~skA) ] --> [ !Sk($A, ~skA), !Pubk($A, pk(~skA)), Out(pk(~skA)) ]` -/
def Register_keyRule : GProtocolRule protocolSig where
  name := "Register_key"
  params := [⟨0⟩, ⟨1⟩]
  premises := [.Fr (.metaVar ⟨0⟩)]
  actions := []
  conclusions := [.ProtoFact .Sk [.metaVar ⟨1⟩, .metaVar ⟨0⟩],
    .ProtoFact .Pubk [.metaVar ⟨1⟩, .func .pk [.metaVar ⟨0⟩]], .Out (.func .pk [.metaVar ⟨0⟩])]
  sideConditions := [.isFresh (.metaVar ⟨0⟩), .isConst (.metaVar ⟨1⟩)]
def Register_key : GLawfulProtocolRule protocolSig := ⟨Register_keyRule, .protocol, by rfl⟩

/-- `rule Corrupt_Ltk: [ !Sk($A, ~skA) ] --[ Corrupt($A) ]-> [ Out(~skA) ]` -/
def Corrupt_LtkRule : GProtocolRule protocolSig where
  name := "Corrupt_Ltk"
  params := [⟨0⟩, ⟨1⟩]
  premises := [.ProtoFact .Sk [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]
  actions := [.ProtoAction .Corrupt [.metaVar ⟨0⟩]]
  conclusions := [.Out (.metaVar ⟨1⟩)]
  sideConditions := [.isConst (.metaVar ⟨0⟩), .isFresh (.metaVar ⟨1⟩)]
def Corrupt_Ltk : GLawfulProtocolRule protocolSig := ⟨Corrupt_LtkRule, .protocol, by rfl⟩

/-- `rule Alice_init: [ Fr(~rid), !Sk(A, skA), !Pubk(B, pk(skB)) ] -->
[ Setup_Alice(~rid, A, B, skA, skB) ]` -/
def Alice_initRule : GProtocolRule protocolSig where
  name := "Alice_init"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises := [.Fr (.metaVar ⟨0⟩), .ProtoFact .Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩],
    .ProtoFact .Pubk [.metaVar ⟨3⟩, .func .pk [.metaVar ⟨4⟩]]]
  actions := []
  conclusions := [.ProtoFact .Setup_Alice
    [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨3⟩, .metaVar ⟨2⟩, .metaVar ⟨4⟩]]
  sideConditions := [.isFresh (.metaVar ⟨0⟩)]
def Alice_init : GLawfulProtocolRule protocolSig := ⟨Alice_initRule, .protocol, by rfl⟩

/-- `rule Alice_send: [ Setup_Alice(ridA, A, B, skA, skB), Fr(~x) ] -->
[ St_Alice_1(ridA, A, B, skA, skB, ~x), Out('g'^~x) ]` -/
def Alice_sendRule : GProtocolRule protocolSig where
  name := "Alice_send"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩]
  premises := [.ProtoFact .Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩],
    .Fr (.metaVar ⟨5⟩)]
  actions := []
  conclusions := [.ProtoFact .St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩],
    .Out (.func .exp [.const "g", .metaVar ⟨5⟩])]
  sideConditions := [.isFresh (.metaVar ⟨5⟩)]
def Alice_send : GLawfulProtocolRule protocolSig := ⟨Alice_sendRule, .protocol, by rfl⟩

/-- `rule Alice_recvAndSend`, with `msgIn = format('0', B, A, 'g'^x, Y)`,
`mOut = format('1', A, B, Y, 'g'^x)` and `key = Y^x`:
`[ St_Alice_1(ridA, A, B, skA, skB, x), In(sign(msgIn, skB)) ]
--[ IN_ALICE(Y, msgIn), Secret(A, B, key), Running('R', 'I', <A, B, key>),
    Commit('I', 'R', <A, B, key>) ]->
[ St_Alice_2(ridA, A, B, skA, skB, x, Y), Out(sign(mOut, skA)) ]` -/
def Alice_recvAndSendRule : GProtocolRule protocolSig where
  name := "Alice_recvAndSend"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩]
  premises := [.ProtoFact .St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩],
    .In (.func .sign [.func .format [.const "0", .metaVar ⟨2⟩, .metaVar ⟨1⟩,
      .func .exp [.const "g", .metaVar ⟨5⟩], .metaVar ⟨6⟩], .metaVar ⟨4⟩])]
  actions := [
    .ProtoAction .IN_ALICE [.metaVar ⟨6⟩, .func .format [.const "0", .metaVar ⟨2⟩, .metaVar ⟨1⟩,
      .func .exp [.const "g", .metaVar ⟨5⟩], .metaVar ⟨6⟩]],
    .ProtoAction .Secret [.metaVar ⟨1⟩, .metaVar ⟨2⟩, .func .exp [.metaVar ⟨6⟩, .metaVar ⟨5⟩]],
    .ProtoAction .Running [.const "R", .const "I", .func .pair [.metaVar ⟨1⟩,
      .func .pair [.metaVar ⟨2⟩, .func .exp [.metaVar ⟨6⟩, .metaVar ⟨5⟩]]]],
    .ProtoAction .Commit [.const "I", .const "R", .func .pair [.metaVar ⟨1⟩,
      .func .pair [.metaVar ⟨2⟩, .func .exp [.metaVar ⟨6⟩, .metaVar ⟨5⟩]]]]]
  conclusions := [.ProtoFact .St_Alice_2 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
      .metaVar ⟨4⟩, .metaVar ⟨5⟩, .metaVar ⟨6⟩],
    .Out (.func .sign [.func .format [.const "1", .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨6⟩,
      .func .exp [.const "g", .metaVar ⟨5⟩]], .metaVar ⟨3⟩])]
  sideConditions := []
def Alice_recvAndSend : GLawfulProtocolRule protocolSig :=
  ⟨Alice_recvAndSendRule, .protocol, by rfl⟩

/-- `rule Bob_init: [ Fr(~rid), !Sk(B, skB), !Pubk(A, pk(skA)) ] -->
[ Setup_Bob(~rid, B, A, skB, skA) ]` -/
def Bob_initRule : GProtocolRule protocolSig where
  name := "Bob_init"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises := [.Fr (.metaVar ⟨0⟩), .ProtoFact .Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩],
    .ProtoFact .Pubk [.metaVar ⟨3⟩, .func .pk [.metaVar ⟨4⟩]]]
  actions := []
  conclusions := [.ProtoFact .Setup_Bob
    [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨3⟩, .metaVar ⟨2⟩, .metaVar ⟨4⟩]]
  sideConditions := [.isFresh (.metaVar ⟨0⟩)]
def Bob_init : GLawfulProtocolRule protocolSig := ⟨Bob_initRule, .protocol, by rfl⟩

/-- `rule Bob_recvAndSend`, with `mOut = format('0', B, A, X, 'g'^~y)` and `key = X^~y`:
`[ Setup_Bob(ridB, B, A, skB, skA), Fr(~y), In(X) ]
--[ OUT_BOB(mOut), Running('I', 'R', <A, B, key>) ]->
[ St_Bob_1(ridB, B, A, skB, skA, ~y, X), Out(sign(mOut, skB)) ]` -/
def Bob_recvAndSendRule : GProtocolRule protocolSig where
  name := "Bob_recvAndSend"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩]
  premises := [.ProtoFact .Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩],
    .Fr (.metaVar ⟨5⟩), .In (.metaVar ⟨6⟩)]
  actions := [
    .ProtoAction .OUT_BOB [.func .format [.const "0", .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨6⟩,
      .func .exp [.const "g", .metaVar ⟨5⟩]]],
    .ProtoAction .Running [.const "I", .const "R", .func .pair [.metaVar ⟨2⟩,
      .func .pair [.metaVar ⟨1⟩, .func .exp [.metaVar ⟨6⟩, .metaVar ⟨5⟩]]]]]
  conclusions := [.ProtoFact .St_Bob_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
      .metaVar ⟨4⟩, .metaVar ⟨5⟩, .metaVar ⟨6⟩],
    .Out (.func .sign [.func .format [.const "0", .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨6⟩,
      .func .exp [.const "g", .metaVar ⟨5⟩]], .metaVar ⟨3⟩])]
  sideConditions := [.isFresh (.metaVar ⟨5⟩)]
def Bob_recvAndSend : GLawfulProtocolRule protocolSig := ⟨Bob_recvAndSendRule, .protocol, by rfl⟩

/-- `rule Bob_recv`, with `msgIn = format('1', A, B, 'g'^y, X)` and `key = X^y`:
`[ St_Bob_1(ridB, B, A, skB, skA, y, X), In(sign(msgIn, skA)) ]
--[ Commit('R', 'I', <A, B, key>), Secret(A, B, key) ]->
[ St_Bob_2(ridB, B, A, skB, skA, y, X) ]` -/
def Bob_recvRule : GProtocolRule protocolSig where
  name := "Bob_recv"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩]
  premises := [.ProtoFact .St_Bob_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
      .metaVar ⟨4⟩, .metaVar ⟨5⟩, .metaVar ⟨6⟩],
    .In (.func .sign [.func .format [.const "1", .metaVar ⟨2⟩, .metaVar ⟨1⟩,
      .func .exp [.const "g", .metaVar ⟨5⟩], .metaVar ⟨6⟩], .metaVar ⟨4⟩])]
  actions := [
    .ProtoAction .Commit [.const "R", .const "I", .func .pair [.metaVar ⟨2⟩,
      .func .pair [.metaVar ⟨1⟩, .func .exp [.metaVar ⟨6⟩, .metaVar ⟨5⟩]]]],
    .ProtoAction .Secret [.metaVar ⟨2⟩, .metaVar ⟨1⟩, .func .exp [.metaVar ⟨6⟩, .metaVar ⟨5⟩]]]
  conclusions := [.ProtoFact .St_Bob_2 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
    .metaVar ⟨4⟩, .metaVar ⟨5⟩, .metaVar ⟨6⟩]]
  sideConditions := []
def Bob_recv : GLawfulProtocolRule protocolSig := ⟨Bob_recvRule, .protocol, by rfl⟩

/-! ## The equations -/

/-- `extract(sign(m, k)) = m` -/
def extractAxiom : GLawfulRewriteRule protocolSig.toGTermSignature :=
  ⟨{ head := .extract, args := [.func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], rhs := .metaVar ⟨0⟩ },
    by rfl⟩

/-- The pattern `format(x1, x2, x3, x4, x5)`. -/
abbrev formatArgs : List protocolSig.GTermPattern :=
  [.func .format [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩]]

/-- `exᵢ(format(x1, x2, x3, x4, x5)) = xᵢ` -/
def ex1Axiom : GLawfulRewriteRule protocolSig.toGTermSignature :=
  ⟨{ head := .ex1, args := formatArgs, rhs := .metaVar ⟨0⟩ }, by rfl⟩
def ex2Axiom : GLawfulRewriteRule protocolSig.toGTermSignature :=
  ⟨{ head := .ex2, args := formatArgs, rhs := .metaVar ⟨1⟩ }, by rfl⟩
def ex3Axiom : GLawfulRewriteRule protocolSig.toGTermSignature :=
  ⟨{ head := .ex3, args := formatArgs, rhs := .metaVar ⟨2⟩ }, by rfl⟩
def ex4Axiom : GLawfulRewriteRule protocolSig.toGTermSignature :=
  ⟨{ head := .ex4, args := formatArgs, rhs := .metaVar ⟨3⟩ }, by rfl⟩
def ex5Axiom : GLawfulRewriteRule protocolSig.toGTermSignature :=
  ⟨{ head := .ex5, args := formatArgs, rhs := .metaVar ⟨4⟩ }, by rfl⟩

/-- Implicit pairing: `fst(<x, y>) = x`, `snd(<x, y>) = y`. -/
def fstAxiom : GLawfulRewriteRule protocolSig.toGTermSignature :=
  ⟨{ head := .fst, args := [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], rhs := .metaVar ⟨0⟩ },
    by rfl⟩
def sndAxiom : GLawfulRewriteRule protocolSig.toGTermSignature :=
  ⟨{ head := .snd, args := [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], rhs := .metaVar ⟨1⟩ },
    by rfl⟩

/-- The destructor equations, in the file's order. -/
def axioms : List (GLawfulRewriteRule protocolSig.toGTermSignature) :=
  [extractAxiom, ex1Axiom, ex2Axiom, ex3Axiom, ex4Axiom, ex5Axiom, fstAxiom, sndAxiom]

/-- The ground equation `verify(sign(m, k), pk(k)) = true`: `verify` and `true` stay
constructors, and it gives no deconstruction rule, as in Tamarin. -/
def verifyGroundAxiom : GRewriteRule protocolSig.toGTermSignature :=
  { head := .verify,
    args := [.func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func .pk [.metaVar ⟨1⟩]],
    rhs := .func .«true» [] }

def groundRules : GroundRules protocolSig.toGTermSignature where
  rules := [verifyGroundAxiom]
  rhs_ground := by decide
  heads_nodup := by decide
  args_freshFree := by decide

def destructors : DestructorRules protocolSig.toGTermSignature where
  rules := axioms.map (·.rule)
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

/-- The model's equations above the theory: the destructor equations and the ground one. -/
def equationRules : DestructorRules protocolSig.toGTermSignature :=
  destructors.addGround groundRules (by decide)

/-- The module's eight symbols, as this model names them. -/
def theorySymbols : Tamalean.Theories.DHModule.Symbols protocolSig.toGTermSignature :=
  ⟨.add, .neg, .zero, .mult, .one, .exp, .DH_neutral, .gmult, by decide⟩

/-- The symbols that get the theory-deconstruction rules: the module's eight. -/
def builtinSymbols : List Fun := [.add, .neg, .zero, .mult, .one, .exp, .DH_neutral, .gmult]

/-- **The model's theory**: the module, with the model's equations in one layer on top. -/
def rtheory : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors (Tamalean.Theories.DHModule.rtheory theorySymbols) equationRules
    (Tamalean.Theories.DHModule.rtheory_composable theorySymbols) ⟨by decide, by decide, by decide⟩

/-! ## The registry -/

/-- The protocol rules, in file order. -/
abbrev protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [Register_key, Corrupt_Ltk, Alice_init, Alice_send, Alice_recvAndSend, Bob_init,
    Bob_recvAndSend, Bob_recv]

/-- **The model**: the registry's attacker for the module and the model's equations, then the
protocol rules. -/
def registry : GRuleRegistry protocolSig where
  rules := defaultAttackerRules protocolSig axioms builtinSymbols ++ protocolRules
  theory := GTheory.ofRTheory rtheory
  constructorOnly := true
  constructorOnly_sound := fun _ =>
    Tamalean.Core.GRuleRegistry.rules_constructorOnly_of_default_protocol (by decide)

/-- What the model's theorems are about: all its equations, with the proof that the registry's
normalizer decides exactly them. -/
instance : ModuloTheory registry :=
  ModuloTheory.ofCarrier registry rtheory.equations _ rfl
    (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm) (fun _ => rfl) (fun _ => rfl)

/-- The registry is the default attacker followed by the protocol rules. -/
theorem registry_split :
    KnowledgeInvariant.ProtocolSplit registry axioms protocolRules builtinSymbols [] :=
  ⟨rfl, by decide +kernel⟩

theorem registry_facts : RegistryFacts registry := .ofSplit registry_split

instance registryEvidence : RegistryEvidence registry :=
  RegistryEvidence.ofSplit registry_split true (by decide +kernel)

theorem registryEvidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  RegistryEvidence.ofSplit_eq_ofChecks registry_split _ _

instance : FullAttackerDiagnostic registry where
  why := "the model is written by hand over the module of group elements over the ring of exponents, \
    and the bridge to the full attacker has no law for that theory"

record_registry registry

/-! ## The equational theory the statements mention -/

/-- **All the model's equations**: the module's (AC of `add`, `mult` and `gmult`, the ring's,
exponentiation's and the module's), the destructor equations and the ground equation. -/
abbrev dhmE : Normalization.Equations protocolSig.toGTermSignature := rtheory.equations

/-- **The registry's carrier is faithful to them**: two terms have the same normal form exactly
when they are equal modulo `dhmE`. -/
theorem registry_faithful :
    Normalization.IsNormalizingFor dhmE registry.theory.normTerm :=
  fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm

/-! ## The lemmas

The seven lemmas of `dh.spthy`, against the registry's attacker, over every trace, modulo
`dhmE`; the formulas are the reader's. -/

namespace Lemmas

/-- `lemma types [sources]: "All y m #i. IN_ALICE(y, m) @ i ==> (Ex #j. KU(y) @ j & j < i) |
(Ex #j. OUT_BOB(m) @ j)"`, over every trace. -/
abbrev typesFormula : TraceFormula protocolSig :=
  tamarinFormula All y m #i. IN_ALICE(y, m) @ #i
    ==> (Ex #j. KU(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j)

abbrev types : Prop := ModuloTheory.Holds registry typesFormula

/-- `lemma exec: exists-trace "Ex #i #j A B k. Commit('R', 'I', <A, B, k>)@i &
Commit('I', 'R', <A, B, k>)@j"` -/
abbrev execFormula : TraceFormula protocolSig :=
  .exT ⟨0⟩ <| .exT ⟨1⟩ <| .exM .msg ⟨0⟩ <| .exM .msg ⟨1⟩ <| .exM .msg ⟨2⟩ <| .and
    (.action (.ProtoAction .Commit [.const "R", .const "I",
      .func .pair [.metaVar ⟨0⟩, .func .pair [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]]) ⟨0⟩)
    (.action (.ProtoAction .Commit [.const "I", .const "R",
      .func .pair [.metaVar ⟨0⟩, .func .pair [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]]) ⟨1⟩)

abbrev exec : Prop := ModuloTheory.Sat registry execFormula

/-- `lemma ni_agreement_init: "All A B x #i. Commit('I', 'R', <A, B, x>)@i ==>
((Ex #j. Running('I', 'R', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l))"` -/
abbrev niAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula All A B x #i. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j) | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l)

abbrev ni_agreement_init : Prop := ModuloTheory.Holds registry niAgreementInitFormula

/-- `lemma i_agreement_init: "All A B x #i. Commit('I', 'R', <A, B, x>)@i ==>
(((Ex #j. Running('I', 'R', <A, B, x>)@j) & (All #ii. Commit('I', 'R', <A, B, x>)@ii ==> #i = #ii))
| (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l))"` -/
abbrev iAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula All A B x #i. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> (((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
          & (All #ii. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
        | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l)

abbrev i_agreement_init : Prop := ModuloTheory.Holds registry iAgreementInitFormula

/-- `lemma ni_agreement_resp: "All A B x #i. Commit('R', 'I', <A, B, x>)@i ==>
((Ex #j. Running('R', 'I', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l))"` -/
abbrev niAgreementRespFormula : TraceFormula protocolSig :=
  tamarinFormula All A B x #i. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> ((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j) | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l)

abbrev ni_agreement_resp : Prop := ModuloTheory.Holds registry niAgreementRespFormula

/-- `lemma i_agreement_resp`, as `i_agreement_init` with the roles swapped. -/
abbrev iAgreementRespFormula : TraceFormula protocolSig :=
  tamarinFormula All A B x #i. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> (((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
          & (All #ii. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
        | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l)

abbrev i_agreement_resp : Prop := ModuloTheory.Holds registry iAgreementRespFormula

/-- `lemma forward_secrecy: "All #i A B m. Secret(A, B, m)@i ==> ((not (Ex #j. K(m)@j)) |
(Ex #j. Corrupt(A)@j & j < i) | (Ex #j. Corrupt(B)@j & j < i))"` -/
abbrev forwardSecrecyFormula : TraceFormula protocolSig :=
  tamarinFormula All A B m #i. Secret(A, B, m) @ #i
    ==> ((not (Ex #j. K(m) @ #j)) | (Ex #j. Corrupt(A) @ #j & #j < #i))
      | (Ex #j. Corrupt(B) @ #j & #j < #i)

abbrev forward_secrecy : Prop := ModuloTheory.Holds registry forwardSecrecyFormula

end Lemmas

end Tamalean.Examples.DHModule
