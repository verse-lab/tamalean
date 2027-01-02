module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHModule.SumRestricted
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Examples.DHModule.Model
public import Tamalean.Test.Frontend.ModuleBuiltin
public import Tamalean.Test.Search.ModuleVariants
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHModule.SumRestricted
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.DHModule.Model
meta import Tamalean.Test.Frontend.ModuleBuiltin
meta import Tamalean.Test.Search.ModuleVariants
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The sum restriction on models over additive Diffie–Hellman

What the kernel checks here about the sum restriction (`DHModule.sumRestrictedB`):

* **each thing it asks is needed**: for each, a model that fails by it alone, the failing rule,
  and a witness of an attack on which the attacker learns a secret.  The attack takes a
  deconstruction at `add`, `neg` or `mult`, and its docstring says why every attack with normal
  constructions only takes one: leaving them out at the model would lose the attack;
* **which models pass**: the module's example, FbModSign, the model of `module_builtin.spthy`,
  ProductMask, and small models with the shapes of ElGamal, MQV and a vote; and which rules make
  FbMod fail;
* **the attacker's rules pass**, by their shape.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleSumRestricted

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
  Tamalean.Metatheory.Theories.DHModule

/-- `Ex s #i #j. Secret(s) @ #i & K(s) @ #j`, with `secret` for `Secret`: the attacker learns a
secret. -/
def leaks {Sig : GProtocolSignature} (secret : Sig.ActionSym) : TraceFormula Sig :=
  .exT ⟨0⟩ <| .exT ⟨1⟩ <| .exM .msg ⟨0⟩ <| .and
    (.action (.ProtoAction secret [.metaVar ⟨0⟩]) ⟨0⟩) (.action (.K (.metaVar ⟨0⟩)) ⟨1⟩)

/-! ## Each thing the check asks is needed -/

/-! ### A sum at an accessible position is ring-given -/

#guard_msgs in
tamarin_theory SumOut
builtins: diffie-hellman-additive
rule R: [Fr(~a), Fr(~b)] --[Secret(~a)]-> [Out(add(~a, ~b)), Out(~b)]
end

namespace SumOut

example : sumRestrictedB theorySymbols registry = false ∧
    unrestrictedSumRules theorySymbols registry = ["R"] := by decide +kernel

def a : protocolSig.GTerm := .fresh 0
def b : protocolSig.GTerm := .fresh 1
def ab : protocolSig.GTerm := .func Fun.add [a, b]

/-- The attacker takes `~b` off `add(~a, ~b)` by `d_add_0`, with the key `neg(~b)`; no other
deconstruction takes a summand off a received sum. -/
theorem leak : TraceFormula.Sat registry (leaks .Secret) := by
  witness Witness.ofNamed registry
    [("fr", [a]), ("fr", [b]), ("R", [a, b]), ("irecv", [ab]), ("irecv", [b]), ("coerce", [b]),
     ("ku_neg", [b]), ("d_add_0", [ab, .func Fun.neg [b]]), ("coerce", [a]), ("isend", [a])]

end SumOut

/-! ### The leaves of a sum are known, or have no fresh name -/

#guard_msgs in
tamarin_theory KeptLeaf
builtins: diffie-hellman-additive
rule Key: [Fr(~k)] --[Secret(~k)]-> [!Key(~k)]
rule Add: [!Key(k)] --> [Out(add(k, 'c'))]
end

namespace KeptLeaf

/-- `Add`'s premise `!Key(k)` keeps `k`, which the attacker does not know. -/
example : sumRestrictedB theorySymbols registry = false ∧
    unrestrictedSumRules theorySymbols registry = ["Add"] := by decide +kernel

def k : protocolSig.GTerm := .fresh 0
def c : protocolSig.GTerm := .const "c"
def kc : protocolSig.GTerm := .func Fun.add [k, c]

/-- The attacker takes `'c'` off `add(~k, 'c')` by `d_add_0`, with the key `neg('c')`.  `Add`
reads no input, since a summand the attacker sends could be `DH_zero`; no other step takes a
summand off a received sum. -/
theorem leak : TraceFormula.Sat registry (leaks .Secret) := by
  witness Witness.ofNamed registry
    [("fr", [k]), ("Key", [k]), ("Add", [k]), ("irecv", [kc]), ("pub", [c]), ("ku_neg", [c]),
     ("d_add_0", [kc, .func Fun.neg [c]]), ("coerce", [k]), ("isend", [k])]

end KeptLeaf

/-! ### The terms of `In` premises are known when every rule that sends them can build them

The frontend writes no rule that concludes an `In` fact but the attacker's `isend`, so the model
gets one by hand, as a rule of the attacker's role. -/

#guard_msgs in
tamarin_theory SendsIn
builtins: diffie-hellman-additive
rule Key: [Fr(~k)] --[Secret(~k)]-> [!Key(~k)]
rule Add: [In(x)] --> [Out(add(x, 'c'))]
end

namespace SendsIn

/-- `[!Key(x)] --> [In(x)]`: a rule that sends a key the attacker does not know. -/
private def inject : GLawfulProtocolRule protocolSig where
  rule :=
    { name := "Inject"
      params := [⟨0⟩]
      premises := [.ProtoFact .Key [.metaVar ⟨0⟩]]
      actions := []
      conclusions := [.In (.metaVar ⟨0⟩)] }
  role := .attacker

private def injecting : GRuleRegistry protocolSig where
  rules := registry.rules ++ [inject]
  constructorOnly := false
  constructorOnly_sound := fun h => absurd h Bool.false_ne_true

private instance : RegistryCarrier injecting := ⟨registry.theory⟩

/-- The model passes: `Add` reads the term it receives as known.  With `inject` it does not, so
`Add` fails. -/
example : sumRestrictedB theorySymbols registry = true ∧
    sendsKnownSum theorySymbols injecting = false ∧
    unrestrictedSumRules theorySymbols injecting = ["Add"] := by decide +kernel

def k : protocolSig.GTerm := .fresh 0
def c : protocolSig.GTerm := .const "c"
def kc : protocolSig.GTerm := .func Fun.add [k, c]

/-- `Inject` sends `~k`, `Add` returns `add(~k, 'c')`, and the attacker takes `'c'` off it by
`d_add_0`; no other deconstruction takes a summand off a received sum. -/
private theorem leak : TraceFormula.Sat injecting (leaks .Secret) := by
  witness Witness.ofNamed injecting
    [("fr", [k]), ("Key", [k]), ("Inject", [k]), ("Add", [k]), ("irecv", [kc]), ("pub", [c]),
     ("ku_neg", [c]), ("d_add_0", [kc, .func Fun.neg [c]]), ("coerce", [k]), ("isend", [k])]

end SendsIn

/-! ### A negation at an accessible position is ring-given -/

#guard_msgs in
tamarin_theory NegOut
builtins: diffie-hellman-additive
rule N: [Fr(~k)] --[Secret(~k)]-> [Out(-~k)]
end

namespace NegOut

example : sumRestrictedB theorySymbols registry = false ∧
    unrestrictedSumRules theorySymbols registry = ["N"] := by decide +kernel

def k : protocolSig.GTerm := .fresh 0
def nk : protocolSig.GTerm := .func Fun.neg [k]

/-- The attacker negates `neg(~k)` by `d_neg_0`, or `d_mult_0` with the key `neg(one)`; no normal
construction, and no deconstruction at `exp` or `gmult`, removes the negation. -/
theorem leak : TraceFormula.Sat registry (leaks .Secret) := by
  witness Witness.ofNamed registry
    [("fr", [k]), ("N", [k]), ("irecv", [nk]), ("d_neg_0", [nk]), ("coerce", [k]),
     ("isend", [k])]

end NegOut

/-! ### A product at an accessible position is ring-given, or of monomial-only factors

Four routes by which the attacker's input `x` and a secret meet in a product: an output, a state
fact that another rule outputs, a base (`x^e` is `x` at `e = one`, and `gmult(x, DH_neutral)` is
`x`), and a hash that another rule unwraps.  Each route carries ProductOut's attack. -/

#guard_msgs in
tamarin_theory ProductOut
builtins: diffie-hellman-additive
rule Key: [Fr(~k)] --[Secret(~k)]-> [!Key(~k)]
rule Mul: [!Key(k), In(x)] --[Q(x)]-> [Out(x * k)]
end

#guard_msgs in
tamarin_theory ProductState
builtins: diffie-hellman-additive
rule Key: [Fr(~k)] --[Secret(~k)]-> [!Key(~k)]
rule Mul: [!Key(k), In(x)] --[Q(x)]-> [St(x * k)]
rule Relay: [St(y)] --> [Out(y)]
end

#guard_msgs in
tamarin_theory ProductBase
builtins: diffie-hellman-additive
rule Key: [Fr(~k)] --[Secret(~k)]-> [!Key(~k)]
rule E: [!Key(k), In(<x, e>)] --[Q(x^e)]-> [Out(x^e * k)]
rule G: [!Key(k), In(x)] --[Q(x)]-> [Out(gmult(x, DH_neutral) * k)]
end

#guard_msgs in
tamarin_theory ProductHash
builtins: diffie-hellman-additive
functions: h/1
rule Key: [Fr(~k)] --[Secret(~k)]-> [!Key(~k)]
rule Mul: [!Key(k), In(x)] --[Q(x)]-> [Out(h(x * k))]
rule Unwrap: [In(h(z))] --> [Out(z)]
end

/-- Each fails by its rules that multiply the input with the key: an instance of `x`, of `x^e` or
of `gmult(x, DH_neutral)` may be a sum. -/
example : sumRestrictedB ProductOut.theorySymbols ProductOut.registry = false ∧
    unrestrictedSumRules ProductOut.theorySymbols ProductOut.registry = ["Mul"] ∧
    sumRestrictedB ProductState.theorySymbols ProductState.registry = false ∧
    unrestrictedSumRules ProductState.theorySymbols ProductState.registry = ["Mul"] ∧
    sumRestrictedB ProductBase.theorySymbols ProductBase.registry = false ∧
    unrestrictedSumRules ProductBase.theorySymbols ProductBase.registry = ["E", "G"] ∧
    sumRestrictedB ProductHash.theorySymbols ProductHash.registry = false ∧
    unrestrictedSumRules ProductHash.theorySymbols ProductHash.registry = ["Mul"] := by
  decide +kernel

namespace ProductOut

/-- `All x #i. Q(x) @ #i ==> not(mult(x, x) = one)`: the input is neither `one` nor `neg(one)`. -/
abbrev notUnit : TraceFormula protocolSig :=
  tamarinFormula All x #i. Q(x) @ #i ==> not (mult(x, x) = one())

def k : protocolSig.GTerm := .fresh 0
def a : protocolSig.GTerm := .const "a"
def one : protocolSig.GTerm := .func Fun.one []
def a1 : protocolSig.GTerm := .func Fun.add [a, one]
def ak : protocolSig.GTerm := .func Fun.mult [a, k]
def a1k : protocolSig.GTerm := .func Fun.add [ak, k]

/-- The attacker sends `'a'` and `add('a', one)`, and takes `'a' * ~k` off `add('a' * ~k, ~k)` by
`d_add_0`; with no unit input, no deconstruction at `mult`, `exp` or `gmult` isolates `~k`. -/
theorem leak : TraceFormula.Sat registry (TraceFormula.admitted [notUnit] (leaks .Secret)) := by
  witness Witness.ofNamed registry
    [("fr", [k]), ("Key", [k]), ("pub", [a]), ("isend", [a]), ("Mul", [k, a]), ("ku_one", []),
     ("ku_add", [a, one]), ("isend", [a1]), ("Mul", [k, a1]), ("irecv", [ak]), ("coerce", [ak]),
     ("ku_neg", [ak]), ("irecv", [a1k]), ("d_add_0", [a1k, .func Fun.neg [ak]]),
     ("coerce", [k]), ("isend", [k])]

end ProductOut

/-! ### Bases of exponentiations and arguments of `gmult` are read -/

#guard_msgs in
tamarin_theory SumBase
builtins: diffie-hellman-additive
rule E: [Fr(~a), Fr(~b)] --[Secret(~a)]-> [Out(add(~a, ~b)^neg(one)), Out(~b)]
rule G: [Fr(~a), Fr(~b)] --> [Out(gmult(add(~a, ~b), 'h')), Out(~b)]
end

namespace SumBase

example : sumRestrictedB theorySymbols registry = false ∧
    unrestrictedSumRules theorySymbols registry = ["E", "G"] := by decide +kernel

def a : protocolSig.GTerm := .fresh 0
def b : protocolSig.GTerm := .fresh 1
def ab : protocolSig.GTerm := .func Fun.add [a, b]
def minusOne : protocolSig.GTerm := .func Fun.neg [.func Fun.one []]
def power : protocolSig.GTerm := .func Fun.exp [ab, minusOne]

/-- The attacker raises `add(~a, ~b)^neg(one)` to `neg(one)` by `d_exp_0`, and takes `~b` off the
sum by `d_add_0`; no other deconstruction takes a summand off it. -/
theorem leak : TraceFormula.Sat registry (leaks .Secret) := by
  witness Witness.ofNamed registry
    [("fr", [a]), ("fr", [b]), ("E", [a, b]), ("irecv", [power]), ("ku_one", []),
     ("ku_neg", [.func Fun.one []]), ("d_exp_0", [power, minusOne]), ("irecv", [b]),
     ("coerce", [b]), ("ku_neg", [b]), ("d_add_0", [ab, .func Fun.neg [b]]), ("coerce", [a]),
     ("isend", [a])]

end SumBase

/-! ### A variable at an accessible position is kept by a premise, or of sort fresh or public

The model fails fresh names' check too, for the same reason, so it gets the criteria up to the
commutative criterion, with an info. -/

#guard_msgs (drop info) in
tamarin_theory Unwrap
builtins: diffie-hellman-additive
rule A: [Fr(~a)] --[Secret(~a)]-> [Out('g'^~a)]
rule B: [Fr(~b)] --> [Out('g'^~b), Out(~b)]
rule U: [In('g'^y)] --[Unwrapped(y)]-> [Out(y)]
end

namespace Unwrap

/-- `U`'s premise keeps `'g'^y`, not `y`; fresh names' check asks the same
(`FreshNames.constructOkB`). -/
example : sumRestrictedB theorySymbols registry = false ∧
    unrestrictedSumRules theorySymbols registry = ["U"] ∧
    FreshNames.constructOkB registry = false := by decide +kernel

/-- `All y #i. Unwrapped(y) @ #i ==> not(Ex #j. Secret(y) @ #j)`: `U` unwraps no secret. -/
abbrev notSecret : TraceFormula protocolSig :=
  tamarinFormula All y #i. Unwrapped(y) @ #i ==> not (Ex #j. Secret(y) @ #j)

def a : protocolSig.GTerm := .fresh 0
def b : protocolSig.GTerm := .fresh 1
def ab : protocolSig.GTerm := .func Fun.add [a, b]
def g (e : protocolSig.GTerm) : protocolSig.GTerm := .func Fun.exp [.const "g", e]

/-- `d_gmult_0` gives `'g'^add(~a, ~b)`, `U` unwraps the sum, and `d_add_0` takes `~b` off.  `U`
may not unwrap `~a`; any other exponent gives `~a` only by a step at `add`, `neg` or `mult`. -/
theorem leak :
    TraceFormula.Sat registry (TraceFormula.admitted [notSecret] (leaks .Secret)) := by
  witness Witness.ofNamed registry
    [("fr", [a]), ("A", [a]), ("fr", [b]), ("B", [b]), ("irecv", [g a]), ("irecv", [g b]),
     ("coerce", [g b]), ("d_gmult_0", [g a, g b]), ("coerce", [g ab]), ("isend", [g ab]),
     ("U", [ab]), ("irecv", [ab]), ("irecv", [b]), ("coerce", [b]), ("ku_neg", [b]),
     ("d_add_0", [ab, .func Fun.neg [b]]), ("coerce", [a]), ("isend", [a])]

end Unwrap

/-! ### Positions below symbols outside the module are accessible -/

#guard_msgs in
tamarin_theory SumPair
builtins: diffie-hellman-additive
rule P: [Fr(~a), Fr(~b)] --[Secret(~a)]-> [Out(<add(~a, ~b), ~b>)]
end

namespace SumPair

example : sumRestrictedB theorySymbols registry = false ∧
    unrestrictedSumRules theorySymbols registry = ["P"] := by decide +kernel

def a : protocolSig.GTerm := .fresh 0
def b : protocolSig.GTerm := .fresh 1
def ab : protocolSig.GTerm := .func Fun.add [a, b]
def pair : protocolSig.GTerm := .func Fun.pair [ab, b]

/-- The attacker takes the pair apart (`kd_fst`, `kd_snd`), and `~b` off the sum by `d_add_0`.
No other deconstruction takes a summand off a received sum. -/
theorem leak : TraceFormula.Sat registry (leaks .Secret) := by
  witness Witness.ofNamed registry
    [("fr", [a]), ("fr", [b]), ("P", [a, b]), ("irecv", [pair]), ("kd_fst", [ab, b]),
     ("kd_snd", [ab, b]), ("coerce", [b]), ("ku_neg", [b]),
     ("d_add_0", [ab, .func Fun.neg [b]]), ("coerce", [a]), ("isend", [a])]

end SumPair

#guard_msgs in
tamarin_theory SumHash
builtins: diffie-hellman-additive
functions: h/1
rule P: [Fr(~a), Fr(~b)] --[Secret(~a)]-> [Out(h(add(~a, ~b))), Out(~b)]
rule Unwrap: [In(h(z))] --> [Out(z)]
end

/-- `Unwrap`'s premise keeps `z` below `h`, so `Unwrap` passes, and `P` fails: `Unwrap` returns
the sum, as `fst` does for SumPair. -/
example : sumRestrictedB SumHash.theorySymbols SumHash.registry = false ∧
    unrestrictedSumRules SumHash.theorySymbols SumHash.registry = ["P"] := by decide +kernel

/-! ## The models that pass -/

/-- The module's example, FbModSign, the model of `module_builtin.spthy`, and ProductMask, which
multiplies secrets in an exponent. -/
example :
    unrestrictedSumRules Examples.DHModule.Dh.theorySymbols Examples.DHModule.Dh.registry = [] ∧
    unrestrictedSumRules Frontend.ModuleBuiltin.FbModSign.theorySymbols
      Frontend.ModuleBuiltin.FbModSign.registry = [] ∧
    unrestrictedSumRules Frontend.ModuleBuiltin.ModuleBuiltin.theorySymbols
      Frontend.ModuleBuiltin.ModuleBuiltin.registry = [] ∧
    unrestrictedSumRules Search.ModuleVariants.ProductMask.theorySymbols
      Search.ModuleVariants.ProductMask.registry = [] := by
  decide +kernel

/-- **The attacker's rules pass**, by their shape, even with the terms of `In` premises unknown:
the example's 37, its constructions, its destructions and the module's deconstructions. -/
example : (Examples.DHModule.Dh.registry.rules.filter (decide <| ·.role = .attacker)).length = 37 ∧
    (Examples.DHModule.Dh.registry.rules.filter fun lr => decide (lr.role = .attacker) &&
      !sumRestricted Examples.DHModule.Dh.theorySymbols
        Examples.DHModule.Dh.registry.theory.argwiseAt false lr.rule).isEmpty := by
  decide +kernel

#guard_msgs in
tamarin_theory ElGamalShape
builtins: diffie-hellman-additive
rule Key: [Fr(~x)] --> [!SKey($A, ~x), !PubKey($A, 'g'^~x), Out('g'^~x)]
rule Enc: [!PubKey(A, pka), Fr(~y), Fr(~m)] --[Secret('g'^~m)]->
  [Out(<'g'^~y, gmult('g'^~m, pka^~y)>)]
rule Dec: [!SKey(A, ska), In(<c1, c2>)] --[Received(gmult(c2, c1^neg(ska)))]->
  [St(gmult(c2, c1^neg(ska)))]
end

#guard_msgs in
tamarin_theory MQVShape
builtins: diffie-hellman-additive, symmetric-encryption
functions: mu/1
rule Key: [Fr(~x)] --> [!Ltk($A, ~x), !Pk($A, 'g'^~x), Out('g'^~x)]
rule Resp: [!Ltk(B, ~skr), !Pk(I, 'g'^ski), In('g'^ei), Fr(~er), Fr(~m)] --[Secret(~m)]->
  [Out('g'^~er), Out(senc(~m, gmult('g'^ei, ('g'^ski)^mu('g'^ei))^add(~er, ~skr * mu('g'^~er))))]
end

#guard_msgs in
tamarin_theory VoteShape
builtins: diffie-hellman-additive
rule Share: [Fr(~s)] --> [!Trustee('g'^~s), Out('g'^~s)]
rule Tally: [!Trustee(d1), !Trustee(d2), In(c)] --[Tallied(gmult(d1, d2)^neg(one))]->
  [Out(gmult(c, gmult(d1, d2)^neg(one)))]
end

#guard_msgs in
tamarin_theory Given
builtins: diffie-hellman-additive
functions: h/1
rule Add: [In(x), In(y)] --> [Out(add(x, y))]
rule Mul: [Fr(~a), Fr(~b)] -->
  [Out(~a * ~b * one), Out(h(~a) * 'g'^~b * DH_neutral), Out((~a * ~b)^~b * ~a)]
end

/-- The ElGamal, MQV and vote shapes put `neg`, `add` and `mult` in exponents, which are not read;
`Given` sums terms the attacker sent and multiplies monomial-only factors, one with a product in
its base. -/
example : unrestrictedSumRules ElGamalShape.theorySymbols ElGamalShape.registry = [] ∧
    unrestrictedSumRules MQVShape.theorySymbols MQVShape.registry = [] ∧
    unrestrictedSumRules VoteShape.theorySymbols VoteShape.registry = [] ∧
    unrestrictedSumRules Given.theorySymbols Given.registry = [] := by
  decide +kernel

/-- **FbMod fails by `Neg` and `Prec`**, as written: `Neg` outputs a sum and a negation of a
secret, and `Prec` the negated product `-~x * ~y` of secrets. -/
example : unrestrictedSumRules Frontend.ModuleBuiltin.FbMod.theorySymbols
    Frontend.ModuleBuiltin.FbMod.registry = ["Neg", "Prec"] := by
  decide +kernel

end Tamalean.Test.Theories.DHModuleSumRestricted
