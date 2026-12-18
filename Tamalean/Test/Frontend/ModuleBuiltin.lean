module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHModule
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHModule
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The builtin `diffie-hellman-additive`

A small model over the module of group elements over the ring of exponents, with symmetric
encryption on top, written in the `tamarin_theory` language:

* **The symbols.**  `add(…)`, `-`, `DH_zero`, `*`, `one` (or `1`) for the ring of exponents, `^` for
  exponentiation, `·` for the product of group elements and `DH_neutral` for its unit; `neg(…)`
  and `gmult(…)` are the application spellings of `-` and `·`.  The addition has no infix
  operator: `+` is multiset union.  The examples check how they parse and what they normalize to.
* **The carrier** is the module with the destructor equations on top (`RTheory.withDestructors`):
  a ciphertext under `'g'^add(x, y)` decrypts with `'g'^x · 'g'^y`, and under `('g'^x)^y` with
  `('g'^y)^x`, but not with `'g'^x · 'g'^y`.
* **What the model gets**: the theory-deconstruction rules for the eight symbols, the sources of
  the exposure analysis over every trace, its table's exempt slice of the redundancy criteria (the
  frontend says why in an info) and the bridge from the textbook attacker, with the module's law
  of the swap of stuck terms and normal construction's requirements, declared for the bridge
  alone.  An exists-trace lemma, that the attacker learns a message encrypted under
  `'g'^add(~x, ~y)` from the two shares, stated against the textbook attacker, is proved by
  `witness`: the attacker multiplies the shares and decrypts.
* **The rejections**: the module's operators without the builtin, `+` under the module (it is
  multiset union), `exp(…)` written as an application, a symbol of the module in an equation,
  and the module with another equational builtin, `multiset` among them.
* **The `.spthy` reader** reads the builtin too, with `add(…)`, `neg(…)` and `gmult(…)`.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
open Tamalean.Spec

namespace Tamalean.Test.Frontend.ModuleBuiltin

/-- The normal forms of a generated rule's output terms, with metavariable `k` instantiated to the
fresh name `k`. -/
def nfOuts {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (T : GTheory Sig) (r : GProtocolRule Sig) :
    List Sig.GTerm :=
  r.conclusions.filterMap fun
    | .Out t => some (T.normTerm (t.eval fun m => .fresh m.val))
    | _ => none

/--
info: tamarin_theory: `registry` is over `diffie-hellman-additive` whose theory at `add`, `neg`, `DH_zero`, `mult`, `one`, `exp`, `DH_neutral`, `gmult` passes none of the kernel's checks (non-cancelling, cancelling, group, extracting), as `Tamalean.Spec.Theories.DHModule.theory`'s table parts say (`TableParts`): its entries at `gmult` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the first argument of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs in
tamarin_theory FbMod
builtins: diffie-hellman-additive, symmetric-encryption
rule Shares: [Fr(~x), Fr(~y), Fr(~m)] --[Secret(~m)]->
  [Out(senc(~m, 'g'^add(~x, ~y))), Out('g'^~x), Out('g'^~y)]
rule Sum: [Fr(~x), Fr(~y)] --> [Out('g'^~x · 'g'^~y), Out('g'^add(~y, ~x)), Out(gmult('g'^~y, 'g'^~x))]
rule Key: [Fr(~x), Fr(~y)] --> [Out(('g'^~x)^~y), Out(('g'^~y)^~x), Out('g'^(~x * ~y))]
rule Neg: [Fr(~x)] --> [Out(add(~x, -~x)), Out(add(~x, neg(~x))), Out(DH_zero), Out(-(-~x)), Out(~x)]
rule Unit: [Fr(~x)] --> [Out('g'^(~x * 1)), Out('g'^(~x * one)), Out('g'^~x), Out('g'^DH_zero), Out(DH_neutral)]
rule Dist: [Fr(~x)] --> [Out(('g' · 'h')^~x), Out('g'^~x · 'h'^~x)]
rule Prec: [Fr(~x), Fr(~y)] --> [Out(-~x * ~y), Out('g'^~x · 'h'^~y * ~x)]
end

namespace FbMod

/-! ## The signature, the carrier and the attacker -/

/-- The module's eight symbols come right after pairing's, in the order of its declarations. -/
example : (protocolSig.funSymbols.drop 3).take 8 =
    [Fun.add, Fun.neg, Fun.DH_zero, Fun.mult, Fun.one, Fun.exp, Fun.DH_neutral, Fun.gmult] := by
  decide +kernel

example : theorySymbols = ⟨Fun.add, Fun.neg, Fun.DH_zero, Fun.mult, Fun.one, Fun.exp,
    Fun.DH_neutral, Fun.gmult, by decide +kernel, by decide +kernel⟩ := rfl

/-- The module's additive zero is written `DH_zero`, which names its symbol too, and `zero` names
none of the model's symbols: the module's zero does not clash with xor's `zero`. -/
example : protocolSig.funName Fun.DH_zero = "DH_zero" ∧
    (protocolSig.funSymbols.map protocolSig.funName).contains "zero" = false := by decide

/-- The carrier: the module with the destructor equations on top. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl

example : rtheory.equations =
    (Tamalean.Metatheory.Theories.NormalizedEquationalTheory.rtheory theorySymbols).equations ++
      destructors.equations := rfl

example : axioms.map (·.rule) = [fstAxiom, sndAxiom, sdecAxiom] := rfl

/-- The statements' equations rename back to the model's. -/
example : model.equations = (ModuloTheory.equations registry).rename
    (Tamalean.Metatheory.SymbolRenaming.ofNumbered symbols).fn := by
  show _ = (Tamalean.Metatheory.SplitAttacker.equations images).rename _
  rw [← Tamalean.Metatheory.SplitAttacker.equations_map_rename, ← images_eq,
    Tamalean.Metatheory.SplitAttacker.equations_images]
  rfl

/-- The attacker deconstructs every symbol of the module at every position, as for
`diffie-hellman` (Tamarin's `d_exp` and its counterparts); the 0-ary ones have none. -/
example : (AttackerRules.kdTheoryRules protocolSig builtinSymbols).map (·.rule.name) =
    ["d_add_0", "d_add_1", "d_neg_0", "d_mult_0", "d_mult_1", "d_exp_0", "d_exp_1",
      "d_gmult_0", "d_gmult_1"] := by decide

/-- The sources over every trace are the exposure analysis's: of fresh names, then of the protocol
symbols. -/
example : Refutation.Checker.DefaultGraphSources.sources (registry := registry) =
    [registry_exposureGraphSource] ++ registry_headSources := rfl

/-! The model has the bridge from the textbook attacker: the requirements of the swap of stuck
terms read the module's law and normal construction's requirements, which the frontend declares
for the bridge alone, since the model's criteria (its table's exempt slice) do not bring them. -/

example : TextbookRequirements registry := inferInstance

example : HasRedundancyCriteria registry := inferInstance

example : registryTextbook.requirements = registryDestructorConstructions := rfl

example : NormalConstruction.Requirements registry := registryNormalConstruction

/-! The laws of the carrier the completeness proofs read, where they elaborate (`emitCarrierLaws`):
the shape law, genericity and that it keeps names.  The carrier's table of the ring's product `*`
has cases whose normal-form patterns are sums and negations, at which the carrier has no table, so
the frontend proves none of the laws of its tables. -/

example : Refutation.Search.SearchFacts registry := registry_searchFacts
example : Normalization.Generic registry.theory.normTerm := registry_generic
example : GTheory.NamesKept registry.theory := registry_namesKept

/-- error: Unknown identifier `registry_tableLaws` -/
#guard_msgs in
example : Refutation.Search.TableLaws registry := registry_tableLaws
/-- error: Unknown identifier `registry_tableHeadsTabled` -/
#guard_msgs in
example : GTheory.TableHeadsTabled registry.theory := registry_tableHeadsTabled

/-- The carrier's tables of variants: the ring's product, with twelve cases, the group's product
`·`, with ten, and the action `^`, with seven. -/
example : registry.theory.variants.map (fun V => (V.sym, V.arity, V.cases.length)) =
    [(Fun.mult, 2, 12), (Fun.gmult, 2, 10), (Fun.exp, 2, 7)] := by decide +kernel

/-! ## What the terms parse to and normalize to -/

/-- `-x * y` is `(-x) * y`, and `·` and `*` bind at one level, left-associative. -/
example : PrecRule.conclusions =
    [.Out (.func Fun.mult [.func Fun.neg [.metaVar ⟨0⟩], .metaVar ⟨1⟩]),
     .Out (.func Fun.mult [.func Fun.gmult [.func Fun.exp [.const "g", .metaVar ⟨0⟩],
        .func Fun.exp [.const "h", .metaVar ⟨1⟩]], .metaVar ⟨0⟩])] := by decide

/-- The product of two shares is the power of the sum: `'g'^x · 'g'^y`, `'g'^add(y, x)` and
`gmult('g'^y, 'g'^x)` are one term. -/
example : (nfOuts registry.theory SumRule).eraseDups.length = 1 := by decide +kernel

/-- `('g'^x)^y`, `('g'^y)^x` and `'g'^(x * y)` are one term… -/
example : (nfOuts registry.theory KeyRule).eraseDups.length = 1 := by decide +kernel

/-- …which is not the product of the shares. -/
example : nfOuts registry.theory KeyRule ≠ nfOuts registry.theory SumRule := by decide +kernel

/-- `add(x, -x)`, `add(x, neg(x))` and `DH_zero` are one term, and so are `-(-x)` and `x`. -/
example : nfOuts registry.theory NegRule =
    [.func Fun.DH_zero [], .func Fun.DH_zero [], .func Fun.DH_zero [], .fresh 0, .fresh 0] := by
  decide +kernel

/-- `1` and `one` are the unit of `*`, and `'g'^DH_zero` is `DH_neutral`. -/
example : nfOuts registry.theory UnitRule =
    [.func Fun.exp [.const "g", .fresh 0], .func Fun.exp [.const "g", .fresh 0],
      .func Fun.exp [.const "g", .fresh 0], .func Fun.DH_neutral [], .func Fun.DH_neutral []] := by
  decide +kernel

/-- The exponent distributes over the product: `('g' · 'h')^x = 'g'^x · 'h'^x`. -/
example : (nfOuts registry.theory DistRule).eraseDups.length = 1 := by decide +kernel

/-! ## The destructor equation on top of the module -/

/-- Shares' ciphertext, Sum's and Key's keys. -/
def cipher : protocolSig.GTerm := (nfOuts registry.theory SharesRule).headD (.const "")
def shareProduct : protocolSig.GTerm := (nfOuts registry.theory SumRule).headD (.const "")
def dhKey : protocolSig.GTerm := (nfOuts registry.theory KeyRule).headD (.const "")

/-- **A ciphertext under `'g'^add(x, y)` decrypts with `'g'^x · 'g'^y`.** -/
example : registry.theory.normTerm (.func Fun.sdec [cipher, shareProduct]) = .fresh 2 := by
  decide +kernel

/-- …and not with the Diffie–Hellman key `'g'^(x * y)`: the application stays. -/
example : registry.theory.normTerm (.func Fun.sdec [cipher, dhKey]) ≠ .fresh 2 := by decide +kernel

/-! ## A lemma: the attacker decrypts with the product of the shares -/

def x : protocolSig.GTerm := .fresh 0
def y : protocolSig.GTerm := .fresh 1
def m : protocolSig.GTerm := .fresh 2
def gx : protocolSig.GTerm := .func Fun.exp [.const "g", x]
def gy : protocolSig.GTerm := .func Fun.exp [.const "g", y]
def key : protocolSig.GTerm := .func Fun.exp [.const "g", .func Fun.add [x, y]]
def c : protocolSig.GTerm := .func Fun.senc [m, key]

/-- The attacker receives the ciphertext and the shares, multiplies the shares (`ku_gmult`), which
gives the key `'g'^add(~x, ~y)` modulo the module, decrypts (`kd_sdec`) and sends the message. -/
def attack : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [x]), ("fr", [y]), ("fr", [m]), ("Shares", [x, y, m]),
   ("irecv", [gx]), ("coerce", [gx]), ("irecv", [gy]), ("coerce", [gy]),
   ("ku_gmult", [gx, gy]), ("irecv", [c]), ("kd_sdec", [m, key]), ("coerce", [m]),
   ("isend", [m])]

/-- `exists-trace "Ex m #i #j. Secret(m) @ i & K(m) @ j"`, by `attack`. -/
theorem learns : ModuloTheory.Sat registry.textbook
    (.exT ⟨0⟩ <| .exT ⟨1⟩ <| .exM .msg ⟨0⟩ <| .and
      (.action (.ProtoAction .Secret [.metaVar ⟨0⟩]) ⟨0⟩) (.action (.K (.metaVar ⟨0⟩)) ⟨1⟩)) := by
  witness attack

end FbMod

/-! ## The ground equations' path

With `signing`, the model has a ground equation, and the frontend's path for it
(`emitGroundModel`) is taken: the same info, and the module with all the model's equations on
top. -/

/--
info: tamarin_theory: `registry` is over `diffie-hellman-additive` whose theory at `add`, `neg`, `DH_zero`, `mult`, `one`, `exp`, `DH_neutral`, `gmult` passes none of the kernel's checks (non-cancelling, cancelling, group, extracting), as `Tamalean.Spec.Theories.DHModule.theory`'s table parts say (`TableParts`): its entries at `gmult` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the first argument of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs in
tamarin_theory FbModSign
builtins: diffie-hellman-additive, signing
rule Sign: [Fr(~k), Fr(~x), Fr(~y)] --> [Out(sign('g'^~x · 'g'^~y, ~k)), Out(pk(~k))]
end

example : FbModSign.rtheory.equations =
    (Tamalean.Metatheory.Theories.NormalizedEquationalTheory.rtheory
      FbModSign.theorySymbols).equations ++ FbModSign.equationRules.equations := rfl

example : Refutation.Checker.DefaultGraphSources.sources (registry := FbModSign.registry) =
    [FbModSign.registry_exposureGraphSource] ++ FbModSign.registry_headSources := rfl

/-- The bridge from the textbook attacker, with the module's law for a layer with ground
equations. -/
example : TextbookRequirements FbModSign.registry := inferInstance

/-- The alien-head law holds through the layer with the ground equation: a signature is no normal
form of an exponentiation of names, so the leaf closer closes the equation of the two. -/
example : FbModSign.registry.theory.alienOpaque FbModSign.Fun.exp = false ∧
    Refutation.Checker.sortedClash FbModSign.registry
      [.termCondition (.isFresh (.metaVar ⟨1⟩)), .termCondition (.isFresh (.metaVar ⟨2⟩)),
        .eqTerm (.func FbModSign.Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨3⟩])
          (.func FbModSign.Fun.exp [.metaVar ⟨1⟩, .metaVar ⟨2⟩])] = true := by
  decide +kernel

/-! ## Rejections -/

/--
error: tamarin_theory: infix `·` needs `builtins: diffie-hellman-additive`
-/
#guard_msgs in
tamarin_theory FbErrGmult
builtins: diffie-hellman
rule A: [Fr(~x)] --> [Out('g'^~x · 'g')]
end

/--
error: tamarin_theory: prefix `-` needs `builtins: diffie-hellman-additive`
-/
#guard_msgs in
tamarin_theory FbErrNeg
builtins: diffie-hellman
rule A: [Fr(~x)] --> [Out('g'^(-~x))]
end

/--
error: tamarin_theory: infix `+` needs `builtins: multiset`
-/
#guard_msgs in
tamarin_theory FbErrPlus
builtins: diffie-hellman
rule A: [Fr(~x), Fr(~y)] --> [Out(~x + ~y)]
end

/-! `+` is multiset union, also under the module, whose addition is `add(a, b)`. -/

/--
error: tamarin_theory: infix `+` is multiset union and needs `builtins: multiset`; under `builtins: diffie-hellman-additive` the addition of exponents is written `add(a, b)`
-/
#guard_msgs in
tamarin_theory FbErrPlusModule
builtins: diffie-hellman-additive
rule A: [Fr(~x), Fr(~y)] --> [Out('g'^(~x + ~y))]
end

/--
error: tamarin_theory: `exp(…)` is not Tamarin syntax under this builtin; write it infix with `^`
-/
#guard_msgs in
tamarin_theory FbErrExpApp
builtins: diffie-hellman-additive
rule A: [Fr(~x)] --> [Out(exp('g', ~x))]
end

/--
error: tamarin_theory: `gmult` is a symbol of builtin `diffie-hellman-additive` and occurs in an equation of the model's own theory; theories may share constructors, but not a symbol that one of them defines
-/
#guard_msgs in
tamarin_theory FbErrEq
builtins: diffie-hellman-additive
functions: f/1
equations: f(gmult(x, y)) = x
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
warning: tamarin_theory: `gmult` in an equation is read as a variable, but `gmult/2` is a function symbol; rename the variable, or apply the symbol as `gmult(…)`
---
info: tamarin_theory: `registry` is over `diffie-hellman-additive` whose theory at `add`, `neg`, `DH_zero`, `mult`, `one`, `exp`, `DH_neutral`, `gmult` passes none of the kernel's checks (non-cancelling, cancelling, group, extracting), as `Tamalean.Spec.Theories.DHModule.theory`'s table parts say (`TableParts`): its entries at `gmult` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the first argument of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs in
tamarin_theory FbWarnBareSymbol
builtins: diffie-hellman-additive
functions: f/2
equations: f(gmult, y) = y
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: builtin `diffie-hellman-additive` cannot be combined with `builtins: diffie-hellman`: at most one equational theory per model (combining their certificates is future work)
-/
#guard_msgs in
tamarin_theory FbErrTwo
builtins: diffie-hellman, diffie-hellman-additive
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: builtin `diffie-hellman-additive` cannot be combined with `builtins: multiset`: at most one equational theory per model (combining their certificates is future work)
-/
#guard_msgs in
tamarin_theory FbErrMset
builtins: multiset, diffie-hellman-additive
rule A: [Fr(~x)] --> [Out(~x)]
end

-- The builtin is named `diffie-hellman-additive`; the old name is not read.
/--
error: tamarin_theory: unsupported builtin `diffie-hellman-module` (supported: hashing, symmetric-encryption, asymmetric-encryption, signing, revealing-signing, diffie-hellman, xor, multiset, diffie-hellman-additive, additive-homomorphic-encryption)
-/
#guard_msgs in
tamarin_theory FbErrName
builtins: diffie-hellman-module
rule A: [Fr(~x)] --> [Out(~x)]
end

/-! ## The `.spthy` reader

`spthy/module_builtin.spthy` writes the builtin as a `.spthy` file does: `add(…)`, `neg(…)`
and `gmult(…)` as applications.  Tamarin does not load it, since the builtin is not
Tamarin's. -/

/--
info: tamarin_theory: `registry` is over `diffie-hellman-additive` whose theory at `add`, `neg`, `DH_zero`, `mult`, `one`, `exp`, `DH_neutral`, `gmult` passes none of the kernel's checks (non-cancelling, cancelling, group, extracting), as `Tamalean.Spec.Theories.DHModule.theory`'s table parts say (`TableParts`): its entries at `gmult` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the first argument of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/module_builtin.spthy"

example : (nfOuts ModuleBuiltin.registry.theory ModuleBuiltin.SumRule).eraseDups.length = 1 := by
  decide +kernel

example : TextbookRequirements ModuleBuiltin.registry := inferInstance

end Tamalean.Test.Frontend.ModuleBuiltin
