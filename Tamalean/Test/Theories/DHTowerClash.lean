module

public import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Model
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Diffie–Hellman: a tower of exponentiations over a name is apart from other heads

`exp(b, e)` with `b` a name or a constant normalizes to `b` (where `e` is `one`) or to an
exponentiation of `b`, and so does a tower `(b^e₁)^e₂` (`SymbolNormalizer.towerHead_sound`): never a
signature, a `format`, a pair or another name.  The rewrite theory records `exp` as a tower head
(`RTheory.towerHead`), the layer of the model's destructor and ground equations keeps it, and the clash test of
its carrier separates such a tower from those terms (`GTermPattern.towerApart`), with a proof.
Tamarin's unification modulo the theory has no unifier there either.

What is checked here:

* **the clash test** of the signed Diffie–Hellman model's carrier, by the kernel: `'g'^?0` and
  `('g'^?0)^?1` clash with a signature, a `format`, a pair, `DH_neutral`, another constant, a
  fresh name and a tower over another atom, and below a pair; not with what they may equal
  (`'g'`, another tower over `'g'`, a metavariable, a product, an inverse, an application of a
  destructor), and not where the base is a metavariable;
* **the cases of a chain step** after `d_exp_0` on `'g'^?10`: the chain from `KD(('g'^?10)^?11)`
  to a `KD` premise of a signature or a pair neither ends there nor takes a step of a destructor
  rule (`kd_extract`, `kd_ex1` to `kd_ex5`, `kd_fst`, `kd_snd`), which it did when the test could
  not tell the two apart; only the deconstructions at the group's symbols are left, which normal
  deduction closes.  Toward a premise whose term is a metavariable the chain may still end;
* the axioms of the soundness theorems.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHTowerClash

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Examples.DH

abbrev G := Dh.protocolSig
abbrev P := G.GTermPattern
abbrev T := Dh.registry.theory

private def mv (n : Nat) : P := .metaVar ⟨n⟩
private def g : P := .const "g"
private def expP (b e : P) : P := .func Dh.Fun.exp [b, e]
private def signP (m k : P) : P := .func Dh.Fun.sign [m, k]
private def pairP (a b : P) : P := .func Dh.Fun.pair [a, b]
private def formatP : P := .func Dh.Fun.format [mv 2, mv 3, mv 4, mv 5, mv 6]

/-! ## The clash test -/

/-- **A tower over `'g'` is apart from other heads and other names**, either way round. -/
example : ∀ p ∈ [expP g (mv 0), expP (expP g (mv 0)) (mv 1)],
    ∀ q ∈ [signP (mv 2) (mv 3), formatP, pairP (mv 2) (mv 3), .func Dh.Fun.DH_neutral [],
      .const "h", .fresh 7, expP (.fresh 7) (mv 8), expP (expP (.const "h") (mv 8)) (mv 9)],
    T.clashTerm p q = true ∧ T.clashTerm q p = true := by decide +kernel

/-- **Below a pair too**, where the carrier is argument-wise. -/
example : T.clashTerm (pairP (mv 0) (expP g (mv 1))) (pairP (mv 2) (signP (mv 3) (mv 4))) = true :=
  by decide +kernel

/-- **Not with what it may equal**: `'g'` itself (the exponent `one`), another tower over `'g'`, a
metavariable, a product or an inverse (the theory's own symbols), an application of a destructor
(`fst(?5)`, `extract(?5)`, which may normalize to anything). -/
example : ∀ q ∈ [g, expP g (mv 5), expP (expP g (mv 5)) (mv 6), mv 5,
      .func Dh.Fun.mult [mv 5, mv 6], .func Dh.Fun.inv [mv 5], .func Dh.Fun.fst [mv 5], .func Dh.Fun.extract [mv 5]],
    T.clashTerm (expP g (mv 0)) q = false := by decide +kernel

/-- **Nor where the base is a metavariable**: `?0^?1` is a signature where `?1` is `one`. -/
example : T.clashTerm (expP (mv 0) (mv 1)) (signP (mv 2) (mv 3)) = false := by decide +kernel

/-! ## The cases of a chain step after `d_exp_0` -/

private def dExp0 : GLawfulProtocolRule G :=
  (Dh.registry.rules.find? (·.rule.name == "d_exp_0")).getD (AttackerRules.coerce G)

/-- The chain from the conclusion of `d_exp_0` on `'g'^?10` at `#2`, `KD(('g'^?10)^?11)`, to the
`KD` premise of a `coerce` at `#1` whose term is `q`. -/
private def afterExp (q : P) : Ctx G :=
  [.chain ⟨2⟩ 0 ⟨1⟩ 0, .node ⟨2⟩ ⟨dExp0, [expP g (mv 10), mv 11]⟩,
    .node ⟨1⟩ ⟨AttackerRules.coerce G, [q]⟩]

/-- The cases of the chain's next step: `end` for the edge to the premise, else the rule of the
step at the new slot `#3`. -/
private def stepCases (q : P) : Option (List String) :=
  (checkChainStepAtReduction Dh.registry ⟨20, 3⟩ (afterExp q) ⟨2⟩ 0 ⟨1⟩ 0).map fun cs =>
    cs.map fun (_, c) => ((nodesAt c ⟨3⟩).head?.map (·.rule.rule.name)).getD "end"

-- **Toward a signature or a pair: no end and no destructor step**, only the group's
-- deconstructions
#guard stepCases (signP (mv 12) (mv 13)) ==
  some ["d_exp_0", "d_exp_1", "d_mult_0", "d_mult_1", "d_inv_0"]
#guard stepCases (pairP (mv 12) (mv 13)) ==
  some ["d_exp_0", "d_exp_1", "d_mult_0", "d_mult_1", "d_inv_0"]
-- toward a metavariable the chain may end
#guard stepCases (mv 12) ==
  some ["end", "d_exp_0", "d_exp_1", "d_mult_0", "d_mult_1", "d_inv_0"]

/-! ## Axioms -/

/--
info: 'Tamalean.Spec.GTermPattern.towerApart_sound' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms GTermPattern.towerApart_sound

/--
info: 'Tamalean.Metatheory.Theories.SymbolNormalizer.towerHead_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.SymbolNormalizer.towerHead_sound

end Tamalean.Test.Theories.DHTowerClash
