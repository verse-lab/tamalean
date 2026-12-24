module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The builtin `additive-homomorphic-encryption`

* **The symbols**, as applications only: `henc`, `hdec`, `hpk`, the ciphertext group `hadd`,
  `hneg`, `hzero` and the plaintext group `padd`, `pneg`, `pzero`.
* **The normal form**: the derived laws `henc(pzero, k) = hzero`,
  `hneg(henc(x, k)) = henc(pneg(x), k)` and `hdec(hzero, s) = pzero`, decryption of a sum, and
  two terms that stay apart.
* **What the model gets**: as over `diffie-hellman-additive`, no redundancy criteria (the frontend
  says so in an info), the sources of the exposure analysis, and the bridge from the textbook
  attacker.
* **The rejections**: a symbol of the theory in an equation, and a second equational builtin.
* **The `.spthy` reader** reads the builtin, and `certify_all_traces` proves the file's lemma.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
open Tamalean.Spec

namespace Tamalean.Test.Frontend.HomomorphicBuiltin

/--
info: tamarin_theory: `registry` is over `additive-homomorphic-encryption`, for which no redundancy criteria are proved: it is declared without criteria, so `certify` refuses its lemmas, and `certify_all_traces` proves them over every trace, with the sources of the exposure analysis.  Its carrier has no tables of variants at the theory's symbols: the search splits no equation at them, and compares normal forms once both sides are closed.
-/
#guard_msgs in
tamarin_theory He
builtins: additive-homomorphic-encryption, symmetric-encryption
rule Setup: [Fr(~s)] --> [!Key(~s), Out(hpk(~s))]
rule Cast: [!Key(s), Fr(~v), Fr(~m)] --> [Out(henc(~v, hpk(s))), Out(senc(~m, hdec(hzero, s)))]
rule Units: [] --> [Out(hzero), Out(pzero)]
end

namespace He

/-! ## The signature, the carrier and the attacker -/

/-- The theory's nine symbols come first, in the order of its `Symbols`. -/
example : protocolSig.funSymbols.take 9 =
    [.henc, .hdec, .hpk, .hadd, .hneg, .hzero, .padd, .pneg, .pzero] := rfl

example : theorySymbols =
    ⟨.henc, .hdec, .hpk, .hadd, .hneg, .hzero, .padd, .pneg, .pzero, by decide, by decide⟩ := rfl

/-- `hzero` and `pzero` are constants, not rule variables. -/
example : UnitsRule.conclusions = [.Out (.func .hzero []), .Out (.func .pzero [])] := rfl

/-- The carrier: the theory with the destructor equations on top. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl

example : rtheory.equations =
    (Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption.rtheory theorySymbols).equations ++
      destructors.equations := rfl

/-- The attacker deconstructs every symbol of the theory at every position; the 0-ary ones have
none. -/
example : (AttackerRules.kdTheoryRules protocolSig builtinSymbols).map (·.rule.name) =
    ["d_henc_0", "d_henc_1", "d_hdec_0", "d_hdec_1", "d_hpk_0", "d_hadd_0", "d_hadd_1",
      "d_hneg_0", "d_padd_0", "d_padd_1", "d_pneg_0"] := by decide

/-- The sources over every trace are the exposure analysis's. -/
example : Refutation.Checker.DefaultGraphSources.sources (registry := registry) =
    [registry_exposureGraphSource] ++ registry_headSources := rfl

/-! The bridge from the textbook attacker, with the theory's law of the swap of stuck terms and
normal construction's requirements, declared for the bridge alone. -/

example : TextbookRequirements registry := inferInstance

example : NormalConstruction.Requirements registry := registryNormalConstruction

/-- The carrier records no table of variants. -/
example : registry.theory.variants = [] := by decide +kernel

/-! ## The normal form -/

def a : protocolSig.GTerm := .fresh 0
def b : protocolSig.GTerm := .fresh 1
def s : protocolSig.GTerm := .fresh 2
def t : protocolSig.GTerm := .fresh 3
def k : protocolSig.GTerm := .fresh 4
def nf : protocolSig.GTerm → protocolSig.GTerm := registry.theory.normTerm

/-- `henc(pzero, k) = hzero`. -/
example : nf (.func .henc [.func .pzero [], k]) = .func .hzero [] := by decide +kernel

/-- `hneg(henc(a, k)) = henc(pneg(a), k)`. -/
example : nf (.func .hneg [.func .henc [a, k]]) = nf (.func .henc [.func .pneg [a], k]) := by
  decide +kernel

/-- `hdec(hzero, s) = pzero`. -/
example : nf (.func .hdec [.func .hzero [], s]) = .func .pzero [] := by decide +kernel

/-- `hdec(hadd(henc(a, hpk(s)), hneg(henc(b, hpk(s)))), s) = padd(a, pneg(b))`. -/
example : nf (.func .hdec [.func .hadd [.func .henc [a, .func .hpk [s]],
      .func .hneg [.func .henc [b, .func .hpk [s]]]], s]) =
    nf (.func .padd [a, .func .pneg [b]]) := by
  decide +kernel

/-- Decryption under another key stays. -/
example : nf (.func .hdec [.func .henc [a, .func .hpk [s]], t]) ≠ a := by decide +kernel

/-- Ciphertexts under two keys do not combine. -/
example : nf (.func .hadd [.func .henc [a, .func .hpk [s]], .func .henc [b, .func .hpk [t]]]) ≠
    nf (.func .henc [.func .padd [a, b], .func .hpk [s]]) := by
  decide +kernel

/-- A destructor equation on top: `hdec(hzero, s)` is `pzero` under `senc`'s decryption too. -/
example : nf (.func .sdec [.func .senc [a, .func .hdec [.func .hzero [], s]], .func .pzero []]) =
    a := by
  decide +kernel

end He

/-! ## The ground equations' path -/

/--
info: tamarin_theory: `registry` is over `additive-homomorphic-encryption`, for which no redundancy criteria are proved: it is declared without criteria, so `certify` refuses its lemmas, and `certify_all_traces` proves them over every trace, with the sources of the exposure analysis.  Its carrier has no tables of variants at the theory's symbols: the search splits no equation at them, and compares normal forms once both sides are closed.
-/
#guard_msgs in
tamarin_theory HeSign
builtins: additive-homomorphic-encryption, signing
rule Sign: [Fr(~k), Fr(~v)] --> [Out(sign(henc(~v, hpk(~k)), ~k)), Out(pk(~k)), Out(hpk(~k))]
end

example : TextbookRequirements HeSign.registry := inferInstance

/-! ## Rejections -/

/--
error: tamarin_theory: `hadd` in an equation: it is a symbol of `builtins: additive-homomorphic-encryption`, and the model's equations are layered on its theory, over symbols outside it
-/
#guard_msgs in
tamarin_theory HeErrEq
builtins: additive-homomorphic-encryption
functions: f/1
equations: f(hadd(x, y)) = x
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: builtin `additive-homomorphic-encryption` cannot be combined with `diffie-hellman`: at most one equational builtin per theory (combining their certificates is future work)
-/
#guard_msgs in
tamarin_theory HeErrTwo
builtins: diffie-hellman, additive-homomorphic-encryption
rule A: [Fr(~x)] --> [Out(~x)]
end

/-! ## The `.spthy` reader, and a lemma over every trace -/

/--
info: tamarin_theory: `registry` is over `additive-homomorphic-encryption`, for which no redundancy criteria are proved: it is declared without criteria, so `certify` refuses its lemmas, and `certify_all_traces` proves them over every trace, with the sources of the exposure analysis.  Its carrier has no tables of variants at the theory's symbols: the search splits no equation at them, and compares normal forms once both sides are closed.
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/homomorphic_builtin.spthy"

/-- The difference of two ballots cast under a key decrypts to the difference of the votes. -/
theorem diff_integrity : HomomorphicBuiltin.Lemmas.diff_integrity := by
  certify_all_traces

end Tamalean.Test.Frontend.HomomorphicBuiltin
