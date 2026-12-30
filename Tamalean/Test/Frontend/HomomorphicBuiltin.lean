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
* **What the model gets**: as over `diffie-hellman-additive`, its table's exempt slice of the
  redundancy criteria (the frontend says why in an info), the sources of the exposure analysis,
  and the bridge from the textbook attacker; and the tables of variants its table records at
  `henc` and `hdec`; in the search, the moves of the plaintext group and the split at `hpk`.
* **The rejections**: a symbol of the theory in an equation, and a second equational builtin.
* **The `.spthy` reader** reads the builtin, and `certify_all_traces` proves the file's lemma.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
open Tamalean.Spec

namespace Tamalean.Test.Frontend.HomomorphicBuiltin

/--
info: tamarin_theory: `registry` is over `additive-homomorphic-encryption` whose theory at `henc`, `hdec`, `hpk`, `hadd`, `hneg`, `hzero`, `padd`, `pneg`, `pzero` passes none of the kernel's checks (non-cancelling, cancelling, group, extracting), as `Tamalean.Spec.Theories.AdditiveHomomorphicEncryption.theory`'s table parts say (`TableParts`): its entries at `hdec`, `hadd`, `hneg` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the first argument of a commutative symbol (`Slice.deductionCriteria`).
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

/-- The theory's nine symbols come right after pairing's, in the order of its declarations. -/
example : (protocolSig.funSymbols.drop 3).take 9 =
    [Fun.henc, Fun.hdec, Fun.hpk, Fun.hadd, Fun.hneg, Fun.hzero, Fun.padd, Fun.pneg,
      Fun.pzero] := by
  decide +kernel

example : theorySymbols = ⟨Fun.henc, Fun.hdec, Fun.hpk, Fun.hadd, Fun.hneg, Fun.hzero, Fun.padd,
    Fun.pneg, Fun.pzero, by decide +kernel, by decide +kernel⟩ := rfl

/-- `hzero` and `pzero` are constants, not rule variables. -/
example : UnitsRule.conclusions = [.Out (.func Fun.hzero []), .Out (.func Fun.pzero [])] := rfl

/-- The carrier: the theory with the destructor equations on top. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl

example : rtheory.equations =
    (Tamalean.Metatheory.Theories.NormalizedEquationalTheory.rtheory theorySymbols).equations ++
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
normal construction's requirements, declared for the bridge alone, since the model's criteria (its
table's exempt slice) do not bring them. -/

example : TextbookRequirements registry := inferInstance

example : HasRedundancyCriteria registry := inferInstance

example : NormalConstruction.Requirements registry := registryNormalConstruction

/-- The carrier records the tables of variants of `henc` and `hdec`, of two and three cases, and the
four pair cases of `hadd`'s merge. -/
example : registry.theory.variants.map (fun V => (V.sym, V.arity, V.cases.length)) =
    [(Fun.henc, 2, 2), (Fun.hdec, 2, 3), (Fun.hadd, 2, 4)] := by decide +kernel

/-! ## The normal form -/

def a : protocolSig.GTerm := .fresh 0
def b : protocolSig.GTerm := .fresh 1
def s : protocolSig.GTerm := .fresh 2
def t : protocolSig.GTerm := .fresh 3
def k : protocolSig.GTerm := .fresh 4
def nf : protocolSig.GTerm → protocolSig.GTerm := registry.theory.normTerm

/-- `henc(pzero, k) = hzero`. -/
example : nf (.func Fun.henc [.func Fun.pzero [], k]) = .func Fun.hzero [] := by decide +kernel

/-- `hneg(henc(a, k)) = henc(pneg(a), k)`. -/
example : nf (.func Fun.hneg [.func Fun.henc [a, k]]) =
    nf (.func Fun.henc [.func Fun.pneg [a], k]) := by
  decide +kernel

/-- `hdec(hzero, s) = pzero`. -/
example : nf (.func Fun.hdec [.func Fun.hzero [], s]) = .func Fun.pzero [] := by decide +kernel

/-- `hdec(hadd(henc(a, hpk(s)), hneg(henc(b, hpk(s)))), s) = padd(a, pneg(b))`. -/
example : nf (.func Fun.hdec [.func Fun.hadd [.func Fun.henc [a, .func Fun.hpk [s]],
      .func Fun.hneg [.func Fun.henc [b, .func Fun.hpk [s]]]], s]) =
    nf (.func Fun.padd [a, .func Fun.pneg [b]]) := by
  decide +kernel

/-- Decryption under another key stays. -/
example : nf (.func Fun.hdec [.func Fun.henc [a, .func Fun.hpk [s]], t]) ≠ a := by
  decide +kernel

/-- Ciphertexts under two keys do not combine. -/
example : nf (.func Fun.hadd [.func Fun.henc [a, .func Fun.hpk [s]],
      .func Fun.henc [b, .func Fun.hpk [t]]]) ≠
    nf (.func Fun.henc [.func Fun.padd [a, b], .func Fun.hpk [s]]) := by
  decide +kernel

/-- A destructor equation on top: `hdec(hzero, s)` is `pzero` under `senc`'s decryption too. -/
example : nf (.func Fun.sdec [.func Fun.senc [a, .func Fun.hdec [.func Fun.hzero [], s]],
    .func Fun.pzero []]) = a := by
  decide +kernel

/-! ## The groups and the kept arguments, in the search

The table records both groups and the arguments its kept symbols keep. The plaintext group is
torsion-free; the ciphertext group, whose sum merges the ciphertexts under one key, is not. -/

/-- Both groups are recorded: the ciphertext group, not torsion-free, and the plaintext group,
torsion-free. -/
example : registry.theory.groups.map (fun G => (G.op, registry.theory.torsionFree G)) =
    [(Fun.hadd, false), (Fun.padd, true)] := by
  decide +kernel

/-- `hpk` keeps its argument. -/
example : registry.theory.keepsArgs Fun.hpk = true := by decide +kernel

open Refutation Refutation.Checker

private abbrev Pat := protocolSig.GTermPattern
private def mv (n : Nat) : Pat := .metaVar ⟨n⟩
private def isFresh (p : Pat) : Constraint protocolSig := .termCondition (.isFresh p)
private def paddP (p q : Pat) : Pat := .func Fun.padd [p, q]
private def hpkP (p : Pat) : Pat := .func Fun.hpk [p]

/-- The tags of the moves the search accepts. -/
private def tags (ctx : Ctx protocolSig) : List String :=
  (Search.acceptedMoves registry {} ctx {}).map (Search.reductionTag ·.1)

/-- What the search does with fuel `10`: closed, or the open leaves with their moves. -/
private def run (ctx : Ctx protocolSig) : String :=
  match Search.synthPlanE registry {} 10 ctx with
  | .ok p => s!"closed: {Search.planRender p}"
  | .error ls => String.intercalate " || " (ls.map fun l =>
      s!"{(l.path.reverse.map (Search.reductionTag ·.move))} {
        l.ctx.map (Search.constraintText Graph.Printer.plain)}")

-- `isFresh(?x + ?y)` over plaintexts: named, then solved for `?y` (the group law)
#guard tags [isFresh (paddP (mv 0) (mv 1))] == ["nameTerm"]
#guard run [isFresh (paddP (mv 0) (mv 1))] ==
  "[solveFor, nameTerm] [?1 = padd(?2, pneg(?0)), isFresh(?2)]"
-- `?x + ?x = ~a + ~a`: its root `?x = ~a` (torsion-free)
#guard tags [isFresh (mv 1), .eqTerm (paddP (mv 0) (mv 0)) (paddP (mv 1) (mv 1))] == ["root"]
#guard run [isFresh (mv 1), .eqTerm (paddP (mv 0) (mv 0)) (paddP (mv 1) (mv 1))] ==
  "[root] [?0 = ?1, isFresh(?1)]"
-- `hpk(?x) = hpk(~a)`: split at `hpk`
#guard tags [isFresh (mv 1), .eqTerm (hpkP (mv 0)) (hpkP (mv 1))] == ["decomposeTermEq"]

end He

/-! ## The ground equations' path -/

/--
info: tamarin_theory: `registry` is over `additive-homomorphic-encryption` whose theory at `henc`, `hdec`, `hpk`, `hadd`, `hneg`, `hzero`, `padd`, `pneg`, `pzero` passes none of the kernel's checks (non-cancelling, cancelling, group, extracting), as `Tamalean.Spec.Theories.AdditiveHomomorphicEncryption.theory`'s table parts say (`TableParts`): its entries at `hdec`, `hadd`, `hneg` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the first argument of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs in
tamarin_theory HeSign
builtins: additive-homomorphic-encryption, signing
rule Sign: [Fr(~k), Fr(~v)] --> [Out(sign(henc(~v, hpk(~k)), ~k)), Out(pk(~k)), Out(hpk(~k))]
end

example : TextbookRequirements HeSign.registry := inferInstance

/-! ## Rejections -/

/--
error: tamarin_theory: `hadd` is a symbol of builtin `additive-homomorphic-encryption` and occurs in an equation of the model's own theory; theories may share constructors, but not a symbol that one of them defines
-/
#guard_msgs in
tamarin_theory HeErrEq
builtins: additive-homomorphic-encryption
functions: f/1
equations: f(hadd(x, y)) = x
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: builtin `additive-homomorphic-encryption` cannot be combined with `builtins: diffie-hellman`: at most one equational theory per model (combining their certificates is future work)
-/
#guard_msgs in
tamarin_theory HeErrTwo
builtins: diffie-hellman, additive-homomorphic-encryption
rule A: [Fr(~x)] --> [Out(~x)]
end

/-! ## The `.spthy` reader, and a lemma over every trace -/

/--
info: tamarin_theory: `registry` is over `additive-homomorphic-encryption` whose theory at `henc`, `hdec`, `hpk`, `hadd`, `hneg`, `hzero`, `padd`, `pneg`, `pzero` passes none of the kernel's checks (non-cancelling, cancelling, group, extracting), as `Tamalean.Spec.Theories.AdditiveHomomorphicEncryption.theory`'s table parts say (`TableParts`): its entries at `hdec`, `hadd`, `hneg` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the first argument of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/homomorphic_builtin.spthy"

/-- The difference of two ballots cast under a key decrypts to the difference of the votes. -/
theorem diff_integrity : HomomorphicBuiltin.Lemmas.diff_integrity := by
  certify_all_traces

end Tamalean.Test.Frontend.HomomorphicBuiltin
