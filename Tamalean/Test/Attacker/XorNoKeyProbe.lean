import Tamalean.Core
import Tamalean.Theories.Xor

/-!
# Probe (not for commit): XorGap without the key output

    rule R: [Fr(~s), Fr(~t), Fr(~m)] --[Secret(~s)]-> [Out(<~s,~t> XOR ~m)]
    lemma secret_s: All s #i. Secret(s)@i ==> not (Ex #j. K(s)@j)

The lemma holds: the attacker never learns `~m`.  Tamarin 1.12.0 verifies it in 4 steps.  The
source is XorGap's, with one output.
-/

namespace Tamalean.Test.Attacker.Probe

open Tamalean.Core.Frontend

tamarin_theory XorPairNoKey
builtins: xor
functions: pair/2, fst/1, snd/1
equations:
  fst(<x, y>) = x,
  snd(<x, y>) = y
rule R:
  [ Fr(~s), Fr(~t), Fr(~m) ]
  --[ Secret(~s) ]->
  [ Out(<~s, ~t> ⊕ ~m) ]
end

namespace XorPairNoKey

open Tamalean.Core

namespace Sources

open Tamalean.Core.Exposure Tamalean.Core.TheoryExtraction

def xorOpen : OpenTable protocolSig :=
  theoryOpen (Tamalean.Theories.Xor.xorTheory Fun.xor Fun.zero) destructors

theorem law : ExposureLaw registry.theory xorOpen :=
  Tamalean.Theories.Xor.exposureLaw_withDestructors (Sig := protocolSig) Fun.xor Fun.zero
    destructors _ _

theorem consts : ConstsFixed registry.theory :=
  fun c => registry.theory.atomsFixed.2 c

theorem payload : registry.freshPayloadCheck = true := by decide

theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

theorem noUnion : UnionExposure registry.theory xorOpen [] := unionExposure_nil _ _

def table : List (ExposureEntry protocolSig) :=
  let mv (i : Nat) : protocolSig.GTermPattern := .metaVar ⟨i⟩
  let sum : protocolSig.GTermPattern := .func Fun.xor [.func Fun.pair [mv 0, mv 1], mv 2]
  [⟨R, [(R, sum, ⟨0⟩), (R, sum, ⟨1⟩), (R, sum, ⟨2⟩)]⟩]

theorem table_valid :
    table.all (entryValid registry.theory.argwise xorOpen [] registry.rules) = true := by
  decide

open Tamalean.Core.Refutation.Checker in
def graphSources : List (GraphSource protocolSig) :=
  [(Exposure.graphSource registry (fun f => !registry.theory.argwise f) table).withCases
    (ownOutputGraphCasesKU registry axioms (Tamalean.Theories.Xor.cancelMoves Fun.xor))]

open Tamalean.Core.Refutation.Checker in
instance : CertifiedGraphSources registry graphSources :=
  ⟨by
    simp only [graphSources, List.mem_singleton, forall_eq]
    intro _ hv hn
    exact GraphSource.ExtendsOn.withCases (Exposure.graphSource_extendsOn registry xorOpen law
      noUnion consts payload frFromFresh
      (Exposure.collapseLaw_of_argwise (collapse := fun f => !registry.theory.argwise f) _
        fun f hf => by simpa using hf) table_valid (fun _ => True)) _ hv hn⟩

end Sources

def secret_s : Prop :=
  tamarinProperty
    All s #i.
      Secret(s) @ #i ==> not (Ex #j. K(s) @ #j)

set_option tamalean.certifyStats true in
example : secret_s := by
  unfold secret_s
  certify using Sources.graphSources

end XorPairNoKey

end Tamalean.Test.Attacker.Probe
