import Tamalean.Core
import Tamalean.Theories.Xor

/-!
# The xor deconstruction gap, closed: Tamarin's attack on `secret_s`, found by `certify`

    theory XorPairGap
    begin
    builtins: xor
    rule R:
      [ Fr(~s), Fr(~t), Fr(~m) ]
    --[ Secret(~s) ]->
      [ Out(<~s, ~t> XOR ~m), Out(~m) ]
    lemma secret_s:
      "All s #i. Secret(s)@i ==> not (Ex #j. K(s)@j)"
    end

Tamarin 1.10 **falsifies** `secret_s` (a 4-step trace): the attacker receives
`<~s,~t> ⊕ ~m` and `~m`, cancels `~m`, and projects `~s` out of the pair.

The last two moves are the point.  Destructors fire only on *deconstruction* knowledge:
`fst` needs `KD(<~s,~t>)`.  With theory algebra only on the construction side, the
attacker reaches `KU(<~s,~t>)` (by `kuApply xor`) and nothing more, so a Tamalean
without theory deconstruction would *prove* `secret_s` — a lemma Tamarin refutes.  The
default attacker now has Tamarin's `d_xor` (`AttackerRules.kdTheoryRule` at `xor`,
position 0: `[KD x, KU y] --> [KD x ⊕ y]`, normalized), so `KD(<~s,~t>)` is derivable
and the attack goes through.

**`certify` finds it.**  The search fails on `secret_s`, a trace is built from one of its open
leaves, and the kernel checks that the trace is one of the model and violates the lemma.  The
eleven steps:

    fr ~s, fr ~t, fr ~m, R,
    irecv ~m, coerce ~m,
    irecv (<~s,~t> ⊕ ~m),
    d_xor_0 : [KD(<~s,~t> ⊕ ~m), KU(~m)] --> [KD(<~s,~t>)]
    kd_fst  : [KD(<~s,~t>)] --> [KD(~s)]
    coerce ~s, isend ~s   -- K(~s)

The trace is built from the derivations the model's source cases record
(`Tamalean/Engine/Proof/Sources/TheoryExtraction.lean`): `KU(~s)` is extracted from the first
output of the step that generated `~s`, through `d_xor_0` with the key `~m` and through
`kd_fst`; `KU(~m)` is received in the second.  `Tamalean/Test/Sources/DerivationsXor.lean` runs
those derivations on the instance.

The `tamarin_theory` block is Tamarin's model verbatim, except that `pair`, `fst`, `snd`
are spelled out (Tamalean has no built-in pairing) and `XOR` is written `⊕`.
-/

namespace Tamalean.Test.Attacker

open Tamalean.Core.Frontend

tamarin_theory XorPairGap
builtins: xor
functions: pair/2, fst/1, snd/1
equations:
  fst(<x, y>) = x,
  snd(<x, y>) = y
rule R:
  [ Fr(~s), Fr(~t), Fr(~m) ]
  --[ Secret(~s) ]->
  [ Out(<~s, ~t> ⊕ ~m), Out(~m) ]
end

namespace XorPairGap

open Tamalean.Core

/-! ## The attacker has theory deconstruction for `xor` -/

/-- The builtin's symbols reach the attacker. -/
example : builtinSymbols = [Fun.xor, Fun.zero] := rfl

def isKD : GFactPattern protocolSig → Bool
  | .KD _ => true
  | _ => false

/-- The rules concluding `KD`: `irecv`, the two projections, and — new — the two
theory-deconstruction rules of `xor` (one per argument position; `zero` has none). -/
example : (registry.rules.filter (fun r => r.rule.conclusions.any isKD)).map (·.rule.name)
    = ["irecv", "kd_fst", "kd_snd", "d_xor_0", "d_xor_1"] := by decide

/-- Without the builtin's symbols the attacker would be the old one: `KD` only from the
network and the two projections, so nothing turns the cancelled `KU(<~s,~t>)` into the
`KD(<~s,~t>)` that `fst` needs. -/
example : ((defaultAttackerRules protocolSig axioms).filter
      (fun r => r.rule.conclusions.any isKD)).map (·.rule.name)
    = ["irecv", "kd_fst", "kd_snd"] := by decide

/-- `d_xor_0` is `[KD x₀, KU x₁] --> [KD x₀ ⊕ x₁]`, with no action label. -/
example : AttackerRules.kdTheoryRule protocolSig Fun.xor 0 =
    { name := "d_xor_0", params := [⟨0⟩, ⟨1⟩]
      premises := [.KD (.metaVar ⟨0⟩), .KU (.metaVar ⟨1⟩)]
      actions := []
      conclusions := [.KD (.func Fun.xor [.metaVar ⟨0⟩, .metaVar ⟨1⟩])] } := by decide

/-! ## The model's sources

The frontend computes no source table for a model with an equational builtin, so the model
states its own source, as LAK06 does (`Tamalean/Examples/Xor/ExposureLaw.lean`), and the proofs
below name it, as a graph source, in a `using` clause: the exposure source of
`KU` of an honest fresh name, from the analysis's table, which covers; and, in front of its
cases, the cases extracted from the outputs of the step that generated the name
(`TheoryExtraction.ownOutputCases`), which record their derivations, through xor too
(`Xor.cancelMoves`). -/

namespace Sources

open Tamalean.Core.Exposure Tamalean.Core.TheoryExtraction

/-- The open positions: both arguments of `xor`, and those of `pair` that `fst` and `snd`
project through. -/
def xorOpen : OpenTable protocolSig :=
  theoryOpen (Tamalean.Theories.Xor.xorTheory Fun.xor Fun.zero) destructors

theorem law : ExposureLaw registry.theory xorOpen :=
  Tamalean.Theories.Xor.exposureLaw_withDestructors (Sig := protocolSig) Fun.xor Fun.zero
    destructors _ _

theorem consts : ConstsFixed registry.theory :=
  fun c => registry.theory.atomsFixed.2 c

theorem payload : registry.freshPayloadCheck = true := by decide

theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

/-- The model has no union symbol: no rule takes a union apart. -/
theorem noUnion : UnionExposure registry.theory xorOpen [] := unionExposure_nil _ _

/-- **The analysis for this model**: each of the three names of `R` is exposed in the first
output, at its own place, and `~m` is the second. -/
def table : List (ExposureEntry protocolSig) :=
  let mv (i : Nat) : protocolSig.GTermPattern := .metaVar ⟨i⟩
  let sum : protocolSig.GTermPattern := .func Fun.xor [.func Fun.pair [mv 0, mv 1], mv 2]
  [⟨R, [(R, sum, ⟨0⟩), (R, sum, ⟨1⟩), (R, sum, ⟨2⟩), (R, mv 2, ⟨2⟩)]⟩]

theorem table_valid :
    table.all (entryValid registry.theory.argwise xorOpen [] registry.rules) = true := by
  decide

/-- **The model's source**: every `KU` query, refined when its term is an honest fresh name, by
the cases extracted from its step's outputs and then the exposure analysis's. -/
def source : SourceRefinement registry :=
  (tableSources registry xorOpen law noUnion consts payload frFromFresh table
    table_valid).withCases
    (ownOutputCasesKU registry axioms (Tamalean.Theories.Xor.cancelMoves Fun.xor))

theorem source_sound : source.Sound :=
  (tableSources_sound registry xorOpen law noUnion consts payload frFromFresh table
    table_valid).withCases _

instance : DefaultSources registry := ⟨[source]⟩

instance : CertifiedSources [source] :=
  ⟨by simp only [List.mem_singleton, forall_eq]; exact source_sound⟩

open Tamalean.Core.Refutation.Checker in
/-- **The model's source as a graph source**, which the proofs below name in a `using` clause: the
analysis as a graph source of `KU` actions, whose collapsing symbols are those the carrier does
not normalize argument-wise (`xor` and the projections), with the extraction from the name's own
outputs in front (`TheoryExtraction.ownOutputGraphCasesKU`), as the source above has. -/
def graphSources : List (GraphSource protocolSig) :=
  [(Exposure.graphSource registry (fun f => !registry.theory.argwise f) table).withCases
    (ownOutputGraphCasesKU registry axioms (Tamalean.Theories.Xor.cancelMoves Fun.xor))]

open Tamalean.Core.Refutation.Checker in
/-- **Its certificate over every trace**: the analysis is an invariant of the model's rules, and
the cases in front of its own need none. -/
instance : CertifiedGraphSources registry graphSources :=
  ⟨by
    simp only [graphSources, List.mem_singleton, forall_eq]
    intro _ hv hn
    exact GraphSource.ExtendsOn.withCases (Exposure.graphSource_extendsOn registry xorOpen law
      noUnion consts payload frFromFresh
      (Exposure.collapseLaw_of_argwise (collapse := fun f => !registry.theory.argwise f) _
        fun f hf => by simpa using hf) table_valid (fun _ => True)) _ hv hn⟩

end Sources



/-! ## The property -/

def secret_s : Prop :=
  tamarinProperty
    All s #i.
      Secret(s) @ #i ==> not (Ex #j. K(s) @ #j)

/-! ## The attack

`certify` on the lemma, with the model's source: the search fails, and the trace built from one
of its open leaves is an attack, which the kernel has checked.  With `set_option tamalean.certifyStats true` the report
has the kernel's time on the trace, which it evaluates modulo xor: about 40 ms. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (11 steps; ~n is a fresh name, $c a public name):
   0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
   1. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
   2. fr: [] --[FreshBuiltin(~3)]-> [Fr(~3)]
   3. R: [Fr(~0), Fr(~2), Fr(~3)] --[Secret(~0)]-> [Out(xor(~3, pair(~0, ~2))), Out(~3)]
   4. irecv: [Out(~3)] --[]-> [KD(~3)]
   5. coerce: [KD(~3)] --[KU(~3)]-> [KU(~3)]
   6. irecv: [Out(xor(~3, pair(~0, ~2)))] --[]-> [KD(xor(~3, pair(~0, ~2)))]
   7. d_xor_0: [KD(xor(~3, pair(~0, ~2))), KU(~3)] --[]-> [KD(pair(~0, ~2))]
   8. kd_fst: [KD(pair(~0, ~2))] --[]-> [KD(~0)]
   9. coerce: [KD(~0)] --[KU(~0)]-> [KU(~0)]
  10. isend: [KU(~0)] --[K(~0)]-> [In(~0)]
-/
#guard_msgs in
example : secret_s := by
  unfold secret_s
  certify using Sources.graphSources

/-- **`secret_s` is false** (modulo xor with the pair projections), as Tamarin reports: `certify`
with the model's source proves the negation, by the trace above.  The trace uses the attacker's theory
deconstruction `d_xor_0`; without it this trace does not exist. -/
theorem secret_s_attack : ¬ secret_s := by
  unfold secret_s
  certify using Sources.graphSources

/--
info: 'Tamalean.Test.Attacker.XorPairGap.secret_s_attack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secret_s_attack

end XorPairGap

end Tamalean.Test.Attacker
