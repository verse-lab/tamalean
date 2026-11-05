module

public import Tamalean.Core
public import Tamalean.Theories.Xor
meta import Tamalean.Core
meta import Tamalean.Theories.Xor
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The xor deconstruction gap: Tamarin's attack on `secret_s`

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

**`certify` found it** with the model's source in its former fact form: the search failed on
`secret_s`, a trace was built from one of its open leaves, and the kernel checked that the trace
is one of the model and violates the lemma.  The eleven steps:

    fr ~s, fr ~t, fr ~m, R,
    irecv ~m, coerce ~m,
    irecv (<~s,~t> ⊕ ~m),
    d_xor_0 : [KD(<~s,~t> ⊕ ~m), KU(~m)] --> [KD(<~s,~t>)]
    kd_fst  : [KD(<~s,~t>)] --> [KD(~s)]
    coerce ~s, isend ~s   -- K(~s)

In this trace `KU(~s)` is extracted from the first output of the step that generated `~s`,
through `d_xor_0` with the key `~m` and through `kd_fst`; `KU(~m)` is received in the second.
The model's source has these extractions as cases (`TheoryExtraction.ownOutputGraphCases`), but
`certify` does not find the attack yet (below): it is expected back once the search handles xor
as Tamarin does.

The `tamarin_theory` block is Tamarin's model verbatim, except that `pair`, `fst`, `snd`
are spelled out (Tamalean has no built-in pairing) and `XOR` is written `⊕`.
-/

@[expose] public section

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

open Tamalean.Core.Refutation.Checker in
/-- **The model's source**, a graph source, which the proofs below name in a `using` clause: the
exposure analysis as a graph source of `KU` actions, whose collapsing symbols are those the
carrier does not normalize argument-wise (`xor` and the projections), with the extraction from
the name's own outputs in front (`TheoryExtraction.ownOutputGraphCasesKU`). -/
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

/-! ## The attack, expected back

At Tamarin's verdict `certify` found the attack, with the model's source in its former fact form;
over its graph source (above), as every tactic reads sources now, it does not.  The search follows
a `KU` of an xor sum that grows by one output of `R` each round, and reads a step's facts in normal
form, so the attacker's own steps explain it: `ku_xor` from the `KU` of a variable `?27` and of
the sum with it, which `gen_fresh` takes as a fresh name.  The leaf is stuck there: it sorts fresh
a sum of names with the variable among them, and whether that sum is a fresh name is a group
equation, the gap the completeness statement names for group equations, which the generic
procedure for them closes.  The attack is expected back once the search handles xor as Tamarin
does; until then this pins what `certify` does. -/

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)) is no fresh name, and the leaf sorts it fresh)
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: step 22 (fr) cannot fire: its parameter xor(xor(xor(xor(xor(xor(xor(xor(xor(~0, ~3), ~12), ~18), ~24), ~27), pair(~0, ~2)), pair(~10, ~11)), pair(~16, ~17)), pair(~22, ~23)) is not a fresh name (and none of the other 59 open leaves gives one)
path from the goal (43 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. `origin K` — the step that emitted K(~?0) → isend at #2
  3. `origin Secret` — the step that emitted Secret(~?0) → R at #0
  4. `origin KU` — the step that emitted KU(~?0) → case 1 of 9: coerce at #3
  5. `collide 0` — the steps that take Fr(~?0) coincide, and so do those that generate it
  6. #0 and #9 are one step: its nodes have one rule, and equal parameters
  7. substitute ~?3 for ?6, which the context defines so
  8. substitute ~?2 for ?5, which the context defines so
  9. the edges #13.0 → #9.1 and #6.0 → #0.1 are one edge: one provider for a premise, one consumer for a linear conclusion → #6 = #13
  10. the edges #15.0 → #9.2 and #8.0 → #0.2 are one edge: one provider for a premise, one consumer for a linear conclusion → #8 = #15
  11. the chain (#10, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #16
  12. the chain (#16, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 1 of 5
  13. solve xor(xor(~?3, xor(xor(~?0, ~?3), pair(~?0, ~?2))), pair(~?0, ~?2)) = ~?0 for ?8: ?8 = xor(xor(~?0, ~?3), pair(~?0, ~?2))
  14. substitute xor(xor(~?0, ~?3), pair(~?0, ~?2)) for ?8, which the context defines so
  15. `origin KU 1` — the step that emitted KU(xor(xor(~?0, ~?3), pair(~?0, ~?2))) → case 1 of 6: coerce at #19
  16. `chase KD 1` — case-split the sources of KD(xor(xor(~?0, ~?3), pair(~?0, ~?2))) → irecv at #20
  17. `chase Out 1` — case-split the sources of Out(xor(pair(~?10, ~?11), ~?12)) → case 1 of 2: R at #21
  18. substitute xor(pair(~?10, ~?11), ~?12) for ?9, which the context defines so
  19. the chain (#20, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #27
  20. the chain (#27, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 1 of 5
  21. solve xor(xor(~?12, xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))), pair(~?10, ~?11)) = xor(xor(~?0, ~?3), pair(~?0, ~?2)) for ?14: ?14 = xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))
  22. substitute xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)) for ?14, which the context defines so
  23. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) → case 1 of 6: coerce at #30
  24. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) → irecv at #31
  25. `chase Out 1` — case-split the sources of Out(xor(pair(~?16, ~?17), ~?18)) → case 1 of 2: R at #32
  26. substitute xor(pair(~?16, ~?17), ~?18) for ?15, which the context defines so
  27. the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #38
  28. the chain (#38, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 1 of 5
  29. solve xor(xor(~?18, xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))), pair(~?16, ~?17)) = xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)) for ?20: ?20 = xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))
  30. substitute xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)) for ?20, which the context defines so
  31. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) → case 1 of 6: coerce at #41
  32. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) → irecv at #42
  33. `chase Out 1` — case-split the sources of Out(xor(pair(~?22, ~?23), ~?24)) → case 1 of 2: R at #43
  34. substitute xor(pair(~?22, ~?23), ~?24) for ?21, which the context defines so
  35. the chain (#42, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #49
  36. the chain (#49, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 1 of 5
  37. solve xor(xor(~?24, xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))), pair(~?22, ~?23)) = xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)) for ?26: ?26 = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))
  38. substitute xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)) for ?26, which the context defines so
  39. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) → case 4 of 6: ku_xor at #52
  40. solve xor(?27, xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)) for ?28: ?28 = xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))
  41. substitute xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)) for ?28, which the context defines so
  42. rewrite xor(?27, xor(xor(xor(xor(xor(xor(xor(xor(xor(?0, ?3), ?12), ?18), ?24), ?27), pair(?0, ?2)), pair(?10, ?11)), pair(?16, ?17)), pair(?22, ?23))) as xor(xor(xor(xor(xor(xor(xor(xor(?0, ?3), ?12), ?18), ?24), pair(?0, ?2)), pair(?10, ?11)), pair(?16, ?17)), pair(?22, ?23)), which is equal to it modulo the theory
  43. `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) → case 3 of 6: gen_fresh at #55
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4 = #11  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #6 = #13  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #8 = #15  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #22  fr
    actions:  FreshBuiltin(~?10)
    ⤷ before #21  [Fr(~?10) ?, Fr(~?11) ?, Fr(~?12) ?]
■ #24  fr
    actions:  FreshBuiltin(~?11)
    ⤷ before #21  [Fr(~?10) ?, Fr(~?11) ?, Fr(~?12) ?]
■ #26  fr
    actions:  FreshBuiltin(~?12)
    ⤷ before #21  [Fr(~?10) ?, Fr(~?11) ?, Fr(~?12) ?]
■ #33  fr
    actions:  FreshBuiltin(~?16)
    ⤷ before #32  [Fr(~?16) ?, Fr(~?17) ?, Fr(~?18) ?]
■ #35  fr
    actions:  FreshBuiltin(~?17)
    ⤷ before #32  [Fr(~?16) ?, Fr(~?17) ?, Fr(~?18) ?]
■ #37  fr
    actions:  FreshBuiltin(~?18)
    ⤷ before #32  [Fr(~?16) ?, Fr(~?17) ?, Fr(~?18) ?]
■ #44  fr
    actions:  FreshBuiltin(~?22)
    ⤷ before #43  [Fr(~?22) ?, Fr(~?23) ?, Fr(~?24) ?]
■ #46  fr
    actions:  FreshBuiltin(~?23)
    ⤷ before #43  [Fr(~?22) ?, Fr(~?23) ?, Fr(~?24) ?]
■ #48  fr
    actions:  FreshBuiltin(~?24)
    ⤷ before #43  [Fr(~?22) ?, Fr(~?23) ?, Fr(~?24) ?]
■ #53  KU(?27)
    ⤷ before #52  [KU(?27) ?, KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) ?]
■ #56  fr
    actions:  FreshBuiltin(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    ⤷ before #55  [Fr(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))]
■ #0 = #9  R
    consumes: Fr(~?0), Fr(~?2), Fr(~?3)
    actions:  Secret(~?0)
    ⤷ before #10  [Out(xor(pair(~?0, ~?2), ~?3))]
■ #21  R
    consumes: Fr(~?10), Fr(~?11), Fr(~?12)
    actions:  Secret(~?10)
    ⤷ before #20  [Out(xor(pair(~?10, ~?11), ~?12))]
■ #32  R
    consumes: Fr(~?16), Fr(~?17), Fr(~?18)
    actions:  Secret(~?16)
    ⤷ before #31  [Out(xor(pair(~?16, ~?17), ~?18))]
■ #43  R
    consumes: Fr(~?22), Fr(~?23), Fr(~?24)
    actions:  Secret(~?22)
    ⤷ before #42  [Out(xor(pair(~?22, ~?23), ~?24))]
■ #55  gen_fresh
    consumes: Fr(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    ⤷ before #52  [KU(?27) ?, KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) ?]
■ #10  irecv
    consumes: Out(xor(pair(~?0, ~?2), ~?3))
    ⤷ before #16  [KD(xor(~?3, pair(~?0, ~?2)))]
    ⤷ before #3  [KD(~?0) ?]
■ #20  irecv
    consumes: Out(xor(pair(~?10, ~?11), ~?12))
    ⤷ before #27  [KD(xor(~?12, pair(~?10, ~?11)))]
    ⤷ before #19  [KD(xor(xor(~?0, ~?3), pair(~?0, ~?2))) ?]
■ #31  irecv
    consumes: Out(xor(pair(~?16, ~?17), ~?18))
    ⤷ before #38  [KD(xor(~?18, pair(~?16, ~?17)))]
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) ?]
■ #42  irecv
    consumes: Out(xor(pair(~?22, ~?23), ~?24))
    ⤷ before #49  [KD(xor(~?24, pair(~?22, ~?23)))]
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) ?]
■ #52  ku_xor
    consumes: KU(?27), KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    ⤷ before #49  [KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))]
■ #49  d_xor_0
    consumes: KD(xor(~?24, pair(~?22, ~?23))), KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) ?]
■ #41  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)))
    actions:  KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)))
    ⤷ before #38  [KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)))]
■ #38  d_xor_0
    consumes: KD(xor(~?18, pair(~?16, ~?17))), KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)))
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) ?]
■ #30  coerce
    consumes: KD(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)))
    actions:  KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)))
    ⤷ before #27  [KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)))]
■ #27  d_xor_0
    consumes: KD(xor(~?12, pair(~?10, ~?11))), KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)))
    ⤷ before #19  [KD(xor(xor(~?0, ~?3), pair(~?0, ~?2))) ?]
■ #19  coerce
    consumes: KD(xor(xor(~?0, ~?3), pair(~?0, ~?2)))
    actions:  KU(xor(xor(~?0, ~?3), pair(~?0, ~?2)))
    ⤷ before #16  [KU(xor(xor(~?0, ~?3), pair(~?0, ~?2)))]
■ #16  d_xor_0
    consumes: KD(xor(~?3, pair(~?0, ~?2))), KU(xor(xor(~?0, ~?3), pair(~?0, ~?2)))
    ⤷ before #3  [KD(~?0) ?]
■ #3  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: isFresh(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))); (#49, 0) ~~> (#41, 0); (#42, 0) ~~> (#41, 0); (#38, 0) ~~> (#30, 0); (#31, 0) ~~> (#30, 0); (#27, 0) ~~> (#19, 0); (#20, 0) ~~> (#19, 0); (#16, 0) ~~> (#3, 0); (#10, 0) ~~> (#3, 0); (∃#1. K(~?0) @ #1)
other goals of this leaf that are not solved:
  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) at #52: no source
  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) at #49: no source
  KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) at #38: no source
  KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) at #27: no source
  KU(xor(xor(~?0, ~?3), pair(~?0, ~?2))) at #16: no source
  KU(~?0) at #2: no source
59 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?30, pair(~?28, ~?29)), pair(?33, ?34)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?30, pair(~?28, ~?29)), pair(?33, ?34)))
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?12
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?2
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?2
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?32), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?30, ~?31)))
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#63, 0) ~~> (#55, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#56, 0) ~~> (#55, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), $?28), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), ?29), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 5` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(?29, ?30)))
  … and 47 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : secret_s := by
  unfold secret_s
  certify using Sources.graphSources

end XorPairGap

end Tamalean.Test.Attacker
