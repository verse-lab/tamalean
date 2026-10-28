import Tamalean.Core
import Tamalean.Theories.Xor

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

**`certify` found it** with the model's source as source refinements: the search failed on
`secret_s`, a trace was built from one of its open leaves, and the kernel checked that the trace
is one of the model and violates the lemma.  The eleven steps:

    fr ~s, fr ~t, fr ~m, R,
    irecv ~m, coerce ~m,
    irecv (<~s,~t> ⊕ ~m),
    d_xor_0 : [KD(<~s,~t> ⊕ ~m), KU(~m)] --> [KD(<~s,~t>)]
    kd_fst  : [KD(<~s,~t>)] --> [KD(~s)]
    coerce ~s, isend ~s   -- K(~s)

The trace was built from the derivations the model's source cases record
(`Tamalean/Engine/Proof/Sources/TheoryExtraction.lean`): `KU(~s)` is extracted from the first
output of the step that generated `~s`, through `d_xor_0` with the key `~m` and through
`kd_fst`; `KU(~m)` is received in the second.  `Tamalean/Test/Sources/DerivationsXor.lean` runs
those derivations on the instance.  The tactics read graph sources only, and over the model's
source as a graph source `certify` does not find the attack yet (below): it is expected back once
the search handles xor as Tamarin does.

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

/-! ## The attack, expected back

At Tamarin's verdict `certify` finds the attack, with the model's source as source refinements;
over its graph source (above), as every tactic reads sources now, it does not: the search runs out
of fuel on a `KU` of an xor sum that grows by one output of `R` each round (the `KU`'s origin, a
`coerce` whose chain from the output ends with `d_xor_0`, and the equation that step leaves,
solved for the rest of the sum, whose `KU` is the next round's).  The attack is expected back
once the search handles xor as Tamarin does; until then this pins what `certify` does. -/

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29)))
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29))), needed at #60: no step of the leaf concludes it, and no source case solved it
attack extraction: no trace could be built from this leaf: KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~0, ~3), ~12), ~18), ~24), ~30), pair(~0, ~2)), pair(~10, ~11)), pair(~16, ~17)), pair(~22, ~23)), pair(~28, ~29))) at #63: KU(~0) is not explained: no source case of the leaf derives it (and none of the other 67 open leaves gives one)
path from the goal (46 steps):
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
  13. solve xor(xor(pair(~?0, ~?2), ~?3), xor(xor(~?0, ~?3), pair(~?0, ~?2))) = ~?0 for ?8: ?8 = xor(xor(~?0, ~?3), pair(~?0, ~?2))
  14. substitute xor(xor(~?0, ~?3), pair(~?0, ~?2)) for ?8, which the context defines so
  15. `origin KU 1` — the step that emitted KU(xor(xor(~?0, ~?3), pair(~?0, ~?2))) → case 1 of 6: coerce at #19
  16. `chase KD 1` — case-split the sources of KD(xor(xor(~?0, ~?3), pair(~?0, ~?2))) → irecv at #20
  17. `chase Out 1` — case-split the sources of Out(xor(pair(~?10, ~?11), ~?12)) → case 1 of 2: R at #21
  18. substitute xor(pair(~?10, ~?11), ~?12) for ?9, which the context defines so
  19. the chain (#20, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #27
  20. the chain (#27, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 1 of 5
  21. solve xor(xor(pair(~?10, ~?11), ~?12), xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) = xor(xor(~?0, ~?3), pair(~?0, ~?2)) for ?14: ?14 = xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))
  22. substitute xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)) for ?14, which the context defines so
  23. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) → case 1 of 6: coerce at #30
  24. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) → irecv at #31
  25. `chase Out 1` — case-split the sources of Out(xor(pair(~?16, ~?17), ~?18)) → case 1 of 2: R at #32
  26. substitute xor(pair(~?16, ~?17), ~?18) for ?15, which the context defines so
  27. the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #38
  28. the chain (#38, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 1 of 5
  29. solve xor(xor(pair(~?16, ~?17), ~?18), xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) = xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)) for ?20: ?20 = xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))
  30. substitute xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)) for ?20, which the context defines so
  31. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) → case 1 of 6: coerce at #41
  32. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) → irecv at #42
  33. `chase Out 1` — case-split the sources of Out(xor(pair(~?22, ~?23), ~?24)) → case 1 of 2: R at #43
  34. substitute xor(pair(~?22, ~?23), ~?24) for ?21, which the context defines so
  35. the chain (#42, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #49
  36. the chain (#49, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 1 of 5
  37. solve xor(xor(pair(~?22, ~?23), ~?24), xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) = xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)) for ?26: ?26 = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))
  38. substitute xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)) for ?26, which the context defines so
  39. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) → case 1 of 6: coerce at #52
  40. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) → irecv at #53
  41. `chase Out 1` — case-split the sources of Out(xor(pair(~?28, ~?29), ~?30)) → case 1 of 2: R at #54
  42. substitute xor(pair(~?28, ~?29), ~?30) for ?27, which the context defines so
  43. the chain (#53, 0) ~~> (#52, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #60
  44. the chain (#60, 0) ~~> (#52, 0) ends there, or takes a deconstruction step → case 1 of 5
  45. solve xor(xor(pair(~?28, ~?29), ~?30), xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29))) = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)) for ?32: ?32 = xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29))
  46. substitute xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29)) for ?32, which the context defines so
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
■ #55  fr
    actions:  FreshBuiltin(~?28)
    ⤷ before #54  [Fr(~?28) ?, Fr(~?29) ?, Fr(~?30) ?]
■ #57  fr
    actions:  FreshBuiltin(~?29)
    ⤷ before #54  [Fr(~?28) ?, Fr(~?29) ?, Fr(~?30) ?]
■ #59  fr
    actions:  FreshBuiltin(~?30)
    ⤷ before #54  [Fr(~?28) ?, Fr(~?29) ?, Fr(~?30) ?]
■ #63  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29)))
    ⤷ before #60  [KD(xor(pair(~?28, ~?29), ~?30)) ?, KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29)))]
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
■ #54  R
    consumes: Fr(~?28), Fr(~?29), Fr(~?30)
    actions:  Secret(~?28)
    ⤷ before #53  [Out(xor(pair(~?28, ~?29), ~?30))]
■ #10  irecv
    consumes: Out(xor(pair(~?0, ~?2), ~?3))
    ⤷ before #16  [KD(xor(pair(~?0, ~?2), ~?3))]
    ⤷ before #3  [KD(~?0) ?]
■ #20  irecv
    consumes: Out(xor(pair(~?10, ~?11), ~?12))
    ⤷ before #27  [KD(xor(pair(~?10, ~?11), ~?12))]
    ⤷ before #19  [KD(xor(xor(~?0, ~?3), pair(~?0, ~?2))) ?]
■ #31  irecv
    consumes: Out(xor(pair(~?16, ~?17), ~?18))
    ⤷ before #38  [KD(xor(pair(~?16, ~?17), ~?18))]
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) ?]
■ #42  irecv
    consumes: Out(xor(pair(~?22, ~?23), ~?24))
    ⤷ before #49  [KD(xor(pair(~?22, ~?23), ~?24))]
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) ?]
■ #53  irecv
    consumes: Out(xor(pair(~?28, ~?29), ~?30))
    ⤷ before #60  [KD(xor(pair(~?28, ~?29), ~?30)) ?]
    ⤷ before #52  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) ?]
■ #60  d_xor_0
    consumes: KD(xor(pair(~?28, ~?29), ~?30)), KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?30), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)), pair(~?28, ~?29)))
    ⤷ before #52  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23))) ?]
■ #52  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    ⤷ before #49  [KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))]
■ #49  d_xor_0
    consumes: KD(xor(pair(~?22, ~?23), ~?24)), KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17))) ?]
■ #41  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)))
    actions:  KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)))
    ⤷ before #38  [KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)))]
■ #38  d_xor_0
    consumes: KD(xor(pair(~?16, ~?17), ~?18)), KU(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)))
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11))) ?]
■ #30  coerce
    consumes: KD(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)))
    actions:  KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)))
    ⤷ before #27  [KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)))]
■ #27  d_xor_0
    consumes: KD(xor(pair(~?10, ~?11), ~?12)), KU(xor(xor(xor(xor(~?0, ~?3), ~?12), pair(~?0, ~?2)), pair(~?10, ~?11)))
    ⤷ before #19  [KD(xor(xor(~?0, ~?3), pair(~?0, ~?2))) ?]
■ #19  coerce
    consumes: KD(xor(xor(~?0, ~?3), pair(~?0, ~?2)))
    actions:  KU(xor(xor(~?0, ~?3), pair(~?0, ~?2)))
    ⤷ before #16  [KU(xor(xor(~?0, ~?3), pair(~?0, ~?2)))]
■ #16  d_xor_0
    consumes: KD(xor(pair(~?0, ~?2), ~?3)), KU(xor(xor(~?0, ~?3), pair(~?0, ~?2)))
    ⤷ before #3  [KD(~?0) ?]
■ #3  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: (#60, 0) ~~> (#52, 0); (#53, 0) ~~> (#52, 0); (#49, 0) ~~> (#41, 0); (#42, 0) ~~> (#41, 0); (#38, 0) ~~> (#30, 0); (#31, 0) ~~> (#30, 0); (#27, 0) ~~> (#19, 0); (#20, 0) ~~> (#19, 0); (#16, 0) ~~> (#3, 0); (#10, 0) ~~> (#3, 0); (∃#1. K(~?0) @ #1)
67 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?30, pair(~?28, ~?29)), pair(?33, ?34)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?30, pair(~?28, ~?29)), pair(?33, ?34)))
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#64, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?0 = ~?12
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ~?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(xor(~?27, pair(?32, ?33)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(xor(~?27, pair(?32, ?33)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#64, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: case split on ~?0 = ~?3
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: case split on ~?0 = ~?3
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?3), ~?12), ~?18), ~?24), ?27), pair(~?0, ~?2)), pair(~?10, ~?11)), pair(~?16, ~?17)), pair(~?22, ~?23)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?24, pair(~?22, ~?23)), pair(?27, ?28)))
  … and 55 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : secret_s := by
  unfold secret_s
  certify using Sources.graphSources

end XorPairGap

end Tamalean.Test.Attacker
