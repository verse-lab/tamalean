module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.Xor
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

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
attacker reaches `KU(<~s,~t>)` (by `kuApply xor`) and nothing more, so without theory
deconstruction the attacker would never learn `~s`, and `secret_s` would hold.  The
default attacker has Tamarin's `d_xor` (`AttackerRules.kdTheoryRule` at `xor`,
position 0: `[KD x, KU y] --> [KD x ⊕ y]`, normalized), so `KD(<~s,~t>)` is derivable
and the attack goes through.

**The attack**, a trace of the model in eleven steps:

    fr ~s, fr ~t, fr ~m, R,
    irecv ~m, coerce ~m,
    irecv (<~s,~t> ⊕ ~m),
    d_xor_0 : [KD(<~s,~t> ⊕ ~m), KU(~m)] --> [KD(<~s,~t>)]
    kd_fst  : [KD(<~s,~t>)] --> [KD(~s)]
    coerce ~s, isend ~s   -- K(~s)

In this trace `KU(~s)` is extracted from the first output of the step that generated `~s`,
through `d_xor_0` with the key `~m` and through `kd_fst`; `KU(~m)` is received in the second.
The model's source, the table entry of `KU` of a fresh name, has such extractions as cases, but
`certify` does not find the attack (below).

The `tamarin_theory` block is Tamarin's model verbatim, except that `pair`, `fst`, `snd` and
their equations are declared explicitly (the frontend accepts implicit pairing's symbols
declared, as Tamarin does) and `XOR` is written `⊕`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Attacker

open Tamalean.Engine.Frontend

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

open Tamalean.Metatheory Tamalean.Engine

/-! ## The attacker has theory deconstruction for `xor` -/

/-- The builtin's symbols reach the attacker. -/
example : builtinSymbols = [Fun.xor, Fun.zero] := rfl

def isKD : GFactPattern protocolSig → Bool
  | .KD _ => true
  | _ => false

/-- The rules concluding `KD`: `irecv`, the two projections, and the two
theory-deconstruction rules of `xor` (one per argument position; `zero` has none). -/
example : (registry.rules.filter (fun r => r.rule.conclusions.any isKD)).map (·.rule.name)
    = ["irecv", "kd_fst", "kd_snd", "d_xor_0", "d_xor_1"] := by decide

/-- Without the builtin's symbols the attacker has no theory deconstruction: `KD` only from the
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

/-! ## The model's source

The model's source is the table entry of `KU` of a fresh name, computed with the model's criteria
(normal deduction for xor among them, `source_table … goals`), which the proof below names in a
`using` clause.  Its cases receive the outputs of `R` and unfold the chains from them, through
`d_xor` too. -/

namespace Sources

source_table freshTable for registry goals [.metaVar ⟨0⟩]

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker in
/-- **The model's source**, the table's entry as a graph source. -/
def graphSources : List (GraphSource protocolSig) := SourceEntry.graphSources freshTable

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker in
/-- **Its certificate over the traces the criteria keep**, the table's (`freshTable.checked`). -/
instance : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant graphSources :=
  ⟨SourceEntry.graphSourcesExtendOn registry _ freshTable.checked⟩

end Sources

/-! ## The property -/

def secret_s : Prop :=
  model.Holds (tamarinFormula
    All s #i.
      Secret(s) @ #i ==> not (Ex #j. K(s) @ #j))

/-! ## What `certify` does on the lemma

Over the model's table entry (above), `certify` does not find the attack.  The search follows
a `KU` of an xor sum that grows by one output of `R` each round, and reads a step's facts in normal
form, so the attacker's own steps explain it: `ku_xor` from the `KU` of a variable `?34` and of
the sum with it, which `gen_fresh` takes as a fresh name.  That leaf sorts fresh a sum of names
with the variable among them; the search names the sum and solves its equation for `?34`
(`nameTerm`, then `solveFor`), so it is not stuck there, nor is any other leaf, and `certify`
reports the first leaf in the search's order, out of fuel.  Finding the attack needs the search
to handle xor as Tamarin does; this pins what `certify` does. -/

/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: the chain (#65, 0) ~~> (#64, 0) ends there, or takes a deconstruction step
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: attacker facts: the chain from conclusion 0 at #65 to premise 0 at #64 is open: it has not ended, and it was not unfolded
path from the goal (73 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. `origin Secret` — the step that emitted Secret(~?0) → R at #0
  3. `origin K` — the step that emitted K(~?0) → isend at #2
  4. `origin KU` — the step that emitted KU(~?0) → case 2 of 5: kd_fst at #20
  5. substitute xor(~?8, pair(~?6, ~?7)) for ?5, which the context defines so
  6. solve pair(?11, ?12) = xor(xor(~?8, xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12))), pair(~?6, ~?7)) for ?10: ?10 = xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12))
  7. substitute xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12)) for ?10, which the context defines so
  8. `origin KU #19` — the step that emitted KU(xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12))) → case 1 of 6: coerce at #19
  9. `chase KD #19` — case-split the sources of KD(xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12))) → irecv at #21
  10. `chase Out #21` — case-split the sources of Out(xor(~?16, pair(~?14, ~?15))) → case 1 of 2: R at #22
  11. substitute xor(~?16, pair(~?14, ~?15)) for ?13, which the context defines so
  12. the chain (#21, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #28
  13. the chain (#28, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 1 of 5
  14. solve xor(xor(~?16, xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15))), pair(~?14, ~?15)) = xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12)) for ?18: ?18 = xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15))
  15. substitute xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15)) for ?18, which the context defines so
  16. case split on ~?8 = ~?16 → case 2 of 2: ~?8 ≠ ~?16
  17. `origin KU #31` — the step that emitted KU(xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15))) → case 1 of 6: coerce at #31
  18. `chase KD #31` — case-split the sources of KD(xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15))) → irecv at #32
  19. `chase Out #32` — case-split the sources of Out(xor(~?8, pair(~?6, ~?7))) → case 1 of 2: R at #33
  20. substitute xor(~?8, pair(~?6, ~?7)) for ?19, which the context defines so
  21. the chain (#32, 0) ~~> (#31, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #39
  22. the chain (#39, 0) ~~> (#31, 0) ends there, or takes a deconstruction step → case 1 of 5
  23. solve xor(xor(~?8, xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15))), pair(~?6, ~?7)) = xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15)) for ?24: ?24 = xor(xor(xor(xor(xor(xor(~?8, ~?16), ~?8), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?6, ~?7))
  24. substitute xor(xor(xor(xor(xor(xor(~?8, ~?16), ~?8), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?6, ~?7)) for ?24, which the context defines so
  25. case split on ~?8 = ~?22 → case 1 of 2: ~?8 = ~?8
  26. substitute ~?8 for ?22, which the context defines so
  27. `collide 8` — the steps that take Fr(~?8) coincide, and so do those that generate it
  28. #10 and #33 are one step: its nodes have one rule, and equal parameters
  29. substitute ~?7 for ?21, which the context defines so
  30. substitute ~?6 for ?20, which the context defines so
  31. the edges #33.0 → #32.0 and #10.0 → #9.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #9 = #32
  32. the edges #34.0 → #33.0 and #11.0 → #10.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #11 = #34
  33. the edges #36.0 → #33.1 and #13.0 → #10.1 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #36
  34. #13 = #36: rename #36 to #13, and keep one copy of what becomes one
  35. #11 = #34: rename #34 to #11, and keep one copy of what becomes one
  36. #9 = #32: rename #32 to #9, and keep one copy of what becomes one
  37. #10 = #33: rename #33 to #10, and keep one copy of what becomes one
  38. #15 = #38: rename #38 to #15, and keep one copy of what becomes one
  39. `origin KU #42` — the step that emitted KU(xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15))) → case 1 of 6: coerce at #42
  40. `chase KD #42` — case-split the sources of KD(xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15))) → irecv at #43
  41. `chase Out #43` — case-split the sources of Out(xor(~?28, pair(~?26, ~?27))) → case 1 of 2: R at #44
  42. substitute xor(~?28, pair(~?26, ~?27)) for ?25, which the context defines so
  43. the chain (#43, 0) ~~> (#42, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #50
  44. the chain (#50, 0) ~~> (#42, 0) ends there, or takes a deconstruction step → case 1 of 5
  45. solve xor(xor(~?28, xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27))), pair(~?26, ~?27)) = xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15)) for ?30: ?30 = xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27))
  46. substitute xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)) for ?30, which the context defines so
  47. case split on ~?16 = ~?28 → case 2 of 2: ~?16 ≠ ~?28
  48. `origin KU #53` — the step that emitted KU(xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27))) → case 1 of 6: coerce at #53
  49. `chase KD #53` — case-split the sources of KD(xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27))) → irecv at #54
  50. `chase Out #54` — case-split the sources of Out(xor(~?16, pair(~?14, ~?15))) → case 1 of 2: R at #55
  51. substitute xor(~?16, pair(~?14, ~?15)) for ?31, which the context defines so
  52. the chain (#54, 0) ~~> (#53, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #61
  53. the chain (#61, 0) ~~> (#53, 0) ends there, or takes a deconstruction step → case 1 of 5
  54. solve xor(xor(~?16, xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27))), pair(~?14, ~?15)) = xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)) for ?36: ?36 = xor(xor(xor(xor(xor(xor(~?16, ~?28), ~?16), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)), pair(~?14, ~?15))
  55. substitute xor(xor(xor(xor(xor(xor(~?16, ~?28), ~?16), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)), pair(~?14, ~?15)) for ?36, which the context defines so
  56. case split on ~?16 = ~?34 → case 1 of 2: ~?16 = ~?16
  57. substitute ~?16 for ?34, which the context defines so
  58. `collide 16` — the steps that take Fr(~?16) coincide, and so do those that generate it
  59. #22 and #55 are one step: its nodes have one rule, and equal parameters
  60. substitute ~?15 for ?33, which the context defines so
  61. substitute ~?14 for ?32, which the context defines so
  62. the edges #55.0 → #54.0 and #22.0 → #21.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #21 = #54
  63. the edges #56.0 → #55.0 and #23.0 → #22.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #23 = #56
  64. the edges #58.0 → #55.1 and #25.0 → #22.1 are one edge: one provider for a premise, one consumer for a linear conclusion → #25 = #58
  65. #25 = #58: rename #58 to #25, and keep one copy of what becomes one
  66. #23 = #56: rename #56 to #23, and keep one copy of what becomes one
  67. #21 = #54: rename #54 to #21, and keep one copy of what becomes one
  68. #22 = #55: rename #55 to #22, and keep one copy of what becomes one
  69. #27 = #60: rename #60 to #27, and keep one copy of what becomes one
  70. `origin KU #64` — the step that emitted KU(xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27))) → case 1 of 6: coerce at #64
  71. `chase KD #64` — case-split the sources of KD(xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27))) → irecv at #65
  72. `chase Out #65` — case-split the sources of Out(xor(~?40, pair(~?38, ~?39))) → case 1 of 2: R at #66
  73. substitute xor(~?40, pair(~?38, ~?39)) for ?37, which the context defines so
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #3  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #5  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #7  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #11  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #10  [Fr(~?6) ?, Fr(~?7) ?, Fr(~?8) ?]
■ #13  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #10  [Fr(~?6) ?, Fr(~?7) ?, Fr(~?8) ?]
■ #15  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #10  [Fr(~?6) ?, Fr(~?7) ?, Fr(~?8) ?]
■ #23  fr
    actions:  FreshBuiltin(~?14)
    ⤷ before #22  [Fr(~?14) ?, Fr(~?15) ?, Fr(~?16) ?]
■ #25  fr
    actions:  FreshBuiltin(~?15)
    ⤷ before #22  [Fr(~?14) ?, Fr(~?15) ?, Fr(~?16) ?]
■ #27  fr
    actions:  FreshBuiltin(~?16)
    ⤷ before #22  [Fr(~?14) ?, Fr(~?15) ?, Fr(~?16) ?]
■ #45  fr
    actions:  FreshBuiltin(~?26)
    ⤷ before #44  [Fr(~?26) ?, Fr(~?27) ?, Fr(~?28) ?]
■ #47  fr
    actions:  FreshBuiltin(~?27)
    ⤷ before #44  [Fr(~?26) ?, Fr(~?27) ?, Fr(~?28) ?]
■ #49  fr
    actions:  FreshBuiltin(~?28)
    ⤷ before #44  [Fr(~?26) ?, Fr(~?27) ?, Fr(~?28) ?]
■ #67  fr
    actions:  FreshBuiltin(~?38)
    ⤷ before #66  [Fr(~?38) ?, Fr(~?39) ?, Fr(~?40) ?]
■ #69  fr
    actions:  FreshBuiltin(~?39)
    ⤷ before #66  [Fr(~?38) ?, Fr(~?39) ?, Fr(~?40) ?]
■ #71  fr
    actions:  FreshBuiltin(~?40)
    ⤷ before #66  [Fr(~?38) ?, Fr(~?39) ?, Fr(~?40) ?]
■ #0  R
    consumes: Fr(~?0), Fr(~?2), Fr(~?3)
    actions:  Secret(~?0)
■ #10  R
    consumes: Fr(~?6), Fr(~?7), Fr(~?8)
    actions:  Secret(~?6)
    ⤷ before #9  [Out(xor(~?8, pair(~?6, ~?7)))]
■ #22  R
    consumes: Fr(~?14), Fr(~?15), Fr(~?16)
    actions:  Secret(~?14)
    ⤷ before #21  [Out(xor(~?16, pair(~?14, ~?15)))]
■ #44  R
    consumes: Fr(~?26), Fr(~?27), Fr(~?28)
    actions:  Secret(~?26)
    ⤷ before #43  [Out(xor(~?28, pair(~?26, ~?27)))]
■ #66  R
    consumes: Fr(~?38), Fr(~?39), Fr(~?40)
    actions:  Secret(~?38)
    ⤷ before #65  [Out(xor(~?40, pair(~?38, ~?39)))]
■ #9  irecv
    consumes: Out(xor(~?8, pair(~?6, ~?7)))
    ⤷ before #39  [KD(xor(~?8, pair(~?6, ~?7)))]
    ⤷ before #31  [KD(xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15))) ?]
    ⤷ before #16  [KD(xor(~?8, pair(~?6, ~?7)))]
    ⤷ before #8  [KD(~?0) ?]
■ #21  irecv
    consumes: Out(xor(~?16, pair(~?14, ~?15)))
    ⤷ before #61  [KD(xor(~?16, pair(~?14, ~?15)))]
    ⤷ before #53  [KD(xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27))) ?]
    ⤷ before #28  [KD(xor(~?16, pair(~?14, ~?15)))]
    ⤷ before #19  [KD(xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12))) ?]
■ #43  irecv
    consumes: Out(xor(~?28, pair(~?26, ~?27)))
    ⤷ before #50  [KD(xor(~?28, pair(~?26, ~?27)))]
    ⤷ before #42  [KD(xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15))) ?]
■ #65  irecv
    consumes: Out(xor(~?40, pair(~?38, ~?39)))
    ⤷ before #64  [KD(xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27)))]
■ #64  coerce
    consumes: KD(xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27)))
    actions:  KU(xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27)))
    ⤷ before #61  [KU(xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27)))]
■ #61  d_xor_0
    consumes: KD(xor(~?16, pair(~?14, ~?15))), KU(xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27)))
    ⤷ before #53  [KD(xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27))) ?]
■ #53  coerce
    consumes: KD(xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)))
    actions:  KU(xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)))
    ⤷ before #50  [KU(xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)))]
■ #50  d_xor_0
    consumes: KD(xor(~?28, pair(~?26, ~?27))), KU(xor(xor(xor(xor(~?16, ~?28), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)))
    ⤷ before #42  [KD(xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15))) ?]
■ #42  coerce
    consumes: KD(xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15)))
    actions:  KU(xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15)))
    ⤷ before #39  [KU(xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15)))]
■ #39  d_xor_0
    consumes: KD(xor(~?8, pair(~?6, ~?7))), KU(xor(xor(~?16, pair(?11, ?12)), pair(~?14, ~?15)))
    ⤷ before #31  [KD(xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15))) ?]
■ #31  coerce
    consumes: KD(xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15)))
    actions:  KU(xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15)))
    ⤷ before #28  [KU(xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15)))]
■ #28  d_xor_0
    consumes: KD(xor(~?16, pair(~?14, ~?15))), KU(xor(xor(xor(xor(~?8, ~?16), pair(~?6, ~?7)), pair(?11, ?12)), pair(~?14, ~?15)))
    ⤷ before #19  [KD(xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12))) ?]
■ #19  coerce
    consumes: KD(xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12)))
    actions:  KU(xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12)))
    ⤷ before #16  [KU(xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12)))]
■ #16  d_xor_0
    consumes: KD(xor(~?8, pair(~?6, ~?7))), KU(xor(xor(~?8, pair(~?6, ~?7)), pair(?11, ?12)))
    ⤷ before #20  [KD(pair(?11, ?12))]
    ⤷ before #8  [KD(~?0) ?]
■ #20  kd_fst
    consumes: KD(pair(?11, ?12))
    ⤷ before #8  [KD(~?0) ?]
■ #8  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: (#65, 0) ~~> (#64, 0); (#61, 0) ~~> (#53, 0); (#21, 0) ~~> (#53, 0); ~?16 ≠ ~?28; (#50, 0) ~~> (#42, 0); (#43, 0) ~~> (#42, 0); (#39, 0) ~~> (#31, 0); (#9, 0) ~~> (#31, 0); ~?8 ≠ ~?16; (#28, 0) ~~> (#19, 0); (#21, 0) ~~> (#19, 0); (#20, 0) ~~> (#8, 0); (#16, 0) ~~> (#8, 0); (#9, 0) ~~> (#8, 0); (∃#1. K(~?0) @ #1)
59 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#65, 0) ~~> (#64, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?27 = ~?28
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out #68` — case-split the sources of Out(?39)
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD #65` — case-split the sources of KD(xor(xor(xor(~?28, $?39), pair(?11, ?12)), pair(~?26, ~?27)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU #70` — the step that emitted KU(xor(xor(xor(xor(~?28, $?39), ?40), pair(?11, ?12)), pair(~?26, ~?27)))
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD #65` — case-split the sources of KD(xor(xor(xor(~?28, ~?39), pair(?11, ?12)), pair(~?26, ~?27)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU #71` — the step that emitted KU(xor(xor(xor(xor(~?28, ~?39), ?40), pair(?11, ?12)), pair(~?26, ~?27)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #65` — the step that emitted KU(xor(xor(xor(~?28, pair(?11, ?12)), pair(~?26, ~?27)), pair(?39, ?40)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #70` — the step that emitted KU(xor(xor(xor(xor(~?28, ?37), ?39), pair(?11, ?12)), pair(~?26, ~?27)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #64` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?16, ~?28), ~?34), pair(?11, ?12)), pair(~?14, ~?15)), pair(~?26, ~?27)), pair(~?32, ~?33)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #64` — the step that emitted KU(xor(xor(~?34, pair(~?32, ~?33)), pair(?37, ?38)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #64` — the step that emitted KU(xor(xor(~?34, pair(~?32, ~?33)), pair(?37, ?38)))
  … and 47 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : secret_s := by
  unfold secret_s
  certify using Sources.graphSources

end XorPairGap

end Tamalean.Test.Attacker
