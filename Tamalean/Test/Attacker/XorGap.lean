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
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: the chain (#64, 0) ~~> (#63, 0) ends there, or takes a deconstruction step
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: attacker facts: the chain from conclusion 0 at #64 to premise 0 at #63 is open: it has not ended, and it was not unfolded
path from the goal (43 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. `origin Secret` — the step that emitted Secret(~?0) → R at #0
  3. `origin K` — the step that emitted K(~?0) → isend at #2
  4. `origin KU` — the step that emitted KU(~?0) → case 1 of 5: d_xor_0 at #16
  5. substitute xor(~?8, pair(~?6, ~?7)) for ?5, which the context defines so
  6. solve xor(xor(~?8, xor(xor(~?0, ~?8), pair(~?6, ~?7))), pair(~?6, ~?7)) = ~?0 for ?10: ?10 = xor(xor(~?0, ~?8), pair(~?6, ~?7))
  7. substitute xor(xor(~?0, ~?8), pair(~?6, ~?7)) for ?10, which the context defines so
  8. `origin KU #19` — the step that emitted KU(xor(xor(~?0, ~?8), pair(~?6, ~?7))) → case 1 of 6: coerce at #19
  9. `chase KD #19` — case-split the sources of KD(xor(xor(~?0, ~?8), pair(~?6, ~?7))) → irecv at #20
  10. `chase Out #20` — case-split the sources of Out(xor(~?14, pair(~?12, ~?13))) → case 1 of 2: R at #21
  11. substitute xor(~?14, pair(~?12, ~?13)) for ?11, which the context defines so
  12. the chain (#20, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #27
  13. the chain (#27, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 1 of 5
  14. solve xor(xor(~?14, xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13))), pair(~?12, ~?13)) = xor(xor(~?0, ~?8), pair(~?6, ~?7)) for ?16: ?16 = xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13))
  15. substitute xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13)) for ?16, which the context defines so
  16. `origin KU #30` — the step that emitted KU(xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13))) → case 1 of 6: coerce at #30
  17. `chase KD #30` — case-split the sources of KD(xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13))) → irecv at #31
  18. `chase Out #31` — case-split the sources of Out(xor(~?20, pair(~?18, ~?19))) → case 1 of 2: R at #32
  19. substitute xor(~?20, pair(~?18, ~?19)) for ?17, which the context defines so
  20. the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #38
  21. the chain (#38, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 1 of 5
  22. solve xor(xor(~?20, xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19))), pair(~?18, ~?19)) = xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13)) for ?22: ?22 = xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19))
  23. substitute xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)) for ?22, which the context defines so
  24. `origin KU #41` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19))) → case 1 of 6: coerce at #41
  25. `chase KD #41` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19))) → irecv at #42
  26. `chase Out #42` — case-split the sources of Out(xor(~?26, pair(~?24, ~?25))) → case 1 of 2: R at #43
  27. substitute xor(~?26, pair(~?24, ~?25)) for ?23, which the context defines so
  28. the chain (#42, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #49
  29. the chain (#49, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 1 of 5
  30. solve xor(xor(~?26, xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25))), pair(~?24, ~?25)) = xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)) for ?28: ?28 = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25))
  31. substitute xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)) for ?28, which the context defines so
  32. `origin KU #52` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25))) → case 1 of 6: coerce at #52
  33. `chase KD #52` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25))) → irecv at #53
  34. `chase Out #53` — case-split the sources of Out(xor(~?32, pair(~?30, ~?31))) → case 1 of 2: R at #54
  35. substitute xor(~?32, pair(~?30, ~?31)) for ?29, which the context defines so
  36. the chain (#53, 0) ~~> (#52, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #60
  37. the chain (#60, 0) ~~> (#52, 0) ends there, or takes a deconstruction step → case 1 of 5
  38. solve xor(xor(~?32, xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31))), pair(~?30, ~?31)) = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)) for ?34: ?34 = xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31))
  39. substitute xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)) for ?34, which the context defines so
  40. `origin KU #63` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31))) → case 1 of 6: coerce at #63
  41. `chase KD #63` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31))) → irecv at #64
  42. `chase Out #64` — case-split the sources of Out(xor(~?38, pair(~?36, ~?37))) → case 1 of 2: R at #65
  43. substitute xor(~?38, pair(~?36, ~?37)) for ?35, which the context defines so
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
■ #22  fr
    actions:  FreshBuiltin(~?12)
    ⤷ before #21  [Fr(~?12) ?, Fr(~?13) ?, Fr(~?14) ?]
■ #24  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #21  [Fr(~?12) ?, Fr(~?13) ?, Fr(~?14) ?]
■ #26  fr
    actions:  FreshBuiltin(~?14)
    ⤷ before #21  [Fr(~?12) ?, Fr(~?13) ?, Fr(~?14) ?]
■ #33  fr
    actions:  FreshBuiltin(~?18)
    ⤷ before #32  [Fr(~?18) ?, Fr(~?19) ?, Fr(~?20) ?]
■ #35  fr
    actions:  FreshBuiltin(~?19)
    ⤷ before #32  [Fr(~?18) ?, Fr(~?19) ?, Fr(~?20) ?]
■ #37  fr
    actions:  FreshBuiltin(~?20)
    ⤷ before #32  [Fr(~?18) ?, Fr(~?19) ?, Fr(~?20) ?]
■ #44  fr
    actions:  FreshBuiltin(~?24)
    ⤷ before #43  [Fr(~?24) ?, Fr(~?25) ?, Fr(~?26) ?]
■ #46  fr
    actions:  FreshBuiltin(~?25)
    ⤷ before #43  [Fr(~?24) ?, Fr(~?25) ?, Fr(~?26) ?]
■ #48  fr
    actions:  FreshBuiltin(~?26)
    ⤷ before #43  [Fr(~?24) ?, Fr(~?25) ?, Fr(~?26) ?]
■ #55  fr
    actions:  FreshBuiltin(~?30)
    ⤷ before #54  [Fr(~?30) ?, Fr(~?31) ?, Fr(~?32) ?]
■ #57  fr
    actions:  FreshBuiltin(~?31)
    ⤷ before #54  [Fr(~?30) ?, Fr(~?31) ?, Fr(~?32) ?]
■ #59  fr
    actions:  FreshBuiltin(~?32)
    ⤷ before #54  [Fr(~?30) ?, Fr(~?31) ?, Fr(~?32) ?]
■ #66  fr
    actions:  FreshBuiltin(~?36)
    ⤷ before #65  [Fr(~?36) ?, Fr(~?37) ?, Fr(~?38) ?]
■ #68  fr
    actions:  FreshBuiltin(~?37)
    ⤷ before #65  [Fr(~?36) ?, Fr(~?37) ?, Fr(~?38) ?]
■ #70  fr
    actions:  FreshBuiltin(~?38)
    ⤷ before #65  [Fr(~?36) ?, Fr(~?37) ?, Fr(~?38) ?]
■ #0  R
    consumes: Fr(~?0), Fr(~?2), Fr(~?3)
    actions:  Secret(~?0)
■ #10  R
    consumes: Fr(~?6), Fr(~?7), Fr(~?8)
    actions:  Secret(~?6)
    ⤷ before #9  [Out(xor(~?8, pair(~?6, ~?7)))]
■ #21  R
    consumes: Fr(~?12), Fr(~?13), Fr(~?14)
    actions:  Secret(~?12)
    ⤷ before #20  [Out(xor(~?14, pair(~?12, ~?13)))]
■ #32  R
    consumes: Fr(~?18), Fr(~?19), Fr(~?20)
    actions:  Secret(~?18)
    ⤷ before #31  [Out(xor(~?20, pair(~?18, ~?19)))]
■ #43  R
    consumes: Fr(~?24), Fr(~?25), Fr(~?26)
    actions:  Secret(~?24)
    ⤷ before #42  [Out(xor(~?26, pair(~?24, ~?25)))]
■ #54  R
    consumes: Fr(~?30), Fr(~?31), Fr(~?32)
    actions:  Secret(~?30)
    ⤷ before #53  [Out(xor(~?32, pair(~?30, ~?31)))]
■ #65  R
    consumes: Fr(~?36), Fr(~?37), Fr(~?38)
    actions:  Secret(~?36)
    ⤷ before #64  [Out(xor(~?38, pair(~?36, ~?37)))]
■ #9  irecv
    consumes: Out(xor(~?8, pair(~?6, ~?7)))
    ⤷ before #16  [KD(xor(~?8, pair(~?6, ~?7)))]
    ⤷ before #8  [KD(~?0) ?]
■ #20  irecv
    consumes: Out(xor(~?14, pair(~?12, ~?13)))
    ⤷ before #27  [KD(xor(~?14, pair(~?12, ~?13)))]
    ⤷ before #19  [KD(xor(xor(~?0, ~?8), pair(~?6, ~?7))) ?]
■ #31  irecv
    consumes: Out(xor(~?20, pair(~?18, ~?19)))
    ⤷ before #38  [KD(xor(~?20, pair(~?18, ~?19)))]
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13))) ?]
■ #42  irecv
    consumes: Out(xor(~?26, pair(~?24, ~?25)))
    ⤷ before #49  [KD(xor(~?26, pair(~?24, ~?25)))]
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19))) ?]
■ #53  irecv
    consumes: Out(xor(~?32, pair(~?30, ~?31)))
    ⤷ before #60  [KD(xor(~?32, pair(~?30, ~?31)))]
    ⤷ before #52  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25))) ?]
■ #64  irecv
    consumes: Out(xor(~?38, pair(~?36, ~?37)))
    ⤷ before #63  [KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))]
■ #63  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
    ⤷ before #60  [KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))]
■ #60  d_xor_0
    consumes: KD(xor(~?32, pair(~?30, ~?31))), KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
    ⤷ before #52  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25))) ?]
■ #52  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)))
    ⤷ before #49  [KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)))]
■ #49  d_xor_0
    consumes: KD(xor(~?26, pair(~?24, ~?25))), KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)))
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19))) ?]
■ #41  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)))
    actions:  KU(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)))
    ⤷ before #38  [KU(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)))]
■ #38  d_xor_0
    consumes: KD(xor(~?20, pair(~?18, ~?19))), KU(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)))
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13))) ?]
■ #30  coerce
    consumes: KD(xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13)))
    actions:  KU(xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13)))
    ⤷ before #27  [KU(xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13)))]
■ #27  d_xor_0
    consumes: KD(xor(~?14, pair(~?12, ~?13))), KU(xor(xor(xor(xor(~?0, ~?8), ~?14), pair(~?6, ~?7)), pair(~?12, ~?13)))
    ⤷ before #19  [KD(xor(xor(~?0, ~?8), pair(~?6, ~?7))) ?]
■ #19  coerce
    consumes: KD(xor(xor(~?0, ~?8), pair(~?6, ~?7)))
    actions:  KU(xor(xor(~?0, ~?8), pair(~?6, ~?7)))
    ⤷ before #16  [KU(xor(xor(~?0, ~?8), pair(~?6, ~?7)))]
■ #16  d_xor_0
    consumes: KD(xor(~?8, pair(~?6, ~?7))), KU(xor(xor(~?0, ~?8), pair(~?6, ~?7)))
    ⤷ before #8  [KD(~?0) ?]
■ #8  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: (#64, 0) ~~> (#63, 0); (#60, 0) ~~> (#52, 0); (#53, 0) ~~> (#52, 0); (#49, 0) ~~> (#41, 0); (#42, 0) ~~> (#41, 0); (#38, 0) ~~> (#30, 0); (#31, 0) ~~> (#30, 0); (#27, 0) ~~> (#19, 0); (#20, 0) ~~> (#19, 0); (#16, 0) ~~> (#8, 0); (#9, 0) ~~> (#8, 0); (∃#1. K(~?0) @ #1)
94 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#64, 0) ~~> (#63, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out #67` — case-split the sources of Out(?37)
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD #64` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), $?37), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU #69` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), $?37), ?38), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD #64` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), ~?37), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU #70` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), ~?37), ?38), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD #69` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), ?35), ?37), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #67` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), ?35), $?39), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #67` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), ?35), ~?39), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #72` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), ?35), ?37), ?39), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #67` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), ?35), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)), pair(?39, ?40)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #64` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?8), ~?14), ~?20), ~?26), ~?32), pair(~?6, ~?7)), pair(~?12, ~?13)), pair(~?18, ~?19)), pair(~?24, ~?25)), pair(~?30, ~?31)), pair(?37, ?38)))
  … and 82 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : secret_s := by
  unfold secret_s
  certify using Sources.graphSources

end XorPairGap

end Tamalean.Test.Attacker
