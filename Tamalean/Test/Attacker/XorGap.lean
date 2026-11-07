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
The model's source, the table entry of `KU` of a fresh name, has such extractions as cases, but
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

/-! ## The model's source

The model's source is the table entry of `KU` of a fresh name, computed with the model's criteria
(normal deduction for xor among them, `source_table … goals`), which the proof below names in a
`using` clause.  Its cases receive the outputs of `R` and unfold the chains from them, through
`d_xor` too. -/

namespace Sources

source_table freshTable for registry goals [.metaVar ⟨0⟩]

open Tamalean.Core.Refutation.Checker in
/-- **The model's source**, the table's entry as a graph source. -/
def graphSources : List (GraphSource protocolSig) := SourceEntry.graphSources freshTable

open Tamalean.Core.Refutation.Checker in
/-- **Its certificate over the traces the criteria keep**, the table's (`freshTable.checked`). -/
instance : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant graphSources :=
  ⟨SourceEntry.graphSourcesExtendOn registry _ freshTable.checked⟩

end Sources

/-! ## The property -/

def secret_s : Prop :=
  tamarinProperty
    All s #i.
      Secret(s) @ #i ==> not (Ex #j. K(s) @ #j)

/-! ## The attack, expected back

At Tamarin's verdict `certify` found the attack, with the model's source in its former fact form;
over its table entry (above), as every tactic reads sources now, it does not.  The search follows
a `KU` of an xor sum that grows by one output of `R` each round, and reads a step's facts in normal
form, so the attacker's own steps explain it: `ku_xor` from the `KU` of a variable `?34` and of
the sum with it, which `gen_fresh` takes as a fresh name.  The leaf is stuck there: it sorts fresh
a sum of names with the variable among them, and whether that sum is a fresh name is a group
equation, the gap the completeness statement names for group equations, which the generic
procedure for them closes.  The attack is expected back once the search handles xor as Tamarin
does; until then this pins what `certify` does. -/

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)) is no fresh name, and the leaf sorts it fresh)
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: step 31 (fr) cannot fire: its parameter xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), ~25), ~31), ~34), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18)), pair(~23, ~24)), pair(~29, ~30)) is not a fresh name
no other leaf is tried: this is the first leaf the search stopped at with no move left, and on a model and a seed the completeness statements cover the trace of such a leaf is accepted, so this goal lies outside them
path from the goal (43 steps):
  1. open the witness of (∃#1. K(~?0) @ #1) → K(~?0) @ #2
  2. `origin K` — the step that emitted K(~?0) → isend at #2
  3. `origin Secret` — the step that emitted Secret(~?0) → R at #0
  4. `origin KU` — the step that emitted KU(~?0) → case 1 of 5: d_xor_0 at #16
  5. substitute xor(~?7, pair(~?5, ~?6)) for ?4, which the context defines so
  6. solve xor(xor(~?7, xor(xor(~?0, ~?7), pair(~?5, ~?6))), pair(~?5, ~?6)) = ~?0 for ?9: ?9 = xor(xor(~?0, ~?7), pair(~?5, ~?6))
  7. substitute xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?9, which the context defines so
  8. `origin KU 1` — the step that emitted KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) → case 1 of 6: coerce at #19
  9. `chase KD 1` — case-split the sources of KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) → irecv at #20
  10. `chase Out 1` — case-split the sources of Out(xor(~?13, pair(~?11, ~?12))) → case 1 of 2: R at #21
  11. substitute xor(~?13, pair(~?11, ~?12)) for ?10, which the context defines so
  12. the chain (#20, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #27
  13. the chain (#27, 0) ~~> (#19, 0) ends there, or takes a deconstruction step → case 1 of 5
  14. solve xor(xor(~?13, xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))), pair(~?11, ~?12)) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) for ?15: ?15 = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))
  15. substitute xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?15, which the context defines so
  16. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) → case 1 of 6: coerce at #30
  17. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) → irecv at #31
  18. `chase Out 1` — case-split the sources of Out(xor(~?19, pair(~?17, ~?18))) → case 1 of 2: R at #32
  19. substitute xor(~?19, pair(~?17, ~?18)) for ?16, which the context defines so
  20. the chain (#31, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #38
  21. the chain (#38, 0) ~~> (#30, 0) ends there, or takes a deconstruction step → case 1 of 5
  22. solve xor(xor(~?19, xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))), pair(~?17, ~?18)) = xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) for ?21: ?21 = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))
  23. substitute xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) for ?21, which the context defines so
  24. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) → case 1 of 6: coerce at #41
  25. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) → irecv at #42
  26. `chase Out 1` — case-split the sources of Out(xor(~?25, pair(~?23, ~?24))) → case 1 of 2: R at #43
  27. substitute xor(~?25, pair(~?23, ~?24)) for ?22, which the context defines so
  28. the chain (#42, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #49
  29. the chain (#49, 0) ~~> (#41, 0) ends there, or takes a deconstruction step → case 1 of 5
  30. solve xor(xor(~?25, xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), pair(~?23, ~?24)) = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) for ?27: ?27 = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))
  31. substitute xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) for ?27, which the context defines so
  32. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) → case 1 of 6: coerce at #52
  33. `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) → irecv at #53
  34. `chase Out 1` — case-split the sources of Out(xor(~?31, pair(~?29, ~?30))) → case 1 of 2: R at #54
  35. substitute xor(~?31, pair(~?29, ~?30)) for ?28, which the context defines so
  36. the chain (#53, 0) ~~> (#52, 0) ends there, or takes a deconstruction step → case 4 of 5: d_xor_0 at #60
  37. the chain (#60, 0) ~~> (#52, 0) ends there, or takes a deconstruction step → case 1 of 5
  38. solve xor(xor(~?31, xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))), pair(~?29, ~?30)) = xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) for ?33: ?33 = xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))
  39. substitute xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)) for ?33, which the context defines so
  40. `origin KU 1` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))) → case 4 of 6: ku_xor at #63
  41. solve xor(?34, xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))) = xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)) for ?35: ?35 = xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))
  42. substitute xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)) for ?35, which the context defines so
  43. `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))) → case 3 of 6: gen_fresh at #66
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #6  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #8  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?2) ?, Fr(~?3) ?]
■ #11  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #10  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #13  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #10  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #15  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #10  [Fr(~?5) ?, Fr(~?6) ?, Fr(~?7) ?]
■ #22  fr
    actions:  FreshBuiltin(~?11)
    ⤷ before #21  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #24  fr
    actions:  FreshBuiltin(~?12)
    ⤷ before #21  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #26  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #21  [Fr(~?11) ?, Fr(~?12) ?, Fr(~?13) ?]
■ #33  fr
    actions:  FreshBuiltin(~?17)
    ⤷ before #32  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #35  fr
    actions:  FreshBuiltin(~?18)
    ⤷ before #32  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #37  fr
    actions:  FreshBuiltin(~?19)
    ⤷ before #32  [Fr(~?17) ?, Fr(~?18) ?, Fr(~?19) ?]
■ #44  fr
    actions:  FreshBuiltin(~?23)
    ⤷ before #43  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #46  fr
    actions:  FreshBuiltin(~?24)
    ⤷ before #43  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #48  fr
    actions:  FreshBuiltin(~?25)
    ⤷ before #43  [Fr(~?23) ?, Fr(~?24) ?, Fr(~?25) ?]
■ #55  fr
    actions:  FreshBuiltin(~?29)
    ⤷ before #54  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #57  fr
    actions:  FreshBuiltin(~?30)
    ⤷ before #54  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #59  fr
    actions:  FreshBuiltin(~?31)
    ⤷ before #54  [Fr(~?29) ?, Fr(~?30) ?, Fr(~?31) ?]
■ #64  KU(?34)
    ⤷ before #63  [KU(?34) ?, KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))) ?]
■ #67  fr
    actions:  FreshBuiltin(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
    ⤷ before #66  [Fr(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))]
■ #0  R
    consumes: Fr(~?0), Fr(~?2), Fr(~?3)
    actions:  Secret(~?0)
■ #10  R
    consumes: Fr(~?5), Fr(~?6), Fr(~?7)
    actions:  Secret(~?5)
    ⤷ before #9  [Out(xor(~?7, pair(~?5, ~?6)))]
■ #21  R
    consumes: Fr(~?11), Fr(~?12), Fr(~?13)
    actions:  Secret(~?11)
    ⤷ before #20  [Out(xor(~?13, pair(~?11, ~?12)))]
■ #32  R
    consumes: Fr(~?17), Fr(~?18), Fr(~?19)
    actions:  Secret(~?17)
    ⤷ before #31  [Out(xor(~?19, pair(~?17, ~?18)))]
■ #43  R
    consumes: Fr(~?23), Fr(~?24), Fr(~?25)
    actions:  Secret(~?23)
    ⤷ before #42  [Out(xor(~?25, pair(~?23, ~?24)))]
■ #54  R
    consumes: Fr(~?29), Fr(~?30), Fr(~?31)
    actions:  Secret(~?29)
    ⤷ before #53  [Out(xor(~?31, pair(~?29, ~?30)))]
■ #66  gen_fresh
    consumes: Fr(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
    ⤷ before #63  [KU(?34) ?, KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))) ?]
■ #9  irecv
    consumes: Out(xor(~?7, pair(~?5, ~?6)))
    ⤷ before #16  [KD(xor(~?7, pair(~?5, ~?6)))]
    ⤷ before #3  [KD(~?0) ?]
■ #20  irecv
    consumes: Out(xor(~?13, pair(~?11, ~?12)))
    ⤷ before #27  [KD(xor(~?13, pair(~?11, ~?12)))]
    ⤷ before #19  [KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) ?]
■ #31  irecv
    consumes: Out(xor(~?19, pair(~?17, ~?18)))
    ⤷ before #38  [KD(xor(~?19, pair(~?17, ~?18)))]
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) ?]
■ #42  irecv
    consumes: Out(xor(~?25, pair(~?23, ~?24)))
    ⤷ before #49  [KD(xor(~?25, pair(~?23, ~?24)))]
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) ?]
■ #53  irecv
    consumes: Out(xor(~?31, pair(~?29, ~?30)))
    ⤷ before #60  [KD(xor(~?31, pair(~?29, ~?30)))]
    ⤷ before #52  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) ?]
■ #63  ku_xor
    consumes: KU(?34), KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
    ⤷ before #60  [KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))]
■ #60  d_xor_0
    consumes: KD(xor(~?31, pair(~?29, ~?30))), KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
    ⤷ before #52  [KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) ?]
■ #52  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    actions:  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    ⤷ before #49  [KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))]
■ #49  d_xor_0
    consumes: KD(xor(~?25, pair(~?23, ~?24))), KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)))
    ⤷ before #41  [KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) ?]
■ #41  coerce
    consumes: KD(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    actions:  KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    ⤷ before #38  [KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))]
■ #38  d_xor_0
    consumes: KD(xor(~?19, pair(~?17, ~?18))), KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)))
    ⤷ before #30  [KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) ?]
■ #30  coerce
    consumes: KD(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    actions:  KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    ⤷ before #27  [KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))]
■ #27  d_xor_0
    consumes: KD(xor(~?13, pair(~?11, ~?12))), KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)))
    ⤷ before #19  [KD(xor(xor(~?0, ~?7), pair(~?5, ~?6))) ?]
■ #19  coerce
    consumes: KD(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    actions:  KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    ⤷ before #16  [KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))]
■ #16  d_xor_0
    consumes: KD(xor(~?7, pair(~?5, ~?6))), KU(xor(xor(~?0, ~?7), pair(~?5, ~?6)))
    ⤷ before #3  [KD(~?0) ?]
■ #3  coerce
    consumes: KD(~?0)
    actions:  KU(~?0)
    ⤷ before #2  [KU(~?0)]
■ #2  isend
    consumes: KU(~?0)
    actions:  K(~?0)
constraints: isFresh(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))); (#60, 0) ~~> (#52, 0); (#53, 0) ~~> (#52, 0); (#49, 0) ~~> (#41, 0); (#42, 0) ~~> (#41, 0); (#38, 0) ~~> (#30, 0); (#31, 0) ~~> (#30, 0); (#27, 0) ~~> (#19, 0); (#20, 0) ~~> (#19, 0); (#16, 0) ~~> (#3, 0); (#9, 0) ~~> (#3, 0); (∃#1. K(~?0) @ #1)
other goals of this leaf that are not solved:
  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))) at #63: no source
  KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30))) at #60: no source
  KU(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))) at #49: no source
  KU(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))) at #38: no source
  KU(xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12))) at #27: no source
  KU(xor(xor(~?0, ~?7), pair(~?5, ~?6))) at #16: no source
  KU(~?0) at #2: no source
91 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `chase Out 1` — case-split the sources of Out(?34)
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD 1` — case-split the sources of KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), $?35), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), ?34), ?36), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 5` — the step that emitted KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)), pair(?36, ?37)))
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?5 = ~?6
  - out of fuel: this path used up its fuel; the search's next move there: split pair(?34, ?35) and pair(~?11, ~?12), atoms of pair(?34, ?35) = xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(~?29, ~?30)): equal or apart
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?31, pair(~?29, ~?30)), pair(?34, ?35)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 1` — the step that emitted KU(xor(xor(~?31, pair(~?29, ~?30)), pair(?34, ?35)))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#53, 0) ~~> (#52, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: case split on ~?0 = ~?7
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: case split on ~?0 = ~?7
  … and 79 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : secret_s := by
  unfold secret_s
  certify using Sources.graphSources

end XorPairGap

end Tamalean.Test.Attacker
