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
The model's source, the table entry of `KU` of a fresh name, has such extractions as cases, and
`certify` finds the attack (below).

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

Over the model's table entry (above), `certify` finds the attack.  In the case through `kd_fst`
the search solves the key of `d_xor_0` from the received sum and `fst`'s premise `<?11, ?12>`:
`~m ⊕ <~s, ~t> ⊕ <?11, ?12>`.  It splits the two pairs' arguments, `?11 = ~s` and `?12 = ~t`, as
Tamarin's unification of the two pairs decomposes them.  Where one of them differs, the key
cancels all of the received sum, which `kdUnadmittedKey` excludes.  Where both are equal, the key
is `~m`, which the attacker receives in `R`'s second output: the attack. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (11 steps; ~n is a fresh name, $c a public name):
   0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
   1. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
   2. fr: [] --[FreshBuiltin(~3)]-> [Fr(~3)]
   3. R: [Fr(~0), Fr(~2), Fr(~3)] --[Secret(~0)]-> [Out(xor(~3, pair(~0, ~2))), Out(~3)]
   4. irecv: [Out(xor(~3, pair(~0, ~2)))] --[]-> [KD(xor(~3, pair(~0, ~2)))]
   5. irecv: [Out(~3)] --[]-> [KD(~3)]
   6. coerce: [KD(~3)] --[KU(~3)]-> [KU(~3)]
   7. d_xor_0: [KD(xor(~3, pair(~0, ~2))), KU(~3)] --[]-> [KD(pair(~0, ~2))]
   8. kd_fst: [KD(pair(~0, ~2))] --[]-> [KD(~0)]
   9. coerce: [KD(~0)] --[KU(~0)]-> [KU(~0)]
  10. isend: [KU(~0)] --[K(~0)]-> [In(~0)]
-/
#guard_msgs in
example : secret_s := by
  unfold secret_s
  certify using Sources.graphSources

end XorPairGap

end Tamalean.Test.Attacker
