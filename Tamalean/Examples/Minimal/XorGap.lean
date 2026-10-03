import Tamalean.Core
import Tamalean.Theories.Xor

/-!
# The xor deconstruction gap, closed: Tamarin's attack on `secret_s`, kernel-checked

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
and the attack goes through.  `secret_s_attack` below checks it as an 11-step witness
(`witness`):

    fr ~s, fr ~t, fr ~m, R,
    irecv (<~s,~t> ⊕ ~m), irecv ~m, coerce ~m,
    d_xor_0 : [KD(<~s,~t> ⊕ ~m), KU(~m)] --> [KD(<~s,~t>)]
    kd_fst  : [KD(<~s,~t>)] --> [KD(~s)]
    coerce ~s, isend ~s   -- K(~s)

The `tamarin_theory` block is Tamarin's model verbatim, except that `pair`, `fst`, `snd`
are spelled out (Tamalean has no built-in pairing) and `XOR` is written `⊕`.
-/

namespace Tamalean.Examples.Minimal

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

/-! ## The property -/

def secret_s : Prop :=
  tamarinProperty
    All s #i.
      Secret(s) @ #i ==> not (Ex #j. K(s) @ #j)

/-! ## The attack trace -/

namespace Attack

private abbrev Term := protocolSig.GTerm
private abbrev N : Term → Term := registry.theory.normTerm

private def sT : Term := .fresh 0
private def tT : Term := .fresh 1
private def mT : Term := .fresh 2
private def pairT (a b : Term) : Term := .func .pair [a, b]
private def xorT (a b : Term) : Term := .func .xor [a, b]

/-- The first output, `<~s,~t> ⊕ ~m`, as the registry normalizes it. -/
private def C : Term := N (xorT (pairT sT tT) mT)
/-- What `d_xor_0` concludes from `KD C` and `KU ~m`: the cancelled `<~s,~t>`. -/
private def P : Term := N (xorT C mT)

/-- The cancellation, evaluated: `(<~s,~t> ⊕ ~m) ⊕ ~m = <~s,~t>`. -/
example : P = pairT sT tT := by decide +kernel

/-- **The attack**, the eleven steps of the module doc. -/
def attack : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [sT]), ("fr", [tT]), ("fr", [mT]), ("R", [sT, tT, mT]),
   ("irecv", [C]), ("irecv", [mT]), ("coerce", [mT]),
   ("d_xor_0", [C, mT]), ("kd_fst", [sT, tT]),
   ("coerce", [sT]), ("isend", [sT])]

end Attack

/-- **`secret_s` is false** (modulo xor with the pair projections), as Tamarin reports.  The
witness uses the attacker's theory deconstruction `d_xor_0`; without it this trace does
not exist. -/
theorem secret_s_attack : ¬ secret_s := by
  witness Attack.attack

end XorPairGap

end Tamalean.Examples.Minimal
