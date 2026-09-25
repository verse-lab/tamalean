import TamaleanCore.TamarinFrontend
import TamaleanCore.DSL
import TamaleanTheories.Xor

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
and the attack goes through.  `secret_s_attack` below replays it as an explicit 11-step
trace:

    fr ~s, fr ~t, fr ~m, R,
    irecv (<~s,~t> ⊕ ~m), irecv ~m, coerce ~m,
    d_xor_0 : [KD(<~s,~t> ⊕ ~m), KU(~m)] --> [KD(<~s,~t>)]
    kd_fst  : [KD(<~s,~t>)] --> [KD(~s)]
    coerce ~s, isend ~s   -- K(~s)

The `tamarin_theory` block is Tamarin's model verbatim, except that `pair`, `fst`, `snd`
are spelled out (Tamalean has no built-in pairing) and `XOR` is written `⊕`.
-/

namespace TamaleanMinimalExample

open TamaleanCore.Frontend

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

open TamaleanCore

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

private def vals (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

private def mkStep (r : GLawfulProtocolRule protocolSig)
    (v : protocolSig.TermValuation) : GStep protocolSig where
  lawfulRule := r
  valuation := v
  theory := registry.theory

/-- The theory-deconstruction rule `d_xor_0`, as the registry lists it. -/
private def dXor0 : GLawfulProtocolRule protocolSig :=
  ⟨AttackerRules.kdTheoryRule protocolSig .xor 0, .attacker,
    AttackerRules.kdTheoryRule_valid protocolSig .xor 0 rfl⟩

private theorem dXor0_mem : dXor0 ∈ registry.rules := by decide

private def s01 := mkStep (AttackerRules.fr protocolSig) (vals [sT])
private def s02 := mkStep (AttackerRules.fr protocolSig) (vals [tT])
private def s03 := mkStep (AttackerRules.fr protocolSig) (vals [mT])
private def s04 := mkStep R (vals [sT, tT, mT])
private def s05 := mkStep (AttackerRules.irecv protocolSig) (vals [C])
private def s06 := mkStep (AttackerRules.irecv protocolSig) (vals [mT])
private def s07 := mkStep (AttackerRules.coerce protocolSig) (vals [mT])
private def s08 := mkStep dXor0 (vals [C, mT])
private def s09 := mkStep (AttackerRules.kdApply protocolSig fstAxiom) (vals [sT, tT])
private def s10 := mkStep (AttackerRules.coerce protocolSig) (vals [sT])
private def s11 := mkStep (AttackerRules.isend protocolSig) (vals [sT])

private def K05 : Finset (GFact protocolSig) := {.KD C}
private def K06 : Finset (GFact protocolSig) := K05 ∪ {.KD mT}
private def K07 : Finset (GFact protocolSig) := K06 ∪ {.KU mT}
private def K08 : Finset (GFact protocolSig) := K07 ∪ {.KD P}
private def K09 : Finset (GFact protocolSig) := K08 ∪ {.KD sT}
private def K10 : Finset (GFact protocolSig) := K09 ∪ {.KU sT}

private def st00 : GState protocolSig := initialState
private def st01 : GState protocolSig := ⟨{.Fr sT}, ∅⟩
private def st02 : GState protocolSig := ⟨{.Fr sT, .Fr tT}, ∅⟩
private def st03 : GState protocolSig := ⟨{.Fr sT, .Fr tT, .Fr mT}, ∅⟩
private def st04 : GState protocolSig := ⟨{.Out C, .Out mT}, ∅⟩
private def st05 : GState protocolSig := ⟨{.Out mT}, K05⟩
private def st06 : GState protocolSig := ⟨0, K06⟩
private def st07 : GState protocolSig := ⟨0, K07⟩
private def st08 : GState protocolSig := ⟨0, K08⟩
private def st09 : GState protocolSig := ⟨0, K09⟩
private def st10 : GState protocolSig := ⟨0, K10⟩
private def st11 : GState protocolSig := ⟨{.In sT}, K10⟩

private def t01 : GTransition registry st00 s01 st01 :=
  .mk' s01 ⟨0, ∅⟩ (by simp [s01, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t02 : GTransition registry st01 s02 st02 :=
  .mk' s02 st01 (by simp [s02, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t03 : GTransition registry st02 s03 st03 :=
  .mk' s03 st02 (by simp [s03, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t04 : GTransition registry st03 s04 st04 :=
  .mk' s04 ⟨0, ∅⟩ (by simp [s04, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t05 : GTransition registry st04 s05 st05 :=
  .mk' s05 ⟨{.Out mT}, ∅⟩ (by simp [s05, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t06 : GTransition registry st05 s06 st06 :=
  .mk' s06 ⟨0, K05⟩ (by simp [s06, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t07 : GTransition registry st06 s07 st07 :=
  .mk' s07 st06 (by simp [s07, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t08 : GTransition registry st07 s08 st08 :=
  .mk' s08 st07 dXor0_mem
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t09 : GTransition registry st08 s09 st09 :=
  .mk' s09 st08 (by simp [s09, mkStep, registry, defaultAttackerRules,
      AttackerRules.kdApplyRules, axioms])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t10 : GTransition registry st09 s10 st10 :=
  .mk' s10 st09 (by simp [s10, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t11 : GTransition registry st10 s11 st11 :=
  .mk' s11 st10 (by simp [s11, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def attackTrace : GDetailedTrace protocolSig :=
  [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11]

theorem attackTrace_traces : registry.DetailedTraces attackTrace :=
  ⟨st11,
    .ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext
      (.refl _) t01) t02) t03) t04) t05) t06) t07) t08) t09) t10) t11⟩

theorem attackTrace_freshUnique : attackTrace.FreshUnique :=
  GDetailedTrace.freshUnique_of_occ (by decide +kernel)

/-- The lemma's `s`, at `~s` (normalized, as the semantics binds it). -/
def sW : Term := sT

private def tvS : protocolSig.TermValuation :=
  (TraceFormula.dummyTV protocolSig).set ⟨0⟩ (N sW)

/-- `Secret(~s)` is logged by `R` (step 4, index 3). -/
theorem secret_at :
    ∃ h : 3 < attackTrace.length,
      (GActionPattern.ProtoAction (Sig := protocolSig) Action.Secret [.metaVar ⟨0⟩]).evalT
        registry.theory tvS ∈ (attackTrace[3]'h).label :=
  ⟨by decide, by decide +kernel⟩

/-- `K(~s)` is logged by `isend` (step 11, index 10). -/
theorem k_at :
    ∃ h : 10 < attackTrace.length,
      (GActionPattern.K (Sig := protocolSig) (.metaVar ⟨0⟩)).evalT
        registry.theory tvS ∈ (attackTrace[10]'h).label :=
  ⟨by decide, by decide +kernel⟩

end Attack

/-- **`secret_s` is false** (modulo xor with the pair projections), as Tamarin reports.  The
witness uses the attacker's theory deconstruction `d_xor_0`; without it this trace does
not exist. -/
theorem secret_s_attack : ¬ secret_s := by
  unfold secret_s
  rw [ModuloTheory.holds_iff]
  refine TraceFormula.not_Holds_of_Sat_neg ⟨Attack.attackTrace, Attack.attackTrace_traces,
    Attack.attackTrace_freshUnique, ?_⟩
  intro hall
  exact hall Attack.sW trivial 3 Attack.secret_at ⟨10, Attack.k_at⟩

end XorPairGap

end TamaleanMinimalExample
