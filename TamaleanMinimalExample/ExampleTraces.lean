import TamaleanCore.Normalized.Semantics
import TamaleanMinimalExample.Pattern

/-!
# MinimalPSK: trace smoke tests

First contact between the example protocol and the derived semantics: the
attacker's `fr` step fires from the initial state, yielding a valid one-step
trace whose only label is the built-in `Fresh ~0` (Tamarin's Fresh rule logs no action;
`fr` logs this one, a deliberate difference, see `AttackerRules.fr`).  The full
happy-path protocol run follows in plan Step 2.
-/

namespace TamaleanMinimalExample.ExampleTraces

open TamaleanCore TamaleanMinimalExample.MinimalPSK

/-- The `fr` step generating the fresh name `~0`. -/
def frStep : GStep protocolSig :=
  { lawfulRule := AttackerRules.fr protocolSig
    valuation := fun _ => .fresh 0
    theory := registry.theory }

-- Side conditions are decidable and hold
example : frStep.sideConditionsHold := by decide

-- `fr` fires from no premises, logging the built-in `Fresh ~0` and producing `Fr ~0`
example : (AttackerRules.fr protocolSig).rule.Fires (fun _ => .fresh 0)
    ↑([] : List (GFact protocolSig))
    ↑([GAction.Fresh (.fresh 0)] : List (GAction protocolSig))
    ↑([GFact.Fr (.fresh 0)] : List (GFact protocolSig)) :=
  ⟨rfl, rfl, rfl, by decide⟩

-- … and is hence a rule instance of the registry
example : registry.Fires
    ↑([] : List (GFact protocolSig))
    ↑([GAction.Fresh (.fresh 0)] : List (GAction protocolSig))
    ↑([GFact.Fr (.fresh 0)] : List (GFact protocolSig)) :=
  ⟨AttackerRules.fr protocolSig, by simp [registry, defaultAttackerRules],
   fun _ => .fresh 0, rfl, rfl, rfl, by decide⟩

/-- `fr` makes a step from the initial state. -/
theorem frTransition : GTransition registry
    ⟨initialState.linear + filterLinear frStep.premise, initialState.persistent⟩
    frStep
    ⟨initialState.linear + filterLinear frStep.conclusion,
     initialState.persistent ∪ filterPersistent frStep.conclusion⟩ :=
  GTransition.mk frStep initialState
    (by simp [frStep, registry, defaultAttackerRules])
    rfl
    (by decide)
    (by decide)

/-- The one-step detailed trace `[fr ~0]` is a trace of the protocol. -/
example : registry.DetailedTraces [frStep] :=
  ⟨_, GSteps.ext (GSteps.refl initialState) frTransition⟩

/-- … and it satisfies the freshness discipline. -/
example : GDetailedTrace.FreshUnique [frStep] := by
  intro t i j ⟨hi, _⟩ ⟨hj, _⟩
  simp only [List.length_singleton] at hi hj
  omega

/-- The step's label is the built-in `Fresh ~0`, never a protocol action. -/
example : frStep.label = ↑([GAction.Fresh (.fresh 0)] : List (GAction protocolSig)) := rfl

/-- Existential trace property: some valid trace generates a fresh name. -/
example : registry.existsTrace
    (fun dt => dt.actionAtIdx (GAction.Fresh (.fresh 0)) 0) := by
  refine ⟨[frStep], ⟨_, GSteps.ext (GSteps.refl initialState) frTransition⟩, ?_, ?_⟩
  · intro t i j ⟨hi, _⟩ ⟨hj, _⟩
    simp only [List.length_singleton] at hi hj
    omega
  · exact ⟨by simp, by decide⟩

end TamaleanMinimalExample.ExampleTraces

-- ============================================================================
-- The happy path: a complete protocol run
-- ============================================================================

/-!
The full protocol execution, with the attacker relaying the two messages
(`irecv → coerce → isend`): key registration, both session setups, the
initiator's send, the responder's receive and reply, and the initiator's
finish.  Pins down the state representations: linear facts are consumed
(`Setup_I`, `Fr`, …), the persistent `!Psk` is checked twice but never
consumed, and attacker knowledge (`KD`/`KU`) accumulates persistently.
-/

namespace TamaleanMinimalExample.ExampleTraces.HappyPath

open TamaleanCore TamaleanMinimalExample.MinimalPSK

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0
private def sidA : Term := .fresh 1
private def sidB : Term := .fresh 2
private def n : Term := .fresh 3
/-- First protocol message: `senc(<$1, n>, psk)`. -/
private def m1 : Term := sencT (pairT (.const "1") n) psk
/-- Second protocol message: `senc(<$2, h(n)>, psk)`. -/
private def m2 : Term := sencT (pairT (.const "2") (hashT n)) psk

private def pskF : GFact protocolSig := .ProtoFact .Psk [A, B, psk]
private def setIF : GFact protocolSig := .ProtoFact .Setup_I [A, sidA, B, psk]
private def setRF : GFact protocolSig := .ProtoFact .Setup_R [B, sidB, A, psk]
private def stI1F : GFact protocolSig := .ProtoFact .St_I_1 [A, sidA, B, psk, n]
private def stR1F : GFact protocolSig := .ProtoFact .St_R_1 [B, sidB, A, psk, n]
private def stI2F : GFact protocolSig := .ProtoFact .St_I_2 [A, sidA, B, psk, n]
private def stR2F : GFact protocolSig := .ProtoFact .St_R_2 [B, sidB, A, psk, n]

/-- Valuation from a positional parameter list. -/
private def vals (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- Construct a step using the theory selected by this protocol registry. -/
private def mkStep (r : GLawfulProtocolRule protocolSig)
    (v : protocolSig.TermValuation) : GStep protocolSig :=
  { lawfulRule := r, valuation := v, theory := registry.theory }

-- The seventeen steps
private def s01 : GStep protocolSig := mkStep (AttackerRules.fr protocolSig) (vals [psk])
private def s02 : GStep protocolSig := mkStep registerPsk (vals [psk, A, B])
private def s03 : GStep protocolSig := mkStep (AttackerRules.fr protocolSig) (vals [sidA])
private def s04 : GStep protocolSig := mkStep initA (vals [sidA, A, B, psk])
private def s05 : GStep protocolSig := mkStep (AttackerRules.fr protocolSig) (vals [sidB])
private def s06 : GStep protocolSig := mkStep initB (vals [sidB, A, B, psk])
private def s07 : GStep protocolSig := mkStep (AttackerRules.fr protocolSig) (vals [n])
private def s08 : GStep protocolSig := mkStep i1Send (vals [A, sidA, B, psk, n])
private def s09 : GStep protocolSig := mkStep (AttackerRules.irecv protocolSig) (vals [m1])
private def s10 : GStep protocolSig := mkStep (AttackerRules.coerce protocolSig) (vals [m1])
private def s11 : GStep protocolSig := mkStep (AttackerRules.isend protocolSig) (vals [m1])
private def s12 : GStep protocolSig := mkStep r1Receive (vals [B, sidB, A, psk, n])
private def s13 : GStep protocolSig := mkStep b2Send (vals [B, sidB, A, psk, n])
private def s14 : GStep protocolSig := mkStep (AttackerRules.irecv protocolSig) (vals [m2])
private def s15 : GStep protocolSig := mkStep (AttackerRules.coerce protocolSig) (vals [m2])
private def s16 : GStep protocolSig := mkStep (AttackerRules.isend protocolSig) (vals [m2])
private def s17 : GStep protocolSig := mkStep a2Receive (vals [A, sidA, B, psk, n])

-- The intermediate states
private def st00 : GState protocolSig := initialState
private def st01 : GState protocolSig := ⟨{.Fr psk}, ∅⟩
private def st02 : GState protocolSig := ⟨0, {pskF}⟩
private def st03 : GState protocolSig := ⟨{.Fr sidA}, {pskF}⟩
private def st04 : GState protocolSig := ⟨{setIF}, {pskF}⟩
private def st05 : GState protocolSig := ⟨{setIF, .Fr sidB}, {pskF}⟩
private def st06 : GState protocolSig := ⟨{setIF, setRF}, {pskF}⟩
private def st07 : GState protocolSig := ⟨{setIF, setRF, .Fr n}, {pskF}⟩
private def st08 : GState protocolSig := ⟨{setRF, stI1F, .Out m1}, {pskF}⟩
private def st09 : GState protocolSig := ⟨{setRF, stI1F}, {pskF, .KD m1}⟩
private def st10 : GState protocolSig := ⟨{setRF, stI1F}, {pskF, .KD m1, .KU m1}⟩
private def st11 : GState protocolSig := ⟨{setRF, stI1F, .In m1}, {pskF, .KD m1, .KU m1}⟩
private def st12 : GState protocolSig := ⟨{stI1F, stR1F}, {pskF, .KD m1, .KU m1}⟩
private def st13 : GState protocolSig := ⟨{stI1F, stR2F, .Out m2}, {pskF, .KD m1, .KU m1}⟩
private def st14 : GState protocolSig := ⟨{stI1F, stR2F}, {pskF, .KD m1, .KU m1, .KD m2}⟩
private def st15 : GState protocolSig := ⟨{stI1F, stR2F}, {pskF, .KD m1, .KU m1, .KD m2, .KU m2}⟩
private def st16 : GState protocolSig :=
  ⟨{stI1F, stR2F, .In m2}, {pskF, .KD m1, .KU m1, .KD m2, .KU m2}⟩
private def st17 : GState protocolSig :=
  ⟨{stR2F, stI2F}, {pskF, .KD m1, .KU m1, .KD m2, .KU m2}⟩

-- The seventeen transitions: membership by simp, everything else by decide
private theorem t01 : GTransition registry st00 s01 st01 :=
  .mk' s01 ⟨0, ∅⟩ (by simp [s01, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t02 : GTransition registry st01 s02 st02 :=
  .mk' s02 ⟨0, ∅⟩ (by simp [s02, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t03 : GTransition registry st02 s03 st03 :=
  .mk' s03 ⟨0, {pskF}⟩ (by simp [s03, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t04 : GTransition registry st03 s04 st04 :=
  .mk' s04 ⟨0, {pskF}⟩ (by simp [s04, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t05 : GTransition registry st04 s05 st05 :=
  .mk' s05 ⟨{setIF}, {pskF}⟩ (by simp [s05, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t06 : GTransition registry st05 s06 st06 :=
  .mk' s06 ⟨{setIF}, {pskF}⟩ (by simp [s06, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t07 : GTransition registry st06 s07 st07 :=
  .mk' s07 ⟨{setIF, setRF}, {pskF}⟩ (by simp [s07, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t08 : GTransition registry st07 s08 st08 :=
  .mk' s08 ⟨{setRF}, {pskF}⟩ (by simp [s08, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t09 : GTransition registry st08 s09 st09 :=
  .mk' s09 ⟨{setRF, stI1F}, {pskF}⟩ (by simp [s09, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t10 : GTransition registry st09 s10 st10 :=
  .mk' s10 ⟨{setRF, stI1F}, {pskF, .KD m1}⟩
    (by simp [s10, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t11 : GTransition registry st10 s11 st11 :=
  .mk' s11 ⟨{setRF, stI1F}, {pskF, .KD m1, .KU m1}⟩
    (by simp [s11, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t12 : GTransition registry st11 s12 st12 :=
  .mk' s12 ⟨{stI1F}, {pskF, .KD m1, .KU m1}⟩
    (by simp [s12, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t13 : GTransition registry st12 s13 st13 :=
  .mk' s13 ⟨{stI1F}, {pskF, .KD m1, .KU m1}⟩
    (by simp [s13, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t14 : GTransition registry st13 s14 st14 :=
  .mk' s14 ⟨{stI1F, stR2F}, {pskF, .KD m1, .KU m1}⟩
    (by simp [s14, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t15 : GTransition registry st14 s15 st15 :=
  .mk' s15 ⟨{stI1F, stR2F}, {pskF, .KD m1, .KU m1, .KD m2}⟩
    (by simp [s15, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t16 : GTransition registry st15 s16 st16 :=
  .mk' s16 ⟨{stI1F, stR2F}, {pskF, .KD m1, .KU m1, .KD m2, .KU m2}⟩
    (by simp [s16, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)
private theorem t17 : GTransition registry st16 s17 st17 :=
  .mk' s17 ⟨{stR2F}, {pskF, .KD m1, .KU m1, .KD m2, .KU m2}⟩
    (by simp [s17, mkStep, registry, defaultAttackerRules])
    rfl
    (by decide) (by decide) (by decide) (by decide)

/-- The complete run. -/
def happyPath : GDetailedTrace protocolSig :=
  [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16, s17]

/-- The happy path is a trace of the protocol. -/
theorem happyPath_traces : registry.DetailedTraces happyPath :=
  ⟨st17,
    .ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext
      (.ext (.ext (.ext (.refl _) t01) t02) t03) t04) t05) t06) t07) t08) t09) t10)
      t11) t12) t13) t14) t15) t16) t17⟩

/-- … and it satisfies the freshness discipline (four distinct fresh names). -/
theorem happyPath_freshUnique : GDetailedTrace.FreshUnique happyPath :=
  GDetailedTrace.freshUnique_of_occ (by decide)

/-- `minimal.spthy`'s `executable` lemma: `exists-trace "Ex #i. Finish() @ i"`.
The 17-step happy path is the witness (it reaches `Finish` at step 16). -/
theorem executable :
    registry.existsTrace (fun dt => ∃ i, dt.actionAtIdx (GAction.ProtoAction .Finish []) i) :=
  ⟨happyPath, happyPath_traces, happyPath_freshUnique, 16, by decide, by decide⟩

end TamaleanMinimalExample.ExampleTraces.HappyPath
