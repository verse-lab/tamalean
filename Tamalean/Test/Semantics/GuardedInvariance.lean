module

public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Metatheory.Normalized.TraceReplay
public import Tamalean.Metatheory.NonRedundant.GuardedInvarianceSound
public import Tamalean.Metatheory
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Metatheory.Normalized.TraceReplay
meta import Tamalean.Metatheory.NonRedundant.GuardedInvarianceSound
meta import Tamalean.Metatheory

/-!
# Guarded formulas cannot see `KU` actions or silent steps: examples

`TraceFormula.evalT_congr_kuFreeLabels` (Tamarin's Lemma 19) on traces of MinimalPSK's steps, and
one example per side condition of `TraceFormula.bridgeableB`, showing that none can be dropped: a
formula that fails it tells apart two traces with the same `kuFreeLabels`.

* **No `KU` atom.**  `∃ #i. KU(~psk) @ #i` is guarded and closed, and holds on a trace with one
  `coerce` step but not on the empty trace.
* **Guarded time quantifiers.**  `∃ #i #j #k. Register(…) @ #i & Reveal(…) @ #k & #i < #j & #j < #k`
  leaves `#j` unguarded: it asks for a position between the two actions, which a silent step
  provides.
* **Closed.**  `Register(…) @ #i` with `#i` free reads the position the valuation gives, where a
  silent step may stand.

The lemma needs no valid trace, and these traces are not: they are lists of MinimalPSK's steps.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.GuardedInvariance

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK

abbrev S := protocolSig

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- `Register(A, B, ~psk)`. -/
private def register : GStep S := registry.stepOf registerPsk (vals [psk, A, B])
/-- `Reveal(A), Reveal(B)`. -/
private def reveal : GStep S := registry.stepOf revealPsk (vals [A, B, psk])
/-- A silent step: `irecv` logs nothing. -/
private def silent : GStep S := registry.stepOf (AttackerRules.irecv S) (vals [psk])
/-- A step that logs only `KU(~psk)`. -/
private def coerced : GStep S := registry.stepOf (AttackerRules.coerce S) (vals [psk])

private def registered : GAction S.toGActionSignature := .ProtoAction .Register [A, B, psk]
private def revealedA : GAction S.toGActionSignature := .ProtoAction .Reveal [A]
private def revealedB : GAction S.toGActionSignature := .ProtoAction .Reveal [B]

example : register.label = (([registered] : List (GAction S.toGActionSignature)) : ActionLabel S) :=
  by decide
example : reveal.label =
    (([revealedA, revealedB] : List (GAction S.toGActionSignature)) : ActionLabel S) := by decide

/-- The registration, a silent step and a `KU` step, then the reveal. -/
private def long : GDetailedTrace S := [register, silent, coerced, reveal]
/-- The same labels once `KU` actions and silent steps are dropped. -/
private def short : GDetailedTrace S := [register, reveal]

example : long.kuFreeLabels = short.kuFreeLabels := by decide
example : long.kuFreeLabels = [(([registered] : List (GAction S.toGActionSignature)) : ActionLabel S),
    (([revealedA, revealedB] : List (GAction S.toGActionSignature)) : ActionLabel S)] := by decide

/-! ## The lemma -/

/-- A bridgeable formula: every registration is followed by a reveal. -/
private def revealAfter : TraceFormula S :=
  tamarinFormula All X Y k #i. Register(X, Y, k) @ #i ==> Ex C #j. Reveal(C) @ #j & #i < #j

example : revealAfter.bridgeableB = true := by decide

/-- On the two traces it has the same value, whatever the valuations. -/
example (tv : S.TermValuation) (iv iv' : TimeValuation) :
    revealAfter.evalT registry.theory long tv iv ↔ revealAfter.evalT registry.theory short tv iv' :=
  TraceFormula.evalT_congr_kuFreeLabels (by decide) (by decide) tv iv iv'

/-- Its negation is bridgeable too, as every negation of a bridgeable formula is. -/
example : revealAfter.neg.bridgeableB = true := by decide

example : revealAfter.neg.bridgeableB = revealAfter.bridgeableB :=
  TraceFormula.bridgeableB_neg revealAfter

/-! ## No `KU` atom -/

/-- `∃ #i. KU(~psk) @ #i`. -/
private def kuPsk : TraceFormula S := .exT ⟨0⟩ (.action (.KU (psk.toPattern)) ⟨0⟩)

example : kuPsk.bridgeableB = false := by decide
example : kuPsk.mentionsKU = true := by decide
example : (kuPsk.toNNF true).timeGuarded = true ∧ (kuPsk.toNNF true).closed = true := by decide

/-- A trace with a `coerce` step and the empty trace have the same labels besides `KU`… -/
example : GDetailedTrace.kuFreeLabels [coerced] = GDetailedTrace.kuFreeLabels ([] : GDetailedTrace S) :=
  by decide

/-- …and the formula holds on the first… -/
example : kuPsk.evalT registry.theory [coerced] (TraceFormula.dummyTV S) TraceFormula.dummyIV :=
  ⟨0, by simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx]; decide⟩

/-- …but not on the second. -/
example : ¬ kuPsk.evalT registry.theory [] (TraceFormula.dummyTV S) TraceFormula.dummyIV := by
  rintro ⟨_, hk, _⟩
  simp at hk

/-! ## Guarded time quantifiers -/

private def registerPat : GActionPattern S :=
  .ProtoAction .Register [A.toPattern, B.toPattern, psk.toPattern]
private def revealPat : GActionPattern S := .ProtoAction .Reveal [A.toPattern]
private def registerAt (i : Nat) : TraceFormula S := .action registerPat ⟨i⟩
private def revealAt (i : Nat) : TraceFormula S := .action revealPat ⟨i⟩

/-- `∃ #i #k #j. Register(A, B, ~psk) @ #i & Reveal(A) @ #k & #i < #j & #j < #k`: a position
between a registration and a reveal.  `#j` is not guarded. -/
private def between : TraceFormula S :=
  .exT ⟨0⟩ (.exT ⟨2⟩ (.exT ⟨1⟩
    (.and (.and (registerAt 0) (revealAt 2)) (.and (.tLt ⟨0⟩ ⟨1⟩) (.tLt ⟨1⟩ ⟨2⟩)))))

example : (between.toNNF true).timeGuarded = false := by decide
example : between.mentionsKU = false ∧ (between.toNNF true).closed = true := by decide

/-- It holds on the long trace, where the silent step stands between… -/
example : between.evalT registry.theory long (TraceFormula.dummyTV S) TraceFormula.dummyIV :=
  ⟨0, 3, 1, by
    simp only [registerAt, revealAt, TraceFormula.evalT, GDetailedTrace.actionAtIdx]
    decide⟩

/-- …but not on the short one, where nothing does. -/
example : ¬ between.evalT registry.theory short (TraceFormula.dummyTV S) TraceFormula.dummyIV := by
  have hreg : ∀ k < short.length, ∀ h : k < short.length,
      registerPat.evalT registry.theory (TraceFormula.dummyTV S) ∈ short[k].label → k = 0 := by
    decide
  have hrev : ∀ k < short.length, ∀ h : k < short.length,
      revealPat.evalT registry.theory (TraceFormula.dummyTV S) ∈ short[k].label → k = 1 := by
    decide
  simp only [between, registerAt, revealAt, TraceFormula.evalT, GDetailedTrace.actionAtIdx,
    TimeValuation.set]
  rintro ⟨i, k, j, ⟨⟨hi, hi'⟩, ⟨hk, hk'⟩⟩, hij, hjk⟩
  simp at hi hi' hk hk' hij hjk
  have e₁ := hreg i hi hi hi'
  have e₂ := hrev k hk hk hk'
  omega

/-! ## Closed -/

/-- `Register(A, B, ~psk) @ #0`, with `#0` free. -/
private def openAt : TraceFormula S := registerAt 0

example : openAt.bridgeableB = false := by decide
example : (openAt.toNNF true).timeGuarded = true := by decide

example : GDetailedTrace.kuFreeLabels [silent, register] = GDetailedTrace.kuFreeLabels [register] :=
  by decide

/-- At the position the dummy valuation gives, `0`, the silent step stands on one trace… -/
example : ¬ openAt.evalT registry.theory [silent, register] (TraceFormula.dummyTV S)
    TraceFormula.dummyIV := by
  simp only [openAt, registerAt, TraceFormula.evalT, GDetailedTrace.actionAtIdx]
  decide

/-- …and the registration on the other. -/
example : openAt.evalT registry.theory [register] (TraceFormula.dummyTV S)
    TraceFormula.dummyIV := by
  simp only [openAt, registerAt, TraceFormula.evalT, GDetailedTrace.actionAtIdx]
  decide

end Tamalean.Test.Semantics.GuardedInvariance
