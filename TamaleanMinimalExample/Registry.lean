import TamaleanCore.Registry
import TamaleanMinimalExample.Patterns

/-!
# MinimalPSK: protocol steps (preview)

The `i1Send` step as a protocol author writes it: the step data plus a
`GLawfulProtocolStep` declaration whose validity is checked by `rfl`.  The
remaining seven steps follow in plan Step 2; this file seeds that and
smoke-tests the schema layer.
-/

namespace TamaleanMinimalExample.Registry

open TamaleanCore TamaleanMinimalExample.Signature TamaleanMinimalExample.Patterns

/-- `i1Send`: the initiator consumes its setup and a fresh nonce, emits
`Running`, stores its state, and sends `senc(<$1, n>, psk)`.

Parameters: `?0 = I`, `?1 = sid`, `?2 = R`, `?3 = psk`, `?4 = n`. -/
def i1SendSchema : GProtocolStep protocolSig where
  name := "i1Send"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises :=
    [.ProtoFact .setupI [mv 0, mv 1, mv 2, mv 3],
     .Fr (mv 4)]
  actions :=
    [.ProtoAction .running
      [.concrete (.const "R"), .concrete (.const "I"),
       pairP (pairP (mv 0) (mv 2)) (mv 4)]]
  conclusions :=
    [.ProtoFact .stI1 [mv 0, mv 1, mv 2, mv 3, mv 4],
     .Out (sencP (pairP (.concrete (.const "1")) (mv 4)) (mv 3))]
  sideConditions := [.isFresh (mv 4)]

/-- The lawful `i1Send` step: validity is discharged by the default `by rfl`. -/
def i1Send : GLawfulProtocolStep protocolSig where
  step := i1SendSchema

/-- Registry preview with the one step defined so far. -/
def registry : GProtocolStepRegistry protocolSig where
  steps := [i1Send]

-- ============================================================================
-- Smoke tests
-- ============================================================================

example : i1SendSchema.valid = true := rfl
example : i1SendSchema.wellScoped = true := rfl
example : registry.names = ["i1Send"] := rfl

-- Negative: a meta not listed in params is caught
private def badScopeSchema : GProtocolStep protocolSig :=
  { i1SendSchema with params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] }
example : badScopeSchema.wellScoped = false := rfl

-- Positive: Fr premises are the freshness resource and are allowed
example : i1SendSchema.premisesProtocolOnly = true := rfl

-- Negative: a protocol rule may not consume KD facts (intruder-internal)
private def badKDPremiseSchema : GProtocolStep protocolSig :=
  { i1SendSchema with premises := [.KD (mv 4)] }
example : badKDPremiseSchema.premisesProtocolOnly = false := rfl

-- Negative: a protocol rule may not produce Fr facts
private def badFrSchema : GProtocolStep protocolSig :=
  { i1SendSchema with conclusions := [.Fr (mv 4)] }
example : badFrSchema.conclusionsProtocolOnly = false := rfl

-- Negative: a protocol rule may not emit Fresh actions
private def badFreshSchema : GProtocolStep protocolSig :=
  { i1SendSchema with actions := [.Fresh (mv 4)] }
example : badFreshSchema.actionsProtocolOnly = false := rfl

-- Negative: arity violations are caught
private def badAritySchema : GProtocolStep protocolSig :=
  { i1SendSchema with premises := [.ProtoFact .setupI [mv 0, mv 1]] }
example : badAritySchema.wellFormed = false := rfl

-- Side conditions evaluate as expected
example : (GTermCondition.isFresh (mv 4)).eval (fun _ => .fresh 0) := by decide
example : ¬ (GTermCondition.isFresh (mv 4)).eval (fun _ => .const "A") := by decide

end TamaleanMinimalExample.Registry
