import TamaleanMinimalExample.Registry
import TamaleanCore.RawSources
import TamaleanMinimalExample.DhTranslated

/-!
# Raw-source grounding on MinimalPSK (Step 1 — untrusted `#eval` de-risking)

Go/no-go: does the term-level, normal-form-aware raw-source computation ground the
MinimalPSK registry to **zero open chains** (Tamarin-faithful)?
-/

open TamaleanCore TamaleanCore.RawSources TamaleanMinimalExample.Registry

-- What the attacker receives (protocol Out args):
#eval (protocolOutputs registry).map toString

-- The KD deconstruction closure from those outputs (skeletons):
#eval (kdSkeletons registry).map toString

-- The attacker-supplied (In-premise) obligations that must KU-ground:
#eval (inputObligations registry).map toString

-- THE GO/NO-GO: the open chains (should be empty for MinimalPSK).
#eval (openChains registry).length
#eval (openChains registry).map (fun p => toString p.query)

/-- **MinimalPSK grounds to zero open chains** — the Tamarin-faithful result: its
attacker sources fully resolve from the registry, no partial deconstructions. -/
example : openChains registry = [] := by native_decide

-- Grounding spot checks: the nonce is deconstructible (in the KD closure), and both
-- received ciphertexts KU-ground.
example : memT (kdSkeletons registry) (canonTerm (.metaVar ⟨4⟩)) = true := by native_decide
example : (inputObligations registry).all
    (kuGrounds registry (kdSkeletons registry) defaultFuel) = true := by native_decide

/-! ## DH stress test (translated model; a harder message theory) -/
section Dh
open TamaleanMinimalExample
#eval (protocolOutputs Dh.registry).map toString
#eval (openChains Dh.registry).length
#eval (openChains Dh.registry).map (fun p => toString p.query)
end Dh
