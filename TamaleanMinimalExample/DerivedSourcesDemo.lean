import TamaleanMinimalExample.Registry
import TamaleanCore.DerivedSources

/-!
# Derived-source integration on MinimalPSK

The generic `derivedAlternatives_sound` (proved in `TamaleanCore.DerivedSources`) is
instantiated here for the MinimalPSK registry:

* the registry is `Standard` (discharged by `decide`);
* with **no user refinements** (`refs = []`), `resolveSourcesDerived` already returns a
  *proven-sound* refinement for the structured (ciphertext-shaped) attacker facts — the
  built-in machinery that would otherwise be the four hand-written ciphertext refinements
  (`firstCipherKU/KD`, `secondCipherKU/KD`).

Atomic nonce facts still return no derived refinement (honest-freshness is protocol-
specific), so those keep falling back to a user `SourceRefinement`.
-/

namespace TamaleanMinimalExample.DerivedSourcesDemo

open TamaleanCore TamaleanCore.DerivedSources
  TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry

/-- **The MinimalPSK registry is standard** — discharged entirely by `decide`
(`defaultAttackerRules ++ protocolRules`; protocol rules conclude no `KU`/`KD`; the
`fst`/`snd`/`sdec` axioms are single-carrier with variable rhs). -/
theorem registry_standard : registry.Standard :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-- The protocol's first and second ciphertexts (compound attacker facts). -/
def firstCipher : protocolSig.GTermPattern := sencP (pairP (constP "1") (mv 0)) (mv 1)
def secondCipher : protocolSig.GTermPattern := sencP (pairP (constP "2") (.func .hash [mv 0])) (mv 1)

/-! ## With `refs = []`, the derived refinement covers the ciphertext facts -/

/-- `KU(firstCipher)` gets a derived (proven-sound) refinement, no user lemma. -/
example : (resolveSourcesDerived registry registry_standard [] (.KU firstCipher)).refined.isSome = true := by
  native_decide

/-- `KD(firstCipher)` too. -/
example : (resolveSourcesDerived registry registry_standard [] (.KD firstCipher)).refined.isSome = true := by
  native_decide

/-- And the second ciphertext, both directions. -/
example : (resolveSourcesDerived registry registry_standard [] (.KU secondCipher)).refined.isSome = true := by
  native_decide
example : (resolveSourcesDerived registry registry_standard [] (.KD secondCipher)).refined.isSome = true := by
  native_decide

/-- An **atomic** nonce fact gets *no* derived refinement (it would need the protocol-
specific honest-freshness argument) — so it correctly falls back to the user's refs. -/
example : (resolveSourcesDerived registry registry_standard [] (.KU (mv 0))).refined.isSome = false := by
  native_decide

/-! ## The derived case structure (display) -/

-- `KU(firstCipher)` → coerce (from `KD`) and construct (from the parts).
#eval (derivedAlternatives registry (.KU firstCipher) []).map (·.map (·.description))
-- `KD(firstCipher)` → received (from `Out`) and the deconstruct cases.
#eval (derivedAlternatives registry (.KD firstCipher) []).map (·.map (·.description))

end TamaleanMinimalExample.DerivedSourcesDemo
