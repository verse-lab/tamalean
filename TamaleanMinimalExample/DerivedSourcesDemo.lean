import TamaleanMinimalExample.Pattern
import TamaleanCore.DerivedSources

/-!
# Derived-source integration on MinimalPSK

The generic `derivedAlternatives_sound` (proved in `TamaleanCore.DerivedSources`) is
instantiated here for the MinimalPSK registry:

* the registry is `Standard` (discharged by `decide`);
* with **no user refinements** (`refs = []`), `resolveSourcesDerived_along` already returns a
  *proven-sound* refinement for the structured (ciphertext-shaped) attacker facts — the
  built-in machinery that would otherwise be the four hand-written ciphertext refinements
  (`firstCipherKU/KD`, `secondCipherKU/KD`).

Atomic nonce facts still return no derived refinement (honest-freshness is protocol-
specific), so those keep falling back to a user `SourceRefinement`.

## Why `_along`

MinimalPSK's carrier folds the model's `equations:` in, so it is no longer syntactic
(`registry.theory.syntacticMatching = false`) and the carrier-wide `resolveSourcesDerived`
— which asks the normalizer to be the identity everywhere — switches the derived refinement
off for *every* fact.  The pattern-local `resolveSourcesDerived_along` asks instead that the
`KD`/`KU` patterns the derivation reads, and the query itself, be built from symbols the
carrier is argument-wise at (`theory_argwiseAt`), which is decided per query.
-/

namespace TamaleanMinimalExample.DerivedSourcesDemo

open TamaleanCore TamaleanCore.DerivedSources
  TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern


/-- **The MinimalPSK registry is standard** — discharged entirely by `decide`
(`defaultAttackerRules ++ protocolRules`; protocol rules conclude no `KU`/`KD`; the
`fst`/`snd`/`sdec` axioms are single-carrier with variable rhs). -/
theorem registry_standard : registry.Standard :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-- **The carrier law.**  MinimalPSK's folded carrier is `constructorStructural`, read here as
the pattern-local law: normalization fixes both kinds of atom and is argument-wise at every
non-destructor symbol. -/
theorem theory_argwiseAt :
    ArgwiseAt registry.theory (fun f => !protocolSig.isDestructor f) :=
  (structural_of_anchorGate (anchorGate_of_constructorStructural (by decide))).argwiseAt

/-- The carrier really is not syntactic any more — so the carrier-wide `derivedSources`
declines on every fact and the `_along` route below is what carries the demo. -/
example : registry.theory.syntacticMatching = false := by decide
example : (derivedSources registry registry_standard
    (.KU (sencP (pairP (constP "1") (mv 0)) (mv 1)))).refined.isSome = false := by decide +kernel

/-- The protocol's first and second ciphertexts (compound attacker facts). -/
def firstCipher : protocolSig.GTermPattern := sencP (pairP (constP "1") (mv 0)) (mv 1)
def secondCipher : protocolSig.GTermPattern := sencP (pairP (constP "2") (.func .h [mv 0])) (mv 1)

/-! ## With `refs = []`, the derived refinement covers the ciphertext facts -/

/-- `KU(firstCipher)` gets a derived (proven-sound) refinement, no user lemma. -/
example : (resolveSourcesDerived_along registry registry_standard theory_argwiseAt [] (.KU firstCipher)).refined.isSome = true := by
  decide +kernel

/-- `KD(firstCipher)` too. -/
example : (resolveSourcesDerived_along registry registry_standard theory_argwiseAt [] (.KD firstCipher)).refined.isSome = true := by
  decide +kernel

/-- And the second ciphertext, both directions. -/
example : (resolveSourcesDerived_along registry registry_standard theory_argwiseAt [] (.KU secondCipher)).refined.isSome = true := by
  decide +kernel
example : (resolveSourcesDerived_along registry registry_standard theory_argwiseAt [] (.KD secondCipher)).refined.isSome = true := by
  decide +kernel

/-- An **atomic** nonce fact gets *no* derived refinement (it would need the protocol-
specific honest-freshness argument) — so it correctly falls back to the user's refs. -/
example : (resolveSourcesDerived_along registry registry_standard theory_argwiseAt [] (.KU (mv 0))).refined.isSome = false := by
  decide +kernel

/-! ## The derived case structure (display) -/

-- `KU(firstCipher)` → coerce (from `KD`) and construct (from the parts).
#eval (derivedAlternatives registry (.KU firstCipher) []).map (·.map (·.description))
-- `KD(firstCipher)` → received (from `Out`) and the deconstruct cases.
#eval (derivedAlternatives registry (.KD firstCipher) []).map (·.map (·.description))

end TamaleanMinimalExample.DerivedSourcesDemo
