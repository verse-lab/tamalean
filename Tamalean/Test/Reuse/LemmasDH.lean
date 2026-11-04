module

public import Tamalean.Examples.DH.PossibilityLaw
public import Tamalean.Examples.DH.Properties
public import Tamalean.Examples.DH.Modulo
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.DH.PossibilityLaw
meta import Tamalean.Examples.DH.Properties
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Reusing a lemma modulo the DH theory

Tamarin instantiates a reuse lemma whenever its guard matches the constraint system's actions
modulo AC, on terms it keeps in normal form for the rest of the theory, where `('g'^x)^y` is
only ever `'g'^(x*y)`.  The search does the same (`Refutation.Search.matchActModE`), and the
checker accepts the instance because it compares the instantiated guard with the observation
modulo the theory (`Refutation.Checker.atomEquiv`).

## One role's key lemma, reused for the other role

The two sides of a session compute one key in two ways: Alice's `Y^~x` with `Y = 'g'^~y`, and
Bob's `X^~y` with `X = 'g'^~x`.  Both statements below are well-formed for Tamarin: their terms
are variables, pairs and public constants.  The two forms of the key meet only while solving.

* `alice_key_secrecy`: the key of Alice's `Running('R', 'I', <A, B, k>)` is known only after a
  corruption of `A` or `B`.  `certify` proves it over the model's graph sources.
* `bob_key_secrecy`: the same for the key of Bob's `Commit('R', 'I', <A, B, k>)`, by
  `certify with [aliceKeySecrecy]`, over the model's graph sources without the DH-key
  possibility analysis (`noPossibility`, in place of the model's by a local instance), the source
  that closes `forward_secrecy` directly; without the lemma `certify` then fails.  Solving
  Bob's `Commit` reaches Alice's session through the signature on her message, whose
  `Running('R', 'I', <A, B, ('g'^~y)^~x>)` completes the lemma's guard together with the
  goal's `K(('g'^~x)^~y)`: only modulo the theory, by commutation of exponents.

## Matcher tests

`key_secrecy_commuted` writes a key `('g'^x)^y` that the attacker knows as `('g'^y)^x`.  Tamarin
rejects the statement as ill-formed: `^` is a reducible symbol of its DH theory
(`dhReducibleFunSig`, `Term/Maude/Signature.hs`), and a formula may not contain one
(`Theory/Tools/Wellformedness.hs`).  Here the statement is a test of the matcher: it puts side by
side the two forms of one key that a well-formed statement meets only after solving.  It is
proved by `certify with [keySecrecy]`, from `key_secrecy`.
(`CheckerDH.lean` pins the syntactic failure and the search's instance on a context of the
same shape.)

All are proved over `DH.baseRegistry` and transferred to the upstream model `DH.registry`
(`Modulo.holds_of_base`), as the lemmas of `Certified.lean` are.
-/

@[expose] public section

namespace Tamalean.Test.Reuse.LemmasDH

open Tamalean.Core Tamalean.Examples.DH

section Formulas

open Tamalean.Examples.DH.DH

/-- The key of Alice's `Running` is known only after a corruption of one of its agents. -/
abbrev aliceKeySecrecyFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B k #i #j. Running("R", "I", ⟨A, ⟨B, k⟩⟩) @ #i & K(k) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The key of Bob's `Commit` is known only after a corruption of one of its agents. -/
abbrev bobKeySecrecyFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B k #i #j. Commit("R", "I", ⟨A, ⟨B, k⟩⟩) @ #i & K(k) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The key of a `Secret` is known only after a corruption of one of its agents. -/
abbrev keySecrecyFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B m #i #j. Secret(A, B, m) @ #i & K(m) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The same, for a key the attacker knows with its exponents in the other order (not
well-formed for Tamarin: a matcher test). -/
abbrev keySecrecyCommutedFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B x y #i #j. Secret(A, B, exp(exp("g", x), y)) @ #i & K(exp(exp("g", y), x)) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

end Formulas

/-! ## One role's key lemma, reused for the other role -/

/-- `alice_key_secrecy` over the base model, by plan search over the graph sources. -/
theorem alice_key_secrecy_base : ModuloTheory.Holds DH.baseRegistry aliceKeySecrecyFormula := by
  certify

/-- `alice_key_secrecy`, ready to be seeded. -/
def aliceKeySecrecy : ReusableLemma DH.baseRegistry :=
  ReusableLemma.ofModuloHolds alice_key_secrecy_base

section NoPossibility

open Tamalean.Core.Refutation.Checker Tamalean.Examples.DH.PossibilityLaw

/-- The model's graph sources for the traces its criteria keep without the DH-key possibility
analysis (`keyGraphSource`): the signature source and the exposure analysis of honest names. -/
def noPossibility : List (GraphSource DH.protocolSig) :=
  [KeyedOrigin.graphSource DH.baseRegistry SignatureCheck.view false,
   Exposure.graphSource DH.baseRegistry (fun _ => false) ExposureLaw.table]

/-- Their certificate, from the certificate of all the model's graph sources for those traces. -/
instance : CertifiedGraphSourcesOn DH.baseRegistry
    (HasRedundancyCriteria.criteria (registry := DH.baseRegistry)).NonRedundant noPossibility :=
  ⟨fun g hg => CertifiedGraphSourcesOn.extendsOn (sources := graphSourcesUnderCriteria) g
    (by simp only [noPossibility, List.mem_cons, List.not_mem_nil, or_false] at hg
        simp only [graphSourcesUnderCriteria, List.mem_cons, List.not_mem_nil, or_false]
        tauto)⟩

/-- `certify` reads these in place of the model's. -/
local instance (priority := high) : DefaultGraphSourcesUnderCriteria DH.baseRegistry :=
  ⟨noPossibility⟩

-- Without the possibility analysis and without `alice_key_secrecy`, `certify` fails on Bob's
-- key: it runs out of fuel solving where the attacker learns it.
/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: split exp($g, ~?37) = exp($g, mult(~?8, ~?15)) on the ways to identify its nonces
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: equations and sorts: the equation exp($g, ~?37) = exp($g, mult(~?8, ~?15)) does not hold once the leaf's definitions are substituted: exp($g, ~?37) ≠ exp($g, mult(~?8, ~?15))
attack extraction: the trace built from this leaf is no attack: step 24 (Alice_send) cannot fire: its premise Setup_Alice(~32, ~33, ~34, ~35, ~36) is not in the state (and none of the other 40 open leaves gives one)
path from the goal (53 steps):
  1. decompose ((∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)) ∧ (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0)))
  2. `origin Commit` — the step that emitted Commit($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?15))))) → Bob_recv at #0
  3. substitute exp(exp($g, ~?15), ~?8) for ?2, which the context defines so
  4. `origin K 2` — the step that emitted K(exp(exp($g, ~?15), ~?8)) → isend at #1
  5. `chase St_Bob_1` — case-split the sources of St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?15)) → Bob_recvAndSend at #8
  6. `chase Setup_Bob` — case-split the sources of Setup_Bob(~?3, $?1, $?0, ~?6, ~?7) → Bob_init at #15
  7. `chase Sk` — case-split the sources of Sk($?1, ~?6) → Register_key at #17
  8. `chase Pubk` — case-split the sources of Pubk($?0, pk(~?7)) → Register_key at #19
  9. `origin KU 3` — the step that emitted KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7)) → case 1 of 5: coerce at #6
  10. `chase Out` — case-split the sources of Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7)) → case 2 of 2: Alice_recvAndSend at #22
  11. substitute exp($g, ~?15) for ?9, which the context defines so
  12. rewrite exp(exp($g, ?8), ?15) as exp($g, mult(?8, ?15)), which is equal to it modulo the theory
  13. rewrite exp(exp($g, ?15), ?8) as exp($g, mult(?8, ?15)), which is equal to it modulo the theory
  14. `chase St_Alice_1` — case-split the sources of St_Alice_1(~?10, $?0, $?1, ~?7, ~?6, ~?15) → Alice_send at #27
  15. `chase Setup_Alice` — case-split the sources of Setup_Alice(~?10, $?0, $?1, ~?7, ~?6) → Alice_init at #31
  16. `chase Sk 1` — case-split the sources of Sk($?0, ~?7) → Register_key at #33
  17. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  18. `chase Pubk 1` — case-split the sources of Pubk($?1, pk(~?6)) → Register_key at #35
  19. `origin KU 1` — the step that emitted KU(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6)) → case 1 of 5: coerce at #26
  20. `chase Out 1` — case-split the sources of Out(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6)) → case 2 of 2: Bob_recvAndSend at #38
  21. KU(exp($g, ~?15)) logged at #14 and #44: one step, #14 = #44 → #14 = #44
  22. split exp($g, ~?21) = exp($g, ~?8) on the ways to identify its nonces → ~?8 = ~?8
  23. substitute ~?8 for ?21, which the context defines so
  24. rewrite exp(exp($g, ?15), ?8) as exp($g, mult(?8, ?15)), which is equal to it modulo the theory
  25. `collide 8` — the steps that take Fr(~?8) coincide, and so do those that generate it
  26. #8 and #38 are one step: its nodes have one rule, and equal parameters
  27. substitute ~?7 for ?20, which the context defines so
  28. substitute ~?6 for ?14, which the context defines so
  29. substitute ~?3 for ?16, which the context defines so
  30. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  31. the edges #43.0 → #38.2 and #13.0 → #8.2 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #43
  32. `origin KU 1` — the step that emitted KU(exp($g, ~?15)) → case 1 of 6: coerce at #44
  33. `chase KD 1` — case-split the sources of KD(exp($g, ~?15)) → irecv at #45
  34. `chase Out 1` — case-split the sources of Out(exp($g, ~?15)) → case 3 of 5: Alice_send at #46
  35. substitute exp($g, ~?15) for ?22, which the context defines so
  36. the chain (#45, 0) ~~> (#44, 0) ends there, or takes a deconstruction step → case 1 of 6
  37. split exp($g, ~?28) = exp($g, ~?15) on the ways to identify its nonces → ~?15 = ~?15
  38. substitute ~?15 for ?28, which the context defines so
  39. `collide 15` — the steps that take Fr(~?15) coincide, and so do those that generate it
  40. #27 and #46 are one step: its nodes have one rule, and equal parameters
  41. substitute ~?6 for ?27, which the context defines so
  42. substitute ~?7 for ?26, which the context defines so
  43. substitute $?1 for ?25, which the context defines so
  44. substitute $?0 for ?24, which the context defines so
  45. substitute ~?10 for ?23, which the context defines so
  46. KD(exp($g, ~?15)) known at #45 comes before KU(exp($g, ~?15)) at #14 → #45 < #14
  47. split exp($g, mult(~?8, ~?15)) on the variants of its symbol, where it stands → case 2 of 2
  48. substitute mult(~?8, ~?15) for ?30, which the context defines so
  49. `origin KU 5` — the step that emitted KU(exp($g, mult(~?8, ~?15))) → case 1 of 6: coerce at #7
  50. `chase KD 1` — case-split the sources of KD(exp($g, mult(~?8, ~?15))) → irecv at #50
  51. `chase Out 1` — case-split the sources of Out(exp($g, ~?37)) → case 3 of 5: Alice_send at #51
  52. substitute exp($g, ~?37) for ?31, which the context defines so
  53. the chain (#50, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 1 of 6
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #11 = #41  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #8  [Fr(~?8)]
■ #16  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #15  [Fr(~?3)]
■ #18 = #36  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #17  [Fr(~?6)]
■ #20 = #34  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #19  [Fr(~?7)]
■ #30 = #49  fr
    actions:  FreshBuiltin(~?15)
    ⤷ before #27  [Fr(~?15)]
■ #32  fr
    actions:  FreshBuiltin(~?10)
    ⤷ before #31  [Fr(~?10)]
■ #54  fr
    actions:  FreshBuiltin(~?37)
    ⤷ before #51  [Fr(~?37)]
■ #17 = #35  Register_key
    consumes: Fr(~?6)
    ⤷ before #31  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #19 = #33  Register_key
    consumes: Fr(~?7)
    ⤷ before #31  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #51  Alice_send
    consumes: Setup_Alice(?32, ?33, ?34, ?35, ?36), Fr(~?37)
    ⤷ before #50  [Out(exp($g, ~?37))]
■ #15  Bob_init
    consumes: Fr(~?3), Sk($?1, ~?6), Pubk($?0, pk(~?7))
    ⤷ before #8  [Setup_Bob(~?3, $?1, $?0, ~?6, ~?7)]
■ #31  Alice_init
    consumes: Fr(~?10), Sk($?0, ~?7), Pubk($?1, pk(~?6))
    ⤷ before #27  [Setup_Alice(~?10, $?0, $?1, ~?7, ~?6)]
■ #50  irecv
    consumes: Out(exp($g, ~?37))
    ⤷ before #7  [KD(exp($g, mult(~?8, ~?15)))]
■ #7  coerce
    consumes: KD(exp($g, mult(~?8, ~?15)))
    actions:  KU(exp($g, mult(~?8, ~?15)))
    ⤷ before #1  [KU(exp($g, mult(~?8, ~?15)))]
■ #27 = #46  Alice_send
    consumes: Setup_Alice(~?10, $?0, $?1, ~?7, ~?6), Fr(~?15)
    ⤷ before #45  [Out(exp($g, ~?15))]
    ⤷ before #22  [St_Alice_1(~?10, $?0, $?1, ~?7, ~?6, ~?15)]
■ #1  isend
    consumes: KU(exp($g, mult(~?8, ~?15)))
    actions:  K(exp($g, mult(~?8, ~?15)))
■ #45  irecv
    consumes: Out(exp($g, ~?15))
    ⤷ before #14  [KD(exp($g, ~?15))]
■ #14 = #44  coerce
    consumes: KD(exp($g, ~?15))
    actions:  KU(exp($g, ~?15))
    ⤷ before #13  [KU(exp($g, ~?15))]
■ #13 = #43  isend
    consumes: KU(exp($g, ~?15))
    actions:  K(exp($g, ~?15))
    ⤷ before #8  [In(exp($g, ~?15))]
■ #8 = #38  Bob_recvAndSend
    consumes: Setup_Bob(~?3, $?1, $?0, ~?6, ~?7), Fr(~?8), In(exp($g, ~?15))
    actions:  OUT_BOB(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8))), Running($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?15)))))
    ⤷ before #37  [Out(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))]
    ⤷ before #0  [St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?15))]
■ #37  irecv
    consumes: Out(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))
    ⤷ before #26  [KD(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))]
■ #26  coerce
    consumes: KD(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))
    actions:  KU(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))
    ⤷ before #25  [KU(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))]
■ #25  isend
    consumes: KU(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))
    actions:  K(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))
    ⤷ before #22  [In(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))]
■ #22  Alice_recvAndSend
    consumes: St_Alice_1(~?10, $?0, $?1, ~?7, ~?6, ~?15), In(sign(format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8)), ~?6))
    actions:  IN_ALICE(exp($g, ~?8), format($0, $?1, $?0, exp($g, ~?15), exp($g, ~?8))), Secret($?0, $?1, exp($g, mult(~?8, ~?15))), Running($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?15))))), Commit($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?15)))))
    ⤷ before #21  [Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))]
■ #21  irecv
    consumes: Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))
    ⤷ before #6  [KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))]
■ #6  coerce
    consumes: KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))
    actions:  KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))
    ⤷ before #5  [KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))]
■ #5  isend
    consumes: KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))
    actions:  K(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))
    ⤷ before #0  [In(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))]
■ #0  Bob_recv
    consumes: St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?15)), In(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?15)), ~?7))
    actions:  Commit($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?15))))), Secret($?0, $?1, exp($g, mult(~?8, ~?15)))
constraints: exp($g, ~?37) = exp($g, mult(~?8, ~?15)); (#50, 0) ~~> (#7, 0); irreducible exp($g, mult(~?8, ~?15)); (#45, 0) ~~> (#44, 0); (∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)); (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0))
40 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#55, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#56, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#58, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD 1` — case-split the sources of KD(mult(~?8, ~?15))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(mult(mult(~?8, ~?15), inv(?33)))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 2` — the step that emitted KU(inv(mult(~?8, ~?15)))
  - out of fuel: this path used up its fuel; the search's next move there: split DH_neutral() = mult(~?8, ~?15) on the ways to identify its nonces
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#50, 0) ~~> (#44, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#45, 0) ~~> (#44, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#45, 0) ~~> (#44, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: split exp(?22, ?23) = exp($g, ~?15) on the variants of exp(?22, ?23)
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: split exp($g, ~?8) = exp($g, ~?21) on the ways to identify its nonces
  … and 28 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : ModuloTheory.Holds DH.baseRegistry bobKeySecrecyFormula := by
  certify

/-- `bob_key_secrecy` over the base model, from `alice_key_secrecy`: its guard meets Bob's
key only modulo the theory. -/
theorem bob_key_secrecy_base : ModuloTheory.Holds DH.baseRegistry bobKeySecrecyFormula := by
  certify with [aliceKeySecrecy]

end NoPossibility

/-- **`alice_key_secrecy`**, modulo all of the model's equations. -/
theorem alice_key_secrecy : ModuloTheory.Holds DH.registry aliceKeySecrecyFormula :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp alice_key_secrecy_base)

/-- **`bob_key_secrecy`**, modulo all of the model's equations. -/
theorem bob_key_secrecy : ModuloTheory.Holds DH.registry bobKeySecrecyFormula :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp bob_key_secrecy_base)

/-! ## Matcher tests -/

/-- `key_secrecy` over the base model, by plan search over the graph sources. -/
theorem key_secrecy_base : ModuloTheory.Holds DH.baseRegistry keySecrecyFormula := by
  certify

/-- `key_secrecy`, ready to be seeded. -/
def keySecrecy : ReusableLemma DH.baseRegistry := ReusableLemma.ofModuloHolds key_secrecy_base

/-- `key_secrecy_commuted` over the base model, from `key_secrecy` alone, with no sources: its
guard matches only modulo the theory. -/
theorem key_secrecy_commuted_base :
    ModuloTheory.Holds DH.baseRegistry keySecrecyCommutedFormula := by
  certify with [keySecrecy]

/-- **`key_secrecy`**, modulo all of the model's equations. -/
theorem key_secrecy : ModuloTheory.Holds DH.registry keySecrecyFormula :=
  Modulo.holds_of_base (by decide) ((ModuloTheory.holds_iff DH.baseRegistry _).mp key_secrecy_base)

/-- **`key_secrecy_commuted`**, modulo all of the model's equations. -/
theorem key_secrecy_commuted : ModuloTheory.Holds DH.registry keySecrecyCommutedFormula :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp key_secrecy_commuted_base)

#print axioms alice_key_secrecy
#print axioms bob_key_secrecy
#print axioms key_secrecy
#print axioms key_secrecy_commuted

end Tamalean.Test.Reuse.LemmasDH
