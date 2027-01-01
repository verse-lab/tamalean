module

public import Tamalean.Examples.DH.Types
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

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
  corruption of `A` or `B`.  `certify` proves it over the model's graph sources, its table refined
  by `types`.
* `bob_key_secrecy`: the same for the key of Bob's `Commit('R', 'I', <A, B, k>)`, by
  `certify with [aliceKeySecrecy]`, over two entries of the refined table only (`twoEntries`, in
  place of the model's sources by a local instance); without the lemma `certify` then fails.  Solving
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

All are proved over the model, `Dh.registry`, as the lemmas of `Examples/DH/Lemmas.lean` are.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Reuse.LemmasDH

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH

section Formulas

open Tamalean.Examples.DH.Dh

/-- The key of Alice's `Running` is known only after a corruption of one of its agents. -/
abbrev aliceKeySecrecyFormula : TraceFormula Dh.protocolSig :=
  tamarinFormula
    All A B k #i #j. Running("R", "I", ⟨A, ⟨B, k⟩⟩) @ #i & K(k) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The key of Bob's `Commit` is known only after a corruption of one of its agents. -/
abbrev bobKeySecrecyFormula : TraceFormula Dh.protocolSig :=
  tamarinFormula
    All A B k #i #j. Commit("R", "I", ⟨A, ⟨B, k⟩⟩) @ #i & K(k) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The key of a `Secret` is known only after a corruption of one of its agents. -/
abbrev keySecrecyFormula : TraceFormula Dh.protocolSig :=
  tamarinFormula
    All A B m #i #j. Secret(A, B, m) @ #i & K(m) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The same, for a key the attacker knows with its exponents in the other order (not
well-formed for Tamarin: a matcher test). -/
abbrev keySecrecyCommutedFormula : TraceFormula Dh.protocolSig :=
  tamarinFormula
    All A B x y #i #j. Secret(A, B, exp(exp("g", x), y)) @ #i & K(exp(exp("g", y), x)) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

end Formulas

/-! ## One role's key lemma, reused for the other role -/

/-- **`alice_key_secrecy`**, modulo all of the model's equations, by plan search over the graph
sources. -/
theorem alice_key_secrecy : TraceFormula.Holds Dh.registry aliceKeySecrecyFormula := by
  certify

/-- `alice_key_secrecy`, ready to be seeded. -/
def aliceKeySecrecy : ReusableLemma Dh.registry :=
  ReusableLemma.ofHolds alice_key_secrecy

section TwoEntries

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- Two entries of the model's table refined by `types` (`Dh.registry_refinedTable`): those of a
signature and of a fresh name. -/
def twoEntries : List (GraphSource Dh.protocolSig) :=
  SourceEntry.graphSources
    [Dh.registry_refinedTable.entry1, Dh.registry_refinedTable.entry5]

-- They are the entries of `KU(sign(?0, ?1))` and of a fresh name.
#guard [Dh.registry_refinedTable.entry1, Dh.registry_refinedTable.entry5].map
  (fun e => Refutation.Search.goalText Dh.registry e.goal) == ["KU(sign(?0, ?1))", "KU(~?0)"]

/-- Their certificate, the table's. -/
instance : CertifiedGraphSourcesOn Dh.registry
    (HasRedundancyCriteria.criteria (registry := Dh.registry)).NonRedundant twoEntries :=
  ⟨SourceEntry.graphSourcesExtendOn Dh.registry _ fun e he =>
    Dh.registry_refinedTable.checked e (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [Dh.registry_refinedTable])⟩

/-- `certify` reads these in place of the model's. -/
local instance (priority := high) : DefaultGraphSourcesUnderCriteria Dh.registry :=
  ⟨twoEntries⟩

-- Without `alice_key_secrecy`, `certify` fails on Bob's key with these two entries.
/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `chase Setup_Alice #92` — case-split the sources of Setup_Alice(?50, ?51, ?52, ?53, ?54)
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: supplies: no edge ends at the premise Setup_Alice(?50, ?51, ?52, ?53, ?54) (position 0) of the step at #92
path from the goal (76 steps):
  1. decompose ((∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)) ∧ (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0)))
  2. `origin K` — the step that emitted K(exp($g, mult(~?8, ~?20))) → isend at #1
  3. `origin Commit` — the step that emitted Commit($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?20))))) → Bob_recv at #0
  4. substitute exp(exp($g, ~?20), ~?8) for ?2, which the context defines so
  5. `chase St_Bob_1` — case-split the sources of St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?20)) → Bob_recvAndSend at #8
  6. `chase Setup_Bob` — case-split the sources of Setup_Bob(~?3, $?1, $?0, ~?6, ~?7) → Bob_init at #15
  7. `chase Sk` — case-split the sources of Sk($?1, ~?6) → Register_key at #17
  8. `chase Pubk` — case-split the sources of Pubk($?0, pk(~?7)) → Register_key at #19
  9. `origin KU #7` — the step that emitted KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7)) → case 1 of 3: Register_key at #37
  10. substitute sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7) for ?14, which the context defines so
  11. substitute ~?7 for ?18, which the context defines so
  12. substitute exp($g, ~?20) for ?9, which the context defines so
  13. substitute exp($g, ~?8) for ?21, which the context defines so
  14. substitute $?1 for ?17, which the context defines so
  15. substitute $?0 for ?16, which the context defines so
  16. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  17. #19 = #35: rename #35 to #19, and keep one copy of what becomes one
  18. #20 = #36: rename #36 to #20, and keep one copy of what becomes one
  19. split exp($g, mult(~?8, ~?20)) on the variants of its symbol, where it stands → case 2 of 2
  20. substitute mult(~?8, ~?20) for ?23, which the context defines so
  21. `origin KU #28` — the step that emitted KU(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6)) → case 2 of 3: Register_key at #53
  22. substitute sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6) for ?28, which the context defines so
  23. substitute ~?6 for ?32, which the context defines so
  24. substitute exp($g, ~?20) for ?35, which the context defines so
  25. substitute $?0 for ?31, which the context defines so
  26. substitute $?1 for ?30, which the context defines so
  27. `collide 19` — the steps that take Fr(~?6) coincide, and so do those that generate it
  28. #37 = #51: rename #51 to #37, and keep one copy of what becomes one
  29. #38 = #52: rename #52 to #38, and keep one copy of what becomes one
  30. KU(exp($g, ~?20)) logged at #14 and #48: one step, #14 = #48 → #14 = #48
  31. #14 = #48: rename #48 to #14, and keep one copy of what becomes one
  32. split exp($g, ~?34) = exp($g, ~?8) on the ways to identify its nonces → ~?8 = ~?8
  33. substitute ~?8 for ?34, which the context defines so
  34. `collide 8` — the steps that take Fr(~?8) coincide, and so do those that generate it
  35. #8 and #42 are one step: its nodes have one rule, and equal parameters
  36. substitute ~?7 for ?33, which the context defines so
  37. substitute ~?6 for ?19, which the context defines so
  38. substitute ~?3 for ?29, which the context defines so
  39. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  40. `collide 3` — the steps that take Fr(~?3) coincide, and so do those that generate it
  41. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  42. the edges #47.0 → #42.2 and #13.0 → #8.2 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #47
  43. #13 = #47: rename #47 to #13, and keep one copy of what becomes one
  44. #17 = #37: rename #37 to #17, and keep one copy of what becomes one
  45. #18 = #38: rename #38 to #18, and keep one copy of what becomes one
  46. #15 = #49: rename #49 to #15, and keep one copy of what becomes one
  47. #16 = #50: rename #50 to #16, and keep one copy of what becomes one
  48. #19 = #53: rename #53 to #19, and keep one copy of what becomes one
  49. #20 = #54: rename #54 to #20, and keep one copy of what becomes one
  50. #8 = #42: rename #42 to #8, and keep one copy of what becomes one
  51. #11 = #45: rename #45 to #11, and keep one copy of what becomes one
  52. `origin KU #3` — the step that emitted KU(exp($g, mult(~?8, ~?20))) → case 1 of 7: coerce at #3
  53. `chase KD #3` — case-split the sources of KD(exp($g, mult(~?8, ~?20))) → irecv at #55
  54. `chase Out #55` — case-split the sources of Out(sign(format($1, $?38, $?39, ?43, exp($g, ~?42)), ~?40)) → case 4 of 5: Alice_recvAndSend at #56
  55. substitute sign(format($1, $?38, $?39, ?43, exp($g, ~?42)), ~?40) for ?36, which the context defines so
  56. the chain (#55, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 1 of 6: kd_extract at #61
  57. the chain (#61, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 4 of 10: kd_ex4 at #62
  58. `chase St_Alice_1 #56` — case-split the sources of St_Alice_1(~?37, $?38, $?39, ~?40, ~?41, ~?42) → Alice_send at #63
  59. `chase Setup_Alice #63` — case-split the sources of Setup_Alice(~?37, $?38, $?39, ~?40, ~?41) → Alice_init at #67
  60. `chase Sk #67` — case-split the sources of Sk($?38, ~?40) → Register_key at #69
  61. `chase Pubk #67` — case-split the sources of Pubk($?39, pk(~?41)) → Register_key at #71
  62. `origin KU #60` — the step that emitted KU(sign(format($0, $?39, $?38, exp($g, ~?42), ?43), ~?41)) → case 3 of 3: ku_sign at #60
  63. `origin KU #77` — the step that emitted KU(~?41) → case 1 of 2: Register_key at #82
  64. substitute ~?41 for ?47, which the context defines so
  65. `collide 41` — the steps that take Fr(~?41) coincide, and so do those that generate it
  66. #71 and #82 are one step: its nodes have one rule, and equal parameters → $?39 = $?39
  67. substitute $?39 for ?48, which the context defines so
  68. #71 = #82: rename #82 to #71, and keep one copy of what becomes one
  69. #72 = #83: rename #83 to #72, and keep one copy of what becomes one
  70. `origin KU #75` — the step that emitted KU(format($0, $?39, $?38, exp($g, ~?42), ?43)) → case 1 of 8: coerce at #75
  71. `chase KD #75` — case-split the sources of KD(format($0, $?39, $?38, exp($g, ~?42), ?43)) → irecv at #84
  72. `chase Out #84` — case-split the sources of Out(sign(format($1, ?51, ?52, ?56, exp($g, ~?55)), ?53)) → case 4 of 5: Alice_recvAndSend at #85
  73. substitute sign(format($1, ?51, ?52, ?56, exp($g, ~?55)), ?53) for ?49, which the context defines so
  74. the chain (#84, 0) ~~> (#75, 0) ends there, or takes a deconstruction step → case 1 of 6: kd_extract at #90
  75. the chain (#90, 0) ~~> (#75, 0) ends there, or takes a deconstruction step → case 2 of 10: kd_ex2 at #91
  76. `chase St_Alice_1 #85` — case-split the sources of St_Alice_1(?50, ?51, ?52, ?53, ?54, ~?55) → Alice_send at #92
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #11  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #8  [Fr(~?8)]
■ #14  KU(exp($g, ~?20))
    ⤷ before #13  [KU(exp($g, ~?20))]
■ #16  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #15  [Fr(~?3)]
■ #18  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #17  [Fr(~?6)]
■ #20  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #19  [Fr(~?7)]
■ #32  fr
    actions:  FreshBuiltin(~?20)
    ⤷ before #29  [Fr(~?20)]
■ #34  fr
    actions:  FreshBuiltin(~?15)
    ⤷ before #33  [Fr(~?15)]
■ #66  fr
    actions:  FreshBuiltin(~?42)
    ⤷ before #63  [Fr(~?42)]
■ #68  fr
    actions:  FreshBuiltin(~?37)
    ⤷ before #67  [Fr(~?37)]
■ #70  fr
    actions:  FreshBuiltin(~?40)
    ⤷ before #69  [Fr(~?40)]
■ #72  fr
    actions:  FreshBuiltin(~?41)
    ⤷ before #71  [Fr(~?41)]
■ #89  KU(sign(format($0, ?52, ?51, exp($g, ~?55), ?56), ?54))
    ⤷ before #88  [KU(sign(format($0, ?52, ?51, exp($g, ~?55), ?56), ?54))]
■ #95  fr
    actions:  FreshBuiltin(~?55)
    ⤷ before #92  [Fr(~?55)]
■ #13  isend
    consumes: KU(exp($g, ~?20))
    actions:  K(exp($g, ~?20))
    ⤷ before #8  [In(exp($g, ~?20))]
■ #17  Register_key
    consumes: Fr(~?6)
    ⤷ before #33  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #19  Register_key
    consumes: Fr(~?7)
    ⤷ before #33  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #69  Register_key
    consumes: Fr(~?40)
    ⤷ before #67  [Sk($?38, ~?40) ?, Pubk($?39, pk(~?41)) ?]
■ #71  Register_key
    consumes: Fr(~?41)
    ⤷ before #81  [Sk($?39, ~?41)]
    ⤷ before #67  [Sk($?38, ~?40) ?, Pubk($?39, pk(~?41)) ?]
■ #88  isend
    consumes: KU(sign(format($0, ?52, ?51, exp($g, ~?55), ?56), ?54))
    actions:  K(sign(format($0, ?52, ?51, exp($g, ~?55), ?56), ?54))
    ⤷ before #85  [In(sign(format($0, ?52, ?51, exp($g, ~?55), ?56), ?54))]
■ #92  Alice_send
    consumes: Setup_Alice(?50, ?51, ?52, ?53, ?54), Fr(~?55)
    ⤷ before #85  [St_Alice_1(?50, ?51, ?52, ?53, ?54, ~?55)]
■ #15  Bob_init
    consumes: Fr(~?3), Sk($?1, ~?6), Pubk($?0, pk(~?7))
    ⤷ before #8  [Setup_Bob(~?3, $?1, $?0, ~?6, ~?7)]
■ #33  Alice_init
    consumes: Fr(~?15), Sk($?0, ~?7), Pubk($?1, pk(~?6))
    ⤷ before #29  [Setup_Alice(~?15, $?0, $?1, ~?7, ~?6)]
■ #67  Alice_init
    consumes: Fr(~?37), Sk($?38, ~?40), Pubk($?39, pk(~?41))
    ⤷ before #63  [Setup_Alice(~?37, $?38, $?39, ~?40, ~?41)]
■ #81  Corrupt_Ltk
    consumes: Sk($?39, ~?41)
    actions:  Corrupt($?39)
    ⤷ before #80  [Out(~?41)]
■ #85  Alice_recvAndSend
    consumes: St_Alice_1(?50, ?51, ?52, ?53, ?54, ~?55), In(sign(format($0, ?52, ?51, exp($g, ~?55), ?56), ?54))
    actions:  IN_ALICE(?56, format($0, ?52, ?51, exp($g, ~?55), ?56)), Secret(?51, ?52, exp(?56, ~?55)), Running($R, $I, pair(?51, pair(?52, exp(?56, ~?55)))), Commit($I, $R, pair(?51, pair(?52, exp(?56, ~?55))))
    ⤷ before #84  [Out(sign(format($1, ?51, ?52, ?56, exp($g, ~?55)), ?53))]
■ #8  Bob_recvAndSend
    consumes: Setup_Bob(~?3, $?1, $?0, ~?6, ~?7), Fr(~?8), In(exp($g, ~?20))
    actions:  OUT_BOB(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8))), Running($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?20)))))
    ⤷ before #41  [Out(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))]
    ⤷ before #0  [St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?20))]
■ #29  Alice_send
    consumes: Setup_Alice(~?15, $?0, $?1, ~?7, ~?6), Fr(~?20)
    ⤷ before #24  [St_Alice_1(~?15, $?0, $?1, ~?7, ~?6, ~?20)]
■ #63  Alice_send
    consumes: Setup_Alice(~?37, $?38, $?39, ~?40, ~?41), Fr(~?42)
    ⤷ before #56  [St_Alice_1(~?37, $?38, $?39, ~?40, ~?41, ~?42)]
■ #80  irecv
    consumes: Out(~?41)
    ⤷ before #77  [KD(~?41)]
■ #84  irecv
    consumes: Out(sign(format($1, ?51, ?52, ?56, exp($g, ~?55)), ?53))
    ⤷ before #90  [KD(sign(format($1, ?51, ?52, ?56, exp($g, ~?55)), ?53))]
    ⤷ before #75  [KD(format($0, $?39, $?38, exp($g, ~?42), ?43)) ?]
■ #41  irecv
    consumes: Out(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))
    ⤷ before #28  [KD(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))]
■ #77  coerce
    consumes: KD(~?41)
    actions:  KU(~?41)
    ⤷ before #60  [KU(format($0, $?39, $?38, exp($g, ~?42), ?43)) ?, KU(~?41) ?]
■ #90  kd_extract
    consumes: KD(sign(format($1, ?51, ?52, ?56, exp($g, ~?55)), ?53))
    ⤷ before #91  [KD(format($1, ?51, ?52, ?56, exp($g, ~?55)))]
    ⤷ before #75  [KD(format($0, $?39, $?38, exp($g, ~?42), ?43)) ?]
■ #28  coerce
    consumes: KD(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))
    actions:  KU(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))
    ⤷ before #27  [KU(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))]
■ #91  kd_ex2
    consumes: KD(format($1, ?51, ?52, ?56, exp($g, ~?55)))
    ⤷ before #75  [KD(format($0, $?39, $?38, exp($g, ~?42), ?43)) ?]
■ #27  isend
    consumes: KU(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))
    actions:  K(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))
    ⤷ before #24  [In(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))]
■ #75  coerce
    consumes: KD(format($0, $?39, $?38, exp($g, ~?42), ?43))
    actions:  KU(format($0, $?39, $?38, exp($g, ~?42), ?43))
    ⤷ before #60  [KU(format($0, $?39, $?38, exp($g, ~?42), ?43)) ?, KU(~?41) ?]
■ #24  Alice_recvAndSend
    consumes: St_Alice_1(~?15, $?0, $?1, ~?7, ~?6, ~?20), In(sign(format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8)), ~?6))
    actions:  IN_ALICE(exp($g, ~?8), format($0, $?1, $?0, exp($g, ~?20), exp($g, ~?8))), Secret($?0, $?1, exp($g, mult(~?8, ~?20))), Running($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?20))))), Commit($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?20)))))
    ⤷ before #23  [Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))]
■ #60  ku_sign
    consumes: KU(format($0, $?39, $?38, exp($g, ~?42), ?43)), KU(~?41)
    actions:  KU(sign(format($0, $?39, $?38, exp($g, ~?42), ?43), ~?41))
    ⤷ before #59  [KU(sign(format($0, $?39, $?38, exp($g, ~?42), ?43), ~?41))]
■ #23  irecv
    consumes: Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))
    ⤷ before #7  [KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))]
■ #59  isend
    consumes: KU(sign(format($0, $?39, $?38, exp($g, ~?42), ?43), ~?41))
    actions:  K(sign(format($0, $?39, $?38, exp($g, ~?42), ?43), ~?41))
    ⤷ before #56  [In(sign(format($0, $?39, $?38, exp($g, ~?42), ?43), ~?41))]
■ #7  coerce
    consumes: KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))
    actions:  KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))
    ⤷ before #6  [KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))]
■ #56  Alice_recvAndSend
    consumes: St_Alice_1(~?37, $?38, $?39, ~?40, ~?41, ~?42), In(sign(format($0, $?39, $?38, exp($g, ~?42), ?43), ~?41))
    actions:  IN_ALICE(?43, format($0, $?39, $?38, exp($g, ~?42), ?43)), Secret($?38, $?39, exp(?43, ~?42)), Running($R, $I, pair($?38, pair($?39, exp(?43, ~?42)))), Commit($I, $R, pair($?38, pair($?39, exp(?43, ~?42))))
    ⤷ before #55  [Out(sign(format($1, $?38, $?39, ?43, exp($g, ~?42)), ~?40))]
■ #6  isend
    consumes: KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))
    actions:  K(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))
    ⤷ before #0  [In(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))]
■ #55  irecv
    consumes: Out(sign(format($1, $?38, $?39, ?43, exp($g, ~?42)), ~?40))
    ⤷ before #61  [KD(sign(format($1, $?38, $?39, ?43, exp($g, ~?42)), ~?40))]
    ⤷ before #3  [KD(exp($g, mult(~?8, ~?20))) ?]
■ #0  Bob_recv
    consumes: St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?20)), In(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?20)), ~?7))
    actions:  Commit($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?20))))), Secret($?0, $?1, exp($g, mult(~?8, ~?20)))
■ #61  kd_extract
    consumes: KD(sign(format($1, $?38, $?39, ?43, exp($g, ~?42)), ~?40))
    ⤷ before #62  [KD(format($1, $?38, $?39, ?43, exp($g, ~?42)))]
    ⤷ before #3  [KD(exp($g, mult(~?8, ~?20))) ?]
■ #62  kd_ex4
    consumes: KD(format($1, $?38, $?39, ?43, exp($g, ~?42)))
    ⤷ before #3  [KD(exp($g, mult(~?8, ~?20))) ?]
■ #3  coerce
    consumes: KD(exp($g, mult(~?8, ~?20)))
    actions:  KU(exp($g, mult(~?8, ~?20)))
    ⤷ before #1  [KU(exp($g, mult(~?8, ~?20)))]
■ #1  isend
    consumes: KU(exp($g, mult(~?8, ~?20)))
    actions:  K(exp($g, mult(~?8, ~?20)))
constraints: (#91, 0) ~~> (#75, 0); (#90, 0) ~~> (#75, 0); (#84, 0) ~~> (#75, 0); (#80, 0) ~~> (#77, 0); (#62, 0) ~~> (#3, 0); (#61, 0) ~~> (#3, 0); (#55, 0) ~~> (#3, 0); (#41, 0) ~~> (#28, 0); irreducible exp($g, mult(~?8, ~?20)); (#23, 0) ~~> (#7, 0); (∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)); (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0))
32 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `chase Setup_Alice #92` — case-split the sources of Setup_Alice(?50, ?51, ?52, ?53, ?54)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Setup_Alice #92` — case-split the sources of Setup_Alice(?50, ?51, ?52, ?53, ?54)
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#93, 0) ~~> (#3, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `chase Sk #94` — case-split the sources of Sk(?51, ?53)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Sk #94` — case-split the sources of Sk(?51, ?53)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Setup_Alice #75` — case-split the sources of Setup_Alice(?53, ?54, ?55, ?56, ?57)
  - out of fuel: this path used up its fuel; the search's next move there: `chase Setup_Alice #80` — case-split the sources of Setup_Alice(?53, ?54, ?55, ?56, ?57)
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#80, 0) ~~> (#55, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#74, 0) ~~> (#55, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: split exp($g, ~?51) on the variants of its symbol, where it stands
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: split exp($g, ~?51) on the variants of its symbol, where it stands
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU #76` — the step that emitted KU(mult(exp($g, mult(~?8, ~?20)), inv(mult(?52, exp($g, ~?51)))))
  … and 20 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : TraceFormula.Holds Dh.registry bobKeySecrecyFormula := by
  certify

/-- **`bob_key_secrecy`**, modulo all of the model's equations, from `alice_key_secrecy`: its guard
meets Bob's key only modulo the theory. -/
theorem bob_key_secrecy : TraceFormula.Holds Dh.registry bobKeySecrecyFormula := by
  certify with [aliceKeySecrecy]

end TwoEntries

/-! ## Matcher tests -/

/-- **`key_secrecy`**, modulo all of the model's equations, by plan search over the graph
sources. -/
theorem key_secrecy : TraceFormula.Holds Dh.registry keySecrecyFormula := by
  certify

/-- `key_secrecy`, ready to be seeded. -/
def keySecrecy : ReusableLemma Dh.registry := ReusableLemma.ofHolds key_secrecy

/--
warning: certify: the lemma `key_secrecy_commuted` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?2` in `∃ ?2 ?3 #0 #1. Secret(?0, ?1, exp(exp($g, ?2), ?3)) @ #0 ∧ K(exp(exp($g, ?3), ?2)) @ #1 ∧ (∀ #2. ¬Corrupt(?0) @ #2 ∨ #2 ≮ #0) ∧ (∀ #2. ¬Corrupt(?1) @ #2 ∨ #2 ≮ #0)`.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
-/
#guard_msgs (warning) in
/-- **`key_secrecy_commuted`**, modulo all of the model's equations, from `key_secrecy`: its guard
matches only modulo the theory. -/
theorem key_secrecy_commuted : TraceFormula.Holds Dh.registry keySecrecyCommutedFormula := by
  certify with [keySecrecy]

#print axioms alice_key_secrecy
#print axioms bob_key_secrecy
#print axioms key_secrecy
#print axioms key_secrecy_commuted

end Tamalean.Test.Reuse.LemmasDH
