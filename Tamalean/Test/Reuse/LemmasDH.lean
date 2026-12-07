module

public import Tamalean.Examples.DH.Types
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.DH.Types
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

namespace Tamalean.Test.Reuse.LemmasDH

open Tamalean.Core Tamalean.Examples.DH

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
theorem alice_key_secrecy : ModuloTheory.Holds Dh.registry aliceKeySecrecyFormula := by
  certify

/-- `alice_key_secrecy`, ready to be seeded. -/
def aliceKeySecrecy : ReusableLemma Dh.registry :=
  ReusableLemma.ofModuloHolds alice_key_secrecy

section TwoEntries

open Tamalean.Core.Refutation.Checker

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
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: split exp($g, mult(~?55, ?58)) = exp($g, mult(~?8, ~?18)) on the variants of exp($g, mult(~?55, ?58))
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: equations and sorts: the equation exp($g, mult(~?55, ?58)) = exp($g, mult(~?8, ~?18)) does not hold once the leaf's definitions are substituted: exp($g, mult(~?55, ?58)) ≠ exp($g, mult(~?8, ~?18))
path from the goal (89 steps):
  1. decompose ((∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)) ∧ (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0)))
  2. `origin Commit` — the step that emitted Commit($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?18))))) → Bob_recv at #0
  3. substitute exp(exp($g, ~?18), ~?8) for ?2, which the context defines so
  4. `origin K 2` — the step that emitted K(exp(exp($g, ~?18), ~?8)) → isend at #1
  5. `chase St_Bob_1` — case-split the sources of St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?18)) → Bob_recvAndSend at #8
  6. `chase Setup_Bob` — case-split the sources of Setup_Bob(~?3, $?1, $?0, ~?6, ~?7) → Bob_init at #15
  7. `chase Sk` — case-split the sources of Sk($?1, ~?6) → Register_key at #17
  8. `chase Pubk` — case-split the sources of Pubk($?0, pk(~?7)) → Register_key at #19
  9. `origin KU 3` — the step that emitted KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7)) → case 1 of 3: Register_key at #37
  10. substitute sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7) for ?12, which the context defines so
  11. substitute ~?7 for ?16, which the context defines so
  12. substitute exp($g, ~?18) for ?9, which the context defines so
  13. substitute exp($g, ~?8) for ?19, which the context defines so
  14. substitute $?1 for ?15, which the context defines so
  15. substitute $?0 for ?14, which the context defines so
  16. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  17. #19 = #35: rename #35 to #19, and keep one copy of what becomes one
  18. #20 = #36: rename #36 to #20, and keep one copy of what becomes one
  19. `origin KU 1` — the step that emitted KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6)) → case 2 of 3: Register_key at #53
  20. substitute sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6) for ?22, which the context defines so
  21. substitute ~?6 for ?26, which the context defines so
  22. substitute exp($g, ~?18) for ?29, which the context defines so
  23. substitute $?0 for ?25, which the context defines so
  24. substitute $?1 for ?24, which the context defines so
  25. `collide 17` — the steps that take Fr(~?6) coincide, and so do those that generate it
  26. #37 = #51: rename #51 to #37, and keep one copy of what becomes one
  27. #38 = #52: rename #52 to #38, and keep one copy of what becomes one
  28. KU(exp($g, ~?18)) logged at #14 and #48: one step, #14 = #48 → #14 = #48
  29. #14 = #48: rename #48 to #14, and keep one copy of what becomes one
  30. split exp($g, ~?28) = exp($g, ~?8) on the ways to identify its nonces → ~?8 = ~?8
  31. substitute ~?8 for ?28, which the context defines so
  32. `collide 8` — the steps that take Fr(~?8) coincide, and so do those that generate it
  33. #8 and #42 are one step: its nodes have one rule, and equal parameters
  34. substitute ~?7 for ?27, which the context defines so
  35. substitute ~?6 for ?17, which the context defines so
  36. substitute ~?3 for ?23, which the context defines so
  37. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  38. `collide 3` — the steps that take Fr(~?3) coincide, and so do those that generate it
  39. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  40. the edges #47.0 → #42.2 and #13.0 → #8.2 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #47
  41. #13 = #47: rename #47 to #13, and keep one copy of what becomes one
  42. #17 = #37: rename #37 to #17, and keep one copy of what becomes one
  43. #18 = #38: rename #38 to #18, and keep one copy of what becomes one
  44. #15 = #49: rename #49 to #15, and keep one copy of what becomes one
  45. #16 = #50: rename #50 to #16, and keep one copy of what becomes one
  46. #19 = #53: rename #53 to #19, and keep one copy of what becomes one
  47. #20 = #54: rename #54 to #20, and keep one copy of what becomes one
  48. #8 = #42: rename #42 to #8, and keep one copy of what becomes one
  49. #11 = #45: rename #45 to #11, and keep one copy of what becomes one
  50. `origin KU 2` — the step that emitted KU(exp($g, ~?18)) → case 1 of 7: coerce at #14
  51. `chase KD 1` — case-split the sources of KD(exp($g, ~?18)) → irecv at #55
  52. `chase Out 1` — case-split the sources of Out(exp($g, ~?18)) → case 3 of 5: Alice_send at #56
  53. substitute exp($g, ~?18) for ?30, which the context defines so
  54. the chain (#55, 0) ~~> (#14, 0) ends there, or takes a deconstruction step → case 1 of 6
  55. split exp($g, ~?36) = exp($g, ~?18) on the ways to identify its nonces → ~?18 = ~?18
  56. substitute ~?18 for ?36, which the context defines so
  57. `collide 18` — the steps that take Fr(~?18) coincide, and so do those that generate it
  58. #29 and #56 are one step: its nodes have one rule, and equal parameters
  59. substitute ~?6 for ?35, which the context defines so
  60. substitute ~?7 for ?34, which the context defines so
  61. substitute $?1 for ?33, which the context defines so
  62. substitute $?0 for ?32, which the context defines so
  63. substitute ~?13 for ?31, which the context defines so
  64. #29 = #56: rename #56 to #29, and keep one copy of what becomes one
  65. #32 = #59: rename #59 to #32, and keep one copy of what becomes one
  66. split exp($g, mult(~?8, ~?18)) on the variants of its symbol, where it stands → case 2 of 2
  67. substitute mult(~?8, ~?18) for ?38, which the context defines so
  68. `origin KU 4` — the step that emitted KU(exp($g, mult(~?8, ~?18))) → case 1 of 7: coerce at #7
  69. `chase KD 1` — case-split the sources of KD(exp($g, mult(~?8, ~?18))) → irecv at #60
  70. `chase Out 1` — case-split the sources of Out(sign(format($1, $?41, $?42, exp($g, ~?55), exp($g, ~?45)), ~?43)) → case 4 of 5: Alice_recvAndSend at #61
  71. substitute sign(format($1, $?41, $?42, exp($g, ~?55), exp($g, ~?45)), ~?43) for ?39, which the context defines so
  72. the chain (#60, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 1 of 6: kd_extract at #66
  73. the chain (#66, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 4 of 10: kd_ex4 at #67
  74. `chase St_Alice_1 1` — case-split the sources of St_Alice_1(~?40, $?41, $?42, ~?43, ~?44, ~?45) → Alice_send at #68
  75. `chase Setup_Alice 1` — case-split the sources of Setup_Alice(~?40, $?41, $?42, ~?43, ~?44) → Alice_init at #72
  76. `chase Sk 1` — case-split the sources of Sk($?41, ~?43) → Register_key at #74
  77. `chase Pubk 1` — case-split the sources of Pubk($?42, pk(~?44)) → Register_key at #76
  78. `origin KU 1` — the step that emitted KU(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44)) → case 2 of 3: Register_key at #92
  79. substitute sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44) for ?49, which the context defines so
  80. substitute ~?44 for ?53, which the context defines so
  81. substitute exp($g, ~?55) for ?46, which the context defines so
  82. substitute exp($g, ~?45) for ?56, which the context defines so
  83. substitute $?41 for ?52, which the context defines so
  84. substitute $?42 for ?51, which the context defines so
  85. `collide 44` — the steps that take Fr(~?44) coincide, and so do those that generate it
  86. #76 = #90: rename #90 to #76, and keep one copy of what becomes one
  87. #77 = #91: rename #91 to #77, and keep one copy of what becomes one
  88. the chain (#67, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #94
  89. the chain (#94, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 1 of 6
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #11 = #45  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #8  [Fr(~?8)]
■ #16 = #50  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #15  [Fr(~?3)]
■ #18 = #38 = #52  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #17  [Fr(~?6)]
■ #20 = #36 = #54  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #19  [Fr(~?7)]
■ #32 = #59  fr
    actions:  FreshBuiltin(~?18)
    ⤷ before #29  [Fr(~?18)]
■ #34  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #33  [Fr(~?13)]
■ #71  fr
    actions:  FreshBuiltin(~?45)
    ⤷ before #68  [Fr(~?45)]
■ #73  fr
    actions:  FreshBuiltin(~?40)
    ⤷ before #72  [Fr(~?40)]
■ #75  fr
    actions:  FreshBuiltin(~?43)
    ⤷ before #74  [Fr(~?43)]
■ #77 = #91  fr
    actions:  FreshBuiltin(~?44)
    ⤷ before #76  [Fr(~?44)]
■ #84  fr
    actions:  FreshBuiltin(~?55)
    ⤷ before #81  [Fr(~?55)]
■ #87  KU(exp($g, ~?45))
    ⤷ before #86  [KU(exp($g, ~?45))]
■ #89  fr
    actions:  FreshBuiltin(~?50)
    ⤷ before #88  [Fr(~?50)]
■ #93  fr
    actions:  FreshBuiltin(~?54)
    ⤷ before #92  [Fr(~?54)]
■ #97  KU(?58)
    ⤷ before #94  [KD(exp($g, ~?55)) ?, KU(?58)]
■ #17 = #37 = #51  Register_key
    consumes: Fr(~?6)
    ⤷ before #33  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #19 = #35 = #53  Register_key
    consumes: Fr(~?7)
    ⤷ before #33  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #74  Register_key
    consumes: Fr(~?43)
    ⤷ before #72  [Sk($?41, ~?43) ?, Pubk($?42, pk(~?44)) ?]
■ #76 = #90  Register_key
    consumes: Fr(~?44)
    ⤷ before #88  [Sk($?42, ~?44) ?, Pubk($?41, pk(~?54)) ?]
    ⤷ before #72  [Sk($?41, ~?43) ?, Pubk($?42, pk(~?44)) ?]
■ #86  isend
    consumes: KU(exp($g, ~?45))
    actions:  K(exp($g, ~?45))
    ⤷ before #81  [In(exp($g, ~?45))]
■ #92  Register_key
    consumes: Fr(~?54)
    ⤷ before #88  [Sk($?42, ~?44) ?, Pubk($?41, pk(~?54)) ?]
■ #15 = #49  Bob_init
    consumes: Fr(~?3), Sk($?1, ~?6), Pubk($?0, pk(~?7))
    ⤷ before #8  [Setup_Bob(~?3, $?1, $?0, ~?6, ~?7)]
■ #33  Alice_init
    consumes: Fr(~?13), Sk($?0, ~?7), Pubk($?1, pk(~?6))
    ⤷ before #29  [Setup_Alice(~?13, $?0, $?1, ~?7, ~?6)]
■ #72  Alice_init
    consumes: Fr(~?40), Sk($?41, ~?43), Pubk($?42, pk(~?44))
    ⤷ before #68  [Setup_Alice(~?40, $?41, $?42, ~?43, ~?44)]
■ #88  Bob_init
    consumes: Fr(~?50), Sk($?42, ~?44), Pubk($?41, pk(~?54))
    ⤷ before #81  [Setup_Bob(~?50, $?42, $?41, ~?44, ~?54)]
■ #29 = #56  Alice_send
    consumes: Setup_Alice(~?13, $?0, $?1, ~?7, ~?6), Fr(~?18)
    ⤷ before #55  [Out(exp($g, ~?18))]
    ⤷ before #24  [St_Alice_1(~?13, $?0, $?1, ~?7, ~?6, ~?18)]
■ #68  Alice_send
    consumes: Setup_Alice(~?40, $?41, $?42, ~?43, ~?44), Fr(~?45)
    ⤷ before #61  [St_Alice_1(~?40, $?41, $?42, ~?43, ~?44, ~?45)]
■ #81  Bob_recvAndSend
    consumes: Setup_Bob(~?50, $?42, $?41, ~?44, ~?54), Fr(~?55), In(exp($g, ~?45))
    actions:  OUT_BOB(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55))), Running($I, $R, pair($?41, pair($?42, exp($g, mult(~?45, ~?55)))))
    ⤷ before #80  [Out(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))]
■ #55  irecv
    consumes: Out(exp($g, ~?18))
    ⤷ before #14  [KD(exp($g, ~?18))]
■ #80  irecv
    consumes: Out(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))
    ⤷ before #65  [KD(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))]
■ #14 = #48  coerce
    consumes: KD(exp($g, ~?18))
    actions:  KU(exp($g, ~?18))
    ⤷ before #13  [KU(exp($g, ~?18))]
■ #65  coerce
    consumes: KD(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))
    actions:  KU(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))
    ⤷ before #64  [KU(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))]
■ #13 = #47  isend
    consumes: KU(exp($g, ~?18))
    actions:  K(exp($g, ~?18))
    ⤷ before #8  [In(exp($g, ~?18))]
■ #64  isend
    consumes: KU(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))
    actions:  K(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))
    ⤷ before #61  [In(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))]
■ #8 = #42  Bob_recvAndSend
    consumes: Setup_Bob(~?3, $?1, $?0, ~?6, ~?7), Fr(~?8), In(exp($g, ~?18))
    actions:  OUT_BOB(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8))), Running($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?18)))))
    ⤷ before #41  [Out(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
    ⤷ before #0  [St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?18))]
■ #61  Alice_recvAndSend
    consumes: St_Alice_1(~?40, $?41, $?42, ~?43, ~?44, ~?45), In(sign(format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55)), ~?44))
    actions:  IN_ALICE(exp($g, ~?55), format($0, $?42, $?41, exp($g, ~?45), exp($g, ~?55))), Secret($?41, $?42, exp($g, mult(~?45, ~?55))), Running($R, $I, pair($?41, pair($?42, exp($g, mult(~?45, ~?55))))), Commit($I, $R, pair($?41, pair($?42, exp($g, mult(~?45, ~?55)))))
    ⤷ before #60  [Out(sign(format($1, $?41, $?42, exp($g, ~?55), exp($g, ~?45)), ~?43))]
■ #41  irecv
    consumes: Out(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #28  [KD(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #60  irecv
    consumes: Out(sign(format($1, $?41, $?42, exp($g, ~?55), exp($g, ~?45)), ~?43))
    ⤷ before #66  [KD(sign(format($1, $?41, $?42, exp($g, ~?55), exp($g, ~?45)), ~?43))]
    ⤷ before #7  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #28  coerce
    consumes: KD(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #27  [KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #66  kd_extract
    consumes: KD(sign(format($1, $?41, $?42, exp($g, ~?55), exp($g, ~?45)), ~?43))
    ⤷ before #67  [KD(format($1, $?41, $?42, exp($g, ~?55), exp($g, ~?45)))]
    ⤷ before #7  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #27  isend
    consumes: KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  K(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #24  [In(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #67  kd_ex4
    consumes: KD(format($1, $?41, $?42, exp($g, ~?55), exp($g, ~?45)))
    ⤷ before #94  [KD(exp($g, ~?55)) ?]
    ⤷ before #7  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #24  Alice_recvAndSend
    consumes: St_Alice_1(~?13, $?0, $?1, ~?7, ~?6, ~?18), In(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  IN_ALICE(exp($g, ~?8), format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8))), Secret($?0, $?1, exp($g, mult(~?8, ~?18))), Running($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?18))))), Commit($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?18)))))
    ⤷ before #23  [Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #94  d_exp_0
    consumes: KD(exp($g, ~?55)), KU(?58)
    ⤷ before #7  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #7  coerce
    consumes: KD(exp($g, mult(~?8, ~?18)))
    actions:  KU(exp($g, mult(~?8, ~?18)))
    ⤷ before #1  [KU(exp($g, mult(~?8, ~?18)))]
■ #23  irecv
    consumes: Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    ⤷ before #6  [KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #1  isend
    consumes: KU(exp($g, mult(~?8, ~?18)))
    actions:  K(exp($g, mult(~?8, ~?18)))
■ #6  coerce
    consumes: KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    actions:  KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    ⤷ before #5  [KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #5  isend
    consumes: KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    actions:  K(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    ⤷ before #0  [In(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #0  Bob_recv
    consumes: St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?18)), In(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    actions:  Commit($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?18))))), Secret($?0, $?1, exp($g, mult(~?8, ~?18)))
constraints: exp($g, mult(~?55, ?58)) = exp($g, mult(~?8, ~?18)); (#94, 0) ~~> (#7, 0); (#80, 0) ~~> (#65, 0); (#67, 0) ~~> (#7, 0); (#66, 0) ~~> (#7, 0); (#60, 0) ~~> (#7, 0); irreducible exp($g, mult(~?8, ~?18)); (#55, 0) ~~> (#14, 0); (#41, 0) ~~> (#28, 0); (#23, 0) ~~> (#6, 0); (∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)); (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0))
26 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD 1` — case-split the sources of KD(format($0, $?42, $?41, exp($g, ~?45), ?46))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 2` — the step that emitted KU(~?44)
  - out of fuel: this path used up its fuel; the search's next move there: `chase KD 1` — case-split the sources of KD(mult(mult(~?8, ~?18), inv(mult(?40, ~?51))))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 6` — the step that emitted KU(mult(mult(~?8, ~?18), inv(mult(~?51, $?56))))
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?8 = ~?51
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 8` — the step that emitted KU(mult(mult(~?8, ~?18), inv(mult(~?51, exp(?56, ?57)))))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 3` — the step that emitted KU(mult(mult(~?8, ~?18), inv(mult(mult(?40, ~?51), ?56))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 2` — the step that emitted KU(mult(mult(?40, ~?51), inv(mult(~?8, ~?18))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 6` — the step that emitted KU(mult(mult(~?8, ~?18), inv(mult(~?51, DH_neutral()))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 8` — the step that emitted KU(mult(mult(~?8, ~?18), inv(mult(~?51, sign(?56, ?57)))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 7` — the step that emitted KU(mult(mult(~?8, ~?18), inv(mult(~?51, pk(?56)))))
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `origin KU 8` — the step that emitted KU(mult(mult(~?8, ~?18), inv(mult(~?51, verify(?56, ?57)))))
  … and 14 more
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : ModuloTheory.Holds Dh.registry bobKeySecrecyFormula := by
  certify

/-- **`bob_key_secrecy`**, modulo all of the model's equations, from `alice_key_secrecy`: its guard
meets Bob's key only modulo the theory. -/
theorem bob_key_secrecy : ModuloTheory.Holds Dh.registry bobKeySecrecyFormula := by
  certify with [aliceKeySecrecy]

end TwoEntries

/-! ## Matcher tests -/

/-- **`key_secrecy`**, modulo all of the model's equations, by plan search over the graph
sources. -/
theorem key_secrecy : ModuloTheory.Holds Dh.registry keySecrecyFormula := by
  certify

/-- `key_secrecy`, ready to be seeded. -/
def keySecrecy : ReusableLemma Dh.registry := ReusableLemma.ofModuloHolds key_secrecy

/--
warning: certify: the lemma `key_secrecy_commuted` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?2` in `∃ ?2 ?3 #0 #1. Secret(?0, ?1, exp(exp($g, ?2), ?3)) @ #0 ∧ K(exp(exp($g, ?3), ?2)) @ #1 ∧ (∀ #2. ¬Corrupt(?0) @ #2 ∨ #2 ≮ #0) ∧ (∀ #2. ¬Corrupt(?1) @ #2 ∨ #2 ≮ #0)`.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
-/
#guard_msgs (warning) in
/-- **`key_secrecy_commuted`**, modulo all of the model's equations, from `key_secrecy`: its guard
matches only modulo the theory. -/
theorem key_secrecy_commuted : ModuloTheory.Holds Dh.registry keySecrecyCommutedFormula := by
  certify with [keySecrecy]

#print axioms alice_key_secrecy
#print axioms bob_key_secrecy
#print axioms key_secrecy
#print axioms key_secrecy_commuted

end Tamalean.Test.Reuse.LemmasDH
