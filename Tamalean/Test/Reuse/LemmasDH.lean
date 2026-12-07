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
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: split exp($g, ~?18) = exp($g, ~?38) on the ways to identify its nonces
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: equations and sorts: the equation sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6) = sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6) does not hold once the leaf's definitions are substituted: sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6) ≠ sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6)
path from the goal (102 steps):
  1. decompose ((∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)) ∧ (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0)))
  2. `origin K` — the step that emitted K(exp($g, mult(~?8, ~?18))) → isend at #1
  3. `origin Commit` — the step that emitted Commit($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?18))))) → Bob_recv at #0
  4. substitute exp(exp($g, ~?18), ~?8) for ?2, which the context defines so
  5. `chase St_Bob_1` — case-split the sources of St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?18)) → Bob_recvAndSend at #8
  6. `chase Setup_Bob` — case-split the sources of Setup_Bob(~?3, $?1, $?0, ~?6, ~?7) → Bob_init at #15
  7. `chase Sk` — case-split the sources of Sk($?1, ~?6) → Register_key at #17
  8. `chase Pubk` — case-split the sources of Pubk($?0, pk(~?7)) → Register_key at #19
  9. `origin KU 2` — the step that emitted KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7)) → case 1 of 3: Register_key at #37
  10. substitute sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7) for ?12, which the context defines so
  11. substitute ~?7 for ?16, which the context defines so
  12. substitute exp($g, ~?18) for ?9, which the context defines so
  13. substitute exp($g, ~?8) for ?19, which the context defines so
  14. substitute $?1 for ?15, which the context defines so
  15. substitute $?0 for ?14, which the context defines so
  16. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  17. #19 = #35: rename #35 to #19, and keep one copy of what becomes one
  18. #20 = #36: rename #36 to #20, and keep one copy of what becomes one
  19. split exp($g, mult(~?8, ~?18)) on the variants of its symbol, where it stands → case 2 of 2
  20. substitute mult(~?8, ~?18) for ?21, which the context defines so
  21. `origin KU 1` — the step that emitted KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6)) → case 2 of 3: Register_key at #53
  22. substitute sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6) for ?24, which the context defines so
  23. substitute ~?6 for ?28, which the context defines so
  24. substitute exp($g, ~?18) for ?31, which the context defines so
  25. substitute $?0 for ?27, which the context defines so
  26. substitute $?1 for ?26, which the context defines so
  27. `collide 17` — the steps that take Fr(~?6) coincide, and so do those that generate it
  28. #37 = #51: rename #51 to #37, and keep one copy of what becomes one
  29. #38 = #52: rename #52 to #38, and keep one copy of what becomes one
  30. KU(exp($g, ~?18)) logged at #14 and #48: one step, #14 = #48 → #14 = #48
  31. #14 = #48: rename #48 to #14, and keep one copy of what becomes one
  32. split exp($g, ~?30) = exp($g, ~?8) on the ways to identify its nonces → ~?8 = ~?8
  33. substitute ~?8 for ?30, which the context defines so
  34. `collide 8` — the steps that take Fr(~?8) coincide, and so do those that generate it
  35. #8 and #42 are one step: its nodes have one rule, and equal parameters
  36. substitute ~?7 for ?29, which the context defines so
  37. substitute ~?6 for ?17, which the context defines so
  38. substitute ~?3 for ?25, which the context defines so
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
  52. `origin KU 4` — the step that emitted KU(exp($g, mult(~?8, ~?18))) → case 1 of 7: coerce at #3
  53. `chase KD 1` — case-split the sources of KD(exp($g, mult(~?8, ~?18))) → irecv at #55
  54. `chase Out 1` — case-split the sources of Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?38)), ~?36)) → case 4 of 5: Alice_recvAndSend at #56
  55. substitute sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?38)), ~?36) for ?32, which the context defines so
  56. the chain (#55, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 1 of 6: kd_extract at #61
  57. the chain (#61, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 4 of 10: kd_ex4 at #62
  58. `chase St_Alice_1 1` — case-split the sources of St_Alice_1(~?33, $?0, $?1, ~?36, ~?6, ~?38) → Alice_send at #63
  59. `chase Setup_Alice 1` — case-split the sources of Setup_Alice(~?33, $?0, $?1, ~?36, ~?6) → Alice_init at #67
  60. `chase Sk 1` — case-split the sources of Sk($?0, ~?36) → Register_key at #69
  61. `chase Pubk 1` — case-split the sources of Pubk($?1, pk(~?6)) → Register_key at #71
  62. `origin KU 1` — the step that emitted KU(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6)) → case 2 of 3: Register_key at #87
  63. substitute sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6) for ?42, which the context defines so
  64. substitute ~?6 for ?46, which the context defines so
  65. substitute exp($g, ~?8) for ?39, which the context defines so
  66. substitute exp($g, ~?38) for ?49, which the context defines so
  67. substitute $?0 for ?45, which the context defines so
  68. substitute $?1 for ?44, which the context defines so
  69. `collide 37` — the steps that take Fr(~?6) coincide, and so do those that generate it
  70. #71 = #85: rename #85 to #71, and keep one copy of what becomes one
  71. #72 = #86: rename #86 to #72, and keep one copy of what becomes one
  72. the chain (#62, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #89
  73. the chain (#89, 0) ~~> (#3, 0) ends there, or takes a deconstruction step → case 1 of 6
  74. split exp($g, mult(~?8, ~?18)) = exp($g, mult(~?8, ~?18)) on the variants of exp($g, mult(~?8, ~?18)) → case 2 of 2
  75. substitute mult(~?8, ~?18) for ?53, which the context defines so
  76. decompose exp($g, mult(~?8, ~?18)) = exp($g, mult(~?8, ~?18)) as the irreducible exp($g, mult(~?8, ~?18)) = exp($g, mult(~?8, ~?18))
  77. substitute mult(~?8, ~?18) for ?21, which the context defines so
  78. substitute mult(~?8, ~?18) for ?53, which the context defines so
  79. solve mult(~?8, ~?18) = mult(~?8, ~?18) for ?51: ?51 = mult(mult(~?8, ~?18), inv(~?8))
  80. substitute mult(mult(~?8, ~?18), inv(~?8)) for ?51, which the context defines so
  81. case split on ~?8 = ~?48 → case 1 of 2: ~?8 = ~?8
  82. substitute ~?8 for ?48, which the context defines so
  83. `collide 8` — the steps that take Fr(~?8) coincide, and so do those that generate it
  84. #8 and #76 are one step: its nodes have one rule, and equal parameters
  85. substitute ~?7 for ?47, which the context defines so
  86. substitute ~?6 for ?37, which the context defines so
  87. substitute $?0 for ?34, which the context defines so
  88. substitute $?1 for ?35, which the context defines so
  89. substitute ~?3 for ?43, which the context defines so
  90. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  91. `collide 3` — the steps that take Fr(~?3) coincide, and so do those that generate it
  92. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  93. the edges #76.1 → #75.0 and #8.1 → #41.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #41 = #75
  94. #41 and #75 are one step: its nodes have one rule, and equal parameters → sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6) = sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6)
  95. the edges #81.0 → #76.2 and #13.0 → #8.2 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #81
  96. #17 = #71: rename #71 to #17, and keep one copy of what becomes one
  97. #18 = #72: rename #72 to #18, and keep one copy of what becomes one
  98. #15 = #83: rename #83 to #15, and keep one copy of what becomes one
  99. #16 = #84: rename #84 to #16, and keep one copy of what becomes one
  100. #19 = #87: rename #87 to #19, and keep one copy of what becomes one
  101. #20 = #88: rename #88 to #20, and keep one copy of what becomes one
  102. #11 = #79: rename #79 to #11, and keep one copy of what becomes one
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #11 = #45 = #79  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #8  [Fr(~?8)]
■ #14 = #48  KU(exp($g, ~?18))
    ⤷ before #13  [KU(exp($g, ~?38)) ?, KU(exp($g, ~?18)) ?]
■ #16 = #50 = #84  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #15  [Fr(~?3)]
■ #18 = #38 = #52 = #72 = #86  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #17  [Fr(~?6)]
■ #20 = #36 = #54 = #88  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #19  [Fr(~?7)]
■ #32  fr
    actions:  FreshBuiltin(~?18)
    ⤷ before #29  [Fr(~?18)]
■ #34  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #33  [Fr(~?13)]
■ #66  fr
    actions:  FreshBuiltin(~?38)
    ⤷ before #63  [Fr(~?38)]
■ #68  fr
    actions:  FreshBuiltin(~?33)
    ⤷ before #67  [Fr(~?33)]
■ #70  fr
    actions:  FreshBuiltin(~?36)
    ⤷ before #69  [Fr(~?36)]
■ #82  KU(exp($g, ~?38))
    ⤷ before #13  [KU(exp($g, ~?38)) ?, KU(exp($g, ~?18)) ?]
■ #92  KU(~?18)
    ⤷ before #89  [KD(exp($g, ~?8)) ?, KU(~?18)]
■ #13 = #47 = #81  isend
    consumes: KU(exp($g, ~?38)), KU(exp($g, ~?18))
    actions:  K(exp($g, ~?38)), K(exp($g, ~?18))
    ⤷ before #8  [In(exp($g, ~?38)), In(exp($g, ~?18))]
■ #17 = #37 = #51 = #71 = #85  Register_key
    consumes: Fr(~?6)
    ⤷ before #67  [Sk($?0, ~?36) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #33  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #19 = #35 = #53 = #87  Register_key
    consumes: Fr(~?7)
    ⤷ before #33  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #69  Register_key
    consumes: Fr(~?36)
    ⤷ before #67  [Sk($?0, ~?36) ?, Pubk($?1, pk(~?6)) ?]
■ #15 = #49 = #83  Bob_init
    consumes: Fr(~?3), Sk($?1, ~?6), Pubk($?0, pk(~?7))
    ⤷ before #8  [Setup_Bob(~?3, $?1, $?0, ~?6, ~?7)]
■ #33  Alice_init
    consumes: Fr(~?13), Sk($?0, ~?7), Pubk($?1, pk(~?6))
    ⤷ before #29  [Setup_Alice(~?13, $?0, $?1, ~?7, ~?6)]
■ #67  Alice_init
    consumes: Fr(~?33), Sk($?0, ~?36), Pubk($?1, pk(~?6))
    ⤷ before #63  [Setup_Alice(~?33, $?0, $?1, ~?36, ~?6)]
■ #8 = #42 = #76  Bob_recvAndSend
    consumes: Setup_Bob(~?3, $?1, $?0, ~?6, ~?7), Fr(~?8), In(exp($g, ~?38)), In(exp($g, ~?18))
    actions:  OUT_BOB(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8))), Running($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?38))))), OUT_BOB(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8))), Running($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?18)))))
    ⤷ before #41  [Out(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6)), Out(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
    ⤷ before #0  [St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?18))]
■ #29  Alice_send
    consumes: Setup_Alice(~?13, $?0, $?1, ~?7, ~?6), Fr(~?18)
    ⤷ before #24  [St_Alice_1(~?13, $?0, $?1, ~?7, ~?6, ~?18)]
■ #63  Alice_send
    consumes: Setup_Alice(~?33, $?0, $?1, ~?36, ~?6), Fr(~?38)
    ⤷ before #56  [St_Alice_1(~?33, $?0, $?1, ~?36, ~?6, ~?38)]
■ #41 = #75  irecv
    consumes: Out(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6)), Out(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #60  [KD(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6))]
    ⤷ before #28  [KD(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #28  coerce
    consumes: KD(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #27  [KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #60  coerce
    consumes: KD(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6))
    actions:  KU(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6))
    ⤷ before #59  [KU(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6))]
■ #27  isend
    consumes: KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  K(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #24  [In(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #59  isend
    consumes: KU(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6))
    actions:  K(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6))
    ⤷ before #56  [In(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6))]
■ #24  Alice_recvAndSend
    consumes: St_Alice_1(~?13, $?0, $?1, ~?7, ~?6, ~?18), In(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  IN_ALICE(exp($g, ~?8), format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8))), Secret($?0, $?1, exp($g, mult(~?8, ~?18))), Running($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?18))))), Commit($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?18)))))
    ⤷ before #23  [Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #56  Alice_recvAndSend
    consumes: St_Alice_1(~?33, $?0, $?1, ~?36, ~?6, ~?38), In(sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6))
    actions:  IN_ALICE(exp($g, ~?8), format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8))), Secret($?0, $?1, exp($g, mult(~?8, ~?38))), Running($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?38))))), Commit($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?38)))))
    ⤷ before #55  [Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?38)), ~?36))]
■ #23  irecv
    consumes: Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    ⤷ before #7  [KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #55  irecv
    consumes: Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?38)), ~?36))
    ⤷ before #61  [KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?38)), ~?36))]
    ⤷ before #3  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #7  coerce
    consumes: KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    actions:  KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    ⤷ before #6  [KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #61  kd_extract
    consumes: KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?38)), ~?36))
    ⤷ before #62  [KD(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?38)))]
    ⤷ before #3  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #6  isend
    consumes: KU(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    actions:  K(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    ⤷ before #0  [In(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #62  kd_ex4
    consumes: KD(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?38)))
    ⤷ before #89  [KD(exp($g, ~?8)) ?]
    ⤷ before #3  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #0  Bob_recv
    consumes: St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?18)), In(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    actions:  Commit($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?18))))), Secret($?0, $?1, exp($g, mult(~?8, ~?18)))
■ #89  d_exp_0
    consumes: KD(exp($g, ~?8)), KU(~?18)
    ⤷ before #3  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #3  coerce
    consumes: KD(exp($g, mult(~?8, ~?18)))
    actions:  KU(exp($g, mult(~?8, ~?18)))
    ⤷ before #1  [KU(exp($g, mult(~?8, ~?18)))]
■ #1  isend
    consumes: KU(exp($g, mult(~?8, ~?18)))
    actions:  K(exp($g, mult(~?8, ~?18)))
constraints: sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6) = sign(format($0, $?1, $?0, exp($g, ~?38), exp($g, ~?8)), ~?6); exp($g, ~?18) = exp($g, ~?38); irreducible exp($g, mult(~?8, ~?18)); (#89, 0) ~~> (#3, 0); (#75, 0) ~~> (#60, 0); (#62, 0) ~~> (#3, 0); (#61, 0) ~~> (#3, 0); (#55, 0) ~~> (#3, 0); (#41, 0) ~~> (#28, 0); (#23, 0) ~~> (#7, 0); (∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)); (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0))
3 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?18 = ~?48
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#90, 0) ~~> (#75, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#92, 0) ~~> (#75, 0) ends there, or takes a deconstruction step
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
