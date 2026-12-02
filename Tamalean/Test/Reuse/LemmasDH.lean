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
analysis (`keyGraphSource`), as the model had them before its whole table was refined: the entries
of a signature and of a fresh name of the table refined by `types`
(`DH.baseRegistry_refinedTable`).  With every entry of that table the search below, which is to
fail, reaches the heartbeat limit before its fuel runs out. -/
def noPossibility : List (GraphSource DH.protocolSig) :=
  SourceEntry.graphSources
    [DH.baseRegistry_refinedTable.entry1, DH.baseRegistry_refinedTable.entry5]

-- They are the entries of `KU(sign(?0, ?1))` and of a fresh name.
#guard [DH.baseRegistry_refinedTable.entry1, DH.baseRegistry_refinedTable.entry5].map
  (fun e => Refutation.Search.goalText DH.baseRegistry e.goal) == ["KU(sign(?0, ?1))", "KU(~?0)"]

/-- Their certificate, the table's. -/
instance : CertifiedGraphSourcesOn DH.baseRegistry
    (HasRedundancyCriteria.criteria (registry := DH.baseRegistry)).NonRedundant noPossibility :=
  ⟨SourceEntry.graphSourcesExtendOn DH.baseRegistry _ fun e he =>
    DH.baseRegistry_refinedTable.checked e (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [DH.baseRegistry_refinedTable])⟩

/-- `certify` reads these in place of the model's. -/
local instance (priority := high) : DefaultGraphSourcesUnderCriteria DH.baseRegistry :=
  ⟨noPossibility⟩

-- Without the possibility analysis and without `alice_key_secrecy`, `certify` fails on Bob's
-- key with these two entries: it runs out of fuel solving where the attacker learns it, at a case
-- split on two nonces of the key's exponent, which the product split reads only once they are
-- told apart.  With every entry of the refined table it proves Bob's key directly, at fuel 28
-- (the report of the product split).
/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `origin KU 1` — the step that emitted KU(~?8)
  raise it (`certify 52`) or continue by hand
  the leaf is not solved: attacker facts: nothing explains KU(~?8), needed at #65: no step of the leaf concludes it, and no source case solved it
path from the goal (84 steps):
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
  12. substitute exp($g, ~?18) for ?9, which the context defines so → exp($g, ~?18) = exp($g, ~?18)
  13. substitute exp($g, ~?8) for ?19, which the context defines so → exp($g, ~?8) = exp($g, ~?8)
  14. substitute $?1 for ?15, which the context defines so → $?1 = $?1
  15. substitute $?0 for ?14, which the context defines so → $?0 = $?0
  16. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  17. split exp($g, mult(~?8, ~?18)) on the variants of its symbol, where it stands → case 2 of 2
  18. substitute mult(~?8, ~?18) for ?21, which the context defines so
  19. `origin KU 1` — the step that emitted KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6)) → case 2 of 3: Register_key at #53
  20. substitute sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6) for ?24, which the context defines so
  21. substitute ~?6 for ?28, which the context defines so
  22. substitute exp($g, ~?18) for ?31, which the context defines so → exp($g, ~?18) = exp($g, ~?18)
  23. substitute $?0 for ?27, which the context defines so → $?0 = $?0
  24. substitute $?1 for ?26, which the context defines so → $?1 = $?1
  25. `collide 17` — the steps that take Fr(~?6) coincide, and so do those that generate it
  26. KU(exp($g, ~?18)) logged at #14 and #48: one step, #14 = #48 → #14 = #48
  27. split exp($g, ~?30) = exp($g, ~?8) on the ways to identify its nonces → ~?8 = ~?8
  28. substitute ~?8 for ?30, which the context defines so
  29. `collide 8` — the steps that take Fr(~?8) coincide, and so do those that generate it
  30. #8 and #42 are one step: its nodes have one rule, and equal parameters
  31. substitute ~?7 for ?29, which the context defines so
  32. substitute ~?6 for ?17, which the context defines so
  33. substitute ~?3 for ?25, which the context defines so
  34. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  35. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  36. `collide 3` — the steps that take Fr(~?3) coincide, and so do those that generate it
  37. the edges #47.0 → #42.2 and #13.0 → #8.2 are one edge: one provider for a premise, one consumer for a linear conclusion → #13 = #47
  38. `origin KU 1` — the step that emitted KU(exp($g, ~?18)) → case 1 of 6: coerce at #48
  39. `chase KD 1` — case-split the sources of KD(exp($g, ~?18)) → irecv at #55
  40. `chase Out 1` — case-split the sources of Out(exp($g, ~?18)) → case 3 of 5: Alice_send at #56
  41. substitute exp($g, ~?18) for ?32, which the context defines so
  42. the chain (#55, 0) ~~> (#48, 0) ends there, or takes a deconstruction step → case 1 of 6
  43. split exp($g, ~?38) = exp($g, ~?18) on the ways to identify its nonces → ~?18 = ~?18
  44. substitute ~?18 for ?38, which the context defines so
  45. `collide 18` — the steps that take Fr(~?18) coincide, and so do those that generate it
  46. #29 and #56 are one step: its nodes have one rule, and equal parameters
  47. substitute ~?6 for ?37, which the context defines so
  48. substitute ~?7 for ?36, which the context defines so
  49. substitute $?1 for ?35, which the context defines so
  50. substitute $?0 for ?34, which the context defines so
  51. substitute ~?13 for ?33, which the context defines so
  52. KD(exp($g, ~?18)) known at #55 comes before KU(exp($g, ~?18)) at #14 → #55 < #14
  53. `origin KU 5` — the step that emitted KU(exp($g, mult(~?8, ~?18))) → case 1 of 6: coerce at #7
  54. `chase KD 1` — case-split the sources of KD(exp($g, mult(~?8, ~?18))) → irecv at #60
  55. `chase Out 1` — case-split the sources of Out(exp($g, ~?18)) → case 3 of 5: Alice_send at #61
  56. substitute exp($g, ~?18) for ?39, which the context defines so
  57. the chain (#60, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 2 of 6: d_exp_0 at #65
  58. the chain (#65, 0) ~~> (#7, 0) ends there, or takes a deconstruction step → case 1 of 6
  59. split exp($g, mult(~?18, ~?8)) = exp($g, mult(~?8, ~?18)) on the variants of exp($g, mult(~?18, ~?8)) → case 2 of 2
  60. substitute mult(~?18, ~?8) for ?49, which the context defines so
  61. `chase Setup_Alice 1` — case-split the sources of Setup_Alice(~?13, $?0, $?1, ~?7, ~?6) → Alice_init at #69
  62. `chase Sk 1` — case-split the sources of Sk($?0, ~?7) → Register_key at #71
  63. `chase Pubk 1` — case-split the sources of Pubk($?1, pk(~?6)) → Register_key at #73
  64. decompose exp($g, mult(~?18, ~?8)) = exp($g, mult(~?8, ~?18)) as the irreducible exp($g, mult(~?8, ~?18)) = exp($g, mult(~?8, ~?18))
  65. substitute mult(~?8, ~?18) for ?21, which the context defines so
  66. substitute mult(~?18, ~?8) for ?49, which the context defines so
  67. solve mult(~?18, ~?8) = mult(~?8, ~?18) for ?47: ?47 = mult(mult(~?8, ~?18), inv(~?18))
  68. substitute mult(mult(~?8, ~?18), inv(~?18)) for ?47, which the context defines so
  69. case split on ~?8 = ~?45 → case 2 of 2: ~?8 ≠ ~?18
  70. case split on ~?18 = ~?45 → case 1 of 2: ~?18 = ~?18
  71. substitute ~?18 for ?45, which the context defines so
  72. `collide 18` — the steps that take Fr(~?18) coincide, and so do those that generate it
  73. #56 and #61 are one step: its nodes have one rule, and equal parameters
  74. substitute ~?6 for ?44, which the context defines so
  75. substitute ~?7 for ?43, which the context defines so
  76. substitute $?1 for ?42, which the context defines so
  77. substitute $?0 for ?41, which the context defines so
  78. substitute ~?13 for ?40, which the context defines so
  79. `collide 6` — the steps that take Fr(~?6) coincide, and so do those that generate it
  80. `collide 7` — the steps that take Fr(~?7) coincide, and so do those that generate it
  81. `collide 13` — the steps that take Fr(~?13) coincide, and so do those that generate it
  82. the edges #61.1 → #60.0 and #56.1 → #55.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #55 = #60
  83. KD(exp($g, ~?18)) known at #60 comes before KU(exp($g, ~?18)) at #48 → #60 < #48
  84. KD(exp($g, ~?18)) known at #60 comes before KU(exp($g, ~?18)) at #14 → #60 < #14
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #11 = #45  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #8  [Fr(~?8)]
■ #16 = #50  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #15  [Fr(~?3)]
■ #18 = #38 = #52 = #74  fr
    actions:  FreshBuiltin(~?6)
    ⤷ before #17  [Fr(~?6)]
■ #20 = #36 = #54 = #72  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #19  [Fr(~?7)]
■ #32 = #59 = #64  fr
    actions:  FreshBuiltin(~?18)
    ⤷ before #29  [Fr(~?18)]
■ #34 = #70  fr
    actions:  FreshBuiltin(~?13)
    ⤷ before #33  [Fr(~?13)]
■ #68  KU(~?8)
    ⤷ before #65  [KD(exp($g, ~?18)) ?, KU(~?8)]
■ #17 = #37 = #51 = #73  Register_key
    consumes: Fr(~?6)
    ⤷ before #33  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #19 = #35 = #53 = #71  Register_key
    consumes: Fr(~?7)
    ⤷ before #33  [Sk($?0, ~?7) ?, Pubk($?1, pk(~?6)) ?]
    ⤷ before #15  [Sk($?1, ~?6) ?, Pubk($?0, pk(~?7)) ?]
■ #15 = #49  Bob_init
    consumes: Fr(~?3), Sk($?1, ~?6), Pubk($?0, pk(~?7))
    ⤷ before #8  [Setup_Bob(~?3, $?1, $?0, ~?6, ~?7)]
■ #33 = #69  Alice_init
    consumes: Fr(~?13), Sk($?0, ~?7), Pubk($?1, pk(~?6))
    ⤷ before #29  [Setup_Alice(~?13, $?0, $?1, ~?7, ~?6)]
■ #29 = #56 = #61  Alice_send
    consumes: Setup_Alice(~?13, $?0, $?1, ~?7, ~?6), Fr(~?18)
    ⤷ before #55  [Out(exp($g, ~?18))]
    ⤷ before #24  [St_Alice_1(~?13, $?0, $?1, ~?7, ~?6, ~?18)]
■ #55 = #60  irecv
    consumes: Out(exp($g, ~?18))
    ⤷ before #14  [KD(exp($g, ~?18))]
    ⤷ before #65  [KD(exp($g, ~?18)) ?]
    ⤷ before #7  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #14 = #48  coerce
    consumes: KD(exp($g, ~?18))
    actions:  KU(exp($g, ~?18))
    ⤷ before #13  [KU(exp($g, ~?18))]
■ #65  d_exp_0
    consumes: KD(exp($g, ~?18)), KU(~?8)
    ⤷ before #7  [KD(exp($g, mult(~?8, ~?18))) ?]
■ #7  coerce
    consumes: KD(exp($g, mult(~?8, ~?18)))
    actions:  KU(exp($g, mult(~?8, ~?18)))
    ⤷ before #1  [KU(exp($g, mult(~?8, ~?18)))]
■ #13 = #47  isend
    consumes: KU(exp($g, ~?18))
    actions:  K(exp($g, ~?18))
    ⤷ before #8  [In(exp($g, ~?18))]
■ #1  isend
    consumes: KU(exp($g, mult(~?8, ~?18)))
    actions:  K(exp($g, mult(~?8, ~?18)))
■ #8 = #42  Bob_recvAndSend
    consumes: Setup_Bob(~?3, $?1, $?0, ~?6, ~?7), Fr(~?8), In(exp($g, ~?18))
    actions:  OUT_BOB(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8))), Running($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?18)))))
    ⤷ before #41  [Out(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
    ⤷ before #0  [St_Bob_1(~?3, $?1, $?0, ~?6, ~?7, ~?8, exp($g, ~?18))]
■ #41  irecv
    consumes: Out(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #28  [KD(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #28  coerce
    consumes: KD(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #27  [KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #27  isend
    consumes: KU(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  K(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    ⤷ before #24  [In(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))]
■ #24  Alice_recvAndSend
    consumes: St_Alice_1(~?13, $?0, $?1, ~?7, ~?6, ~?18), In(sign(format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8)), ~?6))
    actions:  IN_ALICE(exp($g, ~?8), format($0, $?1, $?0, exp($g, ~?18), exp($g, ~?8))), Secret($?0, $?1, exp($g, mult(~?8, ~?18))), Running($R, $I, pair($?0, pair($?1, exp($g, mult(~?8, ~?18))))), Commit($I, $R, pair($?0, pair($?1, exp($g, mult(~?8, ~?18)))))
    ⤷ before #23  [Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
■ #23  irecv
    consumes: Out(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))
    ⤷ before #6  [KD(sign(format($1, $?0, $?1, exp($g, ~?8), exp($g, ~?18)), ~?7))]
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
constraints: ~?8 ≠ ~?18; irreducible exp($g, mult(~?8, ~?18)); (#65, 0) ~~> (#7, 0); (#60, 0) ~~> (#7, 0); (#55, 0) ~~> (#48, 0); (#41, 0) ~~> (#28, 0); (#23, 0) ~~> (#6, 0); (∀#2. (¬Corrupt($?0) @ #2 ∨ #2 ≮ #0)); (∀#2. (¬Corrupt($?1) @ #2 ∨ #2 ≮ #0))
12 other open leaves, in the search's order:
  - out of fuel: this path used up its fuel; the search's next move there: split exp($g, ~?55) = exp($g, mult(~?8, ~?18)) on the ways to identify its nonces
  - out of fuel: this path used up its fuel; the search's next move there: the chain (#94, 0) ~~> (#7, 0) ends there, or takes a deconstruction step
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 1` — the step that emitted KU(format($0, $?42, $?41, exp($g, ~?45), ?46))
  - out of fuel: this path used up its fuel; the search's next move there: `origin KU 2` — the step that emitted KU(sign(format($0, $?42, $?41, exp($g, ~?45), ?46), ~?44))
  - out of fuel: this path used up its fuel; the search's next move there: case split on ~?8 = ~?45
  - out of fuel: this path used up its fuel; the search's next move there: `chase St_Alice_1 1` — case-split the sources of St_Alice_1(?45, ?46, ?47, ?48, ?49, ?50)
  - out of fuel: this path used up its fuel; the search's next move there: `chase St_Alice_1 1` — case-split the sources of St_Alice_1(?45, ?46, ?47, ?48, ?49, ?50)
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: `chase St_Alice_1 1` — case-split the sources of St_Alice_1(?45, ?46, ?47, ?48, ?49, ?50)
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#84, 0) ~~> (#75, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#62, 0) ~~> (#48, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: the chain (#55, 0) ~~> (#48, 0) ends there, or takes a deconstruction step
  - not explored further: below an attacker move by the rules or a chain the search had found 8 open leaves, past which it explores a case by the steps that cost no fuel only; the search's next move there: split exp(?32, ?33) = exp($g, ~?18) on the variants of exp(?32, ?33)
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

/--
warning: certify: the lemma `key_secrecy_commuted_base` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?2` in `∃ ?2 ?3 #0 #1. Secret(?0, ?1, exp(exp($g, ?2), ?3)) @ #0 ∧ K(exp(exp($g, ?3), ?2)) @ #1 ∧ (∀ #2. ¬Corrupt(?0) @ #2 ∨ #2 ≮ #0) ∧ (∀ #2. ¬Corrupt(?1) @ #2 ∨ #2 ≮ #0)`.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
-/
#guard_msgs (warning) in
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
