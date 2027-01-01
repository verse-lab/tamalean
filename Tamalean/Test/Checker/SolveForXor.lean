module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Metatheory.Theories.Multiset
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Metatheory.Theories.Multiset
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Solving an equation in the group of xor for a metavariable

`Reduction.solveFor l r x t` (`Tamalean/Engine/Proof/Checker/SolveFor.lean`) is generic over the
groups a carrier records, and xor's terms are one, which xor's table records: `⊕`, with the unit
`zero`, every element its own inverse.  So `?x · t⁻¹` and `l · r⁻¹` are the sums `?x ⊕ t` and
`l ⊕ r`, and a metavariable among the summands of an equation, an odd number of times and
nowhere else, has one solution: the sum of the others.  `Test/Checker/SolveFor.lean` has the same
under Diffie–Hellman.  On `Pads` below, a model over Tamarin's xor theory:

1. **the carrier's record**: the group of xor, through the destructor layer of implicit pairing,
   and through the layer with the ground equation of a model with `signing`, which has the
   built-in criteria, its source table and xor's lemma set too; a carrier over multiset union,
   which has neither inverses nor a unit, records no group;
2. **the reduction**, by the kernel: a summand, with either orientation of the equation (a sum
   is its own inverse, so the sign of Diffie–Hellman's coefficient is gone), `zero`, a
   cancellation, a metavariable three times, the end of a chain through `d_xor_0` at a hash; and
   what it rejects: a wrong solution, the occurs check, no such equation, a metavariable twice,
   an occurrence inside a hash, a carrier without groups.  A sorted metavariable may be solved
   for: the sort condition stays, about it;
3. **the search**: the solution it reads off the normalizer, in normal form; no move for a
   definition, for an equation whose only summands are sorted (a fresh name equated with the sum
   of two names: the search is stuck there unless the context knows the two distinct), for a
   metavariable twice or inside a hash; a sorted metavariable's equation with a sum solved for
   another; the move is taken first where nothing else is, alone, and costs no fuel;
4. **in a proof**: a refutation the kernel checks, by a plan with the solution; and leaves
   without a solution, closed by the checker's closers (`rclose`): a fresh name equal to the sum
   of two names (the group conflict), or to `zero`, two distinct names that sum to `zero`
   (`atomDistinctClash`), `~x ⊕ ~y = ~x ⊕ ~z` for distinct `~y`, `~z` (the atom conflict), and a
   sum of two names equal to a hash (`sortedClash`); and a fresh name equal to the sum of two
   names over the model with the ground equation (the group conflict);
5. the axioms of the group's law.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.SolveForXor

open Tamalean.Engine.Frontend

tamarin_theory Pads

builtins: xor, hashing

rule Init:
  [ Fr(~x), In(y) ] --[ Masked(y ⊕ ~x) ]-> [ Out(h(~x)) ]

end

tamarin_theory Signed

builtins: xor, signing

rule Sign:
  [ Fr(~k), Fr(~m) ] --[ Signed(~m) ]-> [ Out(sign(~m ⊕ ~k, ~k)) ]

end

tamarin_theory Bags

builtins: multiset

rule Put:
  [ Fr(~x), In(y) ] --[ Put(y + ~x) ]-> [ ]

end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Pads

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def xorP (a b : Pat) : Pat := .func Fun.xor [a, b]
private def zeroP : Pat := .func Fun.zero []
private def hP (a : Pat) : Pat := .func Fun.h [a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def neq (a b : Pat) : Constraint S := .formula (.atom false (.mEq a b))

/-! ## 1. The carrier's record -/

/-- The carrier records the group of xor, `⊕` with `zero` and no inverse symbol, through the
destructor layer of implicit pairing. -/
example : registry.theory.groups.map (fun G => (G.op, G.inv, G.unit)) =
    [(Fun.xor, none, Fun.zero)] := by decide +kernel

/-- …and through the layer of a model with a ground equation. -/
example : Signed.registry.theory.groups.map (fun G => (G.op, G.inv, G.unit)) =
    [(Signed.Fun.xor, none, Signed.Fun.zero)] := by decide +kernel

/-! The model with the ground equation has, over its own carrier, what the model without it has:
the built-in criteria, normal deduction over xor among them, whose carrier laws hold for xor with
any layer of equations (`Xor.deductionCarrier_withDestructors`,
`Xor.constructionLaws_withDestructors`); its source table under them, registered as its graph
sources; and xor's lemma set for Lean's context (`Xor.xorCarrier_withDestructors`). -/

/-- The built-in criteria, with normal deduction over xor. -/
example : HasRedundancyCriteria.criteria (registry := Signed.registry) =
    Builtin.criteria Signed.registry [Signed.registryPairingHead] Signed.registryDeductionOrder
      Signed.registryDeductionFresh := rfl

example : Tamalean.Metatheory.Theories.Xor.DeductionRequirements Signed.registry Signed.Fun.xor Signed.Fun.zero :=
  (Tamalean.Metatheory.Theories.Xor.requirements Signed.registryTheoryCriteriaOk)

/-- Print a table: per entry its goal and one line per case. -/
private meta def printTable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (table : List (SourceEntry Sig)) : IO Unit := do
  for e in table do
    IO.println s!"{Search.goalText registry e.goal}: {Search.plural e.cases.length "case" "cases"}"
    for c in e.cases do IO.println s!"  {(Search.caseView registry c).render}"

-- The source table: a signature is sent by `Sign`, over a sum, or built by the attacker; the
-- entry of `verify` has the case of its construction alone, and its goal says that the
-- application is irreducible, a condition as the checker writes it, so it is in the completeness
-- statements' scope; the model is outside it by its carrier.
/--
info: KU(sign(?0, ?1)): 2 cases
  KU(sign(xor(~?3, ~?4), ~?3)) by coerce | Sign sends Out(sign(xor(~?4, ~?3), ~?3)) | open KU: —
  KU(sign(?0, ?1)) by ku_sign | open KU: — | KU that is no goal: ?1, ?0
KU(verify(?0, ?1, ?2)): 1 case
  KU(verify(?0, ?1, ?2)) by ku_verify | open KU: — | KU that is no goal: ?2, ?1, ?0
KU(pk(?0)): 1 case
  KU(pk(?0)) by ku_pk | open KU: — | KU that is no goal: ?0
KU(~?0): 1 case
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable Signed.registry Signed.registry_sourceTable

#guard Signed.registry_sourceTable.map (·.scopeB Signed.registry.theory) ==
  [true, true, true, true]

/-- The frontend registers it as the model's sources for its criteria, with the table of its
premise goals. -/
example : DefaultGraphSourcesUnderCriteria.sources (registry := Signed.registry) =
    SourceEntry.graphSources Signed.registry_sourceTable ++
      SourceEntry.graphSourcesWithPremises Signed.registry_premiseTable := by
  rw [← SourceEntry.graphSourcesD_map_eq Signed.registry_sourceTable_data_eq,
    ← SourceEntry.graphSourcesD_true_eq Signed.registry_premiseTable_data_eq]
  rfl

/-- A carrier over multiset union records no group: a union has neither inverses nor a unit. -/
example : Bags.registry.theory.groups.length = 0 := by decide +kernel

/-! ## 2. The reduction -/

section Reduction

/-- `?0 ⊕ ~1 = ?3 ⊕ ~2`, with an action and sort conditions next to it. -/
private def sums : Ctx S :=
  [.observed (.K (hP (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2),
    eq (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 2))]

/-- **A summand**: `?0 = ?3 ⊕ ~2 ⊕ ~1`, in front, in normal form; the equation is gone, the rest
stays. -/
example : checkReduction registry sums
    (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 2)) ⟨0⟩
      (xorP (mv 3) (xorP (mv 2) (mv 1)))) = some
      [[eq (mv 0) (xorP (xorP (mv 1) (mv 2)) (mv 3)),
        .observed (.K (hP (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2)]] := by
  decide +kernel

/-- **Either orientation**: a sum is its own inverse, so `l ⊕ r` is `r ⊕ l`, and the equation
named the other way round has the same solution (where the sign of a coefficient makes
Diffie–Hellman's reject it). -/
example : checkReduction registry sums
    (.solveFor (xorP (mv 3) (mv 2)) (xorP (mv 0) (mv 1)) ⟨0⟩
      (xorP (mv 3) (xorP (mv 2) (mv 1)))) = some
      [[eq (mv 0) (xorP (xorP (mv 1) (mv 2)) (mv 3)),
        .observed (.K (hP (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2)]] := by
  decide +kernel

/-- **The other metavariable**, from the same equation: `?3 = ?0 ⊕ ~1 ⊕ ~2`. -/
example : checkReduction registry sums
    (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 2)) ⟨3⟩
      (xorP (mv 0) (xorP (mv 1) (mv 2)))) = some
      [[eq (mv 3) (xorP (xorP (mv 0) (mv 1)) (mv 2)),
        .observed (.K (hP (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2)]] := by
  decide +kernel

/-- **The unit**: `?0 ⊕ ~1 = zero` gives `?0 = ~1`. -/
example : checkReduction registry [eq (xorP (mv 0) (mv 1)) zeroP]
    (.solveFor (xorP (mv 0) (mv 1)) zeroP ⟨0⟩ (mv 1)) = some [[eq (mv 0) (mv 1)]] := by
  decide +kernel

/-- **A cancellation**: `?0 ⊕ ~1 = ~2 ⊕ ~1` gives `?0 = ~2`, the pad `~1` gone. -/
example : checkReduction registry [eq (xorP (mv 0) (mv 1)) (xorP (mv 2) (mv 1))]
    (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 2) (mv 1)) ⟨0⟩ (mv 2)) = some
      [[eq (mv 0) (mv 2)]] := by decide +kernel

/-- …and the solution is compared modulo the theory: `~2 ⊕ ~1 ⊕ ~1` is accepted too, and written
in normal form. -/
example : checkReduction registry [eq (xorP (mv 0) (mv 1)) (xorP (mv 2) (mv 1))]
    (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 2) (mv 1)) ⟨0⟩
      (xorP (xorP (mv 2) (mv 1)) (mv 1))) = some
      [[eq (mv 0) (mv 2)]] := by decide +kernel

/-- **A metavariable three times**: `?0 ⊕ ?0 ⊕ ?0 = ~1` is `?0 = ~1`. -/
example : checkReduction registry [eq (xorP (mv 0) (xorP (mv 0) (mv 0))) (mv 1)]
    (.solveFor (xorP (mv 0) (xorP (mv 0) (mv 0))) (mv 1) ⟨0⟩ (mv 1)) = some
      [[eq (mv 0) (mv 1)]] := by decide +kernel

/-- **Rejected: a wrong solution.** -/
example : checkReduction registry sums
    (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 2)) ⟨0⟩ (xorP (mv 3) (mv 2))) = none := by
  decide +kernel

/-- **Rejected: the occurs check.**  `?0 ⊕ ?0 ⊕ ?3 ⊕ ~2 ⊕ ~1` is `?0`'s solution modulo the
theory, but it mentions `?0`. -/
example : checkReduction registry sums
    (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 2)) ⟨0⟩
      (xorP (xorP (mv 0) (mv 0)) (xorP (mv 3) (xorP (mv 2) (mv 1))))) = none := by
  decide +kernel

/-- **Rejected: no such equation.** -/
example : checkReduction registry sums
    (.solveFor (xorP (mv 0) (mv 2)) (xorP (mv 3) (mv 1)) ⟨0⟩
      (xorP (mv 3) (xorP (mv 1) (mv 2)))) = none := by decide +kernel

/-- **Rejected: a metavariable twice.**  `?0 ⊕ ?0 = ~1` says `zero = ~1`, of which `?0` is free:
neither `~1` nor anything else passes the comparison. -/
example : checkReduction registry [eq (xorP (mv 0) (mv 0)) (mv 1)]
    (.solveFor (xorP (mv 0) (mv 0)) (mv 1) ⟨0⟩ (mv 1)) = none := by decide +kernel

/-- **Rejected: an occurrence inside a hash.**  `?0 ⊕ h(?0) = ~1`: the solution `~1 ⊕ h(?0)`
mentions `?0`. -/
example : checkReduction registry [eq (xorP (mv 0) (hP (mv 0))) (mv 1)]
    (.solveFor (xorP (mv 0) (hP (mv 0))) (mv 1) ⟨0⟩ (xorP (mv 1) (hP (mv 0)))) = none := by
  decide +kernel

/-- **Rejected: a carrier without groups.**  `Bags`' carrier over multiset union records none. -/
example : checkReduction Bags.registry
    [Constraint.eqTerm (.func Bags.Fun.mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (.metaVar ⟨2⟩)]
    (.solveFor (.func Bags.Fun.mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (.metaVar ⟨2⟩) ⟨0⟩ (.metaVar ⟨2⟩)) =
      none := by decide +kernel

/-- **A sorted metavariable may be solved for**: the checker needs nothing of it.  The sort
condition stays, about `~1`, which the definition makes a sum (the search does not take this
step, §3). -/
example : checkReduction registry sums
    (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 2)) ⟨1⟩
      (xorP (mv 3) (xorP (mv 2) (mv 0)))) = some
      [[eq (mv 1) (xorP (xorP (mv 0) (mv 2)) (mv 3)),
        .observed (.K (hP (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2)]] := by
  decide +kernel

/-- `~0 ⊕ ?1 = h(~2)`: the end of a chain from `~0` through `d_xor_0`, at a hash
(`Tamalean/Test/Search/DeadEndsXor.lean`). -/
private def chainEnd : Ctx S :=
  [isFresh (mv 0), isFresh (mv 2), eq (xorP (mv 0) (mv 1)) (hP (mv 2))]

/-- **The end of a chain**: `?1 = ~0 ⊕ h(~2)`, in front; the equation is gone, the rest stays. -/
example : checkReduction registry chainEnd
    (.solveFor (xorP (mv 0) (mv 1)) (hP (mv 2)) ⟨1⟩ (xorP (mv 0) (hP (mv 2)))) = some
      [[eq (mv 1) (xorP (mv 0) (hP (mv 2))), isFresh (mv 0), isFresh (mv 2)]] := by
  decide +kernel

end Reduction

/-! ## 3. The search -/

section Search

/-- The move, if it is a solution, with its cases. -/
private def asSolution :
    Reduction S × List (Supply × Ctx S) → Option (Pat × Pat × Nat × Pat × List (Ctx S))
  | (.solveFor l r x t, cases) => some (l, r, x.val, t, caseCtxs cases)
  | _ => none

-- the newest unsorted metavariable is `?3`: its solution, read off the normalizer, is the sum of
-- the other summands in normal form, from the equation as the context names it; the move has
-- its one case
#guard match (Search.groupSolveMove? registry sums).bind asSolution with
  | some (l, r, 3, t, [_]) =>
      l == xorP (mv 0) (mv 1) && r == xorP (mv 3) (mv 2)
        && t == xorP (xorP (mv 0) (mv 1)) (mv 2)
  | _ => false

-- with `?3` sorted, `?0` is solved for
#guard match (Search.groupSolveMove? registry (isFresh (mv 3) :: sums)).bind asSolution with
  | some (_, _, 0, t, [_]) => t == xorP (xorP (mv 1) (mv 2)) (mv 3)
  | _ => false

-- a cancellation: the solution of `?0 ⊕ ~1 = ~2 ⊕ ~1` is `~2`, as the normalizer has it
#guard match (Search.groupSolveMove? registry
    [isFresh (mv 1), isFresh (mv 2), eq (xorP (mv 0) (mv 1)) (xorP (mv 2) (mv 1))]).bind
      asSolution with
  | some (_, _, 0, t, [_]) => t == mv 2
  | _ => false

-- the end of a chain at a hash: the unsorted `?1` is solved for, the solution read off the
-- normalizer
#guard match (Search.groupSolveMove? registry chainEnd).bind asSolution with
  | some (_, _, 1, t, [_]) => openEq registry.theory t (xorP (mv 0) (hP (mv 2)))
  | _ => false

-- no move for a definition, which the substitution takes
#guard (Search.groupSolveMove? registry [eq (mv 0) (xorP (mv 1) (mv 2))]).isNone
-- but a sorted metavariable's equation with a sum, which the substitution leaves, is solved for
-- another: `~0 = ?1 ⊕ ~2` for `?1`
#guard match (Search.groupSolveMove? registry
    [isFresh (mv 0), isFresh (mv 2), eq (mv 0) (xorP (mv 1) (mv 2))]).bind asSolution with
  | some (_, _, 1, t, [_]) => t == xorP (mv 0) (mv 2)
  | _ => false
-- no move for an equation whose only summands are sorted
#guard (Search.groupSolveMove? registry
  [isFresh (mv 1), isFresh (mv 2), isFresh (mv 3), eq (mv 3) (xorP (mv 1) (mv 2))]).isNone
-- nor for one identified with a sorted metavariable by a definition
#guard (Search.groupSolveMove? registry
  [isFresh (mv 4), eq (mv 0) (mv 4), eq (xorP (mv 0) (mv 1)) (mv 2), isFresh (mv 1),
    isFresh (mv 2)]).isNone
-- nor for a metavariable twice, with a sorted name on the other side
#guard (Search.groupSolveMove? registry [isFresh (mv 1), eq (xorP (mv 0) (mv 0)) (mv 1)]).isNone
-- nor for one that occurs inside a hash too
#guard (Search.groupSolveMove? registry
  [isFresh (mv 1), eq (xorP (mv 0) (hP (mv 0))) (mv 1)]).isNone
-- nor under a carrier without groups
#guard (Search.groupSolveMove? Bags.registry
  [Constraint.eqTerm (.func Bags.Fun.mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (.metaVar ⟨2⟩)]).isNone

-- `~3 = ~1 ⊕ ~2` has no solution.  The equation defines the sorted `~3`, so the search does not
-- solve it, and its only moves split the names of the sum sorted fresh; but the leaf test closes
-- it first, whether or not the context knows `~1` and `~2` distinct: a sum of two names has two
-- summands, modulo 2 none, and a name one (`Checker.groupConflict`; §4 has the leaf closed by
-- it)
#guard (Search.acceptedMoves registry {}
  [isFresh (mv 1), isFresh (mv 2), isFresh (mv 3), eq (mv 3) (xorP (mv 1) (mv 2))] {}).all
  fun m => match m.1 with
    | .splitEq _ _ => true
    | _ => false
#guard Search.leafCloses registry
  [isFresh (mv 1), isFresh (mv 2), isFresh (mv 3), eq (mv 3) (xorP (mv 1) (mv 2))]
#guard Search.leafCloses registry
  [isFresh (mv 1), isFresh (mv 2), isFresh (mv 3), neq (mv 1) (mv 2),
    eq (mv 3) (xorP (mv 1) (mv 2))]

-- where nothing else is accepted (no fact to chase), it is the move, and alone; it costs no fuel
#guard ((Search.acceptedMoves registry {} sums.tail {}).map asSolution).map (·.isSome) == [true]
#guard (({} : Search.Memo S).freeStep sums
  (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 2)) ⟨0⟩ (mv 3)))

end Search

/-! ## 4. In a proof -/

section Proofs

/-- `?0 ⊕ ~1 = ?3 ⊕ ~1` next to `?0 ≠ ?3`: the two summands are one. -/
private def cancelled : Ctx S :=
  [neq (mv 0) (mv 3), isFresh (mv 1), eq (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 1))]

/-- The plan: the solution `?0 = ?3`, then a leaf in Lean's context. -/
private def cancelledPlan : LeafPlan S :=
  .reduce (.solveFor (xorP (mv 0) (mv 1)) (xorP (mv 3) (mv 1)) ⟨0⟩ (mv 3)) [.leaf .lean]

/-- **No valid trace realizes the context**: the checker's verdict on the plan, and the leaf
closed by the syntactic closer (`rclose`). -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt cancelled :=
  checkTree_sound registry RedundancyCriteria.none [] (extendsOn_nil registry fun _ => True) hv
    trivial trivial (.ofPlan cancelledPlan) cancelledPlan _ cancelled
    [[eq (mv 0) (mv 3), neq (mv 0) (mv 3), isFresh (mv 1)]]
    ⟨Supply.ofCtx_bounds _, by decide +kernel⟩ (by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      rclose)

/-- **A fresh name is no sum of two names**, by the multiplicities of the two. -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt
      [isFresh (mv 0), isFresh (mv 1), isFresh (mv 2), eq (mv 0) (xorP (mv 1) (mv 2))] →
      False := by
  rclose

/-- **…nor `zero`.** -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt [isFresh (mv 0), eq (mv 0) zeroP] → False := by
  rclose

/-- **Two distinct names do not sum to `zero`.** -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt
      [isFresh (mv 0), isFresh (mv 1), neq (mv 0) (mv 1), eq (xorP (mv 0) (mv 1)) zeroP] →
      False := by
  rclose

/-- **`~x ⊕ ~y = ~x ⊕ ~z` for distinct `~y` and `~z`**, by the multiplicities of `~y`. -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt
      [isFresh (mv 0), isFresh (mv 1), isFresh (mv 2), neq (mv 1) (mv 2),
        eq (xorP (mv 0) (mv 1)) (xorP (mv 0) (mv 2))] → False := by
  rclose

/-- **A sum of two names is no hash.** -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt
      [isFresh (mv 0), isFresh (mv 1), eq (xorP (mv 0) (mv 1)) (hP (mv 2))] → False := by
  rclose

/-- **A fresh name is no sum of two names** over the model with a ground equation too: its carrier,
the layer of all its equations over xor, records xor's group, which the group conflict reads. -/
example (dt : GDetailedTrace Signed.protocolSig) :
    CtxRealized Signed.registry dt
      [.termCondition (.isFresh (.metaVar ⟨0⟩)), .termCondition (.isFresh (.metaVar ⟨1⟩)),
        .termCondition (.isFresh (.metaVar ⟨2⟩)),
        Constraint.eqTerm (.metaVar ⟨0⟩) (.func Signed.Fun.xor [.metaVar ⟨1⟩, .metaVar ⟨2⟩])] →
      False := by
  rclose

end Proofs

/-! ## 5. Axioms -/

/--
info: 'Tamalean.Metatheory.Theories.SymbolNormalizer.groups_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.SymbolNormalizer.groups_sound

end Tamalean.Test.Checker.SolveForXor
