module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Solving an equation in a group for a metavariable

`Reduction.solveFor l r x t` (`Tamalean/Engine/Proof/Checker/SolveFor.lean`): where the context
has the equation `l = r`, `?x` does not occur in `t`, and `?x · t⁻¹` and `l · r⁻¹` are equal modulo
the theory in a group the carrier records, the context with the equation replaced by the
definition `?x = t`.  On `Keys` below, a model over Tamarin's Diffie–Hellman theory, whose carrier
records the group of exponents:

1. **the carrier's record**: the group of exponents, through the destructor layer of implicit
   pairing; none under a carrier without one;
2. **the reduction**, by the kernel: a coefficient `1` and a coefficient `-1` (the equation named
   the other way round), an inverse, the constraints that stay; and what it rejects: a wrong
   solution, the wrong orientation, the occurs check, no such equation, a coefficient `2`, an
   occurrence inside an exponentiation, a carrier without groups.  A sorted metavariable may be
   solved for: the sort condition stays, about it;
3. **the search**: the solution it reads off the normalizer, for a coefficient `1` and `-1`; no
   move for a definition, for an equation whose only metavariables of coefficient `±1` are
   sorted, or for a coefficient `2`; the move is taken first where nothing else is, alone, and
   costs no fuel;
4. **in a proof**: a refutation the kernel checks, by a plan with the solution; and leaves without
   a solution, closed by the checker's closers (`rclose`): a fresh name equal to a product of two
   names (the group conflict), or to the inverse of one (`atomDistinctClash`), and `~x·~y = ~x·~z`
   for distinct `~y`, `~z` (the atom conflict);
5. **a metavariable that leaves the context stays taken**: the case of a solution drops the
   equation, and with it a metavariable that occurs nowhere else; the plan checker carries the
   supply of new names down the plan, so a reduction after it takes its new metavariable above
   that one, and the plan is in the extending form;
6. the axioms of the soundness theorems and of the group's law.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.SolveFor

open Tamalean.Engine.Frontend

tamarin_theory Keys

builtins: diffie-hellman

rule Init:
  [ Fr(~x), In(Y) ] --[ IKey(Y^~x) ]-> [ Out('g'^~x) ]

end

tamarin_theory Plain

rule Recv:
  [ In(x) ] --[ Got(x) ]-> [ ]

end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Keys

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def g : Pat := .const "g"
private def expP (b e : Pat) : Pat := .func Fun.exp [b, e]
private def multP (a b : Pat) : Pat := .func Fun.mult [a, b]
private def invP (a : Pat) : Pat := .func Fun.inv [a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def ikey (t : Pat) : GActionPattern S := .ProtoAction .IKey [t]

/-! ## 1. The carrier's record -/

/-- The carrier records the group of exponents, `mult` with `inv` and `one`, through the
destructor layer of implicit pairing. -/
example : registry.theory.groups.map (fun G => (G.op, G.inv, G.unit)) =
    [(Fun.mult, some Fun.inv, Fun.one)] := by decide +kernel

/-- A carrier without an equational theory records none. -/
example : Plain.registry.theory.groups.length = 0 := by decide +kernel

/-! ## 2. The reduction -/

section Reduction

/-- `?0·~1 = ?3·~2`, with an action and sort conditions next to it: the exponents of two keys. -/
private def keys : Ctx S :=
  [.observed (.K (expP g (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2),
    eq (multP (mv 0) (mv 1)) (multP (mv 3) (mv 2))]

/-- **Coefficient `1`**: `?0 = ?3·~2·~1⁻¹`, in front, in normal form; the equation is gone, the
rest stays. -/
example : checkReduction registry keys
    (.solveFor (multP (mv 0) (mv 1)) (multP (mv 3) (mv 2)) ⟨0⟩
      (multP (mv 3) (multP (mv 2) (invP (mv 1))))) = some
      [[eq (mv 0) (multP (multP (mv 2) (mv 3)) (invP (mv 1))),
        .observed (.K (expP g (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2)]] := by
  decide +kernel

/-- **Coefficient `-1`**: `?3` has coefficient `-1` in `?0·~1·(?3·~2)⁻¹`, and is solved from the
equation named the other way round, `?3·~2 = ?0·~1`. -/
example : checkReduction registry keys
    (.solveFor (multP (mv 3) (mv 2)) (multP (mv 0) (mv 1)) ⟨3⟩
      (multP (mv 0) (multP (mv 1) (invP (mv 2))))) = some
      [[eq (mv 3) (multP (multP (mv 0) (mv 1)) (invP (mv 2))),
        .observed (.K (expP g (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2)]] := by
  decide +kernel

/-- …and named as the context has it, the same solution is rejected: its coefficient there is
`-1`. -/
example : checkReduction registry keys
    (.solveFor (multP (mv 0) (mv 1)) (multP (mv 3) (mv 2)) ⟨3⟩
      (multP (mv 0) (multP (mv 1) (invP (mv 2))))) = none := by decide +kernel

/-- **An inverse**: `?0⁻¹·~1 = ~2` gives `?0 = ~1·~2⁻¹`. -/
example : checkReduction registry [eq (multP (invP (mv 0)) (mv 1)) (mv 2)]
    (.solveFor (mv 2) (multP (invP (mv 0)) (mv 1)) ⟨0⟩ (multP (mv 1) (invP (mv 2)))) = some
      [[eq (mv 0) (multP (mv 1) (invP (mv 2)))]] := by decide +kernel

/-- **Rejected: a wrong solution.** -/
example : checkReduction registry keys
    (.solveFor (multP (mv 0) (mv 1)) (multP (mv 3) (mv 2)) ⟨0⟩ (multP (mv 3) (mv 2))) = none := by
  decide +kernel

/-- **Rejected: the occurs check.**  `?0·?0⁻¹·?3·~2·~1⁻¹` is `?0`'s solution modulo the theory, but
it mentions `?0`. -/
example : checkReduction registry keys
    (.solveFor (multP (mv 0) (mv 1)) (multP (mv 3) (mv 2)) ⟨0⟩
      (multP (multP (mv 0) (invP (mv 0))) (multP (mv 3) (multP (mv 2) (invP (mv 1)))))) =
    none := by decide +kernel

/-- **Rejected: no such equation.** -/
example : checkReduction registry keys
    (.solveFor (multP (mv 0) (mv 2)) (multP (mv 3) (mv 1)) ⟨0⟩
      (multP (mv 3) (multP (mv 1) (invP (mv 2))))) = none := by decide +kernel

/-- **Rejected: a coefficient `2`.**  `?0·?0 = ~1` has no solution without `?0`: neither `~1`
nor anything else passes the comparison. -/
example : checkReduction registry [eq (multP (mv 0) (mv 0)) (mv 1)]
    (.solveFor (multP (mv 0) (mv 0)) (mv 1) ⟨0⟩ (mv 1)) = none := by decide +kernel

/-- **Rejected: an occurrence inside an exponentiation.**  `?0·'g'^?0 = ~1`: the solution
`~1·('g'^?0)⁻¹` mentions `?0`. -/
example : checkReduction registry [eq (multP (mv 0) (expP g (mv 0))) (mv 1)]
    (.solveFor (multP (mv 0) (expP g (mv 0))) (mv 1) ⟨0⟩
      (multP (mv 1) (invP (expP g (mv 0))))) = none := by decide +kernel

/-- **Rejected: a carrier without groups.**  `Plain`'s free theory records none. -/
example : checkReduction Plain.registry
    [Constraint.eqTerm (.func Plain.Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (.metaVar ⟨2⟩)]
    (.solveFor (.func Plain.Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (.metaVar ⟨2⟩) ⟨0⟩ (.metaVar ⟨2⟩)) =
      none := by decide +kernel

/-- **A sorted metavariable may be solved for**: the checker needs nothing of it.  The sort
condition stays, about `~1`, which the definition makes a product (the search does not take this
step, §3). -/
example : checkReduction registry keys
    (.solveFor (multP (mv 0) (mv 1)) (multP (mv 3) (mv 2)) ⟨1⟩
      (multP (mv 3) (multP (mv 2) (invP (mv 0))))) = some
      [[eq (mv 1) (multP (multP (mv 2) (mv 3)) (invP (mv 0))),
        .observed (.K (expP g (mv 0))) ⟨0⟩, isFresh (mv 1), isFresh (mv 2)]] := by
  decide +kernel

end Reduction

/-! ## 3. The search -/

section Search

/-- The move, if it is a solution, with its cases. -/
private def asSolution :
    Reduction S × List (Supply × Ctx S) → Option (Pat × Pat × Nat × Pat × List (Ctx S))
  | (.solveFor l r x t, cases) => some (l, r, x.val, t, caseCtxs cases)
  | _ => none

-- the newest unsorted metavariable is `?3`, with coefficient `-1`: its solution, read off the
-- normalizer, is `?0·~1·~2⁻¹` modulo the theory, from the equation named the other way round; the
-- move has its one case
#guard match (Search.groupSolveMove? registry keys).bind asSolution with
  | some (l, r, 3, t, [_]) =>
      l == multP (mv 3) (mv 2) && r == multP (mv 0) (mv 1) && !t.metas.contains ⟨3⟩
        && openEq registry.theory t (multP (mv 0) (multP (mv 1) (invP (mv 2))))
  | _ => false

-- with `?3` sorted, `?0` is solved for, with coefficient `1`, from the equation as the context
-- names it
#guard match (Search.groupSolveMove? registry (isFresh (mv 3) :: keys)).bind asSolution with
  | some (l, r, 0, t, [_]) =>
      l == multP (mv 0) (mv 1) && r == multP (mv 3) (mv 2)
        && openEq registry.theory t (multP (mv 3) (multP (mv 2) (invP (mv 1))))
  | _ => false

-- no move for a definition, which the substitution takes
#guard (Search.groupSolveMove? registry [eq (mv 0) (multP (mv 1) (mv 2))]).isNone
-- but a sorted metavariable's equation with a product, which the substitution leaves, is solved
-- for another: `~0 = ?1·~2` for `?1`
#guard match (Search.groupSolveMove? registry
    [isFresh (mv 0), isFresh (mv 2), eq (mv 0) (multP (mv 1) (mv 2))]).bind asSolution with
  | some (_, _, 1, t, [_]) => openEq registry.theory t (multP (mv 0) (invP (mv 2)))
  | _ => false
-- no move for an equation whose only metavariables of coefficient `±1` are sorted
#guard (Search.groupSolveMove? registry
  [isFresh (mv 1), isFresh (mv 2), isFresh (mv 3), eq (mv 3) (multP (mv 1) (mv 2))]).isNone
-- nor for one identified with a sorted metavariable by a definition
#guard (Search.groupSolveMove? registry
  [isFresh (mv 4), eq (mv 0) (mv 4), eq (multP (mv 0) (mv 1)) (mv 2), isFresh (mv 1),
    isFresh (mv 2)]).isNone
-- nor for a coefficient `2`
#guard (Search.groupSolveMove? registry [eq (multP (mv 0) (mv 0)) (mv 1)]).isNone
-- nor under a carrier without groups
#guard (Search.groupSolveMove? Plain.registry
  [Constraint.eqTerm (.func Plain.Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (.metaVar ⟨2⟩)]).isNone

-- where nothing else is accepted (no fact to chase), it is the move, and alone; it costs no fuel
#guard ((Search.acceptedMoves registry {} keys.tail {}).map asSolution).map (·.isSome) == [true]
#guard (({} : Search.Memo S).freeStep keys
  (.solveFor (multP (mv 0) (mv 1)) (multP (mv 3) (mv 2)) ⟨0⟩ (mv 3)))

end Search

/-! ## 4. In a proof -/

section Proofs

/-- `?0·~1 = ?3·~1` next to `?0 ≠ ?3`: the two exponents are one. -/
private def cancelled : Ctx S :=
  [.formula (.atom false (.mEq (mv 0) (mv 3))), isFresh (mv 1),
    eq (multP (mv 0) (mv 1)) (multP (mv 3) (mv 1))]

/-- The plan: the solution `?0 = ?3`, then a leaf in Lean's context. -/
private def cancelledPlan : LeafPlan S :=
  .reduce (.solveFor (multP (mv 0) (mv 1)) (multP (mv 3) (mv 1)) ⟨0⟩ (mv 3)) [.leaf .lean]

/-- **No valid trace realizes the context**: the checker's verdict on the plan, and the leaf
closed by the syntactic closer (`rclose`). -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt) :
    ¬ CtxRealized registry dt cancelled :=
  checkTree_sound registry RedundancyCriteria.none [] (extendsOn_nil registry fun _ => True) hv
    trivial trivial (.ofPlan cancelledPlan) cancelledPlan _ cancelled
    [[eq (mv 0) (mv 3), .formula (.atom false (.mEq (mv 0) (mv 3))), isFresh (mv 1)]]
    ⟨Supply.ofCtx_bounds _, by decide +kernel⟩ (by
      intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      rclose)

/-- **A fresh name is no product of two names**, by the coefficients of the two. -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt
      [isFresh (mv 0), isFresh (mv 1), isFresh (mv 2), eq (mv 0) (multP (mv 1) (mv 2))] →
      False := by
  rclose

/-- **…nor the inverse of one.** -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt [isFresh (mv 0), isFresh (mv 1), eq (mv 0) (invP (mv 1))] → False := by
  rclose

/-- **`~x·~y = ~x·~z` for distinct `~y` and `~z`**, by the coefficients of `~y`. -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt
      [isFresh (mv 0), isFresh (mv 1), isFresh (mv 2), .formula (.atom false (.mEq (mv 1) (mv 2))),
        eq (multP (mv 0) (mv 1)) (multP (mv 0) (mv 2))] → False := by
  rclose

end Proofs

/-! ## 5. A metavariable that leaves the context stays taken -/

section Supply

/-- `∃ x. x = ?0`, with its bound variable named `?2`. -/
private def someEq : NNFFormula S := .exM .msg ⟨2⟩ (.atom true (.mEq (mv 2) (mv 0)))

/-- `?0·?9 = ?1·?9` next to the existential: `?9` occurs in the equation only. -/
private def dropping : Ctx S :=
  [.formula someEq, eq (multP (mv 0) (mv 9)) (multP (mv 1) (mv 9))]

/-- The solution `?0 = ?1`. -/
private def solve : Reduction S :=
  .solveFor (multP (mv 0) (mv 9)) (multP (mv 1) (mv 9)) ⟨0⟩ (mv 1)

/-- Its case: the equation is gone, and `?9` with it. -/
private def solved : Ctx S := [eq (mv 0) (mv 1), .formula someEq]

/-- The supply a plan on the context starts from, its ceilings: the metavariables up to `?9`. -/
example : Supply.ofCtx dropping = ⟨10, 0⟩ := by decide +kernel

/-- **The case keeps the supply.**  Its own ceilings are lower: a scan of it would give `?3` for
the next metavariable. -/
example : checkReductionFrom registry (Supply.ofCtx dropping) dropping solve =
    some [(⟨10, 0⟩, solved)] := by decide +kernel

example : Supply.ofCtx solved = ⟨3, 0⟩ := by decide +kernel

/-- The plan: the solution, then the existential opened, then a leaf in Lean's context. -/
private def droppingPlan : LeafPlan S :=
  .reduce solve [.reduce (.openExistsMsg someEq) [.leaf .lean]]

/-- Its leaf: the existential is opened at `?10`, the supply's next, above `?9`. -/
private def droppingLeaf : Ctx S :=
  .formula (.atom true (.mEq (mv 10) (mv 0))) :: .solved someEq :: solved

/-- **Down a plan, a metavariable that left the context is not taken again.** -/
example : checkLeafPlan registry (RedundancyCriteria.none (registry := registry)).checkerData
    dropping droppingPlan = some [droppingLeaf] := by decide +kernel

/-- On the case by itself, as a step tactic checks a reduction, the supply is the case's
ceilings, and the existential is opened at `?3`. -/
example : checkReduction registry solved (.openExistsMsg someEq) =
    some [.formula (.atom true (.mEq (mv 3) (mv 0))) :: .solved someEq :: solved] := by
  decide +kernel

-- the search goes to the case with the case's supply, and takes its next move from it, as the
-- plan checker will: the existential opened at `?10`
#guard (Search.acceptedMoves registry {} solved {} ⟨10, 0⟩).head?.map (·.2) ==
  some [(⟨11, 0⟩, droppingLeaf)]

/-- **The plan is in the extending form**, with the solution in it: valuations under which the
context holds extend to valuations under which the leaf holds, and the two agree on every
metavariable below the context's ceiling, on `?9` too, which the leaf does not mention. -/
example (dt : GDetailedTrace S) (hv : registry.ValidTrace dt)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {tv : S.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ dropping, x.holds registry dt tv iv π) :
    ∃ tv' iv', (∀ m : TermMetaId, m.val < 10 → tv' m = tv m) ∧
      ∀ x ∈ droppingLeaf, x.holds registry dt tv' iv' π := by
  obtain ⟨leaf, hleaf, tv', iv', htv, -, h⟩ :=
    checkTreeFrom_extends registry RedundancyCriteria.none [] (extendsOn_nil registry fun _ => True)
      hv trivial trivial hπ (.ofPlan droppingPlan) droppingPlan _ dropping [droppingLeaf]
      (by decide +kernel) (Supply.ofCtx_bounds _) henv
  rw [List.mem_singleton] at hleaf
  subst hleaf
  have hceil : (Supply.ofCtx dropping).term = 10 := by decide +kernel
  exact ⟨tv', iv', fun m hm => htv m (hceil ▸ hm), h⟩

end Supply

/-! ## 6. Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Checker.solveFor_extends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms solveFor_extends

/--
info: 'Tamalean.Metatheory.Refutation.Checker.checkTreeFrom_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkTreeFrom_extends

/--
info: 'Tamalean.Metatheory.Refutation.Checker.checkSolveForReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkSolveForReduction_sound

/--
info: 'Tamalean.Metatheory.Refutation.Checker.checkSolveForReduction_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkSolveForReduction_iff

/--
info: 'Tamalean.Metatheory.Theories.SymbolNormalizer.group_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.SymbolNormalizer.group_law

end Tamalean.Test.Checker.SolveFor
