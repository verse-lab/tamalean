import Tamalean.Test.Spthy.DHExponent
import Tamalean.Examples.Minimal.Pattern
import Tamalean.Engine.Tactics.LeafAutomation
import Tamalean.Engine.Search.SolvedCheck

/-!
# The normal-form condition, the variants of a symbol, and decomposition

Checker-level examples for `Tamalean/Engine/Proof/Constraints/Irreducible.lean`, on the registry
of `spthy/dh_exponent.spthy` (Tamarin's Diffie–Hellman theory under implicit pairing):

1. what `Constraint.irreducible p` means, decided on valuations (`Constraint.holdsB`): the
   instance of `p` under the normal forms of the values is a normal form;
2. the split on the variants of a symbol (`Reduction.variants`), at Diffie–Hellman's table for
   `exp` (`Tamalean.Theories.DHGroup.expVariants`): its five cases, the cases the sorts and the
   heads leave out, and what it rejects;
3. decomposition under irreducibility (`Reduction.irreducibleEq`): what it adds, through the
   context's definitions and the open comparison too, and what it rejects;
4. a plan of the two with an explicit leaf for every case (`checkLeafPlan`);
5. the leaves of the search's irreducibility test (`irreducibleClash`), closed in Lean's
   context by `grind_leaf`: an irreducible exponentiation against a term with another head, and
   one whose arguments are those of a variant that rewrites it, with the Diffie–Hellman group's
   lemma set (`Tamalean/Theories/DHGroup/Leaves.lean`);
6. the solved check's condition on an irreducible pattern;
7. a table of variants of a symbol other than `exp`, on a carrier of its own: `fst`, whose
   argument is a pair or whose application is irreducible;
8. an equation the variants show to have no solution, a tower over `'g'` that a chain's
   destructor step reads as a pair, which the search closes (`Search.closingSplit?`), and one
   that has a solution, which it leaves.

`Tamalean/Test/Spthy/DHExponent.lean` has the two lemmas `certify` proves with these.
-/

namespace Tamalean.Test.Checker.Irreducible

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Test.Spthy.DHExponent

/-- A term pattern of the model. -/
abbrev Pat := protocolSig.GTermPattern

def mv (k : Nat) : Pat := .metaVar ⟨k⟩
def g : Pat := .concrete (.const "g")
def expP (b e : Pat) : Pat := .func .exp [b, e]
def multP (a b : Pat) : Pat := .func .mult [a, b]
def oneP : Pat := .func .one []
def neutralP : Pat := .func .DH_neutral []
def pairP (a b : Pat) : Pat := .func .pair [a, b]

/-- `?k` is a fresh name. -/
def isFresh (k : Nat) : Constraint protocolSig := .termCondition (.isFresh (mv k))

/-- `a = b`. -/
abbrev eq (a b : Pat) : Constraint protocolSig := Constraint.eqTerm a b

/-! ## 1. The normal-form condition -/

section Meaning

/-- `?0 ↦ ~0`, `?1 ↦ ~1`, `?2 ↦ exp(~0, one)`, which is not a normal form: its normal form is
`~0`. -/
def tv : protocolSig.TermValuation := fun m =>
  match m.val with
  | 0 => .fresh 0
  | 1 => .fresh 1
  | 2 => .func .exp [.fresh 0, .func .one []]
  | _ => .const "c"

def iv : TimeValuation := fun _ => 0

/-- No step of the empty trace has a premise, so no premise has a provider; the condition reads
no provider. -/
def π : Nat → Nat → Option (Nat × Nat) := fun _ _ => none

/-- An exponentiation of two names is a normal form. -/
example : (Constraint.irreducible (expP (mv 0) (mv 1))).holdsB registry [] tv iv π = true := by
  decide

/-- With the exponent `one` it is not: `exp(b, one) = b`. -/
example : (Constraint.irreducible (expP (mv 0) oneP)).holdsB registry [] tv iv π = false := by
  decide

/-- Nor over `DH-neutral`, nor over an exponentiation (the tower law). -/
example : (Constraint.irreducible (expP neutralP (mv 1))).holdsB registry [] tv iv π = false := by
  decide

example :
    (Constraint.irreducible (expP (expP (mv 0) (mv 1)) (mv 1))).holdsB registry [] tv iv π
      = false := by decide

/-- **The values are normalized first**: `?2`'s value is no normal form, and the condition reads
its normal form `~0`, as every constraint reads a valuation. -/
example : (Constraint.irreducible (expP (mv 2) (mv 1))).holdsB registry [] tv iv π = true := by
  decide

/-- A product of two names in one order only: normal forms are sorted, so the condition is about
the pattern as it is written.  The split names such an argument by a metavariable (§2). -/
example :
    ((Constraint.irreducible (multP (mv 0) (mv 1))).holdsB registry [] tv iv π,
     (Constraint.irreducible (multP (mv 1) (mv 0))).holdsB registry [] tv iv π)
      = (true, false) := by decide

end Meaning

/-! ## 2. The variants of an exponentiation

The carrier's table for `exp` has five cases, each over metavariables of its own; a split
instantiates them above the context's (`?3` on here), except one that is an argument pattern by
itself, which stands for the argument. -/

section Variants

/-- `exp(?0, ?1) = ?2`, with nothing known of the three. -/
def openCtx : Ctx protocolSig := [eq (expP (mv 0) (mv 1)) (mv 2)]

/-- **The five cases**, with the new metavariables `?3`, `?4`, `?6`: the exponent is `one`; the
base is `DH-neutral`; the base is the irreducible `exp(?3, ?4)` and the tower collapses to `?3`,
or is the irreducible `exp(?3, ?6)` with `?6 = ?4·?1`; or `exp(?0, ?1)` is irreducible. -/
example :
    checkReduction registry [] openCtx (.variants (expP (mv 0) (mv 1)) (mv 2)) = some
      [ [eq (mv 1) oneP, eq (mv 0) (mv 2)] ++ openCtx,
        [eq (mv 0) neutralP, eq neutralP (mv 2)] ++ openCtx,
        [eq (mv 0) (expP (mv 3) (mv 4)), eq (multP (mv 4) (mv 1)) oneP,
          .irreducible (expP (mv 3) (mv 4)), eq (mv 3) (mv 2)] ++ openCtx,
        [eq (mv 0) (expP (mv 3) (mv 4)), eq (mv 6) (multP (mv 4) (mv 1)),
          .irreducible (expP (mv 3) (mv 4)), .irreducible (expP (mv 3) (mv 6)),
          eq (expP (mv 3) (mv 6)) (mv 2)] ++ openCtx,
        [.irreducible (expP (mv 0) (mv 1))] ++ openCtx ] := by decide

/-- The equation may be recorded the other way round. -/
example :
    (checkReduction registry [] [eq (mv 2) (expP (mv 0) (mv 1))]
      (.variants (expP (mv 0) (mv 1)) (mv 2))).map (·.length) = some 5 := by decide

/-- **The sorts leave cases out.**  A fresh exponent is not `one`: four cases.  (The case's
argument pattern `one` has a head, which a fresh name never has: `variantPruned`.) -/
example :
    (checkReduction registry [] (isFresh 1 :: openCtx)
      (.variants (expP (mv 0) (mv 1)) (mv 2))).map (·.length) = some 4 := by decide

/-- A public name as the base is neither `DH-neutral` nor an exponentiation: two cases, the
exponent `one` and irreducible. -/
example :
    checkReduction registry [] [eq (expP g (mv 1)) (mv 2)] (.variants (expP g (mv 1)) (mv 2))
      = some
        [ [eq (mv 1) oneP, eq g (mv 2)] ++ [eq (expP g (mv 1)) (mv 2)],
          [.irreducible (expP g (mv 1))] ++ [eq (expP g (mv 1)) (mv 2)] ] := by decide

/-- An exponentiation of two atoms is irreducible: one case. -/
example :
    checkReduction registry [] [isFresh 1, eq (expP g (mv 1)) (mv 2)]
      (.variants (expP g (mv 1)) (mv 2))
      = some [[.irreducible (expP g (mv 1)), isFresh 1, eq (expP g (mv 1)) (mv 2)]] := by decide

/-- **An argument that need not evaluate to a normal form is named**: the product `?1·?2` as
the exponent becomes `?5` in the last case, with its equation. -/
example :
    ((checkReduction registry [] [eq (expP g (multP (mv 1) (mv 2))) (mv 3)]
      (.variants (expP g (multP (mv 1) (mv 2))) (mv 3))).map (·.getLast?))
      = some (some [eq (multP (mv 1) (mv 2)) (mv 5), .irreducible (expP g (mv 5)),
          eq (expP g (mv 5)) (mv 3), eq (expP g (multP (mv 1) (mv 2))) (mv 3)]) := by decide

/-- **The side is read after the context's definitions**: `?0 = ?2` with `?0` defined as
`exp('g', ?1)`. -/
example :
    (checkReduction registry [] [eq (mv 0) (mv 2), eq (mv 0) (expP g (mv 1))]
      (.variants (mv 0) (mv 2))).map (·.length) = some 2 := by decide

/-- Rejected: the equation is not the context's. -/
example :
    checkReduction registry [] openCtx (.variants (expP (mv 0) (mv 1)) (mv 3)) = none := by
  decide

/-- Rejected: the side is no exponentiation. -/
example :
    checkReduction registry [] [eq (pairP (mv 0) (mv 1)) (mv 2)]
      (.variants (pairP (mv 0) (mv 1)) (mv 2)) = none := by decide

/-- Rejected under a carrier with no table of variants (MinimalPSK's). -/
example :
    checkReduction Tamalean.Examples.Minimal.MinimalPSK.registry []
      [Constraint.eqTerm (Tamalean.Examples.Minimal.Pattern.mv 0)
        (Tamalean.Examples.Minimal.Pattern.mv 1)]
      (.variants (Tamalean.Examples.Minimal.Pattern.mv 0)
        (Tamalean.Examples.Minimal.Pattern.mv 1)) = none := by decide

end Variants

/-! ## 3. Decomposition under irreducibility -/

section Decomposition

/-- `'g'^?0 = 'g'^?1`, both irreducible. -/
def twoExp : Ctx protocolSig :=
  [.irreducible (expP g (mv 0)), .irreducible (expP g (mv 1)), eq (expP g (mv 0)) (expP g (mv 1))]

/-- **The arguments are equal.**  (The checker's own decomposition refuses the equation:
normalization is not argument-wise at `exp`.) -/
example :
    checkReduction registry [] twoExp
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
      = some [[eq g g, eq (mv 0) (mv 1)] ++ twoExp] := by decide

example :
    checkReduction registry [] twoExp (.decomposeTermEq (expP g (mv 0)) (expP g (mv 1))) = none := by
  decide

/-- **Through the definitions and the tower law**: the side `exp(?2, ?1)`, with `?2` defined as
`exp(?3, ?4)`, denotes the irreducible `exp(?3, ?5)`, with `?5` defined as `?4·?1`: the fourth
case of the variants, read back. -/
def towerCtx : Ctx protocolSig :=
  [.irreducible (expP (mv 3) (mv 5)), .irreducible (expP g (mv 6)),
    eq (mv 5) (multP (mv 4) (mv 1)), eq (mv 2) (expP (mv 3) (mv 4)),
    eq (expP (mv 2) (mv 1)) (expP g (mv 6))]

example :
    checkReduction registry [] towerCtx
      (.irreducibleEq (expP (mv 2) (mv 1)) (expP g (mv 6)) (expP (mv 3) (mv 5)) (expP g (mv 6)))
      = some [[eq (mv 3) g, eq (mv 5) (mv 6)] ++ towerCtx] := by decide

/-- At any symbol: two irreducible pairs. -/
example :
    (checkReduction registry []
      [.irreducible (pairP (mv 0) (mv 1)), .irreducible (pairP (mv 2) (mv 3)),
        eq (pairP (mv 0) (mv 1)) (pairP (mv 2) (mv 3))]
      (.irreducibleEq (pairP (mv 0) (mv 1)) (pairP (mv 2) (mv 3)) (pairP (mv 0) (mv 1))
        (pairP (mv 2) (mv 3)))).map (·.map (·.take 2))
      = some [[eq (mv 0) (mv 2), eq (mv 1) (mv 3)]] := by decide

/-- Rejected: one side is not said to be irreducible.  (`'g'^?0 = 'g'^?1` has the solution
`?0 = ?1` only, but `exp(?2, ?0) = 'g'^?1` has others.) -/
example :
    checkReduction registry []
      [.irreducible (expP g (mv 1)), eq (expP (mv 2) (mv 0)) (expP g (mv 1))]
      (.irreducibleEq (expP (mv 2) (mv 0)) (expP g (mv 1)) (expP (mv 2) (mv 0)) (expP g (mv 1)))
      = none := by decide

/-- Rejected: the irreducible pattern is not what the side denotes. -/
example :
    checkReduction registry [] (.irreducible (expP g (mv 7)) :: twoExp)
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 7)) (expP g (mv 1)))
      = none := by decide

/-- Rejected: applications of two symbols. -/
example :
    checkReduction registry []
      [.irreducible (expP g (mv 0)), .irreducible (pairP (mv 1) (mv 2)),
        eq (expP g (mv 0)) (pairP (mv 1) (mv 2))]
      (.irreducibleEq (expP g (mv 0)) (pairP (mv 1) (mv 2)) (expP g (mv 0)) (pairP (mv 1) (mv 2)))
      = none := by decide

/-- Rejected: the equation is not the context's. -/
example :
    checkReduction registry [] [.irreducible (expP g (mv 0)), .irreducible (expP g (mv 1))]
      (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
      = none := by decide

end Decomposition

/-! ## 4. A plan with an explicit leaf for every case -/

section Plans

/-- `'g'^~0 = 'g'^?1`: the equation a producer of `!Pk(owner, 'g'^e)` leaves. -/
def keyCtx : Ctx protocolSig := [isFresh 0, eq (expP g (mv 0)) (expP g (mv 1))]

/-- The variants of both sides, then the decomposition: three leaves, which the checker returns
as obligations.  The first has `?1 = one` and `'g' = 'g'^~0`; the last has `~0 = ?1`. -/
def keyPlan : LeafPlan protocolSig :=
  .reduce (.variants (expP g (mv 0)) (expP g (mv 1)))
    [.reduce (.variants (expP g (mv 1)) (expP g (mv 0)))
      [.leaf .lean,
       .reduce (.irreducibleEq (expP g (mv 0)) (expP g (mv 1)) (expP g (mv 0)) (expP g (mv 1)))
        [.leaf .lean]]]

example : (checkLeafPlan registry [] {} keyCtx keyPlan).map (·.length) = some 2 := by decide

/-- The last obligation is the context with what the three steps added, the definition
`~0 = ?1` in front. -/
example :
    (checkLeafPlan registry [] {} keyCtx keyPlan).bind (·.getLast?) = some
      ([eq g g, eq (mv 0) (mv 1), .irreducible (expP g (mv 1)), .irreducible (expP g (mv 0))]
        ++ keyCtx) := by decide

/-- A plan with a case missing is rejected: the variants of `'g'^?1` have two. -/
example :
    checkLeafPlan registry [] {} keyCtx
      (.reduce (.variants (expP g (mv 0)) (expP g (mv 1)))
        [.reduce (.variants (expP g (mv 1)) (expP g (mv 0))) [.leaf .lean]]) = none := by
  decide

end Plans

/-! ## 5. Leaves closed in Lean's context

The search judges these leaves closed by its irreducibility test (`irreducibleClash`), which the
kernel does not run, and `certify` closes them in Lean's context: `grind_leaf` states an
irreducible pattern as the hypothesis that its instance is its own normal form, and `grind`
refutes the leaf by the distinctness of constructor applications or by the Diffie–Hellman
group's lemmas on an irreducible exponentiation. -/

section Leaves

/-- An irreducible exponentiation is no public name. -/
def vsName : Ctx protocolSig := [.irreducible (expP (mv 0) (mv 1)), eq (expP (mv 0) (mv 1)) g]

example : irreducibleClash registry vsName = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsName → False := by
  grind_leaf

/-- Nor a fresh name. -/
def vsFresh : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), eq (expP (mv 0) (mv 1)) (mv 2), isFresh 2]

example : irreducibleClash registry vsFresh = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsFresh → False := by
  grind_leaf

/-- Nor a pair. -/
def vsPair : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), eq (expP (mv 0) (mv 1)) (pairP (mv 2) (mv 3))]

example : irreducibleClash registry vsPair = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsPair → False := by
  grind_leaf

/-- Nor `DH-neutral`. -/
def vsNeutral : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), eq neutralP (expP (mv 0) (mv 1))]

example : irreducibleClash registry vsNeutral = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt vsNeutral → False := by
  grind_leaf

/-- Its exponent is not `one`. -/
def expOne : Ctx protocolSig := [.irreducible (expP (mv 0) (mv 1)), eq (mv 1) oneP]

example : irreducibleClash registry expOne = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt expOne → False := by
  grind_leaf

/-- Its base is not `DH-neutral`. -/
def baseNeutral : Ctx protocolSig := [.irreducible (expP (mv 0) (mv 1)), eq (mv 0) neutralP]

example : irreducibleClash registry baseNeutral = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt baseNeutral → False := by
  grind_leaf

/-- Its base is no irreducible exponentiation: its arguments are those of the third and the
fourth variant, which rewrite it. -/
def baseExp : Ctx protocolSig :=
  [.irreducible (expP (mv 0) (mv 1)), .irreducible (expP g (mv 2)), eq (mv 0) (expP g (mv 2))]

example : irreducibleClash registry baseExp = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt baseExp → False := by
  grind_leaf

/-- **A context the test leaves open**: two irreducible exponentiations may be equal. -/
example :
    irreducibleClash registry
      [.irreducible (expP (mv 0) (mv 1)), .irreducible (expP (mv 2) (mv 3)),
        eq (expP (mv 0) (mv 1)) (expP (mv 2) (mv 3))] = false := by decide

/-- A context without an irreducible pattern is none of its business. -/
example : irreducibleClash registry openCtx = false := by decide

end Leaves

/-! ## 6. The solved check

A leaf with an irreducible pattern is solved only if the pattern's instance is a normal form
under the values the leaf's definitions give its variables, normalized, with a name for each
variable they leave open: the trace the construction builds gives such names
(`SolvedForm.firstFailure`, the condition on equations and sorts). -/

section Solved

open Tamalean.Core.Refutation.SolvedForm

-- an exponentiation of two open variables is a normal form over names
#guard (firstFailure registry {} [] [.irreducible (expP (mv 0) (mv 1))] {}).isNone

-- with its exponent defined as `one` it is not
#guard firstFailure registry {} [] [.irreducible (expP (mv 0) (mv 1)), eq (mv 1) oneP] {}
  matches some (.reducible _)

-- an exponent defined as a product has the product's normal form as its value, whatever the
-- order the definition writes it in
#guard (firstFailure registry {} []
  [.irreducible (expP (mv 0) (mv 1)), eq (mv 1) (multP (mv 3) (mv 2))] {}).isNone

end Solved

/-! ## 7. A table of another symbol

Nothing in the split is about exponentiation: a carrier may record a table for any symbol whose
law it proves.  Here the carrier of `dh_exponent.spthy` is given a table for the destructor
`fst` of implicit pairing, proved from its destructor layer, and the split and the search's test
read it as they read `exp`'s.  (The frontend records no such table: the model's own deconstruction
steps solve its destructor equations.) -/

section OtherSymbol

/-- `fst(x)`. -/
def fstP (x : Pat) : Pat := .func .fst [x]

/-- `fst`'s variants: its argument is a pair, and the application is the pair's first
component; or the application is irreducible. -/
def fstVariants : SymbolVariants protocolSig.toGTermSignature where
  sym := .fst
  arity := 1
  cases :=
    [ { args := [pairP (mv 0) (mv 1)], result := mv 0 },
      { args := [mv 0], normal := [fstP (mv 0)], result := fstP (mv 0) } ]

/-- **The law of `fst`'s table**, for the carrier of `dh_exponent.spthy`: the destructor layer's
rule `fst(<x, y>) = x` applies to the argument, or does not and leaves the application as it is
(`destrTop_of_match`, `destrTop_of_nomatch`). -/
theorem fstVariants_cover : fstVariants.Cover registry.theory.normTerm := by
  intro args hl hargs
  match args, hl with
  | [x], _ =>
  have hx := hargs x (by simp)
  have hr : destructors.ruleFor .fst = some fstAxiom.rule := rfl
  have hn : registry.theory.normTerm =
      Normalization.norm (destrTop (Tamalean.Theories.DHGroup.rtheory theorySymbols) destructors) :=
    rfl
  have happ : registry.theory.normTerm (.func .fst [x]) =
      destrTop (Tamalean.Theories.DHGroup.rtheory theorySymbols) destructors .fst [x] := by
    rw [hn, Normalization.norm_func]
    rw [hn] at hx
    simp [hx]
  cases hm : dmatchList fstAxiom.rule.args [x] [] with
  | some σ =>
      -- the argument is a pair of normal forms
      have hs := dmatchList_sound hm σ (DBind.Extends.refl σ)
      simp only [show fstAxiom.rule.args = [pairP (mv 0) (mv 1)] from rfl, List.map_cons,
        List.map_nil, List.cons.injEq, and_true] at hs
      have hpair : registry.theory.normTerm (pairP (mv 0) (mv 1) |>.eval σ.toVal) =
          (pairP (mv 0) (mv 1)).eval σ.toVal := hs ▸ hx
      have hcomp : ∀ m, m = (⟨0⟩ : TermMetaId) ∨ m = ⟨1⟩ →
          registry.theory.normTerm (σ.toVal m) = σ.toVal m := by
        rw [pairP, GTermPattern.eval_func, registry.theory.argwise_sound _ (by decide)] at hpair
        simp only [mv, List.map_cons, List.map_nil, GTermPattern.eval_metaVar, GTerm.func.injEq,
          List.cons.injEq, true_and, and_true] at hpair
        rintro m (rfl | rfl)
        · exact hpair.1
        · exact hpair.2
      refine ⟨_, List.mem_cons_self .., σ.toVal, fun m hm' => hcomp m (by
        simpa [Variant.metas, Variant.patterns, pairP, mv, or_comm] using hm'), ?_⟩
      refine ⟨by simp [hs, hx], by simp, by simp, ?_⟩
      show registry.theory.normTerm (.func .fst [x]) = registry.theory.normTerm (σ.toVal ⟨0⟩)
      rw [happ, destrTop_of_match _ destructors hr hm, hcomp _ (.inl rfl)]
      rfl
  | none =>
      -- the application is irreducible
      have hirr : registry.theory.normTerm (.func .fst [x]) = .func .fst [x] := by
        rw [happ, destrTop_of_nomatch _ destructors hr hm]
        exact Tamalean.Theories.DHGroup.top_id theorySymbols Fun.fst [x] (by simp)
          (by simp [theorySymbols])
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun _ => x,
        fun _ _ => hx, ?_⟩
      refine ⟨by simp [mv, hx], by simp, ?_, rfl⟩
      simp only [List.mem_singleton, forall_eq, fstP, mv, GTermPattern.eval_func, List.map_cons,
        List.map_nil, GTermPattern.eval_metaVar]
      exact hirr

/-- The carrier of `dh_exponent.spthy`, with `fst`'s table of variants as well. -/
def fstTheory : GTheory protocolSig :=
  { registry.theory with
    variants := fstVariants :: registry.theory.variants
    variants_sound := fun V h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact fstVariants_cover
      · exact registry.theory.variants_sound V h }

/-- The model's registry over that carrier. -/
def fstRegistry : GRuleRegistry protocolSig := { registry with theory := fstTheory }

/-- `fst(?0) = ?1`. -/
def fstCtx : Ctx protocolSig := [eq (fstP (mv 0)) (mv 1)]

/-- **Two cases**: the argument is the pair `<?2, ?3>` and `?2 = ?1`, or `fst(?0)` is
irreducible. -/
example : checkReduction fstRegistry [] fstCtx (.variants (fstP (mv 0)) (mv 1)) = some
    [ [eq (mv 0) (pairP (mv 2) (mv 3)), eq (mv 2) (mv 1)] ++ fstCtx,
      [.irreducible (fstP (mv 0))] ++ fstCtx ] := by decide

/-- A fresh name is no pair: one case. -/
example :
    (checkReduction fstRegistry [] (isFresh 0 :: fstCtx) (.variants (fstP (mv 0)) (mv 1))).map
      (·.length) = some 1 := by decide

/-- Rejected under the model's own carrier, which has no table for `fst`. -/
example : checkReduction registry [] fstCtx (.variants (fstP (mv 0)) (mv 1)) = none := by decide

/-- The search's test: `fst` of a pair is not irreducible, by the table's first variant; without
the table the test does not know it. -/
example :
    irreducibleClash fstRegistry
      [.irreducible (fstP (mv 0)), eq (mv 0) (pairP (mv 1) (mv 2))] = true := by decide

example :
    irreducibleClash registry
      [.irreducible (fstP (mv 0)), eq (mv 0) (pairP (mv 1) (mv 2))] = false := by decide

end OtherSymbol

/-! ## 8. An equation the variants show to have no solution

A destructor step of a chain reads the term it is given as its rule's premise: `kd_fst` reads
`('g'^~2)^?5`, the conclusion of `d_exp_0` on a received `'g'^~2`, as `pair(?6, ?7)`, and leaves
the equation of the two with a chain that waits at `?6`.  No instance satisfies it, and the
search closes the context by the split on the variants of the tower and the moves on equations
below it (`Search.closingSplit?`), a plan the checker accepts.  The same over a message variable,
`?1^~2` read as a pair, has a solution, and the search leaves it as it is. -/

section Closing

open Tamalean.Core.Refutation.Search

/-- `('g'^~2)^?5` read as a pair. -/
def towerAsPair : Ctx protocolSig :=
  [eq (pairP (mv 6) (mv 7)) (expP (expP g (mv 2)) (mv 5)), isFresh 2]

/-- A tower one exponentiation higher, as after a protocol's `Out(('g'^~1)^~2)`. -/
def highTowerAsPair : Ctx protocolSig :=
  [eq (pairP (mv 6) (mv 7)) (expP (expP (expP g (mv 1)) (mv 2)) (mv 5)), isFresh 1, isFresh 2]

/-- `?1^~2` read as a pair. -/
def variableAsPair : Ctx protocolSig :=
  [eq (pairP (mv 6) (mv 7)) (expP (mv 1) (mv 2)), isFresh 2]

/-- The plan that closes `ctx` so, with its size and whether the checker accepts it. -/
def closing (ctx : Ctx protocolSig) : Option (Nat × Bool) :=
  (closingSplit? registry [] closingSplitDepth none [] (Supply.ofCtx ctx) ctx).map fun p =>
    (planSize p, planChecks registry [] (Supply.ofCtx ctx) ctx p)

-- No closer closes the contexts as they stand, and each has the one split to try.
#guard [towerAsPair, highTowerAsPair, variableAsPair].all fun c =>
  !leafCloses registry c && (closingSplitMoves registry c).length == 1

-- The two towers are closed, by plans of 8 and of 20 nodes that the checker accepts; the
-- exponentiation over a message variable is not.
#guard closing towerAsPair == some (8, true)
#guard closing highTowerAsPair == some (20, true)
#guard closing variableAsPair == none

/-- `?1 ↦ pair(c, c)^inv(~0)`, `?2 ↦ ~0`, `?6, ?7 ↦ c`: a solution of `?1^~2 = pair(?6, ?7)`. -/
def solution : protocolSig.TermValuation := fun m =>
  match m.val with
  | 1 => .func .exp [.func .pair [.const "c", .const "c"], .func .inv [.fresh 0]]
  | 2 => .fresh 0
  | _ => .const "c"

example : variableAsPair.all (·.holdsB registry [] solution iv π) = true := by decide

end Closing

/-! ## The axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.checkVariantsReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkVariantsReduction_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkIrreducibleEqReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkIrreducibleEqReduction_sound

/--
info: 'Tamalean.Theories.DHGroup.top_expVariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.DHGroup.top_expVariants

/--
info: 'Tamalean.Test.Checker.Irreducible.fstVariants_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fstVariants_cover

end Tamalean.Test.Checker.Irreducible
