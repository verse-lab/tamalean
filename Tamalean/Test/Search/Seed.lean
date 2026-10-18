import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The seed of a lemma

`certify` and `certify_all_traces` enter a goal by the seed of its lemma, `Seed.seedOf φ`, which
the kernel evaluates, and the theorem that a trace realizes the seed where it violates the lemma
(`Seed.holdsNonRedundant_of_seedOf`, `Seed.holds_of_seedOf`).  The tactic still reflects the goal
into its seed (`reflectSeed`), and keeps the reflected seed where the two differ.  This file
checks

* that the two seeds are one on lemmas of every shape `seedOf` follows: time equations solved by
  substitution, a time point that only a conjunct other than an observation mentions, quantifiers
  inside the consequent, a negated consequent, message equations and an equation whose two sides
  are one, over non-redundant traces and over every trace, and a lemma against the full attacker;
* that the entry of `certify` is the theorem on the seed of the lemma: its proof names
  `Seed.holdsNonRedundant_of_seedOf`;
* that where the two differ, on a lemma that is not closed, the tactic keeps the reflected seed,
  and `tamalean.seedReport` says so.
-/

namespace Tamalean.Test.Search.Seed

open Lean Meta Elab Tactic Tamalean.Core Tamalean.Core.Refutation.Checker

/-- `seed_of_lemma` reports, as an error, whether the seed of the goal's lemma (`Seed.seedOf`, as
the kernel evaluates it) is the seed the tactics reflect from the goal (`reflectSeed`), over
non-redundant traces as `certify` enters it, or over every trace (`seed_of_lemma all`) as
`certify_all_traces` does. -/
elab "seed_of_lemma" all:(&" all")? : tactic => do
  let overEveryTrace := all.isSome
  let gc ← checkerGoal "seed_of_lemma" overEveryTrace (← getMainGoal)
  let ofLemma? ← seedOfStatement? (← gc.getType)
  let (fvars, hAnd, g2) ← enterCheckerStatement gc (nonRedundant := !overEveryTrace)
  let reflected ← g2.withContext do
    let s ← reflectSeed "seed_of_lemma" g2 fvars hAnd #[]
    literalCtx s.sig s.seed
  match ofLemma? with
  | some (_, _, _, _, seed) =>
      if ← isDefEq seed reflected then
        throwError m!"the seed of the lemma is the reflected seed:{indentExpr seed}"
      else throwError "the seed of the lemma differs from the reflected seed"
  | none => throwError "the goal has no seed of a lemma"

tamarin_theory SeedShapes
rule R:
  [ In(z) ] --[ A(z), B(z) ]-> [ ]
end

/-! Time equations solved by substitution, an equation whose two sides are one, which `simp`
turns into `True`, a quantifier in the consequent, and a concrete pair. -/

/--
error: the seed of the lemma is the reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.B [GTermPattern.metaVar { val := 1 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true (FormulaAtom.mEq (GTermPattern.metaVar { val := 0 }) (GTermPattern.metaVar { val := 1 }))),
    Constraint.formula
      (NNFFormula.tt.or
        ((NNFFormula.allT { val := 1 }
              (NNFFormula.atom false
                (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 1 }])
                  { val := 1 }))).or
          (NNFFormula.atom false
            (FormulaAtom.mEq
              (GTermPattern.func SeedShapes.Fun.pair
                [GTermPattern.metaVar { val := 0 }, GTermPattern.concrete (GTerm.const "c")])
              (GTermPattern.metaVar { val := 1 })))))]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant SeedShapes.registry
    (tamarinFormula All a b #i #j. A(a) @ #i & B(b) @ #j & a = b & #j = #i ==>
      not (a = a) & (Ex #k. A(b) @ #k) & ⟨a, "c"⟩ = b) := by
  seed_of_lemma

/-! A chain of time equations keeps the time point of the earliest observation, so that the
observations of `A` and `B` share a slot; the negated consequent is at the slot of `#l`. -/

/--
error: the seed of the lemma is the reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.B [GTermPattern.metaVar { val := 0 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 1 })),
    Constraint.formula (NNFFormula.atom true (FormulaAtom.tLt { val := 0 } { val := 1 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 1 }))]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant SeedShapes.registry
    (tamarinFormula All a #i #j #k #l. A(a) @ #i & #j = #k & B(a) @ #k & #i = #j & A(a) @ #l
      & #i < #l ==> not (A(a) @ #l)) := by
  seed_of_lemma

/-! A negated consequent, over every trace. -/

/--
error: the seed of the lemma is the reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.exT { val := 1 }
        (NNFFormula.atom true
          (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.B [GTermPattern.metaVar { val := 0 }])
            { val := 1 })))]
-/
#guard_msgs in
example : ModuloTheory.Holds SeedShapes.registry
    (tamarinFormula All a #i. A(a) @ #i ==> not (Ex #j. B(a) @ #j)) := by
  seed_of_lemma all

/-! MinimalPSK's nonce secrecy, stated against the full attacker: the seed is the one of the
formula the bridge leaves. -/

/--
error: the seed of the lemma is the reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action
          (GActionPattern.ProtoAction Examples.Minimal.MinimalPSK.Action.Secret
            [GTermPattern.metaVar { val := 0 }, GTermPattern.metaVar { val := 1 }, GTermPattern.metaVar { val := 2 }])
          { val := 0 })),
    Constraint.formula
      ((NNFFormula.exT { val := 1 }
            (NNFFormula.atom true
              (FormulaAtom.action (GActionPattern.K (GTermPattern.metaVar { val := 2 })) { val := 1 }))).and
        (NNFFormula.allM VarSort.msg { val := 3 }
          (NNFFormula.allT { val := 1 }
            ((NNFFormula.atom false
                  (FormulaAtom.action
                    (GActionPattern.ProtoAction Examples.Minimal.MinimalPSK.Action.Reveal
                      [GTermPattern.metaVar { val := 3 }])
                    { val := 1 })).or
              (NNFFormula.atom false
                (FormulaAtom.action
                  (GActionPattern.ProtoAction Examples.Minimal.MinimalPSK.Action.Honest
                    [GTermPattern.metaVar { val := 3 }])
                  { val := 0 }))))))]
-/
#guard_msgs in
example : Tamalean.Examples.Minimal.Properties.nonceSecrecyProperty := by
  seed_of_lemma

/-! ## The entry of `certify` -/

/-- A lemma `certify` proves. -/
theorem noSecondSlot : ModuloTheory.HoldsNonRedundant SeedShapes.registry
    (tamarinFormula All a #i. A(a) @ #i ==> Ex #j. B(a) @ #j) := by
  certify

/-! **The entry is the theorem on the seed of the lemma**: the proof names it. -/

/-- The constants the proof of `n` names, with those of the auxiliary declarations it names, which
the elaborator makes from parts of the proof, under `n`'s name. -/
partial def usedConstants (n : Name) : MetaM (Array Name) := do
  let some c := (← getEnv).find? n | return #[]
  let used := ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  let mut all := used
  for m in used do
    if n.isPrefixOf m && m != n then all := all ++ (← usedConstants m)
  return all

/-- info: true -/
#guard_msgs in
#eval show MetaM Bool from do
  return (← usedConstants ``noSecondSlot).contains
    ``Tamalean.Core.Refutation.Seed.holdsNonRedundant_of_seedOf

/-! ## Where the two seeds differ

A lemma whose antecedent mentions a free message variable is not closed: the reflection reads the
variable's value under the empty valuation, a public name, and the seed of the lemma keeps the
variable.  `certify` keeps the reflected seed, and its own proof of the entry. -/

set_option tamalean.seedReport true in
/--
info: certify: the seed of the lemma differs from the reflected seed, which the tactic keeps.
The seed of the lemma:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 5 }])
          { val := 0 })),
    Constraint.formula NNFFormula.ff]
The reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.concrete (GTerm.const "")])
          { val := 0 })),
    Constraint.formula NNFFormula.ff]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant SeedShapes.registry
    (.allT ⟨0⟩ (.imp (.action (.ProtoAction .A [.metaVar ⟨5⟩]) ⟨0⟩) .tt)) := by
  certify

end Tamalean.Test.Search.Seed
