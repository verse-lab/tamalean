import Tamalean.Core

/-!
# Experiment: the leaf closer, one disjunct at a time

`checkCloserR` is a chain of disjuncts.  This module names each of them (`Disjunct`), so that
a census can say which one closes a leaf, and a checker can run with some of them switched off
(`CloserSet`, `closerM`, `prunerM`), leaving the leaves they would have closed open, as contexts
for Lean's own automation.

Nothing here is used by `certify`.  The definitions are evaluated by the kernel (the masked
checker) and by the interpreter, on top of the engine's compiled code (the census).
-/

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The seven disjuncts of the syntactic closer `checkCloserF`

Copied from its definition, term for term (`synAll_eq` below is `rfl`). -/

/-- Complementary signed atoms. -/
def dCompl (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom false atom) => ctx.contains (.formula (.atom true atom))
    | _ => false

/-- An observed action against a universal negative action. -/
def dUnivNeg (ctx : Ctx Sig) : Bool :=
  ctx.any fun d => isUnivNegShape d && ctx.any fun c => match c with
    | .formula (.atom true (.action A _)) => checkUniversalNegativeAction A d
    | _ => false

/-- Two rules at one slot. -/
def dRuleSame (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .ruleAt rule slot =>
        ctx.any fun d => match d with
          | .ruleAt other otherSlot =>
              decide (otherSlot = slot ∧ other ≠ rule)
          | _ => false
    | _ => false

/-- A fresh-sorted term equated with a function application. -/
def dFreshFun (fs cs : Bool) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .termCondition (.isFresh fresh) =>
        ctx.any (checkFreshFunctionEqualityF fs cs fresh)
    | _ => false

/-- Two rules at two slots a positive `#a = #b` atom identifies. -/
def dRuleEqSlots (ctx : Ctx Sig) : Bool := checkRuleMismatchAtEqualSlots ctx

/-- An or-shaped universal negative escape met by two observations. -/
def dOrEscape (ctx : Ctx Sig) : Bool := ctx.any (checkUniversalNegativeOrEscape ctx)

/-- A fresh sort condition on a function application. -/
def dFreshSort (fs cs : Bool) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .termCondition (.isFresh fresh) => freshClashPattern fs cs fresh
    | _ => false

theorem synAll_eq (fs cs : Bool) (ctx : Ctx Sig) :
    (dCompl ctx || dUnivNeg ctx || dRuleSame ctx || dFreshFun fs cs ctx || dRuleEqSlots ctx
      || dOrEscape ctx || dFreshSort fs cs ctx) = checkCloserF fs ctx .contra cs := rfl

/-! ## Which disjuncts run -/

/-- The disjuncts of the leaf closer a checker runs.  `certify` runs all of them. -/
structure CloserSet where
  -- the syntactic closer (the one that also prunes branches inside a reduction)
  compl : Bool := true
  univNeg : Bool := true
  ruleSame : Bool := true
  freshFun : Bool := true
  ruleEqSlots : Bool := true
  orEscape : Bool := true
  freshSort : Bool := true
  -- the theory-aware disjuncts of `checkCloserT`, on terms
  clashEquation : Bool := true
  openContra : Bool := true
  sortedClash : Bool := true
  atomDistinct : Bool := true
  occurs : Bool := true
  -- on time points
  timeGuard : Bool := true
  order : Bool := true
  cyclic : Bool := true
  slotEq : Bool := true
  adjacent : Bool := true
  -- the criteria's forbidden patterns
  patterns : Bool := true
  deriving Repr, Inhabited, DecidableEq

namespace CloserSet

/-- Every disjunct: `certify`'s closer. -/
def all : CloserSet := {}

/-- No disjunct: every leaf is left open. -/
def none : CloserSet :=
  { compl := false, univNeg := false, ruleSame := false, freshFun := false, ruleEqSlots := false,
    orEscape := false, freshSort := false, clashEquation := false, openContra := false,
    sortedClash := false, atomDistinct := false, occurs := false, timeGuard := false,
    order := false, cyclic := false, slotEq := false, adjacent := false, patterns := false }

/-- Step 1: without the closers on time points. -/
def noTime : CloserSet :=
  { all with timeGuard := false, order := false, cyclic := false, slotEq := false,
             adjacent := false }

/-- Step 2: also without the closers on terms (equations, the occurs check, sorts). -/
def noTimeNoTerm : CloserSet :=
  { noTime with clashEquation := false, openContra := false, sortedClash := false,
                atomDistinct := false, occurs := false, freshFun := false, freshSort := false }

/-- Step 3: also without complementary atoms, universal negatives, rule mismatches and the
criteria's forbidden patterns: no leaf closer at all. -/
def noLeaf : CloserSet := none

/-- The seven syntactic disjuncts are all on. -/
def synAll (m : CloserSet) : Bool :=
  m.compl && m.univNeg && m.ruleSame && m.freshFun && m.ruleEqSlots && m.orEscape && m.freshSort

end CloserSet

/-- The syntactic closer restricted to the disjuncts of `m`.  With all seven on it is
`checkCloserF` itself, so that the kernel evaluates the very term `certify`'s checker does. -/
def synM (m : CloserSet) (fs cs : Bool) (ctx : Ctx Sig) : Bool :=
  if m.synAll then checkCloserF fs ctx .contra cs
  else
    (m.compl && dCompl ctx) || (m.univNeg && dUnivNeg ctx) || (m.ruleSame && dRuleSame ctx)
      || (m.freshFun && dFreshFun fs cs ctx) || (m.ruleEqSlots && dRuleEqSlots ctx)
      || (m.orEscape && dOrEscape ctx) || (m.freshSort && dFreshSort fs cs ctx)

/-- The pruning filter restricted to `m`. -/
def prunerM (m : CloserSet) (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  synM m registry.theory.freshSafe registry.theory.constructorStructural ctx

/-- The leaf closer restricted to `m`: `checkCloserR` with the other disjuncts dropped, in
`checkCloserR`'s order. -/
def closerM (m : CloserSet) (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx : Ctx Sig) : Bool :=
  synM m registry.theory.freshSafe registry.theory.constructorStructural ctx
    || (m.clashEquation && clashEquation registry ctx)
    || (m.openContra && openContra registry ctx)
    || (m.sortedClash && sortedClash registry ctx)
    || (m.atomDistinct && atomDistinctClash registry ctx)
    || (m.timeGuard && timeGuardClash registry ctx)
    || (m.order && orderClash ctx)
    || (m.cyclic && cyclicOrder ctx)
    || (m.slotEq && slotEqClash ctx)
    || (m.adjacent && adjacentClash ctx)
    || (m.occurs && occursClash registry ctx)
    || (m.patterns && D.patterns.any fun p => p ctx)

/-! ## Names, for the census -/

/-- Every disjunct of `checkCloserR` with its name, in the order the closer tries them, and
whether it fires on `ctx`.  All are evaluated: the census wants every disjunct that fires, not
only the first. -/
def disjuncts (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    List (String × Bool) :=
  let fs := registry.theory.freshSafe
  let cs := registry.theory.constructorStructural
  [("compl", dCompl ctx), ("univNeg", dUnivNeg ctx), ("ruleSame", dRuleSame ctx),
    ("freshFun", dFreshFun fs cs ctx), ("ruleEqSlots", dRuleEqSlots ctx),
    ("orEscape", dOrEscape ctx), ("freshSort", dFreshSort fs cs ctx),
    ("clashEquation", clashEquation registry ctx), ("openContra", openContra registry ctx),
    ("sortedClash", sortedClash registry ctx), ("atomDistinct", atomDistinctClash registry ctx),
    ("timeGuard", timeGuardClash registry ctx), ("order", orderClash ctx),
    ("cyclic", cyclicOrder ctx), ("slotEq", slotEqClash ctx), ("adjacent", adjacentClash ctx),
    ("occurs", occursClash registry ctx)]
    ++ D.patterns.zipIdx.map fun (p, k) => (s!"pattern{k}", p ctx)

/-- The names of the disjuncts that fire on `ctx`, in the closer's order; the first is the one
that closes the leaf in `certify`. -/
def firing (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) : List String :=
  (disjuncts registry D ctx).filterMap fun (n, b) => if b then some n else none

/-- The seven syntactic names: a branch one of them closes is pruned inside its reduction. -/
def syntacticNames : List String :=
  ["compl", "univNeg", "ruleSame", "freshFun", "ruleEqSlots", "orEscape", "freshSort"]

end Tamalean.Test.LeanLeaves
