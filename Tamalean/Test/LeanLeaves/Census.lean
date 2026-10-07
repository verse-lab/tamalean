import Tamalean.Test.LeanLeaves.Closers
import Tamalean.Engine.Search.RefutationSearch

/-!
# Experiment: a census of what closes the leaves of `certify`'s plans

`goGreedyMinA` is `Search.goGreedyMin` with every node of the plan annotated by where the search
took it from (`acceptedMovesT`, a copy of `Search.acceptedMoves` that names the family of the
move it returns first; the closing suffix).  `census` then walks the annotated plan as
`checkPlanR` does and records, for every reduction, its branches, and for every leaf (a branch
pruned inside a reduction, or an explicit `.close`), every disjunct of the closer that fires.

The annotated search is checked against the real one: the census says whether the plan it
annotates is the plan `Search.synthPlanE` returns (`same=true`).

It runs interpreted, on top of the engine's compiled move generators and checker.
-/

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-- A plan whose reductions carry the family of moves the search took them from. -/
inductive APlan (Sig : GProtocolSignature) : Type where
  | close
  | reduce (r : Reduction Sig) (family : String) (cases : List (APlan Sig))

instance : Inhabited (APlan Sig) := ⟨.close⟩

mutual
def APlan.erase : APlan Sig → Plan Sig
  | .close => .close .contra
  | .reduce r _ cases => .reduce r (eraseList cases)
def APlan.eraseList : List (APlan Sig) → List (Plan Sig)
  | [] => []
  | p :: ps => p.erase :: eraseList ps
end

mutual
/-- A plan of the closing suffix: every node is the suffix's. -/
def APlan.ofSuffix : Plan Sig → APlan Sig
  | .close _ => .close
  | .reduce r cases => .reduce r "suffix" (ofSuffixList cases)
def APlan.ofSuffixList : List (Plan Sig) → List (APlan Sig)
  | [] => []
  | p :: ps => APlan.ofSuffix p :: ofSuffixList ps
end

/-- `Search.acceptedMoves`, with the family of the moves it returns: a copy of its body. -/
def acceptedMovesT (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) : String × List (Reduction Sig × List (Ctx Sig)) :=
  let collided := (collisionMoves registry ctx).findSome? fun r =>
    (collisionCases registry refs D ctx r).map fun ctxs => [(r, ctxs)]
  match collided with
  | some m => ("collision", m)
  | none =>
  let eager := (eagerMoves registry D ctx).findSome? fun r =>
    match checkReductionPrunedR registry refs D ctx r with
    | some [] => some [(r, [])]
    | some ctxs => if progresses ctx ctxs then some [(r, ctxs)] else none
    | none => none
  match eager with
  | some m => ("eager", m)
  | none =>
  let solved := (equationMoves registry ctx).findSome? fun r =>
    match checkReductionPruned registry refs ctx r with
    | some [] => some [(r, [])]
    | some ctxs => if progresses ctx ctxs then some [(r, ctxs)] else none
    | none => none
  match solved with
  | some m => ("equation", m)
  | none =>
  let saturated := (saturationMove? registry ctx memo).bind fun r =>
    (checkReductionPruned registry refs ctx r).map fun ctxs => [(r, ctxs)]
  match saturated with
  | some m => ("saturation", m)
  | none =>
  let accept := fun r =>
    match checkReductionPruned registry refs ctx r with
    | some [] => some (r, [])
    | some ctxs => if progresses ctx ctxs then some (r, ctxs) else none
    | none => none
  let all := (chaseMoves registry refs D ctx memo).filterMap accept
  let wins := all.filter (·.2.isEmpty)
  if !wins.isEmpty then ("win", wins ++ all.filter (fun m => !m.2.isEmpty))
  else
    let splits := match (splitAtomsMoves registry ctx).filterMap accept with
      | [] => (splitEqMoves registry ctx).filterMap accept
      | s => s
    match splits ++ all with
    | [] =>
        match (lastResortMoves registry refs D ctx memo).filterMap accept with
        | [] => ("completion", (completionMoves registry refs ctx memo).filterMap accept)
        | ms => ("lastResort", ms)
    | ms => (if splits.isEmpty then "chase" else "split", ms)

/-- `Search.dropStep` on an annotated plan. -/
def dropStepA (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    APlan Sig → APlan Sig
  | .reduce r fam [sub] =>
      if checkPlanR registry refs D ctx sub.erase then sub else .reduce r fam [sub]
  | p => p

/-- `Search.goGreedyMin`, annotated.  A failure is only said to be one: the census is of the
plans the search finds. -/
partial def goGreedyMinA (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) :
    Nat → Ctx Sig → Memo Sig → Option (APlan Sig)
  | fuel, ctx, memo =>
    if leafCloses registry ctx || patternCloses D ctx then some .close
    else match tryCloseSuffixMin registry refs ctx with
      | some suffix => some (APlan.ofSuffix suffix)
      | none =>
        match acceptedMovesT registry refs D ctx memo with
        | (_, []) => none
        | (fam, (r, ctxs) :: _) =>
          let free := memo.freeStep registry ctx r
          if fuel == 0 && !free then none else
          let memo' := Memo.update registry refs ctx memo r
          let fuel' := if free then fuel else fuel - 1
          match ctxs.mapM fun c => goGreedyMinA registry refs D fuel' c memo' with
          | none => none
          | some subs => some (dropStepA registry refs D ctx (.reduce r fam subs))

/-! ## The census -/

/-- `Search.reductionTag`, with the reductions on formulas told apart by what they do: a
`decomposeFormula` of a disjunction is a case split, one of a conjunction is not. -/
def redTag : Reduction Sig → String
  | .decomposeFormula (.or _ _) => "decomposeOr"
  | .decomposeFormula _ => "decomposeAnd"
  | r => reductionTag r

/-- One line per leaf: `kind` is `P` for a branch pruned inside the reduction `red` (of family
`fam`), `L` for an explicit `.close` under it. -/
def leafLine (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (kind red fam : String)
    (ctx : Ctx Sig) : String :=
  let fs := firing registry D ctx
  s!"{kind} {red} {fam} size={ctx.length} first={fs.head?.getD "NONE"} all={",".intercalate fs}"

mutual
/-- Walk the annotated plan as `checkPlanR` walks its plan, a line per node and per leaf. -/
partial def census (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (parent : String × String) (ctx : Ctx Sig) :
    APlan Sig → List String
  | .close => [leafLine registry D "L" parent.1 parent.2 ctx]
  | .reduce r fam cases =>
      match checkReductionR registry refs D ctx r with
      | none => [s!"E {redTag r} {fam} reduction-rejected"]
      | some ctxs =>
          let kept := ctxs.filter fun br => !checkCloserF registry.theory.freshSafe br .contra
            registry.theory.constructorStructural
          let pruned := ctxs.filter fun br => checkCloserF registry.theory.freshSafe br .contra
            registry.theory.constructorStructural
          s!"N {redTag r} {fam} size={ctx.length} branches={ctxs.length} pruned={pruned.length}"
            :: pruned.map (leafLine registry D "P" (redTag r) fam)
            ++ (if kept.length == cases.length then
                  censusList registry refs D (redTag r, fam) kept cases
                else [s!"E {redTag r} {fam} case-count-mismatch"])
partial def censusList (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (parent : String × String) :
    List (Ctx Sig) → List (APlan Sig) → List String
  | ctx :: ctxs, p :: ps =>
      census registry refs D parent ctx p ++ censusList registry refs D parent ctxs ps
  | _, _ => []
end

/-- The census of the plan the search finds from `ctx`, as text: a header line, then a line per
node and per leaf.  `same` says that the annotated search returned the plan of
`Search.synthPlanE`, and `checks` that `checkPlanR` accepts it. -/
def censusData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : String :=
  match goGreedyMinA registry refs D fuel ctx {} with
  | none => "CENSUS search-failed"
  | some ap =>
      let plan := ap.erase
      let same := match synthPlanE registry refs D fuel ctx with
        | .ok p => reprStr (Checker.encodePlan registry p) == reprStr (Checker.encodePlan registry plan)
        | .error _ => false
      let checks := checkPlanR registry refs D ctx plan
      let lines := census registry refs D ("root", "root") ctx ap
      s!"CENSUS nodes={planSize plan} same={same} checks={checks} seed={ctx.length} \
        patterns={D.patterns.length}\n" ++ "\n".intercalate lines ++ "\nCENSUS-END"

end Tamalean.Test.LeanLeaves
