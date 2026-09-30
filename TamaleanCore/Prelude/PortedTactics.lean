/-
SPDX-License-Identifier: Apache-2.0

This file, including our modifications, is licensed under the Apache License, Version 2.0; a copy
of the licence is in `LICENSES/Apache-2.0.txt` at the root of this repository. (The rest of the
repository is licensed under the Mozilla Public License 2.0, see `LICENSE`.)

This file contains code copied, with modifications, from Mathlib
(https://github.com/leanprover-community/mathlib4) and Batteries
(https://github.com/leanprover-community/batteries), both at tag v4.34.1 and both released under
the Apache License, Version 2.0. The file LICENSE the headers below refer to is that licence, in
those repositories. The headers of the files the code comes from, verbatim:

`Mathlib/Tactic/Set.lean` (the `set` tactic):
  Copyright (c) 2022 Ian Benway. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Ian Benway

`Mathlib/Tactic/SplitIfs.lean` (the `split_ifs` tactic):
  Copyright (c) 2018 Gabriel Ebner. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Gabriel Ebner, David Renshaw

`Mathlib/Tactic/Core.lean` (the helpers `allGoals` and `andThenOnSubgoals`):
  Copyright (c) 2021 Mario Carneiro. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Arthur Paulino, Aurélien Saue, Mario Carneiro

`Batteries/Tactic/Init.lean` (the `by_contra` tactic):
  Copyright (c) 2021 Mario Carneiro. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Mario Carneiro

This is a modified version of that code. The modifications:
* everything is in the namespace `TamaleanCore.PortedTactics`, and the file is not a module of
  the module system (no `module`, `public meta section` or `public meta import`; it imports
  `Lean` instead);
* the `set`, `split_ifs` and `by_contra` syntaxes are declared with `(priority := high)`;
* the `set!` macro is not copied (`set ! a := t` is the same tactic);
* `allGoals` and `andThenOnSubgoals` are private copies here rather than public functions in the
  namespace `Lean.Elab.Tactic`;
* Batteries' scoped `by_contra_core` macro is inlined into the expansion of `by_contra`;
* some docstrings are shortened, and `↦` is written `=>`.
-/

import Lean

/-!
# Three tactics from Mathlib and Batteries, on Lean core alone

`TamaleanCore` imports neither Mathlib nor Batteries, so it carries its own copies of the
three tactics of theirs its proofs use, each with the syntax and behaviour of the version
Mathlib v4.34.1 ships (see the licence header above for their origin and authors):

* `set x := e with h` (Mathlib's `Mathlib/Tactic/Set.lean`);
* `split_ifs at h with h₁ h₂` (Mathlib's `Mathlib/Tactic/SplitIfs.lean`);
* `by_contra h` (Batteries' `Batteries/Tactic/Init.lean`).

A file that imports Mathlib as well sees two parsers for each of these keywords.  Ours are
declared at high priority, so they win whatever the order of the imports, and since they are
copies, such a file elaborates exactly as it would with Mathlib's.  Without the priority, which
of two same-named tactics runs depends on the import order (`saturate`, below
`RefutationInteractive`, had that problem with Aesop's tactic of the same name).
-/

namespace TamaleanCore.PortedTactics

open Lean Elab Elab.Tactic Meta Parser.Tactic

/-! ## `set` -/

/-- The arguments of `set`. -/
syntax setArgsRest := ppSpace binderIdent (" : " term)? " := " term (" with " "← "? binderIdent)?

/--
`set a := t with h` is a variant of `let a := t`. It adds the hypothesis `h : a = t` to
the local context and replaces `t` with `a` everywhere it can.

`set a := t with ← h` will add `h : t = a` instead.

`set ! a := t with h` does not do any replacing.
-/
syntax (name := setTactic) (priority := high) "set" "!"? setArgsRest : tactic

elab_rules : tactic
| `(tactic| set%$tk $[!%$rw]? $a:binderIdent $[: $ty:term]? :=
    $val:term $[with $[←%$rev]? $h:binderIdent]?) =>
  withMainContext do
    let a ← match a with
      | `(binderIdent| $a:ident) => `(ident| $a)
      | _ => `(ident| a)
    let h ← h.mapM fun h => match h with
      | `(binderIdent| $h:ident) => `(ident| $h)
      | _ => `(ident| h)
    let (ty, vale) ← match ty with
    | some ty =>
      let ty ← Term.elabType ty
      pure (ty, ← elabTermEnsuringType val ty)
    | none =>
      let val ← elabTerm val none
      pure (← inferType val, val)
    let fvar ← liftMetaTacticAux fun goal => do
      let (fvar, goal) ← (← goal.define a.getId ty vale).intro1P
      pure (fvar, [goal])
    withMainContext <|
      Term.addTermInfo' (isBinder := true) a (mkFVar fvar)
    if rw.isNone then
      evalTactic (← `(tactic| try rewrite [show $(← Term.exprToSyntax vale) = $a from rfl] at *))
    match h, rev with
    | some h, some none =>
      evalTactic (← `(tactic| have%$tk
        $h : $a = ($(← Term.exprToSyntax vale) : $(← Term.exprToSyntax ty)) := rfl))
    | some h, some (some _) =>
      evalTactic (← `(tactic| have%$tk
        $h : ($(← Term.exprToSyntax vale) : $(← Term.exprToSyntax ty)) = $a := rfl))
    | _, _ => pure ()

/-! ## `by_contra` -/

/--
`by_contra h` proves `⊢ p` by contradiction,
introducing a hypothesis `h : ¬p` and proving `False`.
* If `p` is a negation `¬q`, `h : q` will be introduced instead of `¬¬q`.
* If `p` is decidable, it uses `Decidable.byContradiction` instead of `Classical.byContradiction`.
* If `h` is omitted, the introduced variable will be called `this`.
* `h` can be any pattern supported by `rcases`/`rintro`.
-/
syntax (name := byContra) (priority := high)
  "by_contra" (ppSpace colGt rcasesPatMed)? (" : " term)? : tactic

macro_rules
| `(tactic| by_contra $[$pat?]? $[: $ty?]?) => do
  let pat ← pat?.getDM `(rcasesPatMed| $(mkIdent `this):ident)
  `(tactic| (
    first
      | guard_target = Not _; change _ → False
      | refine @Decidable.byContradiction _ _ ?_
      | refine @Classical.byContradiction _ ?_
    rintro ($pat:rcasesPatMed) $[: $ty?]?))

/-! ## `split_ifs` -/

/-- A position where a split may apply. -/
private inductive SplitPosition
| target
| hyp (fvarId : FVarId)

/-- Runs `tac` on every goal (Mathlib's `Lean.Elab.Tactic.allGoals`). -/
private def allGoals (tac : TacticM Unit) : TacticM Unit := do
  let mvarIds ← getGoals
  let mut mvarIdsNew := #[]
  for mvarId in mvarIds do
    unless (← mvarId.isAssigned) do
      setGoals [mvarId]
      try
        tac
        mvarIdsNew := mvarIdsNew ++ (← getUnsolvedGoals)
      catch ex =>
        if (← read).recover then
          logException ex
          mvarIdsNew := mvarIdsNew.push mvarId
        else
          throw ex
  setGoals mvarIdsNew.toList

/-- Runs `tac1` on the main goal, then `tac2` on each goal it produces (Mathlib's
`Lean.Elab.Tactic.andThenOnSubgoals`). -/
private def andThenOnSubgoals (tac1 : TacticM Unit) (tac2 : TacticM Unit) : TacticM Unit :=
  Lean.Elab.Tactic.focus do tac1; allGoals tac2

/-- Collects a list of positions pointed to by `loc` and their types. -/
private def getSplitCandidates (loc : Location) : TacticM (List (SplitPosition × Expr)) :=
match loc with
| Location.wildcard => do
  let candidates ← (← getLCtx).getFVarIds.mapM
    (fun fvarId => do
      let typ ← instantiateMVars (← inferType (mkFVar fvarId))
      return (SplitPosition.hyp fvarId, typ))
  pure ((SplitPosition.target, ← getMainTarget) :: candidates.toList)
| Location.targets hyps tgt => do
  let candidates ← (← hyps.mapM getFVarId).mapM
    (fun fvarId => do
      let typ ← instantiateMVars (← inferType (mkFVar fvarId))
      return (SplitPosition.hyp fvarId, typ))
  if tgt
  then return (SplitPosition.target, ← getMainTarget) :: candidates.toList
  else return candidates.toList

/-- Return the condition and decidable instance of an `if` expression to case split. -/
private partial def findIfToSplit? (e : Expr) : Option (Expr × Expr) :=
  match e.find? fun e => (e.isIte || e.isDIte) && !(e.getArg! 1 5).hasLooseBVars with
  | some iteApp =>
    let cond := iteApp.getArg! 1 5
    let dec := iteApp.getArg! 2 5
    -- Try to find a nested `if` in `cond`
    findIfToSplit? cond |>.getD (cond, dec)
  | none => none

/-- Finds an if condition to split. If successful, returns the position and the condition. -/
private def findIfCondAt (loc : Location) : TacticM (Option (SplitPosition × Expr)) := do
  for (pos, e) in (← getSplitCandidates loc) do
    if let some (cond, _) := findIfToSplit? e
    then return some (pos, cond)
  return none

/-- `Simp.Discharge` strategy to use in `reduceIfsAt`. Delegates to `SplitIf.discharge?`, and
additionally supports discharging `True`. -/
private def discharge? (e : Expr) : SimpM (Option Expr) := do
  let e ← instantiateMVars e
  if let some e1 ← (← SplitIf.mkDischarge? false) e
    then return some e1
  if e.isConstOf `True
    then return some (mkConst `True.intro)
  return none

/-- Simplifies if-then-else expressions after cases have been split out. -/
private def reduceIfsAt (loc : Location) : TacticM Unit := do
  let ctx ← SplitIf.getSimpContext
  let ctx := ctx.setFailIfUnchanged false
  let _ ← simpLocation ctx (← ({} : Simp.SimprocsArray).add `reduceCtorEq false) discharge? loc
  pure ()

/-- Splits a single if-then-else expression and then reduces the resulting goals. -/
private def splitIf1 (cond : Expr) (hName : Name) (loc : Location) : TacticM Unit := do
  let splitCases :=
    evalTactic (← `(tactic| by_cases $(mkIdent hName) : $(← Elab.Term.exprToSyntax cond)))
  andThenOnSubgoals splitCases (reduceIfsAt loc)

/-- Pops off the front of the list of names, or generates a fresh name if the list is empty. -/
private def getNextName (hNames : IO.Ref (List (TSyntax `Lean.binderIdent))) : MetaM Name := do
  match ← hNames.get with
  | [] => mkFreshUserName `h
  | n::ns => do hNames.set ns
                if let `(binderIdent| $x:ident) := n
                then pure x.getId
                else pure `_

/-- Returns `true` if the condition or its negation already appears as a hypothesis. -/
private def valueKnown (cond : Expr) : TacticM Bool := do
  let not_cond := mkApp (mkConst `Not) cond
  for h in ← getLocalHyps do
    let ty ← instantiateMVars (← inferType h)
    if cond == ty then return true
    if not_cond == ty then return true
  return false

/-- Main loop of `split_ifs`. Pulls names for new hypotheses from `hNames`.
Stops if it encounters a condition in the passed-in `List Expr`. -/
private partial def splitIfsCore
    (loc : Location)
    (hNames : IO.Ref (List (TSyntax `Lean.binderIdent))) :
    List Expr → TacticM Unit := fun done => withMainContext do
  let some (_,cond) ← findIfCondAt loc
      | Meta.throwTacticEx `split_ifs (← getMainGoal) "no if-then-else conditions to split"

  -- If `cond` is `¬p` then use `p` instead.
  let cond := if cond.isAppOf `Not then cond.getAppArgs[0]! else cond

  if done.contains cond then return ()
  let no_split ← valueKnown cond
  if no_split then
    andThenOnSubgoals (reduceIfsAt loc) (splitIfsCore loc hNames (cond::done) <|> pure ())
  else do
    let hName ← getNextName hNames
    andThenOnSubgoals (splitIf1 cond hName loc) ((splitIfsCore loc hNames (cond::done)) <|>
      pure ())

/-- `split_ifs` splits the main goal in two goals for every if-then-else expression it contains,
by applying excluded middle to the condition. If the goal has the form `g (if p then x else y)`,
`split_ifs` will result in two goals `h✝ : p ⊢ g x` and `h✝ : ¬p ⊢ g y`. If there are multiple
if-then-else expressions, then `split_ifs` will split them all, starting with a top-most one whose
condition does not contain another if-then-else expression.

* `split_ifs with h₁ h₂ h₃` names the introduced hypotheses.
  Note that names are not reused across splits: on a goal of the form
  `⊢ (if p then 1 else 2) + (if q then 3 else 4)`, use `split_ifs with hp hq hq` to name all
  the hypotheses.
* `split_ifs at l` splits the if-then-else expressions at location(s) `l`.
-/
syntax (name := splitIfs) (priority := high)
  "split_ifs" (location)? (" with" (ppSpace colGt binderIdent)+)? : tactic

elab_rules : tactic
| `(tactic| split_ifs $[$loc:location]? $[with $withArg*]?) =>
  let loc := match loc with
  | none => Location.targets #[] true
  | some loc => expandLocation loc
  let names := match withArg with
  | none => []
  | some args => args.toList
  withMainContext do
    let names ← IO.mkRef names
    splitIfsCore loc names []
    for name in ← names.get do
      logWarningAt name m!"unused name: {name}"

end TamaleanCore.PortedTactics
