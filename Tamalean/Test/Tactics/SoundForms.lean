module

public import Lean

/-!
# The forms of the plan checker's soundness a proof takes

The tactics close every plan through one theorem, `checkTree_sound`, whose arguments say what the
plan is checked over: the criteria (`RedundancyCriteria.none` over every trace) and the graph
sources (`[]` for none).  The tests that pin which a proof took read them off its applications.
-/

public meta section

open Lean Meta

namespace Tamalean.Test

/-- **The forms of `checkTree_sound` the proof of `thm` applies**, through the auxiliary
declarations it made: for each application, whether it is over every trace (the criteria
`RedundancyCriteria.none`) and whether the plan reads graph sources (other than `[]`). -/
partial def soundForms (thm : Name) : MetaM (Array (Bool × Bool)) := do
  let sound := `Tamalean.Metatheory.Refutation.Checker.checkTree_sound
  let forms ← IO.mkRef (#[] : Array (Bool × Bool))
  let seen ← IO.mkRef (NameSet.empty)
  let rec go (n : Name) : MetaM Unit := do
    let some info := (← getEnv).find? n | return
    let some v := info.value? (allowOpaque := true) | return
    v.forEach fun e => do
      if e.isAppOfArity sound 22 then
        let args := e.getAppArgs
        forms.modify (·.push (args[5]!.isAppOf `Tamalean.Metatheory.RedundancyCriteria.none,
          !args[8]!.isAppOf ``List.nil))
    for c in v.getUsedConstants do
      if thm.isPrefixOf c && !(← seen.get).contains c then
        seen.modify (·.insert c)
        go c
  go thm
  forms.get

/-- The proof of `thm` applies `checkTree_sound` over every trace (`all`), or over non-redundant
traces (`!all`), with graph sources or without. -/
def takesSound (thm : Name) (all : Bool) : MetaM Bool :=
  return (← soundForms thm).any (·.1 == all)

/-- Fail unless the proof of `thm` applies `checkTree_sound` in the form `(all, graph)` exactly
when `expected` (`soundForms`). -/
def expectSoundForm (thm : Name) (all graph : Bool) (expected : Bool := true) : MetaM Unit := do
  let found := (← soundForms thm).contains (all, graph)
  unless found == expected do
    throwError "the proof of {thm} {if found then "takes" else "does not take"} the plan \
      checker's soundness {if all then "over every trace" else "over non-redundant traces"} \
      {if graph then "with graph sources" else "without graph sources"}"

end Tamalean.Test
