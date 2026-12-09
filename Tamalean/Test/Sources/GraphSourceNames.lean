module

public import Tamalean.Core
public import Tamalean.Test.Sources.SourceCases
public import Tamalean.Examples.DH.Types
meta import Tamalean.Core
meta import Tamalean.Test.Sources.SourceCases
meta import Tamalean.Examples.DH.Types

/-!
# The names of a graph source's case at a use

A case of a graph source at a use names, below the using context's supply, only metavariables the
using context has free (`GraphSource.caseAt_freeMetas_of_goalAt`): the renaming at the use puts
the use's pattern for a metavariable of the goal, and moves every other metavariable of the case
above the supply (`useSubst`), as Tamarin renames a source's case apart from the constraint
system before it unifies the goal (`refineWithSource`, `Theory/Constraint/Solver/Sources.hs`).
Each by the kernel:

* **A name the goal does not have**: on `chain_wrapped.spthy`, an action source with the goal
  `KU(?2) @ #0` (ceiling `?3`) and the one case `?1 = ?2`, which the checker accepts from the
  goal by `splitEq`, reading neither name.  At the action `KU(?5) @ #3` of a context whose supply
  is `⟨10, 10⟩`, `solveAction` takes the case with `?11 = ?5`: `?2` is the use's `?5`, and `?1`,
  which the goal does not have, moves up by the supply.  The case has no `?1`, a name below the
  supply that the context does not have.
* **A table entry of a real model**: the entry of `KU(sign(?0, ?1))` of `dh.spthy`'s table
  refined by `types`, as a graph source, gives its three cases at a use, each naming below the
  supply only the context's metavariables.
-/

@[expose] public section

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

namespace Tamalean.Test.Sources.GraphSourceNames

/-! ## A name the goal does not have -/

namespace NotTheGoals

open Tamalean.Test.Sources.SourceCases.ChainWrapped (S registry)

/-- The metavariable `?n`. -/
def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- An action source: the goal `KU(?2) @ #0`, whose ceiling is `?3`, and the one case `?1 = ?2`,
whatever the use. -/
def source : GraphSource S where
  goal := [Constraint.observed (.KU (mv 2)) ⟨0⟩]
  cases := fun _ _ => some [[Constraint.eqTerm (mv 1) (mv 2)]]

/-- A using context, `KU(?5) @ #3`, with no node at `#3`. -/
def ctx : Ctx S := [Constraint.observed (.KU (mv 5)) ⟨3⟩]

/-- A supply above the context. -/
def next : Supply := ⟨10, 10⟩

example : next.Bounds ctx := by decide +kernel

/-- The use: the match of the goal's action against the context's, `?2 ↦ ?5`, `#0 ↦ #3`. -/
def use : EntryUse S := ⟨[(⟨2⟩, mv 5)], [(⟨0⟩, ⟨3⟩)]⟩

example : (source.useAtAction? (.KU (mv 5)) ⟨3⟩).map (fun u => (u.terms, u.slots)) =
    some (use.terms, use.slots) := by
  decide +kernel

/-- **The case `solveAction` takes**: `?11 = ?5` in front of the context, with the supply raised
above `?11`.  `?2` is the use's `?5`; `?1`, below the goal's ceiling but no metavariable of the
goal, moves up by the supply to `?11`. -/
example : graphActionCases? registry [source] next ctx ⟨3⟩ (.KU (mv 5)) =
    some [(⟨12, 10⟩,
      [Constraint.eqTerm (mv 11) (mv 5), Constraint.observed (.KU (mv 5)) ⟨3⟩])] := by
  decide +kernel

/-- The case at the use. -/
def case : Supply × Ctx S :=
  source.caseAt registry.theory next ctx use [Constraint.eqTerm (mv 1) (mv 2)]

-- The case has `?11 = ?5`, `?11` above the supply, and names no `?1`.
example : case.2.contains (Constraint.eqTerm (mv 11) (mv 5)) = true := by decide +kernel
example : case.2.all (fun c => !c.termMetas.contains ⟨1⟩) = true := by decide +kernel

/-- **The goal has every metavariable of its own outside a normal-form condition**: `?2`, in its
action. -/
theorem source_namesOutsideNormal : source.NamesOutsideNormal := by
  intro m hm
  have hm2 : m = ⟨2⟩ := by
    simpa [goalMetas, source, mv, Constraint.renamedMetas, Constraint.freeMetas,
      Constraint.observed, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
      TraceFormula.termMetas] using (mem_goalMetas.mp hm).1
  subst hm2
  refine ⟨_, List.mem_singleton_self _, ?_, fun q h => nomatch h⟩
  simp [mv, Constraint.freeMetas, Constraint.observed, NNFFormula.freeTermMetas,
    FormulaAtom.toTrace, TraceFormula.termMetas]

/-- **The case names below the supply only the context's free metavariables**
(`GraphSource.caseAt_freeMetas_of_goalAt`): the goal occurs at the use. -/
example : ∀ d ∈ case.2, ∀ y ∈ d.freeMetas, y.val < next.term → ∃ d' ∈ ctx, y ∈ d'.freeMetas :=
  GraphSource.caseAt_freeMetas_of_goalAt (by decide +kernel) source_namesOutsideNormal

end NotTheGoals

/-! ## A table entry of a real model -/

namespace RealModel

open Tamalean.Examples.DH Tamalean.Examples.DH.Dh

/-- The metavariable `?n`. -/
def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

/-- The goal's pattern of the entry: `sign(?0, ?1)`. -/
def signP : protocolSig.GTermPattern := .func .sign [mv 0, mv 1]

/-- The entry of `KU(sign(?0, ?1))` of `dh.spthy`'s table refined by `types`
(`Dh.registry_refinedTable`), as a graph source with an action goal. -/
def entries : List (SourceEntry protocolSig) :=
  Dh.registry_refinedTable.filter fun e => e.goal.head? ==
    some (Constraint.observed (.KU signP) ⟨0⟩)

example : entries.length = 1 := by decide +kernel

/-- The entry as a graph source. -/
def sources : List (GraphSource protocolSig) := entries.map (·.toGraphSource)

/-- A using context: the goal at other names, `KU(sign(?3, ?4)) @ #2`, with the goal's other
constraints renamed so. -/
def ctx : Ctx protocolSig :=
  (entries.flatMap (·.goal)).map (·.rename (fun m => mv (m.val + 3)) (fun s => ⟨s.val + 2⟩))

/-- **Three cases at the use**, as the entry has (`Test/Sources/RefinedEntry.lean`). -/
example : (graphActionCases? registry sources (Supply.ofCtx ctx) ctx ⟨2⟩
    (.KU (.func .sign [mv 3, mv 4]))).map List.length = some 3 := by
  decide +kernel

-- Each names below the supply only metavariables the context has free.
example : ((graphActionCases? registry sources (Supply.ofCtx ctx) ctx ⟨2⟩
    (.KU (.func .sign [mv 3, mv 4]))).getD []).all (fun c => c.2.all fun d =>
      d.freeMetas.all fun y => !(decide (y.val < (Supply.ofCtx ctx).term)) ||
        ctx.any fun d' => d'.freeMetas.contains y) = true := by
  decide +kernel

end RealModel

end Tamalean.Test.Sources.GraphSourceNames
