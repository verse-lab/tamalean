module

public import Tamalean.Test.Redundancy.UnionElements
meta import Tamalean.Test.Redundancy.UnionElements

/-!
# Splitting an equation at a union

Over the multiset model of `union_elements.spthy`, whose carrier records `mun` as a union (the AC
engine's theory records every symbol it declares, `RTheory.unions`), the split of an equation by
`splitAtoms` (`unionSplit`):

1. `mun(?0, ?1) = mun(~2, ~3)`: two cases, `?0 = ~2 ∧ ?1 = ~3` and `?0 = ~3 ∧ ?1 = ~2`, in either
   orientation of the equation;
2. three elements over two parts: six cases, a part taking two elements as their union;
3. a part of the open side that is one element takes one element: `mun(~4, ?1) = mun(~2, ~3)`
   has two cases;
4. no case where the open side has more parts than the other has elements: `mun(?0, ?1) = ~2`;
5. a metavariable sorted public is one element too: `mun(?0, ?1) = mun(~2, $7)` has two cases;
   the split does not apply where the other side has a metavariable that is sorted neither fresh
   nor public, or over a carrier that records no union;
6. the checker's cases on a context with the equation: one per distribution, with its equations;
7. the sort closers refute a binary union sorted as a name (`neverAtom`), not another application
   of the union's symbol.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.UnionSplit

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
  Tamalean.Test.Redundancy Tamalean.Test.Redundancy.UnionElements

abbrev Pat := S.GTermPattern

/-- The carrier, with `mun` among its unions. -/
abbrev T : GTheory S := registry.theory

example : T.unions = [Fun.mun] := rfl

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def mun (a b : Pat) : Pat := .func Fun.mun [a, b]
private def fresh : List TermMetaId := [⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩]
private def pub : List TermMetaId := [⟨7⟩]

/- 1. Two parts, two elements, either orientation. -/
#guard (unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 3))).map (·.length) == some 2
#guard ((unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 3))).getD []).contains
  [(mv 0, mv 2), (mv 1, mv 3)]
#guard ((unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 3))).getD []).contains
  [(mv 0, mv 3), (mv 1, mv 2)]
#guard unionSplit T fresh pub (mun (mv 2) (mv 3)) (mun (mv 0) (mv 1)) ==
  unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 3))

/- 2. Three elements over two parts. -/
#guard (unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mun (mv 3) (mv 4)))).map
  (·.length) == some 6
#guard ((unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mun (mv 3) (mv 4)))).getD []).contains
  [(mv 0, mun (mv 2) (mv 3)), (mv 1, mv 4)]

/- 3. A part that is one element takes one. -/
#guard (unionSplit T fresh pub (mun (mv 4) (mv 1)) (mun (mv 2) (mv 3))).map (·.length) == some 2
#guard (unionSplit T fresh pub (mun (mv 4) (mv 1)) (mun (mv 2) (mun (mv 3) (mv 5)))).map (·.length) ==
  some 3

/- 4. More parts than elements: no case. -/
#guard unionSplit T fresh pub (mun (mv 0) (mv 1)) (mv 2) == some []

/- 5. A metavariable sorted public is one element; not split: a metavariable not sorted, or no
union recorded. -/
#guard ((unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 7))).getD []).contains
  [(mv 0, mv 2), (mv 1, mv 7)]
#guard ((unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 7))).getD []).contains
  [(mv 0, mv 7), (mv 1, mv 2)]
#guard (unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 7))).map (·.length) == some 2
#guard unionSplit T fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 6)) == none
#guard unionSplit (GTheory.free S) fresh pub (mun (mv 0) (mv 1)) (mun (mv 2) (mv 3)) == none

/- 6. The checker's cases. -/
private def ctx : Ctx S :=
  [Constraint.eqTerm (mun (mv 0) (mv 1)) (mun (mv 2) (mv 3)),
    .termCondition (.isFresh (mv 2)), .termCondition (.isFresh (mv 3))]

private def checkerCases : List (Ctx S) :=
  ((checkSplitAtomsReduction registry (Supply.ofCtx ctx) ctx
    (mun (mv 0) (mv 1)) (mun (mv 2) (mv 3))).getD []).map (·.2)

#guard checkerCases.length == 2
#guard checkerCases.all fun c => ctx.all c.contains
#guard checkerCases.any fun c =>
  c.contains (Constraint.eqTerm (mv 0) (mv 2)) && c.contains (Constraint.eqTerm (mv 1) (mv 3))
#guard checkerCases.any fun c =>
  c.contains (Constraint.eqTerm (mv 0) (mv 3)) && c.contains (Constraint.eqTerm (mv 1) (mv 2))

/- …and with a metavariable sorted public, `mun(?0, ?1) = mun(~2, $7)`. -/
private def ctxPub : Ctx S :=
  [Constraint.eqTerm (mun (mv 0) (mv 1)) (mun (mv 2) (mv 7)),
    .termCondition (.isFresh (mv 2)), .termCondition (.isConst (mv 7))]

private def checkerCasesPub : List (Ctx S) :=
  ((checkSplitAtomsReduction registry (Supply.ofCtx ctxPub) ctxPub
    (mun (mv 0) (mv 1)) (mun (mv 2) (mv 7))).getD []).map (·.2)

#guard checkerCasesPub.length == 2
#guard checkerCasesPub.any fun c =>
  c.contains (Constraint.eqTerm (mv 0) (mv 2)) && c.contains (Constraint.eqTerm (mv 1) (mv 7))
#guard checkerCasesPub.any fun c =>
  c.contains (Constraint.eqTerm (mv 0) (mv 7)) && c.contains (Constraint.eqTerm (mv 1) (mv 2))

/- 7. A union is never a name. -/
#guard neverAtom T (mun (mv 0) (mv 1))
#guard !neverAtom T (.func Fun.mun [mv 0])

end Tamalean.Test.Checker.UnionSplit
