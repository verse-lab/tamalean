module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHModule
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHModule
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Identifying names in an equation, public ones too

`splitAtoms` decides an equation over names by the ways to identify its metavariables
(`fittingAssignments`).  Over a generic carrier (`GTheory.generic`: the carrier of a rewrite theory
whose equations mention no name, and the free theory) the metavariables may denote public names as
well as fresh ones, and a metavariable may denote a name the sides mention.

1. Over the module of group elements over the ring of exponents (`module_public_atoms.spthy`),
   which has no tables of variants: `exp($g, ~a) = exp($g, mult(~x, ~a))` holds only where `~x` is
   one, which no fresh name is, and the split closes it; so with a fresh base.  Before public
   metavariables joined the split, the first was a leaf no move reached.  `$h^~a = 'g'^~a` has the
   one case `$h = 'g'`.
2. The split itself: no case for the first equation, and none at all over a carrier without the
   law; a public metavariable takes a public name of the sides, and a fresh one a fresh name of
   the sides.
3. The carriers: the model's and the free theory have the law.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.PublicAtoms

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

tamarin_theory_file "../Spthy/spthy/module_public_atoms.spthy"

namespace ModulePublicAtoms

/-! ## 1. The model -/

set_option tamalean.certifyStats true in
/--
info: certify_all_traces: plan of 3 nodes, no leaf, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: solveAction 1, solvePremise 1, splitAtoms 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **A public base**: `$g^~a` is no `$g^(~x·~a)`. -/
theorem no_public_base : Lemmas.no_public_base := by
  certify_all_traces

set_option tamalean.certifyStats true in
/--
info: certify_all_traces: plan of 3 nodes, no leaf, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: solveAction 1, solvePremise 1, splitAtoms 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **A fresh base**, likewise. -/
theorem no_fresh_base : Lemmas.no_fresh_base := by
  certify_all_traces

/-- **A public base that reads `'g'^~a` is `'g'`.** -/
theorem read_name : Lemmas.read_name := by
  certify_all_traces

/--
info: 'Tamalean.Test.Checker.PublicAtoms.ModulePublicAtoms.no_public_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_public_base

/-! ## 2. The split -/

abbrev Pat := protocolSig.GTermPattern
abbrev T : GTheory protocolSig := registry.theory

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def exp (a b : Pat) : Pat := .func Fun.exp [a, b]
private def mult (a b : Pat) : Pat := .func Fun.mult [a, b]
private def g : Pat := .const "g"

/-- The carrier without the law. -/
private def T₀ : GTheory protocolSig := { T with generic := false, generic_sound := by simp }

/- `exp(?2, ?1) = exp(?2, mult(?0, ?1))`, `?0` and `?1` fresh, `?2` public: no case; and not split
over a carrier without the law. -/
#guard (fittingAssignments T [] 1 [] [⟨0⟩, ⟨1⟩] [⟨2⟩] (exp (mv 2) (mv 1))
  (exp (mv 2) (mult (mv 0) (mv 1)))).map (·.2.length) == some 0
#guard (fittingAssignments T₀ [] 1 [] [⟨0⟩, ⟨1⟩] [⟨2⟩] (exp (mv 2) (mv 1))
  (exp (mv 2) (mult (mv 0) (mv 1)))).isNone

/- `exp('g', ?1) = exp(?2, ?1)`, `?2` public: one case, where `?2` is `'g'` (the metavariable `?3`
stands for `'g'`). -/
#guard fittingAssignments T [] 1 [] [⟨1⟩] [⟨2⟩] (exp g (mv 1)) (exp (mv 2) (mv 1)) ==
  some ([(⟨3⟩, g)], [[(⟨1⟩, ⟨1⟩), (⟨2⟩, ⟨2⟩), (⟨3⟩, ⟨2⟩)]])

/- A fresh name of the sides, over fresh metavariables alone: `exp('g', ?1) = exp('g', ~5)` has the
one case `?1 = ~5`, and `exp('g', ?1) = exp('g', mult(?2, ~5))` none. -/
#guard fittingAssignments T [] 1 [] [⟨1⟩] [] (exp g (mv 1)) (exp g (.fresh 5)) ==
  some ([(⟨2⟩, .fresh 5)], [[(⟨1⟩, ⟨1⟩), (⟨2⟩, ⟨1⟩)]])
#guard (fittingAssignments T [] 1 [] [⟨1⟩, ⟨2⟩] [] (exp g (mv 1))
  (exp g (mult (mv 2) (.fresh 5)))).map (·.2.length) == some 0

/- The checker's case puts the name back. -/
private def ctxName : Ctx protocolSig :=
  [Constraint.eqTerm (exp g (mv 1)) (exp (mv 2) (mv 1)),
    .termCondition (.isFresh (mv 1)), .termCondition (.isConst (mv 2))]

private def casesName : List (Ctx protocolSig) :=
  ((checkSplitAtomsReduction registry (Supply.ofCtx ctxName) ctxName
    (exp g (mv 1)) (exp (mv 2) (mv 1))).getD []).map (·.2)

#guard casesName.length == 1
#guard casesName.all fun c => c.contains (Constraint.eqTerm (mv 2) g)

/-! ## 3. The carriers -/

#guard T.generic
#guard (GTheory.free protocolSig).generic

end ModulePublicAtoms

end Tamalean.Test.Checker.PublicAtoms
