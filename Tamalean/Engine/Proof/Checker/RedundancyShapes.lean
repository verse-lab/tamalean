module

public import Tamalean.Engine.Proof.Checker.RedundancyPatterns
public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Engine.Theory.Theory

/-!
# The shapes of the built-in criteria's forbidden patterns

What the forbidden patterns of normal construction and normal deduction test of a context, which
the search runs at every node: the theory's layer (`onLayer`), the construction and deconstruction
rules of the theory's symbols (`theoryConstructionRule`, `theoryDeconstruction?`,
`NormalDeduction.constructionRule?`), what a theory's normal deduction asks of them
(`TheoryDeduction`), and the shapes of the patterns (`offLayerPattern`,
`NormalDeduction.unadmittedRuleShape`, `unadmittedPremiseShape`, `twiceShape`, `cancelsShape`,
`constructionOf`).  They are here, in the precompiled engine, so that the search runs them
compiled; the criteria and the proofs about them are in `RedundancyNormal.lean`,
`RedundancyDeduction.lean` and `RedundancyDeductionCriteria.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- `t` lies on the layer of the theory symbols `inT`: it is an application of one of them. -/
def onLayer (inT : Sig.FunSym → Bool) : Sig.GTerm → Bool
  | .func g _ => inT g
  | _ => false

/-- **What a theory's normal deduction asks of the attacker's steps at its symbols.**  Data,
which the kernel evaluates in the elimination. -/
structure TheoryDeduction (Sig : GProtocolSignature) where
  /-- The symbols of the theory (normal construction's `inT`). -/
  inT : Sig.FunSym → Bool
  /-- The application of the symbol to these normal arguments is its own normal form, up to the
  arrangement of an associative-commutative symbol's arguments: nothing cancels (Tamarin's
  ↓-normal instance of `c_g`). -/
  normalApp : Sig.FunSym → List Sig.GTerm → Bool
  /-- The deconstruction rule of the symbol at this position may read `KD` of the term, with
  these keys: Tamarin has a non-trivial variant of this shape. -/
  admits : Sig.FunSym → Nat → Sig.GTerm → List Sig.GTerm → Bool
  /-- The pairs `(g, h)` at which `h` does not follow `g`: a deconstruction at the first argument
  of `h` may not read what one at the first argument of `g` concluded.  Every other pair
  follows. -/
  notFollows : List (Sig.FunSym × Sig.FunSym)

omit [Destructors Sig.toGTermSignature] in
/-- **Every symbol follows every other, and a symbol of `gs` does not follow itself.** -/
def TheoryDeduction.notItself (gs : List Sig.FunSym) : List (Sig.FunSym × Sig.FunSym) :=
  gs.map fun g => (g, g)

omit [Destructors Sig.toGTermSignature] in
@[simp] theorem TheoryDeduction.mem_notItself {gs : List Sig.FunSym} {p : Sig.FunSym × Sig.FunSym} :
    p ∈ TheoryDeduction.notItself gs ↔ p.1 ∈ gs ∧ p.2 = p.1 := by
  obtain ⟨g, h⟩ := p
  simp only [TheoryDeduction.notItself, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨ha, rfl⟩
  · rintro ⟨ha, h2⟩; exact ⟨g, ha, rfl, h2.symm⟩

omit [Destructors Sig.toGTermSignature] in
/-- The symbols of two theories. -/
@[noinline] def TheoryDeduction.unionInT (in₁ in₂ : Sig.FunSym → Bool) (g : Sig.FunSym) : Bool :=
  in₁ g || in₂ g

omit [Destructors Sig.toGTermSignature] in
/-- The one symbol `f`: the symbols of a theory of a single symbol. -/
@[noinline] def symbolIs (f g : Sig.FunSym) : Bool := decide (g = f)

omit [Destructors Sig.toGTermSignature] in
/-- **Dispatch on the owner**: at a symbol of `in₁` the first, elsewhere the second. -/
@[noinline] def TheoryDeduction.dispatch {α : Type} (in₁ : Sig.FunSym → Bool) (a b : Sig.FunSym → α)
    (g : Sig.FunSym) : α :=
  if in₁ g then a g else b g

omit [Destructors Sig.toGTermSignature] in
/-- **The union of two theories' tests**: each symbol's tests are its owner's. -/
def TheoryDeduction.union (D₁ D₂ : TheoryDeduction Sig) : TheoryDeduction Sig where
  inT := TheoryDeduction.unionInT D₁.inT D₂.inT
  normalApp := TheoryDeduction.dispatch D₁.inT D₁.normalApp D₂.normalApp
  admits := TheoryDeduction.dispatch D₁.inT D₁.admits D₂.admits
  notFollows := D₁.notFollows ++ D₂.notFollows

section Shapes

variable (inT : Sig.FunSym → Bool)

/-- The theory symbol and the position at which the rule is a deconstruction rule (`d_g_i`), if
any. -/
def theoryDeconstruction? (r : GProtocolRule Sig) : Option (Sig.FunSym × Nat) :=
  match r.conclusions with
  | [.KD (.func g _)] =>
      if inT g then
        ((List.range (Sig.funArity g)).find? fun i =>
          decide (r = AttackerRules.kdTheoryRule Sig g i)).map fun i => (g, i)
      else none
  | _ => none

/-- The rule is the construction rule of a symbol of the theory. -/
@[noinline] def theoryConstructionRule (r : GLawfulProtocolRule Sig) : Bool :=
  match r.rule.conclusions with
  | [.KU (.func g _)] => inT g && decide (r.rule = AttackerRules.kuApplyRule Sig g)
  | _ => false

/-- **The pattern denotes a term off the theory's layer**, under every valuation that realizes
the context: a term the context sorts, which stands for a fresh name or a public constant; a
name whose normal form is off the layer; or an application of a constructor outside the theory,
whose root the carrier keeps off the layer (`GTheory.OffLayerRoots`).  An application
of a symbol of the theory may normalize to anything, and so may an application of a destructor
and a metavariable without a sort. -/
@[noinline] def offLayerPattern (T : GTheory Sig) : ForbiddenPattern.SortedTermShape Sig := fun sorted p =>
  sorted p || match p with
    | .func f _ => !Sig.isDestructor f && !inT f
    | .fresh n => !onLayer inT (T.normTerm (.fresh n))
    | .const c => !onLayer inT (T.normTerm (.const c))
    | .metaVar _ => false

end Shapes

namespace NormalDeduction

/-- The theory symbol whose construction rule (`ku_g`) the rule is, if any. -/
def constructionRule? (inT : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Option Sig.FunSym :=
  match r.conclusions with
  | [.KU (.func g _)] =>
      if inT g && decide (r = AttackerRules.kuApplyRule Sig g) then some g else none
  | _ => none

/-- The rule is the construction rule of `g`, a symbol of the theory. -/
@[noinline] def constructionOf (inT : Sig.FunSym → Bool) (g : Sig.FunSym) (r : GLawfulProtocolRule Sig) :
    Bool :=
  inT g && decide (r.rule = AttackerRules.kuApplyRule Sig g)

/-- The rule is a deconstruction rule of the theory that has no admitted instance. -/
@[noinline] def unadmittedRuleShape (D : TheoryDeduction Sig) (never : Sig.FunSym → Nat → Bool) :
    ForbiddenPattern.StepShape Sig := fun r _ _ =>
  match theoryDeconstruction? D.inT r.rule with
  | some (g, i) => never g i
  | none => false

/-- The node is of a deconstruction rule of the theory, and no instance of the pattern at the
rule's `KD` premise, after the definitions, is admitted. -/
@[noinline] def unadmittedPremiseShape (D : TheoryDeduction Sig)
    (unadmitted : Sig.FunSym → Nat → (Sig.GTermPattern → Bool) → Sig.GTermPattern → Bool) :
    ForbiddenPattern.ResolvedNodeShape Sig := fun res sorted n =>
  match theoryDeconstruction? D.inT n.rule.rule with
  | some (g, i) => unadmitted g i sorted (res (n.σ ⟨i⟩))
  | none => false

/-- The edge leaves the conclusion of a deconstruction at the first argument of `g` and enters the
`KD` premise of one at the first argument of `h`, where `h` does not follow `g`. -/
@[noinline] def twiceShape (D : TheoryDeduction Sig) : ForbiddenPattern.EdgeShape Sig := fun a b =>
  a.2 == 0 && b.2 == 0 &&
    D.notFollows.any fun p =>
      decide (a.1.rule = AttackerRules.kdTheoryRule Sig p.1 0) &&
        decide (b.1.rule = AttackerRules.kdTheoryRule Sig p.2 0)

/-- The node is of a construction rule of the theory, and the patterns at its arguments, after
the definitions, are those of no normal application. -/
@[noinline] def cancelsShape (D : TheoryDeduction Sig)
    (cancels : Sig.FunSym → (Sig.GTermPattern → Bool) → List Sig.GTermPattern → Bool) :
    ForbiddenPattern.ResolvedNodeShape Sig := fun res sorted n =>
  match constructionRule? D.inT n.rule.rule with
  | some g => cancels g sorted ((List.range (Sig.funArity g)).map fun k => res (n.σ ⟨k⟩))
  | none => false

end NormalDeduction

/-- **A normal application at a theory that cancels at most to an argument**: one whose normal
form under the carrier `T` is on the layer of `inT`.  Here, in the precompiled engine, so that the
search runs it compiled. -/
@[noinline] def nonCancellingNormalApp (T : GTheory Sig) (inT : Sig.FunSym → Bool) (g : Sig.FunSym)
    (args : List Sig.GTerm) : Bool :=
  onLayer inT (T.normTerm (.func g args))

/-- **What a theory without criteria of its own admits**: every deconstruction at its symbols but
at the second argument of a commutative symbol. -/
@[noinline] def exemptAdmits (T : GTheory Sig) (g : Sig.FunSym) (i : Nat) (_ : Sig.GTerm)
    (_ : List Sig.GTerm) : Bool :=
  !(decide (g ∈ T.commutative) && i == 1)

end Tamalean.Engine
