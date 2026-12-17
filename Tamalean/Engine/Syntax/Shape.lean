module

public import Tamalean.Engine.Syntax.Names
public import Tamalean.Engine.Syntax.Formula
public import Tamalean.Engine.Syntax.Rule

/-!
# Tests on the shape of patterns

A **shape test** reads a pattern one place at a time: each leaf (`fresh n`, `const s`) as the
ground term it names, and each application of a function symbol, of a fact and of an action by
its symbol and its number of arguments (`ShapeTest`).  A pattern, a fact, an action, a side
condition, a formula or a rule **passes** the test when every leaf and every application in it
does (`GTermPattern.passes`, …, `GProtocolRule.passes`), each a structural recursion, so that the
kernel decides it.

Three tests are in use, and the completeness statements are about their conjunction
(`ShapeTest.scope`): no destructor symbol is applied (`ShapeTest.noDestructor`), every symbol is
applied at its arity (`ShapeTest.wellFormed`), and no public name has a prime (`GTerm.unprimed`
on every leaf, `ShapeTest.concrete`).  Since a test reads one place at a time, what keeps one test
keeps every test: substitution keeps it where the values pass, a part of a pattern that passes
passes, and so on (`Search.Reached`'s invariant `Search.shapeInv`, proved once for every test).

The first two tests are the core definitions `GTerm.constructorOnly` and
`GTerm.wellFormed` (and those of facts, actions, conditions, formulas and rules), which the
semantics, the rules' validity and the frontend read; the bridges below say so
(`GTermPattern.passes_noDestructor`, `GTermPattern.passes_wellFormed`, …).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- **A test on the shape of patterns**: on each leaf, as the ground term it names, and on each
application of a function symbol, of a fact and of an action, by its symbol and its number of
arguments. -/
structure ShapeTest (Sig : GProtocolSignature) where
  /-- The test on a leaf `fresh n` or `const s`, as the ground term it names. -/
  leaf : Sig.GTerm → Bool
  /-- The test on an application of a function symbol to so many arguments. -/
  app : Sig.FunSym → Nat → Bool
  /-- The test on a fact of a protocol symbol with so many arguments. -/
  fact : Sig.FactSym → Nat → Bool
  /-- The test on an action of a protocol symbol with so many arguments. -/
  action : Sig.ActionSym → Nat → Bool

namespace ShapeTest

/-- **Both tests**, place by place. -/
def inf (P Q : ShapeTest Sig) : ShapeTest Sig where
  leaf t := P.leaf t && Q.leaf t
  app f n := P.app f n && Q.app f n
  fact s n := P.fact s n && Q.fact s n
  action a n := P.action a n && Q.action a n

variable [Destructors Sig.toGTermSignature] in
/-- **No destructor symbol is applied** (`GTermSignature.isDestructor`). -/
def noDestructor : ShapeTest Sig where
  leaf _ := true
  app f _ := !Sig.isDestructor f
  fact _ _ := true
  action _ _ := true

/-- **Every symbol is applied at its arity**: function symbols, facts and actions. -/
def wellFormed : ShapeTest Sig where
  leaf _ := true
  app f n := n == Sig.funArity f
  fact s n := n == Sig.factArity s
  action a n := n == Sig.actionArity a

/-- **Every leaf passes a test on ground terms**, and nothing else is tested. -/
def concrete (test : Sig.GTerm → Bool) : ShapeTest Sig where
  leaf := test
  app _ _ := true
  fact _ _ := true
  action _ _ := true

variable [Destructors Sig.toGTermSignature] in
/-- **The tests the completeness statements are about**: no destructor, every symbol at its
arity, and no public name with a prime (`GTerm.unprimed`). -/
abbrev scope : ShapeTest Sig :=
  noDestructor.inf (wellFormed.inf (concrete GTerm.unprimed))

@[simp] theorem inf_leaf (P Q : ShapeTest Sig) (t : Sig.GTerm) :
    (P.inf Q).leaf t = (P.leaf t && Q.leaf t) := rfl
@[simp] theorem inf_app (P Q : ShapeTest Sig) (f : Sig.FunSym) (n : Nat) :
    (P.inf Q).app f n = (P.app f n && Q.app f n) := rfl
@[simp] theorem inf_fact (P Q : ShapeTest Sig) (s : Sig.FactSym) (n : Nat) :
    (P.inf Q).fact s n = (P.fact s n && Q.fact s n) := rfl
@[simp] theorem inf_action (P Q : ShapeTest Sig) (a : Sig.ActionSym) (n : Nat) :
    (P.inf Q).action a n = (P.action a n && Q.action a n) := rfl

variable [Destructors Sig.toGTermSignature] in
@[simp] theorem noDestructor_leaf (t : Sig.GTerm) : noDestructor.leaf t = true := rfl
variable [Destructors Sig.toGTermSignature] in
@[simp] theorem noDestructor_app (f : Sig.FunSym) (n : Nat) :
    noDestructor.app f n = !Sig.isDestructor f := rfl
variable [Destructors Sig.toGTermSignature] in
@[simp] theorem noDestructor_fact (s : Sig.FactSym) (n : Nat) : noDestructor.fact s n = true :=
  rfl
variable [Destructors Sig.toGTermSignature] in
@[simp] theorem noDestructor_action (a : Sig.ActionSym) (n : Nat) :
    noDestructor.action a n = true := rfl

@[simp] theorem wellFormed_leaf (t : Sig.GTerm) : wellFormed.leaf t = true := rfl
@[simp] theorem wellFormed_app (f : Sig.FunSym) (n : Nat) :
    wellFormed.app f n = (n == Sig.funArity f) := rfl
@[simp] theorem wellFormed_fact (s : Sig.FactSym) (n : Nat) :
    wellFormed.fact s n = (n == Sig.factArity s) := rfl
@[simp] theorem wellFormed_action (a : Sig.ActionSym) (n : Nat) :
    wellFormed.action a n = (n == Sig.actionArity a) := rfl

@[simp] theorem concrete_leaf (test : Sig.GTerm → Bool) (t : Sig.GTerm) :
    (concrete test).leaf t = test t := rfl
@[simp] theorem concrete_app (test : Sig.GTerm → Bool) (f : Sig.FunSym) (n : Nat) :
    (concrete test).app f n = true := rfl
@[simp] theorem concrete_fact (test : Sig.GTerm → Bool) (s : Sig.FactSym) (n : Nat) :
    (concrete test).fact s n = true := rfl
@[simp] theorem concrete_action (test : Sig.GTerm → Bool) (a : Sig.ActionSym) (n : Nat) :
    (concrete test).action a n = true := rfl

end ShapeTest

/-- `List.all` of two functions that agree on the list. -/
theorem _root_.List.all_congr_mem {α : Type _} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- `List.all` of a test that is the conjunction of two. -/
theorem _root_.List.all_eq_and {α : Type _} {l : List α} {f g h : α → Bool}
    (H : ∀ a ∈ l, f a = (g a && h a)) : l.all f = (l.all g && l.all h) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, H a List.mem_cons_self,
        ih fun b hb => H b (List.mem_cons_of_mem _ hb)]
      cases g a <;> cases h a <;> simp

/-! ## Patterns -/

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature}

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

mutual
/-- **Every leaf and every application of the pattern passes the test**, by structural
recursion, so that the kernel decides it. -/
def passes (P : ShapeTest Sig) : Sig.GTermPattern → Bool
  | .metaVar _ => true
  | .fresh n => P.leaf (.fresh n)
  | .const s => P.leaf (.const s)
  | .func f args => P.app f args.length && passesList P args

/-- `passes` of every pattern of the list. -/
def passesList (P : ShapeTest Sig) : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => passes P p && passesList P ps
end

variable {P Q : ShapeTest Sig}

@[simp] theorem passesList_eq (ps : List Sig.GTermPattern) :
    passesList P ps = ps.all (passes P) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [passesList, ih]

@[simp] theorem passes_metaVar (m : TermMetaId) : passes P (metaVar m : Sig.GTermPattern) = true :=
  rfl

@[simp] theorem passes_fresh (n : Nat) :
    passes P (fresh n : Sig.GTermPattern) = P.leaf (.fresh n) := rfl

@[simp] theorem passes_const (s : String) :
    passes P (const s : Sig.GTermPattern) = P.leaf (.const s) := rfl

@[simp] theorem passes_func (f : Sig.FunSym) (args : List Sig.GTermPattern) :
    passes P (func f args : Sig.GTermPattern) = (P.app f args.length && args.all (passes P)) := by
  rw [show passes P (func f args : Sig.GTermPattern) = (P.app f args.length && passesList P args) from rfl,
    passesList_eq]

/-- Every argument of an application that passes the test passes it. -/
theorem args_passes {f : Sig.FunSym} {xs : List Sig.GTermPattern}
    (h : passes P (func f xs : Sig.GTermPattern) = true) : ∀ x ∈ xs, x.passes P = true := by
  simp only [passes_func, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

theorem passes_inf (p : Sig.GTermPattern) : p.passes (P.inf Q) = (p.passes P && p.passes Q) := by
  induction p using GTermPattern.inductionOn with
  | metaVar _ => rfl
  | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [passes_func, ShapeTest.inf_app]
      rw [List.all_eq_and fun q hq => ih q hq]
      cases P.app f args.length <;> cases Q.app f args.length <;> simp

variable [Destructors Sig.toGTermSignature] in
theorem passes_noDestructor (p : Sig.GTermPattern) :
    p.passes .noDestructor = p.constructorOnly := by
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [passes_func, constructorOnly_func, ShapeTest.noDestructor_app]
      congr 1
      exact List.all_congr_mem fun q hq => ih q hq

theorem passes_wellFormed (p : Sig.GTermPattern) : p.passes .wellFormed = p.wellFormed := by
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [passes_func, wellFormed_func, ShapeTest.wellFormed_app]
      congr 1
      exact List.all_congr_mem fun q hq => ih q hq

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (passes passesList)
end GTerm

namespace GFactPattern

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

/-- The fact's symbol at its number of arguments, and every argument, pass the test. -/
def passes (P : ShapeTest Sig) : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => t.passes P
  | .ProtoFact s args => P.fact s args.length && args.all (GTermPattern.passes P)

variable {P Q : ShapeTest Sig}

@[simp] theorem passes_In (t : Sig.GTermPattern) : passes P (In t) = t.passes P := rfl
@[simp] theorem passes_Out (t : Sig.GTermPattern) : passes P (Out t) = t.passes P := rfl
@[simp] theorem passes_Fr (t : Sig.GTermPattern) : passes P (Fr t) = t.passes P := rfl
@[simp] theorem passes_KD (t : Sig.GTermPattern) : passes P (KD t) = t.passes P := rfl
@[simp] theorem passes_KU (t : Sig.GTermPattern) : passes P (KU t) = t.passes P := rfl
@[simp] theorem passes_K (t : Sig.GTermPattern) : passes P (K t) = t.passes P := rfl
@[simp] theorem passes_ProtoFact (s : Sig.FactSym) (args : List Sig.GTermPattern) :
    passes P (ProtoFact s args) = (P.fact s args.length && args.all (GTermPattern.passes P)) :=
  rfl

theorem passes_inf (F : GFactPattern Sig) : F.passes (P.inf Q) = (F.passes P && F.passes Q) := by
  cases F with
  | ProtoFact s args =>
      simp only [passes_ProtoFact, ShapeTest.inf_fact]
      rw [List.all_eq_and fun q _ => GTermPattern.passes_inf q]
      cases P.fact s args.length <;> cases Q.fact s args.length <;> simp
  | _ => exact GTermPattern.passes_inf _

variable [Destructors Sig.toGTermSignature] in
theorem passes_noDestructor (F : GFactPattern Sig) :
    F.passes .noDestructor = F.constructorOnly := by
  cases F with
  | ProtoFact s args =>
      simp only [passes_ProtoFact, ShapeTest.noDestructor_fact, Bool.true_and,
        constructorOnly_ProtoFact]
      exact List.all_congr_mem fun q _ => GTermPattern.passes_noDestructor q
  | _ => exact GTermPattern.passes_noDestructor _

theorem passes_wellFormed (F : GFactPattern Sig) : F.passes .wellFormed = F.wellFormed := by
  cases F with
  | ProtoFact s args =>
      simp only [passes_ProtoFact, ShapeTest.wellFormed_fact, wellFormed]
      congr 1
      exact List.all_congr_mem fun q _ => GTermPattern.passes_wellFormed q
  | _ => exact GTermPattern.passes_wellFormed _

end GFactPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GFact
export Tamalean.Spec.GFactPattern (passes)
end GFact

namespace GActionPattern

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

/-- The action's symbol at its number of arguments, and every argument, pass the test. -/
def passes (P : ShapeTest Sig) : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.passes P
  | .ProtoAction a args => P.action a args.length && args.all (GTermPattern.passes P)

variable {P Q : ShapeTest Sig}

@[simp] theorem passes_Fresh (t : Sig.GTermPattern) : passes P (Fresh t) = t.passes P := rfl
@[simp] theorem passes_K (t : Sig.GTermPattern) : passes P (K t) = t.passes P := rfl
@[simp] theorem passes_KU (t : Sig.GTermPattern) : passes P (KU t) = t.passes P := rfl
@[simp] theorem passes_ProtoAction (a : Sig.ActionSym) (args : List Sig.GTermPattern) :
    passes P (ProtoAction a args) = (P.action a args.length && args.all (GTermPattern.passes P)) :=
  rfl

theorem passes_inf (A : GActionPattern Sig) : A.passes (P.inf Q) = (A.passes P && A.passes Q) := by
  cases A with
  | ProtoAction a args =>
      simp only [passes_ProtoAction, ShapeTest.inf_action]
      rw [List.all_eq_and fun q _ => GTermPattern.passes_inf q]
      cases P.action a args.length <;> cases Q.action a args.length <;> simp
  | _ => exact GTermPattern.passes_inf _

variable [Destructors Sig.toGTermSignature] in
theorem passes_noDestructor (A : GActionPattern Sig) :
    A.passes .noDestructor = A.constructorOnly := by
  cases A with
  | ProtoAction a args =>
      simp only [passes_ProtoAction, ShapeTest.noDestructor_action, Bool.true_and,
        constructorOnly_ProtoAction]
      exact List.all_congr_mem fun q _ => GTermPattern.passes_noDestructor q
  | _ => exact GTermPattern.passes_noDestructor _

theorem passes_wellFormed (A : GActionPattern Sig) : A.passes .wellFormed = A.wellFormed := by
  cases A with
  | ProtoAction a args =>
      simp only [passes_ProtoAction, ShapeTest.wellFormed_action, wellFormed]
      congr 1
      exact List.all_congr_mem fun q _ => GTermPattern.passes_wellFormed q
  | _ => exact GTermPattern.passes_wellFormed _

end GActionPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GAction
export Tamalean.Spec.GActionPattern (passes)
end GAction

namespace GTermCondition

/-- The condition's pattern passes the test. -/
def passes (P : ShapeTest Sig) : GTermCondition Sig.toGTermSignature → Bool
  | .isFresh t | .isConst t => t.passes P

variable {P Q : ShapeTest Sig}

theorem passes_inf (c : GTermCondition Sig.toGTermSignature) :
    c.passes (P.inf Q) = (c.passes P && c.passes Q) := by
  cases c <;> exact GTermPattern.passes_inf _

variable [Destructors Sig.toGTermSignature] in
theorem passes_noDestructor (c : GTermCondition Sig.toGTermSignature) :
    c.passes .noDestructor = c.constructorOnly := by
  cases c <;> exact GTermPattern.passes_noDestructor _

theorem passes_wellFormed (c : GTermCondition Sig.toGTermSignature) :
    c.passes .wellFormed = c.wellFormed := by
  cases c <;> exact GTermPattern.passes_wellFormed _

end GTermCondition

/-! ## Formulas and rules -/

/-- Every action and every term of the formula passes the test. -/
def TraceFormula.passes (P : ShapeTest Sig) : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.passes P
  | .mEq a b => a.passes P && b.passes P
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.passes P
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.passes P && ψ.passes P

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- Every action and every term of the formula passes the test. -/
def NNFFormula.passes (P : ShapeTest Sig) : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ a => a.toTrace.passes P
  | .and a b | .or a b => a.passes P && b.passes P
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.passes P

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature}

/-- **The rule passes the test**: its premises, actions, conclusions and side conditions. -/
def GProtocolRule.passes (P : ShapeTest Sig) (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all (GFactPattern.passes P) && rule.actions.all (GActionPattern.passes P) &&
    rule.conclusions.all (GFactPattern.passes P) &&
    rule.sideConditions.all (GTermCondition.passes P)

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature}
section Bridges
variable {P Q : ShapeTest Sig}

theorem TraceFormula.passes_inf : ∀ φ : TraceFormula Sig,
    φ.passes (P.inf Q) = (φ.passes P && φ.passes Q)
  | .tt | .ff | .tLt _ _ | .tEq _ _ => rfl
  | .action A _ => GActionPattern.passes_inf A
  | .mEq a b => by
      simp only [TraceFormula.passes, GTermPattern.passes_inf]
      cases a.passes P <;> cases a.passes Q <;> simp
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => TraceFormula.passes_inf φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [TraceFormula.passes, TraceFormula.passes_inf φ, TraceFormula.passes_inf ψ]
      cases φ.passes P <;> cases φ.passes Q <;> simp

end Bridges
end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}
section Bridges

variable {P Q : ShapeTest Sig}

theorem NNFFormula.passes_inf : ∀ φ : NNFFormula Sig,
    φ.passes (P.inf Q) = (φ.passes P && φ.passes Q)
  | .tt | .ff => rfl
  | .atom _ a => TraceFormula.passes_inf _
  | .and a b | .or a b => by
      simp only [NNFFormula.passes, NNFFormula.passes_inf a, NNFFormula.passes_inf b]
      cases a.passes P <;> cases a.passes Q <;> simp
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => NNFFormula.passes_inf b

end Bridges
end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature}
section Bridges
variable {P Q : ShapeTest Sig}

variable [Destructors Sig.toGTermSignature] in
theorem TraceFormula.passes_noDestructor : ∀ φ : TraceFormula Sig,
    φ.passes .noDestructor = φ.constructorOnly
  | .tt | .ff | .tLt _ _ | .tEq _ _ => rfl
  | .action A _ => GActionPattern.passes_noDestructor A
  | .mEq a b => by
      simp only [TraceFormula.passes, TraceFormula.constructorOnly,
        GTermPattern.passes_noDestructor]
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => TraceFormula.passes_noDestructor φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [TraceFormula.passes, TraceFormula.constructorOnly,
        TraceFormula.passes_noDestructor φ, TraceFormula.passes_noDestructor ψ]

end Bridges
end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}
section Bridges

variable {P Q : ShapeTest Sig}

variable [Destructors Sig.toGTermSignature] in
theorem NNFFormula.passes_noDestructor : ∀ φ : NNFFormula Sig,
    φ.passes .noDestructor = φ.constructorOnly
  | .tt | .ff => rfl
  | .atom _ a => TraceFormula.passes_noDestructor _
  | .and a b | .or a b => by
      simp only [NNFFormula.passes, NNFFormula.constructorOnly, NNFFormula.passes_noDestructor a,
        NNFFormula.passes_noDestructor b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => NNFFormula.passes_noDestructor b

end Bridges
end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature}
section Bridges
variable {P Q : ShapeTest Sig}

theorem TraceFormula.passes_wellFormed : ∀ φ : TraceFormula Sig,
    φ.passes .wellFormed = φ.wellFormed
  | .tt | .ff | .tLt _ _ | .tEq _ _ => rfl
  | .action A _ => GActionPattern.passes_wellFormed A
  | .mEq a b => by
      simp only [TraceFormula.passes, TraceFormula.wellFormed, GTermPattern.passes_wellFormed]
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => TraceFormula.passes_wellFormed φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [TraceFormula.passes, TraceFormula.wellFormed, TraceFormula.passes_wellFormed φ,
        TraceFormula.passes_wellFormed ψ]

end Bridges
end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}
section Bridges

variable {P Q : ShapeTest Sig}

theorem NNFFormula.passes_wellFormed : ∀ φ : NNFFormula Sig,
    φ.passes .wellFormed = φ.wellFormed
  | .tt | .ff => rfl
  | .atom _ a => TraceFormula.passes_wellFormed _
  | .and a b | .or a b => by
      simp only [NNFFormula.passes, NNFFormula.wellFormed, NNFFormula.passes_wellFormed a,
        NNFFormula.passes_wellFormed b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => NNFFormula.passes_wellFormed b

end Bridges
end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature}
section Bridges
variable {P Q : ShapeTest Sig}

theorem GProtocolRule.passes_inf (rule : GProtocolRule Sig) :
    rule.passes (P.inf Q) = (rule.passes P && rule.passes Q) := by
  simp only [GProtocolRule.passes]
  rw [List.all_eq_and fun F _ => GFactPattern.passes_inf F,
    List.all_eq_and fun A _ => GActionPattern.passes_inf A,
    List.all_eq_and (l := rule.conclusions) fun F _ => GFactPattern.passes_inf F,
    List.all_eq_and fun c _ => GTermCondition.passes_inf c]
  simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

variable [Destructors Sig.toGTermSignature] in
/-- **A rule passes the test of destructors** when its facts and actions apply none
(`GProtocolRule.constructorOnly`), nor its side conditions. -/
theorem GProtocolRule.passes_noDestructor (rule : GProtocolRule Sig) :
    rule.passes .noDestructor =
      (rule.constructorOnly && rule.sideConditions.all GTermCondition.constructorOnly) := by
  simp only [GProtocolRule.passes, GProtocolRule.constructorOnly]
  rw [List.all_congr_mem fun F _ => GFactPattern.passes_noDestructor F,
    List.all_congr_mem fun A _ => GActionPattern.passes_noDestructor A,
    List.all_congr_mem (l := rule.conclusions) fun F _ => GFactPattern.passes_noDestructor F,
    List.all_congr_mem fun c _ => GTermCondition.passes_noDestructor c]

theorem GProtocolRule.passes_wellFormed (rule : GProtocolRule Sig) :
    rule.passes .wellFormed = rule.wellFormed := by
  simp only [GProtocolRule.passes, GProtocolRule.wellFormed]
  rw [List.all_congr_mem fun F _ => GFactPattern.passes_wellFormed F,
    List.all_congr_mem fun A _ => GActionPattern.passes_wellFormed A,
    List.all_congr_mem (l := rule.conclusions) fun F _ => GFactPattern.passes_wellFormed F,
    List.all_congr_mem fun c _ => GTermCondition.passes_wellFormed c]

/-- **A valid rule is well formed** (`GProtocolRule.wellFormed_of_valid`). -/
theorem GLawfulProtocolRule.passes_wellFormed (lr : GLawfulProtocolRule Sig) :
    lr.rule.passes .wellFormed = true :=
  (GProtocolRule.passes_wellFormed _).trans (GProtocolRule.wellFormed_of_valid lr.valid)

end Bridges
end Tamalean.Spec
