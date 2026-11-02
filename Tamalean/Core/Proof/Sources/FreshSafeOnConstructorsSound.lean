module

public import Tamalean.Engine.Proof.Sources.FreshSafeOnConstructors
import Tamalean.Core.Theory.RTheoryFreshSound
import Tamalean.Core.Normalized.ConstructorLaws
import Tamalean.Core.Proof.Sources.AtomicSourcesSound
public import Tamalean.Core.Normalized.DestructorFreeSound
public import Mathlib.Data.List.GetD

/-!
# Freshness on constructors: the proofs

The conditional freshness law, from the unconditional one and for rewrite carriers.  The code
they are about is in `FreshSafeOnConstructors.lean`.
-/

public section

namespace Tamalean.Core

open Tamalean.Core.Normalization

/-! ## §1 The predicate and its two providers -/

namespace GTheory

variable {Sig : GProtocolSignature}

/-- The unconditional law implies the conditional one. -/
theorem FreshSafe.freshSafeOnConstructors {T : GTheory Sig} (h : T.FreshSafe) :
    T.FreshSafeOnConstructors := fun f _ args => h f args

/-- **The conditional law for a rewrite carrier**, read off the normalizing constructor:
`norm top` applies `top` at the head, so it is enough that `top` is never fresh there. -/
theorem ofRTheory_freshSafeOnConstructors (R : RTheory Sig.toGTermSignature)
    (h : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      ∀ args : List Sig.GTerm, ¬ (R.top f args).IsFresh) :
    (GTheory.ofRTheory R).FreshSafeOnConstructors := by
  intro f hf args
  show ¬ ((norm R.top) (.func f args)).IsFresh
  rw [norm_func]
  exact h f hf _

end GTheory

/-! ## §2 The destructor-layer carrier

At a head carrying no destructor rule, `destrTop R D` *is* `R.top`
(`destrTop_of_none`), so the base theory's freshness law transfers verbatim. -/

namespace GTheory

variable {Sig : GProtocolSignature}

/-- **The migration target.**  Folding a model's destructor equations into a base theory
keeps the constructor-head freshness law, provided the base has it and no *constructor*
carries a destructor rule — one `decide` per model. -/
theorem withDestructors_freshSafeOnConstructors
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hbase : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      ∀ args : List Sig.GTerm, ¬ (R.top f args).IsFresh)
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).FreshSafeOnConstructors :=
  GTheory.ofRTheory_freshSafeOnConstructors _ fun f hf args => by
    show ¬ (destrTop R D f args).IsFresh
    rw [destrTop_of_none R D (hnone f hf)]
    exact hbase f hf args

/-- **The instance an AC model is**: an AC base (`RTheory.ofAC`, multiset union for example)
with the model's own destructor equations layered on top.  `AC.acTop_not_fresh` gives the
base law at *every* head, so only the `decide`-able `hnone` is left. -/
theorem withDestructors_ofAC_freshSafeOnConstructors
    (A : AC.ACSpec Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : (RTheory.ofAC A).Composable) (hd : D.DisjointFrom (RTheory.ofAC A))
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    (GTheory.ofRTheory
      (RTheory.withDestructors (RTheory.ofAC A) D hc hd)).FreshSafeOnConstructors :=
  withDestructors_freshSafeOnConstructors _ _ _ _
    (fun f _ args => AC.acTop_not_fresh A f args) hnone

end GTheory

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

/-- The registry-level phrasing for a model whose carrier is "an AC builtin plus the
model's own `equations:`".  `hT` is `rfl` for a frontend-generated model. -/
theorem freshSafeOnConstructors_of_ofAC_destructors {registry : GRuleRegistry Sig}
    {A : AC.ACSpec Sig.toGTermSignature} {D : DestructorRules Sig.toGTermSignature}
    {hc : (RTheory.ofAC A).Composable} {hd : D.DisjointFrom (RTheory.ofAC A)}
    (hT : registry.theory
      = GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC A) D hc hd))
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    registry.theory.FreshSafeOnConstructors :=
  hT ▸ GTheory.withDestructors_ofAC_freshSafeOnConstructors A D hc hd hnone

end GRuleRegistry

end Tamalean.Core
