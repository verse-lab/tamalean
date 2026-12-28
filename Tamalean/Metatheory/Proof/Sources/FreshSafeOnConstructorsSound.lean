module

public import Tamalean.Engine.Proof.Sources.FreshSafeOnConstructors
import Tamalean.Metatheory.Theory.RTheoryFreshSound
import Tamalean.Metatheory.Normalized.ConstructorLaws
import Tamalean.Metatheory.Proof.Sources.AtomicSourcesSound
public import Tamalean.Metatheory.Normalized.DestructorFreeSound
public import Mathlib.Data.List.GetD

/-!
# Freshness on constructors: the proofs

The conditional freshness law, from the unconditional one and for rewrite carriers.  The code
they are about is in `FreshSafeOnConstructors.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

/-! ## §1 The predicate and its two providers -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

namespace GTheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

At a head carrying no rule of the layer, `destrTop R D` *is* `R.top` (`destrTop_of_none`), so the
base theory's freshness law transfers verbatim; at the head of a ground equation (`verify`) the
result is `R.top`'s, or the equation's right-hand side, a public constant or a nullary
application, which is no fresh name. -/

namespace GTheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The migration target.**  Folding a model's equations into a base theory keeps the
constructor-head freshness law, provided the base has it and every rule a *constructor* carries
is a ground equation (`verify`) — one `decide` per model. -/
theorem withDestructors_freshSafeOnConstructors
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hbase : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      ∀ args : List Sig.GTerm, ¬ (R.top f args).IsFresh)
    (hground : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      (D.ruleFor f).all (fun r => GRewriteRule.publicGround r.rhs) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).FreshSafeOnConstructors :=
  GTheory.ofRTheory_freshSafeOnConstructors _ fun f hf args => by
    show ¬ (destrTop R D f args).IsFresh
    cases hr : D.ruleFor f with
    | none =>
        rw [destrTop_of_none R D hr]
        exact hbase f hf args
    | some r =>
        have hg := hground f hf
        rw [hr] at hg
        simp only [Option.all_some] at hg
        cases hm : dmatchList r.args args [] with
        | none =>
            rw [destrTop_of_nomatch R D hr hm]
            exact hbase f hf args
        | some σ =>
            rw [destrTop_of_match R D hr hm]
            rcases GRewriteRule.publicGround_cases hg with ⟨s, hs⟩ | ⟨c, hc'⟩
            · rw [hs]; exact fun h => h
            · rw [hc']; exact fun h => h

end GTheory

namespace GRuleRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The registry-level phrasing for a model whose carrier is a base theory that never normalizes
a constructor's application to a fresh name, with the model's own `equations:` on top, ground
equations included.  `hT` is `rfl` for a frontend-generated model. -/
theorem freshSafeOnConstructors_of_destructors {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {R : RTheory Sig.toGTermSignature} {D : DestructorRules Sig.toGTermSignature}
    {hc : R.Composable} {hd : D.DisjointFrom R}
    (hT : registry.theory = GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
    (hbase : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      ∀ args : List Sig.GTerm, ¬ (R.top f args).IsFresh)
    (hground : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      (D.ruleFor f).all (fun r => GRewriteRule.publicGround r.rhs) = true) :
    registry.theory.FreshSafeOnConstructors :=
  hT ▸ GTheory.withDestructors_freshSafeOnConstructors R D hc hd hbase hground

end GRuleRegistry

end Tamalean.Engine
