module

import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.Invariant.Shape
public import Tamalean.Metatheory.Search.Invariant.Unifiers
public import Tamalean.Engine.Search.SolvedCheck
public import Tamalean.Metatheory.Search.SolvedFormSound

/-!
# Facts every solution of a leaf's equations makes one are one after its definitions

At a leaf that passes the solved check's condition on equations, two facts to which every
solution of the leaf's equations gives one normal form (`Search.FactsUnified`) have one normal form
after the definitions, under every valuation (`SolvedForm.unifies_resolve`).  Over a carrier that
commutes with every constructor (`TermFacts.constructorsNormal`), two facts without destructors
with one normal form under every valuation are one fact (`GFactPattern.eq_of_evalT_eq`), so such
facts of a leaf that passes the shape tests are one pattern after its definitions
(`SolvedForm.resFact_eq_of_factsUnified`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The facts of a leaf, after its definitions -/

/-- A fact that passes the scope's tests applies no destructor. -/
theorem _root_.Tamalean.Spec.GFactPattern.constructorOnly_of_scope {F : GFactPattern Sig}
    (h : F.passes ShapeTest.scope = true) : F.constructorOnly = true := by
  cases F with
  | ProtoFact s args =>
      simp only [GFactPattern.passes, Bool.and_eq_true, List.all_eq_true] at h
      simp only [GFact.constructorOnly, List.all_eq_true]
      exact fun a ha => GTermPattern.constructorOnly_of_scope (h.2 a ha)
  | _ => exact GTermPattern.constructorOnly_of_scope h

/-- **A fact that passes the scope's tests, after the definitions of a context that passes them,
applies no destructor.** -/
theorem resFact_constructorOnly {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {cert : Certificate Sig} (hsh : Passes ShapeTest.scope ctx) {F : GFactPattern Sig}
    (hF : F.passes ShapeTest.scope = true) :
    ((View.of registry (readCtx ctx) cert).resFact F).constructorOnly = true :=
  GFactPattern.constructorOnly_of_scope (GFactPattern.passes_subst
    (fun m => hsh.expand.resolveN registry.theory _ (p := .metaVar m) rfl) F hF)

/-- **At a leaf that passes the condition on equations, two facts to which every solution of the
leaf's equations gives one normal form are one after the leaf's definitions**, over a carrier that
commutes with every constructor, where both pass the scope's tests: they have one normal form
under every valuation (`unifies_resolve`), and two such facts are one
(`GFactPattern.eq_of_evalT_eq`). -/
theorem resFact_eq_of_factsUnified {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {cert : Certificate Sig} (hfacts : TermFacts registry)
    (hsh : Passes ShapeTest.scope ctx)
    (heq : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    {F G : GFactPattern Sig} (hF : F.passes ShapeTest.scope = true)
    (hG : G.passes ShapeTest.scope = true) (hu : FactsUnified registry.theory ctx F G) :
    (View.of registry (readCtx ctx) cert).resFact F =
      (View.of registry (readCtx ctx) cert).resFact G :=
  GFactPattern.eq_of_evalT_eq hfacts.constructorsNormal (resFact_constructorOnly hsh hF)
    (resFact_constructorOnly hsh hG) fun θ => by
      simp only [View.resFact, resolveFact, GFactPattern.evalT_subst]
      exact hu _ (unifies_resolve heq θ)

end Tamalean.Metatheory.Refutation.SolvedForm
