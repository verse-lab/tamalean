module

public import Tamalean
meta import Tamalean

/-!
# Normal construction per layer

Over the union of Diffie–Hellman and xor (`RTheory.join`), `exp(a ⊕ b, one)` normalizes to
`a ⊕ b`.  A construction at `exp` that concludes it is on the layer of the two theories'
symbols together, so normal construction there keeps it; per layer it concludes a term off
Diffie–Hellman's layer, so normal construction per layer (`layeredCriterion`) rules it out.  The
model declares xor's two symbols as free functions (`xx`, `zz`), since the frontend reads one
equational builtin, and the test builds the union's carrier itself.

With one theory the criterion is normal construction (`layeredCriterion_single`), as the
Diffie–Hellman model's requirements, read per layer (`toLayers`), show.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NormalConstructionLayers

open Tamalean.Metatheory Tamalean.Engine

tamarin_theory DhXor
builtins: diffie-hellman
functions: xx/2, zz/0
rule Gen: [Fr(~n)] --[Secret(~n)]-> []
end

open DhXor

/-- Diffie–Hellman with the model's symbols. -/
abbrev D : RTheory protocolSig.toGTermSignature :=
  Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols

/-- xor at the declared symbols `xx` and `zz`. -/
abbrev X : RTheory protocolSig.toGTermSignature :=
  Tamalean.Metatheory.Theories.Xor.rtheory (TSig := protocolSig.toGTermSignature) Fun.xx Fun.zz

theorem DX_disjoint : D.Disjoint X := GTermSignature.forall_of_funSymbols (by decide +kernel)

/-- **The union's carrier.** -/
abbrev T : GTheory protocolSig :=
  GTheory.ofRTheory (RTheory.join D X DX_disjoint
    (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable theorySymbols)
    (Tamalean.Metatheory.Theories.Xor.rtheory_composable _ _))

/-- Diffie–Hellman's symbols are theory `0`, xor's theory `1`. -/
def own (f : protocolSig.FunSym) : Option Nat :=
  if f ∈ [Fun.exp, Fun.mult, Fun.inv, Fun.one, Fun.DH_neutral] then some 0
  else if f ∈ [Fun.xx, Fun.zz] then some 1
  else none

def a : protocolSig.GTerm := .fresh 0
def b : protocolSig.GTerm := .fresh 1

/-- The arguments `a ⊕ b` and `one`. -/
def σ : protocolSig.TermValuation := fun x =>
  [(GTerm.func Fun.xx [a, b] : protocolSig.GTerm), GTerm.func Fun.one []].getD x.val
    (.const "undef")

/-- `ku_exp` at `a ⊕ b` and `one`, over the union's carrier. -/
def step : GStep protocolSig := ⟨AttackerRules.kuApply protocolSig Fun.exp (by decide), σ, T⟩

/-- It concludes `a ⊕ b`. -/
theorem conclusion :
    T.normTerm (.func Fun.exp (constructionArgs σ Fun.exp)) = .func Fun.xx [a, b] := by
  decide +kernel

/-- **Normal construction on the joint layer keeps the step**: `a ⊕ b` is on it. -/
theorem joint : NormalConstruction (ownedBy own) step := by
  intro g _ hr t ht
  obtain rfl : g = Fun.exp := (kuApplyRule_inj hr).symm
  rw [construction_mem_conclusion hr, GFact.KU.injEq] at ht
  subst ht
  change onLayer (ownedBy own) (T.normTerm (.func Fun.exp (constructionArgs σ Fun.exp))) = true
  rw [conclusion]
  rfl

/-- **Normal construction per layer rules it out**: `a ⊕ b` is off Diffie–Hellman's layer. -/
theorem not_layered : ¬ LayeredConstruction own step := by
  intro h
  have := h Fun.exp 0 rfl rfl _ ((construction_mem_conclusion rfl).mpr rfl)
  change onLayer (layerOf own 0) (T.normTerm (.func Fun.exp (constructionArgs σ Fun.exp))) = true
    at this
  rw [conclusion] at this
  cases this

/-- On a trace, the criterion per layer rejects it, and normal construction on the joint layer
accepts it. -/
example : ¬ layeredCriterion own [step] ∧ normalConstructionCriterion (ownedBy own) [step] :=
  ⟨fun h => not_layered (h step (by simp)), fun st hst => by
    rw [List.mem_singleton.mp hst]; exact joint⟩

/-- **With one theory, normal construction per layer is normal construction**: the
Diffie–Hellman model's requirements, read per layer. -/
example : (layeredConstruction registry registryNormalConstruction.toLayers).criterion =
    (normalConstruction registry registryNormalConstruction).criterion :=
  layeredCriterion_single _

end Tamalean.Test.Redundancy.NormalConstructionLayers
