module

public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
public import Tamalean.Metatheory.Proof.Checker.RedundancyNormal
import Tamalean.Metatheory.Proof.Sources.Deduction

/-!
# Where the attacker's knowledge comes from, when the theory cancels

The walk of the bridge to the split attacker with destructor constructions
(`DestructorConstructions.walk`) descends a destructor equation through the terms the attacker built
himself.  At an argument-wise constructor `f` he knows `f(b₁, …, bₙ)` without having received it (no
`KD`), and needs to know the arguments (`DestructorConstructions.KUOrigin`).  Without cancellation
the construction at `f` is the only way to the `KU` (`KUOrigin.of_roots`).  Under xor or
Diffie-Hellman it is not: a construction at a symbol of the theory may cancel down to `f(b₁, …,
bₙ)`, as `x ⊕ (x ⊕ <a, b>)` does to a pair.

Then the deconstruction route of the normal-construction criterion
(`Proof/Checker/RedundancyNormal.lean`) gives the other half of `KUOrigin`: the last step that
made `f(b₁, …, bₙ)` known was

* a construction at `f` itself (the carrier keeps every other constructor's root off the theory's
  layer, `GTheory.OffLayerRoots`), whose premises are the arguments; or
* a construction at a symbol of the theory, and `f(b₁, …, bₙ)`, off the layer, is a layer atom of
  one of its arguments (`GTheory.LayerAtomsLaw`).  Following the arguments back either reaches a
  `coerce` of a received term: the theory's deconstruction rules (`d_xor`, `d_exp`) replay the
  constructions as deconstructions (`kdRoute_runs`) and give the `KD`; or the term was known
  before (`kdRoute_none`), and an earlier step made it known.

The route's steps have no linear facts and log nothing.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- A step without linear premises or conclusions keeps the linear facts. -/
theorem GTransition.linear_eq_of_noLinear {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hp : filterLinear st.premise = 0)
    (hc : filterLinear st.conclusion = 0) : s'.linear = s.linear := by
  cases h with
  | mk _ frame _ _ _ _ => simp [hp, hc]

/-- Steps without linear premises or conclusions keep the linear facts. -/
theorem GSteps.linear_eq_of_noLinear {t t' : GState Sig} {D : GDetailedTrace Sig}
    (h : GSteps registry t D t') :
    (∀ st ∈ D, filterLinear st.premise = 0 ∧ filterLinear st.conclusion = 0) →
      t'.linear = t.linear := by
  induction h with
  | refl => intro _; rfl
  | ext _ hlast ih =>
      intro hD
      have hst := hD _ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [hlast.linear_eq_of_noLinear hst.1 hst.2,
        ih fun st hst' => hD st (List.mem_append_left _ hst')]

namespace DestructorConstructions

/-- **Where the knowledge of an argument-wise application comes from, under a theory whose
constructions cancel**, read off the steps before: its arguments are known, or a deconstruction
route of the theory runs from any state with the reached state's facts to its `KD`, with steps
that log nothing. -/
private theorem kuOrigin_route (hn : NormalConstruction.Requirements registry)
    {f : Sig.FunSym} {bs : List Sig.GTerm} (hfa : registry.theory.argwise f = true) :
    ∀ {pre : GDetailedTrace Sig} {s : GState Sig}, GSteps registry initialState pre s →
      GFact.KU (.func f bs) ∈ s.persistent → GFact.KD (.func f bs) ∉ s.persistent →
      (∀ b ∈ bs, GFact.KU b ∈ s.persistent) ∨
        ∃ D : GDetailedTrace Sig, (∀ t : GState Sig, s.persistent ⊆ t.persistent →
          ∃ t', GSteps registry t D t' ∧ t.Le t' ∧ GFact.KD (.func f bs) ∈ t'.persistent) ∧
          ∀ st ∈ D, ∃ g i hg σ, st = kdTheoryStep registry g i hg σ := by
  obtain ⟨axioms, ps, thys, hs⟩ := hn.split
  have hfT : hn.inT f = false := by
    cases h : hn.inT f with
    | false => rfl
    | true => rw [hn.not_argwise h] at hfa; cases hfa
  have hwu : GTerm.func f bs ∈ layerAtoms hn.inT (.func f bs) := by
    rw [layerAtoms_of_onLayer (show onLayer hn.inT (.func f bs) = false from hfT)]
    exact List.mem_singleton_self _
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro s hpre hu; rw [hpre.nil_inv] at hu; simp at hu
  | append_singleton dt ra ih =>
      intro s hpre hu hkd
      obtain ⟨s₁, hdt, hra⟩ := hpre.snoc_inv
      have hth : ra.theory = registry.theory := hra.theory_eq
      by_cases h₁ : GFact.KU (.func f bs) ∈ s₁.persistent
      · -- known before: from the steps before
        rcases ih hdt h₁ (fun h => hkd (hra.persistent_subset h)) with hargs | ⟨D, hrun, hD⟩
        · exact .inl fun b hb => hra.persistent_subset (hargs b hb)
        · exact .inr ⟨D, fun t ht => hrun t fun _ hx => ht (hra.persistent_subset hx), hD⟩
      have hc : GFact.KU (.func f bs) ∈ ra.conclusion := by
        rcases hra.persistent_origin hu with h | h
        · exact absurd h h₁
        · exact h
      rcases ku_producer hs hra.rule_mem hc with hco | hp | hgf | ⟨g, hgd, hr⟩
      · -- `coerce`: its `KD` premise was known, so the `KD` is
        exfalso
        have hc' := (coerce_mem_conclusion hco).mp hc
        rw [GFact.KU.injEq] at hc'
        have := hra.persistent_premise (coerce_mem_premise hco) rfl
        rw [← hc'] at this
        exact hkd (hra.persistent_subset this)
      · -- `pub` concludes a constant
        exfalso
        have := AttackerRules.pub_concludes_const (dt := [ra]) (p := 0) (by simp) hp hc hra.side
        simp [GTerm.IsConst] at this
      · -- `gen_fresh` concludes a fresh name
        exfalso
        have hFr := AttackerRules.genFresh_consumes_fresh (dt := [ra]) (p := 0) (by simp) hgf hc
        have hFrs : GFact.Fr (.func f bs) ∈ s₁ :=
          hra.premise_avail _ (Multiset.mem_of_mem_filter hFr)
        have := reachable_Fr_isFresh registry hn.payload (dt := dt) (i := dt.length)
          (by rwa [List.take_length]) hFrs
        simp [GTerm.IsFresh] at this
      · have hcj := (construction_mem_conclusion hr).mp hc
        rw [hth, GFact.KU.injEq] at hcj
        cases hgT : hn.inT g with
        | false =>
            -- a construction off the theory: at `f` itself, from its arguments
            left
            have hgf : g = f := (hn.roots g hgd hgT _).2 f hfa bs hcj.symm
            rw [hgf] at hr hcj
            rw [registry.theory.argwise_sound f hfa, GTerm.func.injEq] at hcj
            intro b hb
            rw [hcj.2, List.mem_map] at hb
            obtain ⟨v, hv, rfl⟩ := hb
            simp only [constructionArgs, List.mem_map, List.mem_range] at hv
            obtain ⟨k, hk, rfl⟩ := hv
            have := construction_mem_premise hr hk
            rw [hth] at this
            exact hra.persistent_subset (hra.persistent_premise this rfl)
        | true =>
            -- a construction at a symbol of the theory: the route through its arguments
            right
            have hco : ra.lawfulRule ≠ AttackerRules.coerce Sig := by
              intro heq; rw [heq] at hr; exact coerce_not_construction hr
            have hlay : GTerm.func f bs ∈
                layerAtoms hn.inT (registry.theory.normTerm
                  (.func g (constructionArgs ra.valuation g))) := by
              rw [← hcj]; exact hwu
            obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
              (firstArg_isSome (registry := registry) (hn.layer g hgT _ _ hlay))
            obtain ⟨hik, hwi⟩ := firstArg_spec hi
            have hKUi : GFact.KU (registry.theory.normTerm (ra.valuation ⟨i⟩)) ∈
                s₁.persistent := by
              have := construction_mem_premise hr hik
              rw [hth] at this
              exact hra.persistent_premise this rfl
            cases hD' : kdRoute registry hn.inT (.func f bs) dt
                (registry.theory.normTerm (ra.valuation ⟨i⟩)) with
            | none => exact absurd (kdRoute_none hn hdt hKUi hwi hD') h₁
            | some D' =>
                have hD'' : kdRouteRev registry hn.inT (.func f bs) dt.reverse
                    (registry.theory.normTerm (ra.valuation ⟨i⟩)) = some D' := hD'
                have hroute : kdRoute registry hn.inT (.func f bs) (dt ++ [ra]) (.func f bs) =
                    some (D' ++ [kdTheoryStep registry g i hgd ra.valuation]) := by
                  rw [kdRoute_snoc]
                  simp only [kdRouteRev, hc, hco, theoryConstruction?_eq_some.mpr ⟨hgT, hr⟩, hgd,
                    hi, hD'', ↓reduceIte, ↓reduceDIte, Option.map_some]
                exact ⟨_, fun t ht => kdRoute_runs hn hpre hroute t ht,
                  kdRouteRev_steps registry hn.inT _ _ _ _ hroute⟩

/-- **Under a theory whose constructions cancel, the attacker's knowledge comes from the
constructions or from the theory's deconstructions** (`KUOrigin`), for a registry meeting the
normal-construction criterion's requirements (`NormalConstruction.Requirements`, which the
frontend emits for the models over xor and Diffie-Hellman): the knowledge of an argument-wise
application he has not received came from the construction at its head, or the theory's
deconstruction rules, replaying the cancelling constructions, give its `KD`. -/
theorem KUOrigin.of_normalConstruction (hn : NormalConstruction.Requirements registry) :
    KUOrigin registry := by
  intro pre s hpre f bs _ hfa hku hkd
  rcases kuOrigin_route hn hfa hpre hku hkd with hargs | ⟨D, hrun, hD⟩
  · exact .inl hargs
  · obtain ⟨t', hsteps, hle, hkd'⟩ := hrun s fun _ h => h
    have hlab : ∀ st ∈ D, filterLinear st.premise = 0 ∧ filterLinear st.conclusion = 0 ∧
        st.label = 0 := by
      intro st hst
      obtain ⟨g, i, hg, σ, rfl⟩ := hD st hst
      refine ⟨kdTheoryStep_noLinear, ?_, kdTheoryStep_label⟩
      exact Multiset.filter_eq_nil.mpr fun F hF => by
        rw [kdTheoryStep_conclusion.mp hF]; simp
    refine .inr ⟨D, t', hsteps,
      hsteps.linear_eq_of_noLinear fun st hst => ⟨(hlab st hst).1, (hlab st hst).2.1⟩,
      hle.2, hkd', ?_⟩
    intro st hst a ha
    rw [(hlab st hst).2.2] at ha
    simp at ha

end DestructorConstructions

end Tamalean.Metatheory
