module

public import Tamalean.Metatheory.Search.CollapsedPremise
import Tamalean.Metatheory.Search.LaidKD
import Tamalean.Metatheory.Search.LaidReplay
import Tamalean.Metatheory.Search.VariableWalk
import Tamalean.Metatheory.Search.SteplessSupplied
import Tamalean.Metatheory.Search.VariableCarry
import Tamalean.Metatheory.Search.EquationMoves
import Tamalean.Metatheory.Search.OrderMoves
import Tamalean.Metatheory.Search.EagerMoves
import Tamalean.Metatheory.Search.AttackerMoves
import Tamalean.Metatheory.Normalized.ConstraintNormalSound

/-!
# Deconstruction before construction on the trace read off a leaf, over every carrier

The trace read off a leaf meets deconstruction before construction over a carrier with the
construction's facts (`SolvedLaid.kdAfterKu`, `SolvedLaid.deconstructionFirst`), which read that
normalization commutes with every constructor where they compare a `KU` and a `KD` as the
definitions leave them.  Over every generic carrier that invents no name and has the construction
laws, this file proves the criterion but at fresh names (`SolvedLaid.deconstructionFirst_of_names`):
where the trace meets fresh names, and every step that concludes the `KU` of a fresh name after a
`KD` of it is a `coerce` (`nameCoercedPairB`), it meets the criterion.

* **No `KD` after a `KU` of its term** (`SolvedLaid.kdAfterKu_of_resolved`).  The `KU` is
  observed at a slot, the `KD` concluded by a node at another (`SolvedLaid.ku_observed`,
  `SolvedLaid.kd_concluded`), and the two have one normal form after the definitions
  (`SolvedLaid.normRes_eq_of_ku_kd`), as the ordering moves compare them.  Where no ordering move
  is pending, the leaf orders the `KD` first, or a node at the slot of the `KD` reads the `KD` of
  the logged term (`ltIdx_or_kdPremise_of_kdBeforeKuMoves_nil`), which the move then leaves to the
  conclusion as written.  That node's premise has an edge from an earlier conclusion `KD` of the
  same value, which the `KD` merges put in the class of the later one: no such node is
  (`SolvedLaid.not_kdPremise`).
* **A `KU` after a `KD` of an application at an argument-wise head that is not transparent is a
  `coerce`** (`SolvedLaid.coerce_of_ku_kd_argwise`).  At a leaf without a move, the logged `KU` is
  its own resolution, and the leaf is in normal form (`Ctx.Normal`), so the logged term is its own
  open normal form, which has the head of its value (`normPat_func_of_eval`): the ordering move
  asks for the `coerce` (`coerced_of_kdBeforeKuMoves_nil`).
* **A `KD` of a public name fails fresh names.**

What is left is a `KU` of a fresh name after its `KD`, by a step that is no `coerce`.  Over a
carrier with the construction's facts, the readers of the `KD` pass it on to a `coerce`
(`SolvedLaid.forward`).  Over every carrier, on a trace that replays, of a registry whose rules
conclude only the fresh names of their premises, such a step is a construction at a symbol where
the carrier is not argument-wise, which normalization may collapse to the name
(`Witness.nameCoercedPairB_of_collapse`, `LaidFreshOrigin.lean`): over Diffie–Hellman `ku_exp`
of `exp(~n, c)` and `inv(c)`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Witness
open Tamalean.Engine Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Deconstruction before construction at fresh names**, for an ordered pair of steps: the later
step `b` concludes the `KU` of a fresh name the earlier step `a` concluded the `KD` of only as a
`coerce`.  The part of the criterion's second half (`deconstructionFirstPairB`) at fresh names,
which no gate and no transparent head exempts. -/
@[expose] def nameCoercedPairB (a b : StepView Sig) : Bool :=
  a.conclusions.all fun f => match f with
    | .KD (.fresh n) => !b.conclusions.contains (.KU (.fresh n)) ||
        decide (b.rule = AttackerRules.coerce Sig)
    | _ => true

end Tamalean.Metatheory.Witness

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
  {cert : Certificate Sig}

/-- **An observed `KU` of a context in normal form is read as it stands** (`normNodeTerm`). -/
theorem normNodeTerm_of_toNormal_ku {T : GTheory Sig} {u : Sig.GTermPattern} {s : TimeMetaId}
    (h : (Constraint.formula (.atom true (.action (.KU u) s)) : Constraint Sig).toNormal T =
      .formula (.atom true (.action (.KU u) s))) :
    normNodeTerm T u = u := by
  by_cases hs : T.constructorStructural = true
  · simp [normNodeTerm, hs]
  by_cases ha :
      (Constraint.formula (.atom true (.action (.KU u) s)) : Constraint Sig).argwiseOnly T = true
  · exact normNodeTerm_of_evalNormal T (by
      simpa [Constraint.argwiseOnly, NNFFormula.argwiseOnly, GActionPattern.argwiseOnly] using ha)
  · have ha' :
        (Constraint.formula (.atom true (.action (.KU u) s)) : Constraint Sig).argwiseOnly T =
          false := by simpa using ha
    simp only [Constraint.toNormal, hs, Bool.false_or, ha', Bool.false_eq_true, ↓reduceIte,
      NNFFormula.toNormal, FormulaAtom.toNormal, GActionPattern.normFree,
      GTermPattern.normFree_nil, Constraint.formula.injEq, NNFFormula.atom.injEq,
      FormulaAtom.action.injEq, GAction.KU.injEq, true_and, and_true] at h
    exact h

/-- **An observed `KU` and a conclusion `KD` of the leaf's nodes of one value under the
construction's valuation are one after the definitions in normal form**, as the ordering moves
compare them, on every generic carrier that invents no name and has the construction laws, where
the construction's names are faithful: as for two conclusions `KD`
(`SolvedLaid.normRes_eq_of_kd`). -/
theorem SolvedLaid.normRes_eq_of_ku_kd (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) {u q : Sig.GTermPattern} {s₁ s₂ : TimeMetaId}
    (h₁ : Constraint.formula (.atom true (.action (.KU u) s₁)) ∈ X)
    (h₂ : X.hasConclusion (.KD q) s₂ = true)
    (hval : registry.theory.normTerm (u.eval (valuation registry X)) =
      registry.theory.normTerm (q.eval (valuation registry X))) :
    normNodeTerm registry.theory ((leafView registry X cert).res u) =
      normNodeTerm registry.theory ((leafView registry X cert).res q) := by
  obtain ⟨hw₁, hc₁⟩ := h.ku_arg h₁
  obtain ⟨hw₂, hc₂⟩ := h.kd_arg h₂
  have hopen := h.res_openEq_of_evalT hfaith hw₁ hc₁ hw₂ hc₂ hval
  have hps₁ : (GActionPattern.KU u).passes ShapeTest.scope = true := h.shape _ h₁
  obtain ⟨n, hn, hF⟩ := AttackerMoves.exists_of_hasConclusion h₂
  have hps₂ := Checker.Node.conclusion_passes (h.shape _ hn) hF
  have hco₁ : normNodeTerm registry.theory ((leafView registry X cert).res u) =
      normPat registry.theory ((leafView registry X cert).res u) :=
    normNodeTerm_eq_normPat hK hL (h.shape.expand.resolveN_constructorOnly registry.theory _ hc₁)
      (h.shape.expand.resolveN_wellFormed registry.theory _
        (GTermPattern.wellFormed_of_scope (by simpa using hps₁)))
  have hco₂ : normNodeTerm registry.theory ((leafView registry X cert).res q) =
      normPat registry.theory ((leafView registry X cert).res q) :=
    normNodeTerm_eq_normPat hK hL (h.shape.expand.resolveN_constructorOnly registry.theory _ hc₂)
      (h.shape.expand.resolveN_wellFormed registry.theory _
        (GTermPattern.wellFormed_of_scope (by simpa using hps₂)))
  rw [hco₁, hco₂]
  exact normPat_eq_of_openEq hopen

/-- **Where no ordering is pending, a conclusion `KD` of a node comes before every logging, at
another slot, of the `KU` of a term with its normal form after the definitions, or a node at the
slot of the `KD` reads the `KD` of the logged term**, where the logged term is its own resolution:
the move compares the two in normal form (`kdBeforeKuMoves`), and leaves to the conclusion as
written the ordering at a slot whose node reads the `KD` of the logged term but does not conclude
it. -/
theorem ltIdx_or_kdPremise_of_kdBeforeKuMoves_nil {D : CriteriaData Sig}
    (hen : D.kdBeforeKu = true)
    (h : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = [])
    {u a : Sig.GTermPattern} {i j : TimeMetaId}
    (hc : X.hasConclusion (.KD u) i = true)
    (hj : Constraint.observed (.KU a) j ∈ readCtx X)
    (hra : (Resolved.of registry (readCtx X)).res a = a)
    (hua : (Resolved.of registry (readCtx X)).norm a =
      (Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res u))
    (hij : i ≠ j) :
    Constraint.ltIdx i j ∈ readCtx X ∨ X.hasPremise (.KD a) i = true := by
  cases hnt : nonTransparentHead registry D.transparent a
  · rcases VariableWalk.ltIdx_of_kdBeforeKuMoves_nil_norm hen h hc hj (by rw [hra]; exact hua)
        (by rw [hra]; exact hnt) hij with hlt | hp
    · exact .inl hlt
    · rw [hra] at hp
      exact .inr hp
  · by_cases hlt : Constraint.ltIdx i j ∈ readCtx X
    · exact .inl hlt
    refine .inr ?_
    have hk : ((Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res u),
        u, i, false) ∈ kdRecords (Resolved.of registry (readCtx X)) X :=
      kdRecords_of_conclusion hc
    unfold kdBeforeKuMoves at h
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hemp
      exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
    have hl := List.flatMap_eq_nil_iff.mp h _ (mem_logged_of hj)
    simp only [hra, hnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
    have hn := List.filterMap_eq_nil_iff.mp hl _ hk
    have hc' : (readCtx X).contains (Constraint.ltIdx i j) = false :=
      Bool.eq_false_iff.mpr fun h' => hlt (List.contains_iff_mem.mp h')
    have hij' : (i == j) = false := by simpa using hij
    simp only [← hua, bne_self_eq_false, Bool.false_or, hij', Bool.false_eq_true, ↓reduceIte,
      hc', Bool.and_false, ite_self, Bool.not_false, Bool.true_and] at hn
    split at hn
    · rename_i hmis
      simp only [Bool.and_eq_true] at hmis
      exact hmis.2.2
    · cases hn

/-- **No node reads at a slot the `KD` of a value a node concludes there**, on the trace read off
a leaf whose merges are done, whose chains have ended or were unfolded and whose attacker facts
are explained: the premise has an edge from an earlier conclusion (`SolvedLaid.kd_edge_entry`,
`SolvedLaid.laidEdges_supply`), so two positions of the trace conclude the `KD`, which the `KD`
merge forbids (`SolvedLaid.kd_unique`).  Over every generic carrier that invents no name and has
the construction laws. -/
theorem SolvedLaid.not_kdPremise (h : SolvedLaid registry X cert)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkm : mergePairs (readCtx X) (concludedKD (Resolved.of registry (readCtx X)) X) = [])
    (hu : EdgesUnified registry.theory X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    {D : CriteriaData Sig}
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none)
    {p q : Sig.GTermPattern} {s : TimeMetaId}
    (hc : X.hasConclusion (.KD q) s = true) (hp : X.hasPremise (.KD p) s = true)
    (hval : registry.theory.normTerm (p.eval (valuation registry X)) =
      registry.theory.normTerm (q.eval (valuation registry X))) : False := by
  -- the node that reads the `KD`, at a premise with an edge into it
  obtain ⟨c, hcX, hcp⟩ := List.any_eq_true.mp hp
  cases c with
  | node s' m =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcp
      obtain ⟨rfl, hpm⟩ := hcp
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hpm
      rw [Checker.Node.premises, List.getElem?_map] at hl
      obtain ⟨P, hP, hPe⟩ := Option.map_eq_some_iff.mp hl
      have hpl : m.premise? l = some (.KD p) := by
        simp [Checker.Node.premise?, hP, hPe]
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (h.kd_edge_entry hu hun hexpl hcX hpl)
      have hprem := h.node_premise? hcX hP
      rw [hPe] at hprem
      obtain ⟨hlt, hconc⟩ := h.laidEdges_supply hu hprem he
      obtain ⟨R', st', hst', hmem'⟩ := h.stepRuleAt?_of_conclusion? hconc
      -- the step at the slot concludes the `KD` of the same value
      obtain ⟨n, hn, hF⟩ := AttackerMoves.exists_of_hasConclusion hc
      obtain ⟨st, hst, hag⟩ := h.stepOfNode hn
      obtain ⟨C, hC, hCq⟩ := List.mem_map.mp hF
      have hCv := evalT_of_node (registry := registry) (X := X) (n := n)
        (Checker.Node.mem_params_of_conclusion hC) (fun x hx => hag x hx)
      have hmem : C.evalT registry.theory st.valuation ∈
          conclusionsOf registry.theory n.rule st.valuation :=
        List.mem_map.mpr ⟨C, hC, rfl⟩
      rw [hCv, hCq] at hmem
      simp only [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
        GFact.mapTerms] at hmem hmem'
      rw [hval] at hmem'
      have := h.kd_unique hK hL hfaith hau hm hkm hst' hst hmem' hmem
      omega
  | _ => simp at hcp

/-- **No `KD` after a `KU` of its term on the trace read off a leaf** (the first half of
deconstruction before construction), where no ordering is pending and every logged `KU` is its
own resolution, on every generic carrier that invents no name and has the construction laws: the
`KU` is observed at a slot laid out at its position (`SolvedLaid.ku_observed`), the `KD` concluded
by a node at one laid out at its own (`SolvedLaid.kd_concluded`), of one normal form after the
definitions (`SolvedLaid.normRes_eq_of_ku_kd`); the leaf orders the `KD` first, or a node at its
slot reads the `KD` of the logged term (`ltIdx_or_kdPremise_of_kdBeforeKuMoves_nil`), which no
node does (`SolvedLaid.not_kdPremise`).  Over a carrier with the construction's facts:
`SolvedLaid.kdAfterKu`. -/
theorem SolvedLaid.kdAfterKu_of_resolved (h : SolvedLaid registry X cert)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkm : mergePairs (readCtx X) (concludedKD (Resolved.of registry (readCtx X)) X) = [])
    (hu : EdgesUnified registry.theory X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    {D : CriteriaData Sig}
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none)
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    (hres : ∀ a s, Constraint.observed (.KU a) s ∈ readCtx X →
      (Resolved.of registry (readCtx X)).res a = a)
    (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = []) :
    pairwiseOrderedB kdAfterKuPairB (views registry (laidTrace registry X cert)) = true := by
  have hRes : (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
    rw [Resolved.of_res]; rfl
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  obtain ⟨R₁, st₁, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨R₂, st₂, hj, rfl⟩ := h.view_of_getElem? hb
  simp only [kdAfterKuPairB, List.all_eq_true]
  intro f hf
  cases f with
  | KU t =>
      cases hc : (stepView registry.theory R₂ st₂).conclusions.contains (.KD t)
      · simpa using hc
      · exfalso
        obtain ⟨u, si, hsi, hivi, hvi⟩ := h.ku_observed hK hL hfaith hau hm hkl halone hi hf
        obtain ⟨q, sj, hsj, hivj, hvj⟩ :=
          h.kd_concluded hK hL hfaith hau hm hj (List.contains_iff_mem.mp hc)
        have hobs : Constraint.observed (.KU u) si ∈ readCtx X := Ctx.mem_expand_of_mem hsi rfl
        have hra := hres u si hobs
        have hua : (Resolved.of registry (readCtx X)).norm u =
            (Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res q) := by
          have := h.normRes_eq_of_ku_kd hfaith hK hL hsi hsj (hvi.trans hvj.symm)
          rw [← hRes, hra] at this
          exact this
        have hji : sj ≠ si := by
          rintro rfl
          omega
        rcases ltIdx_or_kdPremise_of_kdBeforeKuMoves_nil hen hmoves hsj hobs hra hua hji with
          hlt | hp
        · have := h.lt_of_ltIdx hlt
          omega
        · exact h.not_kdPremise hK hL hfaith hau hm hkm hu hun hexpl hsj hp (hvi.trans hvj.symm)
  | _ => rfl

/-- **A step of the trace read off a leaf that concludes the `KU` of an application at an
argument-wise head that is not transparent, after another step concluded its `KD`, is a
`coerce`**, where no ordering is pending, every logged `KU` is its own resolution and the leaf is
in normal form, on every generic carrier that invents no name and has the construction laws.  The
`KU` is observed at a slot laid out at the step's position (`SolvedLaid.ku_observed`), of a term
that is its own resolution and its own normal form, as the checker writes the leaf
(`normNodeTerm_of_toNormal_ku`), so of the head of its value (`normPat_func_of_eval`); the `KD` is
concluded by a node at another slot (`SolvedLaid.kd_concluded`), of one normal form after the
definitions (`SolvedLaid.normRes_eq_of_ku_kd`), and the ordering move asks for the `coerce`
(`coerced_of_kdBeforeKuMoves_nil`). -/
theorem SolvedLaid.coerce_of_ku_kd_argwise (h : SolvedLaid registry X cert)
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    (hnorm : Ctx.Normal registry.theory X)
    (hres : ∀ a s, Constraint.observed (.KU a) s ∈ readCtx X →
      (Resolved.of registry (readCtx X)).res a = a)
    {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = [])
    {i j : Nat} {Ri Rj : GLawfulProtocolRule Sig} {sti stj : StepD Sig} (hij : i ≠ j)
    (hi : stepRuleAt? registry (laidTrace registry X cert) i = some (Ri, sti))
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (Rj, stj))
    {f : Sig.FunSym} {args : List Sig.GTerm}
    (hkd : GFact.KD (.func f args) ∈ conclusionsOf registry.theory Ri sti.valuation)
    (hku : GFact.KU (.func f args) ∈ conclusionsOf registry.theory Rj stj.valuation)
    (hf : registry.theory.argwise f = true)
    (htr : transparentB D.transparent (.func f args) = false) :
    Rj = AttackerRules.coerce Sig := by
  have hRes : (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
    rw [Resolved.of_res]; rfl
  obtain ⟨u, sj, hs, hivj, hut⟩ := h.ku_observed hK hL hfaith hau hm hkl halone hj hku
  obtain ⟨q, s', hs', hivs', hqt⟩ := h.kd_concluded hK hL hfaith hau hm hi hkd
  have hobs : Constraint.observed (.KU u) sj ∈ readCtx X := Ctx.mem_expand_of_mem hs rfl
  have hra := hres u sj hobs
  -- the logged term is its own normal form, an application of `f` at the value's arity
  have hps : (GActionPattern.KU u).passes ShapeTest.scope = true := h.shape _ hs
  obtain ⟨huw, huc⟩ := h.ku_arg hs
  have huwf : u.wellFormed = true := GTermPattern.wellFormed_of_scope (by simpa using hps)
  have hnn : normNodeTerm registry.theory u = u := normNodeTerm_of_toNormal_ku (hnorm _ hs)
  have hval : registry.theory.normTerm (u.eval (openNames registry X)) = .func f args := by
    rw [← hut, eval_valuation_leaf, ← Resolved.of_res, hra]
  obtain ⟨qs, hqs, hlen⟩ := normPat_func_of_eval hgen hK hL hfaith huc huwf huw hf hval
  have hu : u = .func f qs := by
    rw [← hnn, normNodeTerm_eq_normPat hK hL huc huwf, hqs]
  have hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx X)).res u) = true := by
    have htr' : (f, args.length) ∉ D.transparent := by
      simpa [transparentB] using htr
    rw [hra, hu]
    simp [nonTransparentHead, hf, hlen, htr']
  have hwa : (Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res u) =
      (Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res q) := by
    have := h.normRes_eq_of_ku_kd hfaith hK hL hs hs' (hut.trans hqt.symm)
    rw [← hRes] at this
    exact this
  have hss : s' ≠ sj := by
    rintro rfl
    exact hij (hivs'.symm.trans hivj)
  obtain ⟨n', hn', hn'r⟩ := coerced_of_kdBeforeKuMoves_nil hen hmoves
    (kdRecords_of_conclusion hs') hobs hwa hnt hss
  obtain ⟨st', hst', -⟩ := h.stepOfNode hn'
  rw [hivj, hj] at hst'
  simp only [Option.some.injEq, Prod.mk.injEq] at hst'
  exact hst'.1.trans hn'r

/-- **Deconstruction before construction on the trace read off a leaf, where it holds at fresh
names** (`nameCoercedPairB`) and the trace meets fresh names, on every generic carrier that
invents no name and has the construction laws, at a leaf in normal form whose merges and
orderings are done, whose chains have ended or were unfolded, whose attacker facts are explained
and whose logged `KU` are their own resolutions.  Its first half holds
(`SolvedLaid.kdAfterKu_of_resolved`); in its second half, a `KU` after a `KD` of one term is a
`coerce` at an application at an argument-wise head that is not transparent
(`SolvedLaid.coerce_of_ku_kd_argwise`), the criterion exempts the other applications, a `KD` of a
public name fails fresh names, and at a fresh name the step is a `coerce` by hypothesis.  Over a
carrier with the construction's facts the hypothesis at fresh names holds too
(`SolvedLaid.deconstructionFirst`). -/
theorem SolvedLaid.deconstructionFirst_of_names (h : SolvedLaid registry X cert)
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkm : mergePairs (readCtx X) (concludedKD (Resolved.of registry (readCtx X)) X) = [])
    (hu : EdgesUnified registry.theory X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    {D : CriteriaData Sig}
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none)
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    (hnorm : Ctx.Normal registry.theory X)
    (hres : ∀ a s, Constraint.observed (.KU a) s ∈ readCtx X →
      (Resolved.of registry (readCtx X)).res a = a)
    (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = [])
    (hfresh : (views registry (laidTrace registry X cert)).all kdHasFreshNameB = true)
    (hnames : pairwiseOrderedB nameCoercedPairB (views registry (laidTrace registry X cert)) =
      true) :
    pairwiseOrderedB (deconstructionFirstPairB D.transparent registry.theory.argwise)
      (views registry (laidTrace registry X cert)) = true := by
  have hfirst := h.kdAfterKu_of_resolved hK hL hfaith hau hm hkm hu hun hexpl hkl halone hres hen
    hmoves
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  have hname := pairwiseOrderedB_getElem? hnames hij ha hb
  have hfa : kdHasFreshNameB a = true := List.all_eq_true.mp hfresh a (List.mem_of_getElem? ha)
  refine deconstructionFirstPairB_of (pairwiseOrderedB_getElem? hfirst hij ha hb)
    fun t hkd hku => ?_
  obtain ⟨Ri, sti, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨Rj, stj, hj, rfl⟩ := h.view_of_getElem? hb
  cases t with
  | metaVar e => exact e.elim
  | fresh n =>
      -- deconstruction before construction at fresh names
      refine .inl ?_
      simp only [nameCoercedPairB, List.all_eq_true] at hname
      have hn : GFact.KU (.fresh n) ∉ (stepView registry.theory Rj stj).conclusions ∨
          (stepView registry.theory Rj stj).rule = AttackerRules.coerce Sig := by
        simpa using hname _ hkd
      exact hn.resolve_left (not_not.mpr hku)
  | const c =>
      -- a `KD` of a public name fails fresh names
      exfalso
      simp only [kdHasFreshNameB, List.all_eq_true] at hfa
      have := hfa _ hkd
      simp [GTerm.freshFree] at this
  | func f args =>
      cases hfw : registry.theory.argwise f
      · exact .inr (.inr (by simp [nonArgwiseB, hfw]))
      · cases htr : transparentB D.transparent (.func f args)
        · exact .inl (h.coerce_of_ku_kd_argwise hgen hK hL hfaith hau hm hkl halone hnorm hres
            hen hmoves (Nat.ne_of_lt hij) hi hj hkd hku hfw htr)
        · exact .inr (.inl rfl)

end Tamalean.Metatheory.Refutation.SolvedForm
