module

public import Tamalean.Metatheory.SplitAttacker.Model
public import Tamalean.Metatheory.NonRedundant.Restrictions
public import Tamalean.Metatheory.Textbook.Registry
public import Tamalean.Metatheory.Search.SeedSound
public import Tamalean.Spec.Statements
import all Tamalean.Metatheory.Search.SeedSound

/-!
# From a model's split attacker to the model

A lemma of a model (`model.Holds φ`, `model.Sat ψ`) is the statement the engine's bridges are
about: the same proposition over the textbook registry of the model's split registry
(`GRuleRegistry.textbook`), under the model's restrictions.  The two sides have the same traces
because the split registry's protocol rules are the model's (`protocolRules_registry`), and the
textbook registry adds the textbook attacker for the model's unions, which is the model's attacker
(`DYModel.isDY`) when the theories' attacker rules are the rules that take the unions apart
(`SplitAttacker.TakesUnionsApart`, `rfl` at a model of the library's builtins).

A lemma of a model holds under every valuation of its free variables; the engine's statements
evaluate the formula, and the restrictions, at one valuation (`TraceFormula.dummyTV`).  The two
agree on a closed formula (`evalE_iff_dummy`), so the bridges take the formula and the
restrictions closed, as the engine's reusable lemmas do (`(φ.toNNF true).closed`).

The engine's bridges from the textbook registry to the split registry and to its non-redundant
traces (`TextbookAttacker.holds_iff`, `holds_iff_nonRedundant`, `holds_textbook_iff_registry`)
are unchanged; these theorems carry their results to the model.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec.TraceFormula

open Tamalean.Metatheory.Refutation.Seed (freeMetas)
open Tamalean.Engine.Refutation.Seed (freeTimes)

variable {Sig : GProtocolSignature}

/-- **A formula's meaning depends on its free variables only.** -/
theorem evalE_congr_free {E : Equations Sig.toGTermSignature} (t : QTrace Sig) :
    ∀ (φ : TraceFormula Sig) {tv₁ tv₂ : Sig.TermValuation} {iv₁ iv₂ : TimeValuation},
      (∀ x ∈ freeMetas φ, tv₁ x = tv₂ x) → (∀ i ∈ freeTimes φ, iv₁ i = iv₂ i) →
      (φ.evalE E t tv₁ iv₁ ↔ φ.evalE E t tv₂ iv₂) := by
  intro φ
  induction φ with
  | tt | ff => intros; exact Iff.rfl
  | action F i =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      simp only [evalE]
      rw [GActionPattern.eval_congr F (fun x hx => htv x (by simpa [freeMetas] using hx)),
        hiv i (by simp [freeTimes])]
  | tLt i j | tEq i j =>
      intro tv₁ tv₂ iv₁ iv₂ _ hiv
      simp only [evalE]
      rw [hiv i (by simp [freeTimes]), hiv j (by simp [freeTimes])]
  | mEq a b =>
      intro tv₁ tv₂ iv₁ iv₂ htv _
      simp only [evalE]
      rw [GTermPattern.eval_congr a (fun x hx => htv x (by simp [freeMetas, hx])),
        GTermPattern.eval_congr b (fun x hx => htv x (by simp [freeMetas, hx]))]
  | neg a ih =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      exact not_congr (ih (fun x hx => htv x (by simpa [freeMetas] using hx))
        (fun i hi => hiv i (by simpa [freeTimes] using hi)))
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      have ha := iha (tv₁ := tv₁) (tv₂ := tv₂) (iv₁ := iv₁) (iv₂ := iv₂)
        (fun x hx => htv x (by simp [freeMetas, hx])) (fun i hi => hiv i (by simp [freeTimes, hi]))
      have hb := ihb (tv₁ := tv₁) (tv₂ := tv₂) (iv₁ := iv₁) (iv₂ := iv₂)
        (fun x hx => htv x (by simp [freeMetas, hx])) (fun i hi => hiv i (by simp [freeTimes, hi]))
      first
        | exact and_congr ha hb
        | exact or_congr ha hb
        | exact imp_congr ha hb
  | allM s x a ih | exM s x a ih =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      have h : ∀ y, a.evalE E t (tv₁.set x y) iv₁ ↔ a.evalE E t (tv₂.set x y) iv₂ := fun y =>
        ih (fun z hz => by
            simp only [TermValuation.set]
            split
            · rfl
            · exact htv z (by simp [freeMetas, List.mem_filter, *]))
          (fun i hi => hiv i (by simpa [freeTimes] using hi))
      first
        | exact forall_congr' fun y => imp_congr Iff.rfl (h y)
        | exact exists_congr fun y => and_congr Iff.rfl (h y)
  | allT i a ih | exT i a ih =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      have h : ∀ k, a.evalE E t tv₁ (iv₁.set i k) ↔ a.evalE E t tv₂ (iv₂.set i k) := fun k =>
        ih (fun x hx => htv x (by simpa [freeMetas] using hx))
          (fun j hj => by
            simp only [TimeValuation.set]
            split
            · rfl
            · exact hiv j (by simp [freeTimes, List.mem_filter, *]))
      first
        | exact forall_congr' h
        | exact exists_congr h

end Tamalean.Spec.TraceFormula

namespace Tamalean.Metatheory.SplitAttacker
open Tamalean.Engine

section

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every rule of the default attacker is of attacker role. -/
theorem default_role (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (thys us : List Sig.FunSym) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys us, lr.role = .attacker := by
  intro lr hlr
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
  · rcases hlr with h | h | h | h | h | h <;> subst h <;> rfl
  · rw [AttackerRules.kuApplyRules, List.mem_map] at hlr
    obtain ⟨⟨f, -⟩, -, rfl⟩ := hlr
    rfl
  · obtain ⟨ax, -, h⟩ := AttackerRules.mem_kdApplyRules Sig hlr
    rcases AttackerRules.mem_kdRulesOf Sig h with ⟨-, rfl⟩ | ⟨d, -, -, hr⟩
    · rfl
    · exact hr
  · obtain ⟨f, -, -, i, -, -, hr⟩ := AttackerRules.mem_kdTheoryRules Sig hlr
    exact hr
  · obtain ⟨f, -, -, -, -, hr⟩ := AttackerRules.mem_kdUnionRules Sig hlr
    exact hr

/-- On the traces of a set of rules, a closed formula means the same under every valuation. -/
theorem evalE_iff_dummy {E : Equations Sig.toGTermSignature} {t : QTrace Sig}
    {ψ : TraceFormula Sig} (hc : (ψ.toNNF true).closed = true) (tv : Sig.TermValuation)
    (iv : TimeValuation) :
    ψ.evalE E t tv iv ↔ ψ.evalE E t (TraceFormula.dummyTV Sig) TraceFormula.dummyIV := by
  obtain ⟨hm, ht⟩ := Refutation.Seed.free_nil_of_closed hc
  exact ψ.evalE_congr_free t (by simp [hm]) (by simp [ht])

end

variable {FA : FASig} (M : DYModel FA) [Destructors (Model.sig M.theories FA).toGTermSignature]

/-- **The split registry's protocol rules are the model's.** -/
theorem protocolRules_registry :
    (registry M).protocolRules = M.protocolRules := by
  simp only [GRuleRegistry.protocolRules, registry, attackerRules, List.filter_append]
  have h1 : (defaultAttackerRules _ (destructorRules M) (theorySymbols M) (unionSymbols M)).filter
      (fun lr => decide (lr.role = .protocol)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro lr hlr
    simp [default_role _ _ _ lr hlr]
  have h2 : M.protocolRules.filter (fun lr => decide (lr.role = .protocol)) = M.protocolRules :=
    List.filter_eq_self.mpr fun lr hlr => List.all_eq_true.mp M.protocol_wf lr hlr
  rw [h1, h2, List.nil_append]

/-- **The textbook registry of the split registry has the model's rules**, when the theories'
attacker rules take the unions apart. -/
theorem textbook_rules (hU : TakesUnionsApart M) : (registry M).textbook.rules = M.rules := by
  rw [GRuleRegistry.textbook_rules, protocolRules_registry]
  show TextbookAttacker.rulesWith _ (unions M) ++ M.protocolRules =
    M.attacker ++ M.protocolRules
  rw [M.isDY, TextbookAttacker.rulesWith, TextbookAttacker.baseRules, TextbookAttacker.rules]
  rw [show (M.theories.attach.flatMap fun ⟨T, hT⟩ =>
      T.attackerRules.map (GLawfulProtocolRule.rename (Theory.embed FA hT))) = _ from hU]

/-- **The bridge for all-traces lemmas**: a lemma of the model is the statement over the textbook
registry of its split registry, under the model's restrictions, for a closed formula under closed
restrictions, when the theories' attacker rules take the unions apart. -/
theorem holds_iff (hU : TakesUnionsApart M)
    (hR : ∀ r ∈ M.restrictions, (r.toNNF true).closed = true) {φ : TraceFormula (Model.sig M.theories FA)}
    (hφ : (φ.toNNF true).closed = true) :
    M.Holds φ ↔
      ModuloTheory.HoldsUnder (registry M).textbook M.restrictions φ := by
  unfold Model.Holds Model.Traces ModuloTheory.HoldsUnder ModuloTheory.AdmittedTraces
  rw [textbook_rules M hU]
  refine forall_congr' fun t => ?_
  have hr : (∀ r ∈ M.restrictions, ∀ tv iv, r.evalE M.equations t tv iv) ↔
      ∀ r ∈ M.restrictions,
        r.evalE M.equations t (TraceFormula.dummyTV _) TraceFormula.dummyIV :=
    forall₂_congr fun r h => ⟨fun h' => h' _ _, fun h' tv iv => (evalE_iff_dummy (hR r h) tv iv).mpr h'⟩
  have hf : (∀ tv iv, φ.evalE M.equations t tv iv) ↔
      φ.evalE M.equations t (TraceFormula.dummyTV _) TraceFormula.dummyIV :=
    ⟨fun h' => h' _ _, fun h' tv iv => (evalE_iff_dummy hφ tv iv).mpr h'⟩
  exact imp_congr (and_congr Iff.rfl (and_congr Iff.rfl hr)) hf

/-- **The bridge for exists-trace lemmas**, under the same conditions. -/
theorem sat_iff (hU : TakesUnionsApart M)
    (hR : ∀ r ∈ M.restrictions, (r.toNNF true).closed = true) {ψ : TraceFormula (Model.sig M.theories FA)}
    (hψ : (ψ.toNNF true).closed = true) :
    M.Sat ψ ↔
      ModuloTheory.SatUnder (registry M).textbook M.restrictions ψ := by
  unfold Model.Sat Model.Traces ModuloTheory.SatUnder ModuloTheory.AdmittedTraces
  rw [textbook_rules M hU]
  refine exists_congr fun t => ?_
  have hr : (∀ r ∈ M.restrictions, ∀ tv iv, r.evalE M.equations t tv iv) ↔
      ∀ r ∈ M.restrictions,
        r.evalE M.equations t (TraceFormula.dummyTV _) TraceFormula.dummyIV :=
    forall₂_congr fun r h => ⟨fun h' => h' _ _, fun h' tv iv => (evalE_iff_dummy (hR r h) tv iv).mpr h'⟩
  have hf : (∃ tv iv, ψ.evalE M.equations t tv iv) ↔
      ψ.evalE M.equations t (TraceFormula.dummyTV _) TraceFormula.dummyIV :=
    ⟨fun ⟨tv, iv, h'⟩ => (evalE_iff_dummy hψ tv iv).mp h', fun h' => ⟨_, _, h'⟩⟩
  exact and_congr (and_congr Iff.rfl (and_congr Iff.rfl hr)) hf

/-- Without restrictions, a lemma of the model is `ModuloTheory.Holds` of the textbook
registry. -/
theorem holds_iff_of_nil (hU : TakesUnionsApart M)
    (h : M.restrictions = []) {φ : TraceFormula (Model.sig M.theories FA)} (hφ : (φ.toNNF true).closed = true) :
    M.Holds φ ↔ ModuloTheory.Holds (registry M).textbook φ := by
  rw [holds_iff M hU (by simp [h]) hφ, h]
  unfold ModuloTheory.HoldsUnder ModuloTheory.AdmittedTraces ModuloTheory.Holds
    TraceFormula.HoldsE
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨fun h dt hq hf => h dt ⟨hq, hf⟩, fun h dt ⟨hq, hf⟩ => h dt hq hf⟩

/-- Without restrictions, an exists-trace lemma of the model is `ModuloTheory.Sat` of the textbook
registry. -/
theorem sat_iff_of_nil (hU : TakesUnionsApart M)
    (h : M.restrictions = []) {ψ : TraceFormula (Model.sig M.theories FA)} (hψ : (ψ.toNNF true).closed = true) :
    M.Sat ψ ↔ ModuloTheory.Sat (registry M).textbook ψ := by
  rw [sat_iff M hU (by simp [h]) hψ, h]
  unfold ModuloTheory.SatUnder ModuloTheory.AdmittedTraces ModuloTheory.Sat TraceFormula.SatE
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨fun ⟨dt, ⟨hq, hf⟩, he⟩ => ⟨dt, hq, hf, he⟩, fun ⟨dt, hq, hf, he⟩ => ⟨dt, ⟨hq, hf⟩, he⟩⟩

end Tamalean.Metatheory.SplitAttacker
