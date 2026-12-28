module

public import Tamalean.Metatheory.SplitAttacker.Model
public import Tamalean.Metatheory.SymbolRenaming.Attacker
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
textbook registry adds the textbook attacker's own rules and the theories' attacker rules, which
together are the model's attacker (`DYModel.isDY`).

The bridges hold over any images of the theories (`holds_withRules_iff`,
`sat_withRules_iff`), for the textbook attacker's rules with the theories' attacker rules and any
protocol rules, modulo the theories' equations (`SymbolRenaming.Holds`).  A model's (`holds_iff`,
`sat_iff`) are these at the images under its own interpretation (`Interpretation.embed`).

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

/-! ## Over the theories' images -/

section

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (ts : List (TheoryImage Sig)) {ps : List (GLawfulProtocolRule Sig)}

/-- **The split registry's protocol rules are `ps`**, when they are of protocol role. -/
theorem protocolRules_registry (hps : ps.all (fun lr => decide (lr.role = .protocol)) = true) :
    (registry ts ps).protocolRules = ps := by
  simp only [GRuleRegistry.protocolRules, registry, attackerRules, List.filter_append]
  have h1 : (defaultAttackerRules _ (destructorRules ts) (theorySymbols ts) (unionSymbols ts)).filter
      (fun lr => decide (lr.role = .protocol)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro lr hlr
    simp [default_role _ _ _ lr hlr]
  have h2 : ps.filter (fun lr => decide (lr.role = .protocol)) = ps :=
    List.filter_eq_self.mpr fun lr hlr => List.all_eq_true.mp hps lr hlr
  rw [h1, h2, List.nil_append]

/-- **The textbook registry of the split registry has the textbook attacker's rules with the
theories' attacker rules, then `ps`.** -/
theorem textbook_rules (hps : ps.all (fun lr => decide (lr.role = .protocol)) = true) :
    (registry ts ps).textbook.rules = SymbolRenaming.withRules Sig (theoryRules ts) ++ ps := by
  rw [GRuleRegistry.textbook_rules, protocolRules_registry ts hps]
  rfl

/-- **The bridge for all-traces lemmas**: the lemma of the textbook attacker with the theories'
attacker rules and the protocol rules `ps`, modulo the theories' equations, is the statement over
the textbook registry of the split registry, for a closed formula under closed restrictions, when
`ps` are of protocol role. -/
theorem holds_withRules_iff (hps : ps.all (fun lr => decide (lr.role = .protocol)) = true)
    {Φ : List (TraceFormula Sig)} (hR : ∀ r ∈ Φ, (r.toNNF true).closed = true)
    {φ : TraceFormula Sig} (hφ : (φ.toNNF true).closed = true) :
    SymbolRenaming.Holds (SymbolRenaming.withRules Sig (theoryRules ts) ++ ps) (equations ts) Φ φ ↔
      ModuloTheory.HoldsUnder (registry ts ps).textbook Φ φ := by
  unfold SymbolRenaming.Holds SymbolRenaming.Traces ModuloTheory.HoldsUnder
    ModuloTheory.AdmittedTraces
  rw [textbook_rules ts hps]
  refine forall_congr' fun t => ?_
  have hr : (∀ r ∈ Φ, ∀ tv iv, r.evalE (equations ts) t tv iv) ↔
      ∀ r ∈ Φ, r.evalE (equations ts) t (TraceFormula.dummyTV _) TraceFormula.dummyIV :=
    forall₂_congr fun r h => ⟨fun h' => h' _ _, fun h' tv iv => (evalE_iff_dummy (hR r h) tv iv).mpr h'⟩
  have hf : (∀ tv iv, φ.evalE (equations ts) t tv iv) ↔
      φ.evalE (equations ts) t (TraceFormula.dummyTV _) TraceFormula.dummyIV :=
    ⟨fun h' => h' _ _, fun h' tv iv => (evalE_iff_dummy hφ tv iv).mpr h'⟩
  exact imp_congr (and_congr Iff.rfl (and_congr Iff.rfl hr)) hf

/-- **The bridge for exists-trace lemmas**, under the same conditions. -/
theorem sat_withRules_iff (hps : ps.all (fun lr => decide (lr.role = .protocol)) = true)
    {Φ : List (TraceFormula Sig)} (hR : ∀ r ∈ Φ, (r.toNNF true).closed = true)
    {ψ : TraceFormula Sig} (hψ : (ψ.toNNF true).closed = true) :
    SymbolRenaming.Sat (SymbolRenaming.withRules Sig (theoryRules ts) ++ ps) (equations ts) Φ ψ ↔
      ModuloTheory.SatUnder (registry ts ps).textbook Φ ψ := by
  unfold SymbolRenaming.Sat SymbolRenaming.Traces ModuloTheory.SatUnder
    ModuloTheory.AdmittedTraces
  rw [textbook_rules ts hps]
  refine exists_congr fun t => ?_
  have hr : (∀ r ∈ Φ, ∀ tv iv, r.evalE (equations ts) t tv iv) ↔
      ∀ r ∈ Φ, r.evalE (equations ts) t (TraceFormula.dummyTV _) TraceFormula.dummyIV :=
    forall₂_congr fun r h => ⟨fun h' => h' _ _, fun h' tv iv => (evalE_iff_dummy (hR r h) tv iv).mpr h'⟩
  have hf : (∃ tv iv, ψ.evalE (equations ts) t tv iv) ↔
      ψ.evalE (equations ts) t (TraceFormula.dummyTV _) TraceFormula.dummyIV :=
    ⟨fun ⟨tv, iv, h'⟩ => (evalE_iff_dummy hψ tv iv).mp h', fun h' => ⟨_, _, h'⟩⟩
  exact and_congr (and_congr Iff.rfl (and_congr Iff.rfl hr)) hf

end

/-! ## At a model -/

variable {FA : FASig} (M : DYModel FA) [Destructors (Model.sig M.theories FA).toGTermSignature]

/-- **The bridge for all-traces lemmas of a model**: a lemma of the model is the statement over
the textbook registry of its split registry, under the model's restrictions, for a closed formula
under closed restrictions. -/
theorem holds_iff (hR : ∀ r ∈ M.restrictions, (r.toNNF true).closed = true)
    {φ : TraceFormula (Model.sig M.theories FA)} (hφ : (φ.toNNF true).closed = true) :
    M.Holds φ ↔ ModuloTheory.HoldsUnder
      (registry (images (.embed M.theories FA)) M.protocolRules).textbook M.restrictions φ := by
  rw [SymbolRenaming.holds_model]
  show SymbolRenaming.Holds (M.attacker ++ M.protocolRules) (Interpretation.embed _ FA).equations
    _ _ ↔ _
  have h := holds_withRules_iff (images (.embed M.theories FA)) M.protocol_wf hR hφ
  rw [theoryRules_images] at h
  rw [M.isDY, ← equations_images]
  exact h

/-- **The bridge for exists-trace lemmas of a model**, under the same conditions. -/
theorem sat_iff (hR : ∀ r ∈ M.restrictions, (r.toNNF true).closed = true)
    {ψ : TraceFormula (Model.sig M.theories FA)} (hψ : (ψ.toNNF true).closed = true) :
    M.Sat ψ ↔ ModuloTheory.SatUnder
      (registry (images (.embed M.theories FA)) M.protocolRules).textbook M.restrictions ψ := by
  rw [SymbolRenaming.sat_model]
  show SymbolRenaming.Sat (M.attacker ++ M.protocolRules) (Interpretation.embed _ FA).equations
    _ _ ↔ _
  have h := sat_withRules_iff (images (.embed M.theories FA)) M.protocol_wf hR hψ
  rw [theoryRules_images] at h
  rw [M.isDY, ← equations_images]
  exact h

/-- Without restrictions, a lemma of the model is `ModuloTheory.Holds` of the textbook
registry. -/
theorem holds_iff_of_nil (h : M.restrictions = []) {φ : TraceFormula (Model.sig M.theories FA)}
    (hφ : (φ.toNNF true).closed = true) :
    M.Holds φ ↔
      ModuloTheory.Holds (registry (images (.embed M.theories FA)) M.protocolRules).textbook φ := by
  rw [holds_iff M (by simp [h]) hφ, h]
  unfold ModuloTheory.HoldsUnder ModuloTheory.AdmittedTraces ModuloTheory.Holds
    TraceFormula.HoldsE
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨fun h dt hq hf => h dt ⟨hq, hf⟩, fun h dt ⟨hq, hf⟩ => h dt hq hf⟩

/-- Without restrictions, an exists-trace lemma of the model is `ModuloTheory.Sat` of the textbook
registry. -/
theorem sat_iff_of_nil (h : M.restrictions = []) {ψ : TraceFormula (Model.sig M.theories FA)}
    (hψ : (ψ.toNNF true).closed = true) :
    M.Sat ψ ↔
      ModuloTheory.Sat (registry (images (.embed M.theories FA)) M.protocolRules).textbook ψ := by
  rw [sat_iff M (by simp [h]) hψ, h]
  unfold ModuloTheory.SatUnder ModuloTheory.AdmittedTraces ModuloTheory.Sat TraceFormula.SatE
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨fun ⟨dt, ⟨hq, hf⟩, he⟩ => ⟨dt, hq, hf, he⟩, fun ⟨dt, hq, hf, he⟩ => ⟨dt, ⟨hq, hf⟩, he⟩⟩

end Tamalean.Metatheory.SplitAttacker
