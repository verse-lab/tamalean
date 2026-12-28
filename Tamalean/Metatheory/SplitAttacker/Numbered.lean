module

public import Tamalean.Metatheory.SplitAttacker.Bridge
public import Tamalean.Metatheory.SymbolRenaming.Numbered

/-!
# A model's lemmas over its numbered twin

The engine runs on a model's numbered twin: the signature over the positions of a list of the
model's symbols (`numberedSig`), with the model's interpretation of its theories renamed to
positions (`numberedInterp`), and protocol rules and restrictions over positions that rename back
to the model's.  A lemma of the model is the numbered lemma over the textbook registry of the
twin's split registry (`holds_iff_numbered`, `sat_iff_numbered`): renaming changes no lemma
(`iso_of`), and the split bridge holds over any interpretation.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Metatheory.SplitAttacker

open SymbolRenaming

section Rename

variable {theories : List Theory} {Sig Sig' : GProtocolSignature}
  (ι : Interpretation theories Sig) (m : SigMap Sig Sig')

/-- Renaming an interpretation renames its equations. -/
theorem equations_rename : (ι.rename m).equations = ι.equations.rename m.fn := by
  simp only [Interpretation.equations, Interpretation.rename, Equations.rename, List.map_flatMap,
    List.map_map]
  congr 1; funext ⟨T, hT⟩
  simp [Function.comp_def, term_term, SigMap.comp]

/-- Renaming an interpretation renames its attacker rules. -/
theorem attackerRules_rename :
    (ι.rename m).attackerRules = ι.attackerRules.map (·.rename m) := by
  simp only [Interpretation.attackerRules, Interpretation.rename, List.map_flatMap, List.map_map]
  congr 1; funext ⟨T, hT⟩
  refine List.map_congr_left fun ⟨⟨n, ps, pr, ac, co, sc⟩, role, valid⟩ _ => ?_
  simp only [Function.comp_def, GLawfulProtocolRule.rename, GProtocolRule.rename, List.map_map]
  congr 2 <;> refine List.map_congr_left fun x _ => ?_
  · cases x <;> simp [GFact.rename, term_term, SigMap.comp, Function.comp_def]
  · cases x <;> simp [GAction.rename, term_term, SigMap.comp, Function.comp_def]
  · cases x <;> simp [GFact.rename, term_term, SigMap.comp, Function.comp_def]
  · cases x <;> simp [GTermCondition.rename, term_term, SigMap.comp]

end Rename

variable {FA : FASig} (M : DYModel FA) {syms : List (Model.sig M.theories FA).FunSym}
  (hs : syms = (Model.sig M.theories FA).funSymbols)

/-- The model's interpretation of its theories, renamed to the positions of `syms`. -/
abbrev numberedInterp : Interpretation M.theories (numberedSig (Model.sig M.theories FA) syms) :=
  (Interpretation.embed M.theories FA).rename (toNumbered syms (mem_of_eq_funSymbols hs))

variable {ps : List (GLawfulProtocolRule (numberedSig (Model.sig M.theories FA) syms))}
  {Φ : List (TraceFormula (numberedSig (Model.sig M.theories FA) syms))}

/-- **The model and its numbered twin are related by renaming**, where the twin's protocol rules
and restrictions rename back to the model's. -/
theorem iso_numbered (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms)))
    (hΦ : M.restrictions = Φ.map (formula (ofNumbered syms))) :
    Iso (toNumbered syms (mem_of_eq_funSymbols hs)) (ofNumbered syms)
      (withRules _ (Interpretation.embed M.theories FA).attackerRules ++ M.protocolRules)
      (Interpretation.embed M.theories FA).equations M.restrictions
      (withRules _ (numberedInterp M hs).attackerRules ++ ps) (numberedInterp M hs).equations Φ := by
  have hnd : syms.Nodup := hs ▸ nodup_funSymbols_sig _ _
  have h := mem_of_eq_funSymbols hs
  rw [attackerRules_rename, equations_rename, ← map_rename_toNumbered h hnd hps,
    ← map_formula_toNumbered h hnd hΦ]
  exact iso_of _ (ofNumbered_toNumbered h) (toNumbered_ofNumbered h hnd) _ _ _ _

/-- The twin's protocol rules are of protocol role, as the model's are. -/
theorem protocol_wf_numbered (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms))) :
    ps.all (fun lr => decide (lr.role = .protocol)) = true := by
  have h := M.protocol_wf
  rw [hps, List.all_map] at h
  exact h

variable [Destructors (numberedSig (Model.sig M.theories FA) syms).toGTermSignature]

/-- **A lemma of the model is its numbered lemma over the twin's textbook registry**, under the
twin's restrictions, for a closed formula under closed restrictions. -/
theorem holds_iff_numbered (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms)))
    (hΦ : M.restrictions = Φ.map (formula (ofNumbered syms)))
    (hR : ∀ r ∈ Φ, (r.toNNF true).closed = true)
    {φ : TraceFormula (Model.sig M.theories FA)}
    (hφ : ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) φ).toNNF true).closed = true) :
    M.Holds φ ↔ ModuloTheory.HoldsUnder (registry (numberedInterp M hs) ps).textbook Φ
      (formula (toNumbered syms (mem_of_eq_funSymbols hs)) φ) := by
  rw [holds_model]
  show SymbolRenaming.Holds (M.attacker ++ M.protocolRules) _ _ _ ↔ _
  rw [M.isDY]
  exact ((iso_numbered M hs hps hΦ).holds_iff φ).symm.trans
    (holds_withRules_iff (numberedInterp M hs) (protocol_wf_numbered M hps) hR hφ)

/-- **An exists-trace lemma of the model is its numbered lemma over the twin's textbook
registry**, under the same conditions. -/
theorem sat_iff_numbered (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms)))
    (hΦ : M.restrictions = Φ.map (formula (ofNumbered syms)))
    (hR : ∀ r ∈ Φ, (r.toNNF true).closed = true)
    {ψ : TraceFormula (Model.sig M.theories FA)}
    (hψ : ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) ψ).toNNF true).closed = true) :
    M.Sat ψ ↔ ModuloTheory.SatUnder (registry (numberedInterp M hs) ps).textbook Φ
      (formula (toNumbered syms (mem_of_eq_funSymbols hs)) ψ) := by
  rw [sat_model]
  show SymbolRenaming.Sat (M.attacker ++ M.protocolRules) _ _ _ ↔ _
  rw [M.isDY]
  exact ((iso_numbered M hs hps hΦ).sat_iff ψ).symm.trans
    (sat_withRules_iff (numberedInterp M hs) (protocol_wf_numbered M hps) hR hψ)

end Tamalean.Metatheory.SplitAttacker
