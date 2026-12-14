module

public import Tamalean.Spec.Syntax.Rule

/-!
# Rules and their validity: the proofs

A rule on another layer (`GProtocolRule.mapKnow`) is valid for a role when the rule is
(`GProtocolRule.valid_mapKnow`): validity reads the kinds of knowledge nowhere.
`Tamalean/Spec/Syntax/Model.lean` uses it to put a model's protocol rules on the textbook layer.
Proofs only: a reader of the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature} {Kn Kn' : Knowledge}

namespace GFact

variable {V : Type} (f : Kn.Fact → Kn'.Fact)

@[simp] theorem metas_mapKnow (fp : GFact Sig Kn V) : (fp.mapKnow f).metas = fp.metas := by
  cases fp <;> rfl

@[simp] theorem wellFormed_mapKnow (fp : GFact Sig Kn V) :
    (fp.mapKnow f).wellFormed = fp.wellFormed := by
  cases fp <;> rfl

@[simp] theorem constructorOnly_mapKnow (fp : GFact Sig Kn V) :
    (fp.mapKnow f).constructorOnly = fp.constructorOnly := by
  cases fp <;> rfl

end GFact

namespace GAction

variable {V : Type} (g : Kn.Action → Kn'.Action)

@[simp] theorem metas_mapKnow (ap : GAction Sig.toGActionSignature Kn V) :
    (ap.mapKnow g).metas = ap.metas := by
  cases ap <;> rfl

@[simp] theorem wellFormed_mapKnow (ap : GAction Sig.toGActionSignature Kn V) :
    (ap.mapKnow g).wellFormed = ap.wellFormed := by
  cases ap <;> rfl

@[simp] theorem constructorOnly_mapKnow (ap : GAction Sig.toGActionSignature Kn V) :
    (ap.mapKnow g).constructorOnly = ap.constructorOnly := by
  cases ap <;> rfl

end GAction

namespace GProtocolRule

variable (f : Kn.Fact → Kn'.Fact) (g : Kn.Action → Kn'.Action) (rule : GProtocolRule Sig Kn)

theorem wellScoped_mapKnow : (rule.mapKnow f g).wellScoped = rule.wellScoped := by
  simp [wellScoped, metas, mapKnow, List.flatMap_map, Function.comp_def]

theorem wellFormed_mapKnow : (rule.mapKnow f g).wellFormed = rule.wellFormed := by
  simp [wellFormed, mapKnow, List.all_map, Function.comp_def]

theorem constructorOnly_mapKnow : (rule.mapKnow f g).constructorOnly = rule.constructorOnly := by
  simp [constructorOnly, mapKnow, List.all_map, Function.comp_def]

theorem premisesProtocolOnly_mapKnow :
    (rule.mapKnow f g).premisesProtocolOnly = rule.premisesProtocolOnly := by
  simp only [premisesProtocolOnly, mapKnow, List.all_map]
  congr 1; funext fp; cases fp <;> rfl

theorem conclusionsProtocolOnly_mapKnow :
    (rule.mapKnow f g).conclusionsProtocolOnly = rule.conclusionsProtocolOnly := by
  simp only [conclusionsProtocolOnly, mapKnow, List.all_map]
  congr 1; funext fp; cases fp <;> rfl

theorem actionsProtocolOnly_mapKnow :
    (rule.mapKnow f g).actionsProtocolOnly = rule.actionsProtocolOnly := by
  simp only [actionsProtocolOnly, mapKnow, List.all_map]
  congr 1; funext ap; cases ap <;> rfl

/-- A rule on another layer is valid for a role exactly when the rule is. -/
theorem valid_mapKnow (role : RuleRole) : (rule.mapKnow f g).valid role = rule.valid role := by
  unfold valid
  rw [wellScoped_mapKnow, wellFormed_mapKnow, constructorOnly_mapKnow,
    premisesProtocolOnly_mapKnow, conclusionsProtocolOnly_mapKnow, actionsProtocolOnly_mapKnow] <;> rfl

end GProtocolRule

end Tamalean.Core
