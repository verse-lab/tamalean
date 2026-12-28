module

public import Tamalean.Examples.Xor.Lemmas
public import Tamalean.Metatheory.SymbolRenaming.Numbered
public import Tamalean.Metatheory.SplitAttacker.Bridge
public import Tamalean.Metatheory.Theories.Xor.Table

/-!
# The split attacker over a model's numbered twin

LAK06 (`Tamalean/Examples/Xor/Model.lean`) has three theories: pairing, xor and its own
`functions:`, whose `pair` is pairing's.  Its twin is over the positions of its symbols
(`numberedSig`), with the model's interpretation of its theories and its protocol rules renamed to
positions (`toNumbered`).  Over the twin:

* the split registry has the model's rules;
* the carrier is xor's normalizer at xor's symbols in the twin (`TheoryImpl.symbolsIn`), under the
  destructor equations, and its certificate serves the twin's equations;
* the bridge: a lemma of the model is the numbered lemma over the textbook registry of the twin's
  split registry.  LAK06's `noninjectiveagreementTAG` goes through it.
-/

@[expose] public section

namespace Tamalean.Test.SplitAttacker.Numbered

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.SymbolRenaming
open Tamalean.Examples.Xor
open LAK06 (FA theories protocolSig model)

abbrev NSig : GProtocolSignature := numberedSig protocolSig

/-- The model's interpretation of its theories, renamed to positions. -/
abbrev interp : Interpretation theories NSig := (Interpretation.embed theories FA).rename toNumbered

/-- The model's protocol rules, renamed to positions. -/
def protocolRules : List (GLawfulProtocolRule NSig) :=
  model.protocolRules.map (·.rename toNumbered)

/-- A rewrite rule renamed to positions. -/
def numbered (r : GRewriteRule protocolSig.toGTermSignature) : GRewriteRule NSig.toGTermSignature :=
  ⟨toNumbered.fn r.head, r.args.map (·.rename toNumbered.fn), r.rhs.rename toNumbered.fn⟩

instance destructors : DestructorRules NSig.toGTermSignature where
  rules := LAK06.destructors.rules.map numbered
  rhs_admitted := by decide +kernel
  heads_nodup := by decide +kernel
  args_freshFree := by decide +kernel

theorem wellKinded : SplitAttacker.wellKinded interp = true := by decide +kernel

example : SplitAttacker.baseTheories theories = [Spec.Theories.Xor.theory] := rfl

/-! ## The split registry and its carrier -/

/-- Xor's symbols in the twin. -/
def xorSymbols : Engine.Theories.Xor.Symbols NSig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Spec.Theories.Xor.theory) (interp.map (by simp [theories]))

def rtheory : RTheory NSig.toGTermSignature :=
  RTheory.withDestructors (Theories.NormalizedEquationalTheory.rtheory xorSymbols) destructors
    (Theories.NormalizedEquationalTheory.composable xorSymbols)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

abbrev registry : GRuleRegistry NSig := SplitAttacker.registry interp protocolRules

instance : ModuloTheory registry :=
  inferInstanceAs (ModuloTheory (SplitAttacker.registry interp protocolRules))
instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩
instance : LawfulCarrier registry :=
  LawfulCarrier.ofCarrier registry _ rfl
    (SplitAttacker.isNormalizingFor_equations interp wellKinded
      (Theories.NormalizedEquationalTheory.equationalEq_builtin_equations interp rfl)
      (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm))
    (fun _ => rfl) (fun _ => rfl)

/-- The twin's split registry has the model's rules. -/
example : registry.rules.map (·.rule.name) = LAK06.registry.rules.map (·.rule.name) := by
  decide +kernel

/-! ## The bridge -/

/-- Renaming an interpretation renames its equations. -/
theorem equations_rename {theories : List Theory} {Sig Sig' : GProtocolSignature}
    (ι : Interpretation theories Sig) (m : SigMap Sig Sig') :
    (ι.rename m).equations = ι.equations.rename m.fn := by
  simp only [Interpretation.equations, Interpretation.rename, Equations.rename, List.map_flatMap,
    List.map_map]
  congr 1; funext ⟨T, hT⟩
  simp [Function.comp_def, term_term, SigMap.comp]

/-- **A lemma of the model is the numbered lemma over the twin's textbook registry**, for a
closed formula. -/
theorem holds_iff {φ : TraceFormula protocolSig}
    (hφ : ((formula toNumbered φ).toNNF true).closed = true) :
    model.Holds φ ↔ ModuloTheory.HoldsUnder registry.textbook [] (formula toNumbered φ) := by
  have I : Iso toNumbered ofNumbered
      (withRules protocolSig (Interpretation.embed theories FA).attackerRules ++
        model.protocolRules) (Interpretation.embed theories FA).equations []
      (withRules NSig interp.attackerRules ++ protocolRules) interp.equations [] := by
    rw [equations_rename]
    exact iso_of toNumbered ofNumbered_toNumbered
      (toNumbered_ofNumbered (nodup_funSymbols_sig _ _)) _ _ _ []
  rw [holds_model]
  show Holds (model.attacker ++ model.protocolRules) _ _ _ ↔ _
  rw [model.isDY]
  exact (I.holds_iff φ).symm.trans
    (SplitAttacker.holds_withRules_iff interp (by decide +kernel) (by simp) hφ)

/-- **LAK06's `noninjectiveagreementTAG`, over the twin's textbook registry.** -/
theorem noninjectiveagreementTAG :
    ModuloTheory.HoldsUnder registry.textbook []
      (formula toNumbered Properties.noninjectiveagreementTAGFormula) :=
  (holds_iff (by decide +kernel)).mp Lemmas.noninjectiveagreementTAG

end Tamalean.Test.SplitAttacker.Numbered
