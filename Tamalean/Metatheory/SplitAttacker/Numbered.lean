module

public import Tamalean.Metatheory.SplitAttacker.Bridge
public import Tamalean.Metatheory.Textbook.Layers
import Tamalean.Metatheory.Normalized.QuotientTransfer
public import Tamalean.Metatheory.SymbolRenaming.Numbered

/-!
# A model's lemmas over its numbered twin

The engine runs on a model's numbered twin: the signature over the positions of a list of the
model's symbols (`numberedSig`), with the theories' images, protocol rules and restrictions over
positions that rename back to the model's.  A lemma of the model is the numbered formula under the
twin's restrictions over the textbook registry of the twin's split registry, modulo the equations
(`holds_iff_numbered`, `sat_iff_numbered`):
renaming changes no lemma (`iso_of`), and the split bridge holds over any images.  The images
under the model's interpretation renamed to positions are the twin's (`images_numberedInterp`).
On a twin with the requirements of the bridge from the textbook attacker, a lemma of the model is
its numbered formula under the twin's restrictions over the normalized traces of the twin's split
registry (`holds_iff_normalized`, `sat_iff_normalized`), the statement the tactics prove.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Metatheory.SplitAttacker

open SymbolRenaming

section Rename

variable {Sig Sig' : GProtocolSignature} (m : SigMap Sig Sig')

/-- A theory's image with its symbols renamed along `m`. -/
def TheoryImage.rename (t : TheoryImage Sig) : TheoryImage Sig' :=
  ⟨t.layer, t.equations.rename m.fn, t.attackerRules.map (·.rename m), t.deconstructed.map m.fn⟩

/-- Renamed images have the equations renamed. -/
theorem equations_map_rename (ts : List (TheoryImage Sig)) :
    equations (ts.map (·.rename m)) = (equations ts).rename m.fn := by
  simp [equations, TheoryImage.rename, Equations.rename, List.flatMap_map, List.map_flatMap]

/-- Renamed images have the attacker rules renamed. -/
theorem theoryRules_map_rename (ts : List (TheoryImage Sig)) :
    theoryRules (ts.map (·.rename m)) = (theoryRules ts).map (·.rename m) := by
  simp [theoryRules, TheoryImage.rename, List.flatMap_map, List.map_flatMap]

/-- Images renamed one way and back are the images. -/
theorem map_rename_leftInv {m' : SigMap Sig' Sig} (h : m'.LeftInv m) (ts : List (TheoryImage Sig)) :
    (ts.map (·.rename m)).map (·.rename m') = ts := by
  rw [List.map_map]
  refine (List.map_congr_left fun ⟨l, E, R, D⟩ _ => ?_).trans (List.map_id' ts)
  simp only [Function.comp_def, TheoryImage.rename, equations_leftInv m h, List.map_map,
    lawfulRule_leftInv m h, h.fn, List.map_id']

/-- A rule renamed twice is renamed by the composite. -/
theorem lawfulRule_rename_rename {Sig'' : GProtocolSignature} (m' : SigMap Sig' Sig'')
    (r : GLawfulProtocolRule Sig) : (r.rename m).rename m' = r.rename (m'.comp m) := by
  rcases r with ⟨⟨n, ps, pr, ac, co, sc⟩, role, valid⟩
  simp only [GLawfulProtocolRule.rename, GProtocolRule.rename, List.map_map]
  congr 2 <;> refine List.map_congr_left fun x _ => ?_
  · cases x <;> simp [GFact.rename, term_term, SigMap.comp, Function.comp_def]
  · cases x <;> simp [GAction.rename, term_term, SigMap.comp, Function.comp_def]
  · cases x <;> simp [GFact.rename, term_term, SigMap.comp, Function.comp_def]
  · cases x <;> simp [GTermCondition.rename, term_term, SigMap.comp]

variable {theories : List Theory} (ι : Interpretation theories Sig)

/-- **The images under a renamed interpretation are the images renamed.** -/
theorem images_rename : images (ι.rename m) = (images ι).map (·.rename m) := by
  simp only [images, List.map_map]
  refine List.map_congr_left fun ⟨T, hT⟩ _ => ?_
  simp [Function.comp_def, TheoryImage.rename, Interpretation.rename, Equations.rename,
    List.map_map, term_term, SigMap.comp, lawfulRule_rename_rename]

end Rename

variable {FA : FASig} (M : DYModel FA) {syms : List (Model.sig M.theories FA).FunSym}
  (hs : syms = (Model.sig M.theories FA).funSymbols)

/-- The model's interpretation of its theories, renamed to the positions of `syms`. -/
abbrev numberedInterp : Interpretation M.theories (numberedSig (Model.sig M.theories FA) syms) :=
  (Interpretation.embed M.theories FA).rename (toNumbered syms (mem_of_eq_funSymbols hs))

variable {ts : List (TheoryImage (numberedSig (Model.sig M.theories FA) syms))}
  {ps : List (GLawfulProtocolRule (numberedSig (Model.sig M.theories FA) syms))}
  {Φ : List (TraceFormula (numberedSig (Model.sig M.theories FA) syms))}

/-- **Images over positions that rename back to the model's are those under the model's
interpretation renamed to positions.** -/
theorem images_numberedInterp
    (hts : images (Interpretation.embed M.theories FA) = ts.map (·.rename (ofNumbered syms))) :
    images (numberedInterp M hs) = ts := by
  rw [images_rename, hts]
  exact map_rename_leftInv _ (toNumbered_ofNumbered _ (hs ▸ nodup_funSymbols_sig _ _)) ts

/-- The twin's protocol rules are of protocol role, as the model's are. -/
theorem protocol_wf_numbered (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms))) :
    ps.all (fun lr => decide (lr.role = .protocol)) = true := by
  have h := M.protocol_wf
  rw [hps, List.all_map] at h
  exact h

/-- **The numbered twin and the model are related by renaming back**, where the twin's images,
protocol rules and restrictions rename back to the model's. -/
theorem iso_numbered
    (hts : images (Interpretation.embed M.theories FA) = ts.map (·.rename (ofNumbered syms)))
    (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms)))
    (hΦ : M.restrictions = Φ.map (formula (ofNumbered syms))) :
    Iso (ofNumbered syms) (toNumbered syms (mem_of_eq_funSymbols hs))
      (withRules _ (theoryRules ts) ++ ps) (equations ts) Φ
      (withRules _ (Interpretation.embed M.theories FA).attackerRules ++ M.protocolRules)
      (Interpretation.embed M.theories FA).equations M.restrictions := by
  have h := mem_of_eq_funSymbols hs
  rw [← theoryRules_images, ← equations_images, hts, hps, hΦ, theoryRules_map_rename,
    equations_map_rename]
  exact iso_of _ (toNumbered_ofNumbered h (hs ▸ nodup_funSymbols_sig _ _))
    (ofNumbered_toNumbered h) _ _ _ _

variable [Destructors (numberedSig (Model.sig M.theories FA) syms).toGTermSignature]

/-- **A lemma of the model is its numbered formula under the twin's restrictions over the twin's
textbook registry**, modulo the equations, for a closed formula under closed restrictions. -/
theorem holds_iff_numbered
    (hts : images (Interpretation.embed M.theories FA) = ts.map (·.rename (ofNumbered syms)))
    (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms)))
    (hΦ : M.restrictions = Φ.map (formula (ofNumbered syms)))
    (hR : ∀ r ∈ Φ, (r.toNNF true).closed = true)
    {φ : TraceFormula (Model.sig M.theories FA)}
    (hφ : ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) φ).toNNF true).closed = true) :
    M.Holds φ ↔ ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) φ).restricted Φ).HoldsE
      (registry ts ps).textbook.rules (equations ts) := by
  have h := (iso_numbered M hs hts hps hΦ).holds_iff
    (formula (toNumbered syms (mem_of_eq_funSymbols hs)) φ)
  rw [formula_leftInv _ (ofNumbered_toNumbered (mem_of_eq_funSymbols hs))] at h
  rw [holds_model]
  show SymbolRenaming.Holds (M.attacker ++ M.protocolRules) _ _ _ ↔ _
  rw [M.isDY]
  exact h.trans (holds_withRules_iff ts (protocol_wf_numbered M hps) hR hφ)

/-- **An exists-trace lemma of the model is its numbered formula on the traces the twin's
restrictions admit over the twin's textbook registry**, modulo the equations, under the same
conditions. -/
theorem sat_iff_numbered
    (hts : images (Interpretation.embed M.theories FA) = ts.map (·.rename (ofNumbered syms)))
    (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms)))
    (hΦ : M.restrictions = Φ.map (formula (ofNumbered syms)))
    (hR : ∀ r ∈ Φ, (r.toNNF true).closed = true)
    {ψ : TraceFormula (Model.sig M.theories FA)}
    (hψ : ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) ψ).toNNF true).closed = true) :
    M.Sat ψ ↔ ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) ψ).admitted Φ).SatE
      (registry ts ps).textbook.rules (equations ts) := by
  have h := (iso_numbered M hs hts hps hΦ).sat_iff
    (formula (toNumbered syms (mem_of_eq_funSymbols hs)) ψ)
  rw [formula_leftInv _ (ofNumbered_toNumbered (mem_of_eq_funSymbols hs))] at h
  rw [sat_model]
  show SymbolRenaming.Sat (M.attacker ++ M.protocolRules) _ _ _ ↔ _
  rw [M.isDY]
  exact h.trans (sat_withRules_iff ts (protocol_wf_numbered M hps) hR hψ)

section Normalized

variable [RegistryCarrier (registry ts ps)] [LawfulCarrier (registry ts ps)]
  [TextbookRequirements (registry ts ps)]

/-- **The bridge from a model to the traces the tactics refute**: a lemma of the model is its
numbered formula under the twin's restrictions, over the normalized traces of the twin's split
registry, for a closed formula whose value under the restrictions a stuck term cannot change
(`TraceFormula.stuckInvariantB`), on a twin with the requirements of the bridge from the textbook
attacker. -/
theorem holds_iff_normalized
    (hts : images (Interpretation.embed M.theories FA) = ts.map (·.rename (ofNumbered syms)))
    (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms)))
    (hΦ : M.restrictions = Φ.map (formula (ofNumbered syms)))
    (hR : ∀ r ∈ Φ, (r.toNNF true).closed = true)
    {φ : TraceFormula (Model.sig M.theories FA)}
    (hφ : ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) φ).toNNF true).closed = true)
    (hst : ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) φ).restricted Φ).stuckInvariantB
      = true) :
    M.Holds φ ↔ ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) φ).restricted Φ).Holds
      (registry ts ps) :=
  (holds_iff_numbered M hs hts hps hΦ hR hφ).trans
    (((TraceFormula.holds_iff_holdsE_of_registry (E := equations ts) (registry ts ps).textbook
      (LawfulCarrier.normalizing (registry := (registry ts ps).textbook))
      (LawfulCarrier.fresh_fixed (registry := (registry ts ps).textbook))
      (LawfulCarrier.const_fixed (registry := (registry ts ps).textbook)) _).symm).trans
      (TextbookAttacker.holdsNormalized_iff hst))

/-- **The bridge for exists-trace lemmas**, under the same conditions. -/
theorem sat_iff_normalized
    (hts : images (Interpretation.embed M.theories FA) = ts.map (·.rename (ofNumbered syms)))
    (hps : M.protocolRules = ps.map (·.rename (ofNumbered syms)))
    (hΦ : M.restrictions = Φ.map (formula (ofNumbered syms)))
    (hR : ∀ r ∈ Φ, (r.toNNF true).closed = true)
    {ψ : TraceFormula (Model.sig M.theories FA)}
    (hψ : ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) ψ).toNNF true).closed = true)
    (hst : ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) ψ).admitted Φ).stuckInvariantB
      = true) :
    M.Sat ψ ↔ ((formula (toNumbered syms (mem_of_eq_funSymbols hs)) ψ).admitted Φ).Sat
      (registry ts ps) :=
  (sat_iff_numbered M hs hts hps hΦ hR hψ).trans
    (((TraceFormula.sat_iff_satE_of_registry (E := equations ts) (registry ts ps).textbook
      (LawfulCarrier.normalizing (registry := (registry ts ps).textbook))
      (LawfulCarrier.fresh_fixed (registry := (registry ts ps).textbook))
      (LawfulCarrier.const_fixed (registry := (registry ts ps).textbook)) _).symm).trans
      (TextbookAttacker.satNormalized_iff hst))

end Normalized

end Tamalean.Metatheory.SplitAttacker
