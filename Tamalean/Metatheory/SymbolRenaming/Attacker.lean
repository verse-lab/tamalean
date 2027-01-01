module

public import Tamalean.Metatheory.SymbolRenaming.Semantics

/-!
# Renaming a signature's symbols: the textbook attacker

The textbook attacker's rules are its five fixed rules, the rule that applies each function
symbol, and the rules its theories bring (`withRules`).  Renamed, the fixed rules are themselves
and the rule applying `f` is the rule applying `f`'s image, so the attacker's rules over the
renamed theories' rules are the renamed attacker's rules (`mem_withRules_iff`).  Such attackers
with renamed equations, protocol rules and restrictions are related by renaming (`iso_of`), so
they have the same lemmas.
-/

@[expose] public section

namespace Tamalean.Metatheory.SymbolRenaming

open Tamalean.Spec TextbookAttacker

variable {Sig₁ Sig₂ : GProtocolSignature} (m : SigMap Sig₁ Sig₂)

/-- **The textbook attacker's rules with the theories' rules `extra`**: the five fixed rules, the
rule that applies each function symbol, then `extra`. -/
def withRules (Sig : GProtocolSignature) (extra : List (GLawfulProtocolRule Sig)) :
    List (GLawfulProtocolRule Sig) :=
  [fr Sig, recv Sig, send Sig, pub Sig, fresh Sig] ++ Sig.funSymbols.map (apply Sig) ++ extra

/-- The textbook attacker of a model's theories is `withRules` of their attacker rules. -/
theorem rules_eq_withRules (theories : List Theory) (FA : FASig) :
    TextbookAttacker.rules theories FA =
      withRules (Model.sig theories FA) (theories.attach.flatMap fun ⟨T, hT⟩ =>
        T.attackerRules.map (GLawfulProtocolRule.rename (Theory.embed FA hT))) := rfl

/-- The rule applying `f`, renamed, applies `f`'s image. -/
theorem lawfulRule_apply (f : Sig₁.FunSym) :
    (apply Sig₁ f).rename m = apply Sig₂ (m.fn f) := by
  simp only [GLawfulProtocolRule.rename, apply, applyRule, GProtocolRule.rename, argPatterns,
    m.fn_name, m.fn_arity, List.map_map, Function.comp_def, GFact.rename, GTerm.rename_metaVar,
    GTerm.rename_func, List.map_cons, List.map_nil]

theorem map_withRules (extra : List (GLawfulProtocolRule Sig₁)) :
    (withRules Sig₁ extra).map (·.rename m) =
      [fr Sig₂, recv Sig₂, send Sig₂, pub Sig₂, fresh Sig₂] ++
        Sig₁.funSymbols.map (fun f => apply Sig₂ (m.fn f)) ++ extra.map (·.rename m) := by
  simp only [withRules, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, lawfulRule_apply]
  rfl

/-- **The attacker's rules with the renamed extra rules are the renamed attacker's rules.** -/
theorem mem_withRules_iff {m' : SigMap Sig₂ Sig₁} (hr : m.LeftInv m')
    (extra : List (GLawfulProtocolRule Sig₁)) (r : GLawfulProtocolRule Sig₂) :
    r ∈ withRules Sig₂ (extra.map (·.rename m)) ↔
      ∃ r₁ ∈ withRules Sig₁ extra, r = r₁.rename m := by
  have h : (∃ r₁ ∈ withRules Sig₁ extra, r = r₁.rename m) ↔
      r ∈ (withRules Sig₁ extra).map (·.rename m) := by
    simp only [List.mem_map, eq_comm]
  rw [h, map_withRules]
  simp only [withRules, List.mem_append, List.mem_map]
  have hmid : (∃ g ∈ Sig₂.funSymbols, apply Sig₂ g = r) ↔
      (∃ f ∈ Sig₁.funSymbols, apply Sig₂ (m.fn f) = r) := by
    constructor
    · rintro ⟨g, -, rfl⟩
      exact ⟨m'.fn g, Sig₁.funSymbols_complete _, by rw [hr.fn]⟩
    · rintro ⟨f, -, rfl⟩
      exact ⟨m.fn f, Sig₂.funSymbols_complete _, rfl⟩
  rw [hmid]

/-- Equations renamed both ways, from one renamed list. -/
theorem EqIso.of_map {m' : SigMap Sig₂ Sig₁} (hl : m'.LeftInv m) (hr : m.LeftInv m')
    (E₁ : Equations Sig₁.toGTermSignature) : EqIso m m' E₁ (E₁.rename m.fn) where
  left := hl
  right := hr
  fwd _ he := he
  bwd e he := by rwa [equations_leftInv m hl] at he

/-- **Textbook attackers related by renaming**: the second's theory rules, protocol rules,
equations and restrictions are the first's, renamed. -/
theorem iso_of {m' : SigMap Sig₂ Sig₁} (hl : m'.LeftInv m) (hr : m.LeftInv m')
    (extra P : List (GLawfulProtocolRule Sig₁)) (E : Equations Sig₁.toGTermSignature)
    (Φ : List (TraceFormula Sig₁)) :
    Iso m m' (withRules Sig₁ extra ++ P) E Φ
      (withRules Sig₂ (extra.map (·.rename m)) ++ P.map (·.rename m)) (E.rename m.fn)
      (Φ.map (formula m)) where
  eqs := EqIso.of_map m hl hr E
  rules := by
    intro r
    simp only [List.mem_append]
    constructor
    · rintro (h | h)
      · obtain ⟨r₁, hr₁, rfl⟩ := (mem_withRules_iff m hr extra r).1 h
        exact ⟨r₁, .inl hr₁, rfl⟩
      · obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.1 h
        exact ⟨r₁, .inr hr₁, rfl⟩
    · rintro ⟨r₁, hr₁ | hr₁, rfl⟩
      · exact .inl ((mem_withRules_iff m hr extra _).2 ⟨r₁, hr₁, rfl⟩)
      · exact .inr (List.mem_map_of_mem hr₁)
  restrictions := by
    intro φ
    simp only [List.mem_map, eq_comm]

end Tamalean.Metatheory.SymbolRenaming
