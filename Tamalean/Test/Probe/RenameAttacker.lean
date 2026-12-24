module

public import Tamalean.Test.Probe.RenameSemantics

/-!
# Probe: renaming a model's symbols — the textbook attacker

The textbook attacker's rules at the renamed theories are the renamed rules (as members): its
five fixed rules rename to themselves, the rule applying `f` to the rule applying `f`'s image, and
the theories' attacker rules to theirs.  So a model against the Dolev–Yao attacker, renamed, is
one again (`rnDYModel`), and both kinds of lemma transfer (`dy_holds_iff`, `dy_sat_iff`).
-/

@[expose] public section

namespace Tamalean.Test.Probe.Rename

open Tamalean.Spec TextbookAttacker

variable {Sig₁ Sig₂ : GProtocolSignature} (m : SigMap Sig₁ Sig₂)

theorem rnLawful_fr : rnLawful m (fr Sig₁) = fr Sig₂ := rfl
theorem rnLawful_recv : rnLawful m (recv Sig₁) = recv Sig₂ := rfl
theorem rnLawful_send : rnLawful m (send Sig₁) = send Sig₂ := rfl
theorem rnLawful_pub : rnLawful m (pub Sig₁) = pub Sig₂ := rfl
theorem rnLawful_fresh : rnLawful m (fresh Sig₁) = fresh Sig₂ := rfl

/-- The rule applying `f`, renamed, applies `f`'s image. -/
theorem rnLawful_apply (f : Sig₁.FunSym) : rnLawful m (apply Sig₁ f) = apply Sig₂ (m.fn f) := by
  simp only [rnLawful, apply, applyRule, rnRule, argPatterns, m.fn_name, m.fn_arity,
    List.map_map, Function.comp_def, rnFact, rn_metaVar, rn_func, List.map_cons, List.map_nil]

/-- The attacker's rules, renamed: the fixed rules, the rules applying the images of the
symbols, and the renamed theories' rules. -/
theorem map_rules (theories : List (Theory Sig₁)) :
    (rules Sig₁ theories).map (rnLawful m) =
      [fr Sig₂, recv Sig₂, send Sig₂, pub Sig₂, fresh Sig₂] ++
        Sig₁.funSymbols.map (fun f => apply Sig₂ (m.fn f)) ++
        (theories.map (rnTheory m)).flatMap (·.attackerRules) := by
  simp only [rules, List.map_append, List.map_cons, List.map_nil, rnLawful_fr, rnLawful_recv,
    rnLawful_send, rnLawful_pub, rnLawful_fresh, List.map_map, Function.comp_def, rnLawful_apply,
    List.map_flatMap, List.flatMap_map, rnTheory]

/-- **The attacker's rules at the renamed theories are the renamed rules.** -/
theorem mem_rules_rn {m' : SigMap Sig₂ Sig₁} (hR : m.LeftInv m') (theories : List (Theory Sig₁))
    (r : GLawfulProtocolRule Sig₂) :
    r ∈ rules Sig₂ (theories.map (rnTheory m)) ↔
      ∃ r₁ ∈ rules Sig₁ theories, r = rnLawful m r₁ := by
  have h : (∃ r₁ ∈ rules Sig₁ theories, r = rnLawful m r₁) ↔
      r ∈ (rules Sig₁ theories).map (rnLawful m) := by
    simp only [List.mem_map, eq_comm]
  rw [h, map_rules]
  simp only [rules, List.mem_append, List.mem_map]
  have hmid : (∃ g ∈ Sig₂.funSymbols, apply Sig₂ g = r) ↔
      (∃ f ∈ Sig₁.funSymbols, apply Sig₂ (m.fn f) = r) := by
    constructor
    · rintro ⟨g, -, rfl⟩
      exact ⟨m'.fn g, Sig₁.funSymbols_complete _, by rw [hR.fn]⟩
    · rintro ⟨f, -, rfl⟩
      exact ⟨m.fn f, Sig₂.funSymbols_complete _, rfl⟩
  rw [hmid]

/-- **A Dolev–Yao model with its symbols renamed**: the renamed theories, protocol rules and
restrictions, against the textbook attacker. -/
def rnDYModel (M : DYModel Sig₁) : DYModel Sig₂ where
  theories := M.theories.map (rnTheory m)
  protocolRules := M.protocolRules.map (rnLawful m)
  restrictions := M.restrictions.map (rnFormula m)
  protocol := by
    have := M.protocol
    simp only [List.all_map, Function.comp_def, rnLawful] at this ⊢
    exact this

theorem rnDYModel_equations (M : DYModel Sig₁) :
    (rnDYModel m M).equations = M.equations.map (rnEq m) := by
  simp [rnDYModel, Model.equations, rnTheory, List.map_flatMap, List.flatMap_map]

/-- **A Dolev–Yao model and its renaming are related both ways.** -/
theorem modelIso_rnDYModel {m' : SigMap Sig₂ Sig₁} (hl : m'.LeftInv m) (hr : m.LeftInv m')
    (M : DYModel Sig₁) : ModelIso m m' M.toModel (rnDYModel m M).toModel where
  eqs :=
    { left := hl, right := hr
      fwd := fun e he => by
        rw [rnDYModel_equations]; exact List.mem_map_of_mem he
      bwd := fun e he => by
        rw [rnDYModel_equations] at he
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 he
        rwa [rnEq_leftInv m hl] }
  rules := by
    intro r
    simp only [Model.rules, List.mem_append]
    rw [(rnDYModel m M).isDY, M.isDY]
    constructor
    · rintro (h | h)
      · obtain ⟨r₁, hr₁, rfl⟩ := (mem_rules_rn m hr M.theories r).1 h
        exact ⟨r₁, .inl hr₁, rfl⟩
      · obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.1 h
        exact ⟨r₁, .inr hr₁, rfl⟩
    · rintro ⟨r₁, hr₁ | hr₁, rfl⟩
      · exact .inl ((mem_rules_rn m hr M.theories _).2 ⟨r₁, hr₁, rfl⟩)
      · exact .inr (List.mem_map_of_mem hr₁)
  restrictions := by
    intro φ
    simp only [rnDYModel, List.mem_map, eq_comm]

/-- **An all-traces lemma holds of a Dolev–Yao model iff its renaming holds of the renamed
model.** -/
theorem dy_holds_iff {m' : SigMap Sig₂ Sig₁} (hl : m'.LeftInv m) (hr : m.LeftInv m')
    (M : DYModel Sig₁) (φ : TraceFormula Sig₁) :
    (rnDYModel m M).Holds (rnFormula m φ) ↔ M.Holds φ :=
  (modelIso_rnDYModel m hl hr M).holds_iff φ

/-- **An exists-trace lemma holds of a Dolev–Yao model iff its renaming holds of the renamed
model.** -/
theorem dy_sat_iff {m' : SigMap Sig₂ Sig₁} (hl : m'.LeftInv m) (hr : m.LeftInv m')
    (M : DYModel Sig₁) (ψ : TraceFormula Sig₁) :
    (rnDYModel m M).Sat (rnFormula m ψ) ↔ M.Sat ψ :=
  (modelIso_rnDYModel m hl hr M).sat_iff ψ

end Tamalean.Test.Probe.Rename
