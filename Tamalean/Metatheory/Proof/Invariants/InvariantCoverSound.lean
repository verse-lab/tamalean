module

public import Tamalean.Engine.Proof.Invariants.InvariantCover
import Tamalean.Metatheory.Proof.Invariants.ExposureCoverSound
import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Normalized.Origination
public import Mathlib.Data.List.GetD

/-!
# A forward invariant checked once per model: the proofs

That the environment is sound, that every step keeps the invariant, and so that it holds on every
valid trace.  The code they are about is in `InvariantCover.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.InvariantCover
open Tamalean.Engine Tamalean.Engine.InvariantCover

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {A : Type}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Meaning -/

/-- The meaning of a domain: `γ a t` for a normalized term `t`. -/
structure Sound (D : CoverDomain Sig A) (T : GTheory Sig) (γ : A → Sig.GTerm → Prop) : Prop where
  top : ∀ t, γ D.top t
  bot : ∀ t, ¬ γ D.bot t
  le : ∀ a b t, D.le a b = true → γ a t → γ b t
  meet : ∀ a b t, γ a t → γ b t → γ (D.meet a b) t
  pubC : ∀ t : Sig.GTerm, t.IsConst → γ D.pubC t
  eval : ∀ (env : TermMetaId → A) (ρ : Sig.TermValuation) (p : Sig.GTermPattern),
    (∀ m, γ (env m) (T.normTerm (ρ m))) → γ (D.eval env p) (T.normTerm (p.eval ρ))
  dec : ∀ (p : Sig.GTermPattern) (a : A) (ρ : Sig.TermValuation),
    γ a (T.normTerm (p.eval ρ)) → ∀ e ∈ D.dec p a, γ e.2 (T.normTerm (ρ e.1))

/-- `~n`'s `Fr` was consumed by a step of a rule named in `names`. -/
def EphUse (names : List String) (dt : GDetailedTrace Sig) (n : Nat) : Prop :=
  ∃ r, ∃ hr : r < dt.length, GFact.Fr (.fresh n : Sig.GTerm) ∈ filterLinear (dt[r]'hr).premise ∧
    names.contains (dt[r]'hr).lawfulRule.rule.name = true

/-- The invariant a table describes, on one ground fact.  It admits no `K` fact, the textbook
attacker's knowledge, which no state of a registry below it holds
(`GRuleRegistry.noK_of_reachable`). -/
def FactInv (D : CoverDomain Sig A) (γ : A → Sig.GTerm → Prop) (P : PosTable Sig A) :
    GFact Sig → Prop
  | .KU t | .KD t | .In t | .Out t => γ D.know t
  | .K _ => False
  | .Fr _ => True
  | .ProtoFact s args => ∀ j a, args[j]? = some a → γ (P.get D.top s j) a

section Soundness

variable {D : CoverDomain Sig A} {names : List String} {P : PosTable Sig A}
  {T : GTheory Sig} {γ : A → Sig.GTerm → Prop}

theorem foldl_meet_sound (hγ : Sound D T γ) {t : Sig.GTerm} :
    ∀ (l : List A) (a : A), γ a t → (∀ b ∈ l, γ b t) → γ (l.foldl D.meet a) t
  | [], _, ha, _ => ha
  | b :: l, a, ha, hl => foldl_meet_sound hγ l (D.meet a b) (hγ.meet a b t ha (hl b (by simp)))
      (fun c hc => hl c (by simp [hc]))

theorem posTable_sound {s : Sig.FactSym} {args : List Sig.GTerm}
    (h : FactInv D γ P (.ProtoFact s args)) {q : Sig.GTerm} {j : Nat} (hq : args[j]? = some q) :
    γ (P.get D.top s j) q := h j q hq

/-- **Environment soundness**: every class the premises and side conditions give a
metavariable holds of its normalized value. -/
theorem envOf_sound (hγ : Sound D T γ) (step : GStep Sig) (hthy : step.theory = T)
    (hside : step.sideConditionsHold)
    (hprem : ∀ g ∈ step.premise, FactInv D γ P g)
    (hfr : ∀ m, GFactPattern.Fr (.metaVar m) ∈ step.lawfulRule.rule.premises →
      γ (if names.contains step.lawfulRule.rule.name then D.frIn else D.frOut)
        (T.normTerm (step.valuation m))) :
    ∀ m, γ (envOf D names P step.lawfulRule m) (T.normTerm (step.valuation m)) := by
  intro m
  set ρ := step.valuation
  set R := step.lawfulRule
  refine foldl_meet_sound hγ _ _ (hγ.top _) ?_
  intro b hb
  simp only [contribs, List.mem_append, List.mem_flatMap] at hb
  rcases hb with hb | ⟨F, hF, hb⟩
  · split at hb
    · rename_i hc
      simp only [List.mem_singleton] at hb
      subst hb
      have := hside _ hc
      rw [hthy] at this
      simpa [GTermCondition.evalT, GTermPattern.eval_metaVar] using hγ.pubC _ this
    · simp at hb
  · have hpremF : F.evalT T ρ ∈ step.premise := by
      rw [← hthy]; exact GStep.mem_premise.mpr ⟨F, hF, rfl⟩
    have hinv := hprem _ hpremF
    -- one clause per premise kind
    have hknow : ∀ p, (F = .KU p ∨ F = .KD p ∨ F = .In p ∨ F = .Out p) →
        γ D.know (T.normTerm (p.eval ρ)) := by
      intro p hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simpa [KnowledgeInvariant.evalT_KU, KnowledgeInvariant.evalT_KD,
          KnowledgeInvariant.evalT_In, KnowledgeInvariant.evalT_Out, FactInv] using hinv
    have hdecm : ∀ (p : Sig.GTermPattern) (a : A), γ a (T.normTerm (p.eval ρ)) →
        b ∈ ((D.dec p a).filter fun e => decide (e.1 = m)).map (·.2) →
        γ b (T.normTerm (ρ m)) := by
      intro p a hpa hmem
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hmem
      exact hγ.dec p a ρ hpa e he
    cases F with
    | Fr p =>
        cases p with
        | metaVar m' =>
            simp only at hb
            split at hb
            · rename_i hmm
              subst hmm
              simp only [List.mem_singleton] at hb
              subst hb
              exact hfr m' hF
            · simp at hb
        | fresh _ | const _ => simp at hb
        | func _ _ => simp at hb
    | KU p => exact hdecm p _ (hknow p (.inl rfl)) hb
    | KD p => exact hdecm p _ (hknow p (.inr (.inl rfl))) hb
    | In p => exact hdecm p _ (hknow p (.inr (.inr (.inl rfl)))) hb
    | Out p => exact hdecm p _ (hknow p (.inr (.inr (.inr rfl)))) hb
    | K p => simp at hb
    | ProtoFact s args =>
        simp only [List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hb
        obtain ⟨e, ⟨⟨⟨q, j⟩, hqj, he⟩, rfl⟩, rfl⟩ := hb
        have hinv' : FactInv D γ P (.ProtoFact s (args.map fun p => T.normTerm (p.eval ρ))) := by
          simpa [KnowledgeInvariant.evalT_ProtoFact] using hinv
        have hq : args[j]? = some q := (List.mem_zipIdx_iff_getElem?.mp hqj)
        have hcls := posTable_sound hinv' (q := T.normTerm (q.eval ρ)) (j := j)
          (by simp [List.getElem?_map, hq])
        exact hγ.dec q _ ρ hcls e he

/-- **One step preserves the invariant**: a step of a checked rule, whose premises satisfy
it, concludes only facts that satisfy it. -/
theorem step_sound [DecidableEq A] (hγ : Sound D T γ) (step : GStep Sig) (hthy : step.theory = T)
    (hside : step.sideConditionsHold)
    (hprem : ∀ g ∈ step.premise, FactInv D γ P g)
    (hfr : ∀ m, GFactPattern.Fr (.metaVar m) ∈ step.lawfulRule.rule.premises →
      γ (if names.contains step.lawfulRule.rule.name then D.frIn else D.frOut)
        (T.normTerm (step.valuation m)))
    (hcheck : ruleCheck D names P step.lawfulRule = true) :
    ∀ f ∈ step.conclusion, FactInv D γ P f := by
  have henv := envOf_sound (names := names) hγ step hthy hside hprem hfr
  intro f hf
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hf
  simp only [ruleCheck, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hcheck
  rcases hcheck with ⟨m, -, hbot⟩ | hall
  · exfalso
    have := henv m
    rw [hbot] at this
    exact hγ.bot _ this
  have hc := hall F hF
  rw [hthy]
  cases F with
  | Fr _ => simp [KnowledgeInvariant.evalT_Fr, FactInv]
  | KU q =>
      simp only [KnowledgeInvariant.evalT_KU, FactInv]
      exact hγ.le _ _ _ hc (hγ.eval _ _ q henv)
  | KD q =>
      simp only [KnowledgeInvariant.evalT_KD, FactInv]
      exact hγ.le _ _ _ hc (hγ.eval _ _ q henv)
  | In q =>
      simp only [KnowledgeInvariant.evalT_In, FactInv]
      exact hγ.le _ _ _ hc (hγ.eval _ _ q henv)
  | Out q =>
      simp only [KnowledgeInvariant.evalT_Out, FactInv]
      exact hγ.le _ _ _ hc (hγ.eval _ _ q henv)
  | K q => simp [concCheck] at hc
  | ProtoFact s args =>
      simp only [KnowledgeInvariant.evalT_ProtoFact, FactInv]
      intro j a ha
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      simp only [concCheck, List.all_eq_true] at hc
      exact hγ.le _ _ _ (hc (q, j) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hq)))
        (hγ.eval _ _ q henv)

/-- **The invariant**: with the cover check passing, every fact of every reachable state
satisfies the table's invariant.  The two freshness classes are discharged here, once, by the
registry's fresh-payload discipline and fresh-name uniqueness. -/
theorem invariant [DecidableEq A] (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hcheck : coverCheck D names P registry.rules = true)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hγ : Sound D registry.theory γ)
    (hin : ∀ n, EphUse names dt n → γ D.frIn (.fresh n))
    (hout : ∀ n, ¬ EphUse names dt n → γ D.frOut (.fresh n)) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      ∀ f ∈ s, FactInv D γ P f := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro s hpre f hf
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
  have hthy := registry.step_theory htr hp
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨s0, _s1, hpre0, htrans⟩ := hsteps.decompose hp
  have hprem : ∀ g ∈ (dt[p]'hp).premise, FactInv D γ P g :=
    fun g hg => ih p hpi hpre0 g (htrans.premise_avail g hg)
  refine step_sound hγ (dt[p]'hp) hthy hside hprem ?_
    (List.all_eq_true.mp hcheck _ hrule) f hconcl
  -- the freshness classes
  intro m hFm
  have hFr : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
      (dt[p]'hp).premise := by
    have := GStep.mem_premise.mpr ⟨_, hFm, rfl⟩
    rwa [hthy, KnowledgeInvariant.evalT_Fr, GTermPattern.eval_metaVar] at this
  have hfresh := reachable_Fr_isFresh registry hpayload hpre0 (htrans.premise_avail _ hFr)
  obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm ((dt[p]'hp).valuation m) = .fresh n := by
    revert hfresh
    cases registry.theory.normTerm ((dt[p]'hp).valuation m) with
    | metaVar e => exact e.elim
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  have hlin : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[p]'hp).premise := by
    rw [hn] at hFr
    exact Multiset.mem_filter.mpr ⟨hFr, by simp [GFact.isPersistent]⟩
  rw [hn]
  split
  · rename_i hname
    exact hin n ⟨p, hp, hlin, hname⟩
  · rename_i hname
    refine hout n ?_
    rintro ⟨r, hr, hFr', hname'⟩
    have := fresh_consumed_unique hwf htr hfu hp hr hlin hFr'
    subst this
    exact hname hname'

end Soundness

/-! ## Honest names in a refutation context -/

section Context

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

theorem ephSlotN_sound {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hpayload : registry.freshPayloadCheck = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {names : List String} {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {m : TermMetaId}
    (h : ephSlotN names ctx m = true) :
    ∃ n, registry.theory.normTerm (tv m) = .fresh n ∧ EphUse names dt n := by
  obtain ⟨c, hc, hcm⟩ := List.any_eq_true.mp h
  cases c with
  | node s k =>
    obtain ⟨t, ht, htm⟩ := List.any_eq_true.mp hcm
    split at htm
    · rename_i m'
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at htm
      obtain ⟨rfl, d, hd, hdm⟩ := htm
      split at hdm
      · rename_i s' nd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdm
        obtain ⟨rfl, hr⟩ := hdm
        obtain ⟨hlt, hmem0⟩ := Node.premise_mem htr (henv _ hc)
          (Node.fr_mem_premises_of_freshTaken ht)
        obtain ⟨_, hrule, -⟩ := henv _ hd
        have hmem' : GFact.Fr (registry.theory.normTerm (tv m')) ∈
            filterLinear (dt[iv s']'hlt).premise :=
          Multiset.mem_filter.mpr ⟨by simpa [KnowledgeInvariant.evalT_Fr] using hmem0, rfl⟩
        have hfresh : (registry.theory.normTerm (tv m')).IsFresh := by
          have htr' := htr
          obtain ⟨_final, hsteps⟩ := htr'
          obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hlt
          exact reachable_Fr_isFresh registry hpayload hpre0
            (htransition.premise_avail _ (Multiset.mem_filter.mp hmem').1)
        obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm (tv m') = .fresh n := by
          revert hfresh
          cases registry.theory.normTerm (tv m') with
          | metaVar e => exact e.elim
          | fresh n => intro _; exact ⟨n, rfl⟩
          | const _ => intro h; simp [GTerm.IsFresh] at h
          | func _ _ => intro h; simp [GTerm.IsFresh] at h
        rw [hn] at hmem'
        exact ⟨n, hn, iv s', hlt, hmem', by rw [hrule]; exact hr⟩
      · simp at hdm
    · simp at htm
  | _ => simp at hcm

end Context

end Tamalean.Metatheory.InvariantCover
