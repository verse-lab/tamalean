module

public import Tamalean.Test.Attacker.UnionGap
public import Tamalean.Metatheory.Proof.Invariants.FreshOrigin
meta import Tamalean.Test.Attacker.UnionGap
meta import Tamalean.Metatheory.Proof.Invariants.FreshOrigin
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Without the union deconstruction, `secret_s` is a theorem

`UnionGap` checks Tamarin's attack on `secret_s` of `spthy/union_gap.spthy`.  This file is the
other half: over the model's rules without the union deconstruction `d_mun` (Tamarin's
`d_union`), **`secret_s` holds** (`secret_s_before`).  So the rule is no matter of proof search:
without it the attacker is too weak, and the model's meaning is wrong, in the unsafe
direction.

The proof is by hand, an induction over attacker knowledge
(`KnowledgeInvariant.knowledge_induction`) with the invariant that the attacker knows no term
from which the pair projections reach the secret (`Reach`):

* a construction at the union concludes a union, which is no name and no pair
  (`not_reach_union`), and so does the reception of `R`'s output `~s ++ 'a'`: with no rule that
  takes a union apart, the secret inside it is out of reach;
* a pair is reached from one of its components, and a projection's result from its pair;
* a name the attacker generated himself is none that `R` drew (`Consumes.same_rule`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Attacker.UnionGap.Before

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.KnowledgeInvariant
  Tamalean.Engine.KnowledgeInvariant

/-! ## The registry without the rule -/

/-- The registry without the union deconstruction: the model's rules without `d_mun`, over the
same theory. -/
@[expose] def registry₀ : GRuleRegistry protocolSig where
  rules := defaultAttackerRules protocolSig axioms ++ [R]

/-- Its normalizer is the model's. -/
instance : RegistryCarrier registry₀ := ⟨registry.theory⟩

example : registry₀.rules = registry.rules.filter (·.name != "d_mun") := by decide

/-- Its statements are modulo the same equations. -/
instance : ModuloTheory registry₀ where
  equations := rtheory.equations

instance : LawfulCarrier registry₀ :=
  LawfulCarrier.ofCarrier registry₀ _ rfl
    (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm) (fun _ => rfl) (fun _ => rfl)

theorem freshPayload₀ : registry₀.freshPayloadCheck = true := by decide

theorem split₀ : ProtocolSplit registry₀ axioms [R] := ⟨rfl, by decide⟩

theorem frFromFresh₀ : registry₀.frFromFresh :=
  GRuleRegistry.frFromFresh_of_default (protoRules := [R]) rfl (by decide)

/-! ## The lemma -/

/-- The formula of `secret_s`. -/
def secretFormula : TraceFormula protocolSig :=
  .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Secret [.metaVar ⟨0⟩]) ⟨0⟩)
    (.neg (.exT ⟨1⟩ (.action (.K (.metaVar ⟨0⟩)) ⟨1⟩)))))

/-- The reader states it, renamed back to the model's symbols, as the model's statement, against
the textbook attacker. -/
example : Lemmas.secret_s =
    model.Holds (SymbolRenaming.formula (SymbolRenaming.ofNumbered symbols) secretFormula) := rfl

/-! ## The invariant -/

abbrev Term := protocolSig.GTerm
abbrev N : Term → Term := registry₀.theory.normTerm

/-- The name `~n` is reached from a term by the pair projections. -/
inductive Reach (n : Nat) : Term → Prop
  | here : Reach n (.fresh n)
  | fst {a b : Term} : Reach n a → Reach n (.func Fun.pair [a, b])
  | snd {a b : Term} : Reach n b → Reach n (.func Fun.pair [a, b])

/-- **A union's normal form is a union**: no name, and no pair. -/
theorem not_reach_union (n : Nat) (as : List Term) : ¬ Reach n (N (.func Fun.mun as)) := by
  have h : Spine.topShape (N (.func Fun.mun as)) = some (Fun.mun, as.length) :=
    rtheory.gated.shape Fun.mun (by decide) as
  intro hr
  generalize N (.func Fun.mun as) = t at h hr
  cases hr <;> simp [Spine.topShape] at h <;> exact absurd h.1 (by decide +kernel)

/-- Normalization is argument-wise at `pair`. -/
theorem norm_pair (as : List Term) : N (.func Fun.pair as) = .func Fun.pair (as.map N) :=
  registry₀.theory.argwise_sound Fun.pair rfl as

/-- A constructed term the projections reach `~n` from has an argument they reach it from: the
term is a pair. -/
theorem reach_args (n : Nat) (f : Fun) (as : List Term) (hf : protocolSig.isDestructor f = false)
    (h : Reach n (N (.func f as))) : ∃ a ∈ as, Reach n (N a) := by
  have hmem := protocolSig.funSymbols_complete f
  rw [show protocolSig.funSymbols = [Fun.pair, Fun.fst, Fun.snd, Fun.mun] by decide +kernel] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · rw [norm_pair] at h
    generalize hx : GTerm.func Fun.pair (as.map N) = x at h
    cases h with
    | here => cases hx
    | fst ha =>
        injection hx with _ hargs
        match as, hargs with
        | [a, b], hargs =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
            exact ⟨a, by simp, hargs.1 ▸ ha⟩
    | snd hb =>
        injection hx with _ hargs
        match as, hargs with
        | [a, b], hargs =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
            exact ⟨b, by simp, hargs.2 ▸ hb⟩
  · exact absurd hf (by decide +kernel)
  · exact absurd hf (by decide +kernel)
  · exact absurd h (not_reach_union n as)

variable {dt : GDetailedTrace protocolSig}

/-- The attacker generated `~n` himself before step `p`. -/
def Generated (dt : GDetailedTrace protocolSig) (n : Nat) (p : Nat) : Prop :=
  ∃ q, ∃ hq : q < dt.length, q < p ∧ (dt[q]'hq).lawfulRule = AttackerRules.genFresh protocolSig ∧
    GFact.Fr (.fresh n) ∈ (dt[q]'hq).premise

theorem Generated.mono {n p p' : Nat} (hle : p ≤ p') (h : Generated dt n p) :
    Generated dt n p' := by
  obtain ⟨q, hq, hqp, hr, hFr⟩ := h
  exact ⟨q, hq, Nat.lt_of_lt_of_le hqp hle, hr, hFr⟩

/-- The invariant with the log disjunct, by `knowledge_induction`. -/
theorem reach_logged (htr : registry₀.DetailedTraces dt) (n : Nat) :
    ∀ p T, Reach n T → KnownAt registry₀ dt p T →
      Generated dt n p ∨ LoggedBefore dt (.fresh n) p := by
  refine knowledge_induction freshPayload₀ split₀ htr _
    (fun p => Generated dt n p ∨ LoggedBefore dt (.fresh n) p)
    (fun p p' hle h => h.imp (Generated.mono hle) (LoggedBefore.mono hle))
    ?_ ?_ ?_ ?_ (by simp) (kdPath_vacuous (by decide)) (by simp)
  · -- atoms: the atom is `~n`, and it was logged
    intro p q hq hqp T hT hatom hlab
    cases hT with
    | here => exact .inr ⟨q, hq, hqp, hlab⟩
    | fst _ => rcases hatom with h | h <;> exact h.elim
    | snd _ => rcases hatom with h | h <;> exact h.elim
  · -- construction: of a pair, from a component the projections reach `~n` from
    intro p below q _ hqp f as hnd hargs _ hT
    obtain ⟨a, ha, hPa⟩ := reach_args n f as hnd hT
    exact below q hqp _ hPa (.inl (hargs a ha))
  · -- reception: `R`'s output is a union
    intro p _ r hr _ hps _ _ T hOut hT
    simp only [List.mem_singleton] at hps
    rw [GStep.conclusion, hps] at hOut
    simp only [R, RRule, List.map_cons, List.map_nil, Multiset.mem_coe, List.mem_singleton,
      evalT_Out, GFact.Out.injEq, GTermPattern.eval_func] at hOut
    rw [hOut, registry₀.step_theory htr hr] at hT
    exact absurd hT (not_reach_union n _)
  · -- projection: its result is reached from its pair
    intro p below q hq hqp ax hax _ hcar _ hT
    simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl
    · have hc : KDAt registry₀ dt q
          (N (.func Fun.pair [(dt[q]'hq).valuation ⟨0⟩, (dt[q]'hq).valuation ⟨1⟩])) :=
        hcar (.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (by decide) (by decide)
      rw [norm_pair] at hc
      exact below q hqp _ (.fst hT) (.inr hc)
    · have hc : KDAt registry₀ dt q
          (N (.func Fun.pair [(dt[q]'hq).valuation ⟨0⟩, (dt[q]'hq).valuation ⟨1⟩])) :=
        hcar (.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (by decide) (by decide)
      rw [norm_pair] at hc
      exact below q hqp _ (.snd hT) (.inr hc)

/-- **The attacker knows no term from which the projections reach a name he did not generate
himself.** -/
theorem reach_generated (htr : registry₀.DetailedTraces dt) (n : Nat) :
    ∀ p T, Reach n T → KnownAt registry₀ dt p T → Generated dt n p :=
  eliminate_logged split₀ htr (Reach n) (Generated dt n) (fun _ _ hle h => h.mono hle)
    .here (by simp [GTerm.IsConst]) (reach_logged htr n)
    (fun f as hnd h => reach_args n f as hnd h)
    (fun q hq hr hFr => ⟨q, hq, Nat.lt_succ_self q, hr, hFr⟩)

/-! ## The theorem -/

/-- Only `isend` logs `K`. -/
theorem k_logged_isend :
    (registry₀.rules.all fun r => r.rule.actions.all fun a => match a with
      | .K _ => decide (r = AttackerRules.isend protocolSig)
      | _ => true) = true := by decide

/-- **`secret_s`, over the rules without the union deconstruction, in the checker's reading.** -/
theorem secret_s_checker : secretFormula.Holds registry₀ := by
  intro dt htr hfu
  simp only [secretFormula, TraceFormula.evalT]
  intro s _ i hS
  rintro ⟨j, hK⟩
  simp [TermValuation.set, TimeValuation.set, registry₀.theory.normTerm_idempotent,
    GActionPattern.evalT, GTheory.normAction_eq, GAction.eval, GAction.mapTerms] at hS hK
  -- the step that logged `Secret` is `R`, which consumed `Fr` of the secret: a fresh name
  obtain ⟨hi, hmemS, hruleS, -, s₁, hpreS, hpremS⟩ := actionAtIdx_origin htr hS
  have hR := protoAction_emitter split₀ hruleS hmemS
  simp only [List.mem_singleton] at hR
  have hthi : (dt[i]'hi).theory = registry₀.theory := registry₀.step_theory htr hi
  rw [GStep.label, hR] at hmemS
  simp [R, RRule, hthi] at hmemS
  have hFr : GFact.Fr (N s) ∈ (dt[i]'hi).premise := by
    rw [GStep.mem_premise, hR]
    exact ⟨.Fr (.metaVar ⟨0⟩), by simp [R, RRule], by simp [hthi, hmemS]⟩
  have hfresh := reachable_Fr_isFresh registry₀ freshPayload₀ hpreS (hpremS _ hFr)
  obtain ⟨n, hn⟩ : ∃ n, N s = .fresh n := by
    cases h : N s with
    | metaVar e => exact e.elim
    | fresh n => exact ⟨n, rfl⟩
    | const c => rw [h] at hfresh; exact hfresh.elim
    | func f as => rw [h] at hfresh; exact hfresh.elim
  -- the step that logged `K` is `isend`, which read `KU` of the secret
  obtain ⟨hj, hmemK, hruleK, -, s₂, hpreK, hpremK⟩ := actionAtIdx_origin htr hK
  have hthj : (dt[j]'hj).theory = registry₀.theory := registry₀.step_theory htr hj
  obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hmemK
  have hisend : (dt[j]'hj).lawfulRule = AttackerRules.isend protocolSig := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp k_logged_isend _ hruleK) ap hap
    cases ap with
    | K p => simpa using h
    | _ => simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.eval,
        GAction.mapTerms] at hev
  rw [GStep.label, hisend] at hmemK
  simp [AttackerRules.isend, GTermPattern.x, GTermPattern.x_id, hthj, GActionPattern.evalT,
    GTheory.normAction_eq, GAction.eval, GAction.mapTerms] at hmemK
  have hKU : GFact.KU (N s) ∈ (dt[j]'hj).premise := by
    rw [GStep.mem_premise, hisend]
    exact ⟨.KU GTermPattern.x, by simp [AttackerRules.isend], by
      simp [GTermPattern.x, hthj, hmemK]⟩
  -- so the attacker generated the name himself, and `R` did not draw it
  rw [hn] at hFr hKU
  obtain ⟨q, hq, -, hgen, hFrq⟩ :=
    reach_generated htr n j _ .here (.inl ⟨s₂, hpreK, hpremK _ hKU⟩)
  have hsame := Consumes.same_rule frFromFresh₀ htr hfu
    (⟨hq, hFrq⟩ : Consumes dt q (.fresh n)) ⟨hi, hFr⟩
  rw [hgen, hR] at hsame
  exact absurd hsame (by decide)

/-- **`secret_s` is a theorem without the rule**: over the rules without the union
deconstruction, modulo the model's equations, the lemma holds. -/
theorem secret_s_before : ModuloTheory.Holds registry₀ secretFormula :=
  ModuloTheory.holds_of_checker registry₀ secret_s_checker

/-- With the rule it is false (`UnionGap.secret_s_attack`): against the model's textbook attacker,
as the reader states it, and so against the model's attacker, by the bridges. -/
example : ¬ ModuloTheory.Holds registry secretFormula := fun h =>
  secret_s_attack <| (model_holds_iff (by decide +kernel)).mpr <|
    (TextbookAttacker.holds_iff (by decide)).mpr ((ModuloTheory.holds_iff registry _).mp h)

/--
info: 'Tamalean.Test.Attacker.UnionGap.Before.secret_s_before' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secret_s_before

end Tamalean.Test.Attacker.UnionGap.Before
