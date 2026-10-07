import Tamalean.Engine.Proof.Checker.RedundancyFresh
import Tamalean.Core.Proof.Checker.RedundancyPairingSound
import Tamalean.Core.Normalized.WellFormed

/-!
# Fresh names: the proofs

The fresh-names criterion (`freshNamesCriterion`), what it needs of a registry
(`FreshNames.Requirements`), its redundancy elimination (`freshEliminate`) and the proofs that it
keeps traces valid, establishes the criterion and keeps the labels without `KU` actions and
pairing's criterion, the forbidden pattern `kdFresh`, and the package (`freshNames`).  The code
they are about is in `RedundancyFresh.lean`.
-/

namespace Tamalean.Core

open Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature} {TSig : GTermSignature}

/-! ## Fresh names in terms -/

/-- A subterm of a term without fresh names has none. -/
theorem GTerm.freshFree_of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t)
    (ht : t.freshFree = true) : u.freshFree = true := by
  induction hsub with
  | refl => exact ht
  | @func f args a ha _ ih =>
      refine ih ?_
      rw [GTerm.freshFree_func, List.all_eq_true] at ht
      exact ht a ha

/-- A public constant has no fresh name. -/
theorem GTerm.freshFree_of_isConst {t : GTerm TSig} (h : t.IsConst) : t.freshFree = true := by
  cases t with
  | const => rfl
  | fresh => exact absurd h id
  | func => exact absurd h id

/-- An instance of a pattern without fresh names at values without fresh names has none. -/
theorem GTermPattern.freshFree_eval {tv : TermValuation TSig} :
    ∀ p : GTermPattern TSig, p.freshFree = true →
      (∀ m ∈ p.metas, (tv m).freshFree = true) → (p.eval tv).freshFree = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact h m (by simp)
  | concrete t => intro hc _; exact hc
  | func f args ih =>
      intro hf hm
      rw [GTermPattern.freshFree_func, List.all_eq_true] at hf
      rw [GTermPattern.eval_func, GTerm.freshFree_func, List.all_eq_true]
      intro b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact ih q hq (hf q hq) fun m hmq =>
        hm m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hmq⟩)

/-! ## The criterion -/

/-- **Every `KD` the step concludes has a fresh name**: Tamarin's forbidden-`KD` condition for
one step. -/
def KDHasFreshName (st : GStep Sig) : Prop :=
  ∀ t, GFact.KD t ∈ st.conclusion → t.freshFree = false

/-- **The fresh-names criterion**: no step concludes `KD` of a term without a fresh name. -/
def freshNamesCriterion : GDetailedTrace Sig → Prop :=
  StepLocal KDHasFreshName

/-- The criterion reads only the steps' conclusions, so a pass that keeps conclusions keeps
it. -/
theorem freshNamesCriterion_conclusionOnly : ConclusionOnly (freshNamesCriterion (Sig := Sig)) := by
  intro dt dt' hmap h st' hst' t ht
  have hm : (st'.conclusion, st'.label) ∈ dt.map (fun st => (st.conclusion, st.label)) := by
    rw [hmap]
    exact List.mem_map_of_mem hst'
  obtain ⟨st, hst, heq⟩ := List.mem_map.mp hm
  have hc : st.conclusion = st'.conclusion := congrArg Prod.fst heq
  exact h st hst t (hc ▸ ht)

/-! ## What the package needs of the registry -/

namespace FreshNames

/-- The term of a `KD` fact pattern. -/
def kdArg? : GFactPattern Sig → Option Sig.GTermPattern
  | .KD p => some p
  | _ => none

/-- The rule neither reads nor concludes `KD`. -/
def noKD (r : GProtocolRule Sig) : Bool :=
  (r.premises.filterMap kdArg?).isEmpty && r.conclusions.all fun C => (kdArg? C).isNone

/-- **The closure, for one rule**: it logs nothing, concludes at most one fact, and that fact is
`KD c` for a `c` without fresh names in its concrete parts, whose metavariables are all in each
`KD` premise.  An instance with a `KD` premise without fresh names then concludes a `KD`
without fresh names. -/
def kdClosed (r : GProtocolRule Sig) : Bool :=
  r.actions.isEmpty && decide (r.conclusions.length ≤ 1) &&
    r.conclusions.all fun C => match kdArg? C with
      | some c => c.freshFree && (r.premises.filterMap kdArg?).all fun p =>
          c.metas.all p.metas.contains
      | none => false

/-- **What fresh names need of one rule**: it is `coerce` (which the elimination replaces), or
it does not touch `KD`, or it is closed (`kdClosed`). -/
def ruleOkB (r : GLawfulProtocolRule Sig) : Bool :=
  decide (r = AttackerRules.coerce Sig) || noKD r.rule || kdClosed r.rule

/-- **What fresh names need of a registry**, decided once per model: a structural normalizer,
variable origination, `pub`, the construction rule of every constructor, and every rule
`ruleOkB`. -/
def okB (registry : GRuleRegistry Sig) : Bool :=
  registry.theory.constructorStructural && decide registry.Grounded &&
    decide (AttackerRules.pub Sig ∈ registry.rules) &&
    Sig.funSymbols.all (fun f => match h : Sig.isDestructor f with
      | false => decide (AttackerRules.kuApply Sig f h ∈ registry.rules)
      | true => true) &&
    registry.rules.all ruleOkB

/-- **A registry's evidence that it passes the package's requirements** (`okB`), decided by the
kernel.  A structure in `Type` holding the proof, so that the built-in criteria can take it as an
option (`Builtin.criteria`). -/
structure Requirements (registry : GRuleRegistry Sig) : Type where
  ok : okB registry = true

namespace Requirements

variable {registry : GRuleRegistry Sig} (hr : Requirements registry)
include hr

private theorem parts : registry.theory.constructorStructural = true ∧ registry.Grounded ∧
    AttackerRules.pub Sig ∈ registry.rules ∧
    (∀ f ∈ Sig.funSymbols, (match h : Sig.isDestructor f with
      | false => decide (AttackerRules.kuApply Sig f h ∈ registry.rules)
      | true => true) = true) ∧
    ∀ r ∈ registry.rules, ruleOkB r = true := by
  have h := hr.ok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hs, hg⟩, hp⟩, hk⟩, hrules⟩ := h
  exact ⟨hs, hg, hp, hk, hrules⟩

theorem structural : registry.theory.ConstructorStructural :=
  GTheory.constructorStructural_spec _ hr.parts.1

theorem grounded : registry.Grounded := hr.parts.2.1

theorem pub_mem : AttackerRules.pub Sig ∈ registry.rules := hr.parts.2.2.1

theorem kuApply_mem (f : Sig.FunSym) (hf : Sig.isDestructor f = false) :
    AttackerRules.kuApply Sig f hf ∈ registry.rules := by
  have h := hr.parts.2.2.2.1 f (Sig.funSymbols_complete f)
  split at h
  · exact of_decide_eq_true h
  · rename_i h'
    rw [hf] at h'
    cases h'

theorem ruleOk {r : GLawfulProtocolRule Sig} (hmem : r ∈ registry.rules) : ruleOkB r = true :=
  hr.parts.2.2.2.2 r hmem

end Requirements

/-- `kdArg?` names the `KD` patterns. -/
theorem kdArg?_eq_some {P : GFactPattern Sig} {p : Sig.GTermPattern} :
    kdArg? P = some p ↔ P = .KD p := by
  cases P <;> simp [kdArg?]

/-- The `KD` facts of terms without fresh names. -/
def kdFreshFree : GFact Sig → Bool
  | .KD t => t.freshFree
  | _ => false

theorem kdFreshFree_isPersistent {f : GFact Sig} (h : kdFreshFree f = true) :
    f.isPersistent = true := by
  cases f <;> simp_all [kdFreshFree]

/-- An instance of a fact pattern that is `KD` of a term without fresh names comes from a `KD`
pattern. -/
theorem kdFreshFree_evalT {T : GTheory Sig} {P : GFactPattern Sig} {v : Sig.TermValuation}
    (h : kdFreshFree (P.evalT T v) = true) :
    ∃ p, P = .KD p ∧ (T.normTerm (p.eval v)).freshFree = true := by
  cases P with
  | KD p => exact ⟨p, rfl, by simpa [kdFreshFree] using h⟩
  | In p => simp [kdFreshFree] at h
  | Out p => simp [kdFreshFree] at h
  | Fr p => simp [kdFreshFree] at h
  | KU p => simp [kdFreshFree] at h
  | ProtoFact s ps => simp [kdFreshFree] at h

theorem noKD_spec {r : GProtocolRule Sig} (h : noKD r = true) :
    (∀ P ∈ r.premises, kdArg? P = none) ∧ ∀ C ∈ r.conclusions, kdArg? C = none := by
  simp only [noKD, Bool.and_eq_true, List.isEmpty_iff, List.filterMap_eq_nil_iff,
    List.all_eq_true, Option.isNone_iff_eq_none] at h
  exact h

theorem kdClosed_spec {r : GProtocolRule Sig} (h : kdClosed r = true) :
    r.actions = [] ∧ r.conclusions.length ≤ 1 ∧ ∀ C ∈ r.conclusions, ∃ c, C = .KD c ∧
      c.freshFree = true ∧ ∀ P ∈ r.premises, ∀ p, P = .KD p → ∀ m ∈ c.metas, m ∈ p.metas := by
  simp only [kdClosed, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hact, hlen⟩, hconc⟩ := h
  refine ⟨hact, hlen, fun C hC => ?_⟩
  have hc := hconc C hC
  cases hk : kdArg? C with
  | none => rw [hk] at hc; simp at hc
  | some c =>
      rw [hk] at hc
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filterMap,
        List.contains_iff_mem] at hc
      refine ⟨c, kdArg?_eq_some.mp hk, hc.1, fun P hP p hPp m hm => ?_⟩
      exact hc.2 p ⟨P, hP, by rw [hPp]; rfl⟩ m hm

end FreshNames

open FreshNames

/-! ## The construction of `KU t` from public names -/

section Construct

variable (registry : GRuleRegistry Sig)

/-- `pub c`, as a step. -/
def pubStep (c : String) : GStep Sig :=
  ⟨AttackerRules.pub Sig, fun _ => .const c, registry.theory⟩

/-- `ku_f(args)` for a constructor `f`, as a step. -/
def kuStep (f : Sig.FunSym) (hf : Sig.isDestructor f = false) (args : List Sig.GTerm) :
    GStep Sig :=
  ⟨AttackerRules.kuApply Sig f hf, argVal args, registry.theory⟩

mutual
/-- **The construction of `KU t` from public names**: `pub` for a constant, and for an
application of a constructor the construction of its arguments, then `ku_f`.  The last step
logs `KU t`.  (A fresh name, or a destructor application, gets no construction: the
elimination never asks for one, since the terms it constructs have no fresh name and are
destructor-free.) -/
def constructKU : Sig.GTerm → GDetailedTrace Sig
  | .func f args =>
      match h : Sig.isDestructor f with
      | false => constructArgs args ++ [kuStep registry f h args]
      | true => []
  | .const c => [pubStep registry c]
  | .fresh _ => []
/-- The constructions of the terms `as`, one after the other. -/
def constructArgs : List Sig.GTerm → GDetailedTrace Sig
  | [] => []
  | a :: as => constructKU a ++ constructArgs as
end

theorem constructKU_func {f : Sig.FunSym} (hf : Sig.isDestructor f = false)
    (args : List Sig.GTerm) :
    constructKU registry (.func f args) =
      constructArgs registry args ++ [kuStep registry f hf args] := by
  rw [constructKU]
  split
  · rfl
  · rename_i h
    rw [hf] at h
    cases h

/-- The kinds of steps a construction emits: `pub` and the construction rules. -/
inductive ConstructStep : GStep Sig → Prop
  | pub (c : String) : ConstructStep (pubStep registry c)
  | ku (f : Sig.FunSym) (hf : Sig.isDestructor f = false) (args : List Sig.GTerm) :
      ConstructStep (kuStep registry f hf args)

/-- **Every step of a construction is `pub` or a construction rule.** -/
theorem constructStep_of_mem :
    ∀ (t : Sig.GTerm), ∀ st ∈ constructKU registry t, ConstructStep registry st := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro st hst; simp [constructKU] at hst
  | const c =>
      intro st hst
      simp only [constructKU, List.mem_singleton] at hst
      subst hst
      exact .pub c
  | func f args ih =>
      intro st hst
      have key : ∀ as : List Sig.GTerm, (∀ a ∈ as, a ∈ args) →
          ∀ st ∈ constructArgs registry as, ConstructStep registry st := by
        intro as
        induction as with
        | nil => intro _ st hst; simp [constructArgs] at hst
        | cons a as iha =>
            intro hsub st hst
            simp only [constructArgs, List.mem_append] at hst
            rcases hst with hst | hst
            · exact ih a (hsub a (List.mem_cons_self ..)) st hst
            · exact iha (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) st hst
      unfold constructKU at hst
      split at hst
      · rename_i hf
        rcases List.mem_append.mp hst with hst | hst
        · exact key args (fun _ h => h) st hst
        · simp only [List.mem_singleton] at hst
          subst hst
          exact .ku f hf args
      · simp at hst

namespace ConstructStep

variable {registry}

theorem rule_ne_coerce {st : GStep Sig} (hc : ConstructStep registry st) :
    st.lawfulRule ≠ AttackerRules.coerce Sig := by
  cases hc with
  | pub c =>
      intro h
      have := congrArg (·.rule.name) h
      simp [pubStep, AttackerRules.pub, AttackerRules.coerce] at this
  | ku f hf args =>
      intro h
      have := congrArg (·.rule.conclusions) h
      simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule, AttackerRules.coerce,
        List.cons.injEq, and_true] at this
      cases this

theorem label_isKU {st : GStep Sig} (hc : ConstructStep registry st) :
    ∀ a ∈ st.label, a.isKU = true := by
  cases hc with
  | pub c =>
      intro a ha
      rw [GStep.label] at ha
      simp only [pubStep, AttackerRules.pub, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton] at ha
      subst ha
      simp [evalT_actKU, GAction.isKU]
  | ku f hf args =>
      intro a ha
      rw [GStep.label] at ha
      simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule, List.map_cons,
        List.map_nil, Multiset.mem_coe, List.mem_singleton] at ha
      subst ha
      simp [evalT_actKU, GAction.isKU]

theorem noLinearPremise {st : GStep Sig} (hc : ConstructStep registry st) :
    filterLinear st.premise = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro f hf
  cases hc with
  | pub c =>
      rw [GStep.premise] at hf
      simp [pubStep, AttackerRules.pub] at hf
  | ku g hg args =>
      rw [GStep.premise] at hf
      simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule, Multiset.mem_coe,
        List.map_map, List.mem_map] at hf
      obtain ⟨_, _, rfl⟩ := hf
      simp [Function.comp_def, evalT_KU]

/-- A construction step concludes only `KU` facts. -/
theorem conclusion_KU {st : GStep Sig} (hc : ConstructStep registry st) :
    ∀ f ∈ st.conclusion, ∃ t, f = GFact.KU t := by
  intro f hf
  cases hc with
  | pub c =>
      rw [GStep.conclusion] at hf
      simp only [pubStep, AttackerRules.pub, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton] at hf
      subst hf
      simp [evalT_KU]
  | ku g hg args =>
      rw [GStep.conclusion] at hf
      simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule, List.map_cons,
        List.map_nil, Multiset.mem_coe, List.mem_singleton] at hf
      subst hf
      simp [evalT_KU]

theorem kdHasFreshName {st : GStep Sig} (hc : ConstructStep registry st) :
    KDHasFreshName st := by
  intro t ht
  obtain ⟨u, hu⟩ := hc.conclusion_KU _ ht
  cases hu

end ConstructStep

/-- A construction logs only `KU` actions: it adds nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_constructKU (t : Sig.GTerm) :
    (constructKU registry t).kuFreeLabels = [] := by
  have key : ∀ dt : GDetailedTrace Sig, (∀ st ∈ dt, ∀ a ∈ st.label, a.isKU = true) →
      dt.kuFreeLabels = [] := by
    intro dt h
    induction dt with
    | nil => rfl
    | cons st dt ih =>
        rw [show st :: dt = [st] ++ dt from rfl, GDetailedTrace.kuFreeLabels_append,
          GDetailedTrace.kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
          ih fun st' hst' => h st' (List.mem_cons_of_mem _ hst'), List.nil_append]
  exact key _ fun st hst => (constructStep_of_mem registry t st hst).label_isKU

/-- **The construction runs** from any state, for a term without fresh names that is
destructor-free and well-formed, and ends with `KU t`. -/
theorem constructKU_runs (hr : Requirements registry) :
    ∀ (t : Sig.GTerm), t.freshFree = true → t.constructorOnly = true → t.wellFormed = true →
      ∀ s : GState Sig, ∃ s', GSteps registry s (constructKU registry t) s' ∧ s.Le s' ∧
        GFact.KU t ∈ s'.persistent := by
  have hs := hr.structural
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro hf; simp [GTerm.freshFree] at hf
  | const c =>
      intro _ _ _ s
      have hside : (pubStep registry c).sideConditionsHold := by
        intro cond hcond
        simp only [pubStep, AttackerRules.pub, List.mem_singleton] at hcond
        subst hcond
        show (registry.theory.normTerm (GTerm.const c)).IsConst
        rw [hs.const c]
        trivial
      obtain ⟨s', htr, hle⟩ := GTransition.of_available (registry := registry)
        (st := pubStep registry c) hr.pub_mem rfl hside (ConstructStep.pub c).noLinearPremise
        (by intro f hf; simp [pubStep, AttackerRules.pub, GStep.premise, filterPersistent] at hf)
      refine ⟨s', GSteps.single htr, hle, htr.concluded_mem ?_ (by simp)⟩
      rw [GStep.conclusion]
      simp [pubStep, AttackerRules.pub, evalT_KU, AttackerRules.x, hs.const]
  | func f args ih =>
      intro hff hco hwf s
      rw [GTerm.freshFree_func, List.all_eq_true] at hff
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
      have hf : Sig.isDestructor f = false := by simpa using hco.1
      -- the arguments' constructions
      have key : ∀ as : List Sig.GTerm, (∀ a ∈ as, a ∈ args) → ∀ s : GState Sig,
          ∃ s', GSteps registry s (constructArgs registry as) s' ∧ s.Le s' ∧
            ∀ a ∈ as, GFact.KU a ∈ s'.persistent := by
        intro as
        induction as with
        | nil => intro _ s; exact ⟨s, by simpa [constructArgs] using GSteps.refl s,
            GState.Le.refl s, by simp⟩
        | cons a as iha =>
            intro hsub s
            have ha := hsub a (List.mem_cons_self ..)
            obtain ⟨s₁, g₁, le₁, hKUa⟩ := ih a ha (hff a ha) (hco.2 a ha) (hwf.2 a ha) s
            obtain ⟨s₂, g₂, le₂, hKUs⟩ :=
              iha (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) s₁
            refine ⟨s₂, by simpa [constructArgs] using g₁.append g₂, le₁.trans le₂, ?_⟩
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact le₂.2 hKUa
            · exact hKUs b hb
      obtain ⟨s₁, g₁, le₁, hKUs⟩ := key args (fun _ h => h) s
      have hnorm : ∀ a ∈ args, registry.theory.normTerm a = a := fun a ha =>
        GTheory.ConstructorStructural.normTerm_id _ hs a (hco.2 a ha)
      -- `ku_f` on the arguments
      have hcr : (kuStep registry f hf args).lawfulRule.rule = AttackerRules.kuApplyRule Sig f :=
        rfl
      obtain ⟨s₂, g₂, le₂, hc₂⟩ := fire_available registry
        (st := kuStep registry f hf args) (hr.kuApply_mem f hf) rfl
        (by rw [hcr]; rfl) (ConstructStep.ku f hf args).noLinearPremise
        (by
          intro F hF
          rw [GStep.premise, hcr] at hF
          simp only [AttackerRules.kuApplyRule, Multiset.mem_coe, List.map_map,
            List.mem_map, List.mem_range] at hF
          obtain ⟨k, hk, rfl⟩ := hF
          have hk' : k < args.length := by omega
          simp only [Function.comp_def, evalT_KU, GTermPattern.eval_metaVar, kuStep,
            argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          rw [hnorm _ (List.getElem_mem hk')]
          exact hKUs _ (List.getElem_mem hk'))
      refine ⟨s₂, ?_, le₁.trans le₂, hc₂ _ ?_ (by simp)⟩
      · rw [constructKU_func registry hf]
        exact g₁.append (GSteps.single g₂)
      · rw [GStep.conclusion, hcr]
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, evalT_KU, GTermPattern.eval_func, GFact.KU.injEq]
        have hargs : ((List.range (Sig.funArity f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
            (GTermPattern.eval · (argVal args)) = args := by
          rw [← hwf.1]
          exact argPats_eval args
        simp only [kuStep] at hargs ⊢
        rw [hargs, GTheory.ConstructorStructural.normTerm_id _ hs]
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
        exact ⟨by simpa using hf, hco.2⟩

end Construct

/-! ## The redundancy elimination -/

section Eliminate

variable (registry : GRuleRegistry Sig)

/-- The step is a `coerce` of a term without fresh names. -/
def coercesFreshFree (st : GStep Sig) : Bool :=
  decide (st.lawfulRule = AttackerRules.coerce Sig) && (coerceTerm st).freshFree

/-- The step reads or concludes `KD` of a term without fresh names. -/
def touchesFreshFreeKD (st : GStep Sig) : Bool :=
  st.lawfulRule.rule.premises.any (fun P => kdFreshFree (P.evalT st.theory st.valuation)) ||
    st.lawfulRule.rule.conclusions.any fun C => kdFreshFree (C.evalT st.theory st.valuation)

/-- What the elimination puts in the place of a step: the construction of a coerced term without
fresh names, nothing for any other step that reads or concludes `KD` of a term without fresh
names, and any other step itself. -/
def freshBlock (st : GStep Sig) : GDetailedTrace Sig :=
  if coercesFreshFree st then constructKU registry (coerceTerm st)
  else if touchesFreshFreeKD st then [] else [st]

/-- **The fresh-names elimination**: every `coerce` of a term without fresh names becomes its
construction from public names (`constructKU`), and every other step that reads or concludes
`KD` of a term without fresh names is removed. -/
def freshEliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite fun _ st => freshBlock registry st

variable {registry}

theorem touchesFreshFreeKD_false_premise {st : GStep Sig} (h : touchesFreshFreeKD st = false) :
    ∀ f ∈ st.premise, kdFreshFree f = false := by
  intro f hf
  obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hf
  simp only [touchesFreshFreeKD, Bool.or_eq_false_iff, List.any_eq_false] at h
  simpa using h.1 P hP

theorem touchesFreshFreeKD_false_conclusion {st : GStep Sig}
    (h : touchesFreshFreeKD st = false) : ∀ f ∈ st.conclusion, kdFreshFree f = false := by
  intro f hf
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  simp only [touchesFreshFreeKD, Bool.or_eq_false_iff, List.any_eq_false] at h
  simpa using h.2 C hC

/-- **A step the elimination removes** logs nothing and concludes only `KD` of terms without
fresh names: it is no `coerce`, so its rule is closed (`kdClosed`), and either its conclusion is
such a `KD`, or it has a `KD` premise without fresh names, whose metavariables carry every
metavariable of the conclusion. -/
theorem dropped_spec (hr : Requirements registry) {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules) (hth : st.theory = registry.theory)
    (hnc : coercesFreshFree st = false) (ht : touchesFreshFreeKD st = true) :
    st.lawfulRule.rule.actions = [] ∧ ∀ f ∈ st.conclusion, kdFreshFree f = true := by
  have hs : st.theory.ConstructorStructural := hth ▸ hr.structural
  simp only [touchesFreshFreeKD, Bool.or_eq_true, List.any_eq_true] at ht
  -- the step is no `coerce`
  have hnco : st.lawfulRule ≠ AttackerRules.coerce Sig := by
    intro hc
    rcases ht with ⟨P, hP, hPf⟩ | ⟨C, hC, hCf⟩
    · rw [hc] at hP
      simp only [AttackerRules.coerce, List.mem_singleton] at hP
      subst hP
      simp only [coercesFreshFree, hc, decide_true, Bool.true_and] at hnc
      simp only [kdFreshFree, evalT_KD, AttackerRules.x, GTermPattern.eval_metaVar] at hPf
      simp only [coerceTerm] at hnc
      rw [hnc] at hPf
      cases hPf
    · rw [hc] at hC
      simp only [AttackerRules.coerce, List.mem_singleton] at hC
      subst hC
      simp [kdFreshFree, evalT_KU] at hCf
  have hok := hr.ruleOk hmem
  simp only [ruleOkB, Bool.or_eq_true, decide_eq_true_eq, hnco, false_or] at hok
  rcases hok with hno | hcl
  · -- a rule that does not touch `KD` has no such premise or conclusion
    exfalso
    obtain ⟨hp, hc⟩ := noKD_spec hno
    rcases ht with ⟨P, hP, hPf⟩ | ⟨C, hC, hCf⟩
    · obtain ⟨p, rfl, -⟩ := kdFreshFree_evalT hPf
      exact absurd (hp _ hP) (by simp [kdArg?])
    · obtain ⟨p, rfl, -⟩ := kdFreshFree_evalT hCf
      exact absurd (hc _ hC) (by simp [kdArg?])
  · obtain ⟨hact, hlen, hconc⟩ := kdClosed_spec hcl
    refine ⟨hact, fun f hf => ?_⟩
    obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
    rcases ht with ⟨P, hP, hPf⟩ | ⟨C₀, hC₀, hCf⟩
    · -- the closure: a `KD` premise without fresh names carries the conclusion's metavariables
      obtain ⟨p, rfl, hpff⟩ := kdFreshFree_evalT hPf
      obtain ⟨c, rfl, hcff, hsub⟩ := hconc C hC
      have hco := GProtocolRule.constructorOnly_of_valid st.lawfulRule.valid
      simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
      have hpco : p.constructorOnly = true := by simpa using hco.1.1 _ hP
      have hcco : c.constructorOnly = true := by simpa using hco.2 _ hC
      rw [GTermPattern.normTerm_eval_of_structural hs p hpco] at hpff
      simp only [kdFreshFree, evalT_KD]
      rw [GTermPattern.normTerm_eval_of_structural hs c hcco]
      exact GTermPattern.freshFree_eval c hcff fun m hm =>
        GTerm.freshFree_of_subterm
          (GTermPattern.eval_subterm_of_mem_meta (fun m => st.theory.normTerm (st.valuation m))
            (hsub _ hP p rfl m hm)) hpff
    · -- the one conclusion is the `KD` without fresh names
      have hCC : C = C₀ := by
        match hcs : st.lawfulRule.rule.conclusions, hC, hC₀ with
        | [_], hC, hC₀ =>
            simp only [List.mem_singleton] at hC hC₀
            rw [hC, hC₀]
        | [], hC, _ => simp at hC
        | _ :: _ :: _, _, _ => rw [hcs] at hlen; simp at hlen
      rw [hCC]
      exact hCf

/-! ### Trace surgery up to deconstruction knowledge without fresh names

The elimination drops steps that conclude `KD` of terms without fresh names, so its run offers
less than the original one: every fact, except perhaps such a `KD`.  No remaining step reads
one. -/

/-- `t` offers what `s` offers, except perhaps `KD` facts of terms without fresh names: at least
its linear facts, and every persistent fact of it but those. -/
def LeUpToFreshFreeKD (s t : GState Sig) : Prop :=
  s.linear ≤ t.linear ∧ ∀ f ∈ s.persistent, f ∈ t.persistent ∨ kdFreshFree f = true

theorem LeUpToFreshFreeKD.refl (s : GState Sig) : LeUpToFreshFreeKD s s :=
  ⟨le_rfl, fun _ h => .inl h⟩

/-- **A step that reads no such `KD` fires in a state offering what its own offers up to such
`KD`s**, and leads to a state that does the same. -/
theorem GTransition.mono_upToFreshFreeKD {s s' t : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hle : LeUpToFreshFreeKD s t)
    (hp : ∀ f ∈ st.premise, kdFreshFree f = false) :
    ∃ t', GTransition registry t st t' ∧ LeUpToFreshFreeKD s' t' := by
  cases h with
  | mk _ frame hmem htheory hside hpers =>
    obtain ⟨hl, hpt⟩ := hle
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hl
    refine ⟨⟨frame.linear + u + filterLinear st.conclusion,
      t.persistent ∪ filterPersistent st.conclusion⟩, ?_, ?_⟩
    · refine GTransition.mk' st ⟨frame.linear + u, t.persistent⟩ hmem htheory hside ?_ ?_ rfl
      · intro f hf
        rcases hpt f (hpers hf) with h | h
        · exact h
        · exfalso
          simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
          rw [hp f hf.1] at h
          cases h
      · cases t
        simp only at hu ⊢
        rw [hu, Multiset.add_assoc, Multiset.add_comm (filterLinear _) u, ← Multiset.add_assoc]
    · refine ⟨Multiset.le_iff_exists_add.2 ⟨u, ?_⟩, fun f hf => ?_⟩
      · simp only
        rw [Multiset.add_assoc, Multiset.add_comm u, ← Multiset.add_assoc]
      · simp only [Finset.mem_union] at hf ⊢
        rcases hf with hf | hf
        · rcases hpt f hf with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · exact .inl (.inr hf)

/-- **A step whose conclusions are persistent, and present after a block or such `KD`s, is
simulated by the block**: by nothing when it concludes only such `KD`s, by a construction when
it is a `coerce`. -/
theorem GTransition.upToFreshFreeKD_of_concluded {s s' t t' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hle : LeUpToFreshFreeKD s t) (htt : t.Le t')
    (hc : ∀ f ∈ st.conclusion, f.isPersistent = true ∧
      (f ∈ t'.persistent ∨ kdFreshFree f = true)) :
    LeUpToFreshFreeKD s' t' := by
  cases h with
  | mk _ frame _ _ _ _ =>
    have hlin : filterLinear st.conclusion = 0 :=
      Multiset.filter_eq_nil.mpr fun f hf => by simp [(hc f hf).1]
    obtain ⟨hl, hpt⟩ := hle
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hl
    obtain ⟨hl', hpt'⟩ := htt
    obtain ⟨w, hw⟩ := Multiset.le_iff_exists_add.1 hl'
    refine ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.premise + u + w, ?_⟩, fun f hf => ?_⟩
    · simp only [hlin, Multiset.add_zero]
      rw [hw, hu]
      simp only [Multiset.add_assoc]
    · simp only [Finset.mem_union] at hf
      rcases hf with hf | hf
      · rcases hpt f hf with h | h
        · exact .inl (hpt' h)
        · exact .inr h
      · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        exact (hc f hf.1).2

/-- **The block of a step simulates it**, from a reachable state, up to `KD` facts without
fresh names. -/
theorem freshBlock_spec (hr : Requirements registry) {pre : GDetailedTrace Sig}
    {s s' t : GState Sig} {st : GStep Sig}
    (hpre : GSteps registry initialState pre s) (hst : GTransition registry s st s')
    (hle : LeUpToFreshFreeKD s t) :
    ∃ t', GSteps registry t (freshBlock registry st) t' ∧ LeUpToFreshFreeKD s' t' := by
  have hth := hst.theory_eq
  by_cases hk : coercesFreshFree st = true
  · -- a coerced term without fresh names: construct it
    simp only [freshBlock, hk, ↓reduceIte]
    simp only [coercesFreshFree, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hc, hff⟩ := hk
    have hKD : GFact.KD (coerceTerm st) ∈ s := hst.premise_avail _ (coerce_mem_premise hc)
    have hco : (coerceTerm st).constructorOnly = true :=
      reachable_destructorFree_of_structural hr.structural hr.grounded hpre _ hKD _
        (by simp [GFact.terms])
    have hwf : (coerceTerm st).wellFormed = true :=
      reachable_wellFormed_of_structural hr.structural hr.grounded hpre _ hKD _
        (by simp [GFact.terms])
    obtain ⟨t', g, le, hKU⟩ := constructKU_runs registry hr _ hff hco hwf t
    refine ⟨t', g, hst.upToFreshFreeKD_of_concluded hle le fun f hf => ?_⟩
    rw [coerce_mem_conclusion hc] at hf
    subst hf
    exact ⟨rfl, .inl hKU⟩
  · simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · -- a removed step: it concludes only `KD`s without fresh names
      simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨-, hconc⟩ := dropped_spec hr hst.rule_mem hth hk ht
      exact ⟨t, .refl t, hst.upToFreshFreeKD_of_concluded hle (GState.Le.refl t) fun f hf =>
        ⟨kdFreshFree_isPersistent (hconc f hf), .inr (hconc f hf)⟩⟩
    · -- a kept step: it reads no `KD` without fresh names
      simp only [Bool.not_eq_true] at ht
      simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨t', g, le⟩ := hst.mono_upToFreshFreeKD hle (touchesFreshFreeKD_false_premise ht)
      exact ⟨t', GSteps.single g, le⟩

/-- The elimination keeps a trace a trace of the registry. -/
theorem freshEliminate_traces (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) : registry.DetailedTraces (freshEliminate registry dt) :=
  let ⟨_, hs⟩ := htr
  let ⟨t, ht, _⟩ := GSteps.rewrite LeUpToFreshFreeKD
    (fun _ _ _ _ _ _ hpre hst hle => freshBlock_spec hr hpre hst hle) hs
    (LeUpToFreshFreeKD.refl _)
  ⟨t, ht⟩

/-- A step of a trace of the registry fires one of its rules, in its theory. -/
private theorem step_facts {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {st : GStep Sig} (hst : st ∈ dt) :
    st.lawfulRule ∈ registry.rules ∧ st.theory = registry.theory := by
  obtain ⟨_, hs⟩ := htr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
  obtain ⟨_, _, _, htrans⟩ := hs.decompose hi
  exact ⟨htrans.rule_mem, htrans.theory_eq⟩

/-- The block of a step of a trace has the step's `kuFreeLabels`. -/
theorem kuFreeLabels_freshBlock (hr : Requirements registry) {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules) (hth : st.theory = registry.theory) :
    (freshBlock registry st).kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  by_cases hk : coercesFreshFree st = true
  · simp only [freshBlock, hk, ↓reduceIte]
    simp only [coercesFreshFree, Bool.and_eq_true, decide_eq_true_eq] at hk
    rw [kuFreeLabels_constructKU,
      GDetailedTrace.kuFreeLabels_singleton_eq_nil (coerce_label_isKU hk.1)]
  · simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte,
        GDetailedTrace.kuFreeLabels_nil]
      obtain ⟨hact, -⟩ := dropped_spec hr hmem hth hk ht
      refine (GDetailedTrace.kuFreeLabels_singleton_eq_nil fun a ha => ?_).symm
      rw [GStep.label, hact] at ha
      simp at ha
    · simp only [Bool.not_eq_true] at ht
      simp [freshBlock, hk, ht]

/-- The elimination keeps the trace's `kuFreeLabels`. -/
theorem kuFreeLabels_freshEliminate (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    (freshEliminate registry dt).kuFreeLabels = dt.kuFreeLabels := by
  refine GDetailedTrace.kuFreeLabels_rewrite fun pre st hp => ?_
  have hst : st ∈ dt := hp.subset (by simp)
  obtain ⟨hmem, hth⟩ := step_facts htr hst
  exact kuFreeLabels_freshBlock hr hmem hth

/-- **The elimination keeps a trace valid.** -/
theorem freshEliminate_valid (hr : Requirements registry) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) : registry.ValidTrace (freshEliminate registry dt) :=
  hv.of_kuFreeLabels (freshEliminate_traces hr hv.1) (kuFreeLabels_freshEliminate hr hv.1)

/-- **Every step of the elimination's result meets the criterion**: a kept step concludes no
`KD` without fresh names, and a construction concludes only `KU`. -/
theorem freshEliminate_criterion (dt : GDetailedTrace Sig) :
    freshNamesCriterion (freshEliminate registry dt) := by
  intro st' hst'
  obtain ⟨pre, st, _, hm⟩ := GDetailedTrace.mem_rewrite hst'
  by_cases hk : coercesFreshFree st = true
  · simp only [freshBlock, hk, ↓reduceIte] at hm
    exact (constructStep_of_mem registry _ st' hm).kdHasFreshName
  · simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · simp [freshBlock, hk, ht] at hm
    · simp only [Bool.not_eq_true] at ht
      simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hm
      subst hm
      intro u hu
      have := touchesFreshFreeKD_false_conclusion ht _ hu
      simpa [kdFreshFree] using this

/-- **The elimination keeps every step-local criterion that holds on `pub` and the construction
rules**: it emits its input steps and construction steps only. -/
theorem StepLocal.freshEliminate {Good : GStep Sig → Prop} {dt : GDetailedTrace Sig}
    (h : StepLocal Good dt) (hnew : ∀ st, ConstructStep registry st → Good st) :
    StepLocal Good (freshEliminate registry dt) := by
  refine StepLocal.rewrite h fun pre st _ st' hst' => ?_
  by_cases hk : coercesFreshFree st = true
  · simp only [freshBlock, hk, ↓reduceIte] at hst'
    exact .inr (hnew _ (constructStep_of_mem registry _ st' hst'))
  · simp only [Bool.not_eq_true] at hk
    by_cases ht : touchesFreshFreeKD st = true
    · simp [freshBlock, hk, ht] at hst'
    · simp only [Bool.not_eq_true] at ht
      simp only [freshBlock, hk, ht, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hst'
      exact .inl hst'

/-- **The elimination keeps the pairing criterion**: it inserts no `coerce`. -/
theorem pairingCriterion_freshEliminate (heads : List (TransparentHead registry))
    {dt : GDetailedTrace Sig} (h : pairingCriterion registry heads dt) :
    pairingCriterion registry heads (freshEliminate registry dt) :=
  StepLocal.freshEliminate h fun _ hc hco => absurd hco hc.rule_ne_coerce

end Eliminate

/-! ## The forbidden pattern `kdFresh` -/

section Pattern

variable {registry : GRuleRegistry Sig}

/-- **Tamarin's forbidden `KD`** (`hasForbiddenKD`, `Theory/Constraint/Solver/Contradictions.hs`):
a context that places `KD t` in a state, for a `t` no instance of which has a fresh name, is
realized by no trace the criterion keeps: a ground `t` without fresh names, or a `t` that after
the context's definitions has no fresh name and public-sorted variables only.  The fact was
concluded by an earlier step (`fact_origin`), which the criterion forbids; the structural
normalizer keeps `t` as it is, and a public-sorted variable is valued as a public constant. -/
def kdFresh (hr : Requirements registry) {Pre : GDetailedTrace Sig → Prop} :
    ForbiddenPattern registry (fun dt => Pre dt ∧ freshNamesCriterion dt) :=
  ForbiddenPattern.ofFactResolved "kdFresh" kdFreshShape
    fun {dt} hn tv res isPub hres hpub F _ s hbad hs hF => by
      cases F with
      | KD p =>
          rw [evalT_KD] at hF
          obtain ⟨j, hj, -, hc, -, -⟩ := fact_origin hs hF
          have hfresh := hn.2 _ (List.getElem_mem hj) _ hc
          -- the value of `p` has no fresh name
          have hff : (registry.theory.normTerm (p.eval tv)).freshFree = true := by
            simp only [kdFreshShape] at hbad
            split at hbad
            · rename_i hmetas
              simp only [Bool.and_eq_true] at hbad
              rw [GTermPattern.normTerm_eval_of_structural hr.structural p hbad.2]
              exact GTermPattern.freshFree_eval p hbad.1 (by simp [List.isEmpty_iff.mp hmetas])
            · simp only [Bool.and_eq_true, List.all_eq_true] at hbad
              obtain ⟨⟨hq, hco⟩, hm⟩ := hbad
              rw [← hres p, GTermPattern.normTerm_eval_of_structural hr.structural _ hco]
              exact GTermPattern.freshFree_eval _ hq fun m hmq =>
                GTerm.freshFree_of_isConst (hpub m (hm m hmq))
          rw [hff] at hfresh
          cases hfresh
      | In _ | Out _ | Fr _ | KU _ | ProtoFact _ _ => simp [kdFreshShape] at hbad

end Pattern

/-! ## The package -/

section Package

variable (registry : GRuleRegistry Sig)

/-- **Fresh names as a redundancy criterion**, on top of earlier criteria `Pre` that its
elimination keeps (`hpre`): Tamarin's forbidden-`KD` condition, its redundancy elimination, and
the forbidden pattern `kdFresh`. -/
def freshNamesStep (hr : Requirements registry) (Pre : GDetailedTrace Sig → Prop)
    (hpre : ∀ dt, registry.ValidTrace dt → Pre dt → Pre (freshEliminate registry dt)) :
    RedundancyStep registry Pre where
  criterion := freshNamesCriterion
  eliminate := freshEliminate registry
  valid _ hv _ := freshEliminate_valid hr hv
  establishes dt _ _ := freshEliminate_criterion dt
  preserves := hpre
  labels _ hv _ := kuFreeLabels_freshEliminate hr hv.1
  patterns := [kdFresh hr]

/-- **Fresh names after pairing**, as the built-in criteria assemble them: its elimination keeps
pairing's criterion, since it inserts no `coerce`. -/
def freshNames (heads : List (TransparentHead registry)) (hr : Requirements registry) :
    RedundancyStep registry
      (RedundancyCriteria.none.extend (pairing registry heads)).NonRedundant :=
  freshNamesStep registry hr _ fun _ _ hn =>
    ⟨trivial, pairingCriterion_freshEliminate heads hn.2⟩

end Package

end Tamalean.Core
