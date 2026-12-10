module

public import Tamalean.Engine.Proof.Invariants.ExposureCover
import Tamalean.Core.Proof.Sources.AtomicSourcesSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
public import Tamalean.Core.Normalized.Semantics
public import Mathlib.Data.List.GetD

/-!
# Where an honest fresh name can reach the attacker: the proofs

That the exposure sites are complete, that exposure passes up strict sites (through
argument-wise heads, and through a union by the converse law `UnionExposure`), and the backward
analysis behind the exposure source.  The code they are about is in `ExposureCover.lean`, and the
graph source's certificate is in `ExposureGraphSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Exposure

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Exposure of ground terms -/

theorem exposesArgs_iff (opn : OpenTable Sig) (n : Nat) (f : Sig.FunSym) (k : Nat) :
    ∀ (args : List Sig.GTerm) (i : Nat), exposesArgs opn n f k i args = true ↔
      ∃ j a, args[j]? = some a ∧ opn f (i + j) k = true ∧ exposes opn n a = true
  | [], i => by simp [exposesArgs]
  | a :: as, i => by
      rw [exposesArgs, Bool.or_eq_true, Bool.and_eq_true, exposesArgs_iff opn n f k as (i + 1)]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨j, b, hb, h1, h2⟩)
        · exact ⟨0, a, rfl, by simpa using h1, h2⟩
        · exact ⟨j + 1, b, by simpa using hb,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, b, hb, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
            subst hb
            exact .inl ⟨by simpa using h1, h2⟩
        | succ j =>
            simp only [List.getElem?_cons_succ] at hb
            exact .inr ⟨j, b, hb, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem exposes_func_iff {opn : OpenTable Sig} {n : Nat} {f : Sig.FunSym}
    {args : List Sig.GTerm} :
    exposes opn n (.func f args) = true ↔
      ∃ j a, args[j]? = some a ∧ opn f j args.length = true ∧ exposes opn n a = true := by
  rw [exposes, exposesArgs_iff]
  simp

/-- **A carrier has the law of `ArgwiseExposure` at its argument-wise heads**, for every table:
there the normal form of an application is the application of the normalized arguments. -/
theorem argwiseExposure_argwise (T : GTheory Sig) (opn : OpenTable Sig) :
    ArgwiseExposure T T.argwise opn := by
  intro f hf n args
  rw [T.argwise_sound f hf]

/-! ## Sites of a pattern -/

theorem mem_sitesArgs {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {f : Sig.FunSym}
    {strict : Bool} {k : Nat} {m : TermMetaId} :
    ∀ (ps : List Sig.GTermPattern) (i : Nat),
      m ∈ sitesArgs argw opn f strict k i ps ↔
        ∃ j p, ps[j]? = some p ∧ (!strict || opn f (i + j) k) = true ∧ m ∈ sites argw opn p
  | [], i => by simp [sitesArgs]
  | p :: ps, i => by
      rw [sitesArgs, List.mem_append, mem_sitesArgs ps (i + 1)]
      constructor
      · rintro (h | ⟨j, q, hq, h1, h2⟩)
        · split at h
          · rename_i hc; exact ⟨0, p, rfl, by simpa using hc, h⟩
          · simp at h
        · exact ⟨j + 1, q, by simpa using hq,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, q, hq, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            left
            simp only [show (!strict || opn f i k) = true by simpa using h1, ↓reduceIte]
            exact h2
        | succ j =>
            simp only [List.getElem?_cons_succ] at hq
            exact .inr ⟨j, q, hq, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem mem_strictArgs {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {f : Sig.FunSym} {all : Bool} {k : Nat} {m : TermMetaId} :
    ∀ (ps : List Sig.GTermPattern) (i : Nat),
      m ∈ strictArgs argw opn unions f all k i ps ↔
        ∃ j p, ps[j]? = some p ∧ (all || opn f (i + j) k) = true ∧
          m ∈ strictSites argw opn unions p
  | [], i => by simp [strictArgs]
  | p :: ps, i => by
      rw [strictArgs, List.mem_append, mem_strictArgs ps (i + 1)]
      constructor
      · rintro (h | ⟨j, q, hq, h1, h2⟩)
        · split at h
          · rename_i hc; exact ⟨0, p, rfl, by simpa using hc, h⟩
          · simp at h
        · exact ⟨j + 1, q, by simpa using hq,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, q, hq, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            left
            simp only [show (all || opn f i k) = true by simpa using h1, ↓reduceIte]
            exact h2
        | succ j =>
            simp only [List.getElem?_cons_succ] at hq
            exact .inr ⟨j, q, hq, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem concretesConstList_iff {ps : List Sig.GTermPattern} :
    concretesConstList ps = true ↔ ∀ p ∈ ps, concretesConst p = true := by
  induction ps with
  | nil => simp [concretesConstList]
  | cons p ps ih => simp [concretesConstList, ih]

/-- **Sites are complete.**  If the normalized value of `p` exposes `~n`, so does the
normalized value of one of its sites. -/
theorem sites_sound (T : GTheory Sig) (opn : OpenTable Sig) (hlaw : ExposureLaw T opn)
    {argw : Sig.FunSym → Bool} (hargw : ArgwiseExposure T argw opn)
    (hconst : ConstsFixed T) (ρ : Sig.TermValuation) (n : Nat) :
    ∀ p : Sig.GTermPattern, concretesConst p = true →
      exposes opn n (T.normTerm (p.eval ρ)) = true →
        ∃ m ∈ sites argw opn p, exposes opn n (T.normTerm (ρ m)) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact ⟨m, by simp [sites], h⟩
  | const c => intro _ h; rw [GTermPattern.eval_const, hconst] at h; simp [exposes] at h
  | fresh _ => intro hc; simp [concretesConst] at hc
  | func f ps ih =>
      intro hc h
      have hcs : ∀ q ∈ ps, concretesConst q = true := by
        rw [concretesConst] at hc
        exact concretesConstList_iff.mp hc
      rw [GTermPattern.eval_func] at h
      cases hf : argw f with
      | true =>
          rw [hargw f hf, exposes_func_iff] at h
          obtain ⟨j, a, ha, hopn, hexp⟩ := h
          simp only [List.map_map, List.getElem?_map, Option.map_eq_some_iff,
            Function.comp_apply] at ha
          obtain ⟨q, hq, rfl⟩ := ha
          have hqmem := List.mem_of_getElem? hq
          obtain ⟨m, hm, hme⟩ := ih q hqmem (hcs q hqmem) hexp
          refine ⟨m, ?_, hme⟩
          rw [sites, mem_sitesArgs]
          refine ⟨j, q, hq, ?_, hm⟩
          simp only [hf, Bool.not_true, Bool.false_or, Nat.zero_add]
          simpa using hopn
      | false =>
          obtain ⟨t, ht, hexp⟩ := hlaw n f _ h
          obtain ⟨q, hqmem, rfl⟩ := List.mem_map.mp ht
          obtain ⟨m, hm, hme⟩ := ih q hqmem (hcs q hqmem) hexp
          refine ⟨m, ?_, hme⟩
          rw [sites, mem_sitesArgs]
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hqmem
          exact ⟨j, q, hj, by simp [hf], hm⟩

/-- A carrier without union symbols has the converse law trivially. -/
theorem unionExposure_nil (T : GTheory Sig) (opn : OpenTable Sig) : UnionExposure T opn [] := by
  intro u hu
  simp at hu

/-- **Strict sites pass exposure up.**  A strict site's exposure is the pattern's: through a
head read as argument-wise by the law there (`ArgwiseExposure`), through a union by the converse
law. -/
theorem strictSites_sound (T : GTheory Sig) (opn : OpenTable Sig) {argw : Sig.FunSym → Bool}
    {unions : List Sig.FunSym} (hargw : ArgwiseExposure T argw opn)
    (hunion : UnionExposure T opn unions) (ρ : Sig.TermValuation) (n : Nat) :
    ∀ p : Sig.GTermPattern, ∀ m ∈ strictSites argw opn unions p,
      exposes opn n (T.normTerm (ρ m)) = true →
        exposes opn n (T.normTerm (p.eval ρ)) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' => intro m hm h; simp [strictSites] at hm; subst hm; exact h
  | fresh _ | const _ => intro m hm; simp [strictSites] at hm
  | func f ps ih =>
      intro m hm h
      rw [strictSites] at hm
      split at hm
      · rename_i hf
        rw [mem_strictArgs] at hm
        obtain ⟨j, q, hq, hopn, hmq⟩ := hm
        have hqmem := List.mem_of_getElem? hq
        have hexp := ih q hqmem m hmq h
        rw [GTermPattern.eval_func, hargw f hf, exposes_func_iff]
        refine ⟨j, T.normTerm (q.eval ρ), ?_, by simpa using hopn, hexp⟩
        simp [List.getElem?_map, hq]
      · split at hm
        · -- a union of two parts: the part's exposure is the union's
          rename_i hu
          simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hu
          obtain ⟨hmem, hlen⟩ := hu
          match ps, hlen with
          | [a, b], _ =>
              rw [mem_strictArgs] at hm
              obtain ⟨j, q, hq, -, hmq⟩ := hm
              have hqmem := List.mem_of_getElem? hq
              have hexp := ih q hqmem m hmq h
              rw [GTermPattern.eval_func]
              refine hunion f hmem n (a.eval ρ) (b.eval ρ) ?_
              rcases List.mem_cons.mp hqmem with rfl | hqb
              · exact .inl hexp
              · rw [List.mem_singleton] at hqb
                subst hqb
                exact .inr hexp
        · simp at hm

/-! ## The facts the analysis follows -/

/-- A ground fact the analysis follows exposes `~n` in one of its followed terms. -/
def Focused (opn : OpenTable Sig) (P : List (Sig.FactSym × Nat)) (n : Nat) (f : GFact Sig) :
    Prop :=
  ∃ u ∈ focusTerms P f, exposes opn n u = true

private theorem mem_selected {α β : Type} [DecidableEq β] {l : List α} {s : β}
    {P : List (β × Nat)} {u : α} :
    u ∈ (l.zipIdx).filterMap (fun (a, j) => if (s, j) ∈ P then some a else none) ↔
      ∃ j, l[j]? = some u ∧ (s, j) ∈ P := by
  simp only [List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨a, j, hmem, h⟩
    split at h
    · rename_i hP
      cases h
      exact ⟨j, by simpa using List.mem_zipIdx_iff_getElem?.mp hmem, hP⟩
    · simp at h
  · rintro ⟨j, hj, hP⟩
    exact ⟨u, j, List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj), by simp [hP]⟩

theorem mem_focusTerms_evalT (T : GTheory Sig) (P : List (Sig.FactSym × Nat))
    (F : GFactPattern Sig) (ρ : Sig.TermValuation) {u : Sig.GTerm} :
    u ∈ focusTerms P (F.evalT T ρ) ↔ ∃ q ∈ focusArgs P F, u = T.normTerm (q.eval ρ) := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq]
  cases F with
  | In t | Out t | KD t | KU t | K t =>
      simp [focusTerms, focusArgs, GFactPattern.eval, GFact.mapTerms]
  | Fr t => simp [focusTerms, focusArgs, GFactPattern.eval, GFact.mapTerms]
  | ProtoFact s args =>
      simp only [GFactPattern.eval, GFact.mapTerms, focusTerms, focusArgs, List.map_map,
        mem_selected, List.getElem?_map, Option.map_eq_some_iff, Function.comp_apply]
      constructor
      · rintro ⟨j, ⟨q, hq, rfl⟩, hP⟩
        exact ⟨q, ⟨j, hq, hP⟩, rfl⟩
      · rintro ⟨q, ⟨j, hq, hP⟩, rfl⟩
        exact ⟨j, ⟨q, hq, rfl⟩, hP⟩

/-! ## Classifying sites -/

/-- A step the backward analysis stops at: it consumed the name in an `Fr` premise but is
not the registering rule (then fresh-name uniqueness refutes it), or it is an instance of a
terminal site. -/
def TerminalStep (T : GTheory Sig) (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (unions : List Sig.FunSym) (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)
    (rules : List (GLawfulProtocolRule Sig)) (n : Nat) (step : GStep Sig) : Prop :=
  (∃ m, GFactPattern.Fr (.metaVar m) ∈ step.lawfulRule.rule.premises ∧ step.lawfulRule ≠ Rs ∧
      exposes opn n (T.normTerm (step.valuation m)) = true)
  ∨ (∃ site ∈ terminalSites argw opn unions P Rs rules, step.lawfulRule = site.1 ∧
      exposes opn n (T.normTerm (step.valuation site.2.2)) = true)

/-- **One backward step.**  A step of the registry concluding a followed exposing fact is
terminal, or had a followed exposing premise. -/
theorem step_covers (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hargw : ArgwiseExposure registry.theory argw opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)
    (hcheck : coverCheck argw opn unions P Rs registry.rules = true) (n : Nat)
    (step : GStep Sig) (hrule : step.lawfulRule ∈ registry.rules)
    (hside : step.sideConditionsHold) (hthy : step.theory = registry.theory)
    {f : GFact Sig} (hf : f ∈ step.conclusion) (hfocus : Focused opn P n f) :
    TerminalStep registry.theory argw opn unions P Rs registry.rules n step
      ∨ ∃ g ∈ step.premise, Focused opn P n g := by
  set T := registry.theory
  set R := step.lawfulRule
  set ρ := step.valuation
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hf
  obtain ⟨u, hu, hexp⟩ := hfocus
  rw [hthy] at hu
  obtain ⟨q, hq, rfl⟩ := (mem_focusTerms_evalT T P F ρ).mp hu
  have hR := List.all_eq_true.mp hcheck R hrule
  have hRF := List.all_eq_true.mp hR F hF
  have hRq := List.all_eq_true.mp hRF q hq
  simp only [Bool.and_eq_true, List.all_eq_true] at hRq
  obtain ⟨hcc, hsites⟩ := hRq
  obtain ⟨m, hm, hme⟩ := sites_sound T opn hlaw hargw hconst ρ n q hcc hexp
  have hkind := hsites m hm
  cases hk : classify argw opn unions P Rs R m with
  | pub =>
      exfalso
      simp only [classify] at hk
      split_ifs at hk with hc
      have := hside _ hc
      rw [hthy] at this
      simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at this
      revert hme
      cases hN : T.normTerm (ρ m) with
      | const _ => simp [exposes]
      | fresh _ => rw [hN] at this; simp [GTerm.IsConst] at this
      | func _ _ => rw [hN] at this; simp [GTerm.IsConst] at this
  | backEdge =>
      right
      simp only [classify] at hk
      split_ifs at hk with hc hb
      simp only [List.any_eq_true, decide_eq_true_eq] at hb
      obtain ⟨G, hG, q', hq', hmq'⟩ := hb
      refine ⟨G.evalT step.theory ρ, GStep.mem_premise.mpr ⟨G, hG, rfl⟩, ?_⟩
      refine ⟨T.normTerm (q'.eval ρ), ?_, strictSites_sound T opn hargw hunion ρ n q' m hmq' hme⟩
      rw [hthy]
      exact (mem_focusTerms_evalT T P G ρ).mpr ⟨q', hq', rfl⟩
  | freshOther =>
      left
      left
      simp only [classify] at hk
      split_ifs at hk with hc hb hfr
      exact ⟨m, hfr.1, hfr.2, hme⟩
  | terminal =>
      left
      right
      rw [hk] at hkind
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hkind
      obtain ⟨hout, -⟩ := hkind
      cases F with
      | Out q0 =>
          simp only [focusArgs, List.mem_singleton] at hq
          subst hq
          refine ⟨(R, q, m), ?_, rfl, hme⟩
          simp only [terminalSites, List.mem_flatMap]
          refine ⟨R, hrule, .Out q, hF, ?_⟩
          exact List.mem_filterMap.mpr ⟨m, hm, by simp [hk]⟩
      | In _ | Fr _ | KD _ | KU _ | K _ | ProtoFact _ _ => simp [isOut] at hout

/-- **The backward analysis**, by strong induction on the trace position: a reachable
followed fact exposing `~n` has a terminal step strictly before, and — unless that step
concluded the fact itself — at least two positions before. -/
theorem exposure_origin (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hargw : ArgwiseExposure registry.theory argw opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)
    (hcheck : coverCheck argw opn unions P Rs registry.rules = true) (n : Nat)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig},
      GSteps registry initialState (dt.take i) s →
      ∀ {f : GFact Sig}, f ∈ s → Focused opn P n f →
        ∃ p, ∃ hp : p < dt.length, p < i ∧
          TerminalStep registry.theory argw opn unions P Rs registry.rules n
            (dt[p]'hp) ∧ (p + 1 < i ∨ f ∈ (dt[p]'hp).conclusion) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s hpre f hf hfocus
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
    have hthy := registry.step_theory htr hp
    rcases step_covers registry opn hlaw hargw hunion hconst P Rs hcheck n (dt[p]'hp) hrule hside
        hthy hconcl hfocus with hterminal | hfollow
    · exact ⟨p, hp, hpi, hterminal, .inr hconcl⟩
    · obtain ⟨g, hgPremise, hgFocus⟩ := hfollow
      obtain ⟨final, hsteps⟩ := htr
      obtain ⟨sBefore, sAfter, hbefore, htransition⟩ := hsteps.decompose hp
      have hgBefore : g ∈ sBefore := htransition.premise_avail g hgPremise
      obtain ⟨q, hq, hqp, hterminal, -⟩ := ih p hpi hbefore hgBefore hgFocus
      exact ⟨q, hq, Nat.lt_trans hqp hpi, hterminal, .inl (by omega)⟩

/-! ## The rule of the node the context records at a slot -/

theorem ruleAtSlot?_mem {ctx : Ctx Sig} {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (h : ruleAtSlot? ctx slot = some R) : ∃ n, Constraint.node slot n ∈ ctx ∧ n.rule = R := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, hcR⟩ := hmem
  cases c with
  | node s n =>
      simp only at hcR
      split at hcR
      · rename_i hs
        cases hcR
        rw [hs] at hc
        exact ⟨n, hc, rfl⟩
      · simp at hcR
  | formula _ | termCondition _
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ | last _ | solved _ => simp at hcR

private theorem evalT_Fr (T : GTheory Sig) (k : Sig.GTermPattern) (tv : Sig.TermValuation) :
    (GFactPattern.Fr k).evalT T tv = GFact.Fr (T.normTerm (k.eval tv)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.mapTerms, GFactPattern.eval]

/-- A normalized value that exposes `~n` and is a fresh name is `~n`. -/
private theorem eq_of_exposes_fresh {opn : OpenTable Sig} {n : Nat} {u : Sig.GTerm}
    (hf : u.IsFresh) (h : exposes opn n u = true) : u = .fresh n := by
  cases u with
  | fresh j => simp [exposes] at h; rw [h]
  | const _ => simp [GTerm.IsFresh] at hf
  | func _ _ => simp [GTerm.IsFresh] at hf

/-! ## The checks of a table -/

section TableChecks

variable {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {unions : List Sig.FunSym}
  {rules : List (GLawfulProtocolRule Sig)}

/-- **A table checked with the positions computed is valid**: each entry at its rule's clean
positions. -/
theorem TableValid.of_entryValid {table : List (ExposureEntry Sig)}
    (h : table.all (entryValid argw opn unions rules) = true) :
    TableValid argw opn unions rules table :=
  fun e he => ⟨_, List.all_eq_true.mp h e he⟩

/-- **A table checked with the positions given is valid**: each entry at its list of `Ps`. -/
theorem TableValid.of_tableValidAt {table : List (ExposureEntry Sig)}
    {Ps : List (List (Sig.FactSym × Nat))}
    (h : tableValidAt argw opn unions rules table Ps = true) :
    TableValid argw opn unions rules table := by
  induction table generalizing Ps with
  | nil => intro _ he; cases he
  | cons e es ih =>
      cases Ps with
      | nil => simp [tableValidAt] at h
      | cons P Ps =>
          simp only [tableValidAt, Bool.and_eq_true] at h
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact ⟨P, h.1⟩
          · exact ih h.2 e' he'

end TableChecks

/-! ## A name with no terminal site

When the analysis for the names a rule consumes finds no terminal site at all, it proves more
than a source: such a name is never exposed in any fact the analysis follows, in any reachable
state.  In particular the attacker never knows (`KU` or `KD`) a term exposing it.  This is the
knowledge invariant a hand proof of key secrecy would establish by induction over the
attacker's rules; here it is read off a table entry with no sites. -/

/-- **No terminal site, no exposure.**  If the cover check for `Rs` passes and finds no
terminal site, a name consumed by an `Rs` step is exposed in no followed fact of any reachable
state. -/
theorem exposure_secret (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hargw : ArgwiseExposure registry.theory argw opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {P : List (Sig.FactSym × Nat)} {Rs : GLawfulProtocolRule Sig}
    (hcheck : coverCheck argw opn unions P Rs registry.rules = true)
    (hnone : terminalSites argw opn unions P Rs registry.rules = [])
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {j n : Nat} (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = Rs)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {f : GFact Sig} (hf : f ∈ s) : ¬ Focused opn P n f := by
  intro hfocus
  obtain ⟨p, hp, -, hterm, -⟩ :=
    exposure_origin registry opn hlaw hargw hunion hconst P Rs hcheck n htr i hpre hf hfocus
  rcases hterm with ⟨m, hmFr, hne, hme⟩ | ⟨site, hsite, -⟩
  · -- another rule consumed the name: fresh-name uniqueness
    have hthy := registry.step_theory htr hp
    have htr' := htr
    obtain ⟨_final, hsteps⟩ := htr'
    obtain ⟨sBefore, _sAfter, hbefore, htrans⟩ := hsteps.decompose hp
    have hprem : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
        (dt[p]'hp).premise := by
      have := GStep.mem_premise.mpr ⟨_, hmFr, rfl⟩
      rw [hthy, evalT_Fr] at this
      simpa using this
    have hfresh := reachable_Fr_isFresh registry hpayload hbefore
      (htrans.premise_avail _ hprem)
    rw [eq_of_exposes_fresh hfresh hme] at hprem
    have hps := fresh_consumed_unique hwf htr hfu hp hj
      (Multiset.mem_filter.mpr ⟨hprem, by simp [GFact.isPersistent]⟩)
      (Multiset.mem_filter.mpr ⟨hfr, by simp [GFact.isPersistent]⟩)
    subst hps
    exact hne hrule
  · rw [hnone] at hsite
    cases hsite

/-- **A table entry with no sites is a secrecy invariant**: the attacker never knows, by
construction or deconstruction, a term exposing a name that the entry's rule consumed. -/
theorem entry_secret (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hargw : ArgwiseExposure registry.theory argw opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {table : List (ExposureEntry Sig)} (htable : TableValid argw opn unions registry.rules table)
    {e : ExposureEntry Sig} (he : e ∈ table) (hnone : e.sites = [])
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {j n : Nat} (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = e.rule)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {t : Sig.GTerm} (ht : exposes opn n t = true) :
    GFact.KU t ∉ s ∧ GFact.KD t ∉ s := by
  obtain ⟨P, hvalid⟩ := htable e he
  simp only [entryValidAt, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  rw [hnone] at hsites
  have key := fun {f : GFact Sig} (hf : f ∈ s) =>
    exposure_secret registry opn hlaw hargw hunion hconst hpayload hwf hcheck hsites.symm htr hfu
      hj hrule hfr i hpre hf
  exact ⟨fun hK => key hK ⟨t, by simp [focusTerms], ht⟩,
    fun hK => key hK ⟨t, by simp [focusTerms], ht⟩⟩

end Tamalean.Core.Exposure
