import Tamalean.Engine.Proof.Invariants.ExposureCover
import Tamalean.Core.Proof.Sources.AtomicSourcesSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound

/-!
# Where an honest fresh name can reach the attacker: the proofs

That the exposure sites are complete, that exposure passes up strict sites (through
argument-wise heads, and through a union by the converse law `UnionExposure`), and the backward
analysis behind the exposure sources, with their certificates.  The code they are about is in
`ExposureCover.lean`.
-/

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
    (hconst : ConstsFixed T) (ρ : Sig.TermValuation) (n : Nat) :
    ∀ p : Sig.GTermPattern, concretesConst p = true →
      exposes opn n (T.normTerm (p.eval ρ)) = true →
        ∃ m ∈ sites T.argwise opn p, exposes opn n (T.normTerm (ρ m)) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact ⟨m, by simp [sites], h⟩
  | concrete t =>
      intro hc h
      cases t with
      | const c => rw [GTermPattern.eval_concrete, hconst] at h; simp [exposes] at h
      | fresh _ => simp [concretesConst] at hc
      | func _ _ => simp [concretesConst] at hc
  | func f ps ih =>
      intro hc h
      have hcs : ∀ q ∈ ps, concretesConst q = true := by
        rw [concretesConst] at hc
        exact concretesConstList_iff.mp hc
      rw [GTermPattern.eval_func] at h
      cases hf : T.argwise f with
      | true =>
          rw [T.argwise_sound f hf, exposes_func_iff] at h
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

/-- **Strict sites pass exposure up.**  A strict site's exposure is the pattern's: through an
argument-wise head by the normalizer's shape there, through a union by the converse law. -/
theorem strictSites_sound (T : GTheory Sig) (opn : OpenTable Sig) {unions : List Sig.FunSym}
    (hunion : UnionExposure T opn unions) (ρ : Sig.TermValuation) (n : Nat) :
    ∀ p : Sig.GTermPattern, ∀ m ∈ strictSites T.argwise opn unions p,
      exposes opn n (T.normTerm (ρ m)) = true →
        exposes opn n (T.normTerm (p.eval ρ)) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' => intro m hm h; simp [strictSites] at hm; subst hm; exact h
  | concrete t => intro m hm; simp [strictSites] at hm
  | func f ps ih =>
      intro m hm h
      rw [strictSites] at hm
      split at hm
      · rename_i hf
        rw [mem_strictArgs] at hm
        obtain ⟨j, q, hq, hopn, hmq⟩ := hm
        have hqmem := List.mem_of_getElem? hq
        have hexp := ih q hqmem m hmq h
        rw [GTermPattern.eval_func, T.argwise_sound f hf, exposes_func_iff]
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
  | In t | Out t | KD t | KU t =>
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
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)
    (hcheck : coverCheck registry.theory.argwise opn unions P Rs registry.rules = true) (n : Nat)
    (step : GStep Sig) (hrule : step.lawfulRule ∈ registry.rules)
    (hside : step.sideConditionsHold) (hthy : step.theory = registry.theory)
    {f : GFact Sig} (hf : f ∈ step.conclusion) (hfocus : Focused opn P n f) :
    TerminalStep registry.theory registry.theory.argwise opn unions P Rs registry.rules n step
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
  obtain ⟨m, hm, hme⟩ := sites_sound T opn hlaw hconst ρ n q hcc hexp
  have hkind := hsites m hm
  cases hk : classify T.argwise opn unions P Rs R m with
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
      refine ⟨T.normTerm (q'.eval ρ), ?_, strictSites_sound T opn hunion ρ n q' m hmq' hme⟩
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
      | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ => simp [isOut] at hout

/-- **The backward analysis**, by strong induction on the trace position: a reachable
followed fact exposing `~n` has a terminal step strictly before, and — unless that step
concluded the fact itself — at least two positions before. -/
theorem exposure_origin (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (P : List (Sig.FactSym × Nat)) (Rs : GLawfulProtocolRule Sig)
    (hcheck : coverCheck registry.theory.argwise opn unions P Rs registry.rules = true) (n : Nat)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig},
      GSteps registry initialState (dt.take i) s →
      ∀ {f : GFact Sig}, f ∈ s → Focused opn P n f →
        ∃ p, ∃ hp : p < dt.length, p < i ∧
          TerminalStep registry.theory registry.theory.argwise opn unions P Rs registry.rules n
            (dt[p]'hp) ∧ (p + 1 < i ∨ f ∈ (dt[p]'hp).conclusion) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s hpre f hf hfocus
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
    have hthy := registry.step_theory htr hp
    rcases step_covers registry opn hlaw hunion hconst P Rs hcheck n (dt[p]'hp) hrule hside
        hthy hconcl hfocus with hterminal | hfollow
    · exact ⟨p, hp, hpi, hterminal, .inr hconcl⟩
    · obtain ⟨g, hgPremise, hgFocus⟩ := hfollow
      obtain ⟨final, hsteps⟩ := htr
      obtain ⟨sBefore, sAfter, hbefore, htransition⟩ := hsteps.decompose hp
      have hgBefore : g ∈ sBefore := htransition.premise_avail g hgPremise
      obtain ⟨q, hq, hqp, hterminal, -⟩ := ih p hpi hbefore hgBefore hgFocus
      exact ⟨q, hq, Nat.lt_trans hqp hpi, hterminal, .inl (by omega)⟩

/-! ## The source refinement -/

theorem ruleAtSlot?_mem {ctx : Ctx Sig} {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (h : ruleAtSlot? ctx slot = some R) : Constraint.ruleAt R slot ∈ ctx := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, hcR⟩ := hmem
  cases c with
  | ruleAt R' s =>
      simp only at hcR
      split at hcR
      · rename_i hs
        cases hcR
        rw [hs] at hc
        exact hc
      · simp at hcR
  | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
  | conclusionAt _ _ | node _ _
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ => simp at hcR

private theorem evalT_KU (T : GTheory Sig) (k : Sig.GTermPattern) (tv : Sig.TermValuation) :
    (GFactPattern.KU k).evalT T tv = GFact.KU (T.normTerm (k.eval tv)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.mapTerms, GFactPattern.eval]

private theorem evalT_Out (T : GTheory Sig) (k : Sig.GTermPattern) (tv : Sig.TermValuation) :
    (GFactPattern.Out k).evalT T tv = GFact.Out (T.normTerm (k.eval tv)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.mapTerms, GFactPattern.eval]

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

/-- **Soundness of the terminal sites**: if the context pins `t` as a name the rule `Rs`
consumed and the attacker knows it, then — the analysis for `Rs`'s names checking with the
positions `P` — the output of one of the terminal sites happened strictly before. -/
theorem sites_realized (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTermPattern} {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s : TimeMetaId} {Rs : GLawfulProtocolRule Sig}
    (hslot : AtomicSources.honestFreshSlot? t ctx = some s)
    (hRs : ruleAtSlot? ctx s = some Rs) {P : List (Sig.FactSym × Nat)}
    (hcheck : coverCheck registry.theory.argwise opn unions P Rs registry.rules = true)
    {querySlot : TimeMetaId} (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (hreal : CtxRealized registry dt ctx) :
    ∃ sourceCase ∈ (terminalSites registry.theory.argwise opn unions P Rs registry.rules).map
        (siteCase registry.theory.argwise registry.rules t next.term),
      CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  -- the queried name
  have huse := AtomicSources.honestFreshUse_of_slot henv hslot
  have hfresh := HonestFreshUse.isFresh hpayload htr huse
  obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm (t.eval tv) = .fresh n := by
    revert hfresh
    cases registry.theory.normTerm (t.eval tv) with
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  -- the registering step consumed it
  obtain ⟨hfr, -⟩ := AtomicSources.honestFreshSlot_mem hslot
  obtain ⟨hslen, hsfr⟩ := henv _ hfr
  have hsfr' : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[iv s]'hslen).premise := by
    have := hsfr
    rw [evalT_Fr, hn] at this
    exact this
  obtain ⟨_, hsrule⟩ := henv _ (ruleAtSlot?_mem hRs)
  -- the attacker knows it
  obtain ⟨st, hpre, hKU⟩ := henv _ hknow
  rw [evalT_KU, hn] at hKU
  have hfocus : Focused opn P n (GFact.KU (.fresh n)) :=
    ⟨.fresh n, by simp [focusTerms], by simp [exposes]⟩
  obtain ⟨p, hp, hpq, hterm, hstrict⟩ :=
    exposure_origin registry opn hlaw hunion hconst _ Rs hcheck n htr (iv querySlot) hpre hKU
      hfocus
  have hthy := registry.step_theory htr hp
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨sBefore, sAfter, hbefore, htrans⟩ := hsteps.decompose hp
  have hside : (dt[p]'hp).sideConditionsHold := by cases htrans; assumption
  rcases hterm with ⟨m, hmFr, hne, hme⟩ | ⟨site, hsite, hrule, hme⟩
  · -- another rule consumed the name: fresh-name uniqueness
    exfalso
    have hprem : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
        (dt[p]'hp).premise := by
      have := GStep.mem_premise.mpr ⟨_, hmFr, rfl⟩
      rw [hthy, evalT_Fr] at this
      simpa using this
    have hfresh' := reachable_Fr_isFresh registry hpayload hbefore
      (htrans.premise_avail _ hprem)
    have hval := eq_of_exposes_fresh hfresh' hme
    rw [hval] at hprem
    have hlin : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[p]'hp).premise :=
      Multiset.mem_filter.mpr ⟨hprem, by simp [GFact.isPersistent]⟩
    have hps := fresh_consumed_unique hwf htr hfu hp hslen hlin hsfr'
    subst hps
    exact hne hsrule
  · -- a terminal site: its output happened strictly before, and is the case
    obtain ⟨R, q', m⟩ := site
    simp only at hrule hme
    have hsite' := hsite
    simp only [terminalSites, List.mem_flatMap] at hsite'
    obtain ⟨R', hR', F, hF, hmemF⟩ := hsite'
    cases F with
    | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ => simp at hmemF
    | Out q0 =>
    simp only [List.mem_filterMap] at hmemF
    obtain ⟨m', hm', hsm⟩ := hmemF
    split at hsm
    rotate_left
    · simp at hsm
    rename_i hkind
    simp only [Option.some.injEq, Prod.mk.injEq] at hsm
    obtain ⟨rfl, rfl, rfl⟩ := hsm
    -- the rule concludes no attacker knowledge, so the query came later
    have hRcheck := List.all_eq_true.mp hcheck R' hR'
    have hFcheck := List.all_eq_true.mp hRcheck (.Out q0) hF
    have hqcheck := List.all_eq_true.mp hFcheck q0 (by simp [focusArgs])
    simp only [Bool.and_eq_true, List.all_eq_true] at hqcheck
    have hmcheck := hqcheck.2 m' hm'
    rw [hkind] at hmcheck
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hmcheck
    obtain ⟨-, hnok⟩ := hmcheck
    have hlt : p + 1 < iv querySlot := by
      rcases hstrict with h | h
      · exact h
      · exfalso
        obtain ⟨F', hF', hF'eq⟩ := GStep.mem_conclusion.mp h
        rw [hrule] at hF'
        have := List.all_eq_true.mp hnok F' hF'
        cases F' with
        | KU _ => simp at this
        | KD _ =>
            rw [hthy] at hF'eq
            simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
              GFactPattern.eval] at hF'eq
        | In _ | Out _ | Fr _ | ProtoFact _ _ =>
            rw [hthy] at hF'eq
            simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
              GFactPattern.eval] at hF'eq
    -- the case, realized with the site's valuation above the context
    set ρ := (dt[p]'hp).valuation
    set off := next.term
    let tv' : Sig.TermValuation := fun x => if off ≤ x.val then ρ ⟨x.val - off⟩ else tv x
    refine ⟨siteCase registry.theory.argwise registry.rules t off (R', q0, m'),
      List.mem_map.mpr ⟨_, hsite, rfl⟩, ?_⟩
    have hq : querySlot.val < ctxSlotCeil ctx :=
      slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
    have hagree : ∀ c ∈ ctx, ∀ id ∈ c.termMetas, tv' id = tv id := by
      intro c hc id hid
      have := hnext.term_lt hc hid
      simp only [tv', show ¬ off ≤ id.val by omega, ↓reduceIte]
    refine FactSourceCase.realized_of_reachable _ tv iv hπ henv hnext hq tv' hagree ?_ rfl
    intro F hFmem
    simp only [siteCase, List.mem_singleton] at hFmem
    subst hFmem
    -- the ingredient is the site's output
    have hteval : t.eval tv' = t.eval tv := by
      apply GTermPattern.eval_congr
      intro id hid
      exact hagree _ hknow id (by simpa [Constraint.termMetas, GFactPattern.metas] using hid)
    have hout : (GFactPattern.Out (q0.subst (siteSubst t off
        (decide (GTermCondition.isFresh (.metaVar m') ∈ R'.rule.sideConditions)) m'))).evalT
        registry.theory tv' = GFact.Out (registry.theory.normTerm (q0.eval ρ)) := by
      rw [evalT_Out, GTermPattern.eval_subst]
      congr 1
      apply normEval_congr
      intro x _
      simp only [siteSubst]
      by_cases hx : (decide (GTermCondition.isFresh (.metaVar m') ∈ R'.rule.sideConditions)
          && decide (x = m')) = true
      · simp only [hx, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        obtain ⟨hpin, rfl⟩ := hx
        rw [hteval, hn]
        have hsc := hside _ (by rw [hrule]; exact hpin)
        rw [hthy] at hsc
        simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hsc
        exact (eq_of_exposes_fresh hsc hme).symm
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, GTermPattern.eval_metaVar, tv',
          Nat.le_add_right, Nat.add_sub_cancel_left]
    refine ⟨p + 1, hlt, sAfter, ?_, ?_⟩
    · rw [List.take_succ_eq_append_getElem hp]
      exact GSteps.ext hbefore htrans
    · rw [hout, registry.theory.normFact_eq]
      simp only [GFact.mapTerms, registry.theory.normTerm_idempotent]
      have hmem : GFact.Out (registry.theory.normTerm (q0.eval ρ)) ∈ (dt[p]'hp).conclusion := by
        refine GStep.mem_conclusion.mpr ⟨.Out q0, by rw [hrule]; exact hF, ?_⟩
        rw [hthy, evalT_Out]
      cases htrans with
      | mk ra frame hmemR htheory hside' hpers =>
          refine GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
          exact Multiset.mem_filter.mpr ⟨hmem, by simp [GFact.isPersistent]⟩

/-- **Soundness of the alternatives.** -/
theorem exposureAlternatives_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTermPattern} {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {cases : List (FactSourceCase Sig)}
    (hcases : exposureAlternatives registry opn unions t next ctx = some cases)
    {querySlot : TimeMetaId} (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (hreal : CtxRealized registry dt ctx) :
    ∃ sourceCase ∈ cases,
      CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  simp only [exposureAlternatives] at hcases
  split at hcases
  · simp at hcases
  rename_i s hslot
  split at hcases
  · simp at hcases
  rename_i Rs hRs
  split_ifs at hcases with hcheck
  simp only [Option.some.injEq] at hcases
  subst hcases
  exact sites_realized registry opn hlaw hunion hconst hpayload hwf htr hfu hnext hslot hRs hcheck
    hknow hreal

/-! ## Precomputed analyses

The analysis depends on the registry and on the rule that consumed the name, not on the
query's context, so a model can compute it once (Tamarin's precomputed sources): one entry
per registering rule, checked by `decide` (`entryValid`) where the model states it. -/

theorem tableAlternatives_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {table : List (ExposureEntry Sig)}
    (htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTermPattern} {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {cases : List (FactSourceCase Sig)}
    (hcases : tableAlternatives registry table t next ctx = some cases)
    {querySlot : TimeMetaId} (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (hreal : CtxRealized registry dt ctx) :
    ∃ sourceCase ∈ cases,
      CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  simp only [tableAlternatives] at hcases
  split at hcases
  · simp at hcases
  rename_i s hslot
  split at hcases
  · simp at hcases
  rename_i Rs hRs
  split at hcases
  · simp at hcases
  rename_i e he
  simp only [Option.some.injEq] at hcases
  subst hcases
  have hemem := List.mem_of_find?_eq_some he
  have hrule : e.rule = Rs := by
    have := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hvalid := List.all_eq_true.mp htable e hemem
  simp only [entryValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  rw [hrule] at hcheck hsites
  rw [hsites]
  exact sites_realized registry opn hlaw hunion hconst hpayload hwf htr hfu hnext hslot hRs hcheck
    hknow hreal

/-- The certificate of `tableRefined`. -/
theorem tableRefined_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (table : List (ExposureEntry Sig))
    (htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true)
    (t : Sig.GTermPattern) :
    (tableRefined registry opn hlaw hunion hconst hpayload hwf table htable t).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  exact tableAlternatives_sound registry opn hlaw hunion hconst hpayload hwf htable htr hfu
    hnext hcases hknow hreal

/-- The certificate of `exposureRefined`. -/
theorem exposureRefined_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) :
    (exposureRefined registry opn hlaw hunion hconst hpayload hwf t).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  exact exposureAlternatives_sound registry opn hlaw hunion hconst hpayload hwf htr hfu hnext
    hcases hknow hreal

/-- The certificate of `RefinedSources.orElse`: two sound refinements make a sound one. -/
theorem _root_.Tamalean.Core.RefinedSources.orElse_sound {registry : GRuleRegistry Sig}
    {F : GFactPattern Sig} {r₁ r₂ : RefinedSources registry F} (h₁ : r₁.Sound)
    (h₂ : r₂.Sound) : (r₁.orElse r₂).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  dsimp only at hcases
  split at hcases
  · rename_i cases' h
    cases hcases
    exact h₁ htr hfu hnext h hknow hreal
  · exact h₂ htr hfu hnext hcases hknow hreal

/-- The certificate of `kuSources`, for refinements that are all sound. -/
theorem kuSources_sound (registry : GRuleRegistry Sig)
    {refined : (t : Sig.GTermPattern) → RefinedSources registry (.KU t)}
    (h : ∀ t, (refined t).Sound) : (kuSources registry refined).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined (h _)

/-- The certificate of `exposureSources`. -/
theorem exposureSources_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh) :
    (exposureSources registry opn hlaw hunion hconst hpayload hwf).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (exposureRefined_sound registry opn hlaw hunion hconst hpayload hwf _)

/-- The certificate of `tableSources`. -/
theorem tableSources_sound (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    (table : List (ExposureEntry Sig))
    (htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true) :
    (tableSources registry opn hlaw hunion hconst hpayload hwf table htable).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (tableRefined_sound registry opn hlaw hunion hconst hpayload hwf table htable _)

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
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {P : List (Sig.FactSym × Nat)} {Rs : GLawfulProtocolRule Sig}
    (hcheck : coverCheck registry.theory.argwise opn unions P Rs registry.rules = true)
    (hnone : terminalSites registry.theory.argwise opn unions P Rs registry.rules = [])
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {j n : Nat} (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = Rs)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {f : GFact Sig} (hf : f ∈ s) : ¬ Focused opn P n f := by
  intro hfocus
  obtain ⟨p, hp, -, hterm, -⟩ :=
    exposure_origin registry opn hlaw hunion hconst P Rs hcheck n htr i hpre hf hfocus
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
    {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {table : List (ExposureEntry Sig)}
    (htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true)
    {e : ExposureEntry Sig} (he : e ∈ table) (hnone : e.sites = [])
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {j n : Nat} (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = e.rule)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {t : Sig.GTerm} (ht : exposes opn n t = true) :
    GFact.KU t ∉ s ∧ GFact.KD t ∉ s := by
  have hvalid := List.all_eq_true.mp htable e he
  simp only [entryValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  rw [hnone] at hsites
  have key := fun {f : GFact Sig} (hf : f ∈ s) =>
    exposure_secret registry opn hlaw hunion hconst hpayload hwf hcheck hsites.symm htr hfu
      hj hrule hfr i hpre hf
  exact ⟨fun hK => key hK ⟨t, by simp [focusTerms], ht⟩,
    fun hK => key hK ⟨t, by simp [focusTerms], ht⟩⟩

end Tamalean.Core.Exposure
