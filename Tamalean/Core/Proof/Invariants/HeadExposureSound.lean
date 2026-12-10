module

public import Tamalean.Engine.Proof.Invariants.HeadExposure
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Core.Theory.LayerAtomsSound
public import Tamalean.Core.Normalized.Semantics
import Tamalean.Core.Proof.Invariants.ExposureCoverSound
import Tamalean.Core.Proof.Invariants.TheoryExposureSound
import Tamalean.Core.Theory.DestructorMatchSound
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Normalized.Origination
public import Mathlib.Data.List.GetD

/-!
# Where a term headed by a protocol symbol can reach the attacker: the analysis

That the sites of a pattern are complete for a term headed by the symbol (`sites_head`), that
exposure passes up strict sites (`strictSites_head`), the backward analysis (`head_origin`), and
the carrier's law (`HeadLaw`) for every carrier of a certified theory with a model's equations,
from the theory's layer-atom law (`headLaw_withDestructors`).  The code is in `HeadExposure.lean`;
the graph source's certificate is in `HeadExposureGraphSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.HeadExposure

open Tamalean.Core Tamalean.Core.Exposure Tamalean.Core.Refutation.Checker
open Tamalean.Core.Normalization Tamalean.Core.InvariantCover

variable {Sig : GProtocolSignature}

/-! ## Exposure of a term -/

theorem hexposesArgs_iff (opn : OpenTable Sig) (V : Sig.GTerm) (f : Sig.FunSym) (k : Nat) :
    ∀ (args : List Sig.GTerm) (i : Nat), hexposesArgs opn V f k i args = true ↔
      ∃ j a, args[j]? = some a ∧ opn f (i + j) k = true ∧ hexposes opn V a = true
  | [], i => by simp [hexposesArgs]
  | a :: as, i => by
      rw [hexposesArgs, Bool.or_eq_true, Bool.and_eq_true, hexposesArgs_iff opn V f k as (i + 1)]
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

theorem hexposes_func_iff {opn : OpenTable Sig} {V : Sig.GTerm} {f : Sig.FunSym}
    {args : List Sig.GTerm} :
    hexposes opn V (.func f args) = true ↔ GTerm.func f args = V ∨
      ∃ j a, args[j]? = some a ∧ opn f j args.length = true ∧ hexposes opn V a = true := by
  rw [hexposes, Bool.or_eq_true, decide_eq_true_eq, hexposesArgs_iff]
  simp

/-- A term exposes itself. -/
theorem hexposes_self (opn : OpenTable Sig) (f : Sig.FunSym) (args : List Sig.GTerm) :
    hexposes opn (.func f args) (.func f args) = true :=
  hexposes_func_iff.mpr (.inl rfl)

/-- A public or a fresh name exposes nothing. -/
theorem hexposes_atom {opn : OpenTable Sig} {V t : Sig.GTerm} (h : t.IsConst ∨ t.IsFresh) :
    hexposes opn V t = false := by
  cases t with
  | fresh _ => simp [hexposes]
  | const _ => simp [hexposes]
  | func _ _ => rcases h with h | h <;> simp [GTerm.IsConst, GTerm.IsFresh] at h

/-! ## Sites of a pattern -/

theorem mem_headSitesArgs {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {hd g : Sig.FunSym}
    {strict : Bool} {k : Nat} {q : Sig.GTermPattern} :
    ∀ (ps : List Sig.GTermPattern) (i : Nat),
      q ∈ headSitesArgs argw opn hd g strict k i ps ↔
        ∃ j p, ps[j]? = some p ∧ (!strict || opn g (i + j) k) = true ∧
          q ∈ headSites argw opn hd p
  | [], i => by simp [headSitesArgs]
  | p :: ps, i => by
      rw [headSitesArgs, List.mem_append, mem_headSitesArgs ps (i + 1)]
      constructor
      · rintro (h | ⟨j, q', hq, h1, h2⟩)
        · split at h
          · rename_i hc; exact ⟨0, p, rfl, by simpa using hc, h⟩
          · simp at h
        · exact ⟨j + 1, q', by simpa using hq,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, q', hq, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            left
            simp only [show (!strict || opn g i k) = true by simpa using h1, ↓reduceIte]
            exact h2
        | succ j =>
            simp only [List.getElem?_cons_succ] at hq
            exact .inr ⟨j, q', hq, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

/-- **Sites are complete for a term headed by `hd`.**  If the normalized value of `p` exposes
`hd(us)`, so does the normalized value of a metavariable site, or the normalized value of an
application site is `hd(us)`. -/
theorem sites_head (T : GTheory Sig) (opn : OpenTable Sig) {argw : Sig.FunSym → Bool}
    {hd : Sig.FunSym} (hlaw : HeadLaw T argw opn hd) (hconst : ConstsFixed T)
    (ρ : Sig.TermValuation) (us : List Sig.GTerm) :
    ∀ p : Sig.GTermPattern, concretesConst p = true →
      hexposes opn (.func hd us) (T.normTerm (p.eval ρ)) = true →
        (∃ m ∈ sites argw opn p, hexposes opn (.func hd us) (T.normTerm (ρ m)) = true) ∨
          ∃ q ∈ headSites argw opn hd p, T.normTerm (q.eval ρ) = .func hd us := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact .inl ⟨m, by simp [sites], h⟩
  | const c => intro _ h; rw [GTermPattern.eval_const, hconst] at h; simp [hexposes] at h
  | fresh _ => intro hc; simp [concretesConst] at hc
  | func g ps ih =>
      intro hc h
      have hcs : ∀ q ∈ ps, concretesConst q = true := by
        rw [concretesConst] at hc
        exact concretesConstList_iff.mp hc
      rw [GTermPattern.eval_func] at h
      rcases hlaw us g _ h with ⟨rfl, heq⟩ | ⟨j, t, ht, hopn, hexp⟩
      · right
        exact ⟨.func g ps, by simp [headSites], by rw [GTermPattern.eval_func]; exact heq⟩
      · simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
        obtain ⟨q, hq, rfl⟩ := ht
        have hqmem := List.mem_of_getElem? hq
        have hopn' : (!argw g || opn g (0 + j) ps.length) = true := by simpa using hopn
        rcases ih q hqmem (hcs q hqmem) hexp with ⟨m, hm, hme⟩ | ⟨q', hq', heq⟩
        · exact .inl ⟨m, by rw [sites, mem_sitesArgs]; exact ⟨j, q, hq, hopn', hm⟩, hme⟩
        · refine .inr ⟨q', ?_, heq⟩
          rw [headSites]
          exact List.mem_append_right _ ((mem_headSitesArgs ps 0).mpr ⟨j, q, hq, hopn', hq'⟩)

/-- **Strict sites pass exposure up**, through the heads at which the carrier is argument-wise, at
open positions. -/
theorem strictSites_head (T : GTheory Sig) (opn : OpenTable Sig) (ρ : Sig.TermValuation)
    (V : Sig.GTerm) :
    ∀ p : Sig.GTermPattern, ∀ m ∈ strictSites T.argwise opn [] p,
      hexposes opn V (T.normTerm (ρ m)) = true → hexposes opn V (T.normTerm (p.eval ρ)) = true := by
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
        rw [GTermPattern.eval_func, T.argwise_sound f hf, hexposes_func_iff]
        refine .inr ⟨j, T.normTerm (q.eval ρ), ?_, by simpa using hopn, hexp⟩
        simp [List.getElem?_map, hq]
      · split at hm
        · rename_i hu; simp at hu
        · simp at hm

/-! ## The backward analysis -/

/-- A ground fact the analysis follows exposes `V` in one of its followed terms. -/
def HFocused (opn : OpenTable Sig) (P : List (Sig.FactSym × Nat)) (V : Sig.GTerm) (f : GFact Sig) :
    Prop :=
  ∃ u ∈ focusTerms P f, hexposes opn V u = true

/-- A step the backward analysis stops at: an instance of a site of the analysis, whose
application, for an application site, is `V`. -/
def HTerminalStep (T : GTheory Sig) (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (hd : Sig.FunSym) (P : List (Sig.FactSym × Nat)) (rules : List (GLawfulProtocolRule Sig))
    (V : Sig.GTerm) (step : GStep Sig) : Prop :=
  ∃ site ∈ hterminalSites argw opn hd P rules, step.lawfulRule = site.1 ∧
    match site.2 with
    | .mvar _ => True
    | .out q | .ku q => T.normTerm (q.eval step.valuation) = V

/-- **One backward step.**  A step of the registry concluding a followed fact that exposes
`hd(us)` is terminal, or had a followed premise that exposes it. -/
theorem step_head (registry : GRuleRegistry Sig) (opn : OpenTable Sig) {hd : Sig.FunSym}
    (hlaw : HeadLaw registry.theory registry.theory.argwise opn hd)
    (hconst : ConstsFixed registry.theory) (P : List (Sig.FactSym × Nat))
    (hcheck : hcoverCheck registry.theory.argwise opn hd P registry.rules = true)
    (us : List Sig.GTerm) (step : GStep Sig) (hrule : step.lawfulRule ∈ registry.rules)
    (hside : step.sideConditionsHold) (hthy : step.theory = registry.theory)
    (hfr : ∀ t, GFact.Fr t ∈ step.premise → t.IsFresh)
    {f : GFact Sig} (hf : f ∈ step.conclusion) (hfocus : HFocused opn P (.func hd us) f) :
    HTerminalStep registry.theory registry.theory.argwise opn hd P registry.rules (.func hd us)
        step ∨ ∃ g ∈ step.premise, HFocused opn P (.func hd us) g := by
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
  obtain ⟨⟨hcc, hsites⟩, hheads⟩ := hRq
  rcases sites_head T opn hlaw hconst ρ us q hcc hexp with ⟨m, hm, hme⟩ | ⟨q', hq', heq⟩
  · have hkind := hsites m hm
    cases hk : hclassify T.argwise opn P R m with
    | atom =>
        exfalso
        simp only [hclassify] at hk
        split_ifs at hk with hc
        have hat : (T.normTerm (ρ m)).IsConst ∨ (T.normTerm (ρ m)).IsFresh := by
          rcases hc with hc | hc | hc
          · have := hside _ hc
            rw [hthy] at this
            simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at this
            exact .inl this
          · have := hside _ hc
            rw [hthy] at this
            simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at this
            exact .inr this
          · refine .inr (hfr _ (GStep.mem_premise.mpr ⟨_, hc, ?_⟩))
            simp [hthy, GFactPattern.evalT, T.normFact_eq, GFact.mapTerms, GFactPattern.eval]
            rfl
        rw [hexposes_atom hat] at hme
        cases hme
    | backEdge =>
        right
        simp only [hclassify] at hk
        split_ifs at hk with hc hb
        simp only [List.any_eq_true, decide_eq_true_eq] at hb
        obtain ⟨G, hG, q', hq', hmq'⟩ := hb
        refine ⟨G.evalT step.theory ρ, GStep.mem_premise.mpr ⟨G, hG, rfl⟩, ?_⟩
        refine ⟨T.normTerm (q'.eval ρ), ?_, strictSites_head T opn ρ _ q' m hmq' hme⟩
        rw [hthy]
        exact (mem_focusTerms_evalT T P G ρ).mpr ⟨q', hq', rfl⟩
    | terminal =>
        left
        rw [hk] at hkind
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hkind
        obtain ⟨hout, -⟩ := hkind
        cases F with
        | Out q0 =>
            simp only [focusArgs, List.mem_singleton] at hq
            subst hq
            refine ⟨(R, .mvar m), ?_, rfl, trivial⟩
            simp only [hterminalSites, List.mem_flatMap]
            refine ⟨R, hrule, .Out q, hF, List.mem_append_left _ ?_⟩
            exact List.mem_filterMap.mpr ⟨m, hm, by simp [hk]⟩
        | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ => simp [isOut] at hout
  · left
    have hne : (headSites T.argwise opn hd q).isEmpty = false := by
      cases h : headSites T.argwise opn hd q with
      | nil => rw [h] at hq'; cases hq'
      | cons _ _ => rfl
    rw [hne] at hheads
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hheads
    cases F with
    | Out q0 =>
        simp only [focusArgs, List.mem_singleton] at hq
        subst hq
        refine ⟨(R, .out q'), ?_, rfl, heq⟩
        simp only [hterminalSites, List.mem_flatMap]
        exact ⟨R, hrule, .Out q, hF, List.mem_append_right _ (List.mem_map.mpr ⟨q', hq', rfl⟩)⟩
    | KU q0 =>
        simp only [focusArgs, List.mem_singleton] at hq
        subst hq
        refine ⟨(R, .ku q'), ?_, rfl, heq⟩
        simp only [hterminalSites, List.mem_flatMap]
        exact ⟨R, hrule, .KU q, hF, List.mem_map.mpr ⟨q', hq', rfl⟩⟩
    | In _ | Fr _ | KD _ | ProtoFact _ _ => simp [isOut, isKU] at hheads

/-- **The backward analysis**, by strong induction on the trace position: a reachable followed
fact that exposes `hd(us)` has a terminal step strictly before, and, unless that step concluded
the fact itself, at least two positions before. -/
theorem head_origin (registry : GRuleRegistry Sig) (opn : OpenTable Sig) {hd : Sig.FunSym}
    (hlaw : HeadLaw registry.theory registry.theory.argwise opn hd)
    (hconst : ConstsFixed registry.theory) (hpayload : registry.freshPayloadCheck = true)
    (P : List (Sig.FactSym × Nat))
    (hcheck : hcoverCheck registry.theory.argwise opn hd P registry.rules = true)
    (us : List Sig.GTerm) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig},
      GSteps registry initialState (dt.take i) s →
      ∀ {f : GFact Sig}, f ∈ s → HFocused opn P (.func hd us) f →
        ∃ p, ∃ hp : p < dt.length, p < i ∧
          HTerminalStep registry.theory registry.theory.argwise opn hd P registry.rules
            (.func hd us) (dt[p]'hp) ∧ (p + 1 < i ∨ f ∈ (dt[p]'hp).conclusion) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s hpre f hf hfocus
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
    have hthy := registry.step_theory htr hp
    have htr' := htr
    obtain ⟨final, hsteps⟩ := htr'
    obtain ⟨sBefore, sAfter, hbefore, htransition⟩ := hsteps.decompose hp
    have hfr : ∀ t, GFact.Fr t ∈ (dt[p]'hp).premise → t.IsFresh := fun t ht =>
      reachable_Fr_isFresh registry hpayload hbefore (htransition.premise_avail _ ht)
    rcases step_head registry opn hlaw hconst P hcheck us (dt[p]'hp) hrule hside hthy hfr hconcl
        hfocus with hterminal | hfollow
    · exact ⟨p, hp, hpi, hterminal, .inr hconcl⟩
    · obtain ⟨g, hgPremise, hgFocus⟩ := hfollow
      have hgBefore : g ∈ sBefore := htransition.premise_avail g hgPremise
      obtain ⟨q, hq, hqp, hterminal, -⟩ := ih p hpi hbefore hgBefore hgFocus
      exact ⟨q, hq, Nat.lt_trans hqp hpi, hterminal, .inl (by omega)⟩

/-! ## The law, for a carrier of a certified theory with a model's equations -/

section Law

variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hc : R.Composable) (hd : D.DisjointFrom R)

/-- **Where every position of the layer is open, exposure of an off-layer term lives on the layer
atoms.** -/
theorem hexposes_iff_layerAtoms {inT : Sig.FunSym → Bool} {opn : OpenTable Sig}
    (hopn : ∀ f, inT f = true → ∀ i k, opn f i k = true) {V : Sig.GTerm} (hV : OffLayer inT V)
    (t : Sig.GTerm) :
    hexposes opn V t = true ↔ ∃ w ∈ layerAtoms inT t, hexposes opn V w = true := by
  induction t using GTerm.inductionOn with
  | fresh m => simp
  | const c => simp
  | func f args ih =>
      cases hf : inT f with
      | false => simp [layerAtoms_func_out hf]
      | true =>
          rw [hexposes_func_iff]
          constructor
          · rintro (he | ⟨j, a, ha, -, hexp⟩)
            · exact absurd hf (by rw [hV f args he.symm]; simp)
            have hamem := List.mem_of_getElem? ha
            obtain ⟨w, hw, hew⟩ := (ih a hamem).mp hexp
            exact ⟨w, (mem_layerAtoms_func_in hf).mpr ⟨a, hamem, hw⟩, hew⟩
          · rintro ⟨w, hw, hew⟩
            obtain ⟨a, hamem, hwa⟩ := (mem_layerAtoms_func_in hf).mp hw
            obtain ⟨j, hj⟩ := List.getElem?_of_mem hamem
            exact .inr ⟨j, a, hj, hopn f hf _ _, (ih a hamem).mpr ⟨w, hwa, hew⟩⟩

/-- **Exposure survives the way up a destructor path.** -/
theorem hexposes_eval_of_pathTo {opn : OpenTable Sig} {V : Sig.GTerm}
    (τ : Sig.TermValuation) {x : TermMetaId} :
    ∀ {p : Sig.GTermPattern}, x ∈ p.metas →
      (∀ e ∈ pathTo x p, opn e.1 e.2.1 e.2.2 = true) →
      hexposes opn V (τ x) = true → hexposes opn V (p.eval τ) = true
  | .metaVar y, hx, _, h => by
      simp only [GTermPattern.metas, List.mem_singleton] at hx
      subst hx
      simpa [GTermPattern.eval_metaVar] using h
  | .fresh _, hx, _, _ | .const _, hx, _, _ => by simp [GTermPattern.metas] at hx
  | .func f ps, hx, hpath, h => by
      have hx' := hx
      simp only [GTermPattern.metas, GTermPattern.metasList_eq, List.mem_flatMap] at hx'
      obtain ⟨p, hp, hxp⟩ := hx'
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
      obtain ⟨hpos, hsub⟩ := pathToL_mem (f := f) (k := ps.length) ps 0 j p hj hxp
      have hpath' : ∀ e ∈ pathTo x p, opn e.1 e.2.1 e.2.2 = true :=
        fun e he => hpath e (hsub e he)
      have hrec := hexposes_eval_of_pathTo τ hxp hpath' h
      rw [GTermPattern.eval_func]
      refine hexposes_func_iff.mpr (.inr ⟨j, p.eval τ, by simp [hj], ?_, hrec⟩)
      simpa using hpath _ hpos

/-- **The law at a symbol at which the carrier is argument-wise**, for every carrier of a certified
theory `R` with a layer of equations `D` and the open table `theoryOpen R D`, from `R`'s
layer-atom law alone.  At an argument-wise head the normal form is the application of the
normalized arguments.  Elsewhere the term, headed by a symbol off `R`'s layer, is a layer atom of
the result at a symbol of `R`, hence of an argument; a destructor's projection reaches its result
through open positions; a ground right-hand side is no application of the symbol, since the carrier
is argument-wise there. -/
theorem headLaw_withDestructors (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top)
    {f₀ : Sig.FunSym}
    (hf₀ : (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise f₀ = true) :
    HeadLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise (theoryOpen R D) f₀ := by
  set C := GTheory.ofRTheory (RTheory.withDestructors R D hc hd)
  obtain ⟨hop₀, -, hrhs₀⟩ := (destrOpaque_iff R D).mp hf₀
  intro us g ts h
  set V : Sig.GTerm := .func f₀ us
  cases hag : C.argwise g with
  | true =>
      have heq := C.argwise_sound g hag ts
      rw [heq, hexposes_func_iff] at h
      rcases h with he | ⟨j, a, ha, hopn, hexp⟩
      · left
        have hg : g = f₀ := by injection he
        exact ⟨hg, by rw [heq]; exact he⟩
      · right
        simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
        obtain ⟨t, ht, rfl⟩ := ha
        exact ⟨j, t, ht, by simpa using hopn, hexp⟩
  | false =>
  right
  -- at a head the carrier is not argument-wise at, any argument
  suffices hs : ∃ c ∈ ts.map (norm (destrTop R D)), hexposes (theoryOpen R D) V c = true by
    obtain ⟨c, hc', he⟩ := hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
    exact ⟨j, t, hj, by simp, he⟩
  have hgne : g ≠ f₀ := fun hgf => by subst hgf; rw [hf₀] at hag; cases hag
  change hexposes (theoryOpen R D) V (norm (destrTop R D) (.func g ts)) = true at h
  rw [norm_func] at h
  generalize hcs : ts.map (norm (destrTop R D)) = cs at h
  have hcsC : ∀ c ∈ cs, Canon (destrTop R D) c := by
    intro c hc'
    rw [← hcs] at hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_norm (destrTop_topCanon R D hc hd) a
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D hd (hcsC c h')
  -- an application kept as it is exposes through one of its arguments, not at its root
  have kept : hexposes (theoryOpen R D) V (.func g cs) = true →
      ∃ c ∈ cs, hexposes (theoryOpen R D) V c = true := by
    intro he
    rcases hexposes_func_iff.mp he with he | ⟨j, a, ha, -, hea⟩
    · exact absurd (by injection he) hgne
    · exact ⟨a, List.mem_of_getElem? ha, hea⟩
  cases hop : R.isOpaque g with
  | false =>
      -- a symbol of `R`: the layer-atom law
      have hopn : ∀ g', (fun g' => !R.isOpaque g') g' = true → ∀ i k,
          theoryOpen R D g' i k = true :=
        fun g' hg' i k => theoryOpen_of_inTheory R D (by simpa using hg') i k
      have hV : OffLayer (fun g' => !R.isOpaque g') V := by
        intro g' bs he
        injection he with he
        subst he
        simp [hop₀]
      rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd hop)] at h
      obtain ⟨w, hw, hew⟩ := (hexposes_iff_layerAtoms hopn hV _).mp h
      obtain ⟨c, hc', hwc⟩ := hR g (by simp [hop]) cs w hw
      exact ⟨c, hc', (hexposes_iff_layerAtoms hopn hV c).mpr ⟨w, hwc, hew⟩⟩
  | true =>
      have hid : R.top g cs = .func g cs := top_opaque_id R hop hcsR
      cases hr : D.ruleFor g with
      | none =>
          rw [destrTop_of_none R D hr, hid] at h
          exact kept h
      | some r =>
          cases hm : dmatchList r.args cs [] with
          | none =>
              rw [destrTop_of_nomatch R D hr hm, hid] at h
              exact kept h
          | some σ =>
              rw [destrTop_of_match R D hr hm] at h
              obtain ⟨hrmem, -⟩ := D.ruleFor_some hr
              obtain ⟨x, hrhs, p, hp, hxp⟩ | hg := D.rhs_cases hrmem
              swap
              · -- a ground right-hand side: a constant, or a nullary application of no
                -- argument-wise head
                rcases ground_result_cases R D hd hrmem hg (DBind.toVal σ) with ⟨s, hs⟩ |
                  ⟨c, -, hv, -, -, hrh⟩
                · rw [hs] at h; simp [hexposes] at h
                · rw [hv, hexposes_func_iff] at h
                  rcases h with he | ⟨j, a, ha, -, -⟩
                  · have : c = f₀ := by injection he
                    subst this
                    rw [hrh] at hrhs₀
                    cases hrhs₀
                  · simp at ha
              have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
              rw [hrhs, GTermPattern.eval_metaVar] at h
              have hpath : ∀ e ∈ pathTo x p, theoryOpen R D e.1 e.2.1 e.2.2 = true := by
                intro e he
                simp only [theoryOpen, Bool.or_eq_true]
                refine .inr (List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨r, hrmem, ?_⟩))
                simp only [ruleOpenPositions, hrhs]
                exact List.mem_flatMap.mpr ⟨p, hp, he⟩
              exact ⟨p.eval (DBind.toVal σ), hargs ▸ List.mem_map_of_mem hp,
                hexposes_eval_of_pathTo _ hxp hpath h⟩

end Law

end Tamalean.Core.HeadExposure
