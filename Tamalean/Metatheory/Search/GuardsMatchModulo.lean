module

public import Tamalean.Metatheory.Search.GuardsModuloActs
public import Tamalean.Metatheory.Search.GuardsModuloEqs
public import Tamalean.Metatheory.Search.GuardsApart
import Tamalean.Metatheory.Search.SearchInstances

/-!
# The saturation's matches over normal forms

Over a carrier whose constructors have equations, the terms of a solved leaf are normal forms, and
a guard of a universal of the leaf matches an observation only modulo the theory: the saturation
matches it syntactically where it can, and otherwise modulo AC against the observation's normal
form, after the definitions (`findGuardMatch`, `matchActModE`, `matchEqGuard`).  This file proves
that the saturation reads a match at every value of a universal's binders at which its guards
hold (`MatchRead`) over such a carrier (`matchRead_of_guardsObservedN`), where:

* the universal binds each binder at argument-wise positions of the guard that binds it, in the
  order the saturation reads the guards (`Guarded.argwiseB`, the scope's `Ctx.guardsArgwiseB`);
  then the action guards run through the observations (`satRun_of_observedN`,
  `GuardsModuloActs.lean`) and the equation guards through their passes
  (`mem_matchEqGuards_of_guardedOfN`, `GuardsModuloEqs.lean`), binding each binder at its value
  modulo the normalizer (`BindsAtN`);
* the saturation matches the universal with its binders renamed apart from every variable of the
  leaf (`Guarded.apart`, `GuardsApart.lean`), so no binder it matches is a variable of a positive
  atom of the leaf (`BindersApart`), and the leaf's definitions and observations, which the
  saturation substitutes into a guard and matches it against, leave the binders alone;
* the carrier is generic, invents no name and normalizes a term without destructors into one at
  its arities (`Normalization.Generic`, `GTheory.NamesKept`, `GTheory.ConstructionLaws`).

The checker reads the instance there: an action guard's instance has the value of the observation
it was matched against, so the observation refutes it, and every spelling of it the residual could
keep as the checker writes it (`Constraint.toNormal`) too (`toNormal_disjuncts_contains_eq_false`);
an equation guard's two sides have one value, so they are equal as open terms
(`openEq_of_valuation_eq`).  It reads neither that normalization commutes with every constructor
nor that the carrier is argument-wise at every constructor.  Over a structural carrier the
syntactic proof applies (`matchRead_of_guardsObserved`), and the two together give the match on
every carrier (`matchRead_of_guardsObserved_any`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-! ## The instance at the match -/

section Instance

/-- A substitution of patterns without destructors keeps a pattern without destructors one. -/
theorem constructorOnly_subst_of {τ : TermMetaId → Sig.GTermPattern}
    (hτ : ∀ m, (τ m).constructorOnly = true) {p : Sig.GTermPattern}
    (hp : p.constructorOnly = true) : (p.subst τ).constructorOnly = true := by
  rw [← GTermPattern.passes_noDestructor] at hp ⊢
  exact GTermPattern.passes_subst (fun m => by rw [GTermPattern.passes_noDestructor]; exact hτ m)
    p hp

/-- The same for an action. -/
theorem actConstructorOnly_subst_of {τ : TermMetaId → Sig.GTermPattern}
    (hτ : ∀ m, (τ m).constructorOnly = true) {A : GActionPattern Sig}
    (hA : A.constructorOnly = true) : (A.subst τ).constructorOnly = true := by
  rw [← GActionPattern.passes_noDestructor] at hA ⊢
  exact GActionPattern.passes_subst (fun m => by rw [GTermPattern.passes_noDestructor]; exact hτ m)
    A hA

/-- **A negated action is refuted at the slot of an observation of its value**: the leaf
observes the action there, and the two are equal modulo the theory after the definitions, which
the checker compares as open terms (`actOpenEq_of_evalT_eq`), the carrier being generic. -/
theorem refutedIn_action_of_evalT {X : Ctx Sig}
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hsh : Passes ShapeTest.scope X) (hfaith : OpenNamesFaithful registry X)
    {A A' : GActionPattern Sig} {s : TimeMetaId} (hA : (A, s) ∈ observedList (readCtx X))
    (hAc : A.constructorOnly = true)
    (hAw : ∀ p ∈ actionArgs A, PatWithin (openBase registry X) (usedNames registry X) p)
    (hA'c : A'.constructorOnly = true)
    (hA'w : ∀ p ∈ actionArgs A', PatWithin (openBase registry X) (usedNames registry X) p)
    (hval : A'.evalT registry.theory (valuation registry X) =
      A.evalT registry.theory (valuation registry X)) :
    refutedIn registry (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) (readCtx X)
      (.atom false (.action A' s)) = true := by
  have hoe := actOpenEq_of_evalT_eq hgen hsh hfaith
    (fun a b hab => ⟨patWithin_of_constraintArgs registry hab (by simp [constraintArgs,
      formulaArgs]), patWithin_of_constraintArgs registry hab (by simp [constraintArgs,
      formulaArgs])⟩) hA'c hAc hA'w hAw hval
  rw [← ctxDefs_readCtx] at hoe
  simp only [refutedIn, Bool.false_or]
  refine List.any_eq_true.mpr ⟨_, mem_of_observedList hA, ?_⟩
  have hsh' : Checker.sameHead A' A = true := by
    cases A' <;> cases A <;> simp_all [actOpenEq, Checker.sameHead]
  simp [atomEquiv, hsh', hoe]

/-- **The residual as the checker writes it keeps no negated action every spelling of which the
checker refutes**: the checker drops a disjunct of the body whose instance it refutes
(`instantiateE`), and writes the residual's parts as they are or in normal form
(`formula_toNormal_orList`), a negated action in normal form being a negated action at the same
slot whose action is the instance's read in normal form (`GActionPattern.normFree`). -/
theorem toNormal_disjuncts_contains_eq_false {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {own : Ctx Sig} {φ ψ ψN : NNFFormula Sig} {σb : Bindings Sig}
    {ρb : List (TimeMetaId × TimeMetaId)}
    (hinst : instantiateE registry defs n own φ σb ρb = some ψ)
    (hw : (Constraint.formula ψ).toNormal registry.theory = .formula ψN)
    {G : GActionPattern Sig} {s : TimeMetaId}
    (hr : ∀ d ∈ φ.peelAll.2.2.disjuncts, ∀ A,
      d.subst (instSubst φ.peelAll.1 σb) (instSlots φ.peelAll.2.1 ρb) =
        .atom false (.action A s) →
      (A = G ∨ A.normFree registry.theory [] = G) →
      refutedIn registry defs n own (.atom false (.action A s)) = true) :
    ψN.disjuncts.contains (.atom false (.action G s)) = false := by
  unfold instantiateE at hinst
  dsimp only at hinst
  set σs := instSubst φ.peelAll.1 σb
  set ρs := instSlots φ.peelAll.2.1 ρb
  set kept := φ.peelAll.2.2.disjuncts.filter fun d =>
    !refutedIn registry defs n own (d.subst σs ρs) with hkept
  have hψ : ψ = orList (kept.map (canonTEqAll ∘ (·.substApart σs ρs))) :=
    (Option.some.inj hinst).symm
  obtain ⟨f, hf, hψN⟩ := formula_toNormal_orList (hψ ▸ hw)
  have hor : ∀ d ∈ kept.map (canonTEqAll ∘ (·.substApart σs ρs)), ∀ a b, d ≠ .or a b := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact canonTEqAll_ne_or (NNFFormula.substApart_ne_or
      (NNFFormula.not_or_of_mem_disjuncts (List.mem_filter.mp hd').1) σs ρs)
  cases hc : ψN.disjuncts.contains (.atom false (.action G s))
  · rfl
  · exfalso
    have hmem := List.contains_iff_mem.mp hc
    by_cases hnil : kept.map (canonTEqAll ∘ (·.substApart σs ρs)) = []
    · rw [hψN, hnil] at hmem
      simp [orList, NNFFormula.disjuncts] at hmem
    · have horN : ∀ d ∈ (kept.map (canonTEqAll ∘ (·.substApart σs ρs))).map f,
          ∀ a b, d ≠ .or a b := by
        intro d hd
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
        rcases hf d₀ with h | h <;> rw [h]
        · exact hor d₀ hd₀
        · exact NNFFormula.toNormal_ne_or _ (hor d₀ hd₀) []
      rw [hψN, disjuncts_orList (by simpa using hnil) horN] at hmem
      obtain ⟨d₁, hd₁, hfd⟩ := List.mem_map.mp hmem
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd₁
      -- the part is a negated action at `s`, of an action that is `G` or reads as `G`
      obtain ⟨A, hA, hAG⟩ : ∃ A, (canonTEqAll ∘ (·.substApart σs ρs)) d =
          .atom false (.action A s) ∧ (A = G ∨ A.normFree registry.theory [] = G) := by
        rcases hf ((canonTEqAll ∘ (·.substApart σs ρs)) d) with h | h <;> rw [h] at hfd
        · exact ⟨G, hfd, .inl rfl⟩
        · generalize (canonTEqAll ∘ (·.substApart σs ρs)) d = e at hfd ⊢
          cases e with
          | atom b a =>
              cases a with
              | action A i =>
                  simp only [NNFFormula.toNormal, FormulaAtom.toNormal,
                    NNFFormula.atom.injEq, FormulaAtom.action.injEq] at hfd
                  obtain ⟨rfl, rfl, rfl⟩ := hfd
                  exact ⟨A, rfl, .inr rfl⟩
              | _ => simp [NNFFormula.toNormal, FormulaAtom.toNormal] at hfd
          | _ => simp [NNFFormula.toNormal] at hfd
      have hsub := subst_eq_of_canonTEqAll_substApart hA
      have hk := (List.mem_filter.mp hd).2
      rw [hsub, hr d (List.mem_filter.mp hd).1 A hsub hAG] at hk
      cases hk

end Instance

/-- **The saturation reads a match of a guarded universal of a leaf at the values of its binders at
which its guards hold** (`MatchRead`), over a carrier that is not structural, where the leaf
observes each action guard's action at a slot of the guard's time point (`GuardsObservedAt`) and
every variable of the leaf is below `k`: the saturation matches the universal with its binders
renamed apart from `k` up (`Guarded.apart`), which are no variable of the leaf
(`bindersApart_apart`), whose guards hold and whose actions the leaf observes at the binders'
values under the new names (`GuardsHoldAt.apart`, `GuardsObservedAt.apart`), and which the scope's
symbolic run reads as it reads the universal (`argwiseB_apart`); the guards' free variables are
bound to what the definitions resolve them to (`guardFree`), the action guards run through the
observations (`satRun_of_observedN`) and the equation guards through their passes
(`mem_matchEqGuards_of_guardedOfN`), in lockstep with the scope's symbolic run
(`Guarded.argwiseB`), binding every renamed binder at its value; and the checker reads the instance
of the universal at the bindings renamed back (`lookup_bindingsBack`). -/
theorem matchRead_of_guardsObservedN {X : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {dt : GDetailedTrace Sig} {φ : NNFFormula Sig} {g : Guarded Sig}
    {v : TermMetaId → Sig.GTerm} {w : TimeMetaId → Nat} {k : Nat}
    (hs : registry.theory.constructorStructural = false)
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsh : Passes ShapeTest.scope X) (hfaith : OpenNamesFaithful registry X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    (hφ : Constraint.formula φ ∈ readCtx X) (hg : guardedOf φ = some g)
    (hargw : g.argwiseB (argwiseGate registry.theory) = true)
    (hk : ∀ m ∈ X.flatMap Constraint.termMetas, m.val < k)
    (hhold : GuardsHoldAt registry.theory dt g tv iv v w)
    (hiv : ∀ a b, a ∈ X.flatMap Constraint.freeSlots → b ∈ X.flatMap Constraint.freeSlots →
      iv a = iv b → sameSlot (readCtx X) a b = true)
    {slot : TimeMetaId → TimeMetaId}
    (hobs : GuardsObservedAt registry.theory (readCtx X) g tv iv v w slot) :
    MatchRead registry (readCtx X) φ g k tv iv v w := by
  -- the universal as the saturation matches it: its binders renamed apart from `k` up
  have hsm : g.toMatch (!registry.theory.constructorStructural) k = g.apart k := by
    simp [Guarded.toMatch, hs]
  have hmodE : (!registry.theory.constructorStructural) = true := by simp [hs]
  unfold MatchRead
  rw [hsm, hmodE]
  -- the leaf as the check reads it
  have hdO : Passes ShapeTest.scope (readCtx X) := hsh.expand
  have hdW : ∀ c ∈ readCtx X, c.wellFormed = true := hsh.expand.wellFormed
  have hw : ∀ c ∈ readCtx X, ∀ p ∈ constraintArgs c,
      PatWithin (openBase registry X) (usedNames registry X) p :=
    fun c hc p hp => patWithin_of_mem_readCtx registry hc hp
  have hdefsW : ∀ d ∈ ctxDefs registry.theory (readCtx X),
      PatWithin (openBase registry X) (usedNames registry X) d.2 :=
    patWithin_ctxDefs registry.theory fun a b hab =>
      ⟨hw _ hab a (by simp [constraintArgs, formulaArgs]),
        hw _ hab b (by simp [constraintArgs, formulaArgs])⟩
  -- the variables of the leaf's definitions are the leaf's
  have hdefsX : ∀ d ∈ ctxDefs registry.theory (readCtx X), ∀ m ∈ d.2.metas,
      m ∈ X.flatMap Constraint.termMetas := by
    refine ctxDefs_of registry.theory (fun q => ∀ m ∈ q.metas, m ∈ X.flatMap Constraint.termMetas)
      (fun f as h a ha m hm => h m (by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩))
      fun a b hab => ⟨fun m hm => meta_mem_of_formula_mem_readCtx hab (by
        simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas, hm]), fun m hm => meta_mem_of_formula_mem_readCtx hab (by
        simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas, hm])⟩
  -- what the leaf's definitions resolve a pattern of the leaf to is one the matcher may bind
  have hres : ∀ p : Sig.GTermPattern,
      PatWithin (openBase registry X) (usedNames registry X) p →
      p.constructorOnly = true → p.wellFormed = true →
      (∀ m ∈ p.metas, m ∈ X.flatMap Constraint.termMetas) →
      Bindable registry X tv (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) p) := by
    intro p hpw hc hf hm
    refine ⟨patWithin_resolveN hdefsW _ p hpw, hdO.resolveN_constructorOnly registry.theory _ hc,
      hdO.resolveN_wellFormed registry.theory _ hf, fun m hm' => ?_⟩
    have hmX : m ∈ X.flatMap Constraint.termMetas := by
      rcases mem_metas_resolveN _ p hm' with hm' | ⟨d, hd, hm'⟩
      · exact hm m hm'
      · exact hdefsX d hd m hm'
    have hfix : defsSubst (ctxDefs registry.theory (readCtx X)) m = .metaVar m :=
      GTermPattern.metaVar_of_subst_eq_self _ (resolveN_fixed (ctxDefs_acyclic _ _) p) m hm'
    rw [htv m hmX]
    simp only [valuation]
    rw [← ctxDefs_readCtx, resolveN_of_fixed (q := .metaVar m) (by simpa using hfix)]
    rfl
  -- the guards' valuation
  have hθ := normTerm_guardVal (T := registry.theory) g.xs tv v
  -- the guards and the equation guards of `φ`
  obtain ⟨-, -, -, hgd, hge⟩ := guardedOf_spec hg
  have hdis : ∀ d ∈ φ.peelAll.2.2.disjuncts, d.constructorOnly = true ∧
      (∀ p ∈ formulaArgs d, PatWithin (openBase registry X)
        (usedNames registry X) p) ∧
      (∀ m ∈ d.termMetas, m ∈ X.flatMap Constraint.termMetas) ∧ d.wellFormed = true := by
    intro d hd
    have hφc : φ.passes .noDestructor = true :=
      (NNFFormula.passes_noDestructor φ).trans (Constraint.constructorOnly_of_scope (hdO _ hφ))
    have hφw : φ.passes .wellFormed = true :=
      (NNFFormula.passes_wellFormed φ).trans (hdW _ hφ)
    refine ⟨(NNFFormula.passes_noDestructor d).symm.trans
        (passes_of_mem_disjuncts _ (passes_peelAllAux φ [] [] hφc) d hd),
      fun p hp => hw _ hφ p ?_, fun m hm => meta_mem_of_formula_mem_readCtx hφ ?_,
      (NNFFormula.passes_wellFormed d).symm.trans
        (passes_of_mem_disjuncts _ (passes_peelAllAux φ [] [] hφw) d hd)⟩
    · have := formulaArgs_of_mem_disjuncts hd p hp
      rwa [NNFFormula.peelAll, formulaArgs_peelAllAux] at this
    · exact termMetas_peelAllAux φ [] [] m (termMetas_of_mem_disjuncts hd m hm)
  have hguard : ∀ p ∈ g.guards, p.1.constructorOnly = true ∧
      (∀ q ∈ actionArgs p.1, PatWithin (openBase registry X)
        (usedNames registry X) q) ∧ ∀ m ∈ p.1.metas, m ∈ X.flatMap Constraint.termMetas :=
    fun p hp => by
      obtain ⟨hc, hpw, hm, -⟩ := hdis _ (hgd p hp)
      exact ⟨hc, fun q hq => hpw q hq, fun m hm' => hm m (by
        simpa [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas] using hm')⟩
  have heqg : ∀ e ∈ g.eqs, (∀ q ∈ eqSides e,
      PatWithin (openBase registry X) (usedNames registry X) q ∧
        q.constructorOnly = true ∧ q.wellFormed = true) ∧
      ∀ m ∈ e.toTrace.termMetas, m ∈ X.flatMap Constraint.termMetas :=
    fun e he => by
      obtain ⟨hc, hpw, hm, hdw⟩ := hdis _ (hge e he)
      refine ⟨fun q hq => ?_, fun m hm' => hm m (by
        simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] using hm')⟩
      cases e with
      | mEq s t =>
          simp only [NNFFormula.constructorOnly, FormulaAtom.toTrace,
            TraceFormula.constructorOnly, Bool.and_eq_true] at hc
          simp only [NNFFormula.wellFormed, FormulaAtom.toTrace,
            TraceFormula.wellFormed, Bool.and_eq_true] at hdw
          simp only [eqSides, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨hpw _ (by simp [formulaArgs]), hc.1, hdw.1⟩
          · exact ⟨hpw _ (by simp [formulaArgs]), hc.2, hdw.2⟩
      | _ => simp [eqSides] at hq
  set defs := ctxDefs registry.theory (readCtx X) with hdefs_def
  set n := defs.length + 1 with hn_def
  set θ := guardVal registry.theory g.xs tv v with hθ_def
  -- the guards are well formed
  have hguardW : ∀ p ∈ g.guards, p.1.wellFormed = true := fun p hp => by
    have := (hdis _ (hgd p hp)).2.2.2
    simpa [NNFFormula.wellFormed, FormulaAtom.toTrace, TraceFormula.wellFormed] using this
  /- The universal renamed apart: every variable of the universal is below `k`, so its renamed
  binders are no variable of the leaf, and the renamed universal is the universal under other
  names. -/
  have hbelow : g.Below k := below_of_guardedOf hg fun m hm =>
    hk m (meta_mem_of_formula_mem_readCtx hφ (by simpa [Constraint.termMetas] using hm))
  have hapart : BindersApart (g.apart k).xs (readCtx X) := bindersApart_apart hk
  have hbA : GuardedBinds (g.apart k) := GuardedBinds.apart hg hbelow
  have hθa := normTerm_guardVal (T := registry.theory) (g.apart k).xs tv (apartVal k v)
  have hholdA : GuardsHoldAt registry.theory dt (g.apart k) tv iv (apartVal k v) w :=
    hhold.apart hbelow
  have hobsA : GuardsObservedAt registry.theory (readCtx X) (g.apart k) tv iv (apartVal k v) w
      slot :=
    hobs.apart hbelow
  -- the renamed guards apply no destructor, are well formed and within the leaf's names
  have hren : ∀ m : TermMetaId,
      PatWithin (openBase registry X) (usedNames registry X)
        (GTermPattern.metaVar (Guarded.apartName g.xs k m) : Sig.GTermPattern) :=
    fun _ => ⟨Nat.zero_le _, by simp [patConsts]⟩
  have hguardA : ∀ p ∈ (g.apart k).guards, p.1.constructorOnly = true ∧ p.1.wellFormed = true ∧
      ∀ q ∈ actionArgs p.1, PatWithin (openBase registry X) (usedNames registry X) q := by
    intro p hp
    obtain ⟨⟨G, i⟩, hq, rfl⟩ := List.mem_map.mp hp
    refine ⟨actConstructorOnly_subst_of (fun _ => rfl) (hguard _ hq).1, ?_, fun a ha => ?_⟩
    · show (G.subst _).wellFormed = true
      rw [← GActionPattern.passes_wellFormed]
      exact GActionPattern.passes_subst (fun _ => rfl) G
        ((GActionPattern.passes_wellFormed G).trans (hguardW _ hq))
    · change a ∈ actionArgs (G.subst _) at ha
      rw [actionArgs_subst] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact patWithin_subst hren a₀ ((hguard _ hq).2.1 a₀ ha₀)
  have heqgA : ∀ e ∈ (g.apart k).eqs, ∀ q ∈ eqSides e,
      PatWithin (openBase registry X) (usedNames registry X) q ∧
        q.constructorOnly = true ∧ q.wellFormed = true := by
    intro e he q hq
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    cases e₀ with
    | mEq s t =>
        simp only [FormulaAtom.subst, eqSides, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        have hside : ∀ p ∈ eqSides (FormulaAtom.mEq s t), PatWithin (openBase registry X)
            (usedNames registry X) (p.subst fun m => .metaVar (Guarded.apartName g.xs k m)) ∧
            (p.subst fun m => .metaVar (Guarded.apartName g.xs k m)).constructorOnly = true ∧
            (p.subst fun m => .metaVar (Guarded.apartName g.xs k m)).wellFormed = true := by
          intro p hp
          obtain ⟨hpw, hpc, hpf⟩ := (heqg _ he₀).1 p hp
          refine ⟨patWithin_subst hren p hpw, constructorOnly_subst_of (fun _ => rfl) hpc, ?_⟩
          rw [← GTermPattern.passes_wellFormed]
          exact GTermPattern.passes_subst (fun _ => rfl) p
            ((GTermPattern.passes_wellFormed p).trans hpf)
        rcases hq with rfl | rfl
        · exact hside s (by simp [eqSides])
        · exact hside t (by simp [eqSides])
    | _ => simp [FormulaAtom.subst, eqSides] at hq
  -- the leaf's definitions mention no renamed binder
  have hdefsA : ∀ d ∈ defs, (∀ m ∈ d.2.metas, m ∉ (g.apart k).xs) ∧ d.1 ∉ (g.apart k).xs := by
    intro d hd
    have h := ctxDefs_both_of registry.theory (ctx := readCtx X)
      (fun q => ∀ m ∈ q.metas, m ∉ (g.apart k).xs)
      (fun f as h a ha m hm => h m (by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩))
      (fun a b hab => ⟨fun m hm => hapart _ hab m (by
          simp [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
            TraceFormula.termMetas, hm]), fun m hm => hapart _ hab m (by
          simp [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
            TraceFormula.termMetas, hm])⟩) d hd
    exact ⟨h.1, h.2 d.1 (by simp)⟩
  -- the guards' free variables, bound to what the definitions resolve them to
  have hent : ∀ b ∈ guardFree defs n (g.apart k), ∃ y, b = (y, resolveN defs n (.metaVar y)) ∧
      y ∉ (g.apart k).xs ∧ y ∈ X.flatMap Constraint.termMetas := by
    intro b hb
    simp only [guardFree, List.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨hyin, hyx⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hy)
    have hyx' : y ∉ (g.apart k).xs := by simpa using hyx
    refine ⟨y, rfl, hyx', ?_⟩
    obtain ⟨hyin, -⟩ := free_of_mem_apart hbelow hyin hyx'
    rcases List.mem_append.mp hyin with hyin | hyin
    · obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.mp hyin
      exact (hguard p hp).2.2 y hyp
    · obtain ⟨e, he, hye⟩ := List.mem_flatMap.mp hyin
      exact (heqg e he).2 y hye
  have hGF : BindsAtN registry X tv (g.apart k).xs
      (guardVal registry.theory (g.apart k).xs tv (apartVal k v)) (guardFree defs n (g.apart k)) := by
    have hres' : ∀ y, y ∉ (g.apart k).xs → y ∈ X.flatMap Constraint.termMetas →
        Bindable registry X tv (resolveN defs n (.metaVar y)) ∧
          (∀ m ∈ (resolveN defs n (.metaVar y)).metas, m ∉ (g.apart k).xs) ∧
          registry.theory.normTerm ((resolveN defs n (.metaVar y)).eval (openNames registry X)) =
            (guardVal registry.theory (g.apart k).xs tv (apartVal k v)) y := by
      intro y hyx hyX
      refine ⟨hres (.metaVar y) ⟨Nat.zero_le _, by simp [patConsts]⟩ rfl rfl (by simpa using hyX),
        fun m hm => ?_, ?_⟩
      · rcases mem_metas_resolveN _ _ hm with hm | ⟨d, hd, hm⟩
        · simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
          rw [hm]; exact hyx
        · exact (hdefsA d hd).1 m hm
      · simp only [guardVal, overM, hyx, ↓reduceIte]
        rw [htv y hyX, ← eval_valuation_leaf registry X (.metaVar y)]
        rfl
    refine ⟨fun m p hmp => ?_, fun b hb => ?_⟩
    · obtain ⟨y, hyb, hyx, hyX⟩ := hent _ (Bindings.mem_of_lookup hmp)
      simp only [Prod.mk.injEq] at hyb
      obtain ⟨rfl, rfl⟩ := hyb
      exact hres' m hyx hyX
    · obtain ⟨y, rfl, hyx, hyX⟩ := hent b hb
      have hB := (hres' y hyx hyX).1
      exact ⟨hB.ctor, hB.wf⟩
  -- the scope's symbolic run of the renamed guards, as of the guards
  have hargw' : (g.apart k).argwiseB (argwiseGate registry.theory) = true := by
    rw [argwiseB_apart hbelow]; exact hargw
  simp only [Guarded.argwiseB, Bool.and_eq_true] at hargw'
  obtain ⟨hacts, heqsA⟩ := hargw'
  -- the run of the action guards
  obtain ⟨σ₁, ρ₁, hrun, hσ₁, hs₁, hdom₁, hb₁, hρ₁, hany₁, -⟩ := satRun_of_observedN
    (capped := true) (slot := slot) hs hgen hK hL hsh hfaith htv hapart hθa (g.apart k).guards
    (guardFree defs n (g.apart k)) [] []
    (fun p hp => ⟨(hguardA p hp).1, (hguardA p hp).2.1, (hguardA p hp).2.2, fun m hm => by
      by_cases hmx : m ∈ (g.apart k).xs
      · exact .inl hmx
      · refine .inr ?_
        rw [lookup_guardFree (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hm⟩)) hmx]
        rfl⟩)
    hacts
    (fun x hx => by
      simp only [List.not_mem_nil, iff_false, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none]
      cases h : (guardFree defs n (g.apart k)).lookup x with
      | none => rfl
      | some p =>
          obtain ⟨y, hyb, hyx, -⟩ := hent _ (Bindings.mem_of_lookup h)
          simp only [Prod.mk.injEq] at hyb
          exact absurd (hyb.1 ▸ hx) hyx)
    (fun p hp => by
      obtain ⟨-, A, hA, hAv⟩ := hobsA p hp
      exact ⟨A, hA, hAv⟩)
    hGF (by simp)
  have hslot : ∀ b ∈ ρ₁, b.2 = slot b.1 := fun b hb => by
    rcases hρ₁ b hb with hb | ⟨p, -, rfl⟩
    · cases hb
    · rfl
  have hρ₁' : ∀ b ∈ ρ₁, b.1 ∈ (g.apart k).is ∧ iv b.2 = w b.1 := fun b hb => by
    rcases hρ₁ b hb with hb | ⟨p, hp, rfl⟩
    · cases hb
    · exact ⟨hbA.guardSlots p hp, (hobsA p hp).1⟩
  -- the equation guards, whatever their order: every renamed binder is bound, at its value
  obtain ⟨σ, ρ, hmem, hσ, hρ, -, hallM, hallT⟩ := mem_matchEqGuards_of_guardedOfN
    (B := (actsArgwise (argwiseGate registry.theory) (g.apart k).xs (g.apart k).guards []).2)
    (S := (g.apart k).guards.map (·.2)) hgen hK hL hfaith htv hθa hbA hapart
    heqgA hholdA.2
    (fun e he y hy hyx => hs₁.isSome (by
      rw [lookup_guardFree (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨e, he, mem_toTrace_termMetas_of_eqTermMetas hy⟩)) hyx]
      rfl))
    (fun y hy _ => by
      obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.mp hy
      exact hb₁ p hp y hyp)
    (fun i hi _ => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact hany₁ p hp)
    hdom₁
    (fun i hi => by
      constructor
      · intro h
        obtain ⟨b, hb, hbi⟩ := List.any_eq_true.mp h
        rcases hρ₁ b hb with hb | ⟨p, hp, rfl⟩
        · cases hb
        · simp only [beq_iff_eq] at hbi
          exact List.mem_map.mpr ⟨p, hp, hbi⟩
      · intro h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        exact hany₁ p hp)
    heqsA hσ₁ hρ₁'
  -- the slots the match binds, and the other slots of the equation guards, are the leaf's
  have hρslots : (∀ c ∈ ρ, c.2 ∈ X.flatMap Constraint.freeSlots) ∧
      ∀ c ∈ ρ, c.1 ∈ (g.apart k).is :=
    SearchInstances.matchEqGuards_vals (P := (· ∈ X.flatMap Constraint.freeSlots))
      (g.apart k).eqs σ₁ ρ₁
      ⟨fun c hc => by
        rcases hρ₁ c hc with hc | ⟨p, hp, rfl⟩
        · cases hc
        · obtain ⟨-, A, hA, -⟩ := hobsA p hp
          exact freeSlot_mem_of_mem_readCtx (mem_of_observedList hA)
            (by simp [Constraint.freeSlots, NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
              TraceFormula.timeMetas]),
        fun c hc => (hρ₁' c hc).1⟩
      (fun a ha t ht => (eqs_free_apart hg k a ha t ht).imp id fun htf =>
        freeSlot_mem_of_mem_readCtx hφ (by simpa [Constraint.freeSlots] using htf))
      σ ρ hmem
  -- an equation guard between two time points is at slots of one class: their time points are
  -- the binders' values, which the guard equates
  have htime : ∀ i j, FormulaAtom.tEq i j ∈ g.eqs →
      sameSlot (readCtx X) (instSlots g.is ρ i) (instSlots g.is ρ j) = true := by
    intro i j hij
    have hslot : ∀ k ∈ (NNFFormula.atom (Sig := Sig) false (FormulaAtom.tEq i j)).timeMetas,
        instSlots g.is ρ k ∈ X.flatMap Constraint.freeSlots ∧
          iv (instSlots g.is ρ k) = overT g.is w iv k := by
      intro k hk
      by_cases hki : k ∈ g.is
      · have hany := hallT k hki
        obtain ⟨c, hc, hck⟩ := List.any_eq_true.mp hany
        obtain ⟨c', hc', hlk⟩ := SearchInstances.lookupSlot_of_key ⟨c, hc, by simpa using hck⟩
        have hk' : (!g.is.contains k || ρ.any (·.1 == k)) = true := by simp [hany]
        refine ⟨?_, ?_⟩
        · simp only [instSlots, hki, ↓reduceIte, hlk]
          exact hρslots.1 c' hc'
        · simp only [instSlots, hki, ↓reduceIte]
          exact iv_lookupSlot hρ hk'
      · have hfree := (SearchInstances.guardedOf_eqs_free hg _ hij k hk).resolve_left hki
        refine ⟨?_, ?_⟩
        · simp only [instSlots, hki, ↓reduceIte]
          exact freeSlot_mem_of_mem_readCtx hφ (by simpa [Constraint.freeSlots] using hfree)
        · simp [instSlots, hki, overT]
    have hval := hhold.2 _ hij
    simp only [FormulaAtom.evalT] at hval
    obtain ⟨hi, hiv'⟩ := hslot i (by simp [NNFFormula.timeMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.timeMetas])
    obtain ⟨hj, hjv'⟩ := hslot j (by simp [NNFFormula.timeMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.timeMetas])
    exact hiv _ _ hi hj (by rw [hiv', hjv']; exact hval)
  -- the match keeps the slots of the action guards
  have hslotρ : ∀ p ∈ g.guards, instSlots g.is ρ p.2 = slot p.2 := by
    intro p hp
    obtain ⟨G, i⟩ := p
    have hpA : (G.subst fun m => .metaVar (Guarded.apartName g.xs k m), i) ∈
        (g.apart k).guards :=
      List.mem_map.mpr ⟨(G, i), hp, rfl⟩
    have hk := hany₁ _ hpA
    show instSlots g.is ρ i = slot i
    rw [show instSlots g.is ρ i = lookupSlot ρ i by
        simp [instSlots, (GuardedBinds.of_guardedOf hg).guardSlots _ hp],
      lookupSlot_matchEqGuards (g.apart k).eqs σ₁ ρ₁ hk (σ, ρ) hmem]
    unfold lookupSlot
    cases hf : ρ₁.find? (fun q => q.1 == i) with
    | none =>
        obtain ⟨c, hc, hck⟩ := List.any_eq_true.mp hk
        exact absurd hck (by simpa using List.find?_eq_none.mp hf c hc)
    | some c =>
        have hck : c.1 = i := by simpa using List.find?_some hf
        simp only
        rw [hslot c (List.mem_of_find?_eq_some hf), hck]
  -- the bindings renamed back: a binder `x` is bound to what the match binds `x + k` to
  set σx := bindingsBack true k (g.apart k).xs σ with hσx
  have hgaxs : ∀ y ∈ (g.apart k).xs, k ≤ y.val := fun y hy => le_of_mem_apart_xs hy
  have hlookup : ∀ x ∈ g.xs, σx.lookup x = σ.lookup ⟨x.val + k⟩ := fun x hx =>
    lookup_bindingsBack hgaxs (List.mem_map.mpr ⟨x, hx, rfl⟩) σ
  have hval : ∀ x ∈ g.xs, ∃ r, σx.lookup x = some r ∧ Bindable registry X tv r ∧
      registry.theory.normTerm (r.eval (openNames registry X)) = θ x := by
    intro x hx
    have hxa : (⟨x.val + k⟩ : TermMetaId) ∈ (g.apart k).xs := List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hallM _ hxa)
    obtain ⟨hrB, -, hrv⟩ := hσ.lookup _ r hr
    refine ⟨r, by rw [hlookup x hx, hr], hrB, ?_⟩
    rw [hrv, ← apartName_of_mem (k := k) hx,
      guardVal_apartName registry.theory g tv v (hbelow.1 x hx), hθ_def]
  -- the instance
  obtain ⟨ψ, hinst⟩ := instantiateE_isSome registry defs n (readCtx X) φ σx ρ
  obtain ⟨ψN, hwN⟩ : ∃ ψN, (Constraint.formula ψ).toNormal registry.theory = .formula ψN := by
    unfold Constraint.toNormal
    split
    · exact ⟨ψ, rfl⟩
    · exact ⟨_, rfl⟩
  set σs := instSubst g.xs σx with hσs
  -- the instance of a variable of the leaf or of a binder has its value
  have hpt : ∀ m, (m ∈ g.xs ∨ m ∈ X.flatMap Constraint.termMetas) →
      registry.theory.normTerm ((σs m).eval (valuation registry X)) =
        registry.theory.normTerm (θ m) := by
    intro m hm
    by_cases hmx : m ∈ g.xs
    · obtain ⟨r, hr, hrB, hrv⟩ := hval m hmx
      have hsub : σs m = r := by
        simp only [hσs, instSubst, hmx, ↓reduceIte, Bindings.toSubst, hr]
        rfl
      rw [hsub, GTermPattern.eval_congr r (hrB.valuation_eq htv), hrv, hθ m]
    · have hmX := hm.resolve_left hmx
      have hsub : σs m = .metaVar m := by simp [hσs, instSubst, hmx]
      rw [hsub]
      simp only [GTerm.eval, hθ_def, guardVal, overM, hmx, ↓reduceIte,
        registry.theory.normTerm_idempotent, htv m hmX]
  have hvalP : ∀ p : Sig.GTermPattern, (∀ m ∈ p.metas, m ∈ X.flatMap Constraint.termMetas) →
      registry.theory.normTerm ((p.subst σs).eval (valuation registry X)) =
        registry.theory.normTerm (p.eval θ) := by
    intro p hp
    rw [GTermPattern.eval_subst]
    exact normTerm_eval_congr _ p fun m hm => hpt m (.inr (hp m hm))
  have hvalA : ∀ G : GActionPattern Sig, (∀ m ∈ G.metas, m ∈ X.flatMap Constraint.termMetas) →
      (G.subst σs).evalT registry.theory (valuation registry X) = G.evalT registry.theory θ := by
    intro G hG
    have := GActionPattern.evalT_congr_normal registry.theory
      (ρ₁ := fun m => (σs m).eval (valuation registry X)) (ρ₂ := θ) G
      fun m hm => hpt m (.inr (hG m hm))
    unfold GActionPattern.evalT at this ⊢
    rw [GActionPattern.eval_subst]
    exact this
  -- an action of the leaf's expansion is one without destructors, within the leaf's names
  have hobsA' : ∀ {A : GActionPattern Sig} {s : TimeMetaId}, (A, s) ∈ observedList (readCtx X) →
      A.constructorOnly = true ∧
        (∀ a ∈ actionArgs A, PatWithin (openBase registry X) (usedNames registry X) a) ∧
        ∀ m ∈ A.metas, m ∈ X.flatMap Constraint.termMetas := by
    intro A s hA
    have hAc := mem_of_observedList hA
    refine ⟨Constraint.constructorOnly_of_scope (hdO _ hAc),
      fun a ha => hw _ hAc a (by simpa [constraintArgs, formulaArgs] using ha),
      fun m hm => meta_mem_of_formula_mem_readCtx hAc (by
        simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas] using hm)⟩
  -- the bindings substitute patterns without destructors within the leaf's names
  have hσsW : ∀ m, PatWithin (openBase registry X) (usedNames registry X) (σs m) ∧
      (σs m).constructorOnly = true := by
    intro m
    by_cases hmx : m ∈ g.xs
    · obtain ⟨r, hr, hrB, -⟩ := hval m hmx
      have : σs m = r := by
        simp only [hσs, instSubst, hmx, ↓reduceIte, Bindings.toSubst, hr]
        rfl
      rw [this]
      exact ⟨hrB.within, hrB.ctor⟩
    · have : σs m = .metaVar m := by simp [hσs, instSubst, hmx]
      rw [this]; exact ⟨⟨Nat.zero_le _, by simp [patConsts]⟩, rfl⟩
  have hxs : g.xs = φ.peelAll.1 := (guardedOf_spec hg).1
  have his : g.is = φ.peelAll.2.1 := (guardedOf_spec hg).2.1
  refine ⟨σ₁, σ, ρ₁, ρ, ψ, ψN, hrun, by rw [hs]; exact hmem,
    List.all_eq_true.mpr fun b hb => by
      obtain ⟨b', hb', hbe⟩ := mem_bindingsBack hb
      have := hσ.entries b' hb'
      simp [hbe, this.1, this.2],
    hinst, hwN, List.all_eq_true.mpr fun p hp => ?_,
    List.all_eq_true.mpr fun a ha => ?_, fun x hx => ?_, fun i hi => ?_⟩
  · -- an action guard: the residual keeps no spelling of its instance
    obtain ⟨G, i⟩ := p
    obtain ⟨-, A, hA, hAv⟩ := hobs _ hp
    obtain ⟨hAc, hAw, hAX⟩ := hobsA' hA
    have hGX := (hguard _ hp).2.2
    show (!ψN.disjuncts.contains (.atom false (.action (G.subst σs) (instSlots g.is ρ i)))) = true
    rw [toNormal_disjuncts_contains_eq_false hinst hwN ?_]
    · rfl
    intro d hd A' hdA hA'G
    rw [← hxs, ← his] at hdA
    -- the disjunct is a negated action of the body
    obtain ⟨A₀, j, rfl, rfl⟩ : ∃ A₀ j, d = .atom false (.action A₀ j) ∧ A' = A₀.subst σs := by
      cases d with
      | atom b a0 =>
          cases a0 with
          | action A₀ j =>
              simp only [NNFFormula.subst, FormulaAtom.subst, NNFFormula.atom.injEq,
                FormulaAtom.action.injEq] at hdA
              exact ⟨A₀, j, by rw [hdA.1], hdA.2.1.symm⟩
          | _ => simp [NNFFormula.subst, FormulaAtom.subst] at hdA
      | _ => simp [NNFFormula.subst] at hdA
    obtain ⟨hdc, hdw, hdm, -⟩ := hdis _ hd
    have hA₀c : A₀.constructorOnly = true := by
      simpa [NNFFormula.constructorOnly, FormulaAtom.toTrace, TraceFormula.constructorOnly]
        using hdc
    refine refutedIn_action_of_evalT hgen hsh hfaith (A := A)
      (by rw [hslotρ _ hp]; exact hA) hAc hAw ?_ ?_ ?_
    · exact actConstructorOnly_subst_of (fun m => (hσsW m).2) hA₀c
    · intro q hq
      rw [actionArgs_subst] at hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      exact patWithin_subst (fun m => (hσsW m).1) q₀ (hdw q₀ (by simp [formulaArgs, hq₀]))
    · rw [← GActionPattern.evalT_congr registry.theory A fun m hm => htv m (hAX m hm), hAv,
        ← hvalA G hGX]
      rcases hA'G with h | h
      · rw [h]
      · rw [← h, GActionPattern.evalT_normFree]
  · -- an equation guard: refuted
    rcases eqs_kind_of_guardedOf hg a ha with ⟨s, t, rfl⟩ | ⟨i, j, rfl⟩
    · obtain ⟨hsides, hm⟩ := heqg _ ha
      obtain ⟨hsw, hsc, -⟩ := hsides s (by simp [eqSides])
      obtain ⟨htw, htc, -⟩ := hsides t (by simp [eqSides])
      have hval := hhold.2 _ ha
      simp only [FormulaAtom.evalT, GTheory.TermEq] at hval
      have hoe := openEq_of_valuation_eq hgen hsh hfaith
        (fun a b hab => ⟨patWithin_of_constraintArgs registry hab (by simp [constraintArgs,
          formulaArgs]), patWithin_of_constraintArgs registry hab (by simp [constraintArgs,
          formulaArgs])⟩)
        (constructorOnly_subst_of (fun m => (hσsW m).2) hsc)
        (constructorOnly_subst_of (fun m => (hσsW m).2) htc)
        (patWithin_subst (fun m => (hσsW m).1) s hsw)
        (patWithin_subst (fun m => (hσsW m).1) t htw)
        (by
          simp only [GTermPattern.evalT]
          rw [hvalP s fun m hm' => hm m (by
              simp [FormulaAtom.toTrace, TraceFormula.termMetas, hm']),
            hvalP t fun m hm' => hm m (by
              simp [FormulaAtom.toTrace, TraceFormula.termMetas, hm']), hval])
      rw [← ctxDefs_readCtx] at hoe
      show refutedIn registry defs n (readCtx X)
        ((NNFFormula.atom false (.mEq s t)).subst σs (instSlots g.is ρ)) = true
      have hoe' : openEq registry.theory (resolveN defs n (s.subst σs))
          (resolveN defs n (t.subst σs)) = true := hoe
      simp only [NNFFormula.subst, FormulaAtom.subst, refutedIn, hoe', Bool.or_true,
        Bool.true_or]
    · simp only [NNFFormula.subst, FormulaAtom.subst, refutedIn, htime i j ha, Bool.true_or]
  · -- the binders' values
    obtain ⟨r, hr, hrB, hrv⟩ := hval x hx
    have hsub : σs x = r := by
      simp only [hσs, instSubst, hx, ↓reduceIte, Bindings.toSubst, hr]
      rfl
    show registry.theory.normTerm ((σs x).eval tv) = _
    rw [hsub, hrB.eval_eq, hrv]
    simp [hθ_def, guardVal, overM, hx]
  · have hk : (!g.is.contains i || ρ.any (·.1 == i)) = true := by simp [hallT i hi]
    have hiA : i ∈ (g.apart k).is := hi
    rw [show instSlots g.is ρ i = lookupSlot ρ i by simp [instSlots, hi], iv_lookupSlot hρ hk]
    simp [overT, hiA]

/-- **The saturation reads a match of a guarded universal of a leaf at the values of its binders at
which its guards hold** (`MatchRead`), on every carrier where every variable of the leaf is below
`k`: over a structural one syntactically, the universal as it stands
(`matchRead_of_guardsObserved`), the carrier normalizing every constructor argument by argument;
over any other modulo the theory, its binders renamed apart from `k` up
(`matchRead_of_guardsObservedN`). -/
theorem matchRead_of_guardsObserved_any {X : Ctx Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} {dt : GDetailedTrace Sig} {φ : NNFFormula Sig} {g : Guarded Sig}
    {v : TermMetaId → Sig.GTerm} {w : TimeMetaId → Nat} {k : Nat}
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsh : Passes ShapeTest.scope X) (hfaith : OpenNamesFaithful registry X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    (hφ : Constraint.formula φ ∈ readCtx X) (hg : guardedOf φ = some g)
    (hargw : g.argwiseB (argwiseGate registry.theory) = true)
    (hk : ∀ m ∈ X.flatMap Constraint.termMetas, m.val < k)
    (hhold : GuardsHoldAt registry.theory dt g tv iv v w)
    (hiv : ∀ a b, a ∈ X.flatMap Constraint.freeSlots → b ∈ X.flatMap Constraint.freeSlots →
      iv a = iv b → sameSlot (readCtx X) a b = true)
    {slot : TimeMetaId → TimeMetaId}
    (hobs : GuardsObservedAt registry.theory (readCtx X) g tv iv v w slot) :
    MatchRead registry (readCtx X) φ g k tv iv v w := by
  cases hs : registry.theory.constructorStructural
  · exact matchRead_of_guardsObservedN hs hgen hK hL hsh hfaith htv hφ hg hargw hk hhold hiv hobs
  · have h := matchRead_of_guardsObserved (registry.theory.constructorStructural_sound hs).2.2 hsh
      hfaith htv hφ hg hhold hiv hobs
    unfold MatchRead
    simpa only [hs, Bool.not_true, Guarded.toMatch, Bool.false_eq_true, ↓reduceIte,
      bindingsBack_false] using h

end Tamalean.Metatheory.Refutation.SolvedForm
