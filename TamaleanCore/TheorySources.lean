import TamaleanCore.AtomicSources
import TamaleanCore.Deduction
import TamaleanCore.RTheory
import TamaleanCore.Theory

/-!
# Theory-generic source lemmas

Obligations about an **equational theory**, as opposed to a protocol: they were first
proved inside the signed-DH example and are stated here once, for any AC carrier
(`GTheory.ofACSpec`) or any registry whose theory is argument-wise at a symbol.

* `GTheory.ofACSpec_headInjective` — every symbol with no AC/tower declaration is
  injective modulo the AC normalizer (the side condition of the alias-aware
  honest-freshness catch-all, `AtomicSources.HeadInjective`).
* `ku_opaque_sources` — a `KU` fact whose term is headed by a symbol at which the
  theory is argument-wise was either coerced from `KD`, or built from `KU` of its
  arguments.  A concrete theory instantiates it (the DH library does, at every symbol
  but `exp`).
-/

namespace TamaleanCore

open TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## Head injectivity away from the declared symbols -/

/-- **Every undeclared symbol is injective modulo AC.**  The AC normalizer is
argument-wise at a symbol with no declaration, so two same-headed normal forms have
pointwise-equal arguments. -/
theorem GTheory.ofACSpec_headInjective (A : AC.ACSpec Sig.toGTermSignature) :
    AtomicSources.HeadInjective (GTheory.ofACSpec A) (fun f => (A.declFor f).isNone) := by
  intro f hf as bs _hlen heq p hp
  have hnone : A.declFor f = none := Option.isNone_iff_eq_none.mp hf
  rw [GTheory.ofACSpec_normFunc_argwise A hnone as,
    GTheory.ofACSpec_normFunc_argwise A hnone bs] at heq
  injection heq with _ hargs
  exact AtomicSources.zip_of_map_eq hargs p hp

/-- **Every opaque symbol of a rewrite theory is injective.**  An `RTheory` declares
which heads its normalizer leaves argument-wise (`isOpaque`, certified by `gated`), and
at those heads two equal normal forms have pointwise-equal arguments.  This is the weak
theories' counterpart of `ofACSpec_headInjective`, and it is what lets a protocol over
xor or the full DH group reuse the alias machinery away from the theory's own symbols. -/
theorem GTheory.ofRTheory_headInjective (R : RTheory Sig.toGTermSignature) :
    AtomicSources.HeadInjective (GTheory.ofRTheory R) R.isOpaque := by
  intro f hf as bs _hlen heq p hp
  rw [show (GTheory.ofRTheory R).normTerm = Normalization.norm R.top from rfl] at heq
  rw [R.gated.argwise f hf as, R.gated.argwise f hf bs] at heq
  injection heq with _ hargs
  exact AtomicSources.zip_of_map_eq hargs p hp

/-! ## `KU` sources at an argument-wise symbol -/

/-- **`KU` of an argument-wise constructor.**  If the registry's theory preserves top
shapes and is argument-wise at `f`, then a reachable `KU(norm (f args))` was either
coerced from a reachable `KD(f args)`, or constructed from reachable `KU a` for every
argument `a`.

No `FreshSafe` hypothesis: being argument-wise at `f` already rules out the `genFresh`
producer, because `norm (f args)` is then an application, never a fresh atom.  So this
holds for **weak** theories too (xor, the full DH group), where the strong freshness law
is false. -/
theorem ku_opaque_sources
    {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (hshape : ∀ t : Sig.GTerm,
      Spine.topShape (registry.theory.normTerm t) = Spine.topShape t)
    (f : Sig.FunSym)
    (hf : ∀ args : List Sig.GTerm, registry.theory.normTerm (.func f args) =
      .func f (args.map registry.theory.normTerm))
    (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      ∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a) := by
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  rcases ku_producer_classification hstd hrule hconcl with
    hcoerce | hpub | hgenFresh | ⟨g, hconstruct⟩
  · left
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    refine ⟨p, hpi, state0, hpre0, ?_⟩
    rw [GStep.conclusion, hcoerce] at hconcl
    simp only [AttackerRules.coerce, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_singleton, GFactPattern.evalT,
      GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval] at hconcl
    have harg : registry.theory.normTerm (.func f args) =
        (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
      simpa using hconcl
    have hprem : GFact.KD (registry.theory.normTerm (.func f args)) ∈
        (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨GFactPattern.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]
        simp [AttackerRules.coerce]
      · simp only [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
          GFactPattern.eval, GTermPattern.eval_metaVar]
        rw [← harg]
    have hav := htrans.premise_avail _ hprem
    simpa [registry.theory.normFact_eq, GFact.mapTerms,
      registry.theory.normTerm_idempotent] using hav
  · have hconst := AttackerRules.pub_concludes_const hp hpub hconcl hside
    rw [hf args] at hconst
    simp [GTerm.IsConst] at hconst
  · obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hFr := htrans.premise_avail _
      (Multiset.mem_filter.mp
        (AttackerRules.genFresh_consumes_fresh hp hgenFresh hconcl)).1
    have hfresh := reachable_Fr_isFresh registry hstd.1 hpre0 hFr
    exfalso
    -- No `FreshSafe` needed: at an argument-wise symbol the normal form *is* an
    -- application, so it is not a fresh atom.
    rw [hf args] at hfresh
    simp [GTerm.IsFresh] at hfresh
  · right
    intro a ha
    have htheory : (dt[p]'hp).theory = registry.theory :=
      registry.step_theory htr hp
    rw [GStep.conclusion, hconstruct] at hconcl
    simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_singleton, GFactPattern.evalT,
      GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval,
      GTermPattern.eval_func, List.map_map, Function.comp_def] at hconcl
    have hterm : registry.theory.normTerm (.func f args) =
        registry.theory.normTerm
          (.func g ((List.range (Sig.funArity g)).map
            (fun n => (dt[p]'hp).valuation ⟨n⟩))) := by
      rw [htheory] at hconcl
      simpa using hconcl
    have hfg : f = g := by
      have hsh := congrArg Spine.topShape hterm
      rw [hshape, hshape] at hsh
      simp only [Spine.topShape, Option.some.injEq, Prod.mk.injEq] at hsh
      exact hsh.1
    subst g
    have hargs : args.map registry.theory.normTerm =
        ((List.range (Sig.funArity f)).map
          (fun n => (dt[p]'hp).valuation ⟨n⟩)).map registry.theory.normTerm := by
      rw [hf, hf] at hterm
      injection hterm
    have hnormMem : registry.theory.normTerm a ∈
        ((List.range (Sig.funArity f)).map
          (fun n => (dt[p]'hp).valuation ⟨n⟩)).map registry.theory.normTerm := by
      rw [← hargs]
      exact List.mem_map_of_mem ha
    rw [List.mem_map] at hnormMem
    obtain ⟨v, hv, hnorm⟩ := hnormMem
    rw [List.mem_map] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    refine ⟨p, hpi, state0, hpre0, ?_⟩
    have hprem : GFact.KU (registry.theory.normTerm a) ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨GFactPattern.KU (.metaVar ⟨n⟩), ?_, ?_⟩
      · rw [hconstruct]
        simp only [AttackerRules.kuApplyRule]
        exact List.mem_map_of_mem (List.mem_map_of_mem hn)
      · simp only [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
          GFactPattern.eval, GTermPattern.eval_metaVar]
        rw [htheory]
        exact congrArg GFact.KU hnorm
    have hav := htrans.premise_avail _ hprem
    simpa [registry.theory.normFact_eq, GFact.mapTerms,
      registry.theory.normTerm_idempotent] using hav

end TamaleanCore
