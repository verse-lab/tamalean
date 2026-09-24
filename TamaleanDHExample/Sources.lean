import TamaleanDHExample.ModelComm
import TamaleanCore.DerivedSources
import TamaleanCore.Deduction
import TamaleanCore.TheorySources
import TamaleanCore.DestructorAlienHead
import TamaleanTheories.DH.Sources

/-!
# Source refinements for the signed-DH model, over the FRAGMENT

This development runs against `ModelComm.lean` (`builtins: diffie-hellman-commutation`),
**not** against `Model.lean`, which selects Tamarin's full DH theory.  The reason is the
one-step `KU` source analysis: it is false for a theory with *collapse* rules.  Under the
full theory `exp(t, one)` normalizes to `t`, so the attacker can conclude `KU(f(args))`
from a `kuApply[exp]` step whose premises are `KU(f(args))` and `KU(one)` — and then
"either learned via `KD`, or built from the arguments" fails.  `SourcesGroup.lean` states
the honest three-way version for that model.

**What the carrier is now.**  A model's `equations:` block is no longer only a set of
attacker rewrite rules: it is also folded into the registry's equational carrier, so

    registry.theory = GTheory.ofRTheory rtheory
    rtheory         = RTheory.withDestructors (RTheory.ofAC (AC.towerSpec₁ .exp)) destructors …

Two consequences matter here.  Normalization
is no longer the identity, because `extract(sign(m, k))` reduces to `m`.  And the carrier
now *does* have collapse rules, so the theory-generic `ku_opaque_sources` — which needs
normalization to preserve top shapes — no longer applies, and the generic replacement
`TamaleanCore.ku_opaque_sources_withDestructors` carries a third case (`ku_opaque_sources_weak`
below).

**Why two cases survive anyway.**  The third case is a `kuApply[g]` step at a symbol `g`
where normalization is *not* argument-wise, i.e. `g` is `exp` or a destructor head.  But
`AttackerRules.kuApplyRules` ranges over the **non-destructor** symbols only, so no
`kuApply[extract]`/`kuApply[exᵢ]` rule is in the registry (`kuApply_nonDestructor`); and
at every non-destructor symbol the combined carrier is still shape-preserving
(`shapeSafe_of_nonDestructor`), which contradicts the queried head.  So for *this*
registry the collapse case is empty, and `ku_nonExp_sources` keeps its two-way conclusion —
under the gate `rtheory.isOpaque f = true` (`f` is neither `exp` nor a destructor head)
instead of the old `f ≠ .exp`, which is no longer sufficient.

Every theorem below is a theorem modulo exponent commutativity together with the model's
own six destructor equations.
-/

namespace TamaleanDHExample.Sources

open TamaleanCore TamaleanCore.DerivedSources TamaleanDHExample.DHComm

private abbrev Term := protocolSig.GTerm
private abbrev TermPattern := protocolSig.GTermPattern

private abbrev mv (i : Nat) : TermPattern := .metaVar ⟨i⟩
private abbrev constP (s : String) : TermPattern := .concrete (.const s)
private abbrev appP (f : Fun) (args : List TermPattern) : TermPattern := .func f args

/-- The signed first-flight message accepted by Alice. -/
def aliceInputP (B A X Y skB : TermPattern) : TermPattern :=
  appP .sign [appP .format [constP "0", B, A, appP .exp [constP "g", X], Y], skB]

/-- The unsigned first-flight payload authenticated by Bob's signature. -/
def bobPayloadP (B A X Y : TermPattern) : TermPattern :=
  appP .format [constP "0", B, A, X, Y]

/-- The generated registry has the standard attacker-prefix shape required by
the generic producer classifiers — over the builtin's symbols, whose theory-deconstruction
rules (`d_exp`) the attacker also has. -/
theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-! ## The combined carrier: gates and their consequences

`registry.theory` is `GTheory.ofRTheory rtheory`, and `rtheory`'s two gates are the
combined ones: `isOpaque f` says normalization is argument-wise at `f` (true away from
`exp` and the six destructor heads), `shapeSafe f` says it at least preserves `f`'s head
and arity (true away from the destructor heads). -/

/-- Normalization is argument-wise at an opaque head — the carrier's own gate. -/
theorem norm_argwise {f : Fun} (hf : rtheory.isOpaque f = true) (args : List Term) :
    registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm) :=
  rtheory.gated.argwise f hf args

/-- Normalization preserves head and arity at a shape-safe head. -/
theorem norm_shape {g : Fun} (hg : rtheory.shapeSafe g = true) (args : List Term) :
    Spine.topShape (registry.theory.normTerm (.func g args)) = some (g, args.length) :=
  rtheory.gated.shape g hg args

/-- Every destructor rule of the model is headed by a declared destructor. -/
theorem destructors_heads : ∀ r ∈ destructors.rules,
    protocolSig.isDestructor r.head = true := by decide

/-- Hence no destructor rule fires at a constructor head. -/
theorem ruleFor_none_of_nonDestructor {g : Fun} (hg : protocolSig.isDestructor g = false) :
    destructors.ruleFor g = none := by
  cases h : destructors.ruleFor g with
  | none => rfl
  | some r =>
      obtain ⟨hmem, hhead⟩ := destructors.ruleFor_some h
      have hdes := destructors_heads r hmem
      rw [hhead, hg] at hdes
      exact absurd hdes (by simp)

/-- **The destructor layer is the only thing that can change a head.**  Away from the
six destructor heads the combined normalizer still preserves top shapes: the AC base
`RTheory.ofAC` is shape-safe everywhere (`exp` included — commutation keeps the head),
and the destructor layer only fires where it has a rule. -/
theorem shapeSafe_of_nonDestructor {g : Fun} (hg : protocolSig.isDestructor g = false) :
    rtheory.shapeSafe g = true := by
  have hsafe : rtheory.shapeSafe g = !(destructors.ruleFor g).isSome := rfl
  rw [hsafe, ruleFor_none_of_nonDestructor hg]
  rfl

/-- Every `KU` conclusion pattern of a registry rule that is an application has a
**constructor** head: `AttackerRules.kuApplyRules` ranges over the non-destructor
symbols, the other attacker rules conclude `KU` of a metavariable or a constant, and the
protocol rules conclude no `KU` at all. -/
def kuHeadConstructor (lr : GLawfulProtocolRule protocolSig) : Bool :=
  lr.rule.conclusions.all fun fp =>
    match fp with
    | .KU (.func h _) => !protocolSig.isDestructor h
    | _ => true

theorem registry_kuHeads : registry.rules.all kuHeadConstructor = true := by decide

/-- **No `kuApply` at a destructor.**  The attacker cannot *construct* with a destructor
symbol; destructors reach him only through the derived `kdApply` deconstruction rules.
This is what closes the collapse case of the generic weak source lemma for this
registry. -/
theorem kuApply_nonDestructor {lr : GLawfulProtocolRule protocolSig}
    (hmem : lr ∈ registry.rules) {g : Fun}
    (hg : lr.rule = AttackerRules.kuApplyRule protocolSig g) :
    protocolSig.isDestructor g = false := by
  have h := List.all_eq_true.mp registry_kuHeads lr hmem
  have hconc : GFactPattern.KU (.func g ((List.range (protocolSig.funArity g)).map
      (fun i => .metaVar ⟨i⟩))) ∈ lr.rule.conclusions := by
    rw [hg]; simp [AttackerRules.kuApplyRule]
  have hall := List.all_eq_true.mp h _ hconc
  simpa using hall

/-! ## Theory-aware constructor sources

The generic derived-source pass is disabled for non-syntactic theories, so the `KU`
sources at a constructor have to come from a theory-aware lemma. -/

/-- **The generic form, straight from the core lemma for `builtin ⊎ destructors`
carriers.**  Three cases: learned via `KD`, built from the arguments, or *collapsed out
of* an earlier-known term that contains it.  Nothing about this registry is used, so the
third case is still open here; `ku_nonExp_sources` below rules it out. -/
theorem ku_opaque_sources_weak (f : Fun) (hf : rtheory.isOpaque f = true) (args : List Term)
    {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Term, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u :=
  TamaleanCore.ku_opaque_sources_withDestructors registry_standard _ destructors _ _ rfl
    f hf args htr hpre hKU

/-- **`KU` sources at a constructor, over builtin ⊎ destructors — with the collapse case
eliminated.**  A reachable `KU(norm (f args))` at a head `f` where the combined carrier is
argument-wise (`rtheory.isOpaque f`, i.e. `f` is neither `exp` nor one of the six
destructor heads) was either coerced from a reachable `KD(f args)`, or constructed from a
reachable `KU a` for every argument `a`.

The proof follows `TamaleanCore.ku_opaque_sources` but replaces its global shape
hypothesis — false here, since `norm (extract (sign m k)) = m` — with two facts about
*this* registry: a `kuApply[g]` step has a non-destructor `g` (`kuApply_nonDestructor`),
and at a non-destructor `g` the carrier still preserves head and arity
(`shapeSafe_of_nonDestructor`).  That contradicts `f ≠ g`, so the collapse case of
`ku_opaque_sources_weak` is empty.

The side condition used to read `f ≠ .exp`.  That is no longer sufficient: with the
model's `equations:` folded into the carrier, `norm (extract (sign m k)) = m` makes the
two-way claim false at `f = .extract`. -/
theorem ku_nonExp_sources (f : Fun) (hf : rtheory.isOpaque f = true) (args : List Term)
    {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      ∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a) := by
  have hfarg := norm_argwise hf
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  rcases ku_producer_classification registry_standard hrule hconcl with
    hcoerce | hpub | hgenFresh | ⟨g, hconstruct⟩
  · -- coerced from destruction knowledge
    left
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
  · -- `pub` concludes a constant, and `f args` normalizes to an application
    have hconst := AttackerRules.pub_concludes_const hp hpub hconcl hside
    rw [hfarg args] at hconst
    simp [GTerm.IsConst] at hconst
  · -- `genFresh` concludes a fresh atom, likewise impossible
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hFr := htrans.premise_avail _
      (Multiset.mem_filter.mp
        (AttackerRules.genFresh_consumes_fresh hp hgenFresh hconcl)).1
    have hfresh := reachable_Fr_isFresh registry registry_standard.1 hpre0 hFr
    exfalso
    rw [hfarg args] at hfresh
    simp [GTerm.IsFresh] at hfresh
  · -- a construction step `kuApply[g]`
    right
    intro a ha
    have htheory : (dt[p]'hp).theory = registry.theory :=
      registry.step_theory htr hp
    have hgnd : protocolSig.isDestructor g = false :=
      kuApply_nonDestructor hrule hconstruct
    rw [GStep.conclusion, hconstruct] at hconcl
    simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_singleton, GFactPattern.evalT,
      GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval,
      GTermPattern.eval_func, List.map_map, Function.comp_def] at hconcl
    have hterm : registry.theory.normTerm (.func f args) =
        registry.theory.normTerm
          (.func g ((List.range (protocolSig.funArity g)).map
            (fun n => (dt[p]'hp).valuation ⟨n⟩))) := by
      rw [htheory] at hconcl
      simpa using hconcl
    -- both heads are shape-safe, so the construction really was at `f`
    have hfg : f = g := by
      have hsh := congrArg Spine.topShape hterm
      rw [norm_shape (rtheory.gated.opaque_shape f hf),
        norm_shape (shapeSafe_of_nonDestructor hgnd)] at hsh
      simp only [Option.some.injEq, Prod.mk.injEq] at hsh
      exact hsh.1
    subst g
    have hargs : args.map registry.theory.normTerm =
        ((List.range (protocolSig.funArity f)).map
          (fun n => (dt[p]'hp).valuation ⟨n⟩)).map registry.theory.normTerm := by
      rw [hfarg, hfarg] at hterm
      injection hterm
    have hnormMem : registry.theory.normTerm a ∈
        ((List.range (protocolSig.funArity f)).map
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

/-! ## Checked refinements for signatures and wire formats -/

/-- The theory-aware source alternatives for any constructor the carrier is
argument-wise at. -/
def nonExpKUAlternatives (f : Fun) (args : List TermPattern)
    (_ctx : Refutation.Checker.Ctx protocolSig) :
    Option (List (FactSourceCase protocolSig)) :=
  some [
    { description := s!"{protocolSig.funName f} learned via KD"
      ingredientFacts := [.KD (.func f args)] },
    { description := s!"{protocolSig.funName f} constructed from its arguments"
      ingredientFacts := args.map GFactPattern.KU }]

/-- Package `ku_nonExp_sources` in the source-refinement interface consumed by
the checked search.  This is theory-aware: all ingredient queries are evaluated
and compared after the registry's normalization (DH commutation *and* the model's
destructor equations). -/
def nonExpKURefined (f : Fun) (hf : rtheory.isOpaque f = true) (args : List TermPattern) :
    RefinedSources registry (.KU (.func f args)) where
  alternatives := nonExpKUAlternatives f args
  sound := by
    intro dt htr _hfu ctx cases hcases querySlot hknowledge hreal
    simp only [nonExpKUAlternatives, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
    have hq : querySlot.val < Refutation.Checker.ctxSlotCeil ctx :=
      Refutation.Checker.slot_lt_ctxSlotCeil hknowledge
        (by simp [Refutation.Checker.Constraint.timeMetas])
    have hKU' : GFact.KU
        (registry.theory.normTerm (.func f (args.map (fun a => a.eval tv)))) ∈ state := by
      simpa [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, GTermPattern.eval_func] using hKU
    rcases ku_nonExp_sources f hf _ htr hpre hKU' with hKD | hargs
    · refine ⟨
        { description := s!"{protocolSig.funName f} learned via KD"
          ingredientFacts := [.KD (.func f args)] }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
      intro F hF
      simp only [List.mem_singleton] at hF
      subst F
      simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, GTermPattern.eval_func,
        registry.theory.normTerm_idempotent] using hKD
    · refine ⟨
        { description := s!"{protocolSig.funName f} constructed from its arguments"
          ingredientFacts := args.map GFactPattern.KU }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
      intro F hF
      rw [List.mem_map] at hF
      obtain ⟨a, ha, rfl⟩ := hF
      have haEval : a.eval tv ∈ args.map (fun q => q.eval tv) :=
        List.mem_map_of_mem ha
      simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, registry.theory.normTerm_idempotent] using
          hargs (a.eval tv) haEval

/-- A reusable source schema for an applied constructor. -/
def nonExpKUSources (f : Fun) (hf : rtheory.isOpaque f = true) (args : List TermPattern) :
    SourceRefinement registry where
  pattern := .KU (.func f args)
  sourcesFor := fun σ =>
    let args' := args.map (fun a => a.subst σ.toSubst)
    let query := GFactPattern.KU (.func f args')
    let result : Sources registry query :=
      { registry.rawSources query with
        refined := some (nonExpKURefined f hf args') }
    by
      simpa [query, args', GFactPattern.subst, GTermPattern.subst] using result

/-- Signature construction/deconstruction sources, uniformly for `sign(m,k)`. -/
def signatureKUSources : SourceRefinement registry :=
  nonExpKUSources .sign (by decide) [mv 0, mv 1]

/-- Transparent five-field wire-format sources.  In particular, construction
of the first-flight payload exposes knowledge of its DH-share field. -/
def formatKUSources : SourceRefinement registry :=
  nonExpKUSources .format (by decide) [mv 0, mv 1, mv 2, mv 3, mv 4]

/-- Source refinements currently required by the signed-DH proof search. -/
def dhSources : List (SourceRefinement registry) :=
  [signatureKUSources, formatKUSources]

example :
    (nonExpKUAlternatives .sign [mv 0, mv 1] []).map
        (fun cases => cases.map (fun c => c.ingredientFacts.length)) =
      some [1, 2] := by
  decide

example :
    (nonExpKUAlternatives .format [mv 0, mv 1, mv 2, mv 3, mv 4] []).map
        (fun cases => cases.map (fun c => c.ingredientFacts.length)) =
      some [1, 5] := by
  decide

end TamaleanDHExample.Sources
