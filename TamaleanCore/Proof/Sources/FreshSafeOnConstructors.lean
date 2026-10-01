import TamaleanCore.Theory.RTheoryFresh
import TamaleanCore.Normalized.ConstructorLaws
import TamaleanCore.Proof.Sources.AtomicSources

/-! # The freshness law a destructor carrier *does* satisfy

`GTheory.FreshSafe` ("a function application never normalizes to a fresh atom") is
genuinely false once a model's `equations:` are folded into the carrier:
`normTerm (sdec (senc ~n k) k) = ~n`.  So `GTheory.ofRTheory` sets `freshSafe := false`
and every consumer written as `GTheory.freshSafe_of_flag _ rfl` stops elaborating.

The law survives **at every constructor head**, which is all the attacker's construction
rules ever use: `AttackerRules.kuApplyRules` is generated only for symbols with
`Sig.isDestructor f = false` (`Attacker.lean:197-198`), and a step's own `valid` certificate
re-derives that from its `constructorOnly` conjunct.  So the whole `FreshSafe` hypothesis
of the `KU` source analysis can be replaced by the weaker

    ∀ f, Sig.isDestructor f = false → ∀ args, ¬ (normTerm (.func f args)).IsFresh

with *no* side condition at the call site, and no reachability argument: the
destructor-freeness that `DestructorFree.lean` supplies is not even needed, because the
head alone decides the branch.

Two carriers discharge it:

* a `ConstructorStructural` carrier (`GTheory.ofRTheoryCS`, MinimalPSK) — normalization is
  argument-wise at a constructor head, so the normal form is still headed by that symbol;
* `GTheory.ofRTheory (R.withDestructors D)` over a base whose `top` is never fresh (pure
  AC / the tower fragment, i.e. the signed-DH model) — at a head carrying no destructor
  rule `destrTop` *is* the base's `top`.

Nothing here helps a base with a collapsing constructor law (`exp(x, one) = x`,
`x ⊕ 0 = x`): there `KU(~n)` really can be concluded by a construction step, and the
one-disjunct source lemma is false, not merely unproved.  Use
`AtomicSources.honestFresh_KU_source_KD_or_super` for those. -/

namespace TamaleanCore

open TamaleanCore.Normalization

/-! ## §1 The predicate and its two providers -/

/-- **The strong freshness law, restricted to constructor heads.**  Weaker than
`GTheory.FreshSafe`, and strong enough for every `kuApply` rule-out. -/
def GTheory.FreshSafeOnConstructors {Sig : GProtocolSignature} (T : GTheory Sig) : Prop :=
  ∀ f : Sig.FunSym, Sig.isDestructor f = false →
    ∀ args : List Sig.GTerm, ¬ (T.normTerm (.func f args)).IsFresh

namespace GTheory

variable {Sig : GProtocolSignature}

/-- The unconditional law implies the conditional one. -/
theorem FreshSafe.freshSafeOnConstructors {T : GTheory Sig} (h : T.FreshSafe) :
    T.FreshSafeOnConstructors := fun f _ args => h f args

/-- **The conditional law from `ConstructorStructural`.**  At a non-destructor head the
normal form is that same head applied to the normalized arguments, which is not an atom. -/
theorem ConstructorStructural.freshSafeOnConstructors {T : GTheory Sig}
    (h : T.ConstructorStructural) : T.FreshSafeOnConstructors := by
  intro f hf args
  rw [h.argwise f hf args]
  simp [GTerm.IsFresh]

/-- The same law in the `constructorOnly` spelling of the task: a destructor-free
application never normalizes to a fresh atom.  (The arguments play no part — only the
head does — so this is strictly weaker than
`ConstructorStructural.freshSafeOnConstructors`.) -/
theorem ConstructorStructural.normFunc_not_fresh_of_constructorOnly {T : GTheory Sig}
    (h : T.ConstructorStructural) (f : Sig.FunSym) (args : List Sig.GTerm)
    (hco : (GTerm.func f args).constructorOnly = true) :
    ¬ (T.normTerm (.func f args)).IsFresh := by
  rw [GTerm.constructorOnly_func, Bool.and_eq_true] at hco
  exact h.freshSafeOnConstructors f (by simpa using hco.1) args

/-- …and its `GTerm.DestructorFree` spelling. -/
theorem ConstructorStructural.normFunc_not_fresh_of_destructorFree {T : GTheory Sig}
    (h : T.ConstructorStructural) {f : Sig.FunSym} {args : List Sig.GTerm}
    (hdf : (GTerm.func f args : Sig.GTerm).DestructorFree) :
    ¬ (T.normTerm (.func f args)).IsFresh :=
  h.normFunc_not_fresh_of_constructorOnly f args hdf

/-- **The conditional law for a rewrite carrier**, read off the normalizing constructor:
`norm top` applies `top` at the head, so it is enough that `top` is never fresh there. -/
theorem ofRTheory_freshSafeOnConstructors (R : RTheory Sig.toGTermSignature)
    (h : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      ∀ args : List Sig.GTerm, ¬ (R.top f args).IsFresh) :
    (GTheory.ofRTheory R).FreshSafeOnConstructors := by
  intro f hf args
  show ¬ ((norm R.top) (.func f args)).IsFresh
  rw [norm_func]
  exact h f hf _

end GTheory

/-! ## §2 The destructor-layer carrier

At a head carrying no destructor rule, `destrTop R D` *is* `R.top`
(`destrTop_of_none`), so the base theory's freshness law transfers verbatim. -/

namespace GTheory

variable {Sig : GProtocolSignature}

/-- **The migration target.**  Folding a model's destructor equations into a base theory
keeps the constructor-head freshness law, provided the base has it and no *constructor*
carries a destructor rule — one `decide` per model. -/
theorem withDestructors_freshSafeOnConstructors
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hbase : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      ∀ args : List Sig.GTerm, ¬ (R.top f args).IsFresh)
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).FreshSafeOnConstructors :=
  GTheory.ofRTheory_freshSafeOnConstructors _ fun f hf args => by
    show ¬ (destrTop R D f args).IsFresh
    rw [destrTop_of_none R D (hnone f hf)]
    exact hbase f hf args

/-- **The instance the signed-DH model is**: an AC base (pure AC or the tower fragment)
with the model's own destructor equations layered on top.  `AC.acTop_not_fresh` gives the
base law at *every* head, so only the `decide`-able `hnone` is left. -/
theorem withDestructors_ofAC_freshSafeOnConstructors
    (A : AC.ACSpec Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : (RTheory.ofAC A).Composable) (hd : D.DisjointFrom (RTheory.ofAC A))
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    (GTheory.ofRTheory
      (RTheory.withDestructors (RTheory.ofAC A) D hc hd)).FreshSafeOnConstructors :=
  withDestructors_freshSafeOnConstructors _ _ _ _
    (fun f _ args => AC.acTop_not_fresh A f args) hnone

end GTheory

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

/-- The registry-level phrasing for a model whose carrier is "an AC builtin plus the
model's own `equations:`".  `hT` is `rfl` for a frontend-generated model. -/
theorem freshSafeOnConstructors_of_ofAC_destructors {registry : GRuleRegistry Sig}
    {A : AC.ACSpec Sig.toGTermSignature} {D : DestructorRules Sig.toGTermSignature}
    {hc : (RTheory.ofAC A).Composable} {hd : D.DisjointFrom (RTheory.ofAC A)}
    (hT : registry.theory
      = GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC A) D hc hd))
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    registry.theory.FreshSafeOnConstructors :=
  hT ▸ GTheory.withDestructors_ofAC_freshSafeOnConstructors A D hc hd hnone

/-- `FreshSafeOnConstructors` of the registry theory transfers to every step of a valid
trace — the twin of `GRuleRegistry.step_freshSafe`. -/
theorem step_freshSafeOnConstructors {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} (hi : i < dt.length) (h : registry.theory.FreshSafeOnConstructors) :
    (dt[i]'hi).theory.FreshSafeOnConstructors := by
  rw [registry.step_theory htr hi]; exact h

end GRuleRegistry

end TamaleanCore

/-! ## §3 The `kuApply` rule-out without `FreshSafe`

`AttackerRules.kuApply_not_producer` asks for `FreshSafe` because it has to exclude a
fresh conclusion of `KU (normTerm (f x₁ … xₙ))`.  But the step carries its own
`GLawfulProtocolRule.valid` certificate, whose `constructorOnly` conjunct says precisely
that `f` is **not** a destructor — so `FreshSafeOnConstructors` suffices, with no extra
hypothesis at the call site. -/

namespace TamaleanCore.AttackerRules

open TamaleanCore

variable {Sig : GProtocolSignature}

/-- The `constructorOnly` conjunct of a `kuApply` rule's validity *is* "the head is a
constructor". -/
theorem kuApplyRule_not_destructor {f : Sig.FunSym}
    (h : (AttackerRules.kuApplyRule Sig f).constructorOnly = true) :
    Sig.isDestructor f = false := by
  simp only [GProtocolRule.constructorOnly, AttackerRules.kuApplyRule, List.all_map,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Function.comp_def,
    GFactPattern.constructorOnly_KU, GTermPattern.constructorOnly_func,
    GTermPattern.constructorOnly_metaVar, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  simpa using h

/-- **Every `kuApply` step in a lawful registry applies a constructor.**  No hypothesis
beyond the step's own validity certificate: `kuApplyRules` is generated only for symbols
the signature does not declare a destructor, and `valid` re-derives that. -/
theorem kuApply_head_not_destructor {f : Sig.FunSym} {step : GStep Sig}
    (hku : step.lawfulRule.rule = AttackerRules.kuApplyRule Sig f) :
    Sig.isDestructor f = false :=
  kuApplyRule_not_destructor
    (hku ▸ GProtocolRule.constructorOnly_of_valid step.lawfulRule.valid)

/-- **`kuApply` rule-out under the conditional freshness law.**  Same statement as
`AttackerRules.kuApply_not_producer`, with `FreshSafe` weakened to
`FreshSafeOnConstructors`. -/
theorem kuApply_not_producer_of_constructors {f : Sig.FunSym} {dt : GDetailedTrace Sig}
    {p : Nat} (hp : p < dt.length)
    (hku : (dt[p]'hp).lawfulRule.rule = AttackerRules.kuApplyRule Sig f)
    (hfs : (dt[p]'hp).theory.FreshSafeOnConstructors)
    {s : Sig.GTerm} (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) (hfresh : s.IsFresh) :
    False := by
  have hf := kuApply_head_not_destructor hku
  rw [GStep.conclusion, hku] at hconcl
  simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
    GFact.mapTerms, GFactPattern.eval, GTermPattern.eval_func] at hconcl
  have hs := GFact.KU.injEq .. ▸ hconcl
  rw [hs] at hfresh
  exact hfs f hf _ hfresh

end TamaleanCore.AttackerRules

/-! ## §4 The atomic `KU` source analysis without `FreshSafe`

Verbatim copies of `AtomicSources.honestFresh_KU_source_KD`,
`AtomicSources.honestFreshKURefined`, `AtomicSources.honestFreshKUSources`,
`AtomicSources.honestFreshKUAliasedRefined` and
`AtomicSources.honestFreshKUAliasedSources`, with the single hypothesis
`registry.theory.FreshSafe` weakened to `registry.theory.FreshSafeOnConstructors`.  It is
the *only* place the strong law was used: `pub` is excluded by its `isConst` side
condition and `gen_fresh` by freshness uniqueness, neither of which mentions the theory.

The default value of the new hypothesis covers a `constructorStructural` carrier
(`GTheory.ofRTheoryCS`, i.e. every frontend model with no equational builtin), so those
models need no argument at all; a model over an AC builtin passes
`GRuleRegistry.freshSafeOnConstructors_of_ofAC_destructors rfl (by decide)`. -/

namespace TamaleanCore.AtomicSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-- **The atomic `KU` source, under the constructor-head freshness law.**  For an honestly
consumed fresh atom the only immediate source of construction knowledge is the `KD → KU`
coercion. -/
theorem honestFresh_KU_source_KD_of_constructors {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    ReachableFactBefore registry dt i (GFact.KD t) := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  have hKUNorm : registry.theory.normFact (GFact.KU t) = GFact.KU t := by
    rcases hKU with hlinear | hpersistent
    · exact hstateNorm.1 _ hlinear
    · exact hstateNorm.2 _ hpersistent
  have htNorm : registry.theory.normTerm t = t := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms] using hKUNorm
  have hfresh : t.IsFresh := HonestFreshUse.isFresh hstd.1 htr huse
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  rcases ku_producer_classification hstd hrule hconcl with
      hcoerce | hpub | hgenFresh | ⟨f, hku⟩
  · -- coerce: the `KD` fact was a premise, hence available in the reachable pre-state
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : (dt[p]'hp).theory.normTerm
        ((dt[p]'hp).valuation ⟨0⟩) = t := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : t = (dt[p]'hp).theory.normTerm
          ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD t ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]; simp [AttackerRules.coerce]
      · simp [GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms,
          AttackerRules.x, AttackerRules.x_id, ht]
    exact ⟨p, hpi, state0, hpre0, by
      simpa [registry.theory.normFact_eq, GFact.mapTerms, htNorm] using
        htrans.premise_avail _ hKDPrem⟩
  · exact (AttackerRules.pub_not_producer hp hpub hconcl hside hfresh).elim
  · obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
    exact (AttackerRules.genFresh_not_producer hwf htr hfu hp hq hgenFresh hconcl
      hqcons hqnotGenFresh).elim
  · exact (AttackerRules.kuApply_not_producer_of_constructors hp hku
      (registry.step_freshSafeOnConstructors htr hp hfs) hconcl hfresh).elim

/-- The derived refinement for an atomic `KU` query, under the conditional law. -/
def honestFreshKURefined_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys) (_hwf : registry.frFromFresh)
    (_hfs : registry.theory.FreshSafeOnConstructors) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAlternatives t

/-- The certificate of `honestFreshKURefined_of_constructors`. -/
theorem honestFreshKURefined_of_constructors_sound (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafeOnConstructors) (t : Sig.GTermPattern) :
    (honestFreshKURefined_of_constructors registry hstd hwf hfs t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [honestFreshKUAlternatives] at hcases
  cases hslot : honestFreshSlot? t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, henv⟩ := hreal
      obtain ⟨state, hpre, hKU⟩ := henv _ hknow
      have huse := honestFreshUse_of_slot henv hslot
      have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKU
      have hKD := honestFresh_KU_source_KD_of_constructors hstd hwf htr hfu hpre huse
        hKU' hfs
      refine ⟨{ description := "honest fresh value learned via KD",
                ingredientFacts := [.KD t] }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
        (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
      intro G hG
      simp only [List.mem_singleton] at hG
      subst G
      simpa [GFactPattern.evalT, registry.theory.normFact_eq,
        GFactPattern.eval, GFact.mapTerms] using hKD

/-- **The plug-in refinement**, under the conditional law. -/
def honestFreshKUSources_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefined_of_constructors registry hstd hwf hfs t) }

/-- The certificate of `honestFreshKUSources_of_constructors`. -/
theorem honestFreshKUSources_of_constructors_sound (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    (honestFreshKUSources_of_constructors registry hstd hwf hfs).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKURefined_of_constructors_sound registry hstd hwf hfs _)

/-- The alias-aware refinement for an atomic `KU` query, under the conditional law. -/
def honestFreshKUAliasedRefined_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys) (_hwf : registry.frFromFresh)
    (_hfs : registry.theory.FreshSafeOnConstructors) (inj : Sig.FunSym → Bool)
    (_hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAliasedAlternatives inj t

/-- The certificate of `honestFreshKUAliasedRefined_of_constructors`. -/
theorem honestFreshKUAliasedRefined_of_constructors_sound (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafeOnConstructors) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    (honestFreshKUAliasedRefined_of_constructors registry hstd hwf hfs inj hinj t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [honestFreshKUAliasedAlternatives] at hcases
  cases hslot : honestFreshSlotAliased? inj t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, henv⟩ := hreal
      obtain ⟨state, hpre, hKU⟩ := henv _ hknow
      have huse := honestFreshUseAliased_of_slot hinj henv hslot
      have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKU
      have hKD := honestFresh_KU_source_KD_of_constructors hstd hwf htr hfu hpre huse
        hKU' hfs
      refine ⟨{ description := "honest fresh value learned via KD",
                ingredientFacts := [.KD t] }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
        (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
      intro G hG
      simp only [List.mem_singleton] at hG
      subst G
      simpa [GFactPattern.evalT, registry.theory.normFact_eq,
        GFactPattern.eval, GFact.mapTerms] using hKD

/-- **The alias-aware plug-in refinement**, under the conditional law. -/
def honestFreshKUAliasedSources_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with
      refined :=
        some (honestFreshKUAliasedRefined_of_constructors registry hstd hwf hfs inj hinj t) }

/-- The certificate of `honestFreshKUAliasedSources_of_constructors`. -/
theorem honestFreshKUAliasedSources_of_constructors_sound (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    (honestFreshKUAliasedSources_of_constructors registry hstd hwf inj hinj hfs).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKUAliasedRefined_of_constructors_sound registry hstd hwf hfs inj hinj _)

end TamaleanCore.AtomicSources
