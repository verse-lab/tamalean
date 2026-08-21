import TamaleanCore.Sources
import TamaleanMinimalExample.NonceSecrecy

/-!
# MinimalPSK nonce sources

The four refinements expose the protocol-independent attacker decomposition
used by the nonce-secrecy plan:

* an honestly consumed fresh atom can reach `KU(t)` only through `KD(t)`;
* `KD(t)` then comes either directly from `Out(t)`, or from decrypting the
  honest first ciphertext, which also requires `KU(k)`;
* `KU(firstCipher(s,k))` comes either through `KD(cipher)`, or by construction
  from the already-known `s` and `KU(k)`;
* `KD(firstCipher(s,k))` comes from `Out(firstCipher(s,k))`.

In particular, `Out(t)` remains an explicit source case.  The secrecy plan --
not the source lemma -- connects that fact to a possible `Reveal` action.
-/

namespace TamaleanMinimalExample.NonceSources

open TamaleanCore TamaleanCore.Refutation.Checker
  TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.NonceSecrecy

/-- The first protocol ciphertext, at pattern level. -/
def firstCipherP (t k : protocolSig.GTermPattern) : protocolSig.GTermPattern :=
  sencP (pairP (constP "1") t) k

/-! ## Context observations used by the refinements -/

/-- Find a freshness consumption whose step is known to be either the honest
nonce sender or PSK registration.  These are exactly the two fresh uses reached
by the hand-written MinimalPSK plan. -/
private def honestFreshSlot? (t : protocolSig.GTermPattern)
    (ctx : Ctx protocolSig) : Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if t' = t &&
            (ctx.contains (.ruleAt i1Send slot) ||
              ctx.contains (.ruleAt registerPsk slot)) then
          some slot
        else none
    | _ => none).head?

private theorem honestFreshSlot_mem
    {t : protocolSig.GTermPattern} {ctx : Ctx protocolSig} {slot : TimeMetaId}
    (h : honestFreshSlot? t ctx = some slot) :
    Constraint.frPremise t slot ∈ ctx ∧
      (Constraint.ruleAt i1Send slot ∈ ctx ∨
        Constraint.ruleAt registerPsk slot ∈ ctx) := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  cases c with
  | frPremise t' slot' =>
      simp only [honestFreshSlot?] at h
      simp only at heq
      split at heq
      next hcond =>
        simp only [Option.some.injEq] at heq
        subst slot'
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hcond
        obtain ⟨rfl, howner⟩ := hcond
        refine ⟨hc, ?_⟩
        rcases howner with hi1 | hregister
        · exact .inl (List.contains_iff_mem.mp hi1)
        · exact .inr (List.contains_iff_mem.mp hregister)
      next _ => simp at heq
  | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _ =>
      simp at heq

private theorem honestFreshUse_of_realized
    {dt : GDetailedTrace protocolSig} {ctx : Ctx protocolSig}
    {tv : protocolSig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {t : protocolSig.GTermPattern} {slot : TimeMetaId}
    (hslot : honestFreshSlot? t ctx = some slot) :
    HonestFreshUse dt (t.eval tv) := by
  obtain ⟨hfrMem, hi1Mem | hregisterMem⟩ := honestFreshSlot_mem hslot
  · obtain ⟨hp, hfr⟩ := henv _ hfrMem
    obtain ⟨hp', hi1⟩ := henv _ hi1Mem
    have hi1' : (dt[iv slot]'hp).lawfulRule = i1Send := by
      simpa using hi1
    exact i1Send_freshUse hp hi1' hfr
  · obtain ⟨hp, hfr⟩ := henv _ hfrMem
    obtain ⟨hp', hregister⟩ := henv _ hregisterMem
    have hregister' : (dt[iv slot]'hp).lawfulRule = registerPsk := by
      simpa using hregister
    exact registerPsk_freshUse hp hregister' hfr

private theorem realizeSingleton
    {dt : GDetailedTrace protocolSig} {ctx : Ctx protocolSig}
    {description : String}
    (tv : protocolSig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {querySlot : TimeMetaId} (hq : querySlot.val < ctxSlotCeil ctx)
    (F : GFactPattern protocolSig)
    (hreach : ReachableFactBefore registry dt (iv querySlot) (F.eval tv)) :
    CtxRealized registry dt
      (({ description := description, ingredientFacts := [F] } :
        FactSourceCase protocolSig).materialize querySlot ctx) := by
  apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
  intro G hG
  change G ∈ [F] at hG
  simp only [List.mem_singleton] at hG
  subst G
  exact hreach

/-- The consuming slot of a refined query is a genuine context slot. -/
private theorem querySlot_lt {F : GFactPattern protocolSig}
    {ctx : Ctx protocolSig} {querySlot : TimeMetaId}
    (hmem : Constraint.factInState F querySlot ∈ ctx) :
    querySlot.val < ctxSlotCeil ctx :=
  slot_lt_ctxSlotCeil hmem (by simp [Constraint.timeMetas])

/-! ## Structured first-ciphertext sources -/

def firstCipherKUAlternatives (s k : protocolSig.GTermPattern)
    (_ctx : Ctx protocolSig) : Option (List (FactSourceCase protocolSig)) :=
  let cipher := firstCipherP s k
  some [
    { description := "first ciphertext learned via KD"
      ingredientFacts := [.KD cipher] },
    { description := "first ciphertext constructed from known nonce and key"
      ingredientFacts := [.KU k] }]

def firstCipherKURefined (s k : protocolSig.GTermPattern) :
    RefinedSources registry (.KU (firstCipherP s k)) where
  alternatives := firstCipherKUAlternatives s k
  sound := by
    intro dt htr _hfu ctx cases hcases knowledgeSlot hknowledge hreal
    simp only [firstCipherKUAlternatives, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
    rcases firstCiphertext_KU_sources htr hpre hKU with hKD | hkey
    · refine ⟨
        { description := "first ciphertext learned via KD"
          ingredientFacts := [.KD (firstCipherP s k)] }, by simp, ?_⟩
      apply realizeSingleton tv iv henv (querySlot_lt hknowledge)
      simpa [firstCipherP, GFactPattern.eval, GTermPattern.eval,
        sencP, pairP, constP, sencT, pairT] using hKD
    · refine ⟨
        { description := "first ciphertext constructed from known nonce and key"
          ingredientFacts := [.KU k] }, by simp,
        realizeSingleton tv iv henv (querySlot_lt hknowledge) _ ?_⟩
      simpa [GFactPattern.eval] using hkey

def firstCipherKUSources : SourceRefinement registry where
  pattern := .KU (firstCipherP (mv 0) (mv 1))
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let query := GFactPattern.KU (firstCipherP s k)
    let raw := registry.rawSources query
    { raw with refined := some (firstCipherKURefined s k) }

def firstCipherKDAlternatives (s k : protocolSig.GTermPattern)
    (_ctx : Ctx protocolSig) : Option (List (FactSourceCase protocolSig)) :=
  some [
    { description := "first ciphertext received from the network"
      ingredientFacts := [.Out (firstCipherP s k)] }]

def firstCipherKDRefined (s k : protocolSig.GTermPattern) :
    RefinedSources registry (.KD (firstCipherP s k)) where
  alternatives := firstCipherKDAlternatives s k
  sound := by
    intro dt htr _hfu ctx cases hcases knowledgeSlot hknowledge hreal
    simp only [firstCipherKDAlternatives, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKD⟩ := henv _ hknowledge
    have hout := firstCiphertext_KD_source_Out htr hpre hKD
    refine ⟨
      { description := "first ciphertext received from the network"
        ingredientFacts := [.Out (firstCipherP s k)] }, by simp, ?_⟩
    apply realizeSingleton tv iv henv (querySlot_lt hknowledge)
    simpa [firstCipherP, GFactPattern.eval, GTermPattern.eval,
      sencP, pairP, constP, sencT, pairT] using hout

def firstCipherKDSources : SourceRefinement registry where
  pattern := .KD (firstCipherP (mv 0) (mv 1))
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let query := GFactPattern.KD (firstCipherP s k)
    let raw := registry.rawSources query
    { raw with refined := some (firstCipherKDRefined s k) }

/-! ## Structured second-ciphertext sources -/

/-- The second protocol ciphertext, at pattern level. -/
def secondCipherP (t k : protocolSig.GTermPattern) : protocolSig.GTermPattern :=
  sencP (pairP (constP "2") (hashP t)) k

def secondCipherKUAlternatives (s k : protocolSig.GTermPattern)
    (_ctx : Ctx protocolSig) : Option (List (FactSourceCase protocolSig)) :=
  some [
    { description := "second ciphertext learned via KD"
      ingredientFacts := [.KD (secondCipherP s k)] },
    { description := "second ciphertext constructed from known hash and key"
      ingredientFacts := [.KU k] }]

def secondCipherKURefined (s k : protocolSig.GTermPattern) :
    RefinedSources registry (.KU (secondCipherP s k)) where
  alternatives := secondCipherKUAlternatives s k
  sound := by
    intro dt htr _hfu ctx cases hcases knowledgeSlot hknowledge hreal
    simp only [secondCipherKUAlternatives, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
    rcases secondCiphertext_KU_sources htr hpre hKU with hKD | hkey
    · refine ⟨
        { description := "second ciphertext learned via KD"
          ingredientFacts := [.KD (secondCipherP s k)] }, by simp, ?_⟩
      apply realizeSingleton tv iv henv (querySlot_lt hknowledge)
      simpa [secondCipherP, GFactPattern.eval, GTermPattern.eval,
        sencP, pairP, hashP, constP, sencT, pairT, hashT] using hKD
    · refine ⟨
        { description := "second ciphertext constructed from known hash and key"
          ingredientFacts := [.KU k] }, by simp,
        realizeSingleton tv iv henv (querySlot_lt hknowledge) _ ?_⟩
      simpa [GFactPattern.eval] using hkey

def secondCipherKUSources : SourceRefinement registry where
  pattern := .KU (secondCipherP (mv 0) (mv 1))
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let query := GFactPattern.KU (secondCipherP s k)
    let raw := registry.rawSources query
    { raw with refined := some (secondCipherKURefined s k) }

def secondCipherKDAlternatives (s k : protocolSig.GTermPattern)
    (_ctx : Ctx protocolSig) : Option (List (FactSourceCase protocolSig)) :=
  some [
    { description := "second ciphertext received from the network"
      ingredientFacts := [.Out (secondCipherP s k)] }]

def secondCipherKDRefined (s k : protocolSig.GTermPattern) :
    RefinedSources registry (.KD (secondCipherP s k)) where
  alternatives := secondCipherKDAlternatives s k
  sound := by
    intro dt htr _hfu ctx cases hcases knowledgeSlot hknowledge hreal
    simp only [secondCipherKDAlternatives, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKD⟩ := henv _ hknowledge
    have hout := secondCiphertext_KD_source_Out htr hpre hKD
    refine ⟨
      { description := "second ciphertext received from the network"
        ingredientFacts := [.Out (secondCipherP s k)] }, by simp, ?_⟩
    apply realizeSingleton tv iv henv (querySlot_lt hknowledge)
    simpa [secondCipherP, GFactPattern.eval, GTermPattern.eval,
      sencP, pairP, hashP, constP, sencT, pairT, hashT] using hout

def secondCipherKDSources : SourceRefinement registry where
  pattern := .KD (secondCipherP (mv 0) (mv 1))
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let query := GFactPattern.KD (secondCipherP s k)
    let raw := registry.rawSources query
    { raw with refined := some (secondCipherKDRefined s k) }

/-! ## Honestly consumed fresh atoms -/

def honestFreshKUAlternatives (t : protocolSig.GTermPattern)
    (ctx : Ctx protocolSig) : Option (List (FactSourceCase protocolSig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ => some [
      { description := "honest fresh value learned via KD"
        ingredientFacts := [.KD t] }]

def honestFreshKURefined (t : protocolSig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAlternatives t
  sound := by
    intro dt htr hfu ctx cases hcases knowledgeSlot hknowledge hreal
    simp only [honestFreshKUAlternatives] at hcases
    cases hslot : honestFreshSlot? t ctx with
    | none => rw [hslot] at hcases; simp at hcases
    | some freshSlot =>
        rw [hslot] at hcases
        simp only [Option.some.injEq] at hcases
        subst cases
        obtain ⟨tv, iv, henv⟩ := hreal
        obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
        have huse := honestFreshUse_of_realized henv hslot
        have hKD := honestFreshUse_KU_source_KD htr hfu hpre huse hKU
        refine ⟨
          { description := "honest fresh value learned via KD"
            ingredientFacts := [.KD t] }, by simp, ?_⟩
        apply realizeSingleton tv iv henv (querySlot_lt hknowledge)
        simpa [GFactPattern.eval] using hKD

def honestFreshKUSources : SourceRefinement registry where
  pattern := .KU (mv 0)
  sourcesFor := fun σ =>
    let t := (mv 0).subst σ.toSubst
    let raw := registry.rawSources (.KU t)
    { raw with refined := some (honestFreshKURefined t) }

/-- The context pattern for the honest sender's psk: when the freshness slot is
a known `i1Send` step whose `setupI` premise is in the context (`premiseAt`
pins the firing's parameters), the extraction key is that premise's fourth
argument rather than a fresh metavariable. -/
private def pinnedKeyAt? (slot : TimeMetaId) (ctx : Ctx protocolSig) :
    Option protocolSig.GTermPattern :=
  if ctx.contains (.ruleAt i1Send slot) then
    (ctx.filterMap fun c => match c with
      | .premiseAt (.ProtoFact Fact.Setup_I args) slot' =>
          if slot' = slot then args[3]? else none
      | _ => none).head?
  else none

private theorem pinnedKeyAt?_mem {slot : TimeMetaId} {ctx : Ctx protocolSig}
    {k : protocolSig.GTermPattern} (h : pinnedKeyAt? slot ctx = some k) :
    Constraint.ruleAt i1Send slot ∈ ctx ∧
      ∃ args, Constraint.premiseAt (.ProtoFact Fact.Setup_I args) slot ∈ ctx ∧
        args[3]? = some k := by
  simp only [pinnedKeyAt?] at h
  by_cases hcont : ctx.contains (.ruleAt i1Send slot) = true
  · rw [if_pos hcont] at h
    refine ⟨List.contains_iff_mem.mp hcont, ?_⟩
    have hmem := List.mem_of_mem_head? h
    rw [List.mem_filterMap] at hmem
    obtain ⟨c0, hc0mem, hc0eq⟩ := hmem
    cases c0 with
    | formula _ | frPremise _ _ | factInState _ _ | termCondition _ | ruleAt _ _ =>
        simp at hc0eq
    | premiseAt F slot' =>
        cases F with
        | In _ | Out _ | Fr _ | KD _ | KU _ => simp at hc0eq
        | ProtoFact sym args =>
            cases sym with
            | Psk | Setup_R | St_I_1 | St_R_1 | St_I_2 | St_R_2 => simp at hc0eq
            | Setup_I =>
                have hc0eq' : (if slot' = slot then args[3]? else none) = some k :=
                  hc0eq
                by_cases hs : slot' = slot
                · rw [if_pos hs] at hc0eq'
                  subst hs
                  exact ⟨args, hc0mem, hc0eq'⟩
                · rw [if_neg hs] at hc0eq'
                  exact absurd hc0eq' (by simp)
  · rw [if_neg hcont] at h
    exact absurd h (by simp)

/-- A registered psk is only ever an encryption key, so — mirroring Tamarin's
single `Reveal_psk` source for `!KU(~psk)` — its destruction knowledge has one
deconstruction-complete source (a network output).  When the fresh-use is at
`registerPsk` we therefore drop the (spurious, looping) cipher-extraction
alternative; only the `i1Send` (nonce) case keeps it. -/
def honestFreshKDAlternatives (t : protocolSig.GTermPattern)
    (ctx : Ctx protocolSig) : Option (List (FactSourceCase protocolSig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some slot =>
      if ctx.contains (.ruleAt registerPsk slot) then
        some [
          { description := "registered psk revealed to the network"
            ingredientFacts := [.Out t] }]
      else
        let key : protocolSig.GTermPattern :=
          match pinnedKeyAt? slot ctx with
          | some k => k
          | none => .metaVar ⟨ctxTermCeil ctx⟩
        some [
          { description := "honest fresh value received directly from the network"
            ingredientFacts := [.Out t] },
          { description := "honest fresh value extracted from a first ciphertext"
            ingredientFacts := [.Out (firstCipherP t key), .KU key] }]

def honestFreshKDRefined (t : protocolSig.GTermPattern) :
    RefinedSources registry (.KD t) where
  alternatives := honestFreshKDAlternatives t
  sound := by
    intro dt htr hfu ctx cases hcases knowledgeSlot hknowledge hreal
    simp only [honestFreshKDAlternatives] at hcases
    cases hslot : honestFreshSlot? t ctx with
    | none => rw [hslot] at hcases; simp at hcases
    | some freshSlot =>
        simp only [hslot] at hcases
        obtain ⟨tv, iv, henv⟩ := hreal
        obtain ⟨state, hpre, hKD⟩ := henv _ hknowledge
        obtain ⟨hfrMem, _⟩ := honestFreshSlot_mem hslot
        obtain ⟨_hqfrLen, hqfr⟩ := henv _ hfrMem
        by_cases hreg : ctx.contains (.ruleAt registerPsk freshSlot) = true
        · -- registered psk: one deconstruction-complete source, no cipher case
          rw [if_pos hreg] at hcases
          simp only [Option.some.injEq] at hcases
          subst cases
          obtain ⟨hq, hqrule⟩ := henv _ (List.contains_iff_mem.mp hreg)
          have hqrule' : (dt[iv freshSlot]'hq).lawfulRule = registerPsk := by
            simpa using hqrule
          have hqfr' : GFact.Fr (t.eval tv) ∈
              filterLinear (dt[iv freshSlot]'hq).premise := hqfr
          have hout := fresh_KD_sources_registeredPsk htr hfu hpre hq hqrule' hqfr' hKD
          refine ⟨{ description := "registered psk revealed to the network"
                    ingredientFacts := [.Out t] }, by simp, ?_⟩
          apply realizeSingleton tv iv henv (querySlot_lt hknowledge)
          simpa [GFactPattern.eval] using hout
        rw [if_neg hreg] at hcases
        have huse := honestFreshUse_of_realized henv hslot
        cases hpin : pinnedKeyAt? freshSlot ctx with
        | some pk =>
            simp only [hpin, Option.some.injEq] at hcases
            subst cases
            -- decode the pin: a known `i1Send` slot with its `setupI` premise
            obtain ⟨hi1mem, args, hpremMem, hargs3⟩ := pinnedKeyAt?_mem hpin
            obtain ⟨hq, hqrule⟩ := henv _ hi1mem
            obtain ⟨hfrMem, _⟩ := honestFreshSlot_mem hslot
            obtain ⟨hq', hqfr⟩ := henv _ hfrMem
            obtain ⟨hq'', hpremHolds⟩ := henv _ hpremMem
            have hargsT3 : (args.map (GTermPattern.eval · tv))[3]? =
                some (pk.eval tv) := by
              rw [List.getElem?_map, hargs3]
              rfl
            have hqkey : (dt[iv freshSlot]'hq).valuation ⟨3⟩ = pk.eval tv :=
              i1Send_psk_of_setupI_premise hq hqrule
                (by simpa [GFactPattern.eval] using hpremHolds) hargsT3
            rcases fresh_KD_sources_firstCipher_pinned htr hfu hpre hq hqrule
                hqfr hqkey hKD with hout | ⟨houtC, hkuK⟩
            · refine ⟨
                { description := "honest fresh value received directly from the network"
                  ingredientFacts := [.Out t] }, by simp, ?_⟩
              apply realizeSingleton tv iv henv (querySlot_lt hknowledge)
              simpa [GFactPattern.eval] using hout
            · refine ⟨
                { description := "honest fresh value extracted from a first ciphertext"
                  ingredientFacts := [.Out (firstCipherP t pk), .KU pk] },
                by simp, ?_⟩
              apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
                (querySlot_lt hknowledge)
              intro G hG
              change G ∈ [GFactPattern.Out (firstCipherP t pk),
                GFactPattern.KU pk] at hG
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
              rcases hG with rfl | rfl
              · simpa [GFactPattern.eval, GTermPattern.eval, firstCipherP, sencP,
                  pairP, constP, sencT, pairT]
                  using houtC
              · simpa [GFactPattern.eval] using hkuK
        | none =>
        simp only [hpin, Option.some.injEq] at hcases
        subst cases
        rcases fresh_KD_sources_firstCipher htr hpre
            (HonestFreshUse.isFresh (by decide) htr huse) hKD with hout | ⟨key, hout, hkey⟩
        · refine ⟨
            { description := "honest fresh value received directly from the network"
              ingredientFacts := [.Out t] }, by simp, ?_⟩
          apply realizeSingleton tv iv henv (querySlot_lt hknowledge)
          simpa [GFactPattern.eval] using hout
        · let keyId : TermMetaId := ⟨ctxTermCeil ctx⟩
          let keyPat : protocolSig.GTermPattern := .metaVar keyId
          let outPat : GFactPattern protocolSig := .Out (firstCipherP t keyPat)
          let kuPat : GFactPattern protocolSig := .KU keyPat
          let tv' : protocolSig.TermValuation := tv.set keyId key
          have hagree : ∀ c ∈ ctx, ∀ id ∈ c.termMetas,
              tv' id = tv id := by
            intro c hc id hid
            simp only [tv', TermValuation.set]
            rw [if_neg]
            intro heq
            have hlt := le_ctxTermCeil_of_mem hc hid
            have hidEq : id.val = ctxTermCeil ctx :=
              congrArg TermMetaId.val heq
            omega
          have htEval : t.eval tv' = t.eval tv := by
            apply GTermPattern.eval_congr
            intro id hid
            exact hagree _ hknowledge id (by
              simpa [Constraint.termMetas, GFactPattern.metas] using hid)
          have hout' : ReachableFactBefore registry dt (iv knowledgeSlot)
              (outPat.eval tv') := by
            simpa [outPat, firstCipherP, keyPat, keyId, tv',
              GFactPattern.eval, GTermPattern.eval, TermValuation.set,
              sencP, pairP, constP, sencT, pairT, htEval] using hout
          have hkey' : ReachableFactBefore registry dt (iv knowledgeSlot)
              (kuPat.eval tv') := by
            simpa [kuPat, keyPat, keyId, tv', GFactPattern.eval,
              GTermPattern.eval, TermValuation.set] using hkey
          refine ⟨
            { description := "honest fresh value extracted from a first ciphertext"
              ingredientFacts := [outPat, kuPat] },
            by simp [outPat, kuPat, keyPat, keyId], ?_⟩
          apply FactSourceCase.realized_of_reachable _ tv iv henv
            (querySlot_lt hknowledge) tv' hagree
          intro F hF
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with rfl | rfl
          · exact hout'
          · exact hkey'

def honestFreshKDSources : SourceRefinement registry where
  pattern := .KD (mv 0)
  sourcesFor := fun σ =>
    let t := (mv 0).subst σ.toSubst
    let raw := registry.rawSources (.KD t)
    { raw with refined := some (honestFreshKDRefined t) }

/-! ## Source-shape checks -/

example :
    (firstCipherKUAlternatives (mv 0) (mv 1) []).map
        (fun cases => cases.map (·.description)) =
      some ["first ciphertext learned via KD",
        "first ciphertext constructed from known nonce and key"] := by
  native_decide

example :
    (secondCipherKUAlternatives (mv 0) (mv 1) []).map
        (fun cases => cases.map (·.description)) =
      some ["second ciphertext learned via KD",
        "second ciphertext constructed from known hash and key"] := by
  native_decide

example :
    (firstCipherKUAlternatives (mv 0) (mv 1)
      [.factInState (.KU (mv 0)) ⟨0⟩]).map
        (fun cases => cases.map (·.description)) =
      some ["first ciphertext learned via KD",
        "first ciphertext constructed from known nonce and key"] := by
  native_decide

example :
    (honestFreshKDAlternatives (mv 0)
      [.frPremise (mv 0) ⟨0⟩, .ruleAt i1Send ⟨0⟩]).map
        (fun cases => cases.map (·.description)) =
      some ["honest fresh value received directly from the network",
        "honest fresh value extracted from a first ciphertext"] := by
  native_decide

/-- **The** source refinements of the MinimalPSK example, shared by every
theorem (secrecy and agreement alike).  Structured ciphertext schemas precede
the broad honest-fresh fallbacks; the first/second-ciphertext schemas never
match each other's queries (tag mismatch) nor bare-meta queries, so each
query resolves to the same refinement regardless of which theorem poses it. -/
def minimalPSKSources : List (SourceRefinement registry) :=
  [firstCipherKUSources, firstCipherKDSources,
    secondCipherKUSources, secondCipherKDSources,
    honestFreshKUSources, honestFreshKDSources]

end TamaleanMinimalExample.NonceSources
