import TamaleanCore.DerivedSources
import TamaleanCore.Anchoring
import TamaleanCore.AtomicSources

/-!
# Key-tracking extraction

`DerivedSources.Extractable` records *what* the attacker can deconstruct out of an output, but
deliberately drops the `KU` premises of each destruction step — sound for self-anchoring
(over-stating exposure errs safely), but it discards exactly what an atomic `KD` source needs:
*"you can get the nonce out of the first ciphertext, **if you know the key**"*.

This file is the keyed refinement.  `ExtractStepKeys` carries the destruction rule's
construction obligations (Tamarin's `d_0_sdec: [!KD(senc(x₁,x₂)), !KU(x₂)] → [!KD(x₁)]`
carries `!KU(x₂)` the same way); `ExtractableKeys` accumulates them along the chain; and the
strengthened anchoring lemma `kd_keyed_of_out` shows every reachable `KD(c)` is keyed-extractable
from an earlier output **with every accumulated key `KU`-reachable** — the whole message-
deduction provenance of a `KD` fact, in one statement.

`out_producer_protocol` closes the classification triangle: `KU` producers and `KD` producers
were classified in `DerivedSources`; here `Out` producers are shown to be protocol rules only
(no attacker rule concludes `Out`), so the anchor itself can be matched back against the
registry's `Out` conclusion patterns.
-/

namespace TamaleanCore.DerivedSources

open TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## The keyed relations -/

/-- **One attacker deconstruction step, with its key obligations.**  Exactly `ExtractStep`,
plus `keys`: the instances of the destruction rule's `KU` premises (the arguments its rhs does
*not* occur in). -/
def ExtractStepKeys (registry : GRuleRegistry Sig) (parent child : Sig.GTerm)
    (keys : List Sig.GTerm) : Prop :=
  ∃ (ρ : GRewriteRule Sig.toGTermSignature) (carrier : Sig.GTermPattern)
    (tv : Sig.TermValuation),
    (∃ lr ∈ registry.rules, lr.rule = AttackerRules.kdApplyRule Sig ρ) ∧
    ρ.args.filter (ρ.rhs.occursIn ·) = [carrier] ∧
    parent = carrier.eval tv ∧ child = ρ.rhs.eval tv ∧
    keys = (ρ.args.filter (fun a => !ρ.rhs.occursIn a)).map (·.eval tv)

/-- Forgetting the keys recovers the plain step. -/
theorem ExtractStepKeys.toExtractStep {registry : GRuleRegistry Sig}
    {parent child : Sig.GTerm} {keys : List Sig.GTerm}
    (h : ExtractStepKeys registry parent child keys) : ExtractStep registry parent child := by
  obtain ⟨ρ, carrier, tv, hreg, hfilter, hp, hc, _⟩ := h
  exact ⟨ρ, carrier, tv, hreg, hfilter, hp, hc⟩

/-- **The keyed deconstruction chain**: `ExtractableKeys registry o c keys` — the attacker
reaches `c` from `o`, provided he can construct every term in `keys`. -/
inductive ExtractableKeys (registry : GRuleRegistry Sig) :
    Sig.GTerm → Sig.GTerm → List Sig.GTerm → Prop
  | refl (t : Sig.GTerm) : ExtractableKeys registry t t []
  | step {o mid child : Sig.GTerm} {ks ks' : List Sig.GTerm}
      (rest : ExtractableKeys registry o mid ks)
      (h : ExtractStepKeys registry mid child ks') :
      ExtractableKeys registry o child (ks ++ ks')

/-- Forgetting the keys recovers the plain chain. -/
theorem ExtractableKeys.toExtractable {registry : GRuleRegistry Sig}
    {o c : Sig.GTerm} {keys : List Sig.GTerm}
    (h : ExtractableKeys registry o c keys) : Extractable registry o c := by
  induction h with
  | refl => exact .refl _
  | step _ hstep ih => exact ih.step hstep.toExtractStep

/-- **Peel the keyed chain from the front**: either nothing was extracted (no keys), or a first
step leaves `o` and the rest continues, the keys splitting accordingly. -/
theorem ExtractableKeys.head_cases {registry : GRuleRegistry Sig} {o c : Sig.GTerm}
    {keys : List Sig.GTerm} (h : ExtractableKeys registry o c keys) :
    (c = o ∧ keys = []) ∨
    ∃ mid ks₁ ks₂, ExtractStepKeys registry o mid ks₁ ∧
      ExtractableKeys registry mid c ks₂ ∧ keys = ks₁ ++ ks₂ := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step _ hstep ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨m, k₁, k₂, hom, hchain, rfl⟩
      · exact Or.inr ⟨_, _, [], hstep, .refl _, by simp⟩
      · exact Or.inr ⟨m, k₁, k₂ ++ _, hom, hchain.step hstep, by simp⟩

/-! ## The keyed anchoring lemma -/

/-- **Keyed anchoring, at the law level.**  In a standard registry, whenever `KD(c)` is
reachable there is an output `Out(o)` reachable strictly before it, a keyed chain `o ⇝ c`, and
**every accumulated key is `KU`-reachable strictly before as well** — because each key was a
construction premise of the destruction step that consumed it.  This is the full provenance of
destruction knowledge; `kd_extractable_of_out_law` is this statement with the keys erased.

Modulo a collapsing carrier the fired step pins its parameters only through `normTerm`, so the
chain and its keys are realized at each step's **normalized** valuation: the `KD` carrier and
rhs patterns are read there (`KDPatternsOK`), and so are the `KU` key premises
(`KUPatternsOK`). -/
theorem kd_keyed_of_out_law {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (hkdOK : KDPatternsOK registry ok) (hkuOK : KUPatternsOK registry ok)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
    ∀ {c : Sig.GTerm}, GFact.KD c ∈ s →
      ∃ o keys, ReachableFactBefore registry dt i (GFact.Out o) ∧
        registry.theory.normTerm o = o ∧
        ExtractableKeys registry o c keys ∧
        ∀ k ∈ keys, ReachableFactBefore registry dt i (GFact.KU k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro s hpre c hc
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hc
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hstepTheory : (dt[p]'hp).theory = registry.theory :=
      registry.step_theory ⟨_final, hsteps⟩ hp
    have hevalT : ∀ G : GFactPattern Sig, okFact ok G = true →
        G.evalT (dt[p]'hp).theory (dt[p]'hp).valuation =
          G.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
      intro G hG
      rw [hstepTheory]
      exact hlaw.factEvalT _ G hG
    rcases kd_producer_classification hstd hrule hconcl with hirecv | ⟨ρ, hkd, hcarrier, hvar⟩
    · -- irecv: KD(c) came from Out(c); the chain is empty, no keys
      have hKDx := hevalT (.KD AttackerRules.x) (by simpa using hlaw.metaVar AttackerRules.x_id)
      have heq : c = registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        rw [GStep.conclusion, hirecv] at hconcl
        simpa [AttackerRules.irecv, AttackerRules.x, AttackerRules.x_id,
          hKDx, GFactPattern.eval] using hconcl
      have hOutPrem : GFact.Out c ∈ (dt[p]'hp).premise := by
        rw [GStep.mem_premise]
        refine ⟨.Out AttackerRules.x, ?_, ?_⟩
        · rw [hirecv]; simp [AttackerRules.irecv]
        · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, ← heq] using
            hevalT (.Out AttackerRules.x) (by simpa using hlaw.metaVar AttackerRules.x_id)
      have hnorm : registry.theory.normTerm c = c := by
        rw [heq]; exact registry.theory.normTerm_idempotent _
      refine ⟨c, [], ⟨p, hpi, state0, hpre0, ?_⟩, hnorm, .refl _, by simp⟩
      rw [registry.theory.normFact_eq]
      simpa [GFact.mapTerms, hnorm] using htrans.premise_avail _ hOutPrem
    · -- kdApply: one keyed extraction step off the carrier; the step's KU premises
      -- are the new keys, available in the step's own reachable pre-state
      obtain ⟨carrier, hfilter⟩ : ∃ a, ρ.args.filter (ρ.rhs.occursIn ·) = [a] := by
        rcases hh : ρ.args.filter (ρ.rhs.occursIn ·) with _ | ⟨a, _ | _⟩
        · rw [hh] at hcarrier; simp at hcarrier
        · exact ⟨a, rfl⟩
        · rw [hh] at hcarrier; simp at hcarrier
      have hcin : carrier ∈ ρ.args ∧ ρ.rhs.occursIn carrier = true := by
        have hm : carrier ∈ ρ.args.filter (ρ.rhs.occursIn ·) := by rw [hfilter]; simp
        simpa [List.mem_filter] using hm
      have hcarrierMem : (GFactPattern.KD carrier : GFactPattern Sig)
          ∈ (dt[p]'hp).lawfulRule.rule.premises := by
        rw [hkd]
        simp only [AttackerRules.kdApplyRule, List.mem_map]
        exact ⟨carrier, hcin.1, by rw [if_pos hcin.2]⟩
      have hrhsConcl : (GFactPattern.KD ρ.rhs : GFactPattern Sig)
          ∈ (dt[p]'hp).lawfulRule.rule.conclusions := by
        rw [hkd]; simp [AttackerRules.kdApplyRule]
      have hokCarrier : ok carrier = true := hkdOK _ hrule carrier (Or.inl hcarrierMem)
      have hokRhs : ok ρ.rhs = true := hkdOK _ hrule ρ.rhs (Or.inr hrhsConcl)
      have hkeyMem : ∀ k ∈ ρ.args.filter (fun a => !ρ.rhs.occursIn a),
          (GFactPattern.KU k : GFactPattern Sig) ∈ (dt[p]'hp).lawfulRule.rule.premises := by
        intro k hk
        have hkin : k ∈ ρ.args ∧ ρ.rhs.occursIn k = false := by
          simpa [List.mem_filter] using hk
        rw [hkd]
        simp only [AttackerRules.kdApplyRule, List.mem_map]
        exact ⟨k, hkin.1, by rw [if_neg (by simp [hkin.2])]⟩
      have hokKey : ∀ k ∈ ρ.args.filter (fun a => !ρ.rhs.occursIn a), ok k = true :=
        fun k hk => hkuOK _ hrule k (Or.inl (hkeyMem k hk))
      have hc_eq : c = ρ.rhs.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
        rw [GStep.conclusion, hkd] at hconcl
        simpa [AttackerRules.kdApplyRule, GFactPattern.eval,
          hevalT (.KD ρ.rhs) (by simpa using hokRhs)] using hconcl
      have hKDcarrier : GFact.KD
          (carrier.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈ state0 := by
        apply htrans.premise_avail
        rw [GStep.mem_premise]
        exact ⟨.KD carrier, hcarrierMem,
          by simpa [GFactPattern.eval] using hevalT (.KD carrier) (by simpa using hokCarrier)⟩
      -- the step's own keys, each a KU premise available in state0
      have hkeyPrem : ∀ k ∈ (ρ.args.filter (fun a => !ρ.rhs.occursIn a)).map
          (·.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m)),
          GFact.KU k ∈ state0 := by
        intro k hk
        rw [List.mem_map] at hk
        obtain ⟨kp, hkp, rfl⟩ := hk
        apply htrans.premise_avail
        rw [GStep.mem_premise]
        exact ⟨.KU kp, hkeyMem kp hkp,
          by simpa [GFactPattern.eval] using hevalT (.KU kp) (by simpa using hokKey kp hkp)⟩
      obtain ⟨o, keys₀, hOut, hnormo, hchain, hkeys₀⟩ := ih p hpi hpre0 hKDcarrier
      refine ⟨o, keys₀ ++ (ρ.args.filter (fun a => !ρ.rhs.occursIn a)).map
          (·.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m)), ?_, hnormo, ?_, ?_⟩
      · obtain ⟨j, hj, hj_reach⟩ := hOut
        exact ⟨j, Nat.lt_trans hj hpi, hj_reach⟩
      · exact hchain.step ⟨ρ, carrier,
          (fun m => registry.theory.normTerm ((dt[p]'hp).valuation m)),
          ⟨(dt[p]'hp).lawfulRule, hrule, hkd⟩, hfilter, rfl, hc_eq, rfl⟩
      · intro k hk
        rw [List.mem_append] at hk
        rcases hk with hk | hk
        · obtain ⟨j, hj, hj_reach⟩ := hkeys₀ k hk
          exact ⟨j, Nat.lt_trans hj hpi, hj_reach⟩
        · refine ⟨p, hpi, state0, hpre0, ?_⟩
          obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hk
          rw [registry.theory.normFact_eq]
          simpa [GFact.mapTerms,
            hlaw.normTerm_evalN ((dt[p]'hp).valuation) (hokKey kp hkp)] using
            hkeyPrem _ (List.mem_map_of_mem hkp)

/-- Keyed anchoring for a **syntactic** carrier — the original statement, as a corollary. -/
theorem kd_keyed_of_out {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (hsyn : registry.theory.syntacticMatching = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
    ∀ {c : Sig.GTerm}, GFact.KD c ∈ s →
      ∃ o keys, ReachableFactBefore registry dt i (GFact.Out o) ∧
        ExtractableKeys registry o c keys ∧
        ∀ k ∈ keys, ReachableFactBefore registry dt i (GFact.KU k) := by
  intro i s hpre c hc
  obtain ⟨o, keys, hOut, _, hchain, hkeys⟩ :=
    kd_keyed_of_out_law hstd (.ofSyntacticMatching hsyn) (kdPatternsOK_trivial registry)
      (kuPatternsOK_trivial registry) htr i hpre hc
  exact ⟨o, keys, hOut, hchain, hkeys⟩

/-! ## Output producers are protocol rules -/

/-- **`Out` classification.**  No attacker rule concludes `Out`, so in a standard registry the
anchor of a `KD` chain was emitted by a protocol rule's `Out` conclusion pattern.  This is what
lets a derived source match the anchor back against the registry's finitely many outputs. -/
theorem out_producer_protocol_law {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (hout : Anchoring.OutPatternsOK registry ok)
    {step : GStep Sig} (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (htheory : step.theory = registry.theory)
    (hC : GFact.Out t ∈ step.conclusion) :
    step.lawfulRule ∈ ps ∧
    ∃ op, GFactPattern.Out op ∈ step.lawfulRule.rule.conclusions ∧
      ok op = true ∧
      (op.eval fun m => registry.theory.normTerm (step.valuation m)) = t := by
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hC
  obtain ⟨op, rfl⟩ : ∃ op, fp = GFactPattern.Out op := by
    cases fp with
    | Out op => exact ⟨op, rfl⟩
    | In _ | Fr _ | KU _ | KD _ | ProtoFact _ _ =>
        simp [GFactPattern.evalT, GFactPattern.eval, htheory,
          registry.theory.normFact_eq, GFact.mapTerms] at hfpeval
  have hokop : ok op = true := hout _ hmem op hfpmem
  have hOut : (op.eval fun m => registry.theory.normTerm (step.valuation m)) = t := by
    rw [htheory] at hfpeval
    rw [hlaw.factEvalT _ (.Out op) (by simpa using hokop)] at hfpeval
    simpa [GFactPattern.eval] using hfpeval
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hAtt | hPs
  · exfalso
    rw [defaultAttackerRules, List.mem_append, List.mem_append] at hAtt
    rcases hAtt with (hBase | hKu) | hKd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with h | h | h | h | h | h | h
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.fr])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.coerce])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.pub])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.genFresh])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.isend])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.irecv])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.iequality])
    · rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _⟩, _, hgeq⟩ := hKu
      exact absurd (hgeq ▸ hfpmem) (by simp [AttackerRules.kuApplyRule])
    · rw [AttackerRules.kdApplyRules, List.mem_map] at hKd
      obtain ⟨ax, _, haxeq⟩ := hKd
      exact absurd (haxeq ▸ hfpmem)
        (by simp [AttackerRules.kdApply, AttackerRules.kdApplyRule])
  · exact ⟨hPs, op, hfpmem, hokop, hOut⟩

/-- **`Out` classification** for a syntactic carrier — the original statement, as a
corollary. -/
theorem out_producer_protocol {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hsyn : registry.theory.syntacticMatching = true)
    {step : GStep Sig} (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (htheory : step.theory = registry.theory)
    (hC : GFact.Out t ∈ step.conclusion) :
    step.lawfulRule ∈ ps ∧
    ∃ op, GFactPattern.Out op ∈ step.lawfulRule.rule.conclusions ∧
      op.eval step.valuation = t := by
  obtain ⟨hPs, op, hopmem, _, hOut⟩ :=
    out_producer_protocol_law hrules (PatternLaw.ofSyntacticMatching hsyn)
      (Anchoring.outPatternsOK_trivial registry) hmem htheory hC
  refine ⟨hPs, op, hopmem, ?_⟩
  rw [← hOut]
  exact GTermPattern.eval_congr op fun m _ =>
    (registry.theory.normTerm_eq_self_of_syntacticMatching hsyn _).symm

end TamaleanCore.DerivedSources

namespace TamaleanCore.DerivedSources.Keyed

open TamaleanCore TamaleanCore.DerivedSources TamaleanCore.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Flat keyed moves

The syntactic counterpart of `ExtractStepKeys`, extending `Anchoring`'s flat moves with the
**key positions**: which arguments of the carrier the destruction rule demands as `KU`.  For
`sdec(senc(m,k),k) → m` the carrier is `senc(m,k)`, the rhs sits at index 0, and the key `k`
is carrier argument 1 — so crossing an `senc` node exposes argument 0 and obliges `KU` of
argument 1, read straight off the parent term. -/

/-- Position of the first carrier argument equal to `q`. -/
def patIdx (q : Sig.GTermPattern) : List Sig.GTermPattern → Option Nat
  | [] => none
  | a :: as => if a = q then some 0 else (patIdx q as).map (· + 1)

theorem patIdx_get {q : Sig.GTermPattern} :
    ∀ {l : List Sig.GTermPattern} {j : Nat}, patIdx q l = some j → l[j]? = some q := by
  intro l
  induction l with
  | nil => intro j h; simp [patIdx] at h
  | cons a as ih =>
      intro j h
      rw [patIdx] at h
      by_cases ha : a = q
      · rw [if_pos ha] at h
        simp only [Option.some.injEq] at h
        subst h; simpa using ha
      · rw [if_neg ha] at h
        rcases hi : patIdx q as with _ | j'
        · rw [hi] at h; simp at h
        · rw [hi] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simpa using ih hi

/-- A **flat keyed move**: from a `head`-applied term of `arity` arguments, extract argument
`index`, obliging `KU` of the arguments at `keyIdxs`. -/
structure KeyedMove (Sig : GProtocolSignature) where
  head : Sig.FunSym
  arity : Nat
  index : Nat
  keyIdxs : List Nat

/-- The flat keyed move of one rewrite axiom, when it has one: a single carrier `g(c₁,…,cₙ)`,
a metavariable rhs among the `cᵢ`, and **every key argument occurring verbatim as a carrier
argument** (so the ground keys are read off the parent term).  `none` otherwise — the standard
casualty is asymmetric decryption `adec(aenc(m, pk(sk)), sk) → m`, whose key `sk` appears in
the carrier only *inside* `pk(·)`.

Note the granularity of a decline: the soundness pipeline (`extractStepKeys_move`,
`chain_collect`, `derivedFreshKD`) hypothesizes `keyedMoveOf.isSome` for **all** declared
axioms — a ground chain's steps are statically unknown, so the walk must account for every
axiom's move or for none.  One non-flat-keyed axiom therefore makes `derivedFreshKD`
uninstantiable for the whole registry (never unsound — the protocol falls back to a manual
refinement), not merely for queries that touch that destructor. -/
def keyedMoveOf (ax : GLawfulRewriteRule Sig.toGTermSignature) : Option (KeyedMove Sig) :=
  match ax.rule.args.filter (ax.rule.rhs.occursIn ·), ax.rule.rhs with
  | [.func g cargs], .metaVar y =>
      match patIdx (Sig := Sig) (.metaVar y) cargs,
            (ax.rule.args.filter (fun a => !ax.rule.rhs.occursIn a)).mapM
              (patIdx (Sig := Sig) · cargs) with
      | some i, some js => some { head := g, arity := cargs.length, index := i, keyIdxs := js }
      | _, _ => none
  | _, _ => none

/-- Every keyed move the declared axioms provide. -/
def keyedMovesOf (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (KeyedMove Sig) :=
  axioms.filterMap keyedMoveOf

/-- Successfully indexed keys evaluate to the corresponding parent arguments: the ground keys
are read off the parent's argument list by position. -/
theorem mapM_patIdx_keys {cargs : List Sig.GTermPattern} {f : Sig.GTermPattern → Sig.GTerm} :
    ∀ {ks : List Sig.GTermPattern} {js : List Nat},
      ks.mapM (patIdx (Sig := Sig) · cargs) = some js →
      js.filterMap (fun j => (cargs[j]?).map f) = ks.map f := by
  intro ks
  induction ks with
  | nil =>
      intro js h
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; simp
  | cons k ks ih =>
      intro js h
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨j, hj, js', hjs', rfl⟩ := h
      simp only [List.filterMap_cons, patIdx_get hj, Option.map_some, List.map_cons]
      rw [ih hjs']

/-- **The ground bridge.**  In a standard registry with flat-keyed axioms, every keyed
extraction step is one keyed move: the parent is a `head`-applied term, the child its `index`
argument, and the keys exactly the `keyIdxs` arguments of the parent. -/
theorem extractStepKeys_move {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {parent child : Sig.GTerm} {keys : List Sig.GTerm}
    (h : ExtractStepKeys registry parent child keys) :
    ∃ m ∈ keyedMovesOf (Sig := Sig) axioms, ∃ pargs : List Sig.GTerm,
      parent = .func m.head pargs ∧ pargs.length = m.arity ∧
      pargs[m.index]? = some child ∧
      keys = m.keyIdxs.filterMap (fun j => pargs[j]?) := by
  obtain ⟨ρ, carrier, tv, ⟨lr, hmem, heq⟩, hfilter, hparent, hchild, hkeys⟩ := h
  -- identify the axiom whose kdApply rule fired (mirrors ExtractStep.axiom_inversion,
  -- but keeps the step's own valuation so the keys carry over)
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hAtt | hPs
  · rw [defaultAttackerRules, List.mem_append, List.mem_append] at hAtt
    rcases hAtt with (hBase | hKu) | hKd
    · -- the seven signature-independent rules: none of them is a kdApply
      exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with hr | hr | hr | hr | hr | hr | hr
      · exact absurd (congrArg GProtocolRule.conclusions (hr ▸ heq))
          (by simp [AttackerRules.fr, AttackerRules.kdApplyRule])
      · exact absurd (congrArg GProtocolRule.conclusions (hr ▸ heq))
          (by simp [AttackerRules.coerce, AttackerRules.kdApplyRule])
      · exact absurd (congrArg GProtocolRule.conclusions (hr ▸ heq))
          (by simp [AttackerRules.pub, AttackerRules.kdApplyRule])
      · exact absurd (congrArg GProtocolRule.conclusions (hr ▸ heq))
          (by simp [AttackerRules.genFresh, AttackerRules.kdApplyRule])
      · exact absurd (congrArg GProtocolRule.conclusions (hr ▸ heq))
          (by simp [AttackerRules.isend, AttackerRules.kdApplyRule])
      · -- irecv concludes KD but has an Out premise, which kdApply never has
        have hprem : (GFactPattern.Out (AttackerRules.x)) ∈
            (AttackerRules.kdApplyRule Sig ρ).premises := by
          rw [← heq, hr]; simp [AttackerRules.irecv]
        simp only [AttackerRules.kdApplyRule, List.mem_map] at hprem
        obtain ⟨a, _, ha⟩ := hprem
        by_cases hocc : ρ.rhs.occursIn a <;> simp [hocc] at ha
      · exact absurd (congrArg GProtocolRule.conclusions (hr ▸ heq))
          (by simp [AttackerRules.iequality, AttackerRules.kdApplyRule])
    · -- construction rules conclude KU
      exfalso
      rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _⟩, _, hgeq⟩ := hKu
      exact absurd (congrArg GProtocolRule.conclusions (hgeq ▸ heq))
        (by simp [AttackerRules.kuApplyRule, AttackerRules.kdApplyRule])
    · -- the real case: lr is the kdApply of one declared axiom
      rw [AttackerRules.kdApplyRules, List.mem_map] at hKd
      obtain ⟨ax, hax, haxeq⟩ := hKd
      have heq' : AttackerRules.kdApplyRule Sig ax.rule = AttackerRules.kdApplyRule Sig ρ := by
        rw [← heq, ← haxeq]; rfl
      have hrhs : ax.rule.rhs = ρ.rhs := by
        have := congrArg GProtocolRule.conclusions heq'
        simpa [AttackerRules.kdApplyRule] using this
      have hargs : ax.rule.args = ρ.args := by
        have hp := congrArg GProtocolRule.premises heq'
        simp only [AttackerRules.kdApplyRule, hrhs] at hp
        exact kdPrem_map_inj hp
      -- transfer the step data from ρ to the axiom, then forget ρ
      rw [← hargs, ← hrhs] at hfilter hkeys
      rw [← hrhs] at hchild
      have hsome : (keyedMoveOf (Sig := Sig) ax).isSome = true :=
        List.all_eq_true.mp hflat ax hax
      rw [keyedMoveOf.eq_def, hfilter] at hsome
      rcases hcar : carrier with _ | _ | ⟨g, cargs⟩ <;> rw [hcar] at hsome hfilter
      · simp at hsome
      · simp at hsome
      rcases hrhs' : ax.rule.rhs with y | _ | _ <;> rw [hrhs'] at hsome hchild
      case _ =>
        dsimp only at hsome
        rcases hidx : patIdx (Sig := Sig) (.metaVar y) cargs with _ | i <;>
          rw [hidx] at hsome
        · simp at hsome
        rcases hjs : (ax.rule.args.filter (fun a => !ax.rule.rhs.occursIn a)).mapM
            (patIdx (Sig := Sig) · cargs) with _ | js
        · rw [hrhs'] at hjs; rw [hjs] at hsome; simp at hsome
        rw [hrhs'] at hjs
        have hmv : keyedMoveOf (Sig := Sig) ax
            = some { head := g, arity := cargs.length, index := i, keyIdxs := js } := by
          rw [keyedMoveOf.eq_def, hfilter, hrhs']
          dsimp only
          rw [hidx, hjs]
        refine ⟨{ head := g, arity := cargs.length, index := i, keyIdxs := js },
          List.mem_filterMap.mpr ⟨ax, hax, hmv⟩, cargs.map (·.eval tv), ?_, by simp, ?_, ?_⟩
        · rw [hparent, hcar]; simp
        · rw [List.getElem?_map, patIdx_get hidx, hchild]
          simp [GTermPattern.eval]
        · rw [hkeys, hrhs']
          rw [← mapM_patIdx_keys (f := (·.eval tv)) hjs]
          apply List.filterMap_congr
          intro j _
          rw [List.getElem?_map]
      case _ =>
        simp at hsome
      case _ =>
        simp at hsome
  · -- protocol rules conclude no KD at all
    exfalso
    have hno := noKD_of_all hps lr hPs ρ.rhs
    exact absurd (by rw [heq]; simp [AttackerRules.kdApplyRule]) hno

/-! ## The collecting walk

`Anchoring.safeBelow` walks an output pattern through the positions the moves select and
*discards* what it finds.  `collectPos` is the collecting version: every reachable metavariable
position, together with the key patterns crossed to reach it — read off the parent node's
arguments at each move's `keyIdxs`. -/

mutual

/-- All reachable metavariable positions of a pattern, with accumulated key patterns. -/
def collectPos (moves : List (KeyedMove Sig)) :
    Sig.GTermPattern → List (TermMetaId × List Sig.GTermPattern)
  | .metaVar x => [(x, [])]
  | .concrete _ => []
  | .func g args => collectArgs moves g args.length args 0 args

/-- The argument walk: descend only into positions some move selects, prefixing that move's
keys (the parent's arguments at `keyIdxs`). -/
def collectArgs (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) :
    Nat → List Sig.GTermPattern → List (TermMetaId × List Sig.GTermPattern)
  | _, [] => []
  | i, a :: as =>
      (moves.filter (fun m => decide (m.head = g) && decide (m.arity = n)
          && decide (m.index = i))).flatMap
        (fun m => (collectPos moves a).map
          (fun q => (q.1, m.keyIdxs.filterMap (fun j => all[j]?) ++ q.2)))
      ++ collectArgs moves g n all (i + 1) as

end

mutual

/-- Reachable concrete subterms must be constants — else a ground chain could descend into
territory the pattern walk cannot see.  (A reachable compound concrete could be deconstructed
further; a reachable concrete fresh could *be* the queried atom without a substitutable
position.) -/
def posWF (moves : List (KeyedMove Sig)) : Sig.GTermPattern → Bool
  | .metaVar _ => true
  | .concrete c => match c with | .const _ => true | _ => false
  | .func g args => posWFArgs moves g args.length 0 args

def posWFArgs (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat) :
    Nat → List Sig.GTermPattern → Bool
  | _, [] => true
  | i, a :: as =>
      (!(moves.any (fun m => decide (m.head = g) && decide (m.arity = n)
          && decide (m.index = i))) || posWF moves a)
      && posWFArgs moves g n (i + 1) as

end

/-- A selected position of a well-formed walk is itself well-formed. -/
private theorem posWFArgs_get {moves : List (KeyedMove Sig)} {g : Sig.FunSym} {n : Nat} :
    ∀ {as : List Sig.GTermPattern} {i k : Nat} {a : Sig.GTermPattern},
      posWFArgs moves g n i as = true → as[k]? = some a →
      (∃ m ∈ moves, m.head = g ∧ m.arity = n ∧ m.index = i + k) →
      posWF moves a = true := by
  intro as
  induction as with
  | nil => intro i k a _ hk _; simp at hk
  | cons b bs ih =>
      intro i k a hwf hk hm
      rw [posWFArgs, Bool.and_eq_true] at hwf
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          obtain ⟨m, hmem, hh, ha, hidx⟩ := hm
          have : moves.any (fun m => decide (m.head = g) && decide (m.arity = n) &&
              decide (m.index = i)) = true := by
            refine List.any_eq_true.mpr ⟨m, hmem, ?_⟩
            simp [hh, ha, hidx]
          rw [this] at hwf
          simpa using hwf.1
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          refine ih hwf.2 hk ?_
          obtain ⟨m, hmem, hh, ha, hidx⟩ := hm
          exact ⟨m, hmem, hh, ha, by omega⟩

/-- Membership intro for the argument walk: a collected position of a selected argument lifts,
prefixed with the selecting move's keys. -/
private theorem collectArgs_mem_lift {moves : List (KeyedMove Sig)} {g : Sig.FunSym} {n : Nat}
    {all : List Sig.GTermPattern} {m : KeyedMove Sig} (hm : m ∈ moves)
    (hh : m.head = g) (hn : m.arity = n) :
    ∀ {as : List Sig.GTermPattern} {i k : Nat} {a : Sig.GTermPattern},
      as[k]? = some a → m.index = i + k →
      ∀ {q : TermMetaId × List Sig.GTermPattern}, q ∈ collectPos moves a →
      (q.1, m.keyIdxs.filterMap (fun j => all[j]?) ++ q.2) ∈ collectArgs moves g n all i as := by
  intro as
  induction as with
  | nil => intro i k a hk _ _ _; simp at hk
  | cons b bs ih =>
      intro i k a hk hidx q hq
      rw [collectArgs]
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          apply List.mem_append_left
          apply List.mem_flatMap.mpr
          refine ⟨m, List.mem_filter.mpr ⟨hm, by simp [hh, hn, hidx]⟩, ?_⟩
          exact List.mem_map.mpr ⟨q, hq, rfl⟩
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          exact List.mem_append_right _ (ih hk (by omega) hq)

/-- A key read off a position list is one of the arguments. -/
private theorem mem_of_mem_filterMap_getElem? {all : List Sig.GTermPattern} {idxs : List Nat}
    {k : Sig.GTermPattern} (h : k ∈ idxs.filterMap (fun j => all[j]?)) : k ∈ all := by
  rw [List.mem_filterMap] at h
  obtain ⟨j, _, hj⟩ := h
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hj
  exact heq ▸ all.getElem_mem hlt

/-- The key patterns the walk collects are arguments of the output pattern, so an
argument-closed class containing the output contains them all.  This is what lets the keyed
cases' `KU` ingredients be read modulo the theory. -/
private theorem collectArgs_keys_ok {moves : List (KeyedMove Sig)}
    {ok : Sig.GTermPattern → Bool} {g : Sig.FunSym} {n : Nat}
    {all : List Sig.GTermPattern} (hall : ∀ a ∈ all, ok a = true)
    (hrec : ∀ a ∈ all, ∀ q ∈ collectPos moves a, ∀ k ∈ q.2, ok k = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a ∈ all) →
      ∀ q ∈ collectArgs moves g n all i as, ∀ k ∈ q.2, ok k = true := by
  intro i as
  induction as generalizing i with
  | nil => intro _ q hq; rw [collectArgs] at hq; simp at hq
  | cons a as ih =>
      intro hsub q hq k hk
      rw [collectArgs, List.mem_append] at hq
      rcases hq with hq | hq
      · rw [List.mem_flatMap] at hq
        obtain ⟨m, _, hq'⟩ := hq
        rw [List.mem_map] at hq'
        obtain ⟨q', hq'mem, rfl⟩ := hq'
        simp only at hk
        rw [List.mem_append] at hk
        rcases hk with hk | hk
        · exact hall k (mem_of_mem_filterMap_getElem? hk)
        · exact hrec a (hsub a List.mem_cons_self) q' hq'mem k hk
      · exact ih (i + 1) (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) q hq k hk

theorem collectPos_keys_ok {moves : List (KeyedMove Sig)} {ok : Sig.GTermPattern → Bool}
    (harg : ArgClosed ok) :
    ∀ op : Sig.GTermPattern, ok op = true →
      ∀ q ∈ collectPos moves op, ∀ k ∈ q.2, ok k = true := by
  intro op
  induction op using GTermPattern.inductionOn with
  | metaVar x =>
      intro _ q hq k hk
      rw [collectPos] at hq
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hk
  | concrete t => intro _ q hq; rw [collectPos] at hq; simp at hq
  | func f args ih =>
      intro hok q hq k hk
      rw [collectPos] at hq
      exact collectArgs_keys_ok (harg f args hok)
        (fun a ha => ih a ha (harg f args hok a ha)) 0 args (fun a ha => ha) q hq k hk

/-- Push a map through position lookups: ground argument reads are pattern argument reads,
evaluated. -/
private theorem filterMap_getElem?_map {f : Sig.GTermPattern → Sig.GTerm}
    {l : List Sig.GTermPattern} :
    ∀ idxs : List Nat,
      idxs.filterMap (fun j => (l.map f)[j]?) = (idxs.filterMap (fun j => l[j]?)).map f := by
  intro idxs
  induction idxs with
  | nil => simp
  | cons j js ih =>
      simp only [List.filterMap_cons, List.getElem?_map]
      rcases h : l[j]? with _ | a
      · simpa using ih
      · simpa using ih

/-- **The simulation lemma.**  A keyed ground chain from an evaluated pattern to a *fresh atom*
is tracked exactly by the collecting walk: the chain ends at a reachable metavariable position
`x` with `c = v x`, and the accumulated ground keys are the collected key patterns, evaluated.

Requires: flat-keyed axioms (each ground step is a move, `extractStepKeys_move`); walk
well-formedness (reachable concretes are constants, so a chain never enters them); and
**atomic values at every collected position** (so a chain never continues below a
metavariable). -/
theorem chain_collect {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {v : Sig.TermValuation} {c : Sig.GTerm} (hcfresh : c.IsFresh) :
    ∀ op : Sig.GTermPattern,
      posWF (keyedMovesOf (Sig := Sig) axioms) op = true →
      (∀ q ∈ collectPos (keyedMovesOf (Sig := Sig) axioms) op,
        ∀ g gargs, v q.1 ≠ .func g gargs) →
      ∀ {keys : List Sig.GTerm}, ExtractableKeys registry (op.eval v) c keys →
      ∃ q ∈ collectPos (keyedMovesOf (Sig := Sig) axioms) op,
        c = v q.1 ∧ keys = q.2.map (·.eval v) := by
  intro op
  induction op using GTermPattern.inductionOn with
  | metaVar x =>
      intro _ hatom keys hchain
      rcases hchain.head_cases with ⟨rfl, rfl⟩ | ⟨mid, ks₁, ks₂, hstep, _, rfl⟩
      · exact ⟨(x, []), by simp [collectPos], rfl, by simp⟩
      · obtain ⟨m, _, pargs, hparent, _, _, _⟩ := extractStepKeys_move hrules hps hflat hstep
        exact absurd hparent (by
          simpa [GTermPattern.eval] using hatom (x, []) (by simp [collectPos]) m.head pargs)
  | concrete t =>
      intro hwf _ keys hchain
      cases t with
      | fresh n => simp [posWF] at hwf
      | const s =>
          rcases hchain.head_cases with ⟨rfl, rfl⟩ | ⟨mid, ks₁, ks₂, hstep, _, rfl⟩
          · simp [GTermPattern.eval, GTerm.IsFresh] at hcfresh
          · obtain ⟨m, _, pargs, hparent, _, _, _⟩ := extractStepKeys_move hrules hps hflat hstep
            simp [GTermPattern.eval] at hparent
      | func g gargs => simp [posWF] at hwf
  | func f args ih =>
      intro hwf hatom keys hchain
      rcases hchain.head_cases with ⟨rfl, rfl⟩ | ⟨mid, ks₁, ks₂, hstep, hrest, rfl⟩
      · rw [GTermPattern.eval_func] at hcfresh
        simp [GTerm.IsFresh] at hcfresh
      · obtain ⟨m, hmmem, pargs, hparent, hlen, hget, hks₁⟩ :=
          extractStepKeys_move hrules hps hflat hstep
        rw [GTermPattern.eval_func] at hparent
        obtain ⟨hhead, hpargs⟩ : m.head = f ∧ pargs = args.map (·.eval v) := by
          cases hparent; exact ⟨rfl, rfl⟩
        subst hpargs
        -- the selected pattern argument
        rw [List.getElem?_map] at hget
        obtain ⟨a, ha, hmid⟩ : ∃ a, args[m.index]? = some a ∧ mid = a.eval v := by
          rcases hh : args[m.index]? with _ | a
          · rw [hh] at hget; simp at hget
          · rw [hh] at hget
            simp only [Option.map_some, Option.some.injEq] at hget
            exact ⟨a, rfl, hget.symm⟩
        have hamem : a ∈ args := by
          obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ha
          exact heq ▸ args.getElem_mem hlt
        -- the step's pattern-level keys
        have hks₁' : ks₁ = (m.keyIdxs.filterMap (fun j => args[j]?)).map (·.eval v) := by
          rw [hks₁, filterMap_getElem?_map]
        -- descend
        rw [posWF] at hwf
        have hawf : posWF (keyedMovesOf (Sig := Sig) axioms) a = true :=
          posWFArgs_get hwf ha ⟨m, hmmem, hhead, by simpa using hlen.symm, by omega⟩
        have haatom : ∀ q ∈ collectPos (keyedMovesOf (Sig := Sig) axioms) a,
            ∀ g gargs, v q.1 ≠ .func g gargs := by
          intro q hq g gargs
          exact hatom (q.1, m.keyIdxs.filterMap (fun j => args[j]?) ++ q.2)
            (by rw [collectPos]
                exact collectArgs_mem_lift hmmem hhead (by simpa using hlen.symm) ha
                  (by omega) hq) g gargs
        rw [hmid] at hrest
        obtain ⟨q, hqmem, hcval, hks₂⟩ := ih a hamem hawf haatom hrest
        refine ⟨(q.1, m.keyIdxs.filterMap (fun j => args[j]?) ++ q.2), ?_, hcval, ?_⟩
        · rw [collectPos]
          exact collectArgs_mem_lift hmmem hhead (by simpa using hlen.symm) ha (by omega) hqmem
        · simp only [List.map_append]
          rw [← hks₁', ← hks₂]

/-! ## The derived atomic `KD` source

Everything assembles here.  For an honestly-fresh query `KD(t)` (the `AtomicSources` context
guard), keyed anchoring traces the fact to a protocol output; the simulation lemma matches the
chain against the collecting walk; and two refinements make the derived cases *Tamarin-precise*
and *plan-compatible*:

* **The freshness gate.**  A case whose position carries the producing rule's own `Fr` premise
  can only be realized when that rule *is* the guard's recorded consumer — the freshness
  resource is consumed exactly once (`fresh_consumed_unique`).  Cases for every other rule
  (compared by full rule value) are dropped.  This is what collapses the registered-psk `KD` to the single `[Out t]` case
  (Tamarin: "`!KU(~psk)` has one source, because a key cannot be extracted from a ciphertext
  encrypted under it").

* **Generic pinning.**  In the kept case the producing step *is* the guard step, so any
  `premiseAt` view of it recorded in the context determines the rule's parameters: the unique
  non-clashing `ProtoFact` premise pattern matching the recorded fact yields bindings
  (`premisePin?`), and case ingredients are built with those instead of fresh metavariables —
  reproducing the hand-written refinements' pinned key patterns exactly. -/

/-- The context guard, returning the recorded consumer rule as well: a slot consuming `Fr t`
under a recorded non-`gen_fresh` rule. -/
def honestFreshSlotRule? (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (TimeMetaId × GLawfulProtocolRule Sig) :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if t' = t then
          (ctx.filterMap fun c' => match c' with
            | .ruleAt R slot' =>
                if decide (slot' = slot) && !AtomicSources.isGenFreshRule R then
                  some (slot, R)
                else none
            | _ => none).head?
        else none
    | _ => none).head?

theorem honestFreshSlotRule?_mem {t : Sig.GTermPattern} {ctx : Ctx Sig}
    {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (h : honestFreshSlotRule? t ctx = some (slot, R)) :
    Constraint.frPremise t slot ∈ ctx ∧ Constraint.ruleAt R slot ∈ ctx ∧
      AtomicSources.isGenFreshRule R = false := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  cases c with
  | frPremise t' slot0 =>
      simp only at heq
      split at heq
      next ht' =>
        subst ht'
        have hmem' := List.mem_of_mem_head? heq
        rw [List.mem_filterMap] at hmem'
        obtain ⟨c', hc', heq'⟩ := hmem'
        cases c' with
        | ruleAt R' slot' =>
            simp only at heq'
            split at heq'
            next hcond =>
              simp only [Option.some.injEq, Prod.mk.injEq] at heq'
              obtain ⟨rfl, rfl⟩ := heq'
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
              exact ⟨hc, hcond.1 ▸ hc', hcond.2⟩
            next _ => simp at heq'
        | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ =>
            simp at heq'
      next _ => simp at heq
  | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _ => simp at heq

/-! ### Pinning -/

/-- Bindings look-ups come from actual entries. -/
private theorem lookup_mem {σ : Bindings Sig} {id : TermMetaId} {v : Sig.GTermPattern}
    (h : σ.lookup id = some v) : (id, v) ∈ σ := by
  rw [Bindings.lookup] at h
  rcases hf : σ.find? (fun e => decide (e.1 = id)) with _ | e
  · rw [hf] at h; simp at h
  · rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hfst : e.1 = id := by simpa using List.find?_some hf
    rw [← h, ← hfst]
    exact hmem

/-- The pin of one recorded premise view: `F'` (a `ProtoFact`) matches a **unique**
non-clashing premise pattern of `R`, and the resulting bindings mention only `F'`'s
metavariables (checked, so realization can transport them across the valuation extension). -/
def premisePin? (R : GLawfulProtocolRule Sig) (F' : GFactPattern Sig) :
    Option (Bindings Sig) :=
  match F' with
  | .ProtoFact _ _ =>
      match R.rule.premises.filter (fun fp => !fp.clash F') with
      | [P] =>
          match matchFactPat P F' [] with
          | some σ =>
              if σ.all (fun b => b.2.metas.all (· ∈ F'.metas)) then some σ else none
          | none => none
      | _ => none
  | _ => none

/-- What a successful pin certifies. -/
theorem premisePin?_spec {R : GLawfulProtocolRule Sig} {F' : GFactPattern Sig}
    {σ : Bindings Sig} (h : premisePin? R F' = some σ) :
    ∃ P, R.rule.premises.filter (fun fp => !fp.clash F') = [P] ∧
      matchFactPat P F' [] = some σ ∧
      σ.all (fun b => b.2.metas.all (· ∈ F'.metas)) = true := by
  rw [premisePin?.eq_def] at h
  rcases F' with _ | _ | _ | _ | _ | ⟨sym, args⟩ <;> try simp at h
  rcases hfil : R.rule.premises.filter (fun fp => !fp.clash (.ProtoFact sym args)) with
      _ | ⟨P, _ | _⟩ <;> rw [hfil] at h
  · exact Option.noConfusion h
  · dsimp only at h
    rcases hm : matchFactPat P (.ProtoFact sym args) [] with _ | σ' <;>
      rw [hm] at h <;> dsimp only at h
    · exact Option.noConfusion h
    · split at h
      next hall =>
        injection h with h2
        subst h2
        exact ⟨P, hfil, hm, hall⟩
      next _ => exact Option.noConfusion h
  · exact Option.noConfusion h

/-- **Pin soundness.**  If the recorded fact is a premise instance of the step firing `R`,
the step's valuation agrees with the pin's bindings, evaluated ambiently. -/
theorem premisePin?_agree {R : GLawfulProtocolRule Sig} {F' : GFactPattern Sig}
    {σ : Bindings Sig} (hpin : premisePin? R F' = some σ)
    {registry : GRuleRegistry Sig}
    (hsyn : registry.theory.syntacticMatching = true)
    {step : GStep Sig} (hstep : step.lawfulRule = R)
    (htheory : step.theory = registry.theory)
    {tv : Sig.TermValuation} (hmem : F'.evalT registry.theory tv ∈ step.premise) :
    ∀ id, (σ.lookup id).isSome = true → step.valuation id = (σ.toSubst id).eval tv := by
  obtain ⟨P, hfil, hmatch, _⟩ := premisePin?_spec hpin
  obtain ⟨fp, hfpmem, hfpev⟩ := GStep.mem_premise.mp hmem
  have hfpev' : fp.eval step.valuation = F'.eval tv := by
    simpa [htheory, GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn] using hfpev
  rw [hstep] at hfpmem
  -- the ground premise's pattern cannot clash F', so uniqueness pins it to P
  have hfpP : fp = P := by
    have hnoclash : fp.clash F' = false := by
      by_contra hcl
      rw [Bool.not_eq_false] at hcl
      exact GFactPattern.clash_sound hcl step.valuation tv hfpev'
    have : fp ∈ R.rule.premises.filter (fun fp => !fp.clash F') :=
      List.mem_filter.mpr ⟨hfpmem, by simp [hnoclash]⟩
    rw [hfil] at this
    simpa using this
  subst hfpP
  intro id hsome
  exact TamaleanCore.val_agree_of_matchFact hmatch hfpev' id
    (matchFactPat_dom hmatch id hsome)

/-- **Pin soundness, at the law level.**  If the recorded fact is a premise instance of the
step firing `R`, the step's valuation agrees with the pin's bindings — modulo the theory, at
the normalized valuations on both sides.  Both the rule's premise pattern and the *recorded*
one are read there, so both have to lie in the class: the rule side is a registry check
(`KeyedPatternsOK.prem`), the context side is decided on the context at query time
(`pinPatternOK`). -/
theorem premisePin?_agree_law {R : GLawfulProtocolRule Sig} {F' : GFactPattern Sig}
    {σ : Bindings Sig} (hpin : premisePin? R F' = some σ)
    {registry : GRuleRegistry Sig} {ok : Sig.GTermPattern → Bool}
    (hlaw : PatternLaw registry.theory ok)
    (hokR : ∀ P ∈ R.rule.premises, okFact ok P = true) (hokF' : okFact ok F' = true)
    {step : GStep Sig} (hstep : step.lawfulRule = R)
    (htheory : step.theory = registry.theory)
    {tv : Sig.TermValuation} (hmem : F'.evalT registry.theory tv ∈ step.premise) :
    ∀ id, (σ.lookup id).isSome = true →
      registry.theory.normTerm (step.valuation id)
        = (σ.toSubst id).eval fun m => registry.theory.normTerm (tv m) := by
  obtain ⟨P, hfil, hmatch, _⟩ := premisePin?_spec hpin
  obtain ⟨fp, hfpmem, hfpev⟩ := GStep.mem_premise.mp hmem
  rw [hstep] at hfpmem
  have hfpev' : fp.eval (fun m => registry.theory.normTerm (step.valuation m))
      = F'.eval fun m => registry.theory.normTerm (tv m) := by
    rw [htheory] at hfpev
    rw [hlaw.factEvalT _ fp (hokR fp hfpmem), hlaw.factEvalT _ F' hokF'] at hfpev
    exact hfpev
  -- the ground premise's pattern cannot clash F', so uniqueness pins it to P
  have hfpP : fp = P := by
    have hnoclash : fp.clash F' = false := by
      by_contra hcl
      rw [Bool.not_eq_false] at hcl
      exact GFactPattern.clash_sound hcl _ _ hfpev'
    have : fp ∈ R.rule.premises.filter (fun fp => !fp.clash F') :=
      List.mem_filter.mpr ⟨hfpmem, by simp [hnoclash]⟩
    rw [hfil] at this
    simpa using this
  subst hfpP
  intro id hsome
  exact TamaleanCore.val_agree_of_matchFact hmatch hfpev' id
    (matchFactPat_dom hmatch id hsome)

/-- The first pinnable premise view recorded at `slot`. -/
def ctxPin? (R : GLawfulProtocolRule Sig) (slot : TimeMetaId) (ctx : Ctx Sig) :
    Option (GFactPattern Sig × Bindings Sig) :=
  (ctx.filterMap fun c => match c with
    | .premiseAt F' slot' =>
        if slot' = slot then (premisePin? R F').map (fun σ => (F', σ)) else none
    | _ => none).head?

theorem ctxPin?_mem {R : GLawfulProtocolRule Sig} {slot : TimeMetaId} {ctx : Ctx Sig}
    {F' : GFactPattern Sig} {σ : Bindings Sig} (h : ctxPin? R slot ctx = some (F', σ)) :
    Constraint.premiseAt F' slot ∈ ctx ∧ premisePin? R F' = some σ := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  cases c with
  | premiseAt F'' slot' =>
      simp only at heq
      split at heq
      next hs =>
        subst hs
        rcases hp : premisePin? R F'' with _ | σ' <;> rw [hp] at heq
        · simp at heq
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨hc, hp⟩
      next _ => simp at heq
  | formula _ | frPremise _ _ | factInState _ _ | termCondition _ | ruleAt _ _ => simp at heq

/-- The recorded premise view a pinned case matches against is read modulo the theory, so it
has to lie in the class too.  Unlike everything else the derivation reads, this is *context*
data, not a registry pattern — so the check is made at query time and a context whose view
fails it makes the refinement decline rather than claim a pin it cannot justify.  Under the
old (syntactic) gate the class is everything, so the check is vacuously true. -/
def pinPatternOK (ok : Sig.GTermPattern → Bool) (R : GLawfulProtocolRule Sig)
    (slot : TimeMetaId) (ctx : Ctx Sig) : Bool :=
  match ctxPin? R slot ctx with
  | some (F', _) => okFact ok F'
  | none => true

theorem pinPatternOK_trivial (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (ctx : Ctx Sig) : pinPatternOK (Sig := Sig) (fun _ => true) R slot ctx = true := by
  rw [pinPatternOK]
  rcases ctxPin? R slot ctx with _ | ⟨F', σ⟩
  · rfl
  · exact okFact_trivial F'

/-! ### The case data -/

/-- The per-case substitution: the reached position becomes the query term, pinned
metavariables their recorded patterns, everything else a ceiling-fresh metavariable. -/
def caseSubst (x : TermMetaId) (pin : Option (Bindings Sig)) (ceil : Nat)
    (t : Sig.GTermPattern) : TermMetaId → Sig.GTermPattern :=
  fun id =>
    if id = x then t
    else
      match pin with
      | some σ => if (σ.lookup id).isSome then σ.toSubst id else .metaVar ⟨id.val + ceil⟩
      | none => .metaVar ⟨id.val + ceil⟩

@[simp] theorem caseSubst_self (x : TermMetaId) (pin : Option (Bindings Sig)) (ceil : Nat)
    (t : Sig.GTermPattern) : caseSubst x pin ceil t x = t := by
  simp [caseSubst]

theorem caseSubst_ne {x id : TermMetaId} (h : ¬ id = x) (pin : Option (Bindings Sig))
    (ceil : Nat) (t : Sig.GTermPattern) :
    caseSubst x pin ceil t id =
      match pin with
      | some σ => if (σ.lookup id).isSome then σ.toSubst id else .metaVar ⟨id.val + ceil⟩
      | none => .metaVar ⟨id.val + ceil⟩ := by
  simp [caseSubst, h]

/-- **The derived cases** for an honestly-fresh `KD(t)` whose consumer rule is `R`: one case
per reachable metavariable position of a registry output, gated and pinned as described. -/
def freshKDCases (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (t : Sig.GTermPattern) (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (ctx : Ctx Sig) : List (FactSourceCase Sig) :=
  registry.rules.flatMap fun lr =>
    lr.rule.conclusions.flatMap fun fp =>
      match fp with
      | .Out op =>
          (collectPos (keyedMovesOf (Sig := Sig) axioms) op).filterMap fun q =>
            if GFactPattern.Fr (.metaVar q.1) ∈ lr.rule.premises then
              if lr.rule = R.rule then
                some { description := "derived: extracted from the honest output"
                       ingredientFacts :=
                         .Out (op.subst (caseSubst q.1 ((ctxPin? R slot ctx).map (·.2))
                             (ctxTermCeil ctx) t))
                           :: q.2.map (fun k => .KU (k.subst
                             (caseSubst q.1 ((ctxPin? R slot ctx).map (·.2))
                               (ctxTermCeil ctx) t))) }
              else none
            else
              some { description := "derived: received in an output"
                     ingredientFacts :=
                       .Out (op.subst (caseSubst q.1 none (ctxTermCeil ctx) t))
                         :: q.2.map (fun k => .KU (k.subst
                           (caseSubst q.1 none (ctxTermCeil ctx) t))) }
      | _ => []

/-! ### The registry check, split into its protocol half and its carrier-side gate -/

/-- **The walk over the registry**: every `Out` conclusion's reachable positions are
well-formed.  This is the part of the check that says something about the *protocol*; the
carrier-side gate is separate. -/
def outputsPosWalk (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op => posWF (keyedMovesOf (Sig := Sig) axioms) op
      | _ => true

/-- Every registry output passes the walk well-formedness check, under a syntactic carrier.
The original check; `outputsPosWFAlong` is its pattern-local widening. -/
def outputsPosWF (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) : Bool :=
  registry.theory.syntacticMatching && outputsPosWalk registry axioms

/-! ### The patterns the keyed derivation reads modulo the theory

Exactly four families, and the gate below names exactly them:

* every **premise** pattern of every rule — the `KD` carriers and the `KU` key obligations of a
  deconstruction step, the `Fr` resource of the honest producer, and (this is the one the
  key-blind `Anchoring` gate does not need) the `ProtoFact` premise a *pinned* case matches the
  recorded context view against;
* every `KD`, `KU` and `Out` **conclusion** pattern — the deconstruction rhs, the coercion
  conclusion, and the anchor output itself.

`ProtoFact` conclusions, and `In` conclusions, are never read: nothing in the derivation
evaluates them. -/

/-- The four families, as a Prop. -/
structure KeyedPatternsOK (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) :
    Prop where
  prem : ∀ lr ∈ registry.rules, ∀ F ∈ lr.rule.premises, okFact ok F = true
  concl : ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    (GFactPattern.KD p ∈ lr.rule.conclusions ∨ GFactPattern.KU p ∈ lr.rule.conclusions
      ∨ GFactPattern.Out p ∈ lr.rule.conclusions) → ok p = true

/-- `KeyedPatternsOK`, decided on the registry. -/
def keyedPatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.premises.all (okFact ok)
      && lr.rule.conclusions.all fun
        | .KD p => ok p
        | .KU p => ok p
        | .Out p => ok p
        | _ => true

theorem keyedPatternsOK_of_keyedPatternsB {registry : GRuleRegistry Sig}
    {ok : Sig.GTermPattern → Bool} (h : keyedPatternsB registry ok = true) :
    KeyedPatternsOK registry ok := by
  simp only [keyedPatternsB, List.all_eq_true, Bool.and_eq_true] at h
  refine ⟨fun lr hlr F hF => (h lr hlr).1 F hF, fun lr hlr p hp => ?_⟩
  rcases hp with hp | hp | hp
  · exact (h lr hlr).2 (GFactPattern.KD p) hp
  · exact (h lr hlr).2 (GFactPattern.KU p) hp
  · exact (h lr hlr).2 (GFactPattern.Out p) hp

theorem keyedPatternsOK_trivial (registry : GRuleRegistry Sig) :
    KeyedPatternsOK registry (fun _ => true) :=
  ⟨fun _ _ F _ => okFact_trivial F, fun _ _ _ _ => rfl⟩

/-- Every rule of a registry is valid, hence constructor-only — so the carrier-wide gate's
class satisfies all four promises unconditionally. -/
theorem keyedPatternsOK_constructorOnly (registry : GRuleRegistry Sig) :
    KeyedPatternsOK registry GTermPattern.constructorOnly :=
  ⟨fun lr hlr F hF => rulePatternsOK_constructorOnly registry lr hlr F (Or.inl hF),
   fun lr hlr p hp => by
     rcases hp with hp | hp | hp <;>
       simpa using rulePatternsOK_constructorOnly registry lr hlr _ (Or.inr hp)⟩

theorem KeyedPatternsOK.kd {registry : GRuleRegistry Sig} {ok : Sig.GTermPattern → Bool}
    (h : KeyedPatternsOK registry ok) : KDPatternsOK registry ok := by
  intro lr hlr p hp
  rcases hp with hp | hp
  · simpa using h.prem lr hlr _ hp
  · exact h.concl lr hlr p (Or.inl hp)

theorem KeyedPatternsOK.ku {registry : GRuleRegistry Sig} {ok : Sig.GTermPattern → Bool}
    (h : KeyedPatternsOK registry ok) : KUPatternsOK registry ok := by
  intro lr hlr p hp
  rcases hp with hp | hp
  · simpa using h.prem lr hlr _ hp
  · exact h.concl lr hlr p (Or.inr (Or.inl hp))

theorem KeyedPatternsOK.out {registry : GRuleRegistry Sig} {ok : Sig.GTermPattern → Bool}
    (h : KeyedPatternsOK registry ok) : Anchoring.OutPatternsOK registry ok :=
  fun lr hlr p hp => h.concl lr hlr p (Or.inr (Or.inr hp))

/-- **The pattern-local gate for the keyed derivation.**  The old flag first (iota for the
carriers that used to pass); else the four pattern families the derivation reads modulo the
theory are built from symbols the carrier is argument-wise at. -/
def keyedGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool) : Bool :=
  registry.theory.syntacticMatching
    || keyedPatternsB registry (GTermPattern.argwiseAlong argwise)

/-- `outputsPosWF` with its carrier-side conjunct widened to the pattern-local gate. -/
def outputsPosWFAlong (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (argwise : Sig.FunSym → Bool) : Bool :=
  keyedGateAlong registry argwise && outputsPosWalk registry axioms

theorem keyedGateAlong_of_syntacticMatching {registry : GRuleRegistry Sig}
    {argwise : Sig.FunSym → Bool} (h : registry.theory.syntacticMatching = true) :
    keyedGateAlong registry argwise = true := by
  rw [keyedGateAlong, h]; rfl

theorem outputsPosWFAlong_of_outputsPosWF {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {argwise : Sig.FunSym → Bool}
    (h : outputsPosWF registry axioms = true) :
    outputsPosWFAlong registry axioms argwise = true := by
  rw [outputsPosWF, Bool.and_eq_true] at h
  rw [outputsPosWFAlong, keyedGateAlong_of_syntacticMatching h.1, h.2]; rfl

/-- Every collected position of every registry output carries the atomicity flag. -/
def collectAtomicOK (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op =>
          (collectPos (keyedMovesOf (Sig := Sig) axioms) op).all (fun q => atomic lr.rule q.1)
      | _ => true

/-! ### Realization -/

/-- Realize one derived case: the composed substitution normalizes (under the
ceiling-extended valuation) to the producing step's own **normalized** valuation, so the
ingredients evaluate to the anchor output and its accumulated keys — all reachable before the
query slot. -/
private theorem realize_case_law {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    {querySlot : TimeMetaId} (hq : querySlot.val < ctxSlotCeil ctx)
    {val : Sig.TermValuation} {σ' : TermMetaId → Sig.GTermPattern}
    (hcompose : ∀ id, registry.theory.normTerm ((σ' id).eval
      (fun id2 => if ctxTermCeil ctx ≤ id2.val then val ⟨id2.val - ctxTermCeil ctx⟩ else tv id2))
      = val id)
    {op : Sig.GTermPattern} {kpats : List Sig.GTermPattern} {o : Sig.GTerm}
    {keys : List Sig.GTerm}
    (hokop : ok op = true) (hokk : ∀ k ∈ kpats, ok k = true)
    (hopev : op.eval val = o) (hkeysval : keys = kpats.map (·.eval val))
    (hOut : ReachableFactBefore registry dt (iv querySlot) (GFact.Out o))
    (hkeys : ∀ k ∈ keys, ReachableFactBefore registry dt (iv querySlot) (GFact.KU k))
    (desc : String) :
    CtxRealized registry dt
      ((⟨desc, .Out (op.subst σ') :: kpats.map (fun k => .KU (k.subst σ'))⟩ :
        FactSourceCase Sig).materialize querySlot ctx) := by
  apply FactSourceCase.realized_of_reachable _ tv iv henv hq
    (fun id2 => if ctxTermCeil ctx ≤ id2.val then val ⟨id2.val - ctxTermCeil ctx⟩ else tv id2)
    (fun c hc id hid => by
      show (if ctxTermCeil ctx ≤ id.val then val ⟨id.val - ctxTermCeil ctx⟩ else tv id) = tv id
      rw [if_neg (by have := le_ctxTermCeil_of_mem hc hid; omega)])
  have hbridge : ∀ x : Sig.GTermPattern, ok x = true →
      registry.theory.normTerm ((x.subst σ').eval
        (fun id2 => if ctxTermCeil ctx ≤ id2.val then val ⟨id2.val - ctxTermCeil ctx⟩
          else tv id2)) = x.eval val := by
    intro x hx
    rw [GTermPattern.eval_subst, hlaw.normTerm_eval _ x hx]
    exact GTermPattern.eval_congr x fun id _ => hcompose id
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF'
  · -- the anchor output
    have hfact : (GFactPattern.Out (op.subst σ')).evalT registry.theory
        (fun id2 => if ctxTermCeil ctx ≤ id2.val then val ⟨id2.val - ctxTermCeil ctx⟩
          else tv id2) = GFact.Out o := by
      rw [GFactPattern.evalT, registry.theory.normFact_eq]
      simp only [GFactPattern.eval, GFact.mapTerms]
      rw [hbridge op hokop, hopev]
    rw [hfact]
    exact hOut
  · -- one accumulated key
    rw [List.mem_map] at hF'
    obtain ⟨kpat, hkmem, rfl⟩ := hF'
    have hfact : (GFactPattern.KU (kpat.subst σ')).evalT registry.theory
        (fun id2 => if ctxTermCeil ctx ≤ id2.val then val ⟨id2.val - ctxTermCeil ctx⟩
          else tv id2) = GFact.KU (kpat.eval val) := by
      rw [GFactPattern.evalT, registry.theory.normFact_eq]
      simp only [GFactPattern.eval, GFact.mapTerms]
      rw [hbridge kpat (hokk kpat hkmem)]
    rw [hfact]
    exact hkeys _ (hkeysval ▸ List.mem_map_of_mem hkmem)

/-! ### The derived refinement -/

/-- Weakening: a fact reachable before `i` is reachable before any `j ≥ i`. -/
theorem _root_.TamaleanCore.ReachableFactBefore.mono {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} {i j : Nat} {f : GFact Sig}
    (h : ReachableFactBefore registry dt i f) (hij : i ≤ j) :
    ReachableFactBefore registry dt j f := by
  obtain ⟨k, hk, hstate⟩ := h
  exact ⟨k, Nat.lt_of_lt_of_le hk hij, hstate⟩

/-- **The shared analysis, at the law level.**  From `KD (t.eval tv)` in a reachable prefix at
any bound `b` at or below the query slot, some derived case is realized.  Factored out of
`derivedFreshKD` so the *flattened* `KU` refinement can reuse it after the coercion hop,
skipping the intermediate `KD` node entirely.

Modulo a collapsing carrier every reading runs at the **normalized** valuation: the anchor's
`Out` pattern and the key patterns it collects, the deconstruction carriers and their `KU`
obligations, the honest producer's `Fr` resource — and the recorded `ProtoFact` premise view a
pinned case matches against, which is the one thing that is *not* a registry pattern and is
therefore checked on the context (`hpinok`). -/
private theorem freshKD_analysis_law (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (harg : ArgClosed ok) (hpat : KeyedPatternsOK registry ok)
    (hwalk : outputsPosWalk registry axioms = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : collectAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) (hokt : ok t = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, Constraint.holds registry dt tv iv c)
    {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (hguard : honestFreshSlotRule? t ctx = some (slot, R))
    (hpinok : pinPatternOK ok R slot ctx = true)
    {querySlot : TimeMetaId} (hq' : querySlot.val < ctxSlotCeil ctx)
    {b : Nat} (hble : b ≤ iv querySlot)
    {state : GState Sig} (hpre : GSteps registry initialState (dt.take b) state)
    (hKD : (GFactPattern.KD t).evalT registry.theory tv ∈ state) :
    ∃ sourceCase ∈ freshKDCases registry axioms t R slot ctx,
      CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  have hKD' : GFact.KD (t.eval fun m => registry.theory.normTerm (tv m)) ∈ state := by
    rw [hlaw.factEvalT tv (.KD t) (by simpa using hokt)] at hKD
    simpa [GFactPattern.eval] using hKD
  have hstd : registry.Standard := ⟨hpayload, axioms, ps, hrules, hps, hdecon⟩
  obtain ⟨hfrC, hruleC, hgfR⟩ := honestFreshSlotRule?_mem hguard
  obtain ⟨hslotLen, hfrCons⟩ := henv _ hfrC
  obtain ⟨_, hruleEq⟩ := henv _ hruleC
  have hfrCons' : GFact.Fr (t.eval fun m => registry.theory.normTerm (tv m)) ∈
      filterLinear (dt[iv slot]'hslotLen).premise := by
    rw [hlaw.factEvalT tv (.Fr t) (by simpa using hokt)] at hfrCons
    simpa [GFactPattern.eval] using hfrCons
  -- the queried term evaluates to a fresh atom
  have htFresh : (t.eval fun m => registry.theory.normTerm (tv m)).IsFresh := by
    refine HonestFreshUse.isFresh hpayload htr ⟨iv slot, hslotLen, hfrCons', ?_⟩
    rw [hruleEq]
    exact AtomicSources.ne_genFresh_of_isGenFreshRule_false hgfR
  -- t's metavariables are context metavariables
  have htmetas : ∀ id ∈ t.metas, id.val < ctxTermCeil ctx := fun id hid =>
    le_ctxTermCeil_of_mem hfrC (by simpa [Constraint.termMetas] using hid)
  -- the keyed provenance, at the analysis bound, then weakened below the query slot
  obtain ⟨o, keys, hOutb, hnormo, hchain, hkeysb⟩ :=
    kd_keyed_of_out_law hstd hlaw hpat.kd hpat.ku htr _ hpre hKD'
  obtain ⟨j, hjlt, statej, hprej, hOmem⟩ := hOutb
  obtain ⟨p, hp, hpj, hconcl, hprule, _⟩ := fact_origin hprej hOmem
  have hconcl' : GFact.Out o ∈ (dt[p]'hp).conclusion := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms, hnormo] using hconcl
  obtain ⟨hPs, op, hopmem, hokop, hopeval⟩ :=
    out_producer_protocol_law hrules hlaw hpat.out hprule (registry.step_theory htr hp) hconcl'
  -- the chain, simulated on the output pattern
  rw [← hopeval] at hchain
  have hwfop : posWF (keyedMovesOf (Sig := Sig) axioms) op = true := by
    have h1 := List.all_eq_true.mp hwalk _ hprule
    have h2 := List.all_eq_true.mp h1 _ hopmem
    simpa using h2
  have hatomop : ∀ q ∈ collectPos (keyedMovesOf (Sig := Sig) axioms) op,
      ∀ g gargs, registry.theory.normTerm ((dt[p]'hp).valuation q.1) ≠ .func g gargs := by
    intro q hq g gargs
    have h1 := List.all_eq_true.mp hatomOK _ hprule
    have h2 := List.all_eq_true.mp h1 _ hopmem
    have h2' : ∀ a b, (a, b) ∈ collectPos (keyedMovesOf (Sig := Sig) axioms) op →
        atomic (dt[p]'hp).lawfulRule.rule a = true := by simpa using h2
    exact horacle htr p hp hprule q.1 (h2' q.1 q.2 (by simpa using hq)) g gargs
  obtain ⟨q, hqmem, hcval, hkeysval⟩ :=
    chain_collect hrules hps hflat htFresh op hwfop hatomop hchain
  have hokkeys : ∀ k ∈ q.2, ok k = true :=
    collectPos_keys_ok harg op hokop q hqmem
  have hOut' : ReachableFactBefore registry dt (iv querySlot) (GFact.Out o) :=
    ⟨j, Nat.lt_of_lt_of_le hjlt hble, statej, hprej, hOmem⟩
  have hkeys : ∀ k ∈ keys, ReachableFactBefore registry dt (iv querySlot) (GFact.KU k) :=
    fun k hk => (hkeysb k hk).mono hble
  -- does the producing rule consume the reached position as its own freshness resource?
  by_cases hflag :
      GFactPattern.Fr (.metaVar q.1) ∈ (dt[p]'hp).lawfulRule.rule.premises
  · -- gated case: the producer IS the guard step
    have hfrprem : GFact.Fr (t.eval fun m => registry.theory.normTerm (tv m)) ∈
        filterLinear (dt[p]'hp).premise := by
      refine Multiset.mem_filter.mpr ⟨?_, by simp⟩
      rw [GStep.mem_premise]
      refine ⟨.Fr (.metaVar q.1), hflag, ?_⟩
      have := hlaw.factEvalT (Sig := Sig) (dt[p]'hp).valuation
        (.Fr (GTermPattern.metaVar q.1)) (by simpa using hlaw.metaVar q.1)
      rw [registry.step_theory htr hp]
      simpa [GFactPattern.eval, hcval] using this
    have hpeq : p = iv slot :=
      fresh_consumed_unique hwf htr hfu hp hslotLen hfrprem hfrCons'
    have hRR : (dt[p]'hp).lawfulRule = R := by
      subst hpeq; exact hruleEq
    -- the composed substitution normalizes to the producer's normalized valuation
    have hcompose : ∀ id,
        registry.theory.normTerm
          ((caseSubst q.1 ((ctxPin? R slot ctx).map (·.2)) (ctxTermCeil ctx) t id).eval
            (fun id2 => if ctxTermCeil ctx ≤ id2.val
              then registry.theory.normTerm ((dt[p]'hp).valuation ⟨id2.val - ctxTermCeil ctx⟩)
              else tv id2))
        = registry.theory.normTerm ((dt[p]'hp).valuation id) := by
      intro id
      by_cases hx : id = q.1
      · subst hx
        rw [caseSubst_self]
        rw [GTermPattern.eval_congr t (tv₂ := tv)
          (fun m hm => by rw [if_neg (by have := htmetas m hm; omega)])]
        rw [hlaw.normTerm_eval tv t hokt]
        exact hcval
      · rw [caseSubst_ne hx]
        rcases hpin : ctxPin? R slot ctx with _ | ⟨F', σ⟩ <;>
          simp only [Option.map_none, Option.map_some]
        · simp only [GTermPattern.eval]
          rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
          exact registry.theory.normTerm_idempotent _
        · obtain ⟨hpremC, hpinsome⟩ := ctxPin?_mem hpin
          obtain ⟨_, _, _, hall⟩ := premisePin?_spec hpinsome
          by_cases hsome : (σ.lookup id).isSome
          · rw [if_pos hsome]
            -- the bound pattern's metas are context metas
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
            have hvmetas : ∀ m ∈ v.metas, m.val < ctxTermCeil ctx := by
              intro m hm
              have hb := List.all_eq_true.mp hall _ (lookup_mem hv)
              have hmF : m ∈ F'.metas := by
                have := List.all_eq_true.mp hb m hm
                simpa using this
              exact le_ctxTermCeil_of_mem hpremC (by simpa [Constraint.termMetas] using hmF)
            have hts : σ.toSubst id = v := by simp [Bindings.toSubst, hv]
            rw [hts, GTermPattern.eval_congr v (tv₂ := tv)
              (fun m hm => by rw [if_neg (by have := hvmetas m hm; omega)])]
            -- pin soundness at the guard step (= the producer), modulo the theory
            obtain ⟨hlen2, hmem2⟩ := henv _ hpremC
            have hmem2' : F'.evalT registry.theory tv ∈ (dt[p]'hp).premise := by
              cases hpeq
              exact hmem2
            have hokF' : okFact ok F' = true := by
              have := hpinok
              rw [pinPatternOK, hpin] at this
              exact this
            have hagree := premisePin?_agree_law hpinsome hlaw
              (hpat.prem R (by rw [← hRR]; exact hprule)) hokF' hRR
              (registry.step_theory htr hp) hmem2' id hsome
            rw [hts] at hagree
            -- `normTerm (v.eval tv) = normTerm (v.eval tvN) = normTerm (normTerm (val id))`
            rw [registry.theory.normTerm_eval_normalizeTv v tv, ← hagree,
              registry.theory.normTerm_idempotent]
          · rw [if_neg hsome]
            simp only [GTermPattern.eval]
            rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
            exact registry.theory.normTerm_idempotent _
    -- the realized case is in the list
    refine ⟨⟨"derived: extracted from the honest output",
      .Out (op.subst (caseSubst q.1 ((ctxPin? R slot ctx).map (·.2)) (ctxTermCeil ctx) t))
        :: q.2.map (fun k => .KU (k.subst
          (caseSubst q.1 ((ctxPin? R slot ctx).map (·.2)) (ctxTermCeil ctx) t)))⟩,
      ?_, ?_⟩
    · rw [freshKDCases]
      refine List.mem_flatMap.mpr ⟨(dt[p]'hp).lawfulRule, hprule, ?_⟩
      refine List.mem_flatMap.mpr ⟨.Out op, hopmem, ?_⟩
      dsimp only
      refine List.mem_filterMap.mpr ⟨q, hqmem, ?_⟩
      rw [if_pos hflag, if_pos (by rw [hRR])]
    · exact realize_case_law henv hlaw hq' hcompose hokop hokkeys hopeval hkeysval hOut' hkeys _
  · -- ungated case: the reached position is not the rule's own freshness resource
    have hcompose : ∀ id,
        registry.theory.normTerm
          ((caseSubst q.1 none (ctxTermCeil ctx) t id).eval
            (fun id2 => if ctxTermCeil ctx ≤ id2.val
              then registry.theory.normTerm ((dt[p]'hp).valuation ⟨id2.val - ctxTermCeil ctx⟩)
              else tv id2))
        = registry.theory.normTerm ((dt[p]'hp).valuation id) := by
      intro id
      by_cases hx : id = q.1
      · subst hx
        rw [caseSubst_self]
        rw [GTermPattern.eval_congr t (tv₂ := tv)
          (fun m hm => by rw [if_neg (by have := htmetas m hm; omega)])]
        rw [hlaw.normTerm_eval tv t hokt]
        exact hcval
      · rw [caseSubst_ne hx]
        dsimp only
        simp only [GTermPattern.eval]
        rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
        exact registry.theory.normTerm_idempotent _
    refine ⟨⟨"derived: received in an output",
      .Out (op.subst (caseSubst q.1 none (ctxTermCeil ctx) t))
        :: q.2.map (fun k => .KU (k.subst (caseSubst q.1 none (ctxTermCeil ctx) t)))⟩,
      ?_, ?_⟩
    · rw [freshKDCases]
      refine List.mem_flatMap.mpr ⟨(dt[p]'hp).lawfulRule, hprule, ?_⟩
      refine List.mem_flatMap.mpr ⟨.Out op, hopmem, ?_⟩
      dsimp only
      refine List.mem_filterMap.mpr ⟨q, hqmem, ?_⟩
      rw [if_neg hflag]
    · exact realize_case_law henv hlaw hq' hcompose hokop hokkeys hopeval hkeysval hOut' hkeys _

/-- **The coercion is the only source of construction knowledge for an honest nonce, at the
law level.**  `AtomicSources.honestFresh_KU_source_KD` asks the carrier to be `FreshSafe`
outright, which a carrier with destructor rules is *not* — `sdec(senc(~n,k),k)` normalizes to
a fresh atom, so MinimalPSK's folded carrier fails the flag.  The construction rules only
exist for constructors, though, and the `KU` promise already says the constructed conclusion
is read at the normalized valuation: there it is visibly `f`-headed, hence not fresh.  So the
branch dies with **no** extra hypothesis on the carrier.

`pub` is excluded by its `isConst` side condition and `gen_fresh` by freshness uniqueness;
neither mentions the theory, so those two branches are the upstream proof verbatim. -/
private theorem honestFresh_KU_source_KD_law {registry : GRuleRegistry Sig}
    (hstd : registry.Standard) (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (hkuOK : KUPatternsOK registry ok)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state) :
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
  have hstepTheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rcases ku_producer_classification hstd hrule hconcl with
      hcoerce | hpub | hgenFresh | ⟨f, hku⟩
  · -- coerce: the `KD` fact was a premise, hence available in the reachable pre-state
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = t := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : t = (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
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
  · -- kuApply: the conclusion is visibly `f`-headed at the normalized valuation
    exfalso
    have hkuConcl : (GFactPattern.KU (.func f ((List.range (Sig.funArity f)).map
        fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig)
        ∈ (dt[p]'hp).lawfulRule.rule.conclusions := by
      rw [hku]; simp [AttackerRules.kuApplyRule]
    have hokKU : okFact ok (GFactPattern.KU (.func f ((List.range (Sig.funArity f)).map
        fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig) = true := by
      simpa using hkuOK _ hrule _ (Or.inr hkuConcl)
    have hev : (GFactPattern.KU (.func f ((List.range (Sig.funArity f)).map
          fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig).evalT
          (dt[p]'hp).theory (dt[p]'hp).valuation
        = (GFactPattern.KU (.func f ((List.range (Sig.funArity f)).map
          fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig).eval
          fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
      rw [hstepTheory]
      exact hlaw.factEvalT _ _ hokKU
    rw [GStep.conclusion, hku] at hconcl
    simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, hev, GFactPattern.eval, GTermPattern.eval_func] at hconcl
    injection hconcl with ht
    rw [ht] at hfresh
    simp [GTerm.IsFresh] at hfresh

/-- **The coercion hop, at the law level.**  An honestly-fresh `KU(t)` can only come from the
`KD → KU` coercion, so the `KD`-level analysis applies one step earlier — that is what fuses
the two plan nodes into one. -/
private theorem freshKUFlat_analysis_law (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (harg : ArgClosed ok) (hpat : KeyedPatternsOK registry ok)
    (hwalk : outputsPosWalk registry axioms = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : collectAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) (hokt : ok t = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, Constraint.holds registry dt tv iv c)
    {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (hguard : honestFreshSlotRule? t ctx = some (slot, R))
    (hpinok : pinPatternOK ok R slot ctx = true)
    {querySlot : TimeMetaId} (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx) :
    ∃ sourceCase ∈ freshKDCases registry axioms t R slot ctx,
      CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  obtain ⟨hfrC, hruleC, hgfR⟩ := honestFreshSlotRule?_mem hguard
  obtain ⟨hslotLen, hfrCons⟩ := henv _ hfrC
  obtain ⟨_, hruleEq⟩ := henv _ hruleC
  obtain ⟨state, hpre, hKU⟩ := henv _ hknow
  have hstd : registry.Standard := ⟨hpayload, axioms, ps, hrules, hps, hdecon⟩
  have hfrCons' : GFact.Fr (t.eval fun m => registry.theory.normTerm (tv m)) ∈
      filterLinear (dt[iv slot]'hslotLen).premise := by
    rw [hlaw.factEvalT tv (.Fr t) (by simpa using hokt)] at hfrCons
    simpa [GFactPattern.eval] using hfrCons
  have huse : HonestFreshUse dt (t.eval fun m => registry.theory.normTerm (tv m)) :=
    ⟨iv slot, hslotLen, hfrCons', by
      rw [hruleEq]; exact AtomicSources.ne_genFresh_of_isGenFreshRule_false hgfR⟩
  have hKU' : GFact.KU (t.eval fun m => registry.theory.normTerm (tv m)) ∈ state := by
    rw [hlaw.factEvalT tv (.KU t) (by simpa using hokt)] at hKU
    simpa [GFactPattern.eval] using hKU
  obtain ⟨j, hj, statej, hprej, hKDj⟩ :=
    honestFresh_KU_source_KD_law hstd hwf htr hfu hlaw hpat.ku hpre huse hKU'
  have hKDj' : (GFactPattern.KD t).evalT registry.theory tv ∈ statej := by
    rw [hlaw.factEvalT tv (.KD t) (by simpa using hokt)]
    simpa [registry.theory.normFact_eq, GFact.mapTerms,
      hlaw.normTerm_evalN tv hokt] using hKDj
  exact freshKD_analysis_law registry axioms ps hrules hps hdecon hpayload hflat hlaw harg hpat
    hwalk atomic hatomOK horacle hwf t hokt htr hfu henv hguard hpinok
    (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
    (Nat.le_of_lt hj) hprej hKDj'

/-- **The derived atomic `KD` source.**  For an honestly-fresh query `KD(t)`, the alternatives
are computed from the registry (one case per reachable metavariable position of an output,
gated and pinned), and sound by the keyed anchoring pipeline.  Every hypothesis except the
atomicity oracle is a decidable registry check.

**Scope.**  The hypotheses delimit exactly the registries whose deconstructions are *complete*
in Tamarin's sense: every axiom flat-keyed (`hflat`), every destructor-reachable output
position an atomic metavariable (`hwfout`/`hatomOK` + the oracle).  A protocol that forwards
attacker-influenced messages into destructor-reachable output positions (a relay rule, the DH
model's signed exchange) fails `collectAtomicOK` — the territory where Tamarin itself needs
partial deconstructions and auto-generated sources lemmas, deliberately out of scope here.
At query time the refinement additionally *declines* (falls back) unless the context records
the `Fr`-consumption (`frPremise` + `ruleAt` at one slot, produced by the checker's
rule-case-split reductions) — the same guard discipline the hand-written refinements used.

The oracle is stated at the **normalized** valuation (`Anchoring.AtomicOracleNorm`): that is
what a rule's `isFresh`/`isConst` side condition actually delivers, since side conditions are
checked on the normal form.  The raw-valuation `AtomicOracle` says something about the
*recorded* valuation that no caller can discharge — a metavariable a rule flags fresh may
perfectly well be recorded as `sdec(senc(~n,k),k)`.  A genuinely syntactic consumer converts
with `Anchoring.AtomicOracleNorm.of_syntacticMatching`. -/
def derivedFreshKD (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    (hwfout : outputsPosWF registry axioms = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : collectAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) : RefinedSources registry (.KD t) where
  alternatives := fun ctx =>
    (honestFreshSlotRule? t ctx).map fun sr => freshKDCases registry axioms t sr.2 sr.1 ctx
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    rcases hguard : honestFreshSlotRule? t ctx with _ | ⟨slot, R⟩ <;> rw [hguard] at hcases
    · exact Option.noConfusion hcases
    simp only [Option.map_some, Option.some.injEq] at hcases
    subst hcases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKD⟩ := henv _ hknow
    rw [outputsPosWF, Bool.and_eq_true] at hwfout
    exact freshKD_analysis_law registry axioms ps hrules hps hdecon hpayload hflat
      (.ofSyntacticMatching hwfout.1) argClosed_trivial (keyedPatternsOK_trivial registry)
      hwfout.2 atomic hatomOK horacle hwf t rfl htr hfu henv hguard
      (pinPatternOK_trivial R slot ctx)
      (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
      (Nat.le_refl _) hpre hKD

/-- **The derived atomic `KD` source under the pattern-local gate.**  The drop-in for
`derivedFreshKD` over a carrier that is not syntactic but is argument-wise at the symbols the
derivation reads (`ArgwiseAt`, supplied for a certified rewrite theory at
`argwise := R.isOpaque`).

Two things are decided rather than assumed: the carrier-side gate on the registry
(`outputsPosWFAlong`, which asks that the four pattern families the derivation reads be built
from those symbols) and the query itself (`hokt`).  A third — the recorded premise view a
*pinned* case matches against — is context data, so it is checked at query time inside
`alternatives`: a context whose view leaves the class makes the refinement decline. -/
def derivedFreshKD_along (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hwfout : outputsPosWFAlong registry axioms argwise = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : collectAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    RefinedSources registry (.KD t) where
  alternatives := fun ctx =>
    (honestFreshSlotRule? t ctx).bind fun sr =>
      if pinPatternOK (GTermPattern.argwiseAlong argwise) sr.2 sr.1 ctx then
        some (freshKDCases registry axioms t sr.2 sr.1 ctx)
      else none
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    rcases hguard : honestFreshSlotRule? t ctx with _ | ⟨slot, R⟩ <;> rw [hguard] at hcases
    · exact Option.noConfusion hcases
    simp only [Option.bind_some] at hcases
    split at hcases
    case isFalse => exact Option.noConfusion hcases
    case isTrue hpinok =>
    simp only [Option.some.injEq] at hcases
    subst hcases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKD⟩ := henv _ hknow
    rw [outputsPosWFAlong, Bool.and_eq_true, keyedGateAlong, Bool.or_eq_true] at hwfout
    obtain ⟨hgate, hwalk⟩ := hwfout
    rcases hgate with hsyn | hkeyed
    · exact freshKD_analysis_law registry axioms ps hrules hps hdecon hpayload hflat
        (.ofSyntacticMatching hsyn) argClosed_trivial (keyedPatternsOK_trivial registry)
        hwalk atomic hatomOK horacle hwf t rfl htr hfu henv hguard
        (pinPatternOK_trivial R slot ctx)
        (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
        (Nat.le_refl _) hpre hKD
    · exact freshKD_analysis_law registry axioms ps hrules hps hdecon hpayload hflat
        hal.patternLaw (argClosed_argwiseAlong argwise)
        (keyedPatternsOK_of_keyedPatternsB hkeyed)
        hwalk atomic hatomOK horacle hwf t hokt htr hfu henv hguard hpinok
        (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
        (Nat.le_refl _) hpre hKD

/-- **The flattened atomic `KU` source.**  For an honestly-fresh `KU(t)`, the sole producer is
the `KD → KU` coercion (`honestFresh_KU_source_KD`) — so instead of the single-case hop
`[KD t]` followed by a second refinement node, the alternatives are the `KD`-level cases
**directly**.  One plan node instead of two, same leaves: Tamarin-style transitive
flattening of the knowledge chase. -/
def derivedFreshKUFlat (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    (hwfout : outputsPosWF registry axioms = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : collectAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := fun ctx =>
    (honestFreshSlotRule? t ctx).map fun sr => freshKDCases registry axioms t sr.2 sr.1 ctx
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    rcases hguard : honestFreshSlotRule? t ctx with _ | ⟨slot, R⟩ <;> rw [hguard] at hcases
    · exact Option.noConfusion hcases
    simp only [Option.map_some, Option.some.injEq] at hcases
    subst hcases
    obtain ⟨tv, iv, henv⟩ := hreal
    have hwfout' := hwfout
    rw [outputsPosWF, Bool.and_eq_true] at hwfout'
    obtain ⟨hsyn, hwalk⟩ := hwfout'
    exact freshKUFlat_analysis_law registry axioms ps hrules hps hdecon hpayload hflat
      (.ofSyntacticMatching hsyn) argClosed_trivial (keyedPatternsOK_trivial registry)
      hwalk atomic hatomOK horacle hwf t rfl
      htr hfu henv hguard (pinPatternOK_trivial R slot ctx) hknow

/-- **The flattened atomic `KU` source under the pattern-local gate** — `derivedFreshKUFlat`
over a carrier that is argument-wise at the symbols the derivation reads.  Same hypotheses as
`derivedFreshKD_along`: the coercion hop needs nothing extra of the carrier, because the `KU`
promise already makes a construction step's conclusion visibly `f`-headed
(`honestFresh_KU_source_KD_law`). -/
def derivedFreshKUFlat_along (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hwfout : outputsPosWFAlong registry axioms argwise = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : collectAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (hwf : registry.frFromFresh)
    (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    RefinedSources registry (.KU t) where
  alternatives := fun ctx =>
    (honestFreshSlotRule? t ctx).bind fun sr =>
      if pinPatternOK (GTermPattern.argwiseAlong argwise) sr.2 sr.1 ctx then
        some (freshKDCases registry axioms t sr.2 sr.1 ctx)
      else none
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    rcases hguard : honestFreshSlotRule? t ctx with _ | ⟨slot, R⟩ <;> rw [hguard] at hcases
    · exact Option.noConfusion hcases
    simp only [Option.bind_some] at hcases
    split at hcases
    case isFalse => exact Option.noConfusion hcases
    case isTrue hpinok =>
    simp only [Option.some.injEq] at hcases
    subst hcases
    obtain ⟨tv, iv, henv⟩ := hreal
    rw [outputsPosWFAlong, Bool.and_eq_true, keyedGateAlong, Bool.or_eq_true] at hwfout
    obtain ⟨hgate, hwalk⟩ := hwfout
    rcases hgate with hsyn | hkeyed
    · exact freshKUFlat_analysis_law registry axioms ps hrules hps hdecon hpayload hflat
        (.ofSyntacticMatching hsyn) argClosed_trivial (keyedPatternsOK_trivial registry)
        hwalk atomic hatomOK horacle hwf t rfl
        htr hfu henv hguard (pinPatternOK_trivial R slot ctx) hknow
    · exact freshKUFlat_analysis_law registry axioms ps hrules hps hdecon hpayload hflat
        hal.patternLaw (argClosed_argwiseAlong argwise)
        (keyedPatternsOK_of_keyedPatternsB hkeyed)
        hwalk atomic hatomOK horacle hwf t hokt
        htr hfu henv hguard hpinok hknow

/-- **The flattened anchored `KU` source, at the law level.**  The coercion hop *and* the
anchored `KD` hop are pre-composed, so `KU(f args)` splits directly into `[Out (f args)]`
(received: coerce of a `KD` that anchors to its own output) and `[KU args…]` (constructed).

Modulo a collapsing carrier the reading runs at the **normalized** valuation throughout, and
`SelfAnchored` — quantified over every valuation — applies there verbatim.  The `KU` promise is
what really bites here: over a carrier where the queried head collapses, a `KU(f …)` produced
by `kuApply g` need not decompose into the query's own arguments (think
`exp(exp(g,a),b) ↓ exp(g, a*b)`), so the `construct` branch would be unsound. -/
private theorem anchoredKUFlat_sound_law (registry : GRuleRegistry Sig)
    (hstd : registry.Standard) {ok : Sig.GTermPattern → Bool}
    (hlaw : PatternLaw registry.theory ok) (harg : ArgClosed ok)
    (hkdOK : KDPatternsOK registry ok) (hkuOK : KUPatternsOK registry ok)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hokq : ok (GTermPattern.func f args : Sig.GTermPattern) = true)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt (.func f args)) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      (some [{ description := "received (anchored, flat)",
               ingredientFacts := [.Out (.func f args)] },
             { description := "construct", ingredientFacts := args.map GFactPattern.KU }] :
        Option (List (FactSourceCase Sig))) = some cases →
    ∀ {querySlot : TimeMetaId},
      Constraint.factInState (GFactPattern.KU (.func f args)) querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [Option.some.injEq] at hcases
  subst hcases
  obtain ⟨tv, iv, henv⟩ := hreal
  have hq : querySlot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
  have hokargs : ∀ a ∈ args, ok a = true := harg f args hokq
  obtain ⟨state, hpre, hKU⟩ := henv _ hknow
  have hKU' : GFact.KU ((GTermPattern.func f args : Sig.GTermPattern).eval
      fun m => registry.theory.normTerm (tv m)) ∈ state := by
    rw [hlaw.factEvalT tv (.KU (.func f args)) (by simpa using hokq)] at hKU
    simpa [GFactPattern.eval] using hKU
  rw [GTermPattern.eval_func] at hKU'
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU'
  have hstepTheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  have hevalT : ∀ G : GFactPattern Sig, okFact ok G = true →
      G.evalT (dt[p]'hp).theory (dt[p]'hp).valuation =
        G.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
    intro G hG
    rw [hstepTheory]
    exact hlaw.factEvalT _ G hG
  rcases ku_producer_classification hstd hrule hconcl with hco | hpub | hgf | ⟨g, hku⟩
  · -- coerce: the KD it lifted anchors to its own output
    refine ⟨{ description := "received (anchored, flat)",
              ingredientFacts := [.Out (.func f args)] }, by simp, ?_⟩
    apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
    intro G hG
    simp only [List.mem_singleton] at hG
    subst G
    obtain ⟨_final, hsteps⟩ := id htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hvalEq : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) =
        GTerm.func f (args.map fun a => a.eval fun m => registry.theory.normTerm (tv m)) := by
      rw [GStep.conclusion, hco] at hconcl
      have heq : GTerm.func f (args.map fun a =>
            a.eval fun m => registry.theory.normTerm (tv m)) =
          registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          hevalT (.KU AttackerRules.x) (by simpa using hlaw.metaVar AttackerRules.x_id),
          GFactPattern.eval] using hconcl
      exact heq.symm
    have hKDstate : GFact.KD (GTerm.func f (args.map fun a =>
        a.eval fun m => registry.theory.normTerm (tv m))) ∈ state0 := by
      apply htrans.premise_avail
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hco]; simp [AttackerRules.coerce]
      · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hvalEq] using
          hevalT (.KD AttackerRules.x) (by simpa using hlaw.metaVar AttackerRules.x_id)
    obtain ⟨o, hOut, hchain⟩ := kd_extractable_of_out_law hstd hlaw hkdOK htr p hpre0 hKDstate
    have ho : o = GTerm.func f (args.map fun a =>
        a.eval fun m => registry.theory.normTerm (tv m)) := by
      have := hmax htr (fun m => registry.theory.normTerm (tv m)) p hOut
        (by simpa [GTermPattern.eval_func] using hchain)
      simpa [GTermPattern.eval_func] using this
    subst ho
    rw [hlaw.factEvalT tv (.Out (.func f args)) (by simpa using hokq)]
    simpa [GFactPattern.eval, GTermPattern.eval_func] using hOut.mono (Nat.le_of_lt hpi)
  · -- pub: a compound term is not a constant
    exact absurd (AttackerRules.pub_concludes_const hp hpub hconcl hside)
      (by simp [GTerm.IsConst])
  · -- genFresh: a compound term is not fresh
    exfalso
    have hFrPrem := AttackerRules.genFresh_consumes_fresh hp hgf hconcl
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hFrState : GFact.Fr (GTerm.func f (args.map fun a =>
        a.eval fun m => registry.theory.normTerm (tv m))) ∈ state0 :=
      htrans.premise_avail _ (Multiset.mem_filter.mp hFrPrem).1
    have hIsFresh := reachable_Fr_isFresh registry hstd.1 hpre0 hFrState
    simp [GTerm.IsFresh] at hIsFresh
  · -- kuApply: construct from the parts
    have hkuConcl : (GFactPattern.KU (.func g ((List.range (Sig.funArity g)).map
        fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig)
        ∈ (dt[p]'hp).lawfulRule.rule.conclusions := by
      rw [hku]; simp [AttackerRules.kuApplyRule]
    have hokKU : okFact ok (GFactPattern.KU (.func g ((List.range (Sig.funArity g)).map
        fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig) = true := by
      simpa using hkuOK _ hrule _ (Or.inr hkuConcl)
    refine ⟨{ description := "construct",
              ingredientFacts := args.map GFactPattern.KU }, by simp, ?_⟩
    apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
    intro G hG
    rw [List.mem_map] at hG
    obtain ⟨a, ha, rfl⟩ := hG
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    rw [GStep.conclusion, hku] at hconcl
    simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, hevalT _ hokKU, GFactPattern.eval, GTermPattern.eval_func,
      GTermPattern.eval_metaVar, List.map_map, Function.comp_def] at hconcl
    injection hconcl with hfunc
    injection hfunc with hfg hargsEq
    subst hfg
    have hmem_v : (a.eval fun m => registry.theory.normTerm (tv m)) ∈
        (List.range (Sig.funArity f)).map
          (fun i => registry.theory.normTerm ((dt[p]'hp).valuation ⟨i⟩)) := by
      rw [← hargsEq]; exact List.mem_map_of_mem ha
    rw [List.mem_map] at hmem_v
    obtain ⟨i, hi, hiEq⟩ := hmem_v
    refine ⟨p, hpi, state0, hpre0, ?_⟩
    rw [GTheory.normFact_evalT, hlaw.factEvalT tv _ (by simpa using hokargs a ha)]
    refine htrans.premise_avail _ ?_
    rw [GStep.mem_premise]
    refine ⟨.KU (.metaVar ⟨i⟩), ?_, ?_⟩
    · rw [hku]
      simp only [AttackerRules.kuApplyRule]
      exact List.mem_map_of_mem (List.mem_map_of_mem hi)
    · simpa only [GFactPattern.eval, GTermPattern.eval_metaVar, hiEq] using
        hevalT (.KU (.metaVar ⟨i⟩)) (by simpa using hlaw.metaVar ⟨i⟩)

/-- **The flattened anchored `KU` source** for a self-anchored compound term: the coercion hop
*and* the anchored `KD` hop are pre-composed, so `KU(f args)` splits directly into
`[Out (f args)]` (received: coerce of a `KD` that anchors to its own output) and
`[KU args…]` (constructed).  Two plan nodes fused away per knowledge chase. -/
def anchoredKUFlat (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (hsyn : registry.theory.syntacticMatching = true)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt (.func f args)) :
    RefinedSources registry (.KU (.func f args)) where
  alternatives := fun _ =>
    some [{ description := "received (anchored, flat)",
            ingredientFacts := [.Out (.func f args)] },
          { description := "construct",
            ingredientFacts := args.map GFactPattern.KU }]
  sound := anchoredKUFlat_sound_law registry hstd (.ofSyntacticMatching hsyn) argClosed_trivial
    (kdPatternsOK_trivial registry) (kuPatternsOK_trivial registry) f args rfl hmax

/-- **The flattened anchored `KU` source under the pattern-local gate** — the drop-in for
`anchoredKUFlat` over a carrier that is not syntactic but is argument-wise at the symbols the
derivation reads.  The gate is `DerivedSources.derivedGateAlong` at the query `KU(f args)`:
exactly the `KD` and `KU` patterns of the registry plus the query itself. -/
def anchoredKUFlat_along (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hgate : derivedGateAlong registry argwise (.KU (.func f args)) = true)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt (.func f args)) :
    RefinedSources registry (.KU (.func f args)) where
  alternatives := fun _ =>
    some [{ description := "received (anchored, flat)",
            ingredientFacts := [.Out (.func f args)] },
          { description := "construct",
            ingredientFacts := args.map GFactPattern.KU }]
  sound := by
    rw [derivedGateAlong, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hgate
    rcases hgate with hsyn | ⟨⟨hkd, hku⟩, hokq⟩
    · exact anchoredKUFlat_sound_law registry hstd (.ofSyntacticMatching hsyn)
        argClosed_trivial (kdPatternsOK_trivial registry) (kuPatternsOK_trivial registry)
        f args rfl hmax
    · exact anchoredKUFlat_sound_law registry hstd hal.patternLaw
        (argClosed_argwiseAlong argwise) (kdPatternsOK_of_kdPatternsB hkd)
        (kuPatternsOK_of_kuPatternsB hku) f args (by simpa using hokq) hmax

end TamaleanCore.DerivedSources.Keyed
