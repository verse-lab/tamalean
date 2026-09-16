import TamaleanCore.Sources
import TamaleanCore.RawSources
import TamaleanCore.Constraint
import TamaleanCore.Origination
import TamaleanCore.Deduction

/-!
# Derived source refinement (the "prove once, instantiate per protocol" theorem)

For a **standard** registry (the default attacker rules plus protocol rules that do not
themselves conclude `KU`/`KD`) and a **compound** attacker fact `F = KU/KD (func …)`,
this **derives** the `RefinedSources` alternatives from the message-deduction structure —
`coerce`/`construct` for `KU`, `received`/`deconstruct` for `KD`.  The single generic
theorem `derivedAlternatives_sound` discharges `RefinedSources.sound` for *every* such
fact, so the structured (ciphertext-shaped) refinements a protocol would otherwise write
by hand are obtained for free.

## Why compound-only, and why a standard registry

* **Compound only.**  For `t = func f args`, the producers `pub` (needs a *constant*) and
  `genFresh` (needs a *fresh atom* `Fr t`) are structurally impossible, so `KU(func …)`
  can only arise by `coerce` or by `construct` (`kuApply`).  For an **atomic** `t` (a
  nonce), `pub`/`genFresh` are genuine and excluding them needs a context-dependent
  honest-freshness argument (`FreshUnique` + which honest rule consumes the `Fr`) that is
  inherently protocol-specific — so atomic facts return `none` and fall back to a
  user-written `SourceRefinement` (e.g. `honestFreshKU/KD`).  This is the composability
  middle-ground: built-in machinery for the structured facts, manual lemmas only for the
  atomic ones.

* **Standard registry.**  For an arbitrary registry a rogue protocol rule could itself
  conclude `KU(senc …)`, so the producer classification below would be false.
  `GRuleRegistry.Standard` pins the registry to `defaultAttackerRules ++ protocolRules`
  with the protocol rules concluding no attacker facts.

Not to be confused with Tamarin's **auto-sources** (automatic *sources-lemma generation*,
proved by induction to resolve partial deconstructions): that is deliberately out of scope.

The theorem is fully proved: `KU` reduces to coerce/construct (pub/genFresh excluded
structurally on a compound term); `KD` reduces to received (`irecv`) or deconstruct
(`kdApply`), the latter matched back to a `deconstructionRules` entry and realized by
extending the trace valuation onto freshly-shifted carrier/key metavariables.
-/

namespace TamaleanCore.DerivedSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.RawSources

variable {Sig : GProtocolSignature}

/-! ## Subterm anchoring foundation

Every term the attacker deconstructs is a **subterm of a received output** — because a
deconstruction rule's rhs occurs in its carrier (`GRewriteRule.valid`), so each `KD` step
extracts a subterm.  This is the semantic content behind Tamarin's output-anchored sources,
and the basis for pruning the `KD` deconstruct cases below. -/

/-- `sub` occurs as a subterm of the ground term `t`. -/
inductive _root_.TamaleanCore.GTerm.IsSubterm {TSig : GTermSignature} :
    GTerm TSig → GTerm TSig → Prop
  | refl (t : GTerm TSig) : GTerm.IsSubterm t t
  | func {sub : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)} {a : GTerm TSig}
      (ha : a ∈ args) (h : GTerm.IsSubterm sub a) : GTerm.IsSubterm sub (.func f args)

theorem _root_.TamaleanCore.GTerm.IsSubterm.trans {TSig : GTermSignature}
    {a b c : GTerm TSig} (h1 : GTerm.IsSubterm a b) (h2 : GTerm.IsSubterm b c) :
    GTerm.IsSubterm a c := by
  induction h2 with
  | refl => exact h1
  | func ha _ ih => exact .func ha ih

/-- **Freshness is structural.**  A compound term is never a subterm of a fresh atom —
`GTerm.fresh` has no arguments to recurse into.  This is the ground-term (dependent-type)
form of the sort information: a bare-variable output that is fresh cannot contain a compound,
with no separate predicate needed. -/
theorem _root_.TamaleanCore.GTerm.IsSubterm.not_fresh {TSig : GTermSignature}
    {f : TSig.FunSym} {args : List (GTerm TSig)} {n : Nat} :
    ¬ GTerm.IsSubterm (.func f args) (.fresh n) := by
  intro h; cases h

/-- Dually, a compound is never a subterm of a constant. -/
theorem _root_.TamaleanCore.GTerm.IsSubterm.not_const {TSig : GTermSignature}
    {f : TSig.FunSym} {args : List (GTerm TSig)} {c : String} :
    ¬ GTerm.IsSubterm (.func f args) (.const c) := by
  intro h; cases h

/-- A compound term is a subterm only of a compound term (the leaf cases of the self-anchoring
induction): if `func …` is a subterm of `o`, then `o` is itself a `func`. -/
theorem _root_.TamaleanCore.GTerm.IsSubterm.compound_of {TSig : GTermSignature}
    {f : TSig.FunSym} {args : List (GTerm TSig)} {o : GTerm TSig}
    (h : GTerm.IsSubterm (.func f args) o) : ∃ g oargs, o = .func g oargs := by
  cases o with
  | fresh n => exact absurd h GTerm.IsSubterm.not_fresh
  | const c => exact absurd h GTerm.IsSubterm.not_const
  | func g oargs => exact ⟨g, oargs, rfl⟩

/-- Evaluating preserves the pattern subterm relation: if `sub` syntactically occurs in
`carrier`, then `sub.eval` is a subterm of `carrier.eval`. -/
theorem eval_isSubterm_of_occursIn {TSig : GTermSignature} (tv : TermValuation TSig)
    {sub : GTermPattern TSig} :
    ∀ carrier : GTermPattern TSig, GTermPattern.occursIn sub carrier = true →
      GTerm.IsSubterm (sub.eval tv) (carrier.eval tv) := by
  intro carrier
  induction carrier using GTermPattern.inductionOn with
  | metaVar id => intro h; simp only [GTermPattern.occursIn, decide_eq_true_eq] at h; rw [h]; exact .refl _
  | concrete t => intro h; simp only [GTermPattern.occursIn, decide_eq_true_eq] at h; rw [h]; exact .refl _
  | func f args ih =>
      intro h
      rw [GTermPattern.occursIn] at h
      rcases Bool.or_eq_true .. ▸ h with heq | hlist
      · simp only [decide_eq_true_eq] at heq; rw [heq]; exact .refl _
      · -- sub occurs in one of the args
        have : ∃ a ∈ args, GTermPattern.occursIn sub a = true := by
          clear h ih
          induction args with
          | nil => simp [GTermPattern.occursInList] at hlist
          | cons a as ihl =>
              rw [GTermPattern.occursInList] at hlist
              rcases Bool.or_eq_true .. ▸ hlist with ha | has
              · exact ⟨a, List.mem_cons_self .., ha⟩
              · obtain ⟨a', ha', h'⟩ := ihl has; exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
        obtain ⟨a, ha, hocc⟩ := this
        rw [GTermPattern.eval_func]
        exact .func (List.mem_map_of_mem ha) (ih a ha hocc)

/-! ## Standard registries -/

/-- A protocol rule concludes no attacker (`KU`/`KD`) fact — a decidable Bool check. -/
def protoConcludesNoAttacker (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.conclusions.all fun fp => match fp with
    | .KU _ => false | .KD _ => false | _ => true

/-- A destructor axiom is well-formed for deconstruction — a decidable Bool check: it has a
**single carrier** (its rhs occurs in exactly one argument) and a **variable rhs**. -/
def axiomDeconWF (ax : GLawfulRewriteRule Sig.toGTermSignature) : Bool :=
  decide ((ax.rule.args.filter (ax.rule.rhs.occursIn ·)).length = 1) &&
    (match ax.rule.rhs with | .metaVar _ => true | _ => false)

/-- A **standard** registry: the default attacker rules for some rewrite axioms, followed
by protocol rules that conclude no `KU`/`KD` fact directly, with well-formed destructor
axioms.  This is what lets us classify the producers of an attacker fact (any `KU`-producer
is `coerce`/`pub`/`genFresh`/`kuApply`; any `KD`-producer is `irecv`/`kdApply`).

The conditions are **decidable** — `by decide` discharges `Standard` for any concrete
registry of the `defaultAttackerRules ++ ps` shape. -/
def _root_.TamaleanCore.GRuleRegistry.Standard (registry : GRuleRegistry Sig) : Prop :=
  registry.freshPayloadCheck = true ∧
  ∃ (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)),
    registry.rules = defaultAttackerRules Sig axioms ++ ps ∧
    ps.all protoConcludesNoAttacker = true ∧
    axioms.all axiomDeconWF = true

/-- `protoConcludesNoAttacker` rules out `KU` conclusions (Bool → Prop). -/
theorem noKU_of_all {ps : List (GLawfulProtocolRule Sig)}
    (h : ps.all protoConcludesNoAttacker = true) :
    ∀ R ∈ ps, ∀ t : Sig.GTermPattern, GFactPattern.KU t ∉ R.rule.conclusions := by
  intro R hR t hmem
  have h1 : protoConcludesNoAttacker R = true := List.all_eq_true.mp h R hR
  rw [protoConcludesNoAttacker] at h1
  have h2 := List.all_eq_true.mp h1 (GFactPattern.KU t) hmem
  simp at h2

/-- `protoConcludesNoAttacker` rules out `KD` conclusions (Bool → Prop). -/
theorem noKD_of_all {ps : List (GLawfulProtocolRule Sig)}
    (h : ps.all protoConcludesNoAttacker = true) :
    ∀ R ∈ ps, ∀ t : Sig.GTermPattern, GFactPattern.KD t ∉ R.rule.conclusions := by
  intro R hR t hmem
  have h1 : protoConcludesNoAttacker R = true := List.all_eq_true.mp h R hR
  rw [protoConcludesNoAttacker] at h1
  have h2 := List.all_eq_true.mp h1 (GFactPattern.KD t) hmem
  simp at h2

/-- `axiomDeconWF` yields the single-carrier + variable-rhs Prop facts (Bool → Prop). -/
private theorem deconWF_of_all {axms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    (h : axms.all axiomDeconWF = true) :
    ∀ ax ∈ axms, (ax.rule.args.filter (ax.rule.rhs.occursIn ·)).length = 1 ∧
      ∃ id : TermMetaId, ax.rule.rhs = GTermPattern.metaVar id := by
  intro ax hax
  have h1 : axiomDeconWF ax = true := List.all_eq_true.mp h ax hax
  rw [axiomDeconWF, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hlen, hvar⟩ := h1
  refine ⟨hlen, ?_⟩
  cases hr : ax.rule.rhs with
  | metaVar id => exact ⟨id, rfl⟩
  | concrete c => rw [hr] at hvar; simp at hvar
  | func g a => rw [hr] at hvar; simp at hvar

/-! ## Producer classification for a standard registry -/

/-- In a standard registry, any step concluding a `KU` fact fired one of the fixed
construction rules: `coerce`, `pub`, `genFresh`, or some `kuApply f`.  (Protocol rules
conclude no `KU`; the other attacker rules conclude `Fr`/`In`/`KD`/nothing.) -/
theorem ku_producer_classification {registry : GRuleRegistry Sig}
    (hstd : registry.Standard) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KU t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.coerce Sig ∨
    step.lawfulRule = AttackerRules.pub Sig ∨
    step.lawfulRule = AttackerRules.genFresh Sig ∨
    ∃ f, step.lawfulRule.rule = AttackerRules.kuApplyRule Sig f := by
  obtain ⟨_, axioms, ps, hrules, hnoKUKD, _⟩ := hstd
  have hnoKU := noKU_of_all hnoKUKD
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.KU p := by
    cases fp with
    | KU p => exact ⟨p, rfl⟩
    | In _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | Out _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | Fr _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | KD _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | ProtoFact _ _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hAtt | hPs
  · rw [defaultAttackerRules] at hAtt
    rw [List.mem_append, List.mem_append] at hAtt
    rcases hAtt with (hBase | hKu) | hKd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with h | h | h | h | h | h | h
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.fr])
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.isend])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.irecv])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.iequality])
    · rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _hg⟩, _, hgeq⟩ := hKu
      exact Or.inr (Or.inr (Or.inr ⟨g, by rw [← hgeq]⟩))
    · rw [AttackerRules.kdApplyRules, List.mem_map] at hKd
      obtain ⟨ax, _, haxeq⟩ := hKd
      exact absurd (haxeq ▸ hfpmem)
        (by simp [AttackerRules.kdApply, AttackerRules.kdApplyRule])
  · exact absurd hfpmem (hnoKU _ hPs p)

/-- In a standard registry, any step concluding a `KD` fact fired `irecv` (network
receipt) or some `kdApply ρ` (deconstruction).  (Protocol rules conclude no `KD`; the
other attacker rules conclude `Fr`/`KU`/`In`/nothing.) -/
theorem kd_producer_classification {registry : GRuleRegistry Sig}
    (hstd : registry.Standard) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KD t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.irecv Sig ∨
    ∃ ρ, step.lawfulRule.rule = AttackerRules.kdApplyRule Sig ρ ∧
      (ρ.args.filter (ρ.rhs.occursIn ·)).length = 1 ∧
      ∃ id : TermMetaId, ρ.rhs = GTermPattern.metaVar id := by
  obtain ⟨_, axioms, ps, hrules, hnoKUKD, hdeconB⟩ := hstd
  have hnoKD := noKD_of_all hnoKUKD
  have hdecon := deconWF_of_all hdeconB
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.KD p := by
    cases fp with
    | KD p => exact ⟨p, rfl⟩
    | In _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | Out _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | Fr _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | KU _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
    | ProtoFact _ _ => simp [GFactPattern.evalT, GTheory.normFact_eq,
        GFact.mapTerms, GFactPattern.eval] at hfpeval
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hAtt | hPs
  · rw [defaultAttackerRules] at hAtt
    rw [List.mem_append, List.mem_append] at hAtt
    rcases hAtt with (hBase | hKu) | hKd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with h | h | h | h | h | h | h
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.fr])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.coerce])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.pub])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.genFresh])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.isend])
      · exact Or.inl h
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.iequality])
    · rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _⟩, _, hgeq⟩ := hKu
      exact absurd (hgeq ▸ hfpmem) (by simp [AttackerRules.kuApplyRule])
    · rw [AttackerRules.kdApplyRules, List.mem_map] at hKd
      obtain ⟨ax, hax_mem, haxeq⟩ := hKd
      obtain ⟨hcarrier, hvar⟩ := hdecon ax hax_mem
      exact Or.inr ⟨ax.rule, by rw [← haxeq]; rfl, hcarrier, hvar⟩
  · exact absurd hfpmem (hnoKD _ hPs p)

/-! ## Extractability: the attacker's deconstruction chain

`IsSubterm` is too coarse to anchor outputs precisely.  What the attacker can actually reach
inside a received message is the *deconstruction chain*: each step must match a destruction
rule's **carrier** (the unique argument its rhs occurs in).  A subterm sitting anywhere else
— a hash argument, or an encryption **key** — is a subterm but is not extractable, because no
destructor's carrier exposes it.  This is Tamarin's deconstruction-chain notion, and it is
what the hand-written ciphertext refinements really argue by. -/

/-- **One attacker deconstruction step.**  `child` is what some registered destruction rule
`kd_ρ` extracts from `parent`: `ρ`'s carrier matches `parent`, and `child` is the
corresponding instance of `ρ`'s rhs. -/
def ExtractStep (registry : GRuleRegistry Sig) (parent child : Sig.GTerm) : Prop :=
  ∃ (ρ : GRewriteRule Sig.toGTermSignature) (carrier : Sig.GTermPattern)
    (tv : Sig.TermValuation),
    (∃ lr ∈ registry.rules, lr.rule = AttackerRules.kdApplyRule Sig ρ) ∧
    ρ.args.filter (ρ.rhs.occursIn ·) = [carrier] ∧
    parent = carrier.eval tv ∧ child = ρ.rhs.eval tv

/-- **The deconstruction chain.**  `Extractable registry o c`: the attacker can reach `c`
from `o` by a finite sequence of deconstruction steps.  Steps are appended at the *tail*,
which is the direction the anchoring induction extends the chain. -/
inductive Extractable (registry : GRuleRegistry Sig) : Sig.GTerm → Sig.GTerm → Prop
  | refl (t : Sig.GTerm) : Extractable registry t t
  | step {o mid child : Sig.GTerm} (rest : Extractable registry o mid)
      (h : ExtractStep registry mid child) : Extractable registry o child

/-- One deconstruction step lands on a subterm: the rhs occurs in the carrier, so extraction
refines containment. -/
theorem ExtractStep.isSubterm {registry : GRuleRegistry Sig} {parent child : Sig.GTerm}
    (h : ExtractStep registry parent child) : GTerm.IsSubterm child parent := by
  obtain ⟨ρ, carrier, tv, _, hfilter, hparent, hchild⟩ := h
  have hocc : ρ.rhs.occursIn carrier = true := by
    have hm : carrier ∈ ρ.args.filter (ρ.rhs.occursIn ·) := by rw [hfilter]; simp
    exact (List.mem_filter.mp hm).2
  rw [hparent, hchild]
  exact eval_isSubterm_of_occursIn tv carrier hocc

/-- **Extraction refines containment.**  Everything the attacker can deconstruct out of `o`
is a subterm of `o` — so the coarse anchoring lemma follows from the precise one. -/
theorem Extractable.isSubterm {registry : GRuleRegistry Sig} {o c : Sig.GTerm}
    (h : Extractable registry o c) : GTerm.IsSubterm c o := by
  induction h with
  | refl => exact .refl _
  | step _ hstep ih => exact GTerm.IsSubterm.trans hstep.isSubterm ih

/-- **Peel the chain from the front.**  Either nothing was extracted, or a first step leaves
`o` and the rest of the chain continues from there.  This is the form a self-anchoring proof
wants: it case-splits on what the attacker can do to the output *itself*. -/
theorem Extractable.head_cases {registry : GRuleRegistry Sig} {o c : Sig.GTerm}
    (h : Extractable registry o c) :
    c = o ∨ ∃ mid, ExtractStep registry o mid ∧ Extractable registry mid c := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hstep ih =>
      rcases ih with rfl | ⟨m, hom, hchain⟩
      · exact Or.inr ⟨_, hstep, .refl _⟩
      · exact Or.inr ⟨m, hom, hchain.step hstep⟩

/-- A generated `kdApply` rule only ever has `KD`/`KU` premises. -/
private theorem kdApplyRule_premise_shape {ρ : GRewriteRule Sig.toGTermSignature}
    {fp : GFactPattern Sig} (h : fp ∈ (AttackerRules.kdApplyRule Sig ρ).premises) :
    (∃ a, fp = .KD a) ∨ (∃ a, fp = .KU a) := by
  simp only [AttackerRules.kdApplyRule, List.mem_map] at h
  obtain ⟨a, _, rfl⟩ := h
  by_cases hocc : ρ.rhs.occursIn a
  · exact Or.inl ⟨a, by simp [hocc]⟩
  · exact Or.inr ⟨a, by simp [hocc]⟩

/-- The premise list of a generated `kdApply` rule determines its arguments. -/
theorem kdPrem_map_inj {r : Sig.GTermPattern} :
    ∀ {l₁ l₂ : List Sig.GTermPattern},
      l₁.map (fun a => if r.occursIn a then GFactPattern.KD a else .KU a) =
        l₂.map (fun a => if r.occursIn a then GFactPattern.KD a else .KU a) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h; cases l₂ with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih => intro l₂ h; cases l₂ with
    | nil => simp at h
    | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨hhd, htl⟩ := h
        refine congrArg₂ _ ?_ (ih htl)
        by_cases ha : r.occursIn a <;> by_cases hb : r.occursIn b <;>
          simp [ha, hb] at hhd <;> simp [hhd]

/-- **Extraction steps come from the declared rewrite axioms.**  In a standard registry the
only rules that conclude `KD` from a `KD` premise are the generated `kdApply` rules, so every
extraction step is one destructor axiom in action: its carrier matched the parent, and the
child is the corresponding instance of its rhs.  Case-splitting on the (concrete, finite)
axiom list is how a protocol discharges `SelfAnchored`. -/
theorem ExtractStep.axiom_inversion {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    {parent child : Sig.GTerm} (h : ExtractStep registry parent child) :
    ∃ ax ∈ axioms, ∃ carrier : Sig.GTermPattern, ∃ tv : Sig.TermValuation,
      ax.rule.args.filter (ax.rule.rhs.occursIn ·) = [carrier] ∧
      parent = carrier.eval tv ∧ child = ax.rule.rhs.eval tv := by
  obtain ⟨ρ, carrier, tv, ⟨lr, hmem, heq⟩, hfilter, hparent, hchild⟩ := h
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hAtt | hPs
  · rw [defaultAttackerRules, List.mem_append, List.mem_append] at hAtt
    rcases hAtt with (hBase | hKu) | hKd
    · -- the seven signature-independent rules: none of them is a `kdApply`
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
      · -- `irecv` also concludes `KD`; it is separated by its `Out` premise
        have hprem : (GFactPattern.Out (AttackerRules.x)) ∈
            (AttackerRules.kdApplyRule Sig ρ).premises := by
          rw [← heq, hr]; simp [AttackerRules.irecv]
        rcases kdApplyRule_premise_shape hprem with ⟨a, ha⟩ | ⟨a, ha⟩ <;> simp at ha
      · exact absurd (congrArg GProtocolRule.conclusions (hr ▸ heq))
          (by simp [AttackerRules.iequality, AttackerRules.kdApplyRule])
    · -- construction rules conclude `KU`
      rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _⟩, _, hgeq⟩ := hKu
      exact absurd (congrArg GProtocolRule.conclusions (hgeq ▸ heq))
        (by simp [AttackerRules.kuApplyRule, AttackerRules.kdApplyRule])
    · -- the real case: `lr` is the `kdApply` of one axiom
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
      exact ⟨ax, hax, carrier, tv, by rw [hargs, hrhs]; exact hfilter, hparent,
        by rw [hrhs]; exact hchild⟩
  · -- protocol rules conclude no `KD` at all
    have hno := noKD_of_all hps lr hPs ρ.rhs
    exact absurd (by rw [heq]; simp [AttackerRules.kdApplyRule]) hno

/-! ## Output anchoring: every reachable `KD` term is extractable from a received `Out` -/

/-- **The anchoring lemma.**  In a standard registry, whenever `KD(c)` is reachable there is
an output `Out(o)` reachable strictly before it from which `c` is **extractable**.  By strong
induction on trace position: `irecv` gives `o = c` directly; `kdApply` appends one extraction
step to the chain that, by induction, already reaches its carrier from an earlier output. -/
theorem kd_extractable_of_out {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (hsyn : registry.theory.syntacticMatching = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
    ∀ {c : Sig.GTerm}, GFact.KD c ∈ s →
      ∃ o, ReachableFactBefore registry dt i (GFact.Out o) ∧ Extractable registry o c := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro s hpre c hc
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hc
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hstepSyn : (dt[p]'hp).theory.syntacticMatching = true := by
      rw [registry.step_theory ⟨_final, hsteps⟩ hp]
      exact hsyn
    have hevalT (F : GFactPattern Sig) :
        F.evalT (dt[p]'hp).theory (dt[p]'hp).valuation =
          F.eval (dt[p]'hp).valuation :=
      GFactPattern.evalT_eq_eval_of_syntacticMatching _ hstepSyn F _
    rcases kd_producer_classification hstd hrule hconcl with hirecv | ⟨ρ, hkd, hcarrier, hvar⟩
    · -- irecv: KD(c) came from Out(c)
      have hval : (dt[p]'hp).valuation ⟨0⟩ = c := by
        rw [GStep.conclusion, hirecv] at hconcl
        have heq : c = (dt[p]'hp).valuation ⟨0⟩ := by
          simpa [AttackerRules.irecv, AttackerRules.x, AttackerRules.x_id,
            hevalT, GFactPattern.eval]
            using hconcl
        exact heq.symm
      have hOutPrem : GFact.Out c ∈ (dt[p]'hp).premise := by
        rw [GStep.mem_premise]
        refine ⟨.Out AttackerRules.x, ?_, ?_⟩
        · rw [hirecv]; simp [AttackerRules.irecv]
        · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hval] using
            (hevalT (.Out AttackerRules.x))
      exact ⟨c, ⟨p, hpi, state0, hpre0, by
        simpa [registry.theory.normFact_eq_self_of_syntacticMatching hsyn] using
          htrans.premise_avail _ hOutPrem⟩, .refl _⟩
    · -- kdApply: KD(c) came from KD(carrier), and `c` is one extraction step off the carrier
      obtain ⟨carrier, hfilter⟩ : ∃ a, ρ.args.filter (ρ.rhs.occursIn ·) = [a] := by
        rcases hh : ρ.args.filter (ρ.rhs.occursIn ·) with _ | ⟨a, _ | _⟩
        · rw [hh] at hcarrier; simp at hcarrier
        · exact ⟨a, rfl⟩
        · rw [hh] at hcarrier; simp at hcarrier
      have hcin : carrier ∈ ρ.args ∧ ρ.rhs.occursIn carrier = true := by
        have hm : carrier ∈ ρ.args.filter (ρ.rhs.occursIn ·) := by rw [hfilter]; simp
        simpa [List.mem_filter] using hm
      have hc_eq : c = ρ.rhs.eval (dt[p]'hp).valuation := by
        rw [GStep.conclusion, hkd] at hconcl
        simpa [AttackerRules.kdApplyRule, hevalT, GFactPattern.eval] using hconcl
      have hKDcarrier : GFact.KD (carrier.eval (dt[p]'hp).valuation) ∈ state0 := by
        apply htrans.premise_avail
        rw [GStep.mem_premise, hkd]
        refine ⟨.KD carrier, ?_, hevalT (.KD carrier)⟩
        simp only [AttackerRules.kdApplyRule, List.mem_map]
        exact ⟨carrier, hcin.1, by rw [if_pos hcin.2]⟩
      obtain ⟨o, hOut, hchain⟩ := ih p hpi hpre0 hKDcarrier
      refine ⟨o, ?_, ?_⟩
      · obtain ⟨j, hj, hj_reach⟩ := hOut
        exact ⟨j, Nat.lt_trans hj hpi, hj_reach⟩
      · exact hchain.step ⟨ρ, carrier, (dt[p]'hp).valuation,
          ⟨(dt[p]'hp).lawfulRule, hrule, hkd⟩, hfilter, rfl, hc_eq⟩

/-- The coarse anchoring lemma, as a corollary: extraction refines containment. -/
theorem kd_subterm_of_out {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (hsyn : registry.theory.syntacticMatching = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {c : Sig.GTerm} (hc : GFact.KD c ∈ s) :
    ∃ o, ReachableFactBefore registry dt i (GFact.Out o) ∧ GTerm.IsSubterm c o := by
  obtain ⟨o, hOut, hchain⟩ := kd_extractable_of_out hstd hsyn htr i hpre hc
  exact ⟨o, hOut, hchain.isSubterm⟩

/-! ## Output-anchored (Tamarin-precise) received refinement -/

/-- `t` is **self-anchored** among `dt`'s reachable outputs: no reachable output *exposes*
it (any reachable `Out(o)` from which `t` is extractable has `o = t`).  This is exactly what
Tamarin's sources establish.

Note the relation is `Extractable`, not `IsSubterm`: a term may well occur inside a reachable
output and still be self-anchored, as long as no destructor chain reaches it — the standard case
being an occurrence under a hash, or in an encryption **key** position.  With plain
containment this predicate would be unusable on realistic protocols (any output that carries
an attacker-supplied component would defeat it). -/
def SelfAnchored (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) (t : Sig.GTermPattern) : Prop :=
  ∀ (tv : Sig.TermValuation) (b : Nat) {o : Sig.GTerm},
    ReachableFactBefore registry dt b (GFact.Out o) → Extractable registry o (t.eval tv) →
      o = t.eval tv

/-- **The anchored (Tamarin-precise) `KD` refinement.**  For a **self-anchored** output `t`, `KD(t)`
is sourced by `[Out t]` alone — no deconstruct branches at all.  Sound via the anchoring lemma:
`KD(t)` traces to some `Out(o)` exposing `t`, and self-anchoring forces `o = t`.  This is the lean,
terminating source that matches Tamarin (and the hand-written ciphertext refinements). -/
theorem anchoredReceived_sound (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (hsyn : registry.theory.syntacticMatching = true)
    (t : Sig.GTermPattern) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique → SelfAnchored registry dt t →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      (some [{ description := "received (anchored)", ingredientFacts := [.Out t] }] :
        Option (List (FactSourceCase Sig))) = some cases →
    ∀ {querySlot : TimeMetaId}, Constraint.factInState (.KD t) querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  intro dt htr _hfu hmax ctx cases hcases querySlot hknow hreal
  simp only [Option.some.injEq] at hcases; subst cases
  obtain ⟨tv, iv, henv⟩ := hreal
  obtain ⟨state, hpre, hKD⟩ := henv _ hknow
  rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn] at hKD
  obtain ⟨o, hOut, hchain⟩ := kd_extractable_of_out hstd hsyn htr (iv querySlot) hpre hKD
  have ho : o = t.eval tv := hmax tv (iv querySlot) hOut hchain
  subst ho
  refine ⟨{ description := "received (anchored)", ingredientFacts := [.Out t] }, by simp, ?_⟩
  apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
    (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
  intro G hG
  simp only [List.mem_singleton] at hG
  subst G
  simpa [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn,
    GFactPattern.eval] using hOut

/-! ## The derived alternatives (data) — compound facts only -/

/-- Does the attacker fact `F` ground (finite deconstruction), so the derived refinement
is meaningful?  Only then do we attach it (else `refined = none`, so the search's
`hasRefinement` gate declines to chase and reports `missingSource` rather than looping). -/
def factGrounds (registry : GRuleRegistry Sig) : GFactPattern Sig → Bool
  | .KU t => kuGrounds registry (kdKnowledge registry) defaultFuel t
  | .KD t => coerceable (kdKnowledge registry) t
  | _ => false

/-- The one-step message-deduction alternatives for a **compound** attacker fact.  Atomic
`KU`/`KD` (a bare metavariable or constant) returns `none` — pub/genFresh cannot be
generically excluded there, so those fall back to a user refinement. -/
def derivedAlternatives (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match F with
  | .KU (.func f args) =>
      -- coerce from KD, or construct from the parts.  We always list `construct`; for a
      -- destructor-headed term it is a spurious branch that soundness never selects (the
      -- real producer is `coerce`), so completeness of the case list is unaffected.
      let t : Sig.GTermPattern := .func f args
      some [{ description := "coerce", ingredientFacts := [.KD t] },
            { description := "construct", ingredientFacts := args.map GFactPattern.KU }]
  | .KD (.func f args) =>
      -- received directly, or deconstructed via one deconstruction rule.  For soundness of
      -- the one-step obligation we must list *every* matching deconstruction (no pruning),
      -- and the parts of a rule's carrier/keys not pinned by matching `rhs` against `t`
      -- (e.g. the decryption key) become **fresh** metavariables — allocated by shifting
      -- the rule's metavariables above `ctxTermCeil ctx` — so the realize can extend the
      -- valuation to the producer's actual carrier without clashing with `ctx`.
      let t : Sig.GTermPattern := .func f args
      let ceil := ctxTermCeil ctx
      let receivedCase : FactSourceCase Sig := { description := "received", ingredientFacts := [.Out t] }
      let deconCases : List (FactSourceCase Sig) :=
        (deconstructionRules registry).filterMap fun r =>
          let shift : TermMetaId → Sig.GTermPattern := fun id => .metaVar ⟨id.val + ceil⟩
          match matchTermPat (r.rhs.subst shift) t [] with
          | some σ =>
              some { description := "deconstruct",
                     ingredientFacts :=
                       .KD ((r.carrier.subst shift).subst σ.toSubst) ::
                         r.keys.map (fun k => .KU ((k.subst shift).subst σ.toSubst)) }
          | none => none
      some (receivedCase :: deconCases)
  | _ => none   -- atomic / non-attacker facts: no refinement, fall back to rawSources

/-! ## The generic soundness theorem -/

/-- **The prove-once theorem.**  For a standard registry and a compound attacker fact `F`,
the derived alternatives satisfy the `RefinedSources.sound` obligation: whenever a realised
context holds `F` at `querySlot`, one derived source case's ingredient facts are all
reachable strictly before it, so materializing that case keeps the context realised. -/
theorem derivedAlternatives_sound (registry : GRuleRegistry Sig)
    (hstd : registry.Standard) (hsyn : registry.theory.syntacticMatching = true)
    (F : GFactPattern Sig) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      derivedAlternatives registry F ctx = some cases →
      ∀ {querySlot : TimeMetaId}, Constraint.factInState F querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  intro dt htr hfu ctx cases hcases querySlot hknowledge hreal
  have hfresh : registry.freshPayloadCheck = true := hstd.1
  obtain ⟨tv, iv, henv⟩ := hreal
  have hq : querySlot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hknowledge (by simp [Constraint.timeMetas])
  cases F with
  | KU tq =>
    cases tq with
    | func f args =>
      simp only [derivedAlternatives, Option.some.injEq] at hcases
      subst cases
      obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
      rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn] at hKU
      simp only [GFactPattern.eval, GTermPattern.eval_func] at hKU
      obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
      have hstepSyn : (dt[p]'hp).theory.syntacticMatching = true := by
        rw [registry.step_theory htr hp]
        exact hsyn
      have hevalT (F : GFactPattern Sig) :
          F.evalT (dt[p]'hp).theory (dt[p]'hp).valuation =
            F.eval (dt[p]'hp).valuation :=
        GFactPattern.evalT_eq_eval_of_syntacticMatching _ hstepSyn F _
      rcases ku_producer_classification hstd hrule hconcl with hco | hpub | hgf | ⟨g, hku⟩
      · -- coerce: KD(func …) reachable
        refine ⟨{ description := "coerce", ingredientFacts := [.KD (.func f args)] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        have hvalEq : (dt[p]'hp).valuation ⟨0⟩ =
            GTerm.func f (args.map (fun a => a.eval tv)) := by
          rw [GStep.conclusion, hco] at hconcl
          have heq : GTerm.func f (args.map (fun a => a.eval tv)) =
              (dt[p]'hp).valuation ⟨0⟩ := by
            simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
              hevalT, GFactPattern.eval] using hconcl
          exact heq.symm
        have hKDPrem : GFact.KD (GTerm.func f (args.map (fun a => a.eval tv))) ∈
            (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.KD AttackerRules.x, ?_, ?_⟩
          · rw [hco]; simp [AttackerRules.coerce]
          · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hvalEq]
              using hevalT (.KD AttackerRules.x)
        simp only [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn,
          GFactPattern.eval, GTermPattern.eval_func]
        exact ⟨p, hpi, state0, hpre0, by
          simpa [registry.theory.normFact_eq_self_of_syntacticMatching hsyn] using
            htrans.premise_avail _ hKDPrem⟩
      · -- pub: a compound term is not a constant
        exact absurd (AttackerRules.pub_concludes_const hp hpub hconcl hside)
          (by simp [GTerm.IsConst])
      · -- genFresh: a compound term is not fresh
        exfalso
        have hFrPrem := AttackerRules.genFresh_consumes_fresh hp hgf hconcl
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        have hFrState : GFact.Fr (GTerm.func f (args.map (fun a => a.eval tv))) ∈ state0 :=
          htrans.premise_avail _ (Multiset.mem_filter.mp hFrPrem).1
        have hIsFresh := reachable_Fr_isFresh registry hfresh hpre0 hFrState
        simp [GTerm.IsFresh] at hIsFresh
      · -- kuApply: construct from the parts
        refine ⟨{ description := "construct", ingredientFacts := args.map GFactPattern.KU },
          by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
        intro G hG
        rw [List.mem_map] at hG
        obtain ⟨a, ha, rfl⟩ := hG
        rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn]
        simp only [GFactPattern.eval]
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        rw [GStep.conclusion, hku] at hconcl
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, hevalT, GFactPattern.eval, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_map, Function.comp_def] at hconcl
        injection hconcl with hfunc
        injection hfunc with hfg hargsEq
        subst hfg
        have hmem_v : a.eval tv ∈ (List.range (Sig.funArity f)).map
            (fun i => (dt[p]'hp).valuation ⟨i⟩) := by
          rw [← hargsEq]; exact List.mem_map_of_mem ha
        rw [List.mem_map] at hmem_v
        obtain ⟨i, hi, hiEq⟩ := hmem_v
        refine ⟨p, hpi, state0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise]
        refine ⟨.KU (.metaVar ⟨i⟩), ?_, ?_⟩
        · rw [hku]
          simp only [AttackerRules.kuApplyRule]
          exact List.mem_map_of_mem (List.mem_map_of_mem hi)
        · simpa only [GFactPattern.eval, GTermPattern.eval_metaVar, hiEq,
            registry.theory.normFact_eq_self_of_syntacticMatching hsyn] using
            hevalT (.KU (.metaVar ⟨i⟩))
    | metaVar _ => simp [derivedAlternatives] at hcases
    | concrete _ => simp [derivedAlternatives] at hcases
  | KD tq =>
    cases tq with
    | func f args =>
      simp only [derivedAlternatives, Option.some.injEq] at hcases
      subst cases
      obtain ⟨state, hpre, hKD⟩ := henv _ hknowledge
      rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn] at hKD
      simp only [GFactPattern.eval, GTermPattern.eval_func] at hKD
      obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKD
      have hstepSyn : (dt[p]'hp).theory.syntacticMatching = true := by
        rw [registry.step_theory htr hp]
        exact hsyn
      have hevalT (F : GFactPattern Sig) :
          F.evalT (dt[p]'hp).theory (dt[p]'hp).valuation =
            F.eval (dt[p]'hp).valuation :=
        GFactPattern.evalT_eq_eval_of_syntacticMatching _ hstepSyn F _
      rcases kd_producer_classification hstd hrule hconcl with hirecv | ⟨ρ, hkd, hcarrier, hvar⟩
      · -- irecv: received directly from the network
        refine ⟨{ description := "received", ingredientFacts := [.Out (.func f args)] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        have hvalEq : (dt[p]'hp).valuation ⟨0⟩ =
            GTerm.func f (args.map (fun a => a.eval tv)) := by
          rw [GStep.conclusion, hirecv] at hconcl
          have heq : GTerm.func f (args.map (fun a => a.eval tv)) =
              (dt[p]'hp).valuation ⟨0⟩ := by
            simpa [AttackerRules.irecv, AttackerRules.x, AttackerRules.x_id,
              hevalT, GFactPattern.eval] using hconcl
          exact heq.symm
        have hOutPrem : GFact.Out (GTerm.func f (args.map (fun a => a.eval tv))) ∈
            (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.Out AttackerRules.x, ?_, ?_⟩
          · rw [hirecv]; simp [AttackerRules.irecv]
          · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hvalEq]
              using hevalT (.Out AttackerRules.x)
        simp only [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn,
          GFactPattern.eval, GTermPattern.eval_func]
        exact ⟨p, hpi, state0, hpre0, by
          simpa [registry.theory.normFact_eq_self_of_syntacticMatching hsyn] using
            htrans.premise_avail _ hOutPrem⟩
      · -- kdApply: deconstruction from a single-carrier, variable-rhs destructor.
        obtain ⟨rid, hrhs⟩ := hvar
        obtain ⟨carrier, hfilter⟩ : ∃ a, ρ.args.filter (ρ.rhs.occursIn ·) = [a] := by
          rcases h : ρ.args.filter (ρ.rhs.occursIn ·) with _ | ⟨a, _ | _⟩
          · rw [h] at hcarrier; simp at hcarrier
          · exact ⟨a, rfl⟩
          · rw [h] at hcarrier; simp at hcarrier
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        set ceil := ctxTermCeil ctx with hceildef
        set val := (dt[p]'hp).valuation with hvaldef
        set tv' : Sig.TermValuation :=
          fun id => if ceil ≤ id.val then val ⟨id.val - ceil⟩ else tv id with htv'def
        -- (A) the producer's rhs valuation is the query term
        have hridEq : val rid = GTerm.func f (args.map (fun a => a.eval tv)) := by
          have hc := hconcl
          rw [GStep.conclusion, hkd] at hc
          simp only [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hstepSyn] at hc
          have heq : GTerm.func f (args.map (fun a => a.eval tv)) = val rid := by
            simpa [AttackerRules.kdApplyRule, hrhs, GFactPattern.eval, GTermPattern.eval_metaVar]
              using hc
          exact heq.symm
        -- the query term's metavariables live below `ceil`, so `tv'` agrees with `tv` there
        have htEval : (GTermPattern.func f args : Sig.GTermPattern).eval tv' =
            GTerm.func f (args.map (fun a => a.eval tv)) := by
          have h1 : (GTermPattern.func f args : Sig.GTermPattern).eval tv' =
              (GTermPattern.func f args : Sig.GTermPattern).eval tv :=
            GTermPattern.eval_congr _ (fun id hid => by
              have : id.val < ceil :=
                le_ctxTermCeil_of_mem hknowledge (by
                  simpa [Constraint.termMetas, GFactPattern.metas] using hid)
              simp only [htv'def]; rw [if_neg (by omega)])
          rw [h1, GTermPattern.eval_func]
        -- (B) `shift` composed with the match substitution `θ`, evaluated at `tv'`,
        -- recovers evaluation at the producer's valuation.
        set shift : TermMetaId → Sig.GTermPattern := fun id => .metaVar ⟨id.val + ceil⟩ with hshiftdef
        set θ : TermMetaId → Sig.GTermPattern :=
          Bindings.toSubst [(⟨rid.val + ceil⟩, (GTermPattern.func f args : Sig.GTermPattern))]
          with hθdef
        have hθ_rid : θ ⟨rid.val + ceil⟩ = (GTermPattern.func f args : Sig.GTermPattern) := by
          simp [hθdef, Bindings.toSubst, Bindings.lookup]
        have hθ_other : ∀ j : TermMetaId, j ≠ ⟨rid.val + ceil⟩ → θ j = GTermPattern.metaVar j := by
          intro j hj
          simp [hθdef, Bindings.toSubst, Bindings.lookup, Ne.symm hj]
        have hcompose : ∀ id : TermMetaId, ((shift id).subst θ).eval tv' = val id := by
          intro id
          simp only [hshiftdef, GTermPattern.subst_metaVar]
          by_cases hir : id = rid
          · subst hir; rw [hθ_rid, htEval, hridEq]
          · have hjne : (⟨id.val + ceil⟩ : TermMetaId) ≠ ⟨rid.val + ceil⟩ := by
              intro h; apply hir
              have hv : id.val = rid.val := by simpa using congrArg TermMetaId.val h
              cases id; cases rid; simp_all
            rw [hθ_other _ hjne, GTermPattern.eval_metaVar]
            show tv' ⟨id.val + ceil⟩ = val id
            simp only [htv'def]
            rw [if_pos (Nat.le_add_left ceil id.val)]
            simp [Nat.add_sub_cancel]
        have hbridge : ∀ x : Sig.GTermPattern, ((x.subst shift).subst θ).eval tv' = x.eval val := by
          intro x
          rw [GTermPattern.eval_subst, GTermPattern.eval_subst]
          exact GTermPattern.eval_congr x (fun id _ => by
            have h := hcompose id; rwa [GTermPattern.eval_subst] at h)
        -- (C) the parsed DeconRule for this rule is in deconstructionRules
        have hfmKD : ∀ (l : List (Sig.GTermPattern)) (P : Sig.GTermPattern → Bool),
            l.filterMap (fun a => if P a then some a else none) = l.filter P := by
          intro l P; induction l with
          | nil => rfl
          | cons a as ih => cases h : P a <;> simp [h, ih]
        have hfmKU : ∀ (l : List (Sig.GTermPattern)) (P : Sig.GTermPattern → Bool),
            l.filterMap (fun a => if P a then none else some a) = l.filter (fun a => !P a) := by
          intro l P; induction l with
          | nil => rfl
          | cons a as ih => cases h : P a <;> simp [h, ih]
        have hrmem : ({ carrier := carrier,
                        keys := ρ.args.filter (fun a => !ρ.rhs.occursIn a),
                        rhs := ρ.rhs } : DeconRule Sig)
            ∈ deconstructionRules registry := by
          rw [deconstructionRules, List.mem_filterMap]
          refine ⟨(dt[p]'hp).lawfulRule, hrule, ?_⟩
          rw [hkd]
          simp only [AttackerRules.kdApplyRule, List.filterMap_map, Function.comp_def]
          rw [List.filterMap_congr (l := ρ.args)
                (g := fun x => if ρ.rhs.occursIn x then some x else none)
                (fun x _ => by cases h : ρ.rhs.occursIn x <;> simp [h]), hfmKD]
          rw [List.filterMap_congr (l := ρ.args)
                (g := fun x => if ρ.rhs.occursIn x then none else some x)
                (fun x _ => by cases h : ρ.rhs.occursIn x <;> simp [h]), hfmKU]
          rw [hfilter]
        -- (D) the producer's premises: KD(carrier) and KU(each key)
        have hcarrierPrem : GFact.KD (carrier.eval val) ∈ (dt[p]'hp).premise := by
          have hcin : carrier ∈ ρ.args ∧ ρ.rhs.occursIn carrier = true := by
            have hm : carrier ∈ ρ.args.filter (ρ.rhs.occursIn ·) := by rw [hfilter]; simp
            simpa [List.mem_filter] using hm
          rw [GStep.mem_premise, hkd]
          refine ⟨.KD carrier, ?_, ?_⟩
          simp only [AttackerRules.kdApplyRule, List.mem_map]
          exact ⟨carrier, hcin.1, by rw [if_pos hcin.2]⟩
          simpa [GFactPattern.eval, hvaldef] using hevalT (.KD carrier)
        have hkeyPrem : ∀ k ∈ ρ.args.filter (fun a => !ρ.rhs.occursIn a),
            GFact.KU (k.eval val) ∈ (dt[p]'hp).premise := by
          intro k hk
          have hkin : k ∈ ρ.args ∧ ρ.rhs.occursIn k = false := by
            simpa [List.mem_filter] using hk
          rw [GStep.mem_premise, hkd]
          refine ⟨.KU k, ?_, ?_⟩
          simp only [AttackerRules.kdApplyRule, List.mem_map]
          exact ⟨k, hkin.1, by rw [if_neg (by simp [hkin.2])]⟩
          simpa [GFactPattern.eval, hvaldef] using hevalT (.KU k)
        -- (E) the matching deconstruct case is present in deconCases, and is realized
        refine ⟨{ description := "deconstruct",
                  ingredientFacts :=
                    .KD ((carrier.subst shift).subst θ) ::
                      (ρ.args.filter (fun a => !ρ.rhs.occursIn a)).map
                        (fun k => .KU ((k.subst shift).subst θ)) },
          List.mem_cons_of_mem _ (List.mem_filterMap.mpr
            ⟨{ carrier := carrier, keys := ρ.args.filter (fun a => !ρ.rhs.occursIn a), rhs := ρ.rhs },
             hrmem, ?_⟩), ?_⟩
        · -- the deconstruct case is exactly what the derived alternatives emit for this rule
          simp only [hrhs, hshiftdef, GTermPattern.subst_metaVar]
          rfl
        · refine FactSourceCase.realized_of_reachable _ tv iv henv hq tv' ?_ ?_
          · intro c hc id hid
            simp only [htv'def]
            rw [if_neg (by have := le_ctxTermCeil_of_mem hc hid; omega)]
          · intro F hF
            simp only [List.mem_cons, List.mem_map] at hF
            rcases hF with rfl | ⟨k, hk, rfl⟩
            · exact ⟨p, hpi, state0, hpre0, by
                simpa [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn,
                  registry.theory.normFact_eq_self_of_syntacticMatching hsyn,
                  GFactPattern.eval, hbridge carrier] using
                    htrans.premise_avail _ hcarrierPrem⟩
            · exact ⟨p, hpi, state0, hpre0, by
                simpa [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn,
                  registry.theory.normFact_eq_self_of_syntacticMatching hsyn,
                  GFactPattern.eval, hbridge k] using
                    htrans.premise_avail _ (hkeyPrem k hk)⟩
    | metaVar _ => simp [derivedAlternatives] at hcases
    | concrete _ => simp [derivedAlternatives] at hcases
  | In _ => simp [derivedAlternatives] at hcases
  | Out _ => simp [derivedAlternatives] at hcases
  | Fr _ => simp [derivedAlternatives] at hcases
  | ProtoFact _ _ => simp [derivedAlternatives] at hcases

/-! ## Packaging + per-fact composability -/

/-- The derived refinement for `F` under a standard registry. -/
def derivedRefinement (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (hsyn : registry.theory.syntacticMatching = true)
    (F : GFactPattern Sig) : RefinedSources registry F where
  alternatives := derivedAlternatives registry F
  sound := derivedAlternatives_sound registry hstd hsyn F

/-- Derived sources for `F`: the `rawSources` covering, refined **only when `F` grounds**
(otherwise `refined = none`, so `hasRefinement` stays false and the fact is flagged, not
chased into a loop). -/
def derivedSources (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (F : GFactPattern Sig) : Sources registry F :=
  if hsyn : registry.theory.syntacticMatching = true then
    if factGrounds registry F then
      { registry.rawSources F with refined := some (derivedRefinement registry hstd hsyn F) }
    else
      registry.rawSources F
  else
    registry.rawSources F

/-- Source resolution with the derived refinement as a **middle fallback**: a matching
user refinement wins; else the derived one (where the fact grounds); else raw sources.
So manual `SourceRefinement`s are needed only for atomic / open-chain facts. -/
def resolveSourcesDerived (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) : Sources registry F :=
  match (registry.resolveSources refs F).refined with
  | some _ => registry.resolveSources refs F   -- a user refinement matched
  | none => derivedSources registry hstd F      -- else use the derived refinement

end TamaleanCore.DerivedSources
