import TamaleanCore.Proof.Sources.SourceSets
import TamaleanCore.Proof.Sources.RawSources
import TamaleanCore.Proof.Constraints.Constraint
import TamaleanCore.Normalized.Origination
import TamaleanCore.Proof.Sources.Deduction
import TamaleanCore.Theory.RTheory

/-!
# Derived source refinement (the "prove once, instantiate per protocol" theorem)

For a **standard** registry (the default attacker rules plus protocol rules that do not
themselves conclude `KU`/`KD`) and a **compound** attacker fact `F = KU/KD (func …)`,
this **derives** the `RefinedSources` alternatives from the message-deduction structure —
`coerce`/`construct` for `KU`, `received`/`deconstruct` for `KD`.  The single generic
theorem `derivedAlternatives_sound` discharges `RefinedSources.Sound` for *every* such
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
structurally on a compound term); `KD` reduces to received (`irecv`) or deconstruct (a
destruction rule of an axiom, read through its shape, `DeconShape`), the latter matched back to
a `deconstructionRules` entry and realized by extending the trace valuation onto
freshly-shifted carrier/key metavariables.
-/

namespace TamaleanCore

/-! ## `argwiseAlong`: the pattern-local carrier check

`t.argwiseAlong argwise` holds iff every function symbol occurring in `t` — inside a
`.concrete` subterm too — satisfies `argwise`; metavariables and both kinds of atom pass.
Decidable by `decide`.  It is the pattern side of the pattern-local anchoring gate
(`DerivedSources.anchoredGateAlong`): where `constructorOnly` asks "no destructor anywhere",
this asks "nothing but symbols the carrier is argument-wise at". -/

namespace GTerm

variable {TSig : GTermSignature}

mutual

/-- Every function symbol in the ground term satisfies `argwise`; atoms pass. -/
def argwiseAlong (argwise : TSig.FunSym → Bool) : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => argwise f && argwiseAlongList argwise args

def argwiseAlongList (argwise : TSig.FunSym → Bool) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => argwiseAlong argwise t && argwiseAlongList argwise ts

end

@[simp] theorem argwiseAlongList_eq (argwise : TSig.FunSym → Bool) (ts : List (GTerm TSig)) :
    argwiseAlongList argwise ts = ts.all (argwiseAlong argwise) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [argwiseAlongList, ih]

@[simp] theorem argwiseAlong_fresh (argwise : TSig.FunSym → Bool) (n : Nat) :
    (fresh (TSig := TSig) n).argwiseAlong argwise = true := rfl

@[simp] theorem argwiseAlong_const (argwise : TSig.FunSym → Bool) (s : String) :
    (const (TSig := TSig) s).argwiseAlong argwise = true := rfl

@[simp] theorem argwiseAlong_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTerm TSig)) :
    (func f args).argwiseAlong argwise = (argwise f && args.all (argwiseAlong argwise)) := by
  rw [show (func f args).argwiseAlong argwise
        = (argwise f && argwiseAlongList argwise args) from rfl,
      argwiseAlongList_eq]

/-- **Admitting every symbol makes the check vacuous.**  This is the precise sense in which
the pattern-local route subsumes the deleted identity-normalizing flag: at a carrier whose
`argwise` is `fun _ => true` — the free theory — every pattern passes, so a gate reading the
carrier's own `argwise` is never narrower than that flag's short-circuit was. -/
theorem argwiseAlong_all : ∀ t : GTerm TSig, t.argwiseAlong (fun _ => true) = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const c => rfl
  | func f args ih =>
      rw [GTerm.argwiseAlong_func, Bool.and_eq_true, List.all_eq_true]
      exact ⟨rfl, fun a ha => ih a ha⟩

end GTerm

namespace GTermPattern

variable {TSig : GTermSignature}

mutual

/-- Every function symbol in the pattern — inside `.concrete` subterms too — satisfies
`argwise`; metavariables and atoms pass. -/
def argwiseAlong (argwise : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => t.argwiseAlong argwise
  | .func f args => argwise f && argwiseAlongList argwise args

def argwiseAlongList (argwise : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => argwiseAlong argwise p && argwiseAlongList argwise ps

end

@[simp] theorem argwiseAlongList_eq (argwise : TSig.FunSym → Bool)
    (ps : List (GTermPattern TSig)) :
    argwiseAlongList argwise ps = ps.all (argwiseAlong argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [argwiseAlongList, ih]

@[simp] theorem argwiseAlong_metaVar (argwise : TSig.FunSym → Bool) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).argwiseAlong argwise = true := rfl

@[simp] theorem argwiseAlong_concrete (argwise : TSig.FunSym → Bool) (t : GTerm TSig) :
    (concrete t).argwiseAlong argwise = t.argwiseAlong argwise := rfl

@[simp] theorem argwiseAlong_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).argwiseAlong argwise = (argwise f && args.all (argwiseAlong argwise)) := by
  rw [show (func f args).argwiseAlong argwise
        = (argwise f && argwiseAlongList argwise args) from rfl,
      argwiseAlongList_eq]

/-- The class is closed under taking arguments: what a `construct` branch needs, since it reads
the query's arguments off the producing step. -/
theorem argwiseAlong_of_mem (argwise : TSig.FunSym → Bool) {f : TSig.FunSym}
    {args : List (GTermPattern TSig)}
    (h : (func f args).argwiseAlong argwise = true) :
    ∀ a ∈ args, a.argwiseAlong argwise = true := by
  rw [argwiseAlong_func, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

end GTermPattern

end TamaleanCore

namespace TamaleanCore.DerivedSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.RawSources

variable {Sig : GProtocolSignature}

/-! ## Subterm anchoring foundation

Every term the attacker deconstructs is a **subterm of a received output** — because a
deconstruction rule's rhs occurs in its carrier (`GRewriteRule.valid`), so each `KD` step
extracts a subterm.  This is the semantic content behind Tamarin's output-anchored sources,
and the basis for pruning the `KD` deconstruct cases below. -/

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

/-- A **standard registry over the theory symbols `thys`**: the default attacker rules for
some rewrite axioms and the theory-deconstruction rules for `thys`
(`AttackerRules.kdTheoryRules`), followed by protocol rules that conclude no `KU`/`KD` fact
directly, with well-formed destructor axioms.  The `KU` producers are the same for every
`thys` (`coerce`/`pub`/`genFresh`/`kuApply`, see `ku_producer_classification`); the `KD`
producers are `irecv`, the destruction rules of the axioms (`kd_producer_classification_with`)
and, when `thys ≠ []`, the theory-deconstruction rules.

Decidable for a concrete registry — `⟨by decide, _, _, _, rfl, by decide, by decide⟩`, or
`by decide` outright. -/
def _root_.TamaleanCore.GRuleRegistry.StandardWith (registry : GRuleRegistry Sig)
    (thys : List Sig.FunSym) : Prop :=
  registry.freshPayloadCheck = true ∧
  ∃ (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)),
    registry.rules = defaultAttackerRules Sig axioms thys ++ ps ∧
    ps.all protoConcludesNoAttacker = true ∧
    axioms.all axiomDeconWF = true

/-- A **standard** registry: the default attacker rules for some rewrite axioms, **without
theory-deconstruction rules**, followed by protocol rules that conclude no `KU`/`KD` fact
directly, with well-formed destructor axioms.  This is what lets us classify the producers
of an attacker fact (any `KU`-producer is `coerce`/`pub`/`genFresh`/`kuApply`; any
`KD`-producer is `irecv` or a destruction rule of an axiom).

It is `StandardWith registry []`: every free-algebra registry is standard, a registry over an
equational builtin (whose theory symbols generate `kdTheory` rules) is `StandardWith` its
symbols instead.  The anchoring, keyed-extraction and derived-source layers — which read
every `KD` fact as a deconstruction of an output — are stated for `Standard` registries:
over a theory, `KD x^y` can be *built* by `d_exp`, and those layers' conclusions are false.

The conditions are **decidable** — `by decide` discharges `Standard` for any concrete
registry of the `defaultAttackerRules ++ ps` shape. -/
def _root_.TamaleanCore.GRuleRegistry.Standard (registry : GRuleRegistry Sig) : Prop :=
  registry.StandardWith []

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

/-! ## The shape of a deconstruction rule -/

/-- The term of a `KD` fact pattern. -/
def kdArg : GFactPattern Sig → Option Sig.GTermPattern
  | .KD c => some c
  | .In _ | .Out _ | .Fr _ | .KU _ | .ProtoFact _ _ => none

/-- The term of a `KU` fact pattern. -/
def kuArg : GFactPattern Sig → Option Sig.GTermPattern
  | .KU k => some k
  | .In _ | .Out _ | .Fr _ | .KD _ | .ProtoFact _ _ => none

/-- `r` is the deconstruction rule `[KD carrier, KU keys…] --> [KD rhs]`, whatever the order of
its premises: its one conclusion is `KD rhs`, its one `KD` premise is `carrier`, and its `KU`
premises are `keys`.  Every destruction rule the attacker has is of this shape
(`deconShape_kdApplyRule`, `deconShape_kdRule`), and the shape is all the layers below read off
a destruction step. -/
def DeconShape (r : GProtocolRule Sig) (carrier : Sig.GTermPattern)
    (keys : List Sig.GTermPattern) (rhs : Sig.GTermPattern) : Prop :=
  r.conclusions = [.KD rhs] ∧ r.premises.filterMap kdArg = [carrier] ∧
    r.premises.filterMap kuArg = keys

namespace DeconShape

variable {r : GProtocolRule Sig} {carrier rhs : Sig.GTermPattern}
  {keys : List Sig.GTermPattern}

theorem carrier_mem (h : DeconShape r carrier keys rhs) :
    GFactPattern.KD carrier ∈ r.premises := by
  have hc : carrier ∈ r.premises.filterMap kdArg := by rw [h.2.1]; simp
  obtain ⟨fp, hfp, hfc⟩ := List.mem_filterMap.mp hc
  cases fp <;> simp [kdArg] at hfc
  subst hfc
  exact hfp

theorem key_mem (h : DeconShape r carrier keys rhs) {k : Sig.GTermPattern} (hk : k ∈ keys) :
    GFactPattern.KU k ∈ r.premises := by
  rw [← h.2.2] at hk
  obtain ⟨fp, hfp, hfk⟩ := List.mem_filterMap.mp hk
  cases fp <;> simp [kuArg] at hfk
  subst hfk
  exact hfp

theorem rhs_mem (h : DeconShape r carrier keys rhs) : GFactPattern.KD rhs ∈ r.conclusions := by
  rw [h.1]; simp

/-- The registry's own reading of its deconstruction rules (`RawSources.deconstructionRules`)
finds exactly this carrier, these keys and this rhs. -/
theorem mem_deconstructionRules {registry : GRuleRegistry Sig} {lr : GLawfulProtocolRule Sig}
    (hlr : lr ∈ registry.rules) (h : DeconShape lr.rule carrier keys rhs) :
    ({ carrier, keys, rhs } : DeconRule Sig) ∈ deconstructionRules registry := by
  rw [deconstructionRules, List.mem_filterMap]
  refine ⟨lr, hlr, ?_⟩
  rw [h.1]
  dsimp only
  split
  · rename_i c hc
    have hcc : [c] = [carrier] := by
      rw [← hc, ← h.2.1]
      exact List.filterMap_congr fun fp _ => by cases fp <;> rfl
    simp only [List.cons.injEq, and_true] at hcc
    subst hcc
    simp only [Option.some.injEq, DeconRule.mk.injEq, true_and, and_true]
    rw [← h.2.2]
    exact List.filterMap_congr fun fp _ => by cases fp <;> rfl
  · rename_i hne
    exact absurd (by rw [← h.2.1]; exact List.filterMap_congr fun fp _ => by cases fp <;> rfl)
      (hne carrier)

end DeconShape

/-- The `KD` premises of `kdApplyRule ρ` are the arguments its rhs occurs in. -/
theorem kdApplyRule_kdArgs (ρ : GRewriteRule Sig.toGTermSignature) :
    (AttackerRules.kdApplyRule Sig ρ).premises.filterMap kdArg =
      ρ.args.filter (ρ.rhs.occursIn ·) := by
  simp only [AttackerRules.kdApplyRule]
  induction ρ.args with
  | nil => rfl
  | cons a as ih =>
      rw [List.map_cons, List.filterMap_cons, List.filter_cons]
      by_cases h : ρ.rhs.occursIn a = true
      · simp [h, kdArg, ih]
      · simp [h, kdArg, ih]

/-- The `KU` premises of `kdApplyRule ρ` are the arguments its rhs does not occur in. -/
theorem kdApplyRule_kuArgs (ρ : GRewriteRule Sig.toGTermSignature) :
    (AttackerRules.kdApplyRule Sig ρ).premises.filterMap kuArg =
      ρ.args.filter (fun a => !ρ.rhs.occursIn a) := by
  simp only [AttackerRules.kdApplyRule]
  induction ρ.args with
  | nil => rfl
  | cons a as ih =>
      rw [List.map_cons, List.filterMap_cons, List.filter_cons]
      by_cases h : ρ.rhs.occursIn a = true
      · simp [h, kuArg, ih]
      · simp [h, kuArg, ih]

/-- The outermost destruction rule of a single-carrier axiom has the shape, its keys the other
arguments. -/
theorem deconShape_kdApplyRule {ρ : GRewriteRule Sig.toGTermSignature} {carrier : Sig.GTermPattern}
    (hfilter : ρ.args.filter (ρ.rhs.occursIn ·) = [carrier]) :
    DeconShape (AttackerRules.kdApplyRule Sig ρ) carrier
      (ρ.args.filter (fun a => !ρ.rhs.occursIn a)) ρ.rhs :=
  ⟨rfl, by rw [kdApplyRule_kdArgs, hfilter], kdApplyRule_kuArgs ρ⟩

/-- A destruction rule below the root has the shape. -/
theorem deconShape_kdRule (rhs : Sig.GTermPattern) (d : AttackerRules.Destruction Sig) :
    DeconShape (AttackerRules.kdRule Sig rhs d) d.carrier d.keys rhs := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [AttackerRules.kdRule, List.filterMap_cons, kdArg, List.filterMap_map]
    simp [Function.comp_def, kdArg]
  · simp only [AttackerRules.kdRule, List.filterMap_cons, kuArg, List.filterMap_map]
    simp [Function.comp_def, kuArg]

/-- **Every destruction rule of an axiom with a variable rhs has the shape**, its carrier
containing the rhs: `kdApplyRule` for the axiom's one carrier, or a `kdRule` further down. -/
theorem kdRulesOf_deconShape {ax : GLawfulRewriteRule Sig.toGTermSignature} {rid : TermMetaId}
    (hrid : ax.rule.rhs = .metaVar rid) {lr : GLawfulProtocolRule Sig}
    (hlr : lr ∈ AttackerRules.kdRulesOf Sig ax) :
    ∃ carrier keys, DeconShape lr.rule carrier keys ax.rule.rhs ∧
      ax.rule.rhs.occursIn carrier = true := by
  rcases AttackerRules.mem_kdRulesOf Sig hlr with ⟨htop, rfl⟩ | ⟨d, hd, hr, -⟩
  · -- a variable rhs is not ground, so the outermost rule has one carrier
    rw [AttackerRules.kdApplyTop, hrid] at htop
    simp only [GTermPattern.metas_metaVar, List.isEmpty_cons, Bool.false_or] at htop
    rw [← hrid] at htop
    split at htop
    · rename_i c hc
      refine ⟨c, _, deconShape_kdApplyRule hc, ?_⟩
      have hm : c ∈ ax.rule.args.filter (ax.rule.rhs.occursIn ·) := by rw [hc]; simp
      exact (List.mem_filter.mp hm).2
    · simp at htop
  · rw [hr]
    exact ⟨d.carrier, d.keys, deconShape_kdRule _ d,
      (AttackerRules.pathDestructions_spec Sig (Q := fun _ => True) (fun _ _ _ _ _ => trivial)
        (fun _ _ => trivial) hd).1⟩

/-! ## Producer classification for a standard registry -/

/-- In a standard registry, any step concluding a `KU` fact fired one of the fixed
construction rules: `coerce`, `pub`, `genFresh`, or some `kuApply f`.  (Protocol rules
conclude no `KU`; the other attacker rules conclude `Fr`/`In`/`KD`/nothing.)  This holds
over any theory symbols: the theory-deconstruction rules conclude `KD`. -/
theorem ku_producer_classification {registry : GRuleRegistry Sig} {thys : List Sig.FunSym}
    (hstd : registry.StandardWith thys) {step : GStep Sig}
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
    rw [List.mem_append, List.mem_append, List.mem_append] at hAtt
    rcases hAtt with ((hBase | hKu) | hKd) | hKdT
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
    · obtain ⟨ax, -, hax⟩ := AttackerRules.mem_kdApplyRules Sig hKd
      rw [AttackerRules.kdRulesOf_conclusions Sig hax] at hfpmem
      simp at hfpmem
    · obtain ⟨f, -, -, i, -, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hKdT
      exact absurd (hr ▸ hfpmem) (by simp [AttackerRules.kdTheoryRule])
  · exact absurd hfpmem (hnoKU _ hPs p)

/-- Over a registry that is standard for the theory symbols `thys`, any step concluding a
`KD` fact fired `irecv` (network receipt), a destruction rule of one of the axioms — of the
shape `[KD carrier, KU keys…] --> [KD ?rid]` with the rhs in the carrier — or the
theory-deconstruction rule of some `f ∈ thys` at some position `i` (`d_exp`, `d_xor`, …).
(Protocol rules conclude no `KD`; the other attacker rules conclude `Fr`/`KU`/`In`/nothing.) -/
theorem kd_producer_classification_with {registry : GRuleRegistry Sig} {thys : List Sig.FunSym}
    (hstd : registry.StandardWith thys) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KD t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.irecv Sig ∨
    (∃ (carrier : Sig.GTermPattern) (keys : List Sig.GTermPattern) (rid : TermMetaId),
      DeconShape step.lawfulRule.rule carrier keys (.metaVar rid) ∧
      (GTermPattern.metaVar rid : Sig.GTermPattern).occursIn carrier = true) ∨
    ∃ f ∈ thys, Sig.isDestructor f = false ∧ ∃ i < Sig.funArity f,
      step.lawfulRule.rule = AttackerRules.kdTheoryRule Sig f i := by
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
    rw [List.mem_append, List.mem_append, List.mem_append] at hAtt
    rcases hAtt with ((hBase | hKu) | hKd) | hKdT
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
    · obtain ⟨ax, hax_mem, hlr⟩ := AttackerRules.mem_kdApplyRules Sig hKd
      obtain ⟨-, rid, hrid⟩ := hdecon ax hax_mem
      obtain ⟨carrier, keys, hshape, hocc⟩ := kdRulesOf_deconShape hrid hlr
      rw [hrid] at hshape hocc
      exact Or.inr (Or.inl ⟨carrier, keys, rid, hshape, hocc⟩)
    · obtain ⟨f, hf, hnd, i, hi, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hKdT
      exact Or.inr (Or.inr ⟨f, hf, hnd, i, hi, hr⟩)
  · exact absurd hfpmem (hnoKD _ hPs p)

/-- In a standard registry, any step concluding a `KD` fact fired `irecv` (network
receipt) or a destruction rule `[KD carrier, KU keys…] --> [KD ?rid]` with the rhs in the
carrier.  (Protocol rules conclude no `KD`; the other attacker rules conclude
`Fr`/`KU`/`In`/nothing.)  This is where "no theory rules" is used: a `Standard` registry has
no theory-deconstruction rule. -/
theorem kd_producer_classification {registry : GRuleRegistry Sig}
    (hstd : registry.Standard) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KD t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.irecv Sig ∨
    ∃ (carrier : Sig.GTermPattern) (keys : List Sig.GTermPattern) (rid : TermMetaId),
      DeconShape step.lawfulRule.rule carrier keys (.metaVar rid) ∧
      (GTermPattern.metaVar rid : Sig.GTermPattern).occursIn carrier = true :=
  (kd_producer_classification_with hstd hmem hC).imp_right fun h =>
    h.resolve_right (by simp)

/-! ## Extractability: the attacker's deconstruction chain

`IsSubterm` is too coarse to anchor outputs precisely.  What the attacker can actually reach
inside a received message is the *deconstruction chain*: each step must match a destruction
rule's **carrier** (its `KD` premise, which contains its rhs).  A subterm sitting anywhere else
— a hash argument, or an encryption **key** — is a subterm but is not extractable, because no
destructor's carrier exposes it.  This is Tamarin's deconstruction-chain notion, and it is
what the hand-written ciphertext refinements really argue by. -/

/-- **One attacker deconstruction step.**  `child` is what some registered destruction rule
extracts from `parent`: the rule's carrier matches `parent`, and `child` is the corresponding
instance of its rhs, which occurs in the carrier. -/
def ExtractStep (registry : GRuleRegistry Sig) (parent child : Sig.GTerm) : Prop :=
  ∃ (carrier : Sig.GTermPattern) (keys : List Sig.GTermPattern) (rhs : Sig.GTermPattern)
    (tv : Sig.TermValuation),
    (∃ lr ∈ registry.rules, DeconShape lr.rule carrier keys rhs) ∧
    rhs.occursIn carrier = true ∧ parent = carrier.eval tv ∧ child = rhs.eval tv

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
  obtain ⟨carrier, -, rhs, tv, -, hocc, hparent, hchild⟩ := h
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

/-- **Deconstruction rules come from the declared rewrite axioms.**  In a registry built from
the default attacker, a registered rule of the deconstruction shape whose rhs occurs in its
carrier is a destruction rule of one axiom: `kdApply` of it, with the carrier its one argument
containing the rhs and the keys the other arguments, or the `kdRule` of one of its
`pathDestructions`.  (A theory-deconstruction rule has the shape too, but its rhs `f(x₁,…,xₙ)`
occurs in no argument `xᵢ`.) -/
theorem deconShape_inversion {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys : List Sig.FunSym}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules)
    {carrier : Sig.GTermPattern} {keys : List Sig.GTermPattern} {rhs : Sig.GTermPattern}
    (hshape : DeconShape lr.rule carrier keys rhs) (hocc : rhs.occursIn carrier = true) :
    ∃ ax ∈ axioms, rhs = ax.rule.rhs ∧
      ((lr = AttackerRules.kdApply Sig ax ∧
          ax.rule.args.filter (ax.rule.rhs.occursIn ·) = [carrier] ∧
          keys = ax.rule.args.filter (fun a => !ax.rule.rhs.occursIn a)) ∨
        ∃ d ∈ AttackerRules.pathDestructions Sig ax.rule,
          lr.rule = AttackerRules.kdRule Sig ax.rule.rhs d ∧ d.carrier = carrier ∧
            d.keys = keys) := by
  have hconcl := hshape.1
  rw [hrules, List.mem_append] at hlr
  rcases hlr with hAtt | hPs
  · rw [defaultAttackerRules, List.mem_append, List.mem_append, List.mem_append] at hAtt
    rcases hAtt with ((hBase | hKu) | hKd) | hKdT
    · -- the seven signature-independent rules: none has the shape
      exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with h | h | h | h | h | h | h <;> subst h
      · simp [AttackerRules.fr] at hconcl
      · simp [AttackerRules.coerce] at hconcl
      · simp [AttackerRules.pub] at hconcl
      · simp [AttackerRules.genFresh] at hconcl
      · simp [AttackerRules.isend] at hconcl
      · -- `irecv` concludes `KD` from an `Out` premise, and has no `KD` premise
        have := hshape.carrier_mem
        simp [AttackerRules.irecv] at this
      · simp [AttackerRules.iequality] at hconcl
    · -- construction rules conclude `KU`
      exfalso
      rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _⟩, _, rfl⟩ := hKu
      simp [AttackerRules.kuApplyRule] at hconcl
    · -- the real case: a destruction rule of one axiom
      obtain ⟨ax, hax, hlr⟩ := AttackerRules.mem_kdApplyRules Sig hKd
      have hrhs : rhs = ax.rule.rhs := by
        rw [AttackerRules.kdRulesOf_conclusions Sig hlr] at hconcl
        simpa using hconcl.symm
      refine ⟨ax, hax, hrhs, ?_⟩
      rcases AttackerRules.mem_kdRulesOf Sig hlr with ⟨-, rfl⟩ | ⟨d, hd, hr, -⟩
      · refine .inl ⟨rfl, ?_, ?_⟩
        · rw [← kdApplyRule_kdArgs]; exact hshape.2.1
        · rw [← kdApplyRule_kuArgs]; exact hshape.2.2.symm
      · refine .inr ⟨d, hd, hr, ?_, ?_⟩
        · have := hshape.2.1
          rw [hr, (deconShape_kdRule _ d).2.1] at this
          simpa using this
        · have := hshape.2.2
          rw [hr, (deconShape_kdRule _ d).2.2] at this
          exact this
    · -- theory deconstruction: its rhs `f(x₁,…,xₙ)` occurs in no argument `xᵢ`
      exfalso
      obtain ⟨f, -, -, i, -, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hKdT
      have hc := hshape.carrier_mem
      rw [hr] at hconcl hc
      simp only [AttackerRules.kdTheoryRule, List.cons.injEq, GFactPattern.KD.injEq,
        and_true] at hconcl
      simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range] at hc
      obtain ⟨k, -, hk⟩ := hc
      split at hk
      · simp only [GFactPattern.KD.injEq] at hk
        subst hk hconcl
        simp [GTermPattern.occursIn] at hocc
      · cases hk
  · -- protocol rules conclude no `KD` at all
    exact absurd hshape.rhs_mem (noKD_of_all hps lr hPs rhs)

/-- **Extraction steps come from the declared rewrite axioms.**  Over axioms that have no rule
below the root (`pathDestructions` empty — every builtin's equation), the only rules that
conclude `KD` of a subterm of their `KD` premise are the generated `kdApply` rules, so every
extraction step is one destructor axiom in action: its carrier matched the parent, and the
child is the corresponding instance of its rhs.  Case-splitting on the (concrete, finite) axiom
list is how a protocol discharges `SelfAnchored`; `deconShape_inversion` is the general
statement. -/
theorem ExtractStep.axiom_inversion {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys : List Sig.FunSym}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hflat : axioms.all (fun ax => (AttackerRules.pathDestructions Sig ax.rule).isEmpty) = true)
    {parent child : Sig.GTerm} (h : ExtractStep registry parent child) :
    ∃ ax ∈ axioms, ∃ carrier : Sig.GTermPattern, ∃ tv : Sig.TermValuation,
      ax.rule.args.filter (ax.rule.rhs.occursIn ·) = [carrier] ∧
      parent = carrier.eval tv ∧ child = ax.rule.rhs.eval tv := by
  obtain ⟨carrier, keys, rhs, tv, ⟨lr, hmem, hshape⟩, hocc, hparent, hchild⟩ := h
  obtain ⟨ax, hax, rfl, hcase⟩ := deconShape_inversion hrules hps hmem hshape hocc
  rcases hcase with ⟨-, hfilter, -⟩ | ⟨d, hd, -⟩
  · exact ⟨ax, hax, carrier, tv, hfilter, hparent, hchild⟩
  · have hnil := List.all_eq_true.mp hflat ax hax
    rw [List.isEmpty_iff] at hnil
    rw [hnil] at hd
    simp at hd

/-! ## The carrier gate for the anchoring layer

The anchoring lemma below reads a firing step's parameters straight off its conclusion.  A
**syntactic** carrier makes that legitimate outright.  A carrier that folds a model's
`equations:` into itself does not — but it still gives the reading at the step's
**normalized** valuation, as soon as normalization is *structural at constructors*:
argument-wise at every non-destructor symbol, and the identity on both kinds of atom.

The gate is therefore the old flag **or** that one.  `true || _` reduces by iota, so every
model that used to pass passes definitionally unchanged.  This is the same disjunction the
reduction gates (`Refutation.Checker.sharpFactGate`) and the certificate checker
(`certFactGate`) already take, minus their `groundedB` conjunct: unlike those, nothing in
the anchoring argument needs the trace's destructor-freeness invariant — argument-wise
normalization alone carries a constructor-built pattern through.

`GTheory.ConstructorStructural` and its laws are restated inline because `DestructorFree.lean`
and `ConstructorLaws.lean` import *this* file — the same reason `CertCheck.lean` inlines
`GRuleRegistry.groundedB` as `groundedCert`.

Both disjuncts are carrier-wide.  The **pattern-local** gate below (`anchoredGateAlong`) is the
third, sharper alternative: it asks only about the symbols that actually occur in the query and
in the registry's `KD` patterns, which is what admits `sign(format(…))` over a carrier where
`exp`/`mult` normalize. -/

/-- Normalization fixes the two kinds of atom and is argument-wise at every non-destructor
symbol.  Definitionally `GTheory.ConstructorStructural`, restated here because that structure
is declared downstream of this file. -/
structure Structural (T : GTheory Sig) : Prop where
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c
  argwise : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
    ∀ args : List Sig.GTerm, T.normTerm (.func f args) = .func f (args.map T.normTerm)

/-- **The anchoring gate.**  The carrier is structural at constructors.  The free theory
sets the flag, so a free carrier still reduces the gate away by iota. -/
def anchorGate (registry : GRuleRegistry Sig) : Bool :=
  registry.theory.constructorStructural

theorem anchorGate_of_constructorStructural {registry : GRuleRegistry Sig}
    (h : registry.theory.constructorStructural = true) : anchorGate registry = true := h

theorem structural_of_anchorGate {registry : GRuleRegistry Sig}
    (h : anchorGate registry = true) : Structural registry.theory := by
  obtain ⟨h1, h2, h3⟩ := registry.theory.constructorStructural_sound h
  exact ⟨h1, h2, h3⟩

/-- `GTerm.constructorOnlyList_eq`, restated (it too lives downstream). -/
private theorem constructorOnlyList_all (ts : List Sig.GTerm) :
    GTerm.constructorOnlyList ts = ts.all GTerm.constructorOnly := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [GTerm.constructorOnlyList, ih]

/-- Normalization is the identity on constructor-only ground terms — the law the reduction
gates consume as `GTheory.normTerm_id_of_constructorStructural`. -/
theorem Structural.normTerm_id {T : GTheory Sig} (h : Structural T) :
    ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; exact h.fresh n
  | const c => intro _; exact h.const c
  | func f args ih =>
      intro hco
      rw [show (GTerm.func f args).constructorOnly
            = (!Sig.isDestructor f && GTerm.constructorOnlyList args) from rfl,
          constructorOnlyList_all] at hco
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hco
      rw [h.argwise f hco.1 args]
      congr 1
      have : args.map T.normTerm = args.map id :=
        List.map_congr_left fun a ha => ih a ha ((List.all_eq_true.mp hco.2) a ha)
      simpa using this

/-- **Normalizing a constructor-built instance is instantiating at the normalized
valuation.**  No destructor-freeness anywhere — argument-wise normalization at constructors,
plus the identity on the pattern's own constants, is the whole argument.  This is what lets
the anchoring induction run on a collapsing carrier. -/
theorem Structural.normTerm_eval {T : GTheory Sig} (h : Structural T) (ρ : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true →
      T.normTerm (p.eval ρ) = p.eval (fun m => T.normTerm (ρ m)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | concrete t => intro ht; exact h.normTerm_id t ht
  | func f args ih =>
      intro hco
      rw [GTermPattern.constructorOnly_func] at hco
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hco
      simp only [GTermPattern.eval_func]
      rw [h.argwise f hco.1]
      congr 1
      simp only [List.map_map]
      exact List.map_congr_left fun a ha => ih a ha ((List.all_eq_true.mp hco.2) a ha)

/-- The same at fact level: a constructor-built fact pattern evaluates, modulo the theory,
to its plain instance at the normalized valuation. -/
theorem Structural.factEvalT {T : GTheory Sig} (h : Structural T) (ρ : Sig.TermValuation)
    (F : GFactPattern Sig) (hF : F.constructorOnly = true) :
    F.evalT T ρ = F.eval (fun m => T.normTerm (ρ m)) := by
  rw [GFactPattern.evalT, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      exact congrArg _ (h.normTerm_eval ρ p hF)
  | ProtoFact s args =>
      simp only [GFactPattern.eval, GFact.mapTerms, List.map_map]
      refine congrArg _ (List.map_congr_left fun p hp => h.normTerm_eval ρ p ?_)
      simp only [GFactPattern.constructorOnly_ProtoFact, List.all_eq_true] at hF
      exact hF p hp

/-! ## The pattern-local gate

`Structural` asks for argument-wise normalization at *every* non-destructor symbol — far more
than the anchoring argument uses.  What it reads off a step is one term pattern at a time, and
`normTerm (p.eval ρ) = p.eval (normTerm ∘ ρ)` holds as soon as every symbol *occurring in `p`*
is argument-wise.  Over the full DH carrier `exp`/`mult` genuinely normalize, so the carrier is
not structural — yet `sign(format(…))` never mentions them.

`ArgwiseAt T argwise` records at which symbols the carrier is argument-wise, together with the
two atom laws; for a certified rewrite theory `R.gated` supplies it verbatim at
`argwise := R.isOpaque` (`GTheory.ofRTheory_argwiseAt`, at the end of this file).  The pattern side is
`GTermPattern.argwiseAlong argwise`.  A `.concrete` subterm is checked recursively rather than
excluded: that is sound *because* `ArgwiseAt` also fixes both kinds of atom, so such a term is
its own normal form (`ArgwiseAt.normTerm_id`) — exactly as `constructorOnly` treats it under
`Structural`.

What the anchoring induction itself consumes is abstracted as `PatternLaw`: any decidable class
of patterns, containing every metavariable, on which normalization commutes with instantiation —
plus (`KDPatternsOK`) the promise that every `KD` pattern the registry's rules carry is in the
class, since a destruction step's *carrier* is read off at the normalized valuation too.  The old
gate is the instance `ok := constructorOnly` (every rule is valid, hence constructor-only); the
pattern-local gate is `ok := argwiseAlong argwise`, with the `KD` promise decided on the registry
(`kdPatternsB`). -/

/-- Normalization fixes both kinds of atom and is argument-wise at every symbol `argwise`
admits.  `Structural` is the instance at the signature's constructor predicate;
`GTermPattern.GatedShape`'s `fresh`/`const`/`argwise` are exactly this at `R.isOpaque`. -/
structure ArgwiseAt (T : GTheory Sig) (argwise : Sig.FunSym → Bool) : Prop where
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c
  argwise : ∀ f : Sig.FunSym, argwise f = true →
    ∀ args : List Sig.GTerm, T.normTerm (.func f args) = .func f (args.map T.normTerm)

theorem Structural.argwiseAt {T : GTheory Sig} (h : Structural T) :
    ArgwiseAt T (fun f => !Sig.isDestructor f) :=
  ⟨h.fresh, h.const, fun f hf args => h.argwise f (by simpa using hf) args⟩

/-- **The carrier's own gate, at the free theory.**  `GTheory.free` admits every symbol
(`GTheory.free_argwise`), and its normalizer is the identity, so the pattern-local route
asks nothing of it.  Together with `GTerm.argwiseAlong_all` this is what made the old
identity-normalizing flag redundant: every gate that reads `registry.theory.argwise` fires
on a free carrier exactly where that flag used to short-circuit it. -/
theorem GTheory.free_argwiseAt :
    ArgwiseAt (GTheory.free Sig) (GTheory.free Sig).argwise :=
  ⟨fun _ => rfl, fun _ => rfl,
    fun f _ args => congrArg (GTerm.func f) (List.map_id args).symm⟩

/-- Normalization is the identity on a ground term built from argwise symbols and atoms. -/
theorem ArgwiseAt.normTerm_id {T : GTheory Sig} {argwise : Sig.FunSym → Bool}
    (h : ArgwiseAt T argwise) :
    ∀ t : Sig.GTerm, t.argwiseAlong argwise = true → T.normTerm t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; exact h.fresh n
  | const c => intro _; exact h.const c
  | func f args ih =>
      intro ha
      rw [GTerm.argwiseAlong_func, Bool.and_eq_true, List.all_eq_true] at ha
      rw [h.argwise f ha.1 args]
      congr 1
      have : args.map T.normTerm = args.map id :=
        List.map_congr_left fun a ha' => ih a ha' (ha.2 a ha')
      simpa using this

/-- **The key lemma.**  Normalizing an instance of a pattern built from argwise symbols is
instantiating at the normalized valuation — the identity the anchoring argument needs, now
pattern-local: nothing is assumed about symbols the pattern does not mention. -/
theorem ArgwiseAt.normTerm_eval {T : GTheory Sig} {argwise : Sig.FunSym → Bool}
    (h : ArgwiseAt T argwise) (ρ : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, p.argwiseAlong argwise = true →
      T.normTerm (p.eval ρ) = p.eval (fun m => T.normTerm (ρ m)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | concrete t => intro ht; exact h.normTerm_id t ht
  | func f args ih =>
      intro ha
      rw [GTermPattern.argwiseAlong_func, Bool.and_eq_true, List.all_eq_true] at ha
      simp only [GTermPattern.eval_func]
      rw [h.argwise f ha.1]
      congr 1
      simp only [List.map_map]
      exact List.map_congr_left fun a ha' => ih a ha' (ha.2 a ha')

/-- What the anchoring induction consumes from the carrier: a class `ok` of term patterns,
containing every metavariable, on which normalization commutes with instantiation. -/
structure PatternLaw (T : GTheory Sig) (ok : Sig.GTermPattern → Bool) : Prop where
  metaVar : ∀ m, ok (.metaVar m) = true
  normTerm_eval : ∀ (ρ : Sig.TermValuation) (p : Sig.GTermPattern), ok p = true →
    T.normTerm (p.eval ρ) = p.eval (fun m => T.normTerm (ρ m))

/-- **The law every carrier satisfies, on its own pattern-local class.**  `argwiseNormal`
(`CertCheck`) asks each symbol of the pattern to be one the carrier is argument-wise at and
each `concrete` subterm to be a normal form; that is exactly `normTerm_eval`, with no atom
law and no carrier-wide hypothesis.  At the free theory the class is *everything*
(`GTermPattern.argwiseNormal_free`), which is what the deleted identity-normalizing flag
used to provide. -/
theorem PatternLaw.ofArgwiseNormal (T : GTheory Sig) {argwise : Sig.FunSym → Bool}
    (hfun : T.ArgwiseFuncs argwise) :
    PatternLaw T (GTermPattern.argwiseNormal T.normTerm argwise) :=
  ⟨fun _ => rfl, fun ρ p hp => GTermPattern.normTerm_eval_of_argwiseNormal T hfun ρ p hp⟩

/-- `PatternLaw.ofArgwiseNormal` at the carrier's own `argwise`, where the law is the
theory's `argwise_sound` field. -/
theorem PatternLaw.ofSelf (T : GTheory Sig) :
    PatternLaw T (GTermPattern.argwiseNormal T.normTerm T.argwise) :=
  PatternLaw.ofArgwiseNormal T T.argwiseFuncs_self

theorem Structural.patternLaw {T : GTheory Sig} (h : Structural T) :
    PatternLaw T GTermPattern.constructorOnly :=
  ⟨fun _ => rfl, fun ρ p hp => h.normTerm_eval ρ p hp⟩

theorem ArgwiseAt.patternLaw {T : GTheory Sig} {argwise : Sig.FunSym → Bool}
    (h : ArgwiseAt T argwise) : PatternLaw T (GTermPattern.argwiseAlong argwise) :=
  ⟨fun _ => rfl, fun ρ p hp => h.normTerm_eval ρ p hp⟩

/-- The law at fact level, for the two fact shapes the anchoring induction reads. -/
theorem PatternLaw.factEvalT_KD {T : GTheory Sig} {ok : Sig.GTermPattern → Bool}
    (h : PatternLaw T ok) (ρ : Sig.TermValuation) {q : Sig.GTermPattern} (hq : ok q = true) :
    (GFactPattern.KD q).evalT T ρ = (GFactPattern.KD q).eval (fun m => T.normTerm (ρ m)) := by
  rw [GFactPattern.evalT, T.normFact_eq]
  exact congrArg _ (h.normTerm_eval ρ q hq)

theorem PatternLaw.factEvalT_Out {T : GTheory Sig} {ok : Sig.GTermPattern → Bool}
    (h : PatternLaw T ok) (ρ : Sig.TermValuation) {q : Sig.GTermPattern} (hq : ok q = true) :
    (GFactPattern.Out q).evalT T ρ = (GFactPattern.Out q).eval (fun m => T.normTerm (ρ m)) := by
  rw [GFactPattern.evalT, T.normFact_eq]
  exact congrArg _ (h.normTerm_eval ρ q hq)

/-- Every `KD` premise or conclusion pattern of every rule of the registry is `ok`.  The
destruction steps' carriers are what the anchoring induction reads off at the normalized
valuation, and `Standard` alone does not pin their shape. -/
def KDPatternsOK (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    (GFactPattern.KD p ∈ lr.rule.premises ∨ GFactPattern.KD p ∈ lr.rule.conclusions) →
      ok p = true

/-- `KDPatternsOK`, decided on the registry. -/
def kdPatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.premises ++ lr.rule.conclusions).all fun
      | .KD p => ok p
      | _ => true

theorem kdPatternsOK_of_kdPatternsB {registry : GRuleRegistry Sig} {ok : Sig.GTermPattern → Bool}
    (h : kdPatternsB registry ok = true) : KDPatternsOK registry ok := by
  intro lr hlr p hp
  simp only [kdPatternsB, List.all_eq_true, List.mem_append] at h
  exact h lr hlr (GFactPattern.KD p) hp

theorem kdPatternsOK_trivial (registry : GRuleRegistry Sig) :
    KDPatternsOK registry (fun _ => true) :=
  fun _ _ _ _ => rfl

/-- Every rule of a registry is valid, hence constructor-only — so the old gate's class
satisfies the `KD` promise unconditionally. -/
theorem kdPatternsOK_constructorOnly (registry : GRuleRegistry Sig) :
    KDPatternsOK registry GTermPattern.constructorOnly := by
  intro lr hlr p hp
  have hco := GProtocolRule.constructorOnly_of_valid lr.valid
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
  rcases hp with hp | hp
  · exact hco.1.1 _ hp
  · exact hco.2 _ hp

/-! ### Fact patterns the law covers, the `KU` patterns, and argument closure

The anchoring lemma only ever reads `KD`/`Out` patterns, so `KDPatternsOK` / `OutPatternsOK`
suffice there.  The **message-deduction** derivation below reads more: a `coerce` step's `KU`
conclusion, a `kuApply f` step's `KU` conclusion `f(x₁,…,xₙ)` (this is the one that really
bites — over a carrier where `f` collapses, `KU(f …)` need not have been *constructed* from
the query's own arguments, so the `construct` branch would be unsound), and a destruction
step's `KU` key premises.  `KUPatternsOK` is that promise; `kuPatternsB` decides it.  And since
the `construct` branch hands back the query's *arguments*, the class must be closed under them
(`ArgClosed`). -/

/-- A fact pattern every term pattern of which lies in the class `ok`. -/
def okFact (ok : Sig.GTermPattern → Bool) : GFactPattern Sig → Bool
  | .In p | .Out p | .Fr p | .KD p | .KU p => ok p
  | .ProtoFact _ args => args.all ok

@[simp] theorem okFact_In (ok : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    okFact ok (.In p) = ok p := rfl
@[simp] theorem okFact_Out (ok : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    okFact ok (.Out p) = ok p := rfl
@[simp] theorem okFact_Fr (ok : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    okFact ok (.Fr p) = ok p := rfl
@[simp] theorem okFact_KD (ok : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    okFact ok (.KD p) = ok p := rfl
@[simp] theorem okFact_KU (ok : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    okFact ok (.KU p) = ok p := rfl

theorem okFact_trivial (F : GFactPattern Sig) : okFact (fun _ => true) F = true := by
  cases F <;> simp [okFact]

/-- Normalizing an instance is idempotent — so a `ReachableFactBefore` goal whose fact is an
`evalT` instance reduces to plain membership. -/
theorem _root_.TamaleanCore.GTheory.normFact_evalT (T : GTheory Sig) (F : GFactPattern Sig)
    (ρ : Sig.TermValuation) : T.normFact (F.evalT T ρ) = F.evalT T ρ := by
  rw [GFactPattern.evalT, T.normFact_eq, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.eval, GFact.mapTerms, T.normTerm_idempotent]
  | ProtoFact s args =>
      simp only [GFactPattern.eval, GFact.mapTerms, List.map_map, Function.comp_def,
        T.normTerm_idempotent]

/-- **Normalizing the valuation first does not change the normalized instance.**  Restated
here because `GTermPattern.evalT_normalize_valuation` lives downstream (`DestructorFree.lean`
imports *this* file); `normTerm_idempotent` and `normFunc_congr` are the whole proof. -/
theorem _root_.TamaleanCore.GTheory.normTerm_eval_normalizeTv (T : GTheory Sig)
    (p : Sig.GTermPattern) (ρ : Sig.TermValuation) :
    T.normTerm (p.eval ρ) = T.normTerm (p.eval fun id => T.normTerm (ρ id)) := by
  induction p using GTermPattern.inductionOn with
  | metaVar m => exact (T.normTerm_idempotent (ρ m)).symm
  | concrete t => rfl
  | func f args ih =>
      simp only [GTermPattern.eval_func]
      refine T.normFunc_congr f _ _ ?_
      simp only [List.map_map]
      exact List.map_congr_left fun q hq => ih q hq

/-- **The reading the derived arguments use.**  An `ok` fact pattern's normalized instance is
its plain instance at the **normalized** valuation — the drop-in replacement for the
deleted identity-normalizing rewrite, with the valuation normalized. -/
theorem PatternLaw.factEvalT {T : GTheory Sig} {ok : Sig.GTermPattern → Bool}
    (h : PatternLaw T ok) (ρ : Sig.TermValuation) (F : GFactPattern Sig)
    (hF : okFact ok F = true) :
    F.evalT T ρ = F.eval (fun m => T.normTerm (ρ m)) := by
  rw [GFactPattern.evalT, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      exact congrArg _ (h.normTerm_eval ρ p (by simpa using hF))
  | ProtoFact s args =>
      simp only [GFactPattern.eval, GFact.mapTerms, List.map_map]
      refine congrArg _ (List.map_congr_left fun p hp => h.normTerm_eval ρ p ?_)
      simp only [okFact, List.all_eq_true] at hF
      exact hF p hp

/-- An instance at the normalized valuation is already in normal form. -/
theorem PatternLaw.normTerm_evalN {T : GTheory Sig} {ok : Sig.GTermPattern → Bool}
    (h : PatternLaw T ok) (ρ : Sig.TermValuation) {p : Sig.GTermPattern} (hp : ok p = true) :
    T.normTerm (p.eval fun m => T.normTerm (ρ m)) = p.eval fun m => T.normTerm (ρ m) := by
  rw [h.normTerm_eval _ p hp]
  exact GTermPattern.eval_congr p fun m _ => T.normTerm_idempotent _

/-- Every `KU` premise or conclusion pattern of every rule of the registry is `ok`. -/
def KUPatternsOK (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    (GFactPattern.KU p ∈ lr.rule.premises ∨ GFactPattern.KU p ∈ lr.rule.conclusions) →
      ok p = true

/-- `KUPatternsOK`, decided on the registry. -/
def kuPatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.premises ++ lr.rule.conclusions).all fun
      | .KU p => ok p
      | _ => true

theorem kuPatternsOK_of_kuPatternsB {registry : GRuleRegistry Sig} {ok : Sig.GTermPattern → Bool}
    (h : kuPatternsB registry ok = true) : KUPatternsOK registry ok := by
  intro lr hlr p hp
  simp only [kuPatternsB, List.all_eq_true, List.mem_append] at h
  exact h lr hlr (GFactPattern.KU p) hp

theorem kuPatternsOK_trivial (registry : GRuleRegistry Sig) :
    KUPatternsOK registry (fun _ => true) :=
  fun _ _ _ _ => rfl

/-- Every rule of a registry is valid, hence constructor-only — so the old gate's class
satisfies the `KU` promise unconditionally.  (This is why `kuApplyRules` ranging over
constructors only is load-bearing.) -/
theorem kuPatternsOK_constructorOnly (registry : GRuleRegistry Sig) :
    KUPatternsOK registry GTermPattern.constructorOnly := by
  intro lr hlr p hp
  have hco := GProtocolRule.constructorOnly_of_valid lr.valid
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
  rcases hp with hp | hp
  · exact hco.1.1 _ hp
  · exact hco.2 _ hp

/-- **Every** fact pattern of every rule of the registry is `ok`.  The keyed derivation reads
more than `KD`/`KU`/`Out`: a pinned `ProtoFact` premise view is matched against the firing
rule's own premise pattern, and that match is only faithful modulo the theory when the pattern
is in the class too. -/
def RulePatternsOK (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Prop :=
  ∀ lr ∈ registry.rules, ∀ F : GFactPattern Sig,
    (F ∈ lr.rule.premises ∨ F ∈ lr.rule.conclusions) → okFact ok F = true

/-- `RulePatternsOK`, decided on the registry. -/
def rulePatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.premises ++ lr.rule.conclusions).all (okFact ok)

theorem rulePatternsOK_of_rulePatternsB {registry : GRuleRegistry Sig}
    {ok : Sig.GTermPattern → Bool} (h : rulePatternsB registry ok = true) :
    RulePatternsOK registry ok := by
  intro lr hlr F hF
  simp only [rulePatternsB, List.all_eq_true, List.mem_append] at h
  exact h lr hlr F hF

theorem rulePatternsOK_trivial (registry : GRuleRegistry Sig) :
    RulePatternsOK registry (fun _ => true) :=
  fun _ _ F _ => okFact_trivial F

/-- Every rule of a registry is valid, hence constructor-only — so the carrier-wide gate's
class satisfies the promise unconditionally. -/
theorem rulePatternsOK_constructorOnly (registry : GRuleRegistry Sig) :
    RulePatternsOK registry GTermPattern.constructorOnly := by
  intro lr hlr F hF
  have hco := GProtocolRule.constructorOnly_of_valid lr.valid
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
  have hFco : F.constructorOnly = true := by
    rcases hF with hF | hF
    · exact hco.1.1 _ hF
    · exact hco.2 _ hF
  cases F with
  | In p | Out p | Fr p | KD p | KU p => simpa using hFco
  | ProtoFact s args => simpa [okFact] using hFco

theorem RulePatternsOK.kdPatterns {registry : GRuleRegistry Sig} {ok : Sig.GTermPattern → Bool}
    (h : RulePatternsOK registry ok) : KDPatternsOK registry ok :=
  fun lr hlr p hp => by simpa using h lr hlr (.KD p) (hp.imp id id)

theorem RulePatternsOK.kuPatterns {registry : GRuleRegistry Sig} {ok : Sig.GTermPattern → Bool}
    (h : RulePatternsOK registry ok) : KUPatternsOK registry ok :=
  fun lr hlr p hp => by simpa using h lr hlr (.KU p) (hp.imp id id)

/-- The class is closed under taking arguments. -/
def ArgClosed (ok : Sig.GTermPattern → Bool) : Prop :=
  ∀ (f : Sig.FunSym) (args : List Sig.GTermPattern), ok (.func f args) = true →
    ∀ a ∈ args, ok a = true

theorem argClosed_trivial : ArgClosed (Sig := Sig) (fun _ => true) := fun _ _ _ _ _ => rfl

theorem argClosed_constructorOnly : ArgClosed (Sig := Sig) GTermPattern.constructorOnly := by
  intro f args h a ha
  rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 a ha

theorem argClosed_argwiseAlong (argwise : Sig.FunSym → Bool) :
    ArgClosed (GTermPattern.argwiseAlong argwise) :=
  fun _ _ h a ha => GTermPattern.argwiseAlong_of_mem argwise h a ha

/-- **The pattern-local anchoring gate, registry side.**  The old gate first, so a syntactic
or structural carrier still reduces the disjunction away by iota; else every `KD` pattern the
registry's rules carry is built from symbols the carrier is argument-wise at. -/
def anchorGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool) : Bool :=
  anchorGate registry || kdPatternsB registry (GTermPattern.argwiseAlong argwise)

theorem anchorGateAlong_of_anchorGate {registry : GRuleRegistry Sig} {argwise : Sig.FunSym → Bool}
    (h : anchorGate registry = true) : anchorGateAlong registry argwise = true := by
  rw [anchorGateAlong, h]; rfl

/-! ## Output anchoring: every reachable `KD` term is extractable from a received `Out` -/

/-- **The anchoring lemma.**  In a standard registry whose carrier passes `anchorGate`,
whenever `KD(c)` is reachable there is an output `Out(o)` reachable strictly before it from
which `c` is **extractable**.  By strong induction on trace position: `irecv` gives `o = c`
directly; a destruction rule appends one extraction step to the chain that, by induction,
already reaches its carrier from an earlier output.

Modulo a collapsing carrier the fired step pins its parameters only through `normTerm`, so
the chain is realized at the step's *normalized* valuation — which is exactly what
`Structural.factEvalT` delivers, at no loss of precision: the extraction witness is the
normalized valuation itself. -/
theorem kd_extractable_of_out_law {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (hok : KDPatternsOK registry ok)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
    ∀ {c : Sig.GTerm}, GFact.KD c ∈ s →
      ∃ o, ReachableFactBefore registry dt i (GFact.Out o) ∧ Extractable registry o c := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro s hpre c hc
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hc
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hstepTheory : (dt[p]'hp).theory = registry.theory :=
      registry.step_theory ⟨_final, hsteps⟩ hp
    -- the one modulo-theory reading: a `KD`/`Out` pattern of the fired rule that the law
    -- covers evaluates to its plain instance at the step's **normalized** valuation
    have hevalKD : ∀ q : Sig.GTermPattern, ok q = true →
        (GFactPattern.KD q).evalT (dt[p]'hp).theory (dt[p]'hp).valuation
          = (GFactPattern.KD q).eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
      intro q hq
      rw [hstepTheory]
      exact hlaw.factEvalT_KD _ hq
    have hevalOut : ∀ q : Sig.GTermPattern, ok q = true →
        (GFactPattern.Out q).evalT (dt[p]'hp).theory (dt[p]'hp).valuation
          = (GFactPattern.Out q).eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
      intro q hq
      rw [hstepTheory]
      exact hlaw.factEvalT_Out _ hq
    rcases kd_producer_classification hstd hrule hconcl with
      hirecv | ⟨carrier, keys, rid, hshape, hocc⟩
    · -- irecv: `KD(c)` came from `Out(c)`, and `c` is already in normal form
      have hKDx := hevalKD AttackerRules.x (hlaw.metaVar _)
      have heq : c = registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        rw [GStep.conclusion, hirecv] at hconcl
        simpa [AttackerRules.irecv, AttackerRules.x, AttackerRules.x_id,
          hKDx, GFactPattern.eval] using hconcl
      have hOutPrem : GFact.Out c ∈ (dt[p]'hp).premise := by
        rw [GStep.mem_premise]
        refine ⟨.Out AttackerRules.x, ?_, ?_⟩
        · rw [hirecv]; simp [AttackerRules.irecv]
        · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, ← heq] using
            (hevalOut AttackerRules.x (hlaw.metaVar _))
      have hnorm : registry.theory.normTerm c = c := by
        rw [heq]; exact registry.theory.normTerm_idempotent _
      refine ⟨c, ⟨p, hpi, state0, hpre0, ?_⟩, .refl _⟩
      rw [registry.theory.normFact_eq]
      simpa [GFact.mapTerms, hnorm] using htrans.premise_avail _ hOutPrem
    · -- a destruction rule: `KD(c)` came from `KD(carrier)`, and `c` is one extraction step
      -- off it
      have hcarrierPrem := hshape.carrier_mem
      have hrhsConcl := hshape.rhs_mem
      have hKDrhs := hevalKD (.metaVar rid) (hok _ hrule _ (Or.inr hrhsConcl))
      have hKDcarrier := hevalKD carrier (hok _ hrule _ (Or.inl hcarrierPrem))
      have hc_eq : c = (GTermPattern.metaVar rid : Sig.GTermPattern).eval
          fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
        rw [GStep.conclusion, hshape.1] at hconcl
        simpa [hKDrhs, GFactPattern.eval] using hconcl
      have hKDstate : GFact.KD
          (carrier.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈ state0 := by
        apply htrans.premise_avail
        rw [GStep.mem_premise]
        exact ⟨.KD carrier, hcarrierPrem, hKDcarrier⟩
      obtain ⟨o, hOut, hchain⟩ := ih p hpi hpre0 hKDstate
      refine ⟨o, ?_, ?_⟩
      · obtain ⟨j, hj, hj_reach⟩ := hOut
        exact ⟨j, Nat.lt_trans hj hpi, hj_reach⟩
      · exact hchain.step ⟨carrier, keys, .metaVar rid,
          (fun m => registry.theory.normTerm ((dt[p]'hp).valuation m)),
          ⟨(dt[p]'hp).lawfulRule, hrule, hshape⟩, hocc, rfl, hc_eq⟩

/-- The anchoring lemma under the carrier-wide gate: the old gate yields `Structural`, whose
class is `constructorOnly`, and every rule is constructor-only by validity. -/
theorem kd_extractable_of_out_gated {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (hgate : anchorGate registry = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
    ∀ {c : Sig.GTerm}, GFact.KD c ∈ s →
      ∃ o, ReachableFactBefore registry dt i (GFact.Out o) ∧ Extractable registry o c :=
  kd_extractable_of_out_law hstd (structural_of_anchorGate hgate).patternLaw
    (kdPatternsOK_constructorOnly registry) htr

/-- The anchoring lemma under the **pattern-local** gate: the carrier is argument-wise at the
symbols `argwise` admits (`ArgwiseAt`), and either the old gate holds or every `KD` pattern of
the registry is built from those symbols. -/
theorem kd_extractable_of_out_along {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hgate : anchorGateAlong registry argwise = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
    ∀ {c : Sig.GTerm}, GFact.KD c ∈ s →
      ∃ o, ReachableFactBefore registry dt i (GFact.Out o) ∧ Extractable registry o c := by
  rw [anchorGateAlong, Bool.or_eq_true] at hgate
  rcases hgate with h | h
  · exact kd_extractable_of_out_gated hstd h htr
  · exact kd_extractable_of_out_law hstd hal.patternLaw (kdPatternsOK_of_kdPatternsB h) htr

/-- The coarse anchoring lemma, as a corollary: extraction refines containment. -/
theorem kd_subterm_of_out {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (hgate : anchorGate registry = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {c : Sig.GTerm} (hc : GFact.KD c ∈ s) :
    ∃ o, ReachableFactBefore registry dt i (GFact.Out o) ∧ GTerm.IsSubterm c o := by
  obtain ⟨o, hOut, hchain⟩ := kd_extractable_of_out_gated hstd hgate htr i hpre hc
  exact ⟨o, hOut, hchain.isSubterm⟩

/-! ## Output-anchored (Tamarin-precise) received refinement -/

/-- `t` is **self-anchored** among `dt`'s reachable outputs: no reachable output *exposes*
it (any reachable `Out(o)` from which `t` is extractable has `o = t`).  This is exactly what
Tamarin's sources establish.

Note the relation is `Extractable`, not `IsSubterm`: a term may well occur inside a reachable
output and still be self-anchored, as long as no destructor chain reaches it — the standard case
being an occurrence under a hash, or in an encryption **key** position.  With plain
containment this predicate would be unusable on realistic protocols (any output that carries
an attacker-supplied component would defeat it).

The quantification over *every* valuation `tv` is what makes the predicate usable modulo a
collapsing theory: the anchored source below instantiates it at the **normalized** valuation,
where the reachable output is actually pinned. -/
def SelfAnchored (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) (t : Sig.GTermPattern) : Prop :=
  ∀ (tv : Sig.TermValuation) (b : Nat) {o : Sig.GTerm},
    ReachableFactBefore registry dt b (GFact.Out o) → Extractable registry o (t.eval tv) →
      o = t.eval tv

/-- The gate for the anchored source: a structural carrier with a constructor-built query —
the shape of `Refutation.Checker.sharpTermGate` — or the carrier's **own** pattern-local
class, on the registry's `KD` patterns and on the query.  The free theory admits every
symbol, so the second disjunct is open for every query there
(`GTermPattern.argwiseNormal_free`). -/
def anchoredGate (registry : GRuleRegistry Sig) (t : Sig.GTermPattern) : Bool :=
  (registry.theory.constructorStructural && t.constructorOnly)
    || (kdPatternsB registry
          (GTermPattern.argwiseNormal registry.theory.normTerm registry.theory.argwise)
        && t.argwiseNormal registry.theory.normTerm registry.theory.argwise)

/-- What the gate buys the query: its normalized instance *is* its plain instance at the
normalized valuation. -/
theorem normTerm_eval_of_anchoredGate {registry : GRuleRegistry Sig} {t : Sig.GTermPattern}
    (h : anchoredGate registry t = true) (tv : Sig.TermValuation) :
    registry.theory.normTerm (t.eval tv)
      = t.eval fun m => registry.theory.normTerm (tv m) := by
  rw [anchoredGate, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hcs, hco⟩ | ⟨_, ht⟩
  · exact (structural_of_anchorGate (anchorGate_of_constructorStructural hcs)).normTerm_eval
      tv t hco
  · exact (PatternLaw.ofSelf registry.theory).normTerm_eval tv t ht

/-- **The anchored (Tamarin-precise) `KD` refinement.**  For a **self-anchored** output `t`, `KD(t)`
is sourced by `[Out t]` alone — no deconstruct branches at all.  Sound via the anchoring lemma:
`KD(t)` traces to some `Out(o)` exposing `t`, and self-anchoring forces `o = t`.  This is the lean,
terminating source that matches Tamarin (and the hand-written ciphertext refinements).

Modulo a collapsing carrier the whole argument runs at the normalized valuation: the query's
stored instance is `normTerm (t.eval tv)`, the gate identifies that with `t.eval (normTerm ∘ tv)`,
and `SelfAnchored` — being quantified over all valuations — applies there verbatim. -/
theorem anchoredReceived_sound_law (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {ok : Sig.GTermPattern → Bool} (hlaw : PatternLaw registry.theory ok)
    (hok : KDPatternsOK registry ok) (t : Sig.GTermPattern) (ht : ok t = true) :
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
  have hnorm := hlaw.normTerm_eval tv t ht
  have hKD' : GFact.KD (t.eval fun m => registry.theory.normTerm (tv m)) ∈ state := by
    rw [GFactPattern.evalT, registry.theory.normFact_eq] at hKD
    simpa [GFactPattern.eval, GFact.mapTerms, hnorm] using hKD
  obtain ⟨o, hOut, hchain⟩ := kd_extractable_of_out_law hstd hlaw hok htr (iv querySlot) hpre hKD'
  have ho : o = t.eval fun m => registry.theory.normTerm (tv m) :=
    hmax _ (iv querySlot) hOut hchain
  subst ho
  refine ⟨{ description := "received (anchored)", ingredientFacts := [.Out t] }, by simp, ?_⟩
  apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
    (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
  intro G hG
  simp only [List.mem_singleton] at hG
  subst G
  rw [GFactPattern.evalT, registry.theory.normFact_eq]
  simpa [GFactPattern.eval, GFact.mapTerms, hnorm] using hOut

/-- The anchored refinement under the carrier-wide gate — the signature existing callers use. -/
theorem anchoredReceived_sound (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (t : Sig.GTermPattern) (hgate : anchoredGate registry t = true) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique → SelfAnchored registry dt t →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      (some [{ description := "received (anchored)", ingredientFacts := [.Out t] }] :
        Option (List (FactSourceCase Sig))) = some cases →
    ∀ {querySlot : TimeMetaId}, Constraint.factInState (.KD t) querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  rw [anchoredGate, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hgate
  rcases hgate with ⟨hcs, hco⟩ | ⟨hkd, ht⟩
  · exact anchoredReceived_sound_law registry hstd
      (structural_of_anchorGate (anchorGate_of_constructorStructural hcs)).patternLaw
      (kdPatternsOK_constructorOnly registry) t hco
  · exact anchoredReceived_sound_law registry hstd (PatternLaw.ofSelf registry.theory)
      (kdPatternsOK_of_kdPatternsB hkd) t ht

/-- **The pattern-local gate for the anchored source.**  The old gate first (iota for the
carriers that used to pass); else every `KD` pattern of the registry *and the query* are built
from symbols the carrier is argument-wise at.  Over the full DH carrier this admits
`sign(format(…))` — no DH symbol occurs in it — although the carrier is not structural. -/
def anchoredGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool)
    (t : Sig.GTermPattern) : Bool :=
  anchoredGate registry t
    || (kdPatternsB registry (GTermPattern.argwiseAlong argwise) && t.argwiseAlong argwise)

theorem anchoredGateAlong_of_anchoredGate {registry : GRuleRegistry Sig}
    {argwise : Sig.FunSym → Bool} {t : Sig.GTermPattern}
    (h : anchoredGate registry t = true) : anchoredGateAlong registry argwise t = true := by
  rw [anchoredGateAlong, h]; rfl

/-- What the pattern-local gate buys the query, given the carrier's `ArgwiseAt` law. -/
theorem normTerm_eval_of_anchoredGateAlong {registry : GRuleRegistry Sig}
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise) {t : Sig.GTermPattern}
    (h : anchoredGateAlong registry argwise t = true) (tv : Sig.TermValuation) :
    registry.theory.normTerm (t.eval tv)
      = t.eval fun m => registry.theory.normTerm (tv m) := by
  rw [anchoredGateAlong, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨_, ht⟩
  · exact normTerm_eval_of_anchoredGate h tv
  · exact hal.normTerm_eval tv t ht

/-! ### No gate is narrower than the deleted identity-normalizing flag

Compiled tripwires: on a registry carrying `GTheory.free`, every gate in this file is `true`
for every registry and every query — exactly what the deleted flag's `true || _`
short-circuit used to guarantee.  If a later edit narrows one of these gates, the
corresponding theorem stops compiling. -/

theorem pat_argwiseAlong_free : ∀ p : Sig.GTermPattern,
    p.argwiseAlong (GTheory.free Sig).argwise = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => rfl
  | concrete t => exact GTerm.argwiseAlong_all t
  | func f args ih =>
      rw [GTermPattern.argwiseAlong_func, Bool.and_eq_true, List.all_eq_true]
      exact ⟨rfl, fun a ha => ih a ha⟩

theorem kdPatternsB_free (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool)
    (hok : ∀ p : Sig.GTermPattern, ok p = true) : kdPatternsB registry ok = true := by
  rw [kdPatternsB, List.all_eq_true]
  intro lr _
  rw [List.all_eq_true]
  intro fp _
  cases fp <;> simp [hok]

theorem kuPatternsB_free (registry : GRuleRegistry Sig)
    (ok : Sig.GTermPattern → Bool) (hok : ∀ p : Sig.GTermPattern, ok p = true) :
    kuPatternsB registry ok = true := by
  rw [kuPatternsB, List.all_eq_true]
  intro lr _
  rw [List.all_eq_true]
  intro fp _
  cases fp <;> simp [hok]

theorem okFact_of_all {ok : Sig.GTermPattern → Bool} (hok : ∀ p : Sig.GTermPattern, ok p = true)
    (F : GFactPattern Sig) : okFact ok F = true := by
  cases F <;> simp [okFact, hok, List.all_eq_true]

/-- The carrier-wide anchoring gate is open at the free theory. -/
theorem anchorGate_free {registry : GRuleRegistry Sig}
    (h : registry.theory = GTheory.free Sig) : anchorGate registry = true := by
  rw [anchorGate, h]; rfl

/-- The anchored-source gate is open at the free theory, for **every** query — including
one carrying destructors, which the `constructorOnly` disjunct alone would refuse. -/
theorem anchoredGate_free {registry : GRuleRegistry Sig}
    (h : registry.theory = GTheory.free Sig) (t : Sig.GTermPattern) :
    anchoredGate registry t = true := by
  have hcls : ∀ p : Sig.GTermPattern,
      p.argwiseNormal registry.theory.normTerm registry.theory.argwise = true := by
    intro p; rw [h]; exact GTermPattern.argwiseNormal_free p
  refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨?_, hcls t⟩))
  exact kdPatternsB_free registry _ hcls

/-- **The anchored refinement under the pattern-local gate.**  Sound for any carrier that is
argument-wise at the symbols `argwise` admits — a certified rewrite theory at
`argwise := R.isOpaque` — whenever the gate decides. -/
theorem anchoredReceived_sound_along (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (t : Sig.GTermPattern) (hgate : anchoredGateAlong registry argwise t = true) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique → SelfAnchored registry dt t →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      (some [{ description := "received (anchored)", ingredientFacts := [.Out t] }] :
        Option (List (FactSourceCase Sig))) = some cases →
    ∀ {querySlot : TimeMetaId}, Constraint.factInState (.KD t) querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  rw [anchoredGateAlong, Bool.or_eq_true, Bool.and_eq_true] at hgate
  rcases hgate with h | ⟨hkd, ht⟩
  · exact anchoredReceived_sound registry hstd t h
  · exact anchoredReceived_sound_law registry hstd hal.patternLaw
      (kdPatternsOK_of_kdPatternsB hkd) t ht

/-! ## The derived alternatives (data) — compound facts only -/

/-- Does the attacker fact `F` ground (finite deconstruction), so the derived refinement
is meaningful?  Only then do we attach it (else `refined = none`, so the search's
`hasRefinement` gate declines to chase and reports a missing source rather than looping). -/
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

/-- **The prove-once theorem, at the law level.**  For a standard registry and a compound
attacker fact `F`, the derived alternatives satisfy the `RefinedSources.Sound` obligation:
whenever a realised context holds `F` at `querySlot`, one derived source case's ingredient
facts are all reachable strictly before it, so materializing that case keeps the context
realised.

Modulo a collapsing carrier every reading runs at the **normalized** valuation, which is what
`PatternLaw.factEvalT` delivers.  Three promises pin the patterns that are read there:
`KDPatternsOK` (the deconstruction carriers), `KUPatternsOK` (the construction conclusions —
`kuApply f`'s `f(x₁,…,xₙ)` above all, without which a `KU(f …)` produced by construction need
not decompose into the query's own arguments) and `ArgClosed` (the `construct` branch hands
those arguments back). -/
theorem derivedAlternatives_sound_law (registry : GRuleRegistry Sig)
    (hstd : registry.Standard) {ok : Sig.GTermPattern → Bool}
    (hlaw : PatternLaw registry.theory ok) (harg : ArgClosed ok)
    (hkdOK : KDPatternsOK registry ok) (hkuOK : KUPatternsOK registry ok)
    (F : GFactPattern Sig) (hF : okFact ok F = true) :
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
      have hokq : ok (GTermPattern.func f args : Sig.GTermPattern) = true := by simpa using hF
      have hokargs : ∀ a ∈ args, ok a = true := harg f args hokq
      obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
      rw [hlaw.factEvalT tv _ hF] at hKU
      simp only [GFactPattern.eval, GTermPattern.eval_func] at hKU
      obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
      have hstepTheory : (dt[p]'hp).theory = registry.theory :=
        registry.step_theory htr hp
      have hevalT : ∀ G : GFactPattern Sig, okFact ok G = true →
          G.evalT (dt[p]'hp).theory (dt[p]'hp).valuation =
            G.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
        intro G hG
        rw [hstepTheory]
        exact hlaw.factEvalT _ G hG
      rcases ku_producer_classification hstd hrule hconcl with hco | hpub | hgf | ⟨g, hku⟩
      · -- coerce: KD(func …) reachable
        refine ⟨{ description := "coerce", ingredientFacts := [.KD (.func f args)] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        have hvalEq : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) =
            GTerm.func f (args.map fun a => a.eval fun m => registry.theory.normTerm (tv m)) := by
          rw [GStep.conclusion, hco] at hconcl
          have heq : GTerm.func f (args.map fun a =>
                a.eval fun m => registry.theory.normTerm (tv m)) =
              registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
            simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
              hevalT (.KU AttackerRules.x) (hlaw.metaVar _), GFactPattern.eval] using hconcl
          exact heq.symm
        have hKDPrem : GFact.KD (GTerm.func f (args.map fun a =>
            a.eval fun m => registry.theory.normTerm (tv m))) ∈ (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.KD AttackerRules.x, ?_, ?_⟩
          · rw [hco]; simp [AttackerRules.coerce]
          · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hvalEq]
              using hevalT (.KD AttackerRules.x) (hlaw.metaVar _)
        refine ⟨p, hpi, state0, hpre0, ?_⟩
        rw [GTheory.normFact_evalT, hlaw.factEvalT tv _ (by simpa using hokq)]
        simpa [GFactPattern.eval, GTermPattern.eval_func] using
          htrans.premise_avail _ hKDPrem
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
        have hIsFresh := reachable_Fr_isFresh registry hfresh hpre0 hFrState
        simp [GTerm.IsFresh] at hIsFresh
      · -- kuApply: construct from the parts
        have hkuConcl : (GFactPattern.KU (.func g ((List.range (Sig.funArity g)).map
            fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig)
            ∈ (dt[p]'hp).lawfulRule.rule.conclusions := by
          rw [hku]; simp [AttackerRules.kuApplyRule]
        have hokKU : okFact ok (GFactPattern.KU (.func g ((List.range (Sig.funArity g)).map
            fun i => GTermPattern.metaVar ⟨i⟩)) : GFactPattern Sig) = true := by
          simpa using hkuOK _ hrule _ (Or.inr hkuConcl)
        refine ⟨{ description := "construct", ingredientFacts := args.map GFactPattern.KU },
          by simp, ?_⟩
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
            hevalT (.KU (.metaVar ⟨i⟩)) (hlaw.metaVar _)
    | metaVar _ => simp [derivedAlternatives] at hcases
    | concrete _ => simp [derivedAlternatives] at hcases
  | KD tq =>
    cases tq with
    | func f args =>
      simp only [derivedAlternatives, Option.some.injEq] at hcases
      subst cases
      have hokq : ok (GTermPattern.func f args : Sig.GTermPattern) = true := by simpa using hF
      obtain ⟨state, hpre, hKD⟩ := henv _ hknowledge
      rw [hlaw.factEvalT tv _ hF] at hKD
      simp only [GFactPattern.eval, GTermPattern.eval_func] at hKD
      obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKD
      have hstepTheory : (dt[p]'hp).theory = registry.theory :=
        registry.step_theory htr hp
      have hevalT : ∀ G : GFactPattern Sig, okFact ok G = true →
          G.evalT (dt[p]'hp).theory (dt[p]'hp).valuation =
            G.eval fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) := by
        intro G hG
        rw [hstepTheory]
        exact hlaw.factEvalT _ G hG
      rcases kd_producer_classification hstd hrule hconcl with
        hirecv | ⟨carrier, keys, rid, hshape, -⟩
      · -- irecv: received directly from the network
        refine ⟨{ description := "received", ingredientFacts := [.Out (.func f args)] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        have hvalEq : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) =
            GTerm.func f (args.map fun a => a.eval fun m => registry.theory.normTerm (tv m)) := by
          rw [GStep.conclusion, hirecv] at hconcl
          have heq : GTerm.func f (args.map fun a =>
                a.eval fun m => registry.theory.normTerm (tv m)) =
              registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
            simpa [AttackerRules.irecv, AttackerRules.x, AttackerRules.x_id,
              hevalT (.KD AttackerRules.x) (hlaw.metaVar _), GFactPattern.eval] using hconcl
          exact heq.symm
        have hOutPrem : GFact.Out (GTerm.func f (args.map fun a =>
            a.eval fun m => registry.theory.normTerm (tv m))) ∈ (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.Out AttackerRules.x, ?_, ?_⟩
          · rw [hirecv]; simp [AttackerRules.irecv]
          · simpa [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hvalEq]
              using hevalT (.Out AttackerRules.x) (hlaw.metaVar _)
        refine ⟨p, hpi, state0, hpre0, ?_⟩
        rw [GTheory.normFact_evalT, hlaw.factEvalT tv _ (by simpa using hokq)]
        simpa [GFactPattern.eval, GTermPattern.eval_func] using
          htrans.premise_avail _ hOutPrem
      · -- a destruction rule `[KD carrier, KU keys…] --> [KD ?rid]`
        have hcarrierMem := hshape.carrier_mem
        have hrhsMem := hshape.rhs_mem
        have hokCarrier : ok carrier = true := hkdOK _ hrule carrier (Or.inl hcarrierMem)
        have hkeyMem : ∀ k ∈ keys,
            (GFactPattern.KU k : GFactPattern Sig) ∈ (dt[p]'hp).lawfulRule.rule.premises :=
          fun k hk => hshape.key_mem hk
        have hokKey : ∀ k ∈ keys, ok k = true :=
          fun k hk => hkuOK _ hrule k (Or.inl (hkeyMem k hk))
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        set ceil := ctxTermCeil ctx with hceildef
        set val : Sig.TermValuation :=
          fun m => registry.theory.normTerm ((dt[p]'hp).valuation m) with hvaldef
        set tv' : Sig.TermValuation :=
          fun id => if ceil ≤ id.val then val ⟨id.val - ceil⟩ else tv id with htv'def
        -- (A) the producer's rhs valuation is the query term
        have hridEq : val rid =
            GTerm.func f (args.map fun a => a.eval fun m => registry.theory.normTerm (tv m)) := by
          have hc := hconcl
          rw [GStep.conclusion, hshape.1] at hc
          have heq : GTerm.func f (args.map fun a =>
              a.eval fun m => registry.theory.normTerm (tv m)) = val rid := by
            simpa [GFactPattern.eval, GTermPattern.eval_metaVar,
              hevalT (.KD (GTermPattern.metaVar rid)) (by simpa using hlaw.metaVar rid),
              hvaldef] using hc
          exact heq.symm
        -- the query term's metavariables live below `ceil`, so `tv'` agrees with `tv` there
        have htEvalRaw : (GTermPattern.func f args : Sig.GTermPattern).eval tv' =
            (GTermPattern.func f args : Sig.GTermPattern).eval tv :=
          GTermPattern.eval_congr _ (fun id hid => by
            have : id.val < ceil :=
              le_ctxTermCeil_of_mem hknowledge (by
                simpa [Constraint.termMetas, GFactPattern.metas] using hid)
            simp only [htv'def]; rw [ite_eq_right (by omega)])
        have htEval : registry.theory.normTerm
            ((GTermPattern.func f args : Sig.GTermPattern).eval tv') =
            GTerm.func f (args.map fun a => a.eval fun m => registry.theory.normTerm (tv m)) := by
          rw [htEvalRaw, hlaw.normTerm_eval tv _ hokq, GTermPattern.eval_func]
        -- (B) `shift` composed with the match substitution `θ`, normalized at `tv'`,
        -- recovers evaluation at the producer's normalized valuation.
        set shift : TermMetaId → Sig.GTermPattern := fun id => .metaVar ⟨id.val + ceil⟩ with hshiftdef
        set θ : TermMetaId → Sig.GTermPattern :=
          Bindings.toSubst [(⟨rid.val + ceil⟩, (GTermPattern.func f args : Sig.GTermPattern))]
          with hθdef
        have hθ_rid : θ ⟨rid.val + ceil⟩ = (GTermPattern.func f args : Sig.GTermPattern) := by
          simp [hθdef, Bindings.toSubst, Bindings.lookup]
        have hθ_other : ∀ j : TermMetaId, j ≠ ⟨rid.val + ceil⟩ → θ j = GTermPattern.metaVar j := by
          intro j hj
          simp [hθdef, Bindings.toSubst, Bindings.lookup, Ne.symm hj]
        have hcompose : ∀ id : TermMetaId,
            registry.theory.normTerm (((shift id).subst θ).eval tv') = val id := by
          intro id
          simp only [hshiftdef, GTermPattern.subst_metaVar]
          by_cases hir : id = rid
          · subst hir; rw [hθ_rid, htEval, hridEq]
          · have hjne : (⟨id.val + ceil⟩ : TermMetaId) ≠ ⟨rid.val + ceil⟩ := by
              intro h; apply hir
              have hv : id.val = rid.val := by simpa using congrArg TermMetaId.val h
              cases id; cases rid; simp_all
            rw [hθ_other _ hjne, GTermPattern.eval_metaVar]
            show registry.theory.normTerm (tv' ⟨id.val + ceil⟩) = val id
            simp only [htv'def]
            rw [ite_eq_left (Nat.le_add_left ceil id.val)]
            simp only [Nat.add_sub_cancel, hvaldef]
            exact registry.theory.normTerm_idempotent _
        have hbridge : ∀ x : Sig.GTermPattern, ok x = true →
            registry.theory.normTerm (((x.subst shift).subst θ).eval tv') = x.eval val := by
          intro x hx
          have h1 : ((x.subst shift).subst θ).eval tv' =
              x.eval fun id => ((shift id).subst θ).eval tv' := by
            rw [GTermPattern.eval_subst, GTermPattern.eval_subst]
            exact GTermPattern.eval_congr x fun id _ => (GTermPattern.eval_subst _ _ _).symm
          rw [h1, hlaw.normTerm_eval _ x hx]
          exact GTermPattern.eval_congr x fun id _ => hcompose id
        -- (C) the parsed DeconRule for this rule is in deconstructionRules
        have hrmem : ({ carrier := carrier, keys := keys, rhs := .metaVar rid } : DeconRule Sig)
            ∈ deconstructionRules registry :=
          hshape.mem_deconstructionRules hrule
        -- (D) the producer's premises: KD(carrier) and KU(each key)
        have hcarrierPrem : GFact.KD (carrier.eval val) ∈ (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          exact ⟨.KD carrier, hcarrierMem,
            by simpa [GFactPattern.eval, hvaldef] using
              hevalT (.KD carrier) (by simpa using hokCarrier)⟩
        have hkeyPrem : ∀ k ∈ keys, GFact.KU (k.eval val) ∈ (dt[p]'hp).premise := by
          intro k hk
          rw [GStep.mem_premise]
          exact ⟨.KU k, hkeyMem k hk,
            by simpa [GFactPattern.eval, hvaldef] using
              hevalT (.KU k) (by simpa using hokKey k hk)⟩
        -- (E) the matching deconstruct case is present in deconCases, and is realized
        refine ⟨{ description := "deconstruct",
                  ingredientFacts :=
                    .KD ((carrier.subst shift).subst θ) ::
                      keys.map (fun k => .KU ((k.subst shift).subst θ)) },
          List.mem_cons_of_mem _ (List.mem_filterMap.mpr
            ⟨{ carrier := carrier, keys := keys, rhs := .metaVar rid }, hrmem, ?_⟩), ?_⟩
        · -- the deconstruct case is exactly what the derived alternatives emit for this rule
          simp only [hshiftdef, GTermPattern.subst_metaVar]
          rfl
        · refine FactSourceCase.realized_of_reachable _ tv iv henv hq tv' ?_ ?_
          · intro c hc id hid
            simp only [htv'def]
            rw [ite_eq_right (by have := le_ctxTermCeil_of_mem hc hid; omega)]
          · intro G hG
            simp only [List.mem_cons, List.mem_map] at hG
            rcases hG with rfl | ⟨k, hk, rfl⟩
            · refine ⟨p, hpi, state0, hpre0, ?_⟩
              rw [GTheory.normFact_evalT]
              show (GFactPattern.KD ((carrier.subst shift).subst θ)).evalT
                registry.theory tv' ∈ state0
              rw [GFactPattern.evalT, registry.theory.normFact_eq]
              simpa [GFactPattern.eval, GFact.mapTerms, hbridge carrier hokCarrier] using
                htrans.premise_avail _ hcarrierPrem
            · refine ⟨p, hpi, state0, hpre0, ?_⟩
              rw [GTheory.normFact_evalT]
              show (GFactPattern.KU ((k.subst shift).subst θ)).evalT
                registry.theory tv' ∈ state0
              rw [GFactPattern.evalT, registry.theory.normFact_eq]
              simpa [GFactPattern.eval, GFact.mapTerms, hbridge k (hokKey k hk)] using
                htrans.premise_avail _ (hkeyPrem k hk)
    | metaVar _ => simp [derivedAlternatives] at hcases
    | concrete _ => simp [derivedAlternatives] at hcases
  | In _ => simp [derivedAlternatives] at hcases
  | Out _ => simp [derivedAlternatives] at hcases
  | Fr _ => simp [derivedAlternatives] at hcases
  | ProtoFact _ _ => simp [derivedAlternatives] at hcases

/-! ### The pattern-local gate for the derived alternatives -/

/-- **The gate.**  The old flag first (iota for the carriers that used to pass); else the three
things the derivation reads modulo the theory are built from symbols the carrier is
argument-wise at: every `KD` pattern of the registry (the deconstruction carriers), every `KU`
pattern of the registry (the construction conclusions and the destruction keys), and the query
itself. -/
def derivedGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool)
    (F : GFactPattern Sig) : Bool :=
  kdPatternsB registry (GTermPattern.argwiseAlong argwise)
    && kuPatternsB registry (GTermPattern.argwiseAlong argwise)
    && okFact (GTermPattern.argwiseAlong argwise) F

/-- **The prove-once theorem under the pattern-local gate.**  Sound for any carrier that is
argument-wise at the symbols `argwise` admits — a certified rewrite theory at
`argwise := R.isOpaque` — whenever the gate decides. -/
theorem derivedAlternatives_sound_along (registry : GRuleRegistry Sig)
    (hstd : registry.Standard) {argwise : Sig.FunSym → Bool}
    (hal : ArgwiseAt registry.theory argwise) (F : GFactPattern Sig)
    (hgate : derivedGateAlong registry argwise F = true) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      derivedAlternatives registry F ctx = some cases →
      ∀ {querySlot : TimeMetaId}, Constraint.factInState F querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  rw [derivedGateAlong, Bool.and_eq_true, Bool.and_eq_true] at hgate
  obtain ⟨⟨hkd, hku⟩, hFok⟩ := hgate
  exact derivedAlternatives_sound_law registry hstd hal.patternLaw
    (argClosed_argwiseAlong argwise) (kdPatternsOK_of_kdPatternsB hkd)
    (kuPatternsOK_of_kuPatternsB hku) F hFok

/-- The pattern-local derived gate is open at the free theory's own `argwise`, for every
registry and every query — the tripwire for this file's last gate. -/
theorem derivedGateAlong_free (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    derivedGateAlong registry (GTheory.free Sig).argwise F = true := by
  rw [derivedGateAlong, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨kdPatternsB_free registry _ pat_argwiseAlong_free,
    kuPatternsB_free registry _ pat_argwiseAlong_free⟩,
    okFact_of_all pat_argwiseAlong_free F⟩

/-! ## Packaging + per-fact composability -/

/-- **The derived refinement under the pattern-local gate** — for a carrier that is
argument-wise at the symbols the derivation reads (`ArgwiseAt`), with the gate decided on
the registry and the query. -/
def derivedRefinement_along (registry : GRuleRegistry Sig) (_hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (_hal : ArgwiseAt registry.theory argwise)
    (F : GFactPattern Sig) (_hgate : derivedGateAlong registry argwise F = true) :
    RefinedSources registry F where
  alternatives := derivedAlternatives registry F

/-- The certificate of `derivedRefinement_along`. -/
theorem derivedRefinement_along_sound (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (F : GFactPattern Sig) (hgate : derivedGateAlong registry argwise F = true) :
    (derivedRefinement_along registry hstd hal F hgate).Sound :=
  derivedAlternatives_sound_along registry hstd hal F hgate

/-- **Derived sources under the pattern-local gate**: the `rawSources` covering, refined
**only when `F` grounds** (otherwise `refined = none`, so `hasRefinement` stays false and the
fact is flagged, not chased into a loop) *and* the gate decides.

The carrier enters only through its `ArgwiseAt` law, and the gate asks about the `KD`/`KU`
patterns the derivation actually reads plus the query — so a model with equations keeps its
derived refinement for every fact built from symbols the carrier is argument-wise at, and
declines (to `rawSources`) only for the facts that genuinely mention a collapsing symbol.
A free carrier is argument-wise everywhere (`GTheory.free_argwiseAt`, `argwiseAlong_all`), so
it keeps the refinement for every grounding fact. -/
def derivedSources_along (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (F : GFactPattern Sig) : Sources registry F :=
  if hgate : derivedGateAlong registry argwise F = true then
    if factGrounds registry F then
      { registry.rawSources F with
          refined := some (derivedRefinement_along registry hstd hal F hgate) }
    else
      registry.rawSources F
  else
    registry.rawSources F

/-- Source resolution with the pattern-local derived refinement as a **middle fallback**: a
matching user refinement wins; else the derived one (where the fact grounds); else raw
sources.  So manual `SourceRefinement`s are needed only for atomic / open-chain facts. -/
def resolveSourcesDerived_along (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) : Sources registry F :=
  match (registry.resolveSources refs F).refined with
  | some _ => registry.resolveSources refs F          -- a user refinement matched
  | none => derivedSources_along registry hstd hal F  -- else use the derived refinement

/-- The certificate of `derivedSources_along`. -/
theorem derivedSources_along_sound (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (F : GFactPattern Sig) : (derivedSources_along registry hstd hal F).Sound := by
  unfold derivedSources_along
  split
  · rename_i hgate
    split
    · exact (registry.rawSources_sound F).withRefined
        (derivedRefinement_along_sound registry hstd hal F hgate)
    · exact registry.rawSources_sound F
  · exact registry.rawSources_sound F

/-- The certificate of `resolveSourcesDerived_along`, for sound refinements. -/
theorem resolveSourcesDerived_along_sound (registry : GRuleRegistry Sig)
    (hstd : registry.Standard) {argwise : Sig.FunSym → Bool}
    (hal : ArgwiseAt registry.theory argwise) {refs : List (SourceRefinement registry)}
    (hrefs : ∀ r ∈ refs, r.Sound) (F : GFactPattern Sig) :
    (resolveSourcesDerived_along registry hstd hal refs F).Sound := by
  unfold resolveSourcesDerived_along
  split
  · exact registry.resolveSources_sound hrefs F
  · exact derivedSources_along_sound registry hstd hal F

end TamaleanCore.DerivedSources

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- **A certified rewrite theory is argument-wise at its opacity gate** — `R.gated` verbatim.
This is the carrier-side obligation of the pattern-local anchoring gate
(`DerivedSources.anchoredGateAlong`), discharged once for every `ofRTheory` carrier; a
destructor layer (`RTheory.withDestructors`) is one, at `destrOpaque`.  Nothing is assumed
about symbols the gate rejects — over the full DH carrier `exp`/`mult` genuinely normalize,
and the anchored source for `sign(format(…))` never asks about them. -/
theorem GTheory.ofRTheory_argwiseAt (R : RTheory Sig.toGTermSignature) :
    DerivedSources.ArgwiseAt (GTheory.ofRTheory R) R.isOpaque :=
  ⟨R.gated.fresh, R.gated.const, R.gated.argwise⟩

section

open TamaleanCore.Refutation.Checker TamaleanCore.RawSources

/-- The anchored `KD` refinement stated on a certified rewrite theory's **own data**: with
`registry.theory = GTheory.ofRTheory R` (by `rfl` for a frontend model), the pattern-local
gate at `R.isOpaque` — decided by `decide` — is all a model owes. -/
theorem DerivedSources.anchoredReceived_sound_ofRTheory {registry : GRuleRegistry Sig}
    (hstd : registry.Standard) {R : RTheory Sig.toGTermSignature}
    (hT : registry.theory = GTheory.ofRTheory R) (t : Sig.GTermPattern)
    (hgate : DerivedSources.anchoredGateAlong registry R.isOpaque t = true) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
      DerivedSources.SelfAnchored registry dt t →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      (some [{ description := "received (anchored)", ingredientFacts := [.Out t] }] :
        Option (List (FactSourceCase Sig))) = some cases →
    ∀ {querySlot : TimeMetaId}, Constraint.factInState (.KD t) querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) :=
  DerivedSources.anchoredReceived_sound_along registry hstd
    (hT ▸ GTheory.ofRTheory_argwiseAt R) t hgate

end

end TamaleanCore
