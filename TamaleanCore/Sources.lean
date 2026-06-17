import TamaleanCore.CertCheck

/-!
# Raw sources for the covering (message-deduction) direction

For reachability we ask *"is fact `F` producible?"* and exhibit **one** source
chain (`factSourcesIdx`, match-based).  For secrecy / message deduction we ask the
dual: *"`F` is producible **only** these ways"* — we must **cover every** producer
of `F` (each branch then leads to some action on the property side, or is
impossible).

A `Sources registry F` *is* that covering set: a list of rules, proven to be a
**subset of the registry** and **complete** (every producer of an `F`-match fired
one of them).  `rawSources F` is the auto-computed over-approximation — every rule
whose conclusion does not `clash` `F` (the registry already contains the
materialised attacker deduction rules `kuApply`/`kdApply`/…, so this covers them).

A future **source-refinement** layer (Tamarin's "sources lemmas") lets a user
inject a *smaller* `Sources` for a pattern, carrying its own completeness proof.
We account for it via `SourceRefinement` / `resolveSources`, but pass the **empty**
list for now (so `resolveSources` is exactly `rawSources`).
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- A rule list `rules` **covers** the producers of a fact pattern `F`: in any
valid trace, a step concluding a fact matching `F` fired one of `rules`.  This is
the completeness contract a covering search relies on — and the soundness
obligation a refinement must discharge. -/
def GRuleRegistry.SourcesCovered (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (rules : List (GLawfulProtocolRule Sig)) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    ∀ {k : Nat} (hk : k < dt.length), ∀ {qv : Sig.TermValuation},
      F.eval qv ∈ (dt[k]'hk).conclusion → (dt[k]'hk).lawfulRule ∈ rules

/-- A **covering set of sources** for a fact pattern `F`: a list of rules that is a
subset of the registry and `SourcesCovered`, bundled with its own proof. -/
structure Sources (registry : GRuleRegistry Sig) (F : GFactPattern Sig) where
  /-- The covering rules. -/
  rules : List (GLawfulProtocolRule Sig)
  /-- They are genuine registry rules. -/
  subset : rules ⊆ registry.rules
  /-- They cover every producer of an `F`-match in a valid trace. -/
  complete : registry.SourcesCovered F rules

/-- **Auto-computed raw sources** (over-approximation): every registry rule with a
conclusion that does not `clash` `F`.  A step concluding an `F`-match has a
non-`clash`ing conclusion (`clash_sound`) and fires a registered rule
(`rule_mem_of_mem`), so it lands in the filter — hence `complete`. -/
def GRuleRegistry.rawSources (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    Sources registry F where
  rules := registry.rules.filter fun lr => lr.rule.conclusions.any fun fp => ! fp.clash F
  subset := fun _ ha => (List.mem_filter.mp ha).1
  complete := by
    intro dt htr k hk qv hg
    obtain ⟨fp, hfpmem, hfpev⟩ := GStep.mem_conclusion.mp hg
    have hncl : (! fp.clash F) = true := by
      cases hc : fp.clash F with
      | false => rfl
      | true => exact absurd hfpev (GFactPattern.clash_sound hc (dt[k]'hk).valuation qv)
    exact List.mem_filter.mpr ⟨registry.rule_mem_of_mem htr (List.getElem_mem hk),
      List.any_eq_true.mpr ⟨fp, hfpmem, hncl⟩⟩

/-- **One covering step** (the atom of the covering induction).  A fact `F` present
in a reachable state was produced by an *earlier* step `p` that fired one of the
covering `rules`, `p`'s side conditions held, and `p`'s own premises were
available before it — the recursion target for the next covering step.  Combines
`fact_origin`, `Sources.complete`, and `GTransition.premise_avail`.  The side
conditions are what let an *impossible* source be ruled out (e.g. `pub`'s
`isConst` cannot hold for a fresh secret). -/
theorem Sources.producer {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {s₁ : GState Sig} (hpre : GSteps registry initialState (dt.take i) s₁)
    {qv : Sig.TermValuation} (hmem : F.eval qv ∈ s₁) :
    ∃ p, ∃ hp : p < dt.length, p < i ∧ (dt[p]'hp).lawfulRule ∈ S.rules ∧
      F.eval qv ∈ (dt[p]'hp).conclusion ∧ (dt[p]'hp).sideConditionsHold ∧
      ∃ s₀, GSteps registry initialState (dt.take p) s₀ ∧ ∀ f ∈ (dt[p]'hp).premise, f ∈ s₀ := by
  obtain ⟨p, hp, hpi, hconcl, _, hside⟩ := fact_origin hpre hmem
  obtain ⟨sf, hsteps⟩ := htr
  obtain ⟨s₀, _, hpre₀, htrans⟩ := hsteps.decompose hp
  exact ⟨p, hp, hpi, S.complete ⟨sf, hsteps⟩ hp hconcl, hconcl, hside, s₀, hpre₀,
    htrans.premise_avail⟩

/-- A fact whose covering sources are **empty** is never produced — hence never in
any reachable state.  (The base/impossible leaf of a covering search; e.g. a `KU`
goal all of whose sources `clash`.) -/
theorem Sources.unreachable_of_empty {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) (hempty : S.rules = []) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} {s₁ : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) s₁) {qv : Sig.TermValuation}
    (hmem : F.eval qv ∈ s₁) : False := by
  obtain ⟨_, _, _, hrule, _⟩ := S.producer htr hpre hmem
  simp [hempty] at hrule

/-- A user-provable **source refinement** (Tamarin's "sources lemma"): a sharper
`Sources` for facts matching `pattern`.  Injecting one tightens / terminates a
covering search; `frFromFresh` is the spirit of it for `Fr`. -/
structure SourceRefinement (registry : GRuleRegistry Sig) where
  pattern : GFactPattern Sig
  sources : Sources registry pattern

/-- The covering sources for `F`: the first registered refinement whose pattern is
`F`, else the auto-computed raw sources.  Returns a `Sources registry F` — so its
completeness travels with it.  With no refinements this is exactly `rawSources`. -/
def GRuleRegistry.resolveSources (registry : GRuleRegistry Sig) :
    List (SourceRefinement registry) → (F : GFactPattern Sig) → Sources registry F
  | [], F => registry.rawSources F
  | r :: rest, F => if h : r.pattern = F then h ▸ r.sources else registry.resolveSources rest F

-- ============================================================================
-- Recursive covering (the message-deduction backward analysis)
-- ============================================================================

/-- **Covering** a fact pattern `F` to a terminal predicate `P` on rules, within
`fuel` recursion depth.  Every covering source of `F` is either a **terminal** rule
(`P R`), **impossible** (`Imp F R` — it cannot actually produce `F` in this trace,
e.g. `pub`/`gen_fresh`/`kuApply` for a fresh secret), or **recurses** onto one of
that rule's premises.  `P` and `Imp` are left to the property side, so the engine
stays protocol-agnostic. -/
def GRuleRegistry.Covered (registry : GRuleRegistry Sig) (P : GLawfulProtocolRule Sig → Prop)
    (Imp : GFactPattern Sig → GLawfulProtocolRule Sig → Prop)
    (refs : List (SourceRefinement registry)) : Nat → GFactPattern Sig → Prop
  | 0, F => ∀ R ∈ (registry.resolveSources refs F).rules, P R ∨ Imp F R
  | n + 1, F => ∀ R ∈ (registry.resolveSources refs F).rules,
      P R ∨ Imp F R ∨ ∃ G ∈ R.rule.premises, registry.Covered P Imp refs n G

/-- **Covering soundness.**  If `F` is covered to terminal `P` / impossible `Imp`,
then in any valid trace where `F`'s instance is reachable, some step fired a
`P`-rule.  `hImp` discharges the impossible leaves using the producer's conclusion
and side conditions (where `pub_not_producer` etc. + `IsFresh` plug in).  By
induction on fuel: `Sources.producer` gives the (earlier) producer; a terminal rule
witnesses `P`, an impossible one is refuted by `hImp`, a recursing one had its
premise available so the IH applies one step down. -/
theorem GRuleRegistry.Covered_sound (registry : GRuleRegistry Sig)
    (P : GLawfulProtocolRule Sig → Prop)
    (Imp : GFactPattern Sig → GLawfulProtocolRule Sig → Prop)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hImp : ∀ {F : GFactPattern Sig} {p : Nat} (hp : p < dt.length),
      Imp F (dt[p]'hp).lawfulRule → ∀ {qv : Sig.TermValuation},
      F.eval qv ∈ (dt[p]'hp).conclusion → (dt[p]'hp).sideConditionsHold → False) :
    ∀ (n : Nat) (F : GFactPattern Sig), registry.Covered P Imp refs n F →
    ∀ {i : Nat} {s₁ : GState Sig}, GSteps registry initialState (dt.take i) s₁ →
    ∀ {qv : Sig.TermValuation}, F.eval qv ∈ s₁ →
    ∃ p, ∃ hp : p < dt.length, p < i ∧ P (dt[p]'hp).lawfulRule := by
  intro n
  induction n with
  | zero =>
    intro F hcov i s₁ hpre qv hmem
    simp only [GRuleRegistry.Covered] at hcov
    obtain ⟨p, hp, hpi, hrule, hconcl, hside, _⟩ :=
      (registry.resolveSources refs F).producer htr hpre hmem
    rcases hcov _ hrule with hP | himp
    · exact ⟨p, hp, hpi, hP⟩
    · exact (hImp hp himp hconcl hside).elim
  | succ n ih =>
    intro F hcov i s₁ hpre qv hmem
    simp only [GRuleRegistry.Covered] at hcov
    obtain ⟨p, hp, hpi, hrule, hconcl, hside, s₀, hpre₀, hprem⟩ :=
      (registry.resolveSources refs F).producer htr hpre hmem
    rcases hcov _ hrule with hP | himp | ⟨G, hGmem, hGcov⟩
    · exact ⟨p, hp, hpi, hP⟩
    · exact (hImp hp himp hconcl hside).elim
    · have hGs₀ : G.eval (dt[p]'hp).valuation ∈ s₀ :=
        hprem _ (GStep.mem_premise.mpr ⟨G, hGmem, rfl⟩)
      obtain ⟨p', hp', hp'i, hP'⟩ := ih G hGcov hpre₀ hGs₀
      exact ⟨p', hp', Nat.lt_trans hp'i hpi, hP'⟩

-- ============================================================================
-- Thin term-facing layer (message deduction, à la Tamarin)
-- ============================================================================

/-!
Refinements are most natural to *state* over **terms** — "the intruder can
construct a term matching `t` only via these ingredients" — even though the engine
reasons over facts.  A user provides a `TermSourceRefinement` instance: the term
pattern (the class index), its **ingredients** (the covering rules the search
branches over), and a **soundness** proof; it expands to a fact-level
`SourceRefinement` for `KU t`.  Since `KU` is just a fact constructor, this adds no
power and no soundness surface — only the Tamarin-style term-first phrasing.
-/

/-- A user-stated **term source refinement** (a Tamarin "sources lemma") for the
intruder *constructing* a term matching `t`: the `ingredients` are the only rules
that can produce `KU t` (so the covering search branches over just these),
justified by `sound`.  A class so the search can resolve it by the term pattern. -/
class TermSourceRefinement (registry : GRuleRegistry Sig) (t : Sig.GTermPattern) where
  /-- The covering rules — what the intruder needs to construct `t`. -/
  ingredients : List (GLawfulProtocolRule Sig)
  /-- They are genuine registry rules. -/
  subset : ingredients ⊆ registry.rules
  /-- They cover every producer of `KU t`. -/
  sound : registry.SourcesCovered (.KU t) ingredients

/-- Expand a term refinement into the fact-level `SourceRefinement` for `KU t`. -/
def TermSourceRefinement.toRefinement {registry : GRuleRegistry Sig} (t : Sig.GTermPattern)
    [inst : TermSourceRefinement registry t] : SourceRefinement registry :=
  ⟨.KU t, ⟨inst.ingredients, inst.subset, inst.sound⟩⟩

end TamaleanCore
