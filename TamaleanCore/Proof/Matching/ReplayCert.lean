import TamaleanCore.Proof.Matching.Match
import TamaleanCore.Proof.Matching.BackwardSearch

/-!
# Replay certificates (Phase A output / Phase B input)

The shared object of the search/proof split.  A certificate records, for the
antecedent query and each fact query reached, **which registered rule** produced
it (by its *index* in `registry.rules`, so Phase B can target the right case of
the registry split) and the **source pattern** it matched — then either emits
the consequent `C` directly or chases one premise, whose own producers are
covered by a sub-certificate.

Rules *not* named by the certificate are refuted during replay by `clash`
(`GTheory.clashAction_sound`/`GTheory.clashFact_sound`); the certificate only needs to
witness the non-clashing producers.  Storing the index + source pattern (rather
than the rule value or the bindings) keeps Phase B free of `DecidableEq` on
rules and lets it re-derive the bindings by re-matching.

The search here is **untrusted** (`partial`, compiled): its only job is to find
a certificate.  Phase B re-checks everything against the verified primitives.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- Index-aware source enumeration
-- ============================================================================

/-- Producers of an action `query`, as `(ruleIndex, matchedActionPattern, bindings)`. -/
def GRuleRegistry.actionSourcesIdx (registry : GRuleRegistry Sig)
    (query : GActionPattern Sig) : List (Nat × GActionPattern Sig × Bindings Sig) :=
  (List.range registry.rules.length).flatMap fun i =>
    match registry.rules[i]? with
    | none => []
    | some lr => lr.rule.actions.filterMap fun ap =>
        (matchActionPat ap query []).map fun σ => (i, ap, σ)

/-- Producers of a fact `query`, as `(ruleIndex, matchedFactPattern, bindings)`. -/
def GRuleRegistry.factSourcesIdx (registry : GRuleRegistry Sig)
    (query : GFactPattern Sig) : List (Nat × GFactPattern Sig × Bindings Sig) :=
  (List.range registry.rules.length).flatMap fun i =>
    match registry.rules[i]? with
    | none => []
    | some lr => lr.rule.conclusions.filterMap fun fp =>
        (matchFactPat fp query []).map fun σ => (i, fp, σ)

-- ============================================================================
-- Certificate
-- ============================================================================

/-- How one fact producer leads to the consequent: emit it from this rule, or
chase one of the rule's premises (covered, in turn, by `sub`). -/
inductive FactSource (Sig : GProtocolSignature) where
  | emit (ruleIdx : Nat) (src : GFactPattern Sig)
  | chase (ruleIdx : Nat) (src : GFactPattern Sig) (premise : GFactPattern Sig)
      (sub : List (FactSource Sig))

/-- A fact query closes when *every* producer closes: one `FactSource` each. -/
abbrev FactCert (Sig : GProtocolSignature) := List (FactSource Sig)

/-- The top-level (antecedent action) counterpart of `FactSource`. -/
inductive ActionSource (Sig : GProtocolSignature) where
  | emit (ruleIdx : Nat) (src : GActionPattern Sig)
  | chase (ruleIdx : Nat) (src : GActionPattern Sig) (premise : GFactPattern Sig)
      (sub : FactCert Sig)

abbrev ActionCert (Sig : GProtocolSignature) := List (ActionSource Sig)

/-- An action source is a `chase` (vs an `emit` at the antecedent step).  A
certificate all of whose sources are chases produces its consequent *strictly
before* the antecedent timepoint. -/
def ActionSource.isChase : ActionSource Sig → Bool
  | .chase .. => true
  | .emit .. => false

-- ============================================================================
-- The (untrusted) search producing a certificate
-- ============================================================================

/-- Does rule `lr`, under bindings `σ` (covered by the matched source's metas),
emit the consequent `C` directly? -/
private def emitsConsequent (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (srcMetas : List TermMetaId) (C : GActionPattern Sig) : Bool :=
  lr.rule.actions.any fun a2 =>
    a2.metas.all (· ∈ srcMetas) && decide (a2.subst σ.toSubst = C)

mutual

/-- Cover every producer of fact query `F`; `none` if any cannot be closed. -/
partial def reachFactCert (registry : GRuleRegistry Sig) (C : GActionPattern Sig) :
    Nat → GFactPattern Sig → Option (FactCert Sig)
  | fuel, F =>
    (registry.factSourcesIdx F).mapM fun (i, src, σ) =>
      reachFactSource registry C fuel i src σ

/-- Close one fact producer `(i, src, σ)`: emit `C`, or chase a covered premise. -/
partial def reachFactSource (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) (i : Nat) (src : GFactPattern Sig) (σ : Bindings Sig) :
    Option (FactSource Sig) :=
  match registry.rules[i]? with
  | none => none
  | some lr =>
    if emitsConsequent lr σ src.metas C then
      some (.emit i src)
    else
      match fuel with
      | 0 => none
      | n + 1 =>
        lr.rule.premises.findSome? fun p =>
          if p.metas.all (· ∈ src.metas) then
            (reachFactCert registry C n (p.subst σ.toSubst)).map fun sub => .chase i src p sub
          else none

end

/-- Trace the antecedent action `Q` to its emitters, producing a certificate. -/
partial def GRuleRegistry.backwardCert (registry : GRuleRegistry Sig)
    (C : GActionPattern Sig) (fuel : Nat) (Q : GActionPattern Sig) :
    Option (ActionCert Sig) :=
  (registry.actionSourcesIdx Q).mapM fun (i, src, σ) =>
    match registry.rules[i]? with
    | none => none
    | some lr =>
      if emitsConsequent lr σ src.metas C then
        some (.emit i src)
      else
        lr.rule.premises.findSome? fun p =>
          if p.metas.all (· ∈ src.metas) then
            (reachFactCert registry C fuel (p.subst σ.toSubst)).map fun sub => .chase i src p sub
          else none

end TamaleanCore
