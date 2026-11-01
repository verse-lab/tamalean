module

public import Tamalean.Engine.Normalized.Registry

/-!
# Pattern matching and registry source enumeration

The data layer of backward search (plan Step 3b): match a rule's *schema
pattern* (whose meta variables are the rule's parameters) against a *query
pattern* (whose meta variables are the property's universally-quantified
variables and any values left undetermined by earlier matches), solving for the
schema parameters.

The matcher is a *projection* matcher (as in the registry prototype): a schema
meta binds to whatever query pattern sits opposite it, structured patterns are
matched congruently, and a structured schema pattern facing a bare query meta
*fails* (it would need a query-meta equation, the planned stage-2 extension).
For the `running_implies_fresh`-style properties this projection suffices,
because every value the proof needs is determined by the observed action.

These are ordinary `def`s, not meta-level code: the same matcher drives the
(untrusted) Phase-A search *and* the Phase-B/3c correctness proofs, so search
and proof reason about one matching notion.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- Bindings of schema parameters (meta IDs) to query-side patterns. -/
abbrev Bindings (Sig : GProtocolSignature) := List (TermMetaId × Sig.GTermPattern)

namespace Bindings

def lookup (σ : Bindings Sig) (p : TermMetaId) : Option Sig.GTermPattern :=
  (σ.find? fun e => decide (e.1 = p)).map (·.2)

/-- Bind `p ↦ q`, or — if `p` is already bound — succeed only if the existing
binding agrees (so non-linear schemas are matched consistently). -/
def bind (p : TermMetaId) (q : Sig.GTermPattern) (σ : Bindings Sig) :
    Option (Bindings Sig) :=
  match σ.lookup p with
  | some old => if old = q then some σ else none
  | none => some ((p, q) :: σ)

/-- Turn bindings into a total substitution: bound metas map to their query
pattern, unbound metas to themselves. -/
def toSubst (σ : Bindings Sig) : TermMetaId → Sig.GTermPattern :=
  fun id => (σ.lookup id).getD (.metaVar id)

end Bindings

-- ============================================================================
-- Term / fact / action pattern matching
-- ============================================================================

mutual

/-- Match a schema term pattern against a query term pattern, solving for the
schema's meta variables. -/
def matchTermPat : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → Option (Bindings Sig)
  | .metaVar p, q, σ => σ.bind p q
  | .fresh n, .fresh m, σ => if n = m then some σ else none
  | .const c, .const d, σ => if c = d then some σ else none
  | .func f xs, .func g ys, σ => if f = g then matchTermPatList xs ys σ else none
  | _, _, _ => none

def matchTermPatList :
    List Sig.GTermPattern → List Sig.GTermPattern → Bindings Sig → Option (Bindings Sig)
  | [], [], σ => some σ
  | x :: xs, y :: ys, σ => (matchTermPat x y σ).bind (matchTermPatList xs ys)
  | _, _, _ => none

end

/-- Match a schema fact pattern against a query fact pattern. -/
def matchFactPat : GFactPattern Sig → GFactPattern Sig → Bindings Sig → Option (Bindings Sig)
  | .In a, .In b, σ | .Out a, .Out b, σ | .Fr a, .Fr b, σ
  | .KD a, .KD b, σ | .KU a, .KU b, σ => matchTermPat a b σ
  | .ProtoFact s as, .ProtoFact s' bs, σ =>
    if s = s' then matchTermPatList as bs σ else none
  | _, _, _ => none

/-- Match a schema action pattern against a query action pattern. -/
def matchActionPat : GActionPattern Sig → GActionPattern Sig → Bindings Sig → Option (Bindings Sig)
  | .Fresh a, .Fresh b, σ | .K a, .K b, σ | .KU a, .KU b, σ => matchTermPat a b σ
  | .ProtoAction s as, .ProtoAction s' bs, σ =>
    if s = s' then matchTermPatList as bs σ else none
  | _, _, _ => none

-- ============================================================================
-- Registry source enumeration
-- ============================================================================

/-- A backward-search source: a registered rule that can produce the queried
fact/action, together with the parameter bindings the match determined.  The
subgoals it introduces are computed on demand by `Source.subgoals`. -/
structure Source (Sig : GProtocolSignature) where
  rule : GLawfulProtocolRule Sig
  bindings : Bindings Sig

/-- The new queries this source introduces: the rule's premises with the match
bindings substituted in (parameters left undetermined remain as the rule's own
meta IDs). -/
def Source.subgoals (src : Source Sig) : List (GFactPattern Sig) :=
  src.rule.rule.premises.map (·.subst src.bindings.toSubst)

/-- All registry rules that can emit an action matching `query`, each with the
bindings the match determined. -/
def GRuleRegistry.actionSources (registry : GRuleRegistry Sig)
    (query : GActionPattern Sig) : List (Source Sig) :=
  registry.rules.flatMap fun lr =>
    lr.rule.actions.filterMap fun ap =>
      (matchActionPat ap query []).map fun σ => ⟨lr, σ⟩

/-- All registry rules that can conclude a fact matching `query`, each with the
bindings the match determined. -/
def GRuleRegistry.factSources (registry : GRuleRegistry Sig)
    (query : GFactPattern Sig) : List (Source Sig) :=
  registry.rules.flatMap fun lr =>
    lr.rule.conclusions.filterMap fun fp =>
      (matchFactPat fp query []).map fun σ => ⟨lr, σ⟩

end Tamalean.Core
