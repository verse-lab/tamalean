import TamaleanCore.Match

/-!
# Phase-A backward search

The untrusted search that, given an antecedent action query and a consequent
action, produces a *certificate*: the backward-reasoning tree later replayed
into a kernel proof (Phase B).

The search is the AND-OR tree of origination:

* **AND over sources** — an observed action/fact was produced by *some*
  registered rule, so the certificate must cover *every* matching source
  (`List.mapM` over `actionSources`/`factSources`: all must close);
* **OR within a source** — a source closes either by *emitting* the consequent
  directly, or by *chasing* one of its premises back to a producer
  (`List.findSome?` over the premises: pick the one that leads to closure).

The matcher threads bindings so a rule's parameters stay consistent between the
fact it produced and the action it emits.  `fuel` bounds the depth.

This module is meta-level / untrusted: nothing here needs to be sound, since
its only output is a certificate that Phase B checks.  Hence `partial def` and
`#eval`/`#guard`-style testing rather than `rfl`.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- How one registry source of a queried fact/action leads to the consequent.

* `emit rule σ` — `rule` (a source of the query) itself emits the consequent
  under bindings `σ`;
* `chase rule σ premise sub` — `rule` produced the query under `σ`; we chase
  one of its premises, whose every source closes (`sub`). -/
inductive SourceCert (Sig : GProtocolSignature) where
  | emit (rule : GLawfulProtocolRule Sig) (bindings : Bindings Sig)
  | chase (rule : GLawfulProtocolRule Sig) (bindings : Bindings Sig)
      (premise : GFactPattern Sig) (sub : List (SourceCert Sig))

/-- A whole-query certificate: one `SourceCert` per source of the query (all
must close). -/
abbrev Certificate (Sig : GProtocolSignature) := List (SourceCert Sig)

-- ============================================================================
-- The search
-- ============================================================================

mutual

/-- Show that one source of the current query reaches the consequent. -/
partial def reachSource (registry : GRuleRegistry Sig) (consequent : GActionPattern Sig)
    (fuel : Nat) (src : Source Sig) : Option (SourceCert Sig) :=
  -- does this source's rule emit the consequent, consistently with its bindings?
  match src.rule.rule.actions.findSome? (fun ap => matchActionPat ap consequent src.bindings) with
  | some bnd => some (.emit src.rule bnd)
  | none =>
    match fuel with
    | 0 => none
    | fuel + 1 =>
      -- otherwise chase some premise back to its producers
      src.subgoals.findSome? fun p =>
        (solveFact registry consequent fuel p).map (.chase src.rule src.bindings p)

/-- Trace a queried fact to its producers — every source must close. -/
partial def solveFact (registry : GRuleRegistry Sig) (consequent : GActionPattern Sig)
    (fuel : Nat) (query : GFactPattern Sig) : Option (Certificate Sig) :=
  (registry.factSources query).mapM (reachSource registry consequent fuel)

end

/-- Trace the observed antecedent action to its emitters — every source must
close — yielding the property's certificate. -/
partial def GRuleRegistry.backwardSearch (registry : GRuleRegistry Sig)
    (antecedent : GActionPattern Sig) (consequent : GActionPattern Sig)
    (fuel : Nat := 10) : Option (Certificate Sig) :=
  (registry.actionSources antecedent).mapM (reachSource registry consequent fuel)

-- ============================================================================
-- Certificate rendering and summaries (for inspection / testing)
-- ============================================================================

mutual

/-- The rule names along a source certificate, depth-first. -/
def SourceCert.ruleNames : SourceCert Sig → List String
  | .emit r _ => [r.name]
  | .chase r _ _ sub => r.name :: SourceCert.ruleNamesList sub

def SourceCert.ruleNamesList : List (SourceCert Sig) → List String
  | [] => []
  | c :: cs => c.ruleNames ++ SourceCert.ruleNamesList cs

end

/-- All rule names appearing in a certificate, depth-first. -/
def Certificate.ruleNames (cert : Certificate Sig) : List String :=
  cert.flatMap SourceCert.ruleNames

mutual

def SourceCert.render : SourceCert Sig → String
  | .emit r _ => s!"{r.name} ⊢ emits consequent"
  | .chase r _ p sub =>
    s!"{r.name} ⊢ chase {p} ⇒ [{String.intercalate "; " (SourceCert.renderList sub)}]"

def SourceCert.renderList : List (SourceCert Sig) → List String
  | [] => []
  | c :: cs => c.render :: SourceCert.renderList cs

end

def Certificate.render (cert : Certificate Sig) : String :=
  String.intercalate " ∧ " (SourceCert.renderList cert)

end TamaleanCore
