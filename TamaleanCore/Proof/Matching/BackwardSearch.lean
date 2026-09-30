import TamaleanCore.Proof.Matching.Match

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

/-- Does this source's rule emit the consequent, consistently with the
bindings the match already determined? -/
def Source.emits (src : Source Sig) (consequent : GActionPattern Sig) :
    Option (Bindings Sig) :=
  src.rule.rule.actions.findSome? (fun ap => matchActionPat ap consequent src.bindings)

-- The search is fuel-structural: every recursive call strictly decreases the
-- lexicographic measure `(fuel, phase, listLength)`, where the per-function
-- `phase` orders the same-fuel calls and the explicit list helpers
-- (`chasePremises`, `reachAll`) recurse structurally on their list.  Hence it
-- is *total* — it terminates, returning `none` when fuel is exhausted (which
-- costs completeness, never soundness).
mutual

/-- Show that one source of the current query reaches the consequent: emit it
directly, or chase one premise back to its producers. -/
def reachSource (registry : GRuleRegistry Sig) (consequent : GActionPattern Sig) :
    Nat → Source Sig → Option (SourceCert Sig)
  | fuel, src =>
    match src.emits consequent with
    | some bnd => some (.emit src.rule bnd)
    | none =>
      match fuel with
      | 0 => none
      | fuel + 1 => chasePremises registry consequent fuel src src.subgoals
  termination_by fuel _ => (fuel, 0, 0)

/-- Try each premise of `src` in turn; the first whose every producer closes
yields a `chase` certificate. -/
def chasePremises (registry : GRuleRegistry Sig) (consequent : GActionPattern Sig) :
    Nat → Source Sig → List (GFactPattern Sig) → Option (SourceCert Sig)
  | _, _, [] => none
  | fuel, src, p :: ps =>
    match solveFact registry consequent fuel p with
    | some sub => some (.chase src.rule src.bindings p sub)
    | none => chasePremises registry consequent fuel src ps
  termination_by fuel _ ps => (fuel, 3, ps.length)

/-- Trace a queried fact to its producers — every source must close. -/
def solveFact (registry : GRuleRegistry Sig) (consequent : GActionPattern Sig) :
    Nat → GFactPattern Sig → Option (Certificate Sig)
  | fuel, query => reachAll registry consequent fuel (registry.factSources query)
  termination_by fuel _ => (fuel, 2, 0)

/-- Every source in the list must reach the consequent. -/
def reachAll (registry : GRuleRegistry Sig) (consequent : GActionPattern Sig) :
    Nat → List (Source Sig) → Option (Certificate Sig)
  | _, [] => some []
  | fuel, src :: rest =>
    match reachSource registry consequent fuel src with
    | some c => (reachAll registry consequent fuel rest).map (c :: ·)
    | none => none
  termination_by fuel srcs => (fuel, 1, srcs.length)

end

/-- Trace the observed antecedent action to its emitters — every source must
close — yielding the property's certificate. -/
def GRuleRegistry.backwardSearch (registry : GRuleRegistry Sig)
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
