import TamaleanCore.ReplayCert
import TamaleanCore.ValuationsBridge
import TamaleanCore.Clash
import TamaleanCore.Origination
import TamaleanCore.Unify

/-!
# Structural certificate checker (Phase B verifier)

`checkActionCert`/`checkFactCert` verify a Phase-A certificate by recursing on
the **certificate structure** (not by re-searching).  At each node: the named
rule (by index) must really be a source of the query, every *other* non-clashing
producer must be covered by a sibling source (`factCoverage`, one registry scan
per node), and the node must either emit the consequent or chase a covered
premise whose sub-certificate is itself valid.

The work is therefore `O(certificate-size × registry-size)` — **linear in the
proof**.  The checker still scans the registry once per node (for coverage), but
the *number* of nodes is the certificate size, fixed by the proof; it never
re-derives or re-explores subgoals.  Contrast `checkActionQuery`, whose node
count is the *re-search tree* (up to exponential in the fuel/branching), each
node also scanning the registry — that growing, re-derived frontier is what
OOM'd.  Because this checker's cost is bounded by a fixed certificate, raising
`maxRecDepth` to handle a deep certificate is *safe* (no exponential re-search,
no OOM).  Soundness (`checkActionCert … = true → property`) is proved once,
generically, against the same verified primitives as `checkActionQuery`.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- Rule `lr` emits the consequent `C` directly under bindings `σ` (with the
emitted action's metas covered by the matched source's metas). -/
def emitsC (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (srcMetas : List TermMetaId) (C : GActionPattern Sig) : Bool :=
  lr.rule.actions.any fun a2 =>
    a2.metas.all (· ∈ srcMetas) && decide (a2.subst σ.toSubst = C)

-- ============================================================================
-- Coverage: every non-clashing producer is named by some sibling source
-- ============================================================================

/-- A fact source naming rule `j` with matched conclusion `fp`. -/
def FactSource.covers (j : Nat) (fp : GFactPattern Sig) : FactSource Sig → Bool
  | .emit i src | .chase i src _ _ => decide (i = j) && decide (src = fp)

/-- An action source naming rule `j` with matched action `ap`. -/
def ActionSource.covers (j : Nat) (ap : GActionPattern Sig) : ActionSource Sig → Bool
  | .emit i src | .chase i src _ _ => decide (i = j) && decide (src = ap)

/-- Every conclusion in the registry either clashes the fact query `F`, or
matches it and is covered by some source in `cert`. -/
def factCoverage (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (cert : FactCert Sig) : Bool :=
  registry.theory.syntacticMatching &&
  (List.range registry.rules.length).all fun j =>
    match registry.rules[j]? with
    | none => true
    | some lr => lr.rule.conclusions.all fun fp =>
        fp.clash F || ((matchFactPat fp F []).isSome && cert.any (FactSource.covers j fp))

/-- Every registry action either clashes the action query `Q`, or matches it and
is covered by some source in `cert`. -/
def actionCoverage (registry : GRuleRegistry Sig) (Q : GActionPattern Sig)
    (cert : ActionCert Sig) : Bool :=
  registry.theory.syntacticMatching &&
  (List.range registry.rules.length).all fun j =>
    match registry.rules[j]? with
    | none => true
    | some lr => lr.rule.actions.all fun ap =>
        ap.clash Q || ((matchActionPat ap Q []).isSome && cert.any (ActionSource.covers j ap))

-- ============================================================================
-- The structural checker
-- ============================================================================

mutual

/-- Validity of one fact source against fact query `F`. -/
def checkFactSource (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (F : GFactPattern Sig) : FactSource Sig → Bool
  | .emit i src =>
    match registry.rules[i]? with
    | none => false
    | some lr =>
      match matchFactPat src F [] with
      | none => false
      | some σ => decide (src ∈ lr.rule.conclusions) && emitsC lr σ src.metas C
  | .chase i src premise sub =>
    match registry.rules[i]? with
    | none => false
    | some lr =>
      match matchFactPat src F [] with
      | none => false
      | some σ =>
        decide (src ∈ lr.rule.conclusions) && decide (premise ∈ lr.rule.premises)
          && factCoverage registry (chaseFactQuery C F σ premise) sub
          && checkFactSourceList registry C (chaseFactQuery C F σ premise) sub

/-- Every source in a fact certificate is valid. -/
def checkFactSourceList (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (F : GFactPattern Sig) : List (FactSource Sig) → Bool
  | [] => true
  | s :: ss => checkFactSource registry C F s && checkFactSourceList registry C F ss

end

/-- A fact query `F` is certified: coverage of all producers + every source valid. -/
def checkFactCert (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (F : GFactPattern Sig) (cert : FactCert Sig) : Bool :=
  factCoverage registry F cert && checkFactSourceList registry C F cert

/-- Validity of one action source against the antecedent query `Q`. -/
def checkActionSource (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (Q : GActionPattern Sig) : ActionSource Sig → Bool
  | .emit i src =>
    match registry.rules[i]? with
    | none => false
    | some lr =>
      match matchActionPat src Q [] with
      | none => false
      | some σ => decide (src ∈ lr.rule.actions) && emitsC lr σ src.metas C
  | .chase i src premise sub =>
    match registry.rules[i]? with
    | none => false
    | some lr =>
      match matchActionPat src Q [] with
      | none => false
      | some σ =>
        decide (src ∈ lr.rule.actions) && decide (premise ∈ lr.rule.premises)
          && factCoverage registry (chaseFactQueryA C Q σ premise) sub
          && checkFactSourceList registry C (chaseFactQueryA C Q σ premise) sub

/-- The top-level certificate for `A(vars) @ i ⟹ ∃ #j, C(vars) @ j`. -/
def checkActionCert (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (Q : GActionPattern Sig) (cert : ActionCert Sig) : Bool :=
  actionCoverage registry Q cert && (cert.all (checkActionSource registry C Q ·))

end TamaleanCore
