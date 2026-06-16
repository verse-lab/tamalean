import TamaleanCore.CertCheck
import TamaleanCore.ReplayCert

/-!
# Name-based (storable) certificates

The certificate consumed by `checkActionCert` references rules by *index* and
stores *patterns* — neither is robust for storing a certificate (indices break
on registry reordering; patterns are signature-parameterised, so not
`ToExpr`-reifiable).

This module adds a **signature-free, name-based** certificate that identifies
the producing rule by its (unique) **name** and the matched conclusion/premise
by its **index within that rule** — plain `String`/`Nat` data, hence reifiable.

* `toNameActionCert` converts the (untrusted) search's output to this form;
* `expandActionCert` resolves it back to the index/pattern certificate the
  verified `checkActionCert` consumes, by looking each name up in the registry.
  It is kernel-reducible, so `checkActionCert … (expand … nameCert)` is
  decidable and `checkActionCert_sound` applies unchanged.

A stale or ambiguous name makes `expand` produce a cert that *fails*
`checkActionCert` (clean failure), never an unsound proof.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- Name-based certificate (signature-free)
-- ============================================================================

inductive NameFactSource where
  | emit (rule : String) (conclIdx : Nat)
  | chase (rule : String) (conclIdx : Nat) (premiseIdx : Nat) (sub : List NameFactSource)
  deriving Repr, Lean.ToExpr

abbrev NameFactCert := List NameFactSource

inductive NameActionSource where
  | emit (rule : String) (actionIdx : Nat)
  | chase (rule : String) (actionIdx : Nat) (premiseIdx : Nat) (sub : List NameFactSource)
  deriving Repr, Lean.ToExpr

abbrev NameActionCert := List NameActionSource

-- ============================================================================
-- Resolve a name-based certificate to the verified checker's certificate
-- ============================================================================

/-- The index of the (first) rule named `nm`, or `rules.length` if absent. -/
def GRuleRegistry.ruleIdxOf (registry : GRuleRegistry Sig) (nm : String) : Nat :=
  registry.rules.findIdx (·.name == nm)

private def dfltFact : GFactPattern Sig := .In (.metaVar ⟨0⟩)

/-- Look up rule `nm`'s `k`-th conclusion (a default that won't check on miss). -/
private def conclOf (registry : GRuleRegistry Sig) (nm : String) (k : Nat) : GFactPattern Sig :=
  ((registry.rules[registry.ruleIdxOf nm]?).bind (·.rule.conclusions[k]?)).getD dfltFact

private def premOf (registry : GRuleRegistry Sig) (nm : String) (p : Nat) : GFactPattern Sig :=
  ((registry.rules[registry.ruleIdxOf nm]?).bind (·.rule.premises[p]?)).getD dfltFact

mutual
def expandNameFactSource (registry : GRuleRegistry Sig) : NameFactSource → FactSource Sig
  | .emit nm k => .emit (registry.ruleIdxOf nm) (conclOf registry nm k)
  | .chase nm k p sub =>
    .chase (registry.ruleIdxOf nm) (conclOf registry nm k) (premOf registry nm p)
      (expandNameFactList registry sub)
def expandNameFactList (registry : GRuleRegistry Sig) :
    List NameFactSource → List (FactSource Sig)
  | [] => []
  | s :: ss => expandNameFactSource registry s :: expandNameFactList registry ss
end

private def dfltAction : GActionPattern Sig := .Fresh (.metaVar ⟨0⟩)

private def actionOf (registry : GRuleRegistry Sig) (nm : String) (k : Nat) :
    GActionPattern Sig :=
  ((registry.rules[registry.ruleIdxOf nm]?).bind (·.rule.actions[k]?)).getD dfltAction

def expandNameActionSource (registry : GRuleRegistry Sig) : NameActionSource → ActionSource Sig
  | .emit nm k => .emit (registry.ruleIdxOf nm) (actionOf registry nm k)
  | .chase nm k p sub =>
    .chase (registry.ruleIdxOf nm) (actionOf registry nm k) (premOf registry nm p)
      (expandNameFactList registry sub)

def expandActionCert (registry : GRuleRegistry Sig) (cert : NameActionCert) :
    ActionCert Sig :=
  cert.map (expandNameActionSource registry)

-- ============================================================================
-- Convert the search's output to the name-based form
-- ============================================================================

/-- The name of the rule at index `i`, or `""`. -/
private def ruleNameAt (registry : GRuleRegistry Sig) (i : Nat) : String :=
  (registry.rules[i]?).elim "" (·.name)

mutual
def toNameFactSource (registry : GRuleRegistry Sig) : FactSource Sig → NameFactSource
  | .emit i src =>
    .emit (ruleNameAt registry i)
      (((registry.rules[i]?).map (·.rule.conclusions.findIdx (· = src))).getD 0)
  | .chase i src premise sub =>
    .chase (ruleNameAt registry i)
      (((registry.rules[i]?).map (·.rule.conclusions.findIdx (· = src))).getD 0)
      (((registry.rules[i]?).map (·.rule.premises.findIdx (· = premise))).getD 0)
      (toNameFactList registry sub)
def toNameFactList (registry : GRuleRegistry Sig) :
    List (FactSource Sig) → List NameFactSource
  | [] => []
  | s :: ss => toNameFactSource registry s :: toNameFactList registry ss
end

def toNameActionSource (registry : GRuleRegistry Sig) : ActionSource Sig → NameActionSource
  | .emit i src =>
    .emit (ruleNameAt registry i)
      (((registry.rules[i]?).map (·.rule.actions.findIdx (· = src))).getD 0)
  | .chase i src premise sub =>
    .chase (ruleNameAt registry i)
      (((registry.rules[i]?).map (·.rule.actions.findIdx (· = src))).getD 0)
      (((registry.rules[i]?).map (·.rule.premises.findIdx (· = premise))).getD 0)
      (toNameFactList registry sub)

def toNameActionCert (registry : GRuleRegistry Sig) (cert : ActionCert Sig) :
    NameActionCert :=
  cert.map (toNameActionSource registry)

/-- The full Phase-A pipeline producing a storable name-based certificate. -/
def GRuleRegistry.backwardNameCert (registry : GRuleRegistry Sig)
    (C : GActionPattern Sig) (fuel : Nat) (Q : GActionPattern Sig) :
    Option NameActionCert :=
  (registry.backwardCertU C fuel Q).map (toNameActionCert registry)

end TamaleanCore
