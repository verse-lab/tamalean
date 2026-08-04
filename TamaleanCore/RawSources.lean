import TamaleanCore.ProvenanceCert
import TamaleanCore.Sources

/-!
# Checked raw-source cases

Tamarin's raw sources are case distinctions, not just lists of rules.  This
module provides the first, protocol-independent certificate layer for those
case distinctions.  A case names one exact conclusion position in the rule
registry.  The checker verifies both directions needed by preprocessing:

* every named position is a non-clashing producer of the query; and
* every registry conclusion which may produce the query is named.

The case stores no trusted substitution or pre-built context.  Consumers look
the rule and conclusion up again and derive either a projection match or
conditional message equations.  This keeps untrusted preprocessing data small
and makes omission of a producer fail closed.

Recursive preprocessing is allowed to stop with explicit `partial` leaves.
Those leaves retain the unresolved fact in the checker context, so a later
user-proved `SourceRefinement` can discharge the gap without weakening the raw
coverage guarantee.
-/

namespace TamaleanCore.RawSources

open TamaleanCore TamaleanCore.ProvenanceCert

variable {Sig : GProtocolSignature}

/-- One exact possible origin of a raw-source query. -/
structure Case where
  site : OriginSite
  deriving DecidableEq, Repr

/-- Why automatic recursive preprocessing deliberately stopped. -/
inductive PartialReason where
  | loopBreaker
  | openKnowledge
  | depthBound
  | unsupported
  deriving DecidableEq, Repr

/-- An unresolved raw-source leaf.  It is diagnostic data: the corresponding
`factInState` constraint remains in the materialised branch. -/
structure PartialLeaf (Sig : GProtocolSignature) where
  query : GFactPattern Sig
  reason : PartialReason
  deriving DecidableEq

/-- The finite fact-symbol dependency graph used for loop detection.  Message
arguments are deliberately absent: source preprocessing needs to recognize the
`KD`/`KU` cycles whose symbolic carriers grow at every backward step. -/
inductive FactClass (Sig : GProtocolSignature) where
  | input
  | output
  | fresh
  | deconstructionKnowledge
  | constructionKnowledge
  | protocol (name : Sig.FactSym)
  deriving DecidableEq

def FactClass.ofPattern : GFactPattern Sig → FactClass Sig
  | .In _ => .input
  | .Out _ => .output
  | .Fr _ => .fresh
  | .KD _ => .deconstructionKnowledge
  | .KU _ => .constructionKnowledge
  | .ProtoFact name _ => .protocol name

/-- An alpha-insensitive skeleton for detecting a repeated open chain.  It
preserves constructors and constants but collapses all metavariable names. -/
def canonicalPattern (query : GFactPattern Sig) : GFactPattern Sig :=
  query.subst fun _ => .metaVar ⟨0⟩

/-- One conclusion-to-premise dependency edge induced by a registry rule. -/
abbrev DependencyEdge (Sig : GProtocolSignature) := FactClass Sig × FactClass Sig

def dependencyEdges (registry : GRuleRegistry Sig) : List (DependencyEdge Sig) :=
  registry.rules.flatMap fun lr =>
    lr.rule.conclusions.flatMap fun conclusion =>
      lr.rule.premises.map fun premise =>
        (FactClass.ofPattern conclusion, FactClass.ofPattern premise)

private def successors (edges : List (DependencyEdge Sig))
    (source : FactClass Sig) : List (FactClass Sig) :=
  edges.filterMap fun edge => if edge.1 = source then some edge.2 else none

/-- Worklist reachability with an explicit visited set.  The target is tested
on outgoing edges rather than at the initial node, so `reaches x x` means a
non-empty dependency cycle. -/
private def reaches (edges : List (DependencyEdge Sig)) (target : FactClass Sig) :
    Nat → List (FactClass Sig) → List (FactClass Sig) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | fuel + 1, current :: work, visited =>
      if visited.contains current then reaches edges target fuel work visited
      else
        let next := successors edges current
        next.contains target ||
          reaches edges target fuel (work ++ next) (current :: visited)

/-- All fact classes lying on a dependency cycle.  This is a conservative
feedback set (every member of an SCC is retained), which is sufficient for
sound bounded preprocessing and stable under registry reordering. -/
def loopBreakerClasses (registry : GRuleRegistry Sig) : List (FactClass Sig) :=
  let edges := dependencyEdges registry
  let nodes := (edges.flatMap fun edge => [edge.1, edge.2]).eraseDups
  nodes.filter fun node =>
    reaches edges node (nodes.length + edges.length + 1) [node] []

def isLoopBreaker (registry : GRuleRegistry Sig) (query : GFactPattern Sig) : Bool :=
  (loopBreakerClasses registry).contains (FactClass.ofPattern query)

/-- Bounded saturation is a search policy, not a soundness assumption.  A
caller may choose another fuel; exhaustion produces explicit partial leaves. -/
def defaultFuel : Nat := 3

/-- A checked one-step raw-source certificate. -/
structure Cert (Sig : GProtocolSignature) where
  query : GFactPattern Sig
  cases : List Case
  deriving DecidableEq

/-- Reusable protocol-only preprocessing data.  Conclusion positions and the
dependency-graph loop breakers are computed once; individual fact queries only
filter this finite table. -/
structure Database (Sig : GProtocolSignature) where
  sites : List OriginSite
  loopBreakers : List (FactClass Sig)
  deriving DecidableEq

private def siteMayProduce (registry : GRuleRegistry Sig)
    (query : GFactPattern Sig) (site : OriginSite) : Bool :=
  match registry.rules[site.ruleIdx]? with
  | none => false
  | some lr =>
      match lr.rule.conclusions[site.itemIdx]? with
      | none => false
      | some source => !source.clash query

private def allConclusionSites (registry : GRuleRegistry Sig) : List OriginSite :=
  (List.range registry.rules.length).flatMap fun ri =>
    match registry.rules[ri]? with
    | none => []
    | some lr => (List.range lr.rule.conclusions.length).map fun ci => ⟨ri, ci⟩

/-- Property-independent raw-source precomputation for a registry. -/
def precompute (registry : GRuleRegistry Sig) : Database Sig :=
  { sites := allConclusionSites registry
    loopBreakers := loopBreakerClasses registry }

namespace Database

/-- Fail-closed validation for a stored/untrusted database. -/
def check (database : Database Sig) (registry : GRuleRegistry Sig) : Bool :=
  decide (database = precompute registry)

@[simp] theorem check_precompute (registry : GRuleRegistry Sig) :
    (precompute registry).check registry = true := by
  simp [check]

/-- Instantiate a cached database for one open fact query. -/
def certificate (database : Database Sig) (registry : GRuleRegistry Sig)
    (query : GFactPattern Sig) : Cert Sig :=
  { query
    cases := database.sites.filterMap fun site =>
      if siteMayProduce registry query site then some ⟨site⟩ else none }

end Database

/-- Every named case is a real non-clashing registry conclusion. -/
def casesValid (registry : GRuleRegistry Sig) (cert : Cert Sig) : Bool :=
  cert.cases.all fun entry => siteMayProduce registry cert.query entry.site

/-- Every conclusion which may equal the query is represented by a case. -/
def coverage (registry : GRuleRegistry Sig) (cert : Cert Sig) : Bool :=
  (List.range registry.rules.length).all fun ri =>
    match registry.rules[ri]? with
    | none => true
    | some lr =>
        (List.range lr.rule.conclusions.length).all fun ci =>
          match lr.rule.conclusions[ci]? with
          | none => true
          | some source =>
              source.clash cert.query ||
                cert.cases.any fun entry => decide (entry.site = ⟨ri, ci⟩)

/-- Executable validation of a complete immediate raw-source split. -/
def check (registry : GRuleRegistry Sig) (cert : Cert Sig) : Bool :=
  casesValid registry cert && coverage registry cert

/-- Enumerate the conservative immediate certificate.  It intentionally keeps
every non-clashing conclusion; conditional equations are derived when the case
is materialised. -/
def immediate (registry : GRuleRegistry Sig) (query : GFactPattern Sig) : Cert Sig :=
  (precompute registry).certificate registry query

/-- The term equalities imposed when two fact patterns denote the same ground
fact.  Source and query namespaces are kept separate by shifting the source
before calling this function. -/
def factEquations : GFactPattern Sig → GFactPattern Sig →
    Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b => some [(a, b)]
  | .ProtoFact s as, .ProtoFact t bs =>
      if s = t && as.length = bs.length then some (as.zip bs) else none
  | _, _ => none

private theorem zip_eval_eq_of_map_eval_eq
    {as bs : List Sig.GTermPattern} {sourceVal queryVal : Sig.TermValuation}
    (heq : as.map (GTermPattern.eval · sourceVal) =
      bs.map (GTermPattern.eval · queryVal)) :
    ∀ {a b}, (a, b) ∈ as.zip bs → a.eval sourceVal = b.eval queryVal := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
      cases bs with
      | nil => simp at heq
      | cons b bs =>
          simp only [List.map_cons] at heq
          injection heq with hab htail
          intro x y hmem
          simp only [List.zip_cons_cons, List.mem_cons] at hmem
          rcases hmem with hhead | htailMem
          · injection hhead with hxa hyb
            subst x; subst y
            exact hab
          · exact ih htail htailMem

/-- The argument equations are a lossless decomposition of equality between
two ground fact instances. -/
theorem factEquations_sound
    {source query : GFactPattern Sig}
    {equations : List (Sig.GTermPattern × Sig.GTermPattern)}
    {sourceVal queryVal : Sig.TermValuation}
    (hequations : factEquations source query = some equations)
    (heval : source.eval sourceVal = query.eval queryVal) :
    ∀ equation ∈ equations,
      equation.1.eval sourceVal = equation.2.eval queryVal := by
  cases source <;> cases query <;>
    simp only [factEquations] at hequations
  all_goals try { contradiction }
  all_goals try {
    simp only [Option.some.injEq] at hequations
    subst equations
    intro equation hmem
    simp only [List.mem_singleton] at hmem
    subst equation
    simp only [GFactPattern.eval] at heval
    injection heval
  }
  case ProtoFact.ProtoFact s as t bs =>
    by_cases hst : s = t
    · subst t
      by_cases hlen : as.length = bs.length
      · simp [hlen] at hequations
        cases hequations
        simp only [GFactPattern.eval] at heval
        injection heval with _ hargs
        intro equation hmem
        exact zip_eval_eq_of_map_eval_eq hargs hmem
      · simp [hlen] at hequations
    · simp [hst] at hequations

/-- Equal ground fact instances always admit an argument-equation
decomposition.  This is the completeness property needed by conditional raw
source branches; it is much smaller than an MGU completeness theorem. -/
theorem factEquations_complete_of_eval_eq
    {source query : GFactPattern Sig}
    {sourceVal queryVal : Sig.TermValuation}
    (heval : source.eval sourceVal = query.eval queryVal) :
    ∃ equations, factEquations source query = some equations := by
  cases source <;> cases query <;>
    simp only [GFactPattern.eval] at heval
  all_goals try { exact False.elim (GFact.noConfusion heval) }
  all_goals try { exact ⟨_, rfl⟩ }
  case ProtoFact.ProtoFact s as t bs =>
    injection heval with hst hargs
    subst t
    have hlen : as.length = bs.length := by
      simpa using congrArg List.length hargs
    exact ⟨as.zip bs, by simp [factEquations, hlen]⟩

/-! ## Small executable checks -/

section

variable (Sig : GProtocolSignature)

private def t : Sig.GTermPattern := .metaVar ⟨0⟩
private def registry : GRuleRegistry Sig :=
  ⟨[AttackerRules.coerce Sig, AttackerRules.pub Sig]⟩

example : check (registry Sig) (immediate (registry Sig) (.KU (t Sig))) = true := by
  rfl

example :
    let cert := immediate (registry Sig) (.KU (t Sig))
    check (registry Sig) { cert with cases := cert.cases.drop 1 } = false := by
  rfl

end

end TamaleanCore.RawSources
