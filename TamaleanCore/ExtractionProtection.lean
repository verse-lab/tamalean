import TamaleanCore.DeductionBoundary
import TamaleanCore.Determinacy

/-!
# Checked extraction protection

This module checks the local cryptographic fact used at an attacker-deduction
boundary: extracting a fresh atom from an honest output carrier must cross a
destructor edge that requires construction knowledge of a designated guard
term (normally an encryption key).

The certificate follows the same discipline as `factCoverage` and
`actionCoverage`.  For every declared rewrite-axiom argument that carries the
axiom's right-hand side, the checker verifies one of two things:

* the argument structurally clashes with the output carrier pattern; or
* a certificate entry names that axiom/argument and a non-carrying argument
  whose generated `kdApply` premise is `KU(guard)` after matching.

Consequently every non-reflexive `KDExtractionPath` from the carrier records
the guard among its KU obligations.  A separate structural check proves that
the carrier can never itself be fresh, ruling out the reflexive path when the
extracted result is fresh.

The checker is conservative.  In particular, a bare pair carrier with only
projection axioms is rejected because projection has no required KU argument.
An encryption carrier is accepted automatically when its decryption axiom has
the key as a non-carrying argument.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

namespace ExtractionProtection

open DeductionBoundary

/-- One checked coverage entry.  `carrierArg` is the recursive `KD` argument of
the named rewrite axiom; `requiredArg` is an argument that becomes a `KU`
premise and must instantiate to the guard pattern. -/
structure Source (Sig : GProtocolSignature) where
  axiomIdx : Nat
  carrierArg : Sig.GTermPattern
  requiredArg : Sig.GTermPattern

abbrev Cert (Sig : GProtocolSignature) := List (Source Sig)

/-- A certificate entry names one concrete axiom/carrier-argument position. -/
def Source.covers (j : Nat) (arg : Sig.GTermPattern) (source : Source Sig) : Bool :=
  decide (source.axiomIdx = j) && decide (source.carrierArg = arg)

/-- Patterns whose outer form can never evaluate to a fresh name.  Metas and
concrete fresh names are deliberately rejected. -/
def structurallyNonFresh : Sig.GTermPattern -> Bool
  | .metaVar _ => false
  | .concrete (.fresh _) => false
  | .concrete (.const _) => true
  | .concrete (.func _ _) => true
  | .func _ _ => true

/-- Validate one named guard edge.  Requiring every meta of `requiredArg` to
occur in `carrierArg` makes the match valuation sufficient to determine the
actual ground KU obligation. -/
def checkSource
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier guard : Sig.GTermPattern) (source : Source Sig) : Bool :=
  match axioms[source.axiomIdx]? with
  | none => false
  | some rewriteRule =>
      match matchTermPat source.carrierArg carrier [] with
      | none => false
      | some sigma =>
          decide (
            source.carrierArg ∈ rewriteRule.rule.args ∧
            rewriteRule.rule.rhs.occursIn source.carrierArg = true ∧
            source.requiredArg ∈ rewriteRule.rule.args ∧
            rewriteRule.rule.rhs.occursIn source.requiredArg = false ∧
            (∀ id ∈ source.requiredArg.metas, id ∈ source.carrierArg.metas) ∧
            source.requiredArg.subst sigma.toSubst = guard)

/-- Every possible outermost destructor edge is either structurally irrelevant
to this carrier or named by a sibling certificate entry. -/
def coverage
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier : Sig.GTermPattern) (cert : Cert Sig) : Bool :=
  (List.range axioms.length).all fun j =>
    match axioms[j]? with
    | none => true
    | some rewriteRule =>
        rewriteRule.rule.args.all fun arg =>
          if rewriteRule.rule.rhs.occursIn arg then
            arg.clash carrier ||
              ((matchTermPat arg carrier []).isSome &&
                cert.any (Source.covers j arg))
          else true

/-- Executable validation of an extraction-protection certificate. -/
def check
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier guard : Sig.GTermPattern) (cert : Cert Sig) : Bool :=
  structurallyNonFresh carrier && coverage axioms carrier cert &&
    cert.all (checkSource axioms carrier guard)

/-! ## Untrusted certificate synthesis -/

/-- Synthesize the entry for one potentially relevant recursive axiom
argument.  `some none` means that the argument clashes and needs no entry;
outer `none` means that a non-clashing case could not be protected. -/
private def sourceForArg?
    (carrier guard : Sig.GTermPattern) (j : Nat)
    (rewriteRule : GLawfulRewriteRule Sig.toGTermSignature)
    (arg : Sig.GTermPattern) : Option (Option (Source Sig)) :=
  if rewriteRule.rule.rhs.occursIn arg then
    if arg.clash carrier then some none
    else
      match matchTermPat arg carrier [] with
      | none => none
      | some sigma =>
          match rewriteRule.rule.args.find? fun required =>
              (! rewriteRule.rule.rhs.occursIn required) &&
              required.metas.all (fun id => decide (id ∈ arg.metas)) &&
              decide (required.subst sigma.toSubst = guard) with
          | none => none
          | some required => some (some
              { axiomIdx := j, carrierArg := arg, requiredArg := required })
  else some none

private def sourcesForAxiom?
    (carrier guard : Sig.GTermPattern) (j : Nat)
    (rewriteRule : GLawfulRewriteRule Sig.toGTermSignature) :
    Option (List (Source Sig)) := do
  let entries <- rewriteRule.rule.args.mapM
    (sourceForArg? carrier guard j rewriteRule)
  pure (entries.filterMap id)

/-- Total, untrusted preprocessing.  It discovers guard entries syntactically
and returns them only after the verified Boolean checker accepts the result. -/
def synthesize?
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier guard : Sig.GTermPattern) : Option (Cert Sig) := do
  let chunks <- (List.range axioms.length).mapM fun j =>
    match axioms[j]? with
    | none => none
    | some rewriteRule => sourcesForAxiom? carrier guard j rewriteRule
  let cert := chunks.flatten
  if check axioms carrier guard cert then some cert else none

/-! ## Soundness -/

/-- The structural base-case check really excludes a fresh ground carrier. -/
theorem structurallyNonFresh_sound (pattern : Sig.GTermPattern)
    (hcheck : structurallyNonFresh pattern = true)
    (valuation : Sig.TermValuation) : ¬ (pattern.eval valuation).IsFresh := by
  cases pattern with
  | metaVar id => simp [structurallyNonFresh] at hcheck
  | concrete term =>
      cases term <;> simp_all [structurallyNonFresh, GTerm.IsFresh]
  | func f args =>
      simp [GTermPattern.eval_func, GTerm.IsFresh]

/-- Proposition decoded from one successful source-entry check. -/
theorem checkSource_sound
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier guard : Sig.GTermPattern) (source : Source Sig)
    (hcheck : checkSource axioms carrier guard source = true) :
    ∃ rewriteRule, axioms[source.axiomIdx]? = some rewriteRule ∧
      ∃ sigma, matchTermPat source.carrierArg carrier [] = some sigma ∧
        source.carrierArg ∈ rewriteRule.rule.args ∧
        rewriteRule.rule.rhs.occursIn source.carrierArg = true ∧
        source.requiredArg ∈ rewriteRule.rule.args ∧
        rewriteRule.rule.rhs.occursIn source.requiredArg = false ∧
        (∀ id ∈ source.requiredArg.metas, id ∈ source.carrierArg.metas) ∧
        source.requiredArg.subst sigma.toSubst = guard := by
  unfold checkSource at hcheck
  cases hrule : axioms[source.axiomIdx]? with
  | none =>
      rw [hrule] at hcheck
      simp at hcheck
  | some rewriteRule =>
      rw [hrule] at hcheck
      cases hmatch : matchTermPat source.carrierArg carrier [] with
      | none =>
          rw [hmatch] at hcheck
          simp at hcheck
      | some sigma =>
          rw [hmatch] at hcheck
          exact ⟨rewriteRule, rfl, sigma, rfl, of_decide_eq_true hcheck⟩

/-- Coverage selects a checked sibling entry for every ground rewrite edge
whose recursive carrier is an instance of `carrier`. -/
theorem coverage_source
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier : Sig.GTermPattern) (cert : Cert Sig)
    (hcoverage : coverage axioms carrier cert = true)
    {result next : Sig.GTerm}
    (edge : KDRewriteInstance axioms result next)
    (queryValuation : Sig.TermValuation)
    (hcarrier : edge.carrierPattern.eval edge.valuation =
      carrier.eval queryValuation) :
    ∃ j, ∃ hj : j < axioms.length,
      axioms[j] = edge.rewriteRule ∧
      ∃ source ∈ cert, Source.covers j edge.carrierPattern source = true := by
  obtain ⟨j, hjlt, hjget⟩ := List.mem_iff_getElem.mp edge.rewriteRule_mem
  have hjcoverage := (List.all_eq_true.mp hcoverage) j
    (List.mem_range.mpr hjlt)
  simp only [List.getElem?_eq_getElem hjlt, hjget] at hjcoverage
  have hargcoverage := List.all_eq_true.mp hjcoverage
    edge.carrierPattern edge.carrier_mem
  rw [edge.carriesResult] at hargcoverage
  change (edge.carrierPattern.clash carrier ||
    ((matchTermPat edge.carrierPattern carrier []).isSome &&
      cert.any (Source.covers j edge.carrierPattern))) = true at hargcoverage
  rw [Bool.or_eq_true] at hargcoverage
  rcases hargcoverage with hclash | hcovered
  · exact absurd hcarrier
      (GTermPattern.clash_sound hclash edge.valuation queryValuation)
  · rw [Bool.and_eq_true] at hcovered
    obtain ⟨_match, hnamed⟩ := hcovered
    rw [List.any_eq_true] at hnamed
    obtain ⟨source, hsource, hsourceCovers⟩ := hnamed
    exact ⟨j, hjlt, hjget, source, hsource, hsourceCovers⟩

/-- A checked entry selected for a concrete edge contributes the instantiated
guard to that edge's `requiredKeys`. -/
theorem checked_edge_requires_guard
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier guard : Sig.GTermPattern) (cert : Cert Sig)
    (hcoverage : coverage axioms carrier cert = true)
    (hsources : cert.all (checkSource axioms carrier guard) = true)
    {result next : Sig.GTerm}
    (edge : KDRewriteInstance axioms result next)
    (queryValuation : Sig.TermValuation)
    (hcarrier : edge.carrierPattern.eval edge.valuation =
      carrier.eval queryValuation) :
    guard.eval queryValuation ∈ edge.requiredKeys := by
  obtain ⟨j, hjlt, hjget, source, hsourceMem, hsourceCovers⟩ :=
    coverage_source axioms carrier cert hcoverage edge queryValuation hcarrier
  have hsourceCheck := List.all_eq_true.mp hsources source hsourceMem
  obtain ⟨rewriteRule, hruleGet, sigma, hmatch, hcarrierMem,
      hcarrierOccurs, hrequiredMem, hrequiredOccurs, hrequiredMetas,
      hrequiredSubst⟩ :=
    checkSource_sound axioms carrier guard source hsourceCheck
  simp only [Source.covers, Bool.and_eq_true, decide_eq_true_eq] at hsourceCovers
  obtain ⟨hidx, hcarrierArg⟩ := hsourceCovers
  have hedgeGet : axioms[j]? = some edge.rewriteRule := by
    simp only [List.getElem?_eq_getElem hjlt, hjget]
  rw [hidx] at hruleGet
  have hruleEq : rewriteRule = edge.rewriteRule := by
    rw [hedgeGet] at hruleGet
    exact Option.some.inj hruleGet.symm
  subst rewriteRule
  rw [hcarrierArg] at hmatch hcarrierMem hcarrierOccurs hrequiredMetas
  have hmatchedEval : edge.carrierPattern.eval
      (fun id => (sigma.toSubst id).eval queryValuation) =
      carrier.eval queryValuation := by
    rw [← GTermPattern.eval_subst]
    rw [GTermPattern.matchTermPat_sound hmatch]
  have hagree : ∀ id ∈ edge.carrierPattern.metas,
      edge.valuation id = (sigma.toSubst id).eval queryValuation :=
    GTermPattern.eval_determines edge.carrierPattern
      (hcarrier.trans hmatchedEval.symm)
  have hrequiredEval : source.requiredArg.eval edge.valuation =
      guard.eval queryValuation := by
    calc
      source.requiredArg.eval edge.valuation =
          source.requiredArg.eval
            (fun id => (sigma.toSubst id).eval queryValuation) :=
        GTermPattern.eval_congr source.requiredArg
          (fun id hid => hagree id (hrequiredMetas id hid))
      _ = (source.requiredArg.subst sigma.toSubst).eval queryValuation :=
        (GTermPattern.eval_subst sigma.toSubst source.requiredArg
          queryValuation).symm
      _ = guard.eval queryValuation := by rw [hrequiredSubst]
  simp only [KDRewriteInstance.requiredKeys, List.mem_map]
  refine ⟨source.requiredArg, ?_, hrequiredEval⟩
  exact List.mem_filter.mpr ⟨hrequiredMem, by simp [hrequiredOccurs]⟩

/-- Strong path theorem: a checked carrier-to-guard pair makes every extraction
path either reflexive or guard-protected.  This formulation lets the induction
cross arbitrarily many projection/destructor edges before reaching the outer
carrier. -/
theorem check_path_refl_or_guard
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier guard : Sig.GTermPattern) (cert : Cert Sig)
    (hcheck : check axioms carrier guard cert = true)
    (queryValuation : Sig.TermValuation)
    {result groundCarrier : Sig.GTerm} {keys : List Sig.GTerm}
    (path : KDExtractionPath axioms result groundCarrier keys)
    (hgroundCarrier : groundCarrier = carrier.eval queryValuation) :
    (result = groundCarrier ∧ keys = []) ∨
      guard.eval queryValuation ∈ keys := by
  simp only [check, Bool.and_eq_true] at hcheck
  obtain ⟨⟨_nonFresh, hcoverage⟩, hsources⟩ := hcheck
  induction path with
  | refl term => exact .inl ⟨rfl, rfl⟩
  | @step result next groundCarrier tailKeys edge tail ih =>
      rcases ih hgroundCarrier with ⟨hnext, htailKeys⟩ | hguard
      · right
        rw [htailKeys]
        apply List.mem_append_left
        apply checked_edge_requires_guard axioms carrier guard cert
          hcoverage hsources edge queryValuation
        exact edge.carrier_eq.trans (hnext.trans hgroundCarrier)
      · exact .inr (List.mem_append_right _ hguard)

/-- Main checked-protection theorem.  If the extraction result is fresh, the
reflexive alternative is impossible, hence the guard occurs among the concrete
KU obligations recorded by `KDExtractionPath`. -/
theorem check_fresh_result_requires_guard
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier guard : Sig.GTermPattern) (cert : Cert Sig)
    (hcheck : check axioms carrier guard cert = true)
    (queryValuation : Sig.TermValuation)
    {result : Sig.GTerm} {keys : List Sig.GTerm}
    (path : KDExtractionPath axioms result (carrier.eval queryValuation) keys)
    (hfresh : result.IsFresh) :
    guard.eval queryValuation ∈ keys := by
  rcases check_path_refl_or_guard axioms carrier guard cert hcheck
      queryValuation path rfl with ⟨hresult, _hkeys⟩ | hguard
  · simp only [check, Bool.and_eq_true] at hcheck
    have hnonFresh := structurallyNonFresh_sound carrier hcheck.1.1 queryValuation
    exact (hnonFresh (hresult ▸ hfresh)).elim
  · exact hguard

/-- Boundary-facing corollary: protection of the path turns directly into the
concrete, earlier `KU(guard)` state recorded by `KDExtractionBoundary`. -/
theorem boundary_fresh_result_guard_obligation
    (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (carrier guard : Sig.GTermPattern) (cert : Cert Sig)
    (hcheck : check axioms carrier guard cert = true)
    {dt : GDetailedTrace Sig} {target : Sig.GTerm} {upper : Nat}
    (boundary : KDExtractionBoundary registry axioms dt target upper)
    (queryValuation : Sig.TermValuation)
    (hcarrier : boundary.carrier = carrier.eval queryValuation)
    (hfresh : target.IsFresh) :
    KUObligation registry dt upper (guard.eval queryValuation) := by
  have path := boundary.path
  rw [hcarrier] at path
  exact boundary.obligation _
    (check_fresh_result_requires_guard axioms carrier guard cert hcheck
      queryValuation path hfresh)

/-! ## Signature-generic computation examples -/

namespace Tests

private inductive Fun
  | enc | pair | dec | fst
  deriving DecidableEq

private def testSig : GProtocolSignature where
  FunSym := Fun
  funArity | .enc | .pair | .dec => 2 | .fst => 1
  funName | .enc => "enc" | .pair => "pair" | .dec => "dec" | .fst => "fst"
  funSymbols := [.enc, .pair, .dec, .fst]
  isDestructor | .dec | .fst => true | _ => false
  FactSym := Unit
  ActionSym := Unit
  factArity _ := 0
  actionArity _ := 0
  persistent _ := false
  factName _ := "fact"
  actionName _ := "action"

private def mv (n : Nat) : testSig.GTermPattern := .metaVar ⟨n⟩

private def encP (message key : testSig.GTermPattern) : testSig.GTermPattern :=
  .func .enc [message, key]

private def pairP (left right : testSig.GTermPattern) : testSig.GTermPattern :=
  .func .pair [left, right]

private def decAxiom : GLawfulRewriteRule testSig.toGTermSignature where
  rule := { head := .dec, args := [encP (mv 0) (mv 1), mv 1], rhs := mv 0 }

private def fstAxiom : GLawfulRewriteRule testSig.toGTermSignature where
  rule := { head := .fst, args := [pairP (mv 0) (mv 1)], rhs := mv 0 }

/-- Decryption synthesis automatically identifies the encryption key as the
required KU guard. -/
example : (synthesize? [decAxiom]
    (encP (mv 2) (mv 3)) (mv 3)).isSome = true := by
  native_decide

/-- Projection alone exposes a component without any KU guard, so the
conservative checker rejects it. -/
example : (synthesize? [fstAxiom]
    (pairP (mv 2) (mv 3)) (mv 4)).isSome = false := by
  native_decide

end Tests

end ExtractionProtection

end TamaleanCore
