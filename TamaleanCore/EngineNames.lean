import TamaleanEngine.Tactics.RefutationVisualize
import TamaleanEngine.Tactics.Tactic
import TamaleanEngine.Tactics.WitnessTactic
import TamaleanEngine.Frontend.TamarinFile
import TamaleanEngine.Frontend.DSL
import TamaleanCore.ModuloE.QuotientSemantics
import TamaleanCore.Normalized.Origination
import TamaleanCore.Normalized.ModuloTheorySound
import TamaleanCore.Normalized.RegistrySound
import TamaleanCore.Normalized.WitnessSound
import TamaleanCore.NonRedundant.Redundancy
import TamaleanCore.Proof.Sources.SourceSetsSound
import TamaleanCore.Proof.Checker.RefutationCheckerSound
import TamaleanCore.Proof.Checker.RedundancyCheckerSound
import TamaleanCore.Proof.Checker.LemmaReuseSound
import TamaleanCore.Proof.Checker.RedundancyBuiltin
import TamaleanCore.Proof.Sources.RegistrySourcesSound

/-!
# The proof library's constants that the tactics name

The tactics, the visualizer and the frontend build proofs and statements with constants of the
proof library, which their code does not import: the soundness theorems of the checkers, the
semantics the statements are written in, the certificates of sources and lemmas.  They name these
constants by unchecked name literals (`` `TamaleanCore.Refutation.Checker.checkPlan_sound ``, and
`mkCIdent` in a syntax quotation), which are resolved in the user's file, where both libraries are
loaded.  A literal is not checked when its module is compiled, so this module checks them when the
library is built:

* every constant in `named` exists, with the kind the code expects (a theorem it applies, a
  definition it unfolds or builds, a class it synthesizes);
* every name literal under `TamaleanCore` in the code of the tactics, the visualizer, the
  frontend and the search names a constant (or a namespace, which a syntax quotation records
  for its identifiers).

So a typo in a literal fails the build, as an unknown constant in a double-backtick name does.
-/

namespace TamaleanCore.EngineNames

open Lean

/-- The kind of constant a literal names. -/
inductive Kind where
  | theorem | definition | inductive
  deriving BEq, Repr

/-- The kind of a constant. -/
def kindOf : ConstantInfo → Option Kind
  | .thmInfo _ => some .theorem
  | .defnInfo _ => some .definition
  | .inductInfo _ => some .inductive
  | _ => none

/-- The proof library's constants the tactics and the frontend name, with their kinds. -/
def named : List (Name × Kind) := [
    (`TamaleanCore.CertifiedLemma, .inductive),
    (`TamaleanCore.CertifiedLemma.holds, .theorem),
    (`TamaleanCore.CertifiedSources, .inductive),
    (`TamaleanCore.CertifiedSources.sound, .theorem),
    (`TamaleanCore.FormulaAtom.eval, .definition),
    (`TamaleanCore.FormulaAtom.evalT, .definition),
    (`TamaleanCore.GDetailedTrace.FreshUnique, .definition),
    (`TamaleanCore.GDetailedTrace.actionAtIdx, .definition),
    (`TamaleanCore.GRuleRegistry.DetailedTraces, .definition),
    (`TamaleanCore.GRuleRegistry.ValidTrace, .definition),
    (`TamaleanCore.GRuleRegistry.actionAtIdx, .definition),
    (`TamaleanCore.GRuleRegistry.actionAtIdx_eq, .theorem),
    (`TamaleanCore.GRuleRegistry.forallTraces, .definition),
    (`TamaleanCore.GStep.mem_conclusion, .theorem),
    (`TamaleanCore.GStep.mem_label, .theorem),
    (`TamaleanCore.GStep.mem_premise, .theorem),
    (`TamaleanCore.GTermCondition.evalT, .definition),
    (`TamaleanCore.GTheory.TermEq, .definition),
    (`TamaleanCore.HasRedundancyCriteria, .inductive),
    (`TamaleanCore.HasRedundancyCriteria.criteria, .definition),
    (`TamaleanCore.ModuloTheory.Holds, .definition),
    (`TamaleanCore.ModuloTheory.HoldsNonRedundant, .definition),
    (`TamaleanCore.ModuloTheory.Sat, .definition),
    (`TamaleanCore.ModuloTheory.holds_iff, .theorem),
    (`TamaleanCore.ModuloTheory.holds_iff_holdsNonRedundant, .theorem),
    (`TamaleanCore.ModuloTheory.not_holds_of_witness, .theorem),
    (`TamaleanCore.ModuloTheory.sat_of_witness, .theorem),
    (`TamaleanCore.NNFFormula.eval, .definition),
    (`TamaleanCore.NNFFormula.evalT, .definition),
    (`TamaleanCore.RedundancyCriteria.NonRedundant, .definition),
    (`TamaleanCore.RedundancyCriteria.checkerData, .definition),
    (`TamaleanCore.RedundancyCriteria.hasHooks, .definition),
    (`TamaleanCore.RedundancyCriteria.none, .definition),
    (`TamaleanCore.Refutation.Checker.Constraint.holds, .definition),
    (`TamaleanCore.Refutation.Checker.CtxRealized, .definition),
    (`TamaleanCore.Refutation.Checker.LeavesClosed, .definition),
    (`TamaleanCore.Refutation.Checker.LeavesClosedR, .definition),
    (`TamaleanCore.Refutation.Checker.ReductionEvidence, .inductive),
    (`TamaleanCore.Refutation.Checker.ReductionEvidenceSound, .inductive),
    (`TamaleanCore.Refutation.Checker.canonTEqAll_evalT, .theorem),
    (`TamaleanCore.Refutation.Checker.checkPlanR_sound, .theorem),
    (`TamaleanCore.Refutation.Checker.checkPlan_sound, .theorem),
    (`TamaleanCore.Refutation.Checker.checkReductionPrunedR_step, .theorem),
    (`TamaleanCore.Refutation.Checker.checkReductionPruned_step, .theorem),
    (`TamaleanCore.Refutation.Checker.leavesClosedR_sound, .theorem),
    (`TamaleanCore.Refutation.Checker.leavesClosed_sound, .theorem),
    (`TamaleanCore.ReusableLemma.Holds, .definition),
    (`TamaleanCore.ReusableLemma.ofHolds, .definition),
    (`TamaleanCore.ReusableLemma.ofHolds_holds, .theorem),
    (`TamaleanCore.ReusableLemma.ofModuloHolds, .definition),
    (`TamaleanCore.ReusableLemma.ofModuloHolds_holds, .theorem),
    (`TamaleanCore.ReusableLemma.seed, .theorem),
    (`TamaleanCore.TraceFormula.Holds, .definition),
    (`TamaleanCore.TraceFormula.HoldsE, .definition),
    (`TamaleanCore.TraceFormula.HoldsNonRedundant, .definition),
    (`TamaleanCore.TraceFormula.HoldsNonRedundant.intro, .theorem),
    (`TamaleanCore.TraceFormula.Sat, .definition),
    (`TamaleanCore.TraceFormula.SatE, .definition),
    (`TamaleanCore.TraceFormula.evalT, .definition),
    (`TamaleanCore.TraceFormula.holdsNonRedundant_of_holds, .theorem),
    (`TamaleanCore.TraceFormula.toNNF_evalT, .theorem),
    (`TamaleanCore.Witness.not_holds_of_check, .theorem),
    (`TamaleanCore.Witness.sat_of_check, .theorem)]

/-- The modules whose code names the proof library's constants by literal. -/
def isMetaModule (m : Name) : Bool :=
  [`TamaleanEngine.Tactics, `TamaleanEngine.Frontend, `TamaleanEngine.Search].any (·.isPrefixOf m)

/-- The names a value quotes with literals: `Name.mkStr` and `Name.mkNum` chains, the
constructors, and `Name.mkStr1` … `Name.mkStr8`. -/
partial def quotedName? (e : Expr) : Option Name := do
  let some c := e.getAppFn.constName? | none
  let args := e.getAppArgs
  if c == ``Name.anonymous && args.isEmpty then return .anonymous
  if (c == ``Name.mkStr || c == ``Name.str) && args.size == 2 then
    let .lit (.strVal s) := args[1]! | none
    return .str (← quotedName? args[0]!) s
  if (c == ``Name.mkNum || c == ``Name.num) && args.size == 2 then
    let .lit (.natVal k) := args[1]! | none
    return .num (← quotedName? args[0]!) k
  if c == Name.str ``Name s!"mkStr{args.size}" && 1 ≤ args.size && args.size ≤ 8 then
    let n ← args.foldlM (init := Name.anonymous) fun n a => do
      let .lit (.strVal s) := a | none
      return .str n s
    return n
  none

/-- Every name literal in `e`. -/
def quotedNames (e : Expr) : Array Name :=
  go e #[]
where
  go (e : Expr) (acc : Array Name) : Array Name :=
    match quotedName? e with
    | some n => acc.push n
    | none => match e with
      | .app f a => go a (go f acc)
      | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ b | .proj _ _ b => go b acc
      | _ => acc

run_meta do
  let env ← getEnv
  for (n, k) in named do
    match env.find? n with
    | none => throwError "the tactics name `{n}`, which does not exist"
    | some ci =>
      unless kindOf ci == some k do
        throwError "the tactics name `{n}` as a {repr k}, which it is not"
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    unless isMetaModule env.header.moduleNames[idx.toNat]! do continue
    -- a matcher on a name literal quotes its prefixes, and a hygienic name is no constant
    if (c.toString.splitOn ".match_").length > 1 || c.hasMacroScopes then continue
    let some v := ci.value? | continue
    for q in quotedNames v do
      unless q.getRoot == `TamaleanCore && !q.hasMacroScopes do continue
      -- a quotation also records the namespaces its identifiers could denote
      unless env.contains q || env.isNamespace q do
        throwError "`{c}` names `{q}`, which does not exist"

end TamaleanCore.EngineNames
