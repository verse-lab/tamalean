module

public import Tamalean.Engine.Search.SearchGoals

/-!
# The trace `certify` reports: its redundancy elimination

When the search of `certify` reaches a leaf with no move, a trace is built from it
(`SolvedForm.build`), and the search stops there and returns it if the Boolean the kernel then
evaluates is true on it (`certifyData`, `Wanted.accepts`).  The statement's criteria may be the built-in ones, which the
kernel evaluates on the trace, or others, a theory's (normal construction for Diffie–Hellman and
xor, commutative deconstruction, union elements) or a model's own, and their
redundancy elimination (`RedundancyCriteria.eliminate`, proved for every criteria) may change the
trace.  So `certify` runs the trace through it (`eliminateWitness`):

* where it changes nothing, or the trace passes `Witness.nonRedundantB` for criteria that check
  decides, the trace is reported as it is;
* where it changes the trace and the same Boolean is true on the result, the result is reported:
  it is the trace those criteria keep (`Witness.eliminate_of_check_of_bridgeable`, for a
  bridgeable formula), and the kernel checks it in its place;
* where the Boolean is false on the result, the trace is reported as it is, with why.  For a
  bridgeable formula the elimination keeps what the formula reads, so this does not happen but
  where the Boolean check is incomplete; for a formula that mentions `KU`, the elimination can
  remove the violation (or the witness) itself.

The elimination and the type of a trace's steps are the proof library's, which this library does
not import: the tactic passes them in, by name (`Witness.traceOfD`,
`RedundancyCriteria.eliminate`, `GStep.lawfulRule`, `GStep.valuation`), and they run interpreted.
This is display code, untrusted: the kernel checks whichever trace is reported.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Decoding a witness -/

mutual
/-- A term from its encoding (`Checker.encTerm`). -/
def decTerm (sig : GProtocolSignature) : TermD → Option (GTerm sig.toGTermSignature)
  | .fresh n => some (.fresh n)
  | .const s => some (.const s)
  | .func i args => do
      let f ← sig.funSymbols[i]?
      let as ← decTermList sig args
      some (.func f as)
/-- Terms from their encoding. -/
def decTermList (sig : GProtocolSignature) :
    List TermD → Option (List (GTerm sig.toGTermSignature))
  | [] => some []
  | t :: ts => do
      let a ← decTerm sig t
      let as ← decTermList sig ts
      some (a :: as)
end

/-- A witness from its encoding (`encodeWitness`). -/
def decodeWitness (sig : GProtocolSignature) (w : WitnessD) : Option (List (StepD sig)) :=
  w.mapM fun (r, vals) => (decTermList sig vals).map (⟨r, ·⟩)

/-! ## From a detailed trace back to a witness -/

/-- **The witness of a detailed trace**, whatever the type of its steps (`rule`, `val`): each
step's rule by its index in the registry, and the values of its variables `⟨0⟩, ⟨1⟩, …` up to
the last the rule uses, normalized.  `none` where a rule is not the registry's. -/
def stepsOfTrace {α : Type} (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (rule : α → GLawfulProtocolRule Sig)
    (val : α → Sig.TermValuation) (dt : List α) : Option (List (StepD Sig)) :=
  dt.mapM fun st =>
    let r := rule st
    (registry.rules.findIdx? (decide <| · = r)).map fun i =>
      ⟨i, (List.range (metaCeil (r.rule.params ++ r.rule.metas))).map fun k =>
        registry.theory.normTerm (val st ⟨k⟩)⟩

/-- Two witnesses are the same: step by step, one rule and the same values. -/
def sameSteps (a b : List (StepD Sig)) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => x.rule == y.rule && decide (x.vals = y.vals)

/-! ## The elimination of a trace `certify` built -/

/-- What the redundancy elimination makes of a trace `certify` built. -/
inductive EliminationD where
  /-- It changes nothing, or the trace does not convert: the trace is reported as it is. -/
  | unchanged
  /-- It changes the trace into this one, encoded, on which the Boolean the kernel evaluates is
  true (`Wanted.accepts`): this one is reported; `text` is it, a step a line. -/
  | eliminated (w : WitnessD) (text : String)
  /-- It changes the trace into one on which that Boolean is false, for the reason `why`: the
  trace is reported as it is.  `formulaFails`: the result replays and generates each fresh name
  once, and the formula is false on it, so that the elimination removed what the trace was
  wanted for (the violation, for an attack). -/
  | rejected (formulaFails : Bool) (why : String)
  deriving Inhabited

/-- **The redundancy elimination of a trace `certify` built** (`wd`, encoded), with what the
kernel evaluates on a reported trace (`want`, `D`): the trace made a detailed trace (`toTrace`),
eliminated (`elim`), and made a witness again (`stepsOfTrace`, with `rule` and `val`).  It is
compared with the trace made a witness again without the elimination, so that only the
elimination counts as a change; and where the result is rejected, the trace without the
elimination must be accepted, so that a loss in the conversion is not taken for one in the
elimination.  Where the criteria are ones `Witness.nonRedundantB` decides (`decided`) and the
trace passes it, the criteria keep the trace already: it is reported as it is, since the
elimination could only reorder its steps. -/
def eliminateWitness {α : Type} (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (want : Wanted Sig) (decided : Bool) (toTrace : List (StepD Sig) → List α)
    (elim : List α → List α) (rule : α → GLawfulProtocolRule Sig) (val : α → Sig.TermValuation)
    (wd : WitnessD) : EliminationD :=
  match decodeWitness Sig wd with
  | none => .unchanged
  | some w =>
      if decided && nonRedundantB registry D w then .unchanged else
      let dt := toTrace w
      match stepsOfTrace registry rule val dt, stepsOfTrace registry rule val (elim dt) with
      | some w₀, some w' =>
          if sameSteps w₀ w' then .unchanged
          else if want.accepts registry D w' then
            match encodeWitness w' with
            | some d => .eliminated d (String.intercalate "\n" (renderTrace registry w'))
            | none => .unchanged
          else if !want.accepts registry D w₀ then .unchanged
          else
            let L := labelsD registry w'
            let verdict := TraceEval.evalG registry.theory L (want.formula.toNNF true)
              (TraceFormula.dummyTV Sig) TraceFormula.dummyIV
            let formulaFails := (replayD registry w').isSome && freshUniqueB L &&
              verdict == some false
            let why := diagnose registry want.formula w'
            let why := if !why.isEmpty then why
              else if want.builtinCriteria then (redundancy? registry D w').getD ""
              else ""
            .rejected formulaFails why
      | _, _ => .unchanged

end Tamalean.Engine.Refutation.Search
