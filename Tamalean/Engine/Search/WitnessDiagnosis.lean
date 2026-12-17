module

public import Tamalean.Engine.Normalized.Witness
public import Tamalean.Engine.Search.RefutationGraph

/-!
# Why a witness fails the check

`Witness.check` (`Witness.lean`) answers yes or no.  `diagnose` runs the same check and says where
it fails: the step that cannot fire and the premise it misses, the fresh name generated twice, the
subformula that is false, or the quantifier the evaluator does not decide.  Steps are numbered
from 0, as the positions of the trace.

It is untrusted and words messages only: those of the tactic `witness` on a witness that fails,
and those about a trace built from a leaf of a failed search (`SolvedForm.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Witness

open Tamalean.Engine Tamalean.Engine.TraceEval

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Diagnosis (untrusted: it only words the error messages) -/

/-- A step, for a message: its position and its rule. -/
def stepLabel (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (k : Nat) (st : StepD Sig) : String :=
  match registry.rules[st.rule]? with
  | some r => s!"step {k} ({r.name})"
  | none => s!"step {k}"

/-- Why rule `r` cannot fire under `ρ` in `s`. -/
def whyNot (T : GTheory Sig) (s : StateD Sig) (r : GLawfulProtocolRule Sig)
    (ρ : Sig.TermValuation) : String :=
  let prem := premisesOf T r ρ
  match r.rule.sideConditions.find? (fun c => !condB T ρ c) with
  | some (.isFresh t) => s!"its parameter {T.normTerm (t.eval ρ)} is not a fresh name"
  | some (.isConst t) => s!"its parameter {T.normTerm (t.eval ρ)} is not a public name"
  | none =>
      match (persistentOf prem).find? (fun f => !s.persistent.contains f) with
      | some f => s!"its premise {f} is not in the state"
      | none =>
          let lin := linearOf prem
          match lin.find? (fun f => s.linear.count f < lin.count f) with
          | some f =>
              if s.linear.count f = 0 then s!"its premise {f} is not in the state"
              else s!"it consumes {f} {lin.count f} times, and the state has it \
                {s.linear.count f} times"
          | none => "it cannot fire"

/-- The first step of a witness that cannot fire, from `s`, with the reason. -/
@[expose] def diagnoseReplay (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    StateD Sig → Nat → List (StepD Sig) → Option String
  | _, _, [] => none
  | s, k, st :: sts =>
      match registry.rules[st.rule]? with
      | none => some s!"step {k} names rule {st.rule}, and the registry has \
          {registry.rules.length} rules"
      | some r =>
          match fireD registry.theory s r st.valuation with
          | some s' => diagnoseReplay registry s' (k + 1) sts
          | none =>
              let arity := if st.vals.length < r.rule.params.length then
                  s!" ({r.name} has {r.rule.params.length} parameters, and the step gives \
                    {st.vals.length} values)"
                else ""
              some s!"{stepLabel registry k st} cannot fire: \
                {whyNot registry.theory s r st.valuation}{arity}"

/-- A fresh name the labels generate twice, with the two steps. -/
@[expose] def diagnoseFresh (L : Labels Sig) : Option String :=
  let occ := freshOccs L
  occ.findSome? fun a => (occ.find? fun b => decide (a.1 = b.1) && decide (a.2 ≠ b.2)).map
    fun b => s!"the fresh name {a.1} is generated twice, at steps {a.2} and {b.2}"

/-- A formula, for a message. -/
@[expose] def showF (φ : NNFFormula Sig) : String := Refutation.Graph.renderFormula φ

/-- Where the evaluator leaves `φ` undecided: the first quantifier it cannot decide. -/
partial def undecided (T : GTheory Sig) (L : Labels Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → Option String
  | .and a b, tv, iv | .or a b, tv, iv =>
      if evalG T L a tv iv = none then undecided T L a tv iv else undecided T L b tv iv
  | φ@(.exM s x body), tv, iv =>
      match posGuards T x [] body with
      | none => some s!"the quantifier ∃?{x.val} of {showF φ} is not decided: ?{x.val} has no \
          guard, an action of its body in which it occurs where normalization keeps it (not \
          under a theory symbol), or an equation whose other side is fixed further out or \
          guarded in turn"
      | some gs => (cands T L tv gs).findSome? fun c =>
          let tv' := tv.set x (T.normTerm c)
          if s.okB (T.normTerm c) && evalG T L body tv' iv = none then
            undecided T L body tv' iv else none
  | φ@(.allM s x body), tv, iv =>
      match negGuards T x [] body with
      | none => some s!"the quantifier ∀?{x.val} of {showF φ} is not decided: ?{x.val} has no \
          guard, an action of its premise in which it occurs where normalization keeps it (not \
          under a theory symbol), or an equation whose other side is fixed further out or \
          guarded in turn"
      | some gs => (cands T L tv gs).findSome? fun c =>
          let tv' := tv.set x (T.normTerm c)
          if s.okB (T.normTerm c) && evalG T L body tv' iv = none then
            undecided T L body tv' iv else none
  | φ@(.exT i body), tv, iv =>
      match posTimeGuards i [] body with
      | some gs => (timeCands L.length iv gs).findSome? fun k =>
          if evalG T L body tv (iv.set i k) = none then undecided T L body tv (iv.set i k)
          else none
      | none => some s!"the quantifier ∃#{i.val} of {showF φ} is not decided: #{i.val} has no \
          guard, an action of its body at #{i.val}, or an equality of #{i.val} with a time point \
          bound further out or guarded in turn"
  | φ@(.allT i body), tv, iv =>
      match negTimeGuards i [] body with
      | some gs => (timeCands L.length iv gs).findSome? fun k =>
          if evalG T L body tv (iv.set i k) = none then undecided T L body tv (iv.set i k)
          else none
      | none => some s!"the quantifier ∀#{i.val} of {showF φ} is not decided: #{i.val} has no \
          guard, an action of its premise at #{i.val}, or an equality of #{i.val} with a time \
          point bound further out or guarded in turn"
  | _, _, _ => none

/-- Why `φ`, which the evaluator finds false, is false: the subformula that fails, with the
values of the quantifiers above it. -/
partial def whyFalse (T : GTheory Sig) (L : Labels Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → String
  | .ff, _, _ => "⊥ is false"
  | .atom pos (.action A i), tv, iv =>
      if pos then s!"{A.evalT T tv} does not occur at step {iv i} (#{i.val})"
      else s!"{A.evalT T tv} occurs at step {iv i} (#{i.val})"
  | .atom pos (.mEq a b), tv, _ =>
      if pos then s!"{T.normTerm (a.eval tv)} ≠ {T.normTerm (b.eval tv)}"
      else s!"{T.normTerm (a.eval tv)} = {T.normTerm (b.eval tv)}"
  | .atom pos (.tLt i j), _, iv =>
      s!"#{i.val} = {iv i} is {if pos then "not " else ""}before #{j.val} = {iv j}"
  | .atom pos (.tEq i j), _, iv =>
      s!"#{i.val} = {iv i} and #{j.val} = {iv j} are {if pos then "not " else ""}equal"
  | .and a b, tv, iv =>
      if evalG T L a tv iv = some false then whyFalse T L a tv iv else whyFalse T L b tv iv
  | φ@(.or a b), tv, iv =>
      s!"neither side of {showF φ} holds: {whyFalse T L a tv iv}; and {whyFalse T L b tv iv}"
  | φ@(.exM _ x body), tv, _ =>
      let cs := match posGuards T x [] body with
        | some gs => (cands T L tv gs).map T.normTerm
        | none => []
      s!"no value of ?{x.val} satisfies {showF φ} (its candidates: {cs.take 6}\
        {if cs.length > 6 then ", …" else ""})"
  | φ@(.allM s x body), tv, iv =>
      let cs := match negGuards T x [] body with
        | some gs => (cands T L tv gs).map T.normTerm
        | none => []
      match cs.find? (fun c => s.okB c && evalG T L body (tv.set x c) iv = some false) with
      | some c => s!"at ?{x.val} = {c}: {whyFalse T L body (tv.set x c) iv}"
      | none => s!"{showF φ} is false"
  | φ@(.exT _ _), _, _ => s!"no step satisfies {showF φ}"
  | φ@(.allT i body), tv, iv =>
      let ks := match negTimeGuards i [] body with
        | some gs => timeCands L.length iv gs
        | none => []
      match ks.find? (fun k => evalG T L body tv (iv.set i k) = some false) with
      | some k => s!"at #{i.val} = {k}: {whyFalse T L body tv (iv.set i k)}"
      | none => s!"{showF φ} is false"
  | φ, _, _ => s!"{showF φ} is false"

/-- **Why a witness fails the check**, or `""` when it passes: the first step that cannot fire, a
fresh name generated twice, or why the evaluator does not find the formula true on the labels. -/
@[expose] def diagnose (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (φ : TraceFormula Sig) (w : List (StepD Sig)) :
    String :=
  match diagnoseReplay registry ⟨[], []⟩ 0 w with
  | some msg => msg
  | none =>
      let L := labelsD registry w
      match diagnoseFresh L with
      | some msg => msg
      | none =>
          let ψ := φ.toNNF true
          let tv := TraceFormula.dummyTV Sig
          let iv := TraceFormula.dummyIV
          match evalG registry.theory L ψ tv iv with
          | some true => ""
          | some false => s!"the trace does not satisfy the formula: \
              {whyFalse registry.theory L ψ tv iv}"
          | none => s!"the formula is outside the fragment the evaluator decides: \
              {(undecided registry.theory L ψ tv iv).getD (showF ψ)}"

end Tamalean.Engine.Witness
