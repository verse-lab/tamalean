module

public import Tamalean.Engine.Search.Seed
public import Tamalean.Engine.NonRedundant.GuardedInvariance
public import Tamalean.Engine.Proof.Checker.Instantiate
public import Tamalean.Engine.Proof.Constraints.Constraint

/-!
# Tamarin's induction: the step cases

Tamarin proves a lemma `φ` by induction on the trace (`ginduct`, in Tamarin's
`Theory/Constraint/System/Guarded.hs`): a trace that violates `φ` has a shortest prefix that
violates it, and the prefix one position shorter satisfies it.  The step case is that prefix: it
violates `φ`, its last position is `L` (the constraint `Constraint.last L`), and `φ` holds on the
positions before `L`, the induction hypothesis.  Tamarin writes the hypothesis with its atom
`last`: every time point of a universal block of `φ` gets the disjunct `last(#t)`, every one of
an existential block the conjunct `¬last(#t)` (`toInductionHypothesis`).  Here they are
`¬(#t < L)` and `#t < L` (`relativize`), atoms the search already reads; with the constraint
`last L`, the checker reads them as Tamarin evaluates `last` (`Last.lean`).

A lemma that is a conjunction at the top has one step case per conjunct (`stepCases`), each with
the hypotheses of all conjuncts: the shortest prefix violates some conjunct, and the prefix one
shorter satisfies all of them.  Restrictions are read as Tamarin reads them: one that holds on
every prefix of a trace it holds on (`NNFFormula.safeIn`, Tamarin's safety formulas and more) is a
formula of the step case; any other is also part of the hypothesis, `others ⇒ φ`
(`underOthers`), as Tamarin conjoins it to the counterexample.

The step case of the conjunct `ψ` (`stepCase`) is the seed of `ψ` (`Seed.seedOf`), the
restrictions, the hypotheses, and `last L`, with `L` above every slot of the seed and the
restrictions and each hypothesis's variables moved above them.  `casesReady` decides what the
induction asks of the lemma: closed, with an observation in each conjunct's antecedent (the
lemma holds on the empty trace), and with every existential time point of a hypothesis guarded
(`NNFFormula.exGuardedIn`), so that a witness on a prefix is a position of the prefix.  The proofs
are in `InductionStepSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Induction

open Tamalean.Core Refutation.Checker Refutation.Seed

variable {Sig : GProtocolSignature}

/-! ## The hypothesis -/

/-- **The guard atoms of a block, in front of its matrix**: `¬(#t < L)` for each time point `#t`
of a universal block, as disjuncts; `#t < L` for each of an existential block, as conjuncts. -/
def guardBlock (L : TimeMetaId) : Bool → List TimeMetaId → NNFFormula Sig → NNFFormula Sig
  | _, [], φ => φ
  | true, t :: ts, φ => .or (.atom false (.tLt t L)) (guardBlock L true ts φ)
  | false, t :: ts, φ => .and (.atom true (.tLt t L)) (guardBlock L false ts φ)

/-- **A formula relativized to the positions before `L`**, inside a block of quantifiers: of
universals (`true`) or existentials (`false`), whose time points so far are `ts`.  A block is a
run of quantifiers of one kind, of messages and time points, as Tamarin reads one; its guard atoms
go in front of its matrix (`guardBlock`), so that one instance of the block instantiates all of
them.  A conjunction, a disjunction and a quantifier of the other kind end the block. -/
def relAux (L : TimeMetaId) : Bool → List TimeMetaId → NNFFormula Sig → NNFFormula Sig
  | true, ts, .allT i b => .allT i (relAux L true (ts ++ [i]) b)
  | true, ts, .allM s x b => .allM s x (relAux L true ts b)
  | true, ts, .exT i b => guardBlock L true ts (.exT i (relAux L false [i] b))
  | true, ts, .exM s x b => guardBlock L true ts (.exM s x (relAux L false [] b))
  | false, ts, .exT i b => .exT i (relAux L false (ts ++ [i]) b)
  | false, ts, .exM s x b => .exM s x (relAux L false ts b)
  | false, ts, .allT i b => guardBlock L false ts (.allT i (relAux L true [i] b))
  | false, ts, .allM s x b => guardBlock L false ts (.allM s x (relAux L true [] b))
  | pol, ts, .and a b => guardBlock L pol ts (.and (relAux L true [] a) (relAux L true [] b))
  | pol, ts, .or a b => guardBlock L pol ts (.or (relAux L true [] a) (relAux L true [] b))
  | pol, ts, .tt => guardBlock L pol ts .tt
  | pol, ts, .ff => guardBlock L pol ts .ff
  | pol, ts, .atom b a => guardBlock L pol ts (.atom b a)

/-- **A formula relativized to the positions before `L`**: Tamarin's induction hypothesis, with
`last(#t)` written `¬(#t < L)` and `¬last(#t)` written `#t < L`. -/
def relativize (L : TimeMetaId) (φ : NNFFormula Sig) : NNFFormula Sig := relAux L true [] φ

/-- The restrictions that hold on every prefix of a trace they hold on (`NNFFormula.safeIn`). -/
def safeRestriction (r : TraceFormula Sig) : Bool := (r.toNNF true).safeIn []

/-- The restrictions implying `ψ`, one implication each: `r₁ ⇒ (r₂ ⇒ … ⇒ ψ)`. -/
def impAll : List (TraceFormula Sig) → TraceFormula Sig → TraceFormula Sig
  | [], ψ => ψ
  | r :: rs, ψ => .imp r (impAll rs ψ)

/-- **The conjunct `ψ` under the restrictions that are not safe**: they imply `ψ`, as Tamarin
conjoins such a restriction to the counterexample.  `ψ` itself where every restriction is
safe. -/
def underOthers (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) : TraceFormula Sig :=
  impAll (Rs.filter (!safeRestriction ·)) ψ

/-- The formula of the hypothesis of the conjunct `χ`, before its relativization: `χ` under the
restrictions that are not safe, its variables moved up by `offM` and `offT`. -/
def hypothesisBody (offM offT : Nat) (Rs : List (TraceFormula Sig)) (χ : TraceFormula Sig) :
    NNFFormula Sig :=
  ((underOthers Rs χ).toNNF true).mapVars (shiftM offM) (shiftT offT)

/-! ## The step cases -/

/-- The seed of the step case of the conjunct `ψ`, before its hypotheses: the seed of `ψ`, and
the restrictions. -/
def caseSeed (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) : Ctx Sig :=
  seedOf ψ ++ Rs.map fun r => .formula (r.toNNF true)

/-- **The last slot of the step case of `ψ`**: above every slot of its seed. -/
def lastSlot (Rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) : TimeMetaId :=
  ⟨ctxSlotCeil (caseSeed Rs ψ)⟩

/-- **The hypothesis of the conjunct `χ` in the step case of `ψ`**: `χ` under the restrictions
that are not safe, its variables moved above every variable of the seed and above the last slot,
relativized to the positions before it. -/
def hypothesisIn (Rs : List (TraceFormula Sig)) (ψ χ : TraceFormula Sig) : NNFFormula Sig :=
  relativize (lastSlot Rs ψ)
    (hypothesisBody (ctxTermCeil (caseSeed Rs ψ)) ((lastSlot Rs ψ).val + 1) Rs χ)

/-- **The step case of the conjunct `ψ`** of a lemma whose conjuncts are `φs`: the seed of `ψ`,
the restrictions, the hypotheses of every conjunct, and the last position. -/
def stepCase (Rs : List (TraceFormula Sig)) (φs : List (TraceFormula Sig)) (ψ : TraceFormula Sig) :
    Ctx Sig :=
  caseSeed Rs ψ ++ φs.map (fun χ => .formula (hypothesisIn Rs ψ χ)) ++ [.last (lastSlot Rs ψ)]

/-- **The step cases of the lemma `φ` under the restrictions `Rs`**, one per conjunct of `φ`
(`Seed.conjuncts`), in order. -/
def stepCases (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig) : List (Ctx Sig) :=
  (conjuncts φ).map (stepCase Rs (conjuncts φ))

/-- **An observation among the conjuncts of the conjunct's antecedent**: on the empty trace the
antecedent is false, so the conjunct holds there. -/
def hasObservation (ψ : TraceFormula Sig) : Bool :=
  match antecedent? (peelPrefix ψ).2 with
  | some (hyp, _) => (conjuncts hyp).any fun c => (observation? c).isSome
  | none => false

/-- **What the induction asks of the lemma `φ` under the restrictions `Rs`**: `φ` and the
restrictions are closed; each conjunct of `φ` has an observation in its antecedent; and in every
step case, every existential time point of every hypothesis is guarded
(`NNFFormula.exGuardedIn`). -/
def casesReady (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig) : Bool :=
  (φ.toNNF true).closed && Rs.all (fun r => (r.toNNF true).closed) &&
    (conjuncts φ).all fun ψ => hasObservation ψ &&
      (conjuncts φ).all fun χ =>
        (hypothesisBody (ctxTermCeil (caseSeed Rs ψ)) ((lastSlot Rs ψ).val + 1) Rs χ).exGuardedIn []

end Tamalean.Core.Refutation.Induction
