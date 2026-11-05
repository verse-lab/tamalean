module

public import Tamalean.Engine.Search.Seed

/-!
# Trace induction: the step lemmas of a lemma

`certify by_induction` proves a lemma `φ = ∀x̄ #ī. hyp ⇒ conseq` by induction on one trace, on the
position of the latest of its time points `ī`.  It proves the **step lemma**

    ∀x̄ #ī. hyp ∧ (∀x̄' #ī'. hyp' ∧ max ī' < max ī ⇒ conseq') ⇒ conseq

in its place: the lemma with the **induction hypothesis** in its antecedent, which is the lemma
itself, its variables renamed, for every instance all of whose time points lie before the latest
of `ī` (`earlier`: `⋀_k ⋁_l #i'_k < #i_l`).  Where the step lemma holds on a trace, a strong
induction on that latest position gives the lemma there
(`Tamalean/Core/Search/TraceInductionSound.lean`), whatever the theory and whatever traces a
statement is about.  The step lemma is an ordinary lemma, which `certify` proves like any other:
its seed has the hypothesis as one more formula, which the search instantiates wherever the
hypothesis's guard matches an action of the leaf, and the ordering is decided at once at an
action the leaf orders before the counterexample.

A lemma that is a conjunction `φ₁ ∧ … ∧ φₙ` at the top (`conjuncts`), each conjunct of that shape,
is proved by mutual induction: one step lemma per conjunct, each with the hypotheses of all the
conjuncts, for the instances before its own (`steps`); the strong induction runs over the
instances of all of them at once.  A lemma of one conjunct has one step lemma.

The hypotheses' variables are moved above the variables of every conjunct's prefix (`offsets`), so
that the ordering atoms compare a hypothesis's time points with the step lemma's own.

This is not Tamarin's induction (`ginduct`, in Tamarin's `Theory/Constraint/System/Guarded.hs`),
which takes the shortest prefix of the trace that violates the lemma and relativizes its
hypothesis to the positions before the last one, a constraint `last` of the system;
`LIMITATIONS.md` §9 says what the induction here lacks against it.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Induction

open Tamalean.Core Refutation.Checker Refutation.Seed

variable {Sig : GProtocolSignature}

/-- The conjunction of a list of formulas: `⊤` for none, the formula itself for one. -/
def conjL : List (TraceFormula Sig) → TraceFormula Sig
  | [] => .tt
  | [a] => a
  | a :: as => .and a (conjL as)

/-- The disjunction of a list of formulas: `⊥` for none, the formula itself for one. -/
def disjL : List (TraceFormula Sig) → TraceFormula Sig
  | [] => .ff
  | [a] => a
  | a :: as => .or a (disjL as)

/-- A binder of a prefix with its variable moved up by `offM` (a message) or `offT` (a time
point). -/
def shiftBinder (offM offT : Nat) : Binder → Binder
  | .msg x => .msg (shiftM offM x)
  | .time i => .time (shiftT offT i)

/-- A formula with every variable moved up, bound ones included, through its negation normal
form. -/
def shiftFormula (offM offT : Nat) (ψ : TraceFormula Sig) : TraceFormula Sig :=
  ((ψ.toNNF true).mapVars (shiftM offM) (shiftT offT)).toTrace

/-- **An instance before the counterexample**: each time point of the instance (`ts'`, moved up by
`offT`) is before one of the counterexample's (`ts`), so the instance's latest time point is
before the counterexample's latest. -/
def earlier (offT : Nat) (ts' ts : List TimeMetaId) : TraceFormula Sig :=
  conjL (ts'.map fun t => disjL (ts.map fun u => .tLt (shiftT offT t) u))

/-- **The induction hypothesis of the conjunct `ψ`**, for a counterexample whose time points are
`ts`: `ψ` for every instance before it (`earlier`), its variables moved up by `offM`, `offT`.
`⊤` for a conjunct of another shape, which the induction refuses (`ready`). -/
def hypothesis (offM offT : Nat) (ts : List TimeMetaId) (ψ : TraceFormula Sig) :
    TraceFormula Sig :=
  match antecedent? (peelPrefix ψ).2 with
  | some (hyp, conseq) =>
      let bs := (peelPrefix ψ).1
      closeAll (bs.map (shiftBinder offM offT))
        (.imp (.and (shiftFormula offM offT hyp) (earlier offT (timeBinders bs) ts))
          (shiftFormula offM offT conseq))
  | none => .tt

/-- **The step lemma of the conjunct `φ`** of a lemma whose conjuncts are `φs`: `φ` with the
hypotheses of all of `φs` for its instance's time points in its antecedent. -/
def stepLemma (offM offT : Nat) (φs : List (TraceFormula Sig)) (φ : TraceFormula Sig) :
    TraceFormula Sig :=
  match antecedent? (peelPrefix φ).2 with
  | some (hyp, conseq) =>
      let bs := (peelPrefix φ).1
      closeAll bs
        (.imp (.and hyp (conjL (φs.map (hypothesis offM offT (timeBinders bs))))) conseq)
  | none => φ

/-- One more than the largest of a list of numbers, `0` for none. -/
def ceilOf (ns : List Nat) : Nat := ns.foldr (fun n m => max (n + 1) m) 0

/-- **Where the hypotheses' variables start**: above every message variable and every time point
of the conjuncts' prefixes. -/
def offsets (φs : List (TraceFormula Sig)) : Nat × Nat :=
  (ceilOf (φs.flatMap fun ψ => (msgBinders (peelPrefix ψ).1).map (·.val)),
    ceilOf (φs.flatMap fun ψ => (timeBinders (peelPrefix ψ).1).map (·.val)))

/-- **The step lemmas of the lemma `φ`**, one per conjunct (`conjuncts`), in order. -/
def steps (φ : TraceFormula Sig) : List (TraceFormula Sig) :=
  (conjuncts φ).map (stepLemma (offsets (conjuncts φ)).1 (offsets (conjuncts φ)).2 (conjuncts φ))

/-- A conjunct has an antecedent after its universal prefix. -/
def hasAntecedent (ψ : TraceFormula Sig) : Bool := (antecedent? (peelPrefix ψ).2).isSome

/-- A conjunct has a time point in its universal prefix, a position to induct on. -/
def hasTimePoint (ψ : TraceFormula Sig) : Bool := !(timeBinders (peelPrefix ψ).1).isEmpty

/-- **The lemma the induction takes**: it is closed, and each of its conjuncts is
`∀x̄ #ī. hyp ⇒ conseq` (or `∀x̄ #ī. ¬ hyp`) with a time point among `ī`. -/
def ready (φ : TraceFormula Sig) : Bool :=
  (φ.toNNF true).closed && (conjuncts φ).all fun ψ => hasAntecedent ψ && hasTimePoint ψ

/-- **The induction hypotheses in a context the search starts from for a step lemma**, of a lemma
of `n` conjuncts: the `n` constraints before the last one.  The seed of a step lemma
(`Seed.seedOf`, `Seed.seedOfParts`) has its antecedent's observations, then the antecedent's other
conjuncts, the hypotheses last among them, one per conjunct of the lemma and in their order, and
then the negated consequent; the lemmas `certify` seeds go in front of it (`Seed.seedLemmas`). -/
def hypothesesIn (n : Nat) (ctx : Ctx Sig) : List (Constraint Sig) :=
  (ctx.dropLast.reverse.take n).reverse

/-- The formulas among `hypothesesIn n ctx`: what the search for a step lemma marks as the
hypothesis (`CriteriaData.hypotheses`). -/
def hypothesisFormulas (n : Nat) (ctx : Ctx Sig) : List (NNFFormula Sig) :=
  (hypothesesIn n ctx).filterMap fun c => match c with
    | .formula φ => some φ
    | _ => none

end Tamalean.Core.Refutation.Induction
