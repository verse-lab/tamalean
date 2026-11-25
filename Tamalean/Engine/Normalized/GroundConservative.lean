module

public import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Normalized.ModuloTheory
public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Engine.Syntax.Formula

/-!
# Conservativity of the ground equations

`DestructorLayer.lean` certifies a carrier for `E_B ∪ E_G`, where `E_G` holds equations whose
right-hand side is a public constant (`verify(sign(m, k), pk(k)) = true`).  Tamarin treats
such an equation as an equation only.  The attacker keeps its construction rules `c_verify`
and `c_true`, and gets no deconstruction rule (a ground public right-hand side yields none in
`IntruderRules.hs`).  So a model with and without the equation has the **same rules**, and only
its **theory** changes.

This module relates two registries set up that way (`GroundExtension regB regV`):

* the base `regB`, whose carrier is the layer of the destructor equations `D` over a theory `R`
  (`R.withDestructors D`);
* the faithful `regV`, with the same rules and the same layer with the ground equations too
  (`R.withDestructors (D.addGround G _)`).

There are two transfers, and they go in opposite directions.  Neither is an equivalence, and
none is claimed: `E_G` identifies terms that `E_B` keeps apart, so the two registries really
have different traces.

1. **All-traces lemmas, `regB ⟹ regV`** (`GroundExtension.holds`,
   `GroundExtension.moduloHolds`).  Every `regV` trace is simulated by a `regB` trace with the
   *same action labels* (`traces_V_to_B`).  A `regV` step `(r, σ)` becomes the `regB` step
   `(r, nV ∘ σ)`, where `nV` is the faithful normalizer.  The facts are equal because the rule's
   patterns avoid the ground-rule heads (`norm_b_eval_norm_g`).  The only rule that mentions a
   ground-rule head is the attacker's construction rule there (`kuApply verify`).  If its result
   collapses (the redex `verify(sign(m, k), pk(k))`), the step becomes the construction of the
   constant (`kuApply true`).  `KU` is persistent, so the state and label are the same.  The
   formula is then transferred on the common labels.

   **Covered shape** (`TraceFormula.forallAvoids`): a prefix of message quantifiers `∀ x.`
   (any sort), over a body with **no message quantifier**.  Timepoint quantifiers, all
   connectives including `¬` and `→`, action atoms and `=` are all allowed, and every
   pattern must avoid the ground-rule heads.  This is the shape `tamarinProperty` builds for
   `All x⃗ #i⃗. hyp ==> conseq` when the consequent binds only timepoints.  All six
   all-traces lemmas of `dh.spthy` have it.

2. **Exists-trace lemmas, `regB ⟹ regV`, for one witness** (`GroundExtension.sat_of_base`).
   Take a `regB` trace in which every fact and action it exposes avoids the ground-rule heads.
   This is a decidable check on a concrete trace (`GStep.exposedAvoid`).  That trace, with
   each step's theory switched to `regV.theory`, is a `regV` trace with the same labels
   (`traces_B_to_V`).  A **positive** formula it satisfies over `regB` holds over `regV` too.
   Positive means (`TraceFormula.positive`) `∃ x.`, `∃ #i.`, `∀ #i.`, `∧`, `∨`, action atoms,
   `=` and timepoint atoms, with no `¬`, `→` or `∀ x.`.  This is the shape of an
   `exists-trace` lemma such as `exec`.

Neither direction goes further.  A `regB` trace may apply `c_verify` to a redex.  That step
is labelled `KU(verify(sign(m, k), pk(k)))` in `regB` and `KU(true)` in `regV`, so the trace is
not a `regV` trace with the same labels.  Item 1 does not cover message quantifiers inside the
body either.  `evalT_body_iff` needs every value of the valuation to be `regV`-normal, and a
quantifier inside the body would put a `regB` normal form there.

The proofs about these definitions are in `GroundConservativeSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

/-! ## Avoiding the ground-rule heads, lifted to rules, formulas and ground terms -/

/-- Every term pattern of the fact avoids `heads`. -/
def GFactPattern.avoids (heads : Sig.FunSym → Bool) : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => patAvoids heads t
  | .ProtoFact _ args => patAvoidsList heads args

/-- Every term pattern of the action avoids `heads`. -/
def GActionPattern.avoids (heads : Sig.FunSym → Bool) : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => patAvoids heads t
  | .ProtoAction _ args => patAvoidsList heads args

/-- The side condition's pattern avoids `heads`. -/
def GTermCondition.avoids (heads : Sig.FunSym → Bool) :
    GTermCondition Sig.toGTermSignature → Bool
  | .isFresh t | .isConst t => patAvoids heads t

/-- Every pattern of the rule (premises, actions, conclusions, side conditions) avoids
`heads`. -/
def GProtocolRule.avoids (heads : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Bool :=
  r.premises.all (·.avoids heads) && r.actions.all (·.avoids heads) &&
    r.conclusions.all (·.avoids heads) && r.sideConditions.all (·.avoids heads)

/-- A formula body: **no message quantifier**, and every pattern avoids `heads`. -/
def TraceFormula.bodyAvoids (heads : Sig.FunSym → Bool) : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.avoids heads
  | .mEq a b => patAvoids heads a && patAvoids heads b
  | .neg φ => φ.bodyAvoids heads
  | .and φ ψ => φ.bodyAvoids heads && ψ.bodyAvoids heads
  | .or φ ψ => φ.bodyAvoids heads && ψ.bodyAvoids heads
  | .imp φ ψ => φ.bodyAvoids heads && ψ.bodyAvoids heads
  | .allT _ φ => φ.bodyAvoids heads
  | .exT _ φ => φ.bodyAvoids heads
  | .allM _ _ _ | .exM _ _ _ => false

/-- **The all-traces shape the transfer covers**: a prefix of universal message quantifiers
over a `bodyAvoids` body. -/
def TraceFormula.forallAvoids (heads : Sig.FunSym → Bool) : TraceFormula Sig → Bool
  | .allM _ _ φ => φ.forallAvoids heads
  | .tt => true
  | .ff => true
  | .action A i => (TraceFormula.action A i).bodyAvoids heads
  | .tLt i j => (TraceFormula.tLt i j).bodyAvoids heads
  | .tEq i j => (TraceFormula.tEq i j).bodyAvoids heads
  | .mEq a b => (TraceFormula.mEq a b).bodyAvoids heads
  | .neg φ => (TraceFormula.neg φ).bodyAvoids heads
  | .and φ ψ => (TraceFormula.and φ ψ).bodyAvoids heads
  | .or φ ψ => (TraceFormula.or φ ψ).bodyAvoids heads
  | .imp φ ψ => (TraceFormula.imp φ ψ).bodyAvoids heads
  | .exM _ _ _ => false
  | .allT i φ => (TraceFormula.allT i φ).bodyAvoids heads
  | .exT i φ => (TraceFormula.exT i φ).bodyAvoids heads

/-- **The exists-trace shape the transfer covers**: no negation, no implication, no universal
message quantifier. -/
def TraceFormula.positive : TraceFormula Sig → Bool
  | .tt | .ff | .action _ _ | .tLt _ _ | .tEq _ _ | .mEq _ _ => true
  | .and φ ψ => φ.positive && ψ.positive
  | .or φ ψ => φ.positive && ψ.positive
  | .exM _ _ φ => φ.positive
  | .exT _ φ => φ.positive
  | .allT _ φ => φ.positive
  | .neg _ | .imp _ _ | .allM _ _ _ => false

mutual

/-- No application in the ground term is headed by one of `heads`. -/
def GTerm.avoidsHeads {TSig : GTermSignature} (heads : TSig.FunSym → Bool) :
    GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => !heads f && GTerm.avoidsHeadsList heads args

def GTerm.avoidsHeadsList {TSig : GTermSignature} (heads : TSig.FunSym → Bool) :
    List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => t.avoidsHeads heads && GTerm.avoidsHeadsList heads ts

end

/-- Every term of the fact avoids `heads`. -/
def GFact.avoidsHeads (heads : Sig.FunSym → Bool) : GFact Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.avoidsHeads heads
  | .ProtoFact _ args => GTerm.avoidsHeadsList heads args

/-- Every term of the action avoids `heads`. -/
def GAction.avoidsHeads (heads : Sig.FunSym → Bool) : GAction Sig → Bool
  | .Fresh t | .K t | .KU t => t.avoidsHeads heads
  | .ProtoAction _ args => GTerm.avoidsHeadsList heads args

/-! ## The rules a ground extension admits -/

namespace GroundRules

variable (G : GroundRules Sig.toGTermSignature)

/-- A rule is admissible if it avoids the ground-rule heads, or if it is the attacker's
construction rule at a ground-rule head (Tamarin's `c_verify`). -/
def ruleAdmissible (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.avoids G.hasRule ||
    G.rules.any fun r => decide (lr.rule = AttackerRules.kuApplyRule Sig r.head)

/-- Every ground right-hand side is a nullary application `c()` of a symbol of arity `0`.
Its construction rule (Tamarin's `c_true`) is among `rules`. -/
def rhsConstructible (rules : List (GLawfulProtocolRule Sig)) : Bool :=
  G.rules.all fun r =>
    match r.rhs with
    | .func c [] => decide (Sig.funArity c = 0) &&
        rules.any fun lr => decide (lr.rule = AttackerRules.kuApplyRule Sig c)
    | _ => false

end GroundRules

end Tamalean.Core
