import TamaleanCore.ClashDH

/-!
# A protocol's equational theory, as the semantics will consume it

The carrier for the modulo-E work, built so that **a protocol declaring no theory pays
nothing** — in reduction time and in proof obligations alike.

The fact and action normalizers are *fields with `fun x => x` defaults*, not values
derived from `normTerm` by mapping over arguments.  That is the whole design decision.
Deriving them would make them non-definitional at the identity, because
`List.map id args = args` is a theorem and not `rfl`, and a rewrite obligation would
then sit in front of every generic lemma about steps even for the free theory.  As
fields they *are* definitionally the identity — `GFactPattern.evalT_free` is `rfl` —
while `normFact_eq` / `normAction_eq` keep them honest against `normTerm`.

(Concrete goals were never at risk either way: `List.map id` on a literal list computes,
so `decide`/`rfl` facts about concrete traces are unaffected.  It is the generic lemmas
that this protects.)

`GTheory.free` is the default and `GTheory.dh` is exponent commutativity, normalized by
the certified `dhNorm` (`DHNormalizeSpec.dhNorm_isNormalizingFor`).

The second half lifts the routing criterion of `DeterminateMatch.lean` from terms to
facts and actions, which is the form a source refinement would use: steer the search to
positions passing `DeterminateFact`, and there inversion pins the valuation exactly as
it does today (`evalT_determinesFact`).

**Still not wired into the semantics.**  `GStep.premise` / `.label` / `.conclusion` are
the three definitions where every trace term is built, and switching them to `evalT`
forces a design choice this file deliberately does not make: whether fact membership in
a state becomes membership *modulo* the theory.  That question wants deciding before the
switch, not during it.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## Applying a term normalizer to a fact or an action -/

def GFact.mapTerms (nrm : Sig.GTerm → Sig.GTerm) : GFact Sig → GFact Sig
  | .In t => .In (nrm t)
  | .Out t => .Out (nrm t)
  | .Fr t => .Fr (nrm t)
  | .KD t => .KD (nrm t)
  | .KU t => .KU (nrm t)
  | .ProtoFact s args => .ProtoFact s (args.map nrm)

def GAction.mapTerms (nrm : Sig.GTerm → Sig.GTerm) : GAction Sig → GAction Sig
  | .Fresh t => .Fresh (nrm t)
  | .K t => .K (nrm t)
  | .KU t => .KU (nrm t)
  | .ProtoAction a args => .ProtoAction a (args.map nrm)

/-! ## The theory carrier -/

/-- A protocol's equational theory, as the semantics will consume it.

The fact and action normalizers are **fields, not derived**, on purpose.  Deriving them
from `normTerm` by `mapTerms` would make them non-definitional at the identity
(`List.map id args = args` is a theorem, not `rfl`), which would put a rewrite in front
of every generic lemma about steps even for protocols that declare no theory.  As
fields with `fun x => x` defaults they *are* definitionally the identity; the coherence
obligations keep them honest. -/
structure GTheory (Sig : GProtocolSignature) where
  normTerm : Sig.GTerm → Sig.GTerm := fun t => t
  normFact : GFact Sig → GFact Sig := fun f => f
  normAction : GAction Sig → GAction Sig := fun a => a
  normFact_eq : ∀ f, normFact f = f.mapTerms normTerm := by
    intro f; cases f <;> simp [GFact.mapTerms]
  normAction_eq : ∀ a, normAction a = a.mapTerms normTerm := by
    intro a; cases a <;> simp [GAction.mapTerms]

namespace GTheory

/-- **The free theory**: no equations, every normalizer definitionally the identity. -/
def free (Sig : GProtocolSignature) : GTheory Sig := {}

@[simp] theorem free_normTerm (t : Sig.GTerm) : (free Sig).normTerm t = t := rfl
@[simp] theorem free_normFact (f : GFact Sig) : (free Sig).normFact f = f := rfl
@[simp] theorem free_normAction (a : GAction Sig) : (free Sig).normAction a = a := rfl

/-- **The DH theory**: exponent commutativity, normalized by `dhNorm`. -/
def dh (Sig : GProtocolSignature) (exp : Sig.FunSym) : GTheory Sig where
  normTerm := DH.dhNorm exp
  normFact := GFact.mapTerms (DH.dhNorm exp)
  normAction := GAction.mapTerms (DH.dhNorm exp)
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl

end GTheory

/-! ## Normalized evaluation -/

def GFactPattern.evalT (T : GTheory Sig) (F : GFactPattern Sig) (tv : Sig.TermValuation) :
    GFact Sig := T.normFact (F.eval tv)

def GActionPattern.evalT (T : GTheory Sig) (A : GActionPattern Sig)
    (tv : Sig.TermValuation) : GAction Sig := T.normAction (A.eval tv)

/-- **The payoff of putting the normalizer at fact level**: under the free theory,
normalized evaluation *is* evaluation — by `rfl`, so nothing downstream changes shape
and no protocol without a theory pays anything. -/
@[simp] theorem GFactPattern.evalT_free (F : GFactPattern Sig) (tv : Sig.TermValuation) :
    F.evalT (GTheory.free Sig) tv = F.eval tv := rfl

@[simp] theorem GActionPattern.evalT_free (A : GActionPattern Sig)
    (tv : Sig.TermValuation) : A.evalT (GTheory.free Sig) tv = A.eval tv := rfl


/-! ## The routing criterion, lifted to facts and actions

This is the form the checker would consume: a source refinement steers the search to
fact positions that pass `DeterminateFact`, and there inversion still pins the
valuation exactly as it does today. -/

namespace DH

/-- `Determinate`, at a fact pattern. -/
def DeterminateFact (exp : Sig.FunSym) : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => Determinate exp t
  | .ProtoFact _ args => DeterminateList exp args

/-- `Determinate`, at an action pattern. -/
def DeterminateAction (exp : Sig.FunSym) : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => Determinate exp t
  | .ProtoAction _ args => DeterminateList exp args

private theorem det_of_list {exp : Sig.FunSym} {args : List Sig.GTermPattern}
    {v₁ v₂ : Sig.TermValuation}
    (h₁ : ∀ id, dhNorm exp (v₁ id) = v₁ id) (h₂ : ∀ id, dhNorm exp (v₂ id) = v₂ id)
    (hdet : DeterminateList exp args = true)
    (heq : (args.map (GTermPattern.eval · v₁)).map (dhNorm exp)
      = (args.map (GTermPattern.eval · v₂)).map (dhNorm exp)) :
    ∀ id ∈ args.flatMap GTermPattern.metas, v₁ id = v₂ id := by
  intro id hid
  simp only [List.mem_flatMap] at hid
  obtain ⟨q, hq, hqid⟩ := hid
  refine evalN_determines exp h₁ h₂ q (determinateList_mem exp hdet q hq) ?_ id hqid
  simp only [List.map_map] at heq
  exact map_eq_pointwise args heq q hq

/-- **Fact-level determinacy modulo DH.**  At a fact position the criterion accepts,
two runs explaining the same (normalized) fact agree on its metavariables — which is
exactly what a backward search needs in order to invert there. -/
theorem evalT_determinesFact (exp : Sig.FunSym) {v₁ v₂ : Sig.TermValuation}
    (h₁ : ∀ id, dhNorm exp (v₁ id) = v₁ id) (h₂ : ∀ id, dhNorm exp (v₂ id) = v₂ id)
    (F : GFactPattern Sig) (hdet : DeterminateFact exp F = true)
    (heq : F.evalT (GTheory.dh Sig exp) v₁ = F.evalT (GTheory.dh Sig exp) v₂) :
    ∀ id ∈ F.metas, v₁ id = v₂ id := by
  cases F with
  | In t | Out t | Fr t | KD t | KU t =>
      simp only [GFactPattern.evalT, GTheory.dh, GFact.mapTerms, GFactPattern.eval] at heq
      injection heq with heq
      exact evalN_determines exp h₁ h₂ t hdet heq
  | ProtoFact s args =>
      simp only [GFactPattern.evalT, GTheory.dh, GFact.mapTerms, GFactPattern.eval] at heq
      injection heq with _ heq
      exact det_of_list h₁ h₂ hdet heq

end DH

end TamaleanCore
