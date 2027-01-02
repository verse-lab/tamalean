module

public import Tamalean.Metatheory.Search.LaidDeconstruction
public import Tamalean.Metatheory.Normalized.ArgwiseBound
public import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Metatheory.Search.LaidCriteria
import Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Normalized.WitnessSound

/-!
# The `KU` of a fresh name after its `KD`: a `coerce`, or a construction that may collapse

Deconstruction before construction asks that a step concluding the `KU` of a fresh name the
attacker has as `KD` already be a `coerce` (`nameCoercedPairB`).  On a trace that replays and
draws each fresh name once, of a registry split as the default attacker followed by protocol
rules whose rules but `fr` build their conclusions from what their premises keep
(`NamesFromPremises`, from `GRuleRegistry.argwiseBoundB`), every other step that concludes it is a
construction at a symbol where the carrier is not known to be argument-wise
(`nameCoercedPairB_of_collapse`):

* **`pub`** concludes a public name only (`AttackerRules.pub_concludes_const`).
* **`gen_fresh`** consumes the name's `Fr` (`AttackerRules.genFresh_consumes_fresh`).  The `KD`
  before it has the name, which was drawn by then (`fresh_drawn_conclusion`): a step at or before
  the `KD` consumed the same `Fr`, and only one step does (`KnowledgeInvariant.Consumes.unique`).
* **A construction at an argument-wise symbol** concludes an application of that symbol
  (`GTheory.argwiseAt_sound`).

What is left is a construction at a symbol where normalization may collapse the application to the
name (`nameCollapsePairB`): over Diffie–Hellman, `exp(exp(~n, c), inv(c))` from `exp(~n, c)` and
`inv(c)`; over xor, `(~n ⊕ a) ⊕ a` from `~n ⊕ a` and `a`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Witness
open Tamalean.Engine Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **No construction that may collapse to a fresh name the attacker has as `KD`**, for an ordered
pair of steps: the later step `b` concludes the `KU` of a fresh name the earlier step `a`
concluded the `KD` of by no construction rule at a symbol where `argwise` fails.  Weaker than
deconstruction before construction at fresh names (`nameCoercedPairB`), which asks for a
`coerce`. -/
@[expose] def nameCollapsePairB (argwise : Sig.FunSym → Bool) (a b : StepView Sig) : Bool :=
  a.conclusions.all fun f => match f with
    | .KD (.fresh n) => !b.conclusions.contains (.KU (.fresh n)) ||
        !Sig.funSymbols.any fun g =>
          !argwise g && decide (b.rule.rule = AttackerRules.kuApplyRule Sig g)
    | _ => true

/-- **A step of the witness is the step of its trace at the same position**: its rule, and its
conclusions as a list. -/
theorem view_getElem? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {w : List (StepD Sig)} {i : Nat}
    {a : StepView Sig} (ha : (views registry w)[i]? = some a) :
    ∃ hi : i < (traceOfD registry w).length,
      a.rule = ((traceOfD registry w)[i]'hi).lawfulRule ∧
      ∀ f, f ∈ a.conclusions ↔ f ∈ ((traceOfD registry w)[i]'hi).conclusion := by
  rw [views, List.getElem?_map] at ha
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hi : i < (instances registry w).length := (List.getElem?_eq_some_iff.mp hp).1
  have hget : (instances registry w)[i] = p := (List.getElem?_eq_some_iff.mp hp).2
  refine ⟨by simpa [traceOfD, GRuleRegistry.traceOf] using hi, ?_, fun f => ?_⟩
  · simp [traceOfD, GRuleRegistry.traceOf, GRuleRegistry.stepOf, hget]
  · simp [traceOfD, GRuleRegistry.traceOf, GRuleRegistry.stepOf, hget, GStep.conclusion,
      conclusionsOf]

/-- **The `KU` of a fresh name after its `KD` is a `coerce`, or a construction that may collapse
to the name**, on a trace that replays and draws each fresh name once, of a registry split as the
default attacker followed by protocol rules whose fresh names come from the premises
(`NamesFromPremises`), where only `fr` concludes `Fr` or logs `Fresh`. -/
theorem nameCoercedPairB_of_collapse {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {thys unions : List Sig.FunSym}
    (hs : KnowledgeInvariant.ProtocolSplit registry axioms ps thys unions)
    (hnp : ∀ n, NamesFromPremises registry n) (hfF : registry.frFromFresh)
    {w : List (StepD Sig)} (hrep : (replayD registry w).isSome = true)
    (hfu : freshUniqueB (labelsD registry w) = true)
    (hcol : pairwiseOrderedB (nameCollapsePairB registry.theory.argwiseAt) (views registry w) =
      true) :
    pairwiseOrderedB nameCoercedPairB (views registry w) = true := by
  have htr := traces_of_replayD hrep
  have hfu' : (traceOfD registry w).FreshUnique :=
    freshUnique_of_freshUniqueB (by rwa [labelsOf_traceOfD])
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  have hc := pairwiseOrderedB_getElem? hcol hij ha hb
  obtain ⟨hi, -, hai⟩ := view_getElem? ha
  obtain ⟨hj, hbr, hbj⟩ := view_getElem? hb
  simp only [nameCoercedPairB, List.all_eq_true]
  intro f hf
  split
  · rename_i n
    simp only [nameCollapsePairB, List.all_eq_true] at hc
    have hcn := hc _ hf
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
      List.any_eq_false, Bool.and_eq_true, not_and] at hcn ⊢
    by_cases hku : GFact.KU (.fresh n) ∈ b.conclusions
    · right
      rw [hbr]
      have hku' := (hbj _).mp hku
      obtain ⟨_, hsteps⟩ := htr
      obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hj
      have hth := htrans.theory_eq
      rcases KnowledgeInvariant.ku_producer hs htrans.rule_mem hku' with
        h | h | h | ⟨g, -, h⟩
      · exact h
      · -- `pub` concludes a public name
        exact absurd (AttackerRules.pub_concludes_const hj h hku' htrans.side)
          (by simp [GTerm.IsConst])
      · -- `gen_fresh` consumes the name's `Fr`, drawn at the `KD` or before it
        exfalso
        have hFr := (Multiset.mem_filter.mp (AttackerRules.genFresh_consumes_fresh hj h hku')).1
        obtain ⟨k, hki, hk, hFrk⟩ := fresh_drawn_conclusion (hnp n) ⟨_, hsteps⟩ hi ((hai _).mp hf)
          (by intro h; cases h) (by simp [GFact.terms]) (.refl _)
        have := KnowledgeInvariant.Consumes.unique hfF ⟨_, hsteps⟩ hfu' ⟨hk, hFrk⟩ ⟨hj, hFr⟩
        omega
      · -- a construction concludes an application of its symbol where that is argument-wise
        exfalso
        have hcont : b.conclusions.contains (.KU (.fresh n)) = true := by simpa using hku
        rcases hcn with hcn | hcn
        · rw [hcont] at hcn
          cases hcn
        cases hg : registry.theory.argwiseAt g
        · exact hcn g (Sig.funSymbols_complete g) hg (by rw [hbr]; exact h)
        · rw [GStep.mem_conclusion, h] at hku'
          obtain ⟨C, hC, hev⟩ := hku'
          simp only [AttackerRules.kuApplyRule, List.mem_singleton] at hC
          subst hC
          rw [GFactPattern.evalT, hth, registry.theory.normFact_eq] at hev
          simp only [GFact.eval, GFact.mapTerms, GFact.KU.injEq] at hev
          rw [GTermPattern.eval_func, GTheory.argwiseAt_sound _ hg] at hev
          cases hev
    · left
      simpa using hku
  · rfl

end Tamalean.Metatheory.Witness
