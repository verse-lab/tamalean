import Tamalean.Test.Redundancy.Pairing
import Tamalean.Test.Frontend.GroundEquations

/-!
# The fresh-names criterion end to end

Tamarin rejects every node that concludes `KD(t)` for a message `t` without a fresh name
(`hasForbiddenKD`, `Theory/Constraint/Solver/Contradictions.hs`): the attacker can build such a
message from public names.  Every generated model that passes the package's requirements
declares it among its built-in criteria (`Builtin.criteria`): no step concludes `KD` of a term
without a fresh name.

What is checked here, in a model whose one rule sends `h('c')`:

* the model's criteria: pairing, fresh names, the merges and deconstruction before construction,
  with the patterns `illegalCoerce` and `kdFresh`, and MinimalPSK's and those of a model with a
  ground equation; a Diffie-Hellman model fails the requirements (models with ground equations:
  `GroundCriteria`);
* the elimination on a concrete trace, by `decide`: an attacker who receives `h('c')` and
  coerces it has the reception removed and the `coerce` replaced by `pub 'c'` and `ku_h`; the
  result replays, has the same labels once `KU` actions and silent steps are dropped, and
  concludes no `KD` without a fresh name, where the input concludes one;
* the branches of solving `KU(h('c'))`, by `rfl`: the `coerce` branch places `KD(h('c'))` in a
  state, which `kdFresh` closes over non-redundant traces and nothing closes over every trace;
* terms that are not ground: `kdFresh` closes `KD(h(?0))` in a state when `?0` is public-sorted,
  or when the context's equations give it a value without a fresh name, and not when `?0` is
  unsorted or fresh-sorted;
* `KU(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j & #j < #i`, which Tamarin 1.10.0 verifies (solving the
  `KU` goal by `c_h` alone), proved by `certify` as an explicit statement over non-redundant
  traces; over every trace it is false, with the concrete trace as the counterexample;
* the proofs' axioms.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
  Tamalean.Examples.Minimal

namespace Tamalean.Test.Redundancy.FreshNames

-- A model with `h`, whose one rule sends `h('c')`.
tamarin_theory FreshNamesModel
builtins: hashing
rule Publish: [ ] --> [ Out(h('c')) ]
end

open FreshNamesModel

private abbrev S := protocolSig

/-! ## The model's criteria -/

private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The model passes the requirements of fresh names (the frontend decided them: variable
origination through the premise positions its carrier keeps, `pub` and every construction rule,
and the closure of its rules, with the construction laws of its structural carrier)… -/
example : FreshNames.okB registry = true := registryFreshNames.ok

/-- …so its criteria are pairing, fresh names, the merges and deconstruction before construction,
with the forbidden patterns of the first two. -/
example : criteria.patterns.map (·.name) = ["illegalCoerce", "kdFresh"] := rfl

/-- The traces they keep: those without a coerced pair, without a step that concludes `KD` of a
term without a fresh name, with the merges, and with deconstruction before construction. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ freshNamesCriterion dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt :=
  Builtin.nonRedundant_iff_order

/-- MinimalPSK passes them too. -/
example : (HasRedundancyCriteria.criteria (registry := MinimalPSK.registry)).patterns.map
    (·.name) = ["illegalCoerce", "kdFresh"] := rfl

/-- A Diffie-Hellman model does not: its theory-deconstruction rules (`d_exp`) conclude no
subterm of their `KD` premise.  It has fresh names in deconstruction before construction instead
(`Tamalean/Test/Redundancy/DeductionFresh.lean`), which needs the check of the rules without the
part on the rules that read `KD` (`FreshNames.constructOkB`).  Its forbidden patterns are normal
construction's, normal deduction's four (its rules pass the multiplication restriction: a product
of theirs sits under an exponent), pairing's, that of the rule at the second argument of `mult`,
and `kdFresh`. -/
example : FreshNames.okB Tamalean.Test.Frontend.Builtins.FbDHG.registry = false := by decide +kernel

example : FreshNames.constructOkB Tamalean.Test.Frontend.Builtins.FbDHG.registry = true := by
  decide +kernel

example : (HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbDHG.registry)).patterns.map
    (·.name) = ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh"] := rfl

/-- A model with a ground equation (`verify(sign(m, k), pk(k)) = true`) passes them too: its
normalizer is not structural, but a ground layer over a destructor layer has the construction
laws (`RTheory.withGround_constructionLaws`).  So it has the criteria of the model without its
ground equations (`baseRegistry`). -/
example : FreshNames.okB Tamalean.Test.Frontend.GroundEquations.GrPair.registry = true := by decide +kernel

example : (HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrPair.registry)).patterns.map (·.name) =
      ["illegalCoerce", "kdFresh"] :=
  rfl

example : (HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrPair.baseRegistry)).patterns.map (·.name) =
      ["illegalCoerce", "kdFresh"] :=
  rfl

/-! ## The elimination on a concrete trace -/

private def c : S.GTerm := .const "c"
private def hc : S.GTerm := .func .h [c]

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List S.GTerm) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- The protocol sends `h('c')`; the attacker receives it and coerces it, so it logs `KU(h('c'))`
with no `KU('c')` before. -/
private def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(Publish, vals []),
   (AttackerRules.irecv S, vals [hc]),
   (AttackerRules.coerce S, vals [hc])]

private def dt : GDetailedTrace S := registry.traceOf received

/-- The run is a run of the model. -/
example : (registry.replay received).isSome = true := by decide

/-- **The elimination removes the reception and constructs the coerced `h('c')`** from the public
name `'c'`… -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) = ["Publish", "pub", "ku_h"] := by
  decide

/-- …which still replays… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and the same `KU(h('c'))`, now after a `KU('c')`. -/
example : (criteria.eliminate dt).map (·.label) =
    [0, ((([.KU c] : List (GAction S.toGActionSignature))) : ActionLabel S),
      ((([.KU hc] : List (GAction S.toGActionSignature))) : ActionLabel S)] := by
  decide

/-- The input concludes `KD(h('c'))`, without a fresh name… -/
example : (dt.filter fun st => touchesFreshFreeKD st).map (·.lawfulRule.rule.name) =
    ["irecv", "coerce"] := by
  decide

/-- …the result neither reads nor concludes such a `KD`. -/
example : ((criteria.eliminate dt).filter fun st => touchesFreshFreeKD st) = [] := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ## The branches of solving `KU(h('c'))` -/

private def hcPat : S.GTermPattern := .func .h [c.toPattern]

/-- A logged `KU(h('c'))` at `#0`. -/
private def goalCtx : Ctx S := [Constraint.observed (.KU hcPat) ⟨0⟩]

/-- The case of `pub`: its parameter has a sort and faces an application, so the unification
does not bind it (`unifyTerm`).  The node is of a public name `?0`, with the equation
`?0 = h('c')`. -/
private def pubCase : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.pub S) fun _ => .metaVar ⟨0⟩),
    .termCondition (.isConst (.metaVar ⟨0⟩)), .observed (.KU (.metaVar ⟨0⟩)) ⟨0⟩,
    Constraint.eqTerm (.metaVar ⟨0⟩) hcPat] ++ goalCtx

/-- **Where `KU(h('c'))` came from**: the rules that log a `KU`, each a node at `#0`, with its
side conditions, its action and its premises exploited: a `coerce` of `KD(h('c'))`, `pub` (of a
name that is `h('c')`, which is no constant), or `ku_h` from `KU('c')`, logged before it.
`gen_fresh` is no case: the `fr` node of its premise `Fr(h('c'))` sorts `h('c')` fresh, and the
pruning closes it. -/
example : checkReductionPruned registry [] goalCtx (.solveAction ⟨0⟩ (.KU hcPat)) =
    some [
      [.node ⟨0⟩ (Node.ofSubst (AttackerRules.coerce S) fun _ => hcPat),
        .observed (.KU hcPat) ⟨0⟩] ++ goalCtx,
      pubCase,
      [.node ⟨0⟩ (Node.ofSubst (AttackerRules.kuApply S .h (by decide)) fun _ => c.toPattern),
        .observed (.KU hcPat) ⟨0⟩, .observed (.KU (c.toPattern)) ⟨1⟩, .ltIdx ⟨1⟩ ⟨0⟩] ++
        goalCtx] :=
  rfl

/-- The case of `pub` is not pruned, and the closer of sorts closes it: it reads the public name
and its equation with a hash. -/
example : sortedClash registry pubCase.expand = true ∧
    checkPlan registry [] pubCase (.close .contra) = true := by decide

/-- The `coerce` branch, `KD(h('c'))` in the state before it. -/
private def coerceCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [hcPat]⟩, .observed (.KU hcPat) ⟨0⟩] ++ goalCtx

/-- Over every trace no closer of the search closes it… -/
example : checkPlan registry [] coerceCtx (.close .contra) = false := by decide

/-- …over non-redundant traces `kdFresh` does. -/
example : checkPlanR registry [] criteria.checkerData coerceCtx (.close .contra) = true := by
  decide

example : (criteria.patterns.filter fun p => p.check coerceCtx).map (·.name) = ["kdFresh"] := by
  decide

/-- The plan checker closes it by `kdFresh`, the second pattern of the criteria. -/
example : criteria.patterns.map (·.name) = ["illegalCoerce", "kdFresh"] := rfl

theorem coerceCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt coerceCtx :=
  checkLeafPlan_sound registry [] criteria (fun _ h => nomatch h) hv hn
    (.leaf (.closer (.pattern 1))) coerceCtx [] (by decide) (by simp)

/-! ## Terms that are not ground

Tamarin's test is on open terms, after its substitution: `KD(t)` is forbidden when no instance of
`t` has a fresh name, that is, when `t` has no fresh name and no variable of sort fresh or
message (`neverContainsFreshPriv`).  A public-sorted variable stands for a public constant.  The
pattern reads `t` after the context's definitions, with the context's public-sorted
metavariables. -/

private def hx : S.GTermPattern := .func .h [.metaVar ⟨0⟩]

/-- `KD(h(?0))` in a state: `?0` may stand for a fresh name, so nothing closes it… -/
private def kdOpenCtx : Ctx S := [.factInState (.KD hx) ⟨0⟩]

example : checkPlanR registry [] criteria.checkerData kdOpenCtx (.close .contra) = false := by
  decide

/-- …nor when `?0` is fresh-sorted: then every instance has a fresh name… -/
example : checkPlanR registry [] criteria.checkerData
    (.termCondition (.isFresh (.metaVar ⟨0⟩)) :: kdOpenCtx) (.close .contra) = false := by
  decide

/-- …and `kdFresh` closes it when `?0` is public-sorted: `KD(h($A))`. -/
private def kdPublicCtx : Ctx S := .termCondition (.isConst (.metaVar ⟨0⟩)) :: kdOpenCtx

example : checkPlanR registry [] criteria.checkerData kdPublicCtx (.close .contra) = true := by
  decide

example : (criteria.patterns.filter fun p => p.check kdPublicCtx).map (·.name) = ["kdFresh"] := by
  decide

/-- So it does when the context's equations give `?0` a value without a fresh name, `'c'`, or
rename it to a public-sorted variable, `?1`… -/
private def kdDefCtx : Ctx S := Constraint.eqTerm (.metaVar ⟨0⟩) (c.toPattern) :: kdOpenCtx

example : checkPlanR registry [] criteria.checkerData kdDefCtx (.close .contra) = true := by
  decide

example : checkPlanR registry [] criteria.checkerData
    ([Constraint.eqTerm (.metaVar ⟨0⟩) (.metaVar ⟨1⟩), .termCondition (.isConst (.metaVar ⟨1⟩))]
      ++ kdOpenCtx) (.close .contra) = true := by
  decide

/-- …and not when they give it one with an unsorted variable, `h(?1)`, or with a fresh name. -/
example : checkPlanR registry [] criteria.checkerData
    (Constraint.eqTerm (.metaVar ⟨0⟩) (.func .h [.metaVar ⟨1⟩]) :: kdOpenCtx)
    (.close .contra) = false := by
  decide

example : checkPlanR registry [] criteria.checkerData
    (Constraint.eqTerm (.metaVar ⟨0⟩) (.fresh 0) :: kdOpenCtx)
    (.close .contra) = false := by
  decide

/-- A variable the context defines as a term without a fresh name: `KD(?0)` with `?0 = h('c')`. -/
example : checkPlanR registry [] criteria.checkerData
    [Constraint.eqTerm (.metaVar ⟨0⟩) hcPat, .factInState (.KD (.metaVar ⟨0⟩)) ⟨0⟩]
    (.close .contra) = true := by
  decide

theorem kdPublicCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt kdPublicCtx :=
  checkLeafPlan_sound registry [] criteria (fun _ h => nomatch h) hv hn
    (.leaf (.closer (.pattern 1))) kdPublicCtx [] (by decide) (by simp)

theorem kdDefCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt kdDefCtx :=
  checkLeafPlan_sound registry [] criteria (fun _ h => nomatch h) hv hn
    (.leaf (.closer (.pattern 1))) kdDefCtx [] (by decide) (by simp)

/-! ## A lemma on `KU`, in Tamarin's reading -/

/-- `All #i. KU(h('c')) @ #i ==> Ex #j. KU('c') @ #j & #j < #i`, written as a formula term (the
property DSL asks for a message variable in the `All` prefix, and this lemma has none). -/
private abbrev kuHc : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.KU (.func .h [.const "c"])) ⟨0⟩)
    (.exT ⟨1⟩ (.and (.action (.KU (.const "c")) ⟨1⟩) (.tLt ⟨1⟩ ⟨0⟩))))

/-- **`KU(h('c'))` follows `KU('c')`, over non-redundant traces**: Tamarin's reading of the lemma,
where no message without a fresh name is deconstructed.  `certify` solves `KU(h('c'))` by the rules
that log it: the `coerce` branch is closed by `kdFresh`, `pub` and `gen_fresh` by the checker
(`h('c')` is no constant, and no fresh name), and `ku_h` by the negated consequent: its premise
`KU('c')` is logged before it. -/
theorem ku_h_c : ModuloTheory.HoldsNonRedundant registry kuHc := by
  certify

/-- The search's plan, `solveAction [• | • | •]`: where `KU(h('c'))` came from, each case closed
at once, the `ku_h` one by its premise `KU('c')`, logged before it when its node is added. -/
example : ModuloTheory.HoldsNonRedundant registry kuHc := by
  refute_enter
  guard_plan_exactly "solveAction"
  certify_leaf

/-- **Over every trace the lemma is false**: on the concrete trace, the attacker logs `KU(h('c'))`
at `#2`, and `KU('c')` nowhere. -/
theorem ku_h_c_fails : ¬ ModuloTheory.Holds registry kuHc := by
  rw [ModuloTheory.holds_iff registry kuHc]
  intro h
  have hφ := h dt dt_valid.1 dt_valid.2
  have hku : ∀ k (hk : k < dt.length),
      (GActionPattern.KU (.const "c")).evalT registry.theory
        (TraceFormula.dummyTV S) ∈ dt[k].label → k ≥ 2 := by decide
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx, TimeValuation.set] at hφ
  obtain ⟨j, ⟨hj, hjl⟩, hlt⟩ := hφ 2 ⟨by decide, by decide⟩
  simp at hj hjl hlt
  have := hku j hj hjl
  omega

/-! ## Which proofs go through non-redundant traces -/

open Lean Meta in
/-- The constants the proof of `thm` mentions, through the auxiliary declarations it made. -/
private partial def proofConstants (thm : Name) : MetaM NameSet := do
  let rec go (n : Name) (acc : NameSet) : MetaM NameSet := do
    let some info := (← getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

run_meta do
  let consts ← proofConstants ``ku_h_c
  unless consts.contains ``checkLeafPlan_sound || consts.contains ``checkLeafPlan_sound_graph do
    throwError "the proof of ku_h_c does not mention checkLeafPlan_sound"

-- Lean's axioms only.
run_meta do
  for thm in [``ku_h_c, ``ku_h_c_fails, ``eliminate_dt, ``dt_valid, ``coerceCtx_not_realized,
      ``kdPublicCtx_not_realized, ``kdDefCtx_not_realized, ``Tamalean.Core.kdFresh,
      ``Tamalean.Core.ForbiddenPattern.ofFactResolved,
      ``Tamalean.Core.ForbiddenPattern.constMetas_sound,
      ``Tamalean.Core.GTerm.freshFree_of_isConst,
      ``Tamalean.Core.freshEliminate_valid, ``Tamalean.Core.freshEliminate_criterion,
      ``Tamalean.Core.kuFreeLabels_freshEliminate, ``Tamalean.Core.constructKU_runs,
      ``Tamalean.Core.freshBlock_spec, ``Tamalean.Core.dropped_spec,
      ``Tamalean.Core.pairingCriterion_freshEliminate,
      ``Tamalean.Core.freshNamesCriterion_conclusionOnly,
      ``Tamalean.Core.Builtin.nonRedundant_iff_order, ``Tamalean.Core.Builtin.nonRedundant_sublist,
      ``Tamalean.Core.reachable_constructible,
      ``Tamalean.Core.reachable_wellFormed_of_structural,
      ``Tamalean.Core.trace_wellFormed_of_structural] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms ku_h_c
#print axioms ku_h_c_fails
#print axioms Tamalean.Core.freshEliminate_valid
#print axioms Tamalean.Core.freshEliminate_criterion
#print axioms Tamalean.Core.reachable_wellFormed_of_structural

end Tamalean.Test.Redundancy.FreshNames
