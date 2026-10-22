import Tamalean.Test.Redundancy.Merges
import Tamalean.Test.Frontend.GroundEquations

/-!
# Deconstruction before construction end to end

Tamarin's normal dependency graphs order the attacker's knowledge of one message: a node
concluding `K↓(m)` comes before a node concluding `K↑(m)`, which is a `coerce` or the
construction of a pair (CSF'12, §V-C, N6); its simplifier adds the ordering
(`exploitUniqueMsgOrder`, `Theory/Constraint/Solver/Simplify.hs`).  Every generated model that
passes the package's requirements declares it among its built-in criteria, after the merges:
no step concludes `KD t` after a step concluding `KU t`, and a step concluding `KU t` after a
step concluding `KD t` is a `coerce` unless `t` is a pair.

What is checked here:

* the model's criteria and evidence, MinimalPSK's and a model's with a ground equation, and that
  a Diffie-Hellman model does not pass the requirements;
* the elimination on a concrete trace in which the attacker builds a ciphertext under a leaked
  key, has it echoed, receives it and decrypts it: the reception and the decryption are dropped,
  since the attacker built what they deconstruct; the result replays, has the same labels, and
  meets the criterion, where the input does not;
* the elimination on a concrete trace of a model with an equation whose right-hand side sits two
  levels below its carrier, `dec(enc(g(x), k), k) = x`: the attacker builds `enc(g(~s), 'k')`,
  has it echoed and decrypts the copy he receives; the decryption is *rebased* onto Tamarin's
  rule one level down, `kd_0_0_dec_enc`, from the `KD(g(~s))` he received before;
* the branches of `kdBeforeKu`, by `decide`, a context closed by it over non-redundant traces
  only, and the search's move, at a slot whose step is known too;
* one message under two patterns: a logged `KU(?2)` is ordered after `KD(senc(?0, ?1))` once the
  context has `?2 = senc(?0, ?1)`, by the checker and by the search, and not without the
  equation;
* a `KD` in a state only with its `coerce`, as Tamarin adds it: the checker refuses `KD(?2)` in
  the state at the slot of a logged `KU(?2)`, which no step there would take (as recorded, after
  the definitions, and for a pair too), and accepts `KD(senc(?0, ?1))` there with the `coerce`
  whose premise it is;
* `KU(senc(m, k)) @ #i & Echoed(senc(m, k)) @ #j ==> #i < #j`, which Tamarin 1.10.0 verifies,
  proved by `certify` as an explicit statement over non-redundant traces, and false over every
  trace; what makes it true there is the merges, as in Tamarin's proof, since no lemma's truth
  depends on deconstruction before construction;
* the proofs' axioms.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
  Tamalean.Examples.Minimal

namespace Tamalean.Test.Redundancy.DeconstructionFirst

-- The attacker learns a key, and an echo returns whatever he sends.
tamarin_theory BuildEcho
functions: senc/2, sdec/2
equations: sdec(senc(m, k), k) = m
rule Leak: [ Fr(~k) ] --[ Leak(~k) ]-> [ Out(~k) ]
rule Echo: [ In(x) ] --[ Echoed(x) ]-> [ Out(x) ]
end

-- An equation whose right-hand side sits two levels below its carrier, and an echo.
tamarin_theory DeepEcho
functions: g/1, enc/2, dec/2
equations: dec(enc(g(x), k), k) = x
rule Setup: [ Fr(~s) ] --[ Secret(~s) ]-> [ Out(g(~s)) ]
rule Echo: [ In(x) ] --> [ Out(x) ]
end

/-! ## The model's criteria -/

namespace Build

open BuildEcho

private abbrev S := protocolSig
private abbrev Term := S.GTerm
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The model passes the requirements (the frontend decided them: the attacker's rules as the
only ones concluding knowledge, closed walks down every equation through symbols at which the
carrier is argument-wise, and the law of its structural carrier that no construction concludes
an application of another argument-wise symbol). -/
example : DeconstructionFirst.okB registry = true := registryDeconstructionFirst.ok

/-- So its criteria are pairing, fresh names, the merges, and deconstruction before
construction. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ freshNamesCriterion dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt :=
  Builtin.nonRedundant_iff_order

/-- The checker's evidence enables the ordering. -/
example : ReductionEvidence.kdBeforeKu (R := criteria) = true := by decide

/-! ## The attacker builds a ciphertext and later receives it -/

private def k : Term := .fresh 0
private def a : Term := .fresh 1
private def c : Term := .func .senc [a, k]

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- `Leak` sends `~k`; the attacker receives and coerces it, makes his own `~a`, builds
`senc(~a, ~k)` and sends it; the echo returns it; he receives it and decrypts it. -/
private def built : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [k]),
   (Leak, vals [k]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.fr S, vals [a]),
   (AttackerRules.genFresh S, vals [a]),
   (AttackerRules.kuApply S .senc (by decide), vals [a, k]),
   (AttackerRules.isend S, vals [c]),
   (Echo, vals [c]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.kdApply S sdecAxiom, vals [a, k])]

private def dt : GDetailedTrace S := registry.traceOf built

/-- The run is a run of the model… -/
example : (registry.replay built).isSome = true := by decide

/-- …that meets the merges and fresh names, but not the criterion: it receives `senc(~a, ~k)`
after building it. -/
example : MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt := by decide
example : ¬ DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt := by decide

/-- **The elimination drops the reception and the decryption** of the ciphertext the attacker
built… -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "Leak", "irecv", "coerce", "fr", "gen_fresh", "ku_senc", "isend", "Echo"] := by
  decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and meet the criterion. -/
example : DeconstructionFirst (transparentTerm registry [registryPairingHead])
    (criteria.eliminate dt) := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ## The ordering in the checker -/

private def cPat : S.GTermPattern := .func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- The attacker's construction of `senc(?0, ?1)`, a node. -/
private def builtStep : Constraint S :=
  .node ⟨0⟩ (Node.ofSubst (AttackerRules.kuApply S .senc (by decide)) fun m => .metaVar m)

/-- A context in which the attacker logs `KU(senc(?0, ?1))` at `#0` by constructing it, while
`KD(senc(?0, ?1))` is in the state at `#1`. -/
private def builtCtx : Ctx S :=
  [builtStep, Constraint.observed (.KU cPat) ⟨0⟩, .factInState (.KD cPat) ⟨1⟩]

/-- **`kdBeforeKu`'s one branch**: `KD(senc(?0, ?1))` is in the state at `#0` too, and the step
at `#0` is a `coerce`, since `senc` is no transparent head. -/
example : checkReductionR registry [] criteria.checkerData builtCtx (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
    some [[.factInState (.KD cPat) ⟨0⟩, .node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩] ++
      builtCtx] := by
  decide

/-- The branch names two rules at `#0`, so the search over non-redundant traces closes it… -/
example : checkPlanR registry [] criteria.checkerData builtCtx
    (.reduce (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) []) = true := by
  decide

/-- …and the checker over every trace rejects the reduction. -/
example : checkReduction registry [] builtCtx (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) = none := by decide

theorem builtCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt builtCtx := by
  obtain ⟨htr, hfu⟩ := hv
  intro hreal; revert hreal
  -- the one case names two rules at `#0`, and is closed in Lean's context at once
  rstep (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩)

/-- **The search's ordering move**: with `KU(senc(?0, ?1))` logged at `#0` by no known step and
`KD(senc(?0, ?1))` in the state at `#1`, the search orders the two (and takes it first and alone,
as Tamarin's simplifier adds the ordering). -/
example : (match Search.kdBeforeKuMoves registry criteria.checkerData
    [Constraint.observed (.KU cPat) ⟨0⟩, .factInState (.KD cPat) ⟨1⟩] with
    | [.kdBeforeKu t i j] => t == cPat && i == ⟨1⟩ && j == ⟨0⟩
    | _ => false) = true := by
  decide

/-- **It orders them at a slot whose step is known too**, as Tamarin orders every `KD`
conclusion before every `KU` action of one message: in `builtCtx` the step at `#0` is a
construction, and the move closes the branch (above). -/
example : (match Search.kdBeforeKuMoves registry criteria.checkerData builtCtx with
    | [.kdBeforeKu t i j] => t == cPat && i == ⟨1⟩ && j == ⟨0⟩
    | _ => false) = true := by
  decide

/-- Once the context has what the move adds, the `coerce` at `#0` and `KD(senc(?0, ?1))` in the
state there, there is no move. -/
example : (Search.kdBeforeKuMoves registry criteria.checkerData
    [.node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩,
      Constraint.observed (.KU cPat) ⟨0⟩, .factInState (.KD cPat) ⟨1⟩]).isEmpty = true := by
  decide

/-! ## One message under two patterns

The checker keeps the equations of a context, so a context can log `KU(?2)` while it has
`KD(senc(?0, ?1))` in a state, with `?2 = senc(?0, ?1)` among its equations.  The ordering
compares the two after the context's definitions, as the merges do. -/

private def w : S.GTermPattern := .metaVar ⟨2⟩

/-- `KU(?2)` logged at `#0` and `KD(senc(?0, ?1))` in the state at `#1`: two terms… -/
private def orderTwoCtx : Ctx S :=
  [Constraint.observed (.KU w) ⟨0⟩, .factInState (.KD cPat) ⟨1⟩]

/-- …and one, once the context has `?2 = senc(?0, ?1)`. -/
private def orderDefCtx : Ctx S := Constraint.eqTerm w cPat :: orderTwoCtx

/-- **The ordering applies**, under the term both resolve to: `KD(senc(?0, ?1))` is in the state
at `#0`, and the step there is a `coerce`. -/
example : checkReductionR registry [] criteria.checkerData orderDefCtx
    (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
      some [[.factInState (.KD cPat) ⟨0⟩, .node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩] ++
        orderDefCtx] := by
  decide

/-- Without the equation the two are of two terms, and the reduction is rejected. -/
example : checkReductionR registry [] criteria.checkerData orderTwoCtx
    (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) = none := by
  decide

/-- A recorded conclusion `KD(?2)` at `#1` is read the same way, and gives the order. -/
private def orderConclCtx : Ctx S :=
  [Constraint.eqTerm w cPat, Constraint.observed (.KU cPat) ⟨0⟩, .conclusionAt (.KD w) ⟨1⟩]

example : checkReductionR registry [] criteria.checkerData orderConclCtx
    (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
      some [[Constraint.ltIdx ⟨1⟩ ⟨0⟩, .node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩] ++
        orderConclCtx] := by
  decide

/-- **The search's move**, with the term the logged `KU(?2)` resolves to… -/
example : (match Search.kdBeforeKuMoves registry criteria.checkerData orderDefCtx with
    | [.kdBeforeKu t i j] => t == cPat && i == ⟨1⟩ && j == ⟨0⟩
    | _ => false) = true := by
  decide

/-- …and none without the equation. -/
example : (Search.kdBeforeKuMoves registry criteria.checkerData orderTwoCtx).isEmpty = true := by
  decide

/-- With a construction at `#0` on top, the ordering closes the branch: no non-redundant trace
constructs a message it has by deconstruction. -/
theorem orderDefCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt
      (builtStep :: orderDefCtx) := by
  obtain ⟨htr, hfu⟩ := hv
  intro hreal; revert hreal
  rstep (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩)

/-! ## A `KD` in a state only with its `coerce`

Tamarin solves a `KU` by `coerce` by adding the node `[KD(t)] --[KU(t)]-> [KU(t)]`, whose premise
`KD(t)` becomes a goal: it has no fact in a state that no step takes.  Nor has the checker: it
adds `KD(t)` in the state at the slot of the logged `KU(t)` only with the `coerce` there, whose
premise it is, for a term of one (an application of a head that is not transparent).  The step
that logs the `KU` of a message variable, or of a pair, need not be a `coerce`, so there the
checker adds no `KD` in the state. -/

/-- `KU(?2)` logged at `#0`, and `KD(?2)` in the state at `#1`. -/
private def varCtx : Ctx S := [Constraint.observed (.KU w) ⟨0⟩, .factInState (.KD w) ⟨1⟩]

/-- **The checker refuses the `KD` without its `coerce`**: `KD(?2)` in the state at `#0`, which no
step there would take. -/
example : checkReductionR registry [] criteria.checkerData varCtx (.kdBeforeKu w ⟨1⟩ ⟨0⟩) =
    none := by
  decide

/-- Nor does it add it under a pattern that is `?2` after the context's definitions… -/
example : checkReductionR registry [] criteria.checkerData
    [Constraint.eqTerm w (.metaVar ⟨3⟩), Constraint.observed (.KU w) ⟨0⟩,
      .factInState (.KD (.metaVar ⟨3⟩)) ⟨1⟩]
    (.kdBeforeKu (.metaVar ⟨3⟩) ⟨1⟩ ⟨0⟩) = none := by
  decide

/-- …or for a pair, a transparent application. -/
private def pairPat : S.GTermPattern := .func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

example : checkReductionR registry [] criteria.checkerData
    [Constraint.observed (.KU pairPat) ⟨0⟩, .factInState (.KD pairPat) ⟨1⟩]
    (.kdBeforeKu pairPat ⟨1⟩ ⟨0⟩) = none := by
  decide

/-- **It accepts the `KD` with its `coerce`**: for `senc(?0, ?1)`, `KD` in the state at `#0` and
the `coerce` there, whose premise it is. -/
example : checkReductionR registry [] criteria.checkerData
    [Constraint.observed (.KU cPat) ⟨0⟩, .factInState (.KD cPat) ⟨1⟩]
    (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
      some [[.factInState (.KD cPat) ⟨0⟩, .node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩,
        Constraint.observed (.KU cPat) ⟨0⟩, .factInState (.KD cPat) ⟨1⟩]] := by
  decide

/-- A `KD(?2)` that a step concludes still gives the order of the two steps, and nothing more. -/
example : checkReductionR registry [] criteria.checkerData
    [Constraint.observed (.KU w) ⟨0⟩, .conclusionAt (.KD w) ⟨1⟩] (.kdBeforeKu w ⟨1⟩ ⟨0⟩) =
    some [[Constraint.ltIdx ⟨1⟩ ⟨0⟩, Constraint.observed (.KU w) ⟨0⟩,
      .conclusionAt (.KD w) ⟨1⟩]] := by
  decide

/-- The search proposes no ordering for the `KD(?2)` in a state. -/
example : (Search.kdBeforeKuMoves registry criteria.checkerData varCtx).isEmpty = true := by
  decide

/-! ## A lemma on `KU`, in Tamarin's reading

No guarded lemma tells the traces the package keeps from the traces the earlier criteria keep:
its elimination keeps the label of every step it keeps, `KU` actions included, in order
(`mem_eliminate`, `eliminate_map_sublist`), and the steps it drops log nothing, so a guarded
formula has the same truth value on a trace and on its elimination (Tamarin's Lemma 19, on
removing empty steps; not stated here for formulas with `KU`).  What the package gives is the
checker's ordering, which the context above uses.  The lemma below is one this model's criteria
make true and every trace does not, through the merges: the attacker's one `KU` of a ciphertext
comes before the echo of it, as Tamarin proves it in its simplifier, where the `KU` of `isend`'s
premise is merged with the lemma's (N5↑). -/

/-- `KU(senc(m, k)) @ #i & Echoed(senc(m, k)) @ #j ==> #i < #j`: the attacker's one `KU` of an
echoed ciphertext comes before the echo. -/
private abbrev kuBeforeEcho : TraceFormula S :=
  tamarinFormula All m k #i #j. KU(senc(m, k)) @ #i & Echoed(senc(m, k)) @ #j ==> #i < #j

/-- **Over non-redundant traces the `KU` of an echoed ciphertext comes before the echo**, as
Tamarin 1.10.0 verifies (`simplify`, then "by contradiction /* from formulas */"). -/
theorem ku_before_echo : ModuloTheory.HoldsNonRedundant registry kuBeforeEcho := by
  certify

/-- The search's plan, `solveAction [kuUnique]`: the echo's step consumed `In`, which `isend`
produced from the attacker's `KU`, logged before `isend` (the step's premises are exploited when
its node is added), and that `KU` is the lemma's, so the lemma's comes before the echo.
Tamarin's simplifier makes the same steps (the constraint rules DG2_2 for `In`, DG2_{2,u} for
the `KU` premise, and N5↑). -/
example : ModuloTheory.HoldsNonRedundant registry kuBeforeEcho := by
  refute_enter
  guard_plan_exactly "solveAction" "kuUnique"
  certify_leaf

/-- The attacker builds `senc(~a, ~k)`, has it echoed, receives it and coerces it: a second
`KU(senc(~a, ~k))`, after the echo. -/
private def again : List (GLawfulProtocolRule S × S.TermValuation) :=
  built.take 10 ++ [(AttackerRules.coerce S, vals [c])]

private def dtAgain : GDetailedTrace S := registry.traceOf again

private theorem dtAgain_valid : registry.ValidTrace dtAgain :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- **Over every trace the lemma is false**: the second `KU(senc(~a, ~k))`, at `#10`, comes after
the echo, at `#8`. -/
theorem ku_before_echo_fails : ¬ ModuloTheory.Holds registry kuBeforeEcho := by
  rw [ModuloTheory.holds_iff registry kuBeforeEcho]
  intro h
  have hφ := h dtAgain dtAgain_valid.1 dtAgain_valid.2
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx, TimeValuation.set] at hφ
  have := hφ a trivial k trivial 10 8 ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  simp at this

end Build

/-! ## A rebase onto the rule one level down -/

namespace Deep

open DeepEcho

private abbrev S := protocolSig
private abbrev Term := S.GTerm
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The model passes the requirements: the walk down `dec`'s equation reaches Tamarin's rule
below the root, `kd_0_0_dec_enc`. -/
example : DeconstructionFirst.okB registry = true := registryDeconstructionFirst.ok

private def s : Term := .fresh 0
private def kk : Term := .const "k"
private def gs : Term := .func .g [s]
private def e : Term := .func .enc [gs, kk]

private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- `kd_0_0_dec_enc`, the rule below the root of `dec`'s equation. -/
private def kdDecEnc : GLawfulProtocolRule S :=
  ⟨AttackerRules.kdRule S decAxiom.rule.rhs
      { name := "kd_0_0_dec_enc", carrier := .func .g [.metaVar ⟨0⟩],
        keys := [.metaVar ⟨1⟩, .metaVar ⟨1⟩] },
    .attacker, by decide⟩

/-- `Setup` sends `g(~s)`; the attacker receives and coerces it, builds `enc(g(~s), 'k')` and
sends it; the echo returns it; he receives it and decrypts it with `kd_dec`, then coerces and
sends `~s`. -/
private def deep : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [s]),
   (Setup, vals [s]),
   (AttackerRules.irecv S, vals [gs]),
   (AttackerRules.coerce S, vals [gs]),
   (AttackerRules.pub S, vals [kk]),
   (AttackerRules.kuApply S .enc (by decide), vals [gs, kk]),
   (AttackerRules.isend S, vals [e]),
   (Echo, vals [e]),
   (AttackerRules.irecv S, vals [e]),
   (AttackerRules.kdApply S decAxiom, vals [s, kk]),
   (AttackerRules.coerce S, vals [s]),
   (AttackerRules.isend S, vals [s])]

private def dt : GDetailedTrace S := registry.traceOf deep

example : (registry.replay deep).isSome = true := by decide

/-- **The decryption of the copy is rebased onto `kd_0_0_dec_enc`**, from the `KD(g(~s))` the
attacker received before he built the ciphertext; the reception of the copy is dropped. -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "Setup", "irecv", "coerce", "pub", "ku_enc", "isend", "Echo", "kd_0_0_dec_enc",
      "coerce", "isend"] := by
  decide

example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

example : DeconstructionFirst (transparentTerm registry [registryPairingHead])
    (criteria.eliminate dt) := by decide

end Deep

/-! ## Which models get the package -/

/-- MinimalPSK does. -/
example : DeconstructionFirst.okB MinimalPSK.registry = true := by decide +kernel

/-- A Diffie-Hellman model does not: its theory deconstruction (`d_exp`) concludes no subterm of
its `KD` premise.  With normal deduction it has the criterion with another elimination
(`Test/Redundancy/DeductionOrder.lean`). -/
example : DeconstructionFirst.okB Tamalean.Test.Frontend.Builtins.FbDHG.registry = false := by decide +kernel

/-- A model with a ground equation does, on its registry as on its `baseRegistry`: the ground
layer brings no argument-wise head to the root (`RTheory.withGround_keepsArgwiseRoots`), and its
walks descend through argument-wise symbols only. -/
example : DeconstructionFirst.okB Tamalean.Test.Frontend.GroundEquations.GrPair.registry = true := by decide +kernel
example : DeconstructionFirst.okB Tamalean.Test.Frontend.GroundEquations.GrPair.baseRegistry = true := by decide +kernel

/-! ## Axioms -/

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
  let consts ← proofConstants ``Build.ku_before_echo
  -- the model has no default sources, so the frontend registers its source table
  unless consts.contains ``checkLeafPlan_sound_table do
    throwError "the proof of ku_before_echo does not mention checkLeafPlan_sound_table"

-- Lean's axioms only.
run_meta do
  for thm in [``Build.ku_before_echo, ``Build.ku_before_echo_fails, ``Build.eliminate_dt,
      ``Build.builtCtx_not_realized, ``Build.orderDefCtx_not_realized,
      ``Tamalean.Core.Refutation.Checker.holdsKDAfter_sound,
      ``Tamalean.Core.Refutation.Checker.kdBeforeKu_key,
      ``Tamalean.Core.Refutation.Checker.kdBeforeKu_concluded,
      ``Tamalean.Core.Refutation.Checker.kdBeforeKu_inState,
      ``Tamalean.Core.DeconstructionFirst.eliminate_valid,
      ``Tamalean.Core.DeconstructionFirst.eliminate_criterion,
      ``Tamalean.Core.DeconstructionFirst.kuFreeLabels_eliminate,
      ``Tamalean.Core.DeconstructionFirst.eliminate_map_sublist,
      ``Tamalean.Core.DeconstructionFirst.mem_eliminate,
      ``Tamalean.Core.DeconstructionFirst.args_known,
      ``Tamalean.Core.DeconstructionFirst.rebaseWalk_spec,
      ``Tamalean.Core.DeconstructionFirst.dropKDAfterKU_valid,
      ``Tamalean.Core.DeconstructionFirst.kdBeforeKu_of_deconstructionFirst,
      ``Tamalean.Core.GSteps.rewrite_withPrefix,
      ``Tamalean.Core.Builtin.kdBeforeKu, ``Tamalean.Core.Builtin.evidence_sound,
      ``Tamalean.Core.Builtin.nonRedundant_iff_order,
      ``Tamalean.Core.Refutation.Checker.checkKdBeforeKuReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_step] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms Build.ku_before_echo
#print axioms Tamalean.Core.DeconstructionFirst.eliminate_valid
#print axioms Tamalean.Core.DeconstructionFirst.rebaseWalk_spec
#print axioms Tamalean.Core.Refutation.Checker.checkKdBeforeKuReduction_sound

end Tamalean.Test.Redundancy.DeconstructionFirst
