import TamaleanMinimalExample.Merges
import TamaleanMinimalExample.FrontendGround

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

* the model's criteria and evidence, MinimalPSK's, and that a Diffie-Hellman model and a model
  with a ground equation do not pass the requirements;
* the elimination on a concrete trace in which the attacker builds a ciphertext under a leaked
  key, has it echoed, receives it and decrypts it: the reception and the decryption are dropped,
  since the attacker built what they deconstruct; the result replays, has the same labels, and
  meets the criterion, where the input does not;
* the elimination on a concrete trace of a model with an equation whose right-hand side sits two
  levels below its carrier, `dec(enc(g(x), k), k) = x`: the attacker builds `enc(g(~s), 'k')`,
  has it echoed and decrypts the copy he receives; the decryption is *rebased* onto Tamarin's
  rule one level down, `kd_0_0_dec_enc`, from the `KD(g(~s))` he received before;
* the branches of `kdBeforeKu`, by `decide`, a context closed by it over non-redundant traces
  only, and the search's move;
* the proofs' axioms.
-/

open TamaleanCore TamaleanCore.Refutation TamaleanCore.Refutation.Checker
  TamaleanCore.Refutation.Interactive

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

namespace TamaleanMinimalExample.DeconstructionFirst

/-! ## The model's criteria -/

namespace Build

open BuildEcho

private abbrev S := protocolSig
private abbrev Term := S.GTerm
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The model passes the requirements (the frontend decided them: a structural normalizer, the
attacker's rules as the only ones concluding knowledge, and closed walks down every equation). -/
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

/-- A context in which the attacker logs `KU(senc(?0, ?1))` at `#0` by constructing it, while
`KD(senc(?0, ?1))` is in the state at `#1`. -/
private def builtCtx : Ctx S :=
  [.ruleAt (AttackerRules.kuApply S .senc (by decide)) ⟨0⟩, Constraint.observed (.KU cPat) ⟨0⟩,
    .factInState (.KD cPat) ⟨1⟩]

/-- **`kdBeforeKu`'s one branch**: `KD(senc(?0, ?1))` is in the state at `#0` too, and the step
at `#0` is a `coerce`, since `senc` is no transparent head. -/
example : checkReductionR registry [] criteria.checkerData builtCtx (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
    some [[.factInState (.KD cPat) ⟨0⟩, .ruleAt (AttackerRules.coerce S) ⟨0⟩] ++ builtCtx] := by
  decide

/-- The branch names two rules at `#0`, so the checker over non-redundant traces closes it… -/
example : checkPlanR registry [] criteria.checkerData builtCtx
    (.reduce (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) []) = true := by
  decide

/-- …and the checker over every trace rejects the reduction. -/
example : checkReduction registry [] builtCtx (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) = none := by decide

theorem builtCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt builtCtx :=
  checkPlanR_sound registry [] (fun _ h => nomatch h) criteria hv hn
    (.reduce (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) []) builtCtx (by decide)

/-- **The search's ordering move**: with `KU(senc(?0, ?1))` logged at `#0` by no known step and
`KD(senc(?0, ?1))` in the state at `#1`, the search orders the two (and takes it first and alone,
as Tamarin's simplifier adds the ordering). -/
example : (match Search.kdBeforeKuMoves registry criteria.checkerData
    [Constraint.observed (.KU cPat) ⟨0⟩, .factInState (.KD cPat) ⟨1⟩] with
    | [.kdBeforeKu t i j] => t == cPat && i == ⟨1⟩ && j == ⟨0⟩
    | _ => false) = true := by
  decide

/-- Once the step at `#0` is known, there is no move. -/
example : (Search.kdBeforeKuMoves registry criteria.checkerData builtCtx).isEmpty = true := by
  decide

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

/-- A Diffie-Hellman model does not: its normalizer is not structural, and its theory
deconstruction (`d_exp`) concludes no subterm of its `KD` premise. -/
example : DeconstructionFirst.okB Dh.registry = false := by decide +kernel

/-- A model with a ground equation does not on its registry (the normalizer is not structural),
and does on its `baseRegistry`. -/
example : DeconstructionFirst.okB FrontendGround.GrPair.registry = false := by decide +kernel
example : DeconstructionFirst.okB FrontendGround.GrPair.baseRegistry = true := by decide +kernel

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Build.eliminate_dt, ``Build.builtCtx_not_realized,
      ``TamaleanCore.DeconstructionFirst.eliminate_valid,
      ``TamaleanCore.DeconstructionFirst.eliminate_criterion,
      ``TamaleanCore.DeconstructionFirst.kuFreeLabels_eliminate,
      ``TamaleanCore.DeconstructionFirst.eliminate_map_sublist,
      ``TamaleanCore.DeconstructionFirst.mem_eliminate,
      ``TamaleanCore.DeconstructionFirst.args_known,
      ``TamaleanCore.DeconstructionFirst.rebaseWalk_spec,
      ``TamaleanCore.DeconstructionFirst.dropKDAfterKU_valid,
      ``TamaleanCore.DeconstructionFirst.kdBeforeKu_of_deconstructionFirst,
      ``TamaleanCore.GSteps.rewrite_withPrefix,
      ``TamaleanCore.Builtin.kdBeforeKu, ``TamaleanCore.Builtin.evidence_sound,
      ``TamaleanCore.Builtin.nonRedundant_iff_order,
      ``TamaleanCore.Refutation.Checker.checkKdBeforeKuReduction_sound,
      ``TamaleanCore.Refutation.Checker.checkReductionR_sound,
      ``TamaleanCore.Refutation.Checker.checkPlanR_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms Build.builtCtx_not_realized
#print axioms TamaleanCore.DeconstructionFirst.eliminate_valid
#print axioms TamaleanCore.DeconstructionFirst.rebaseWalk_spec
#print axioms TamaleanCore.Refutation.Checker.checkKdBeforeKuReduction_sound

end TamaleanMinimalExample.DeconstructionFirst
