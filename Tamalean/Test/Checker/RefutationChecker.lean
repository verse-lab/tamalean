import Tamalean.Core.Proof.Checker.RefutationCheckerSound

/-!
# The refutation checker: focused computations and tripwires

Computations of the checker's reductions and closers on small inputs, and the tripwires that pin its
definitions (`Tamalean/Core/Proof/Checker/RefutationCheckerSound.lean`).
-/

namespace Tamalean.Test.Checker.RefutationChecker

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
variable {Sig : GProtocolSignature}

/-! A focused computation: the built-in `isend` rule consumes `KU(m)` when it
emits `K(m)`, so non-linear `consumes` adds the corresponding reachable-state
constraint. -/

example :
    let t : Sig.GTerm := .const "m"
    let A : GActionPattern Sig := .K (.concrete t)
    let L : GFactPattern Sig := .KU (.concrete t)
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    checkConsumesReduction registry [.observed A ⟨0⟩] A L 0 =
      some [[.factInState L ⟨0⟩, .observed A ⟨0⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.pub Sig] }
    actionOriginBranches registry ctx A ⟨0⟩ =
      [[.node ⟨0⟩ ⟨AttackerRules.pub Sig, [t]⟩,
        .termCondition (.isConst t), .observed A ⟨0⟩, .observed A ⟨0⟩]] := by
  rfl

/-- A theory that certifies neither carrier-wide law, and is argument-wise nowhere, keeps
an emitter's freshened parameter explicit and relates it to the observed query with a
checked argument equation — as soon as the query mentions a function symbol, which such a
carrier's `argwise` does not admit. -/
example (f : Sig.FunSym) :
    let t : Sig.GTermPattern := .func f [.concrete (.const "m")]
    let x : Sig.GTermPattern := .metaVar ⟨0⟩
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let theory : GTheory Sig :=
      { GTheory.free Sig with
        constructorStructural := false
        constructorStructural_sound := by simp
        argwise := fun _ => false
        argwise_sound := by simp }
    let registry : GRuleRegistry Sig :=
      { rules := [AttackerRules.pub Sig], theory := theory }
    actionOriginBranches registry ctx A ⟨0⟩ =
      [[.node ⟨0⟩ ⟨AttackerRules.pub Sig, [x]⟩,
        .termCondition (.isConst x), .observed (.KU x) ⟨0⟩,
        .eqTerm x t, .observed A ⟨0⟩]] := by
  rfl

/-- **The pattern-local capability.**  The same theory — neither carrier-wide law, and
argument-wise nowhere — gets the **sharp** branch body for a query that mentions no
function symbol: the class `argwiseNormal` at an empty `argwise` is the
metavariable-and-normal-atom patterns, and `pub`'s action `KU x` is in it.  This is the
`Gen(?0, ?1)`/`K(?1)` case over a genuinely normalizing carrier. -/
example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let theory : GTheory Sig :=
      { GTheory.free Sig with
        constructorStructural := false
        constructorStructural_sound := by simp
        argwise := fun _ => false
        argwise_sound := by simp }
    let registry : GRuleRegistry Sig :=
      { rules := [AttackerRules.pub Sig], theory := theory }
    actionOriginBranches registry ctx A ⟨0⟩ =
      [[.node ⟨0⟩ ⟨AttackerRules.pub Sig, [t]⟩,
        .termCondition (.isConst t), .observed A ⟨0⟩, .observed A ⟨0⟩]] := by
  rfl

/-- **The new capability.**  A carrier that is the identity only on *destructor-free*
terms (`constructorStructural`, the first gate disjunct) gets the **sharp** branch body —
the same one the free theory gets — where before it fell back to freshened rule
parameters plus argument equations. -/
example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let theory : GTheory Sig :=
      { GTheory.free Sig with
        argwise := fun _ => false
        argwise_sound := by simp }
    let registry : GRuleRegistry Sig :=
      { rules := [AttackerRules.pub Sig], theory := theory }
    actionOriginBranches registry ctx A ⟨0⟩ =
      [[.node ⟨0⟩ ⟨AttackerRules.pub Sig, [t]⟩,
        .termCondition (.isConst t), .observed A ⟨0⟩, .observed A ⟨0⟩]] := by
  rfl

/-- **Behaviour is preserved.**  The free carrier — whose normalizer is the identity and
which is argument-wise at every symbol — satisfies every gate outright, whatever the
registry and the query, so the shipped models keep exactly the branch bodies they had.
This is what the deleted identity-normalizing carrier flag used to assert. -/
example (registry : GRuleRegistry Sig) (A : GActionPattern Sig) (F : GFactPattern Sig)
    (f : Sig.FunSym) (as : List Sig.GTermPattern)
    (h : registry.theory = GTheory.free Sig) :
    sharpActionGate registry A = true ∧ sharpFactGate registry F = true
      ∧ sharpTermGate registry (.func f as) = true := by
  refine ⟨certActionGate_free registry h A, certFactGate_free registry h F, ?_⟩
  rw [sharpTermGate, Bool.or_eq_true]
  exact Or.inr (by rw [headArgwise, h]; rfl)

/-! Focused producer computations: the step is a node, with its side conditions and its
actions next to it, and its premises exploited at the slots after it: a `KU` premise is logged
before the step, an `Fr` premise gets an `fr` node and an edge.  Through the expansion, ordinary
premises are `factInState`, and fresh premises additionally retain their linear view.  An
attacker's step records no conclusion. -/

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .In t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    producerBranches registry [] ctx F ⟨0⟩ =
      [[.ltIdx ⟨1⟩ ⟨0⟩, .node ⟨1⟩ ⟨AttackerRules.isend Sig, [t]⟩,
        .observed (.K t) ⟨1⟩, .observed (.KU t) ⟨2⟩, .ltIdx ⟨2⟩ ⟨1⟩,
        .factInState F ⟨0⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .In t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    (producerBranches registry [] ctx F ⟨0⟩).map Ctx.expand =
      [[.ltIdx ⟨1⟩ ⟨0⟩, .ruleAt (AttackerRules.isend Sig) ⟨1⟩,
        .factInState (.KU t) ⟨1⟩, .premiseAt (.KU t) ⟨1⟩,
        .observed (.K t) ⟨1⟩, .observed (.KU t) ⟨2⟩, .ltIdx ⟨2⟩ ⟨1⟩,
        .factInState F ⟨0⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .KU t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.pub Sig] }
    producerBranches registry [] ctx F ⟨0⟩ =
      [[.ltIdx ⟨1⟩ ⟨0⟩, .node ⟨1⟩ ⟨AttackerRules.pub Sig, [t]⟩,
        .termCondition (.isConst t), .observed (.KU t) ⟨1⟩,
        .factInState F ⟨0⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .KU t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.genFresh Sig] }
    (producerBranches registry [] ctx F ⟨0⟩).map Ctx.expand =
      [[.ltIdx ⟨1⟩ ⟨0⟩, .ruleAt (AttackerRules.genFresh Sig) ⟨1⟩,
        .factInState (.Fr t) ⟨1⟩, .frPremise t ⟨1⟩, .observed (.KU t) ⟨1⟩,
        .ruleAt (AttackerRules.fr Sig) ⟨2⟩, .termCondition (.isFresh t),
        .observed (.Fresh t) ⟨2⟩, .edge ⟨2⟩ 0 ⟨1⟩ 0, .ltIdx ⟨2⟩ ⟨1⟩,
        .factInState F ⟨0⟩]] := by
  rfl

/-! Focused computation checks for the two logical forms above. -/

example (registry : GRuleRegistry Sig) (A : GActionPattern Sig) :
    let phi : NNFFormula Sig :=
      .exT ⟨0⟩ (.atom true (.action A ⟨0⟩))
    checkReduction registry [] [.formula phi] (.openExistsAction phi) =
      some [[.observed A ⟨1⟩, .formula phi]] := by
  simp [checkReduction, checkOpenExistsAction, ctxSlotCeil,
    Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

example (t : Sig.GTerm) :
    let x : TermMetaId := ⟨0⟩
    let bound : TimeMetaId := ⟨0⟩
    let observed : GActionPattern Sig := .K (.concrete t)
    let negative : GActionPattern Sig := .K (.metaVar x)
    checkCloser
      [.observed observed ⟨1⟩,
       .formula (.allM .msg x
         (.allT bound (.atom false (.action negative bound))))]
      .contra = true := by
  rfl

example :
    checkCloser
      [.ruleAt (AttackerRules.pub Sig) ⟨0⟩,
       .ruleAt (AttackerRules.genFresh Sig) ⟨0⟩]
      .contra = true := by
  rfl

example (f : Sig.FunSym) :
    let fresh : Sig.GTermPattern := .metaVar ⟨0⟩
    let structured : Sig.GTermPattern := .func f []
    checkCloser
      [.termCondition (.isFresh fresh), Constraint.eqTerm structured fresh]
      .contra = true := by
  rfl

example :
    checkCloser
      [.formula (.atom true (.tEq ⟨0⟩ ⟨1⟩)),
       .ruleAt (AttackerRules.pub Sig) ⟨0⟩,
       .ruleAt (AttackerRules.genFresh Sig) ⟨1⟩]
      .contra = true := by
  rfl

/-! **Tripwires.**  At every registry whose theory is `freshSafe` — every registry
built with the default free theory, as here at generic rules — the freshness gate reduces
away by iota, so branch pruning is *definitionally* what it was before the gate existed, on the
branch's expansion, and stored plans cannot move.  The plan checker's closer adds the six registry-aware
disjuncts of `checkCloserT`, the ones on time points and the one on irreducible applications;
the free theory deliberately turns the open-equality one on (`openSubst`).
If any of these stops being `rfl`, stop. -/

example (rs : List (GLawfulProtocolRule Sig)) (refs : List (SourceRefinement { rules := rs }))
    (ctx : Ctx Sig) (r : Reduction Sig) :
    checkReductionPruned ({ rules := rs } : GRuleRegistry Sig) refs ctx r
      = (checkReduction { rules := rs } refs ctx r).map
          (·.filter (fun br => !checkCloser br.expand .contra)) := rfl

example (rs : List (GLawfulProtocolRule Sig)) (ctx : Ctx Sig) :
    checkCloserT ({ rules := rs } : GRuleRegistry Sig) ctx .contra
      = (checkCloser ctx .contra || clashEquation { rules := rs } ctx
          || openContra { rules := rs } ctx || sortedClash { rules := rs } ctx
          || atomDistinctClash { rules := rs } ctx || timeGuardClash { rules := rs } ctx
          || orderClash ctx || cyclicOrder ctx || slotEqClash ctx || adjacentClash ctx
          || occursClash { rules := rs } ctx || irreducibleClash { rules := rs } ctx) := rfl

example : (GTheory.free Sig).openSubst = true := rfl

end Tamalean.Test.Checker.RefutationChecker
