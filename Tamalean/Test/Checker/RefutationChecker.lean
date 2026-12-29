module

public import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Proof.Sources.TraceFacts
import Tamalean.Metatheory

/-!
# The refutation checker: focused computations and tripwires

Computations of the checker's reductions and closers on small inputs, and the tripwires that pin its
definitions (`Tamalean/Metatheory/Proof/Checker/RefutationCheckerSound.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.RefutationChecker

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

example :
    let t : Sig.GTermPattern := .const "m"
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.pub Sig] }
    letI : RegistryCarrier registry := .free registry
    caseCtxs (actionOriginBranches registry (Supply.ofCtx ctx) ctx A ⟨0⟩) =
      [[.node ⟨0⟩ ⟨AttackerRules.pub Sig, [t]⟩,
        .termCondition (.isConst t), .observed A ⟨0⟩, .observed A ⟨0⟩]] := by
  rfl

/-- **Binding needs nothing of the theory.**  A theory that certifies neither carrier-wide law,
and is argument-wise nowhere, still binds an emitter's parameter to the pattern of the query it
faces: the node's instance has the query's term, and no equation is recorded.  (`pub`'s parameter
has a sort, and the term is an application; with a sort it keeps its equation only where the
closer for names needs it, below.)  The case writes its constraints in normal form
(`Constraint.toNormal`), which this carrier does not make the identity. -/
example (f : Sig.FunSym) :
    let t : Sig.GTermPattern := .func f [.const "m"]
    let A : GActionPattern Sig := .K t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let theory : GTheory Sig :=
      { GTheory.free Sig with
        constructorStructural := false
        constructorStructural_sound := by simp
        argwise := fun _ => false
        argwise_sound := by simp }
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    letI : RegistryCarrier registry := ⟨theory⟩
    caseCtxs (actionOriginBranches registry (Supply.ofCtx ctx) ctx A ⟨0⟩) =
      [([.node ⟨0⟩ ⟨AttackerRules.isend Sig, [t]⟩, .observed A ⟨0⟩,
          .observed (.KU t) ⟨1⟩, .ltIdx ⟨1⟩ ⟨0⟩] : Ctx Sig).map (Constraint.toNormal theory)
        ++ [.observed A ⟨0⟩]] := by
  rfl

/-- **A parameter with a sort that faces an application keeps its equation**, for every carrier:
`pub`'s parameter is public, and the query's term is an application, so the parameter is renamed
and the equation of the two is recorded, where the closers that compare a name with a term read
it. -/
example (f : Sig.FunSym) :
    let t : Sig.GTermPattern := .func f [.const "m"]
    let x : Sig.GTermPattern := .metaVar ⟨0⟩
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.pub Sig] }
    letI : RegistryCarrier registry := .free registry
    caseCtxs (actionOriginBranches registry (Supply.ofCtx ctx) ctx A ⟨0⟩) =
      [[.node ⟨0⟩ ⟨AttackerRules.pub Sig, [x]⟩,
        .termCondition (.isConst x), .observed (.KU x) ⟨0⟩,
        .eqTerm x t, .observed A ⟨0⟩]] := by
  rfl

/-- **A parameter with a sort that faces a name is bound to it**, under a theory with neither
carrier-wide law that is argument-wise nowhere too. -/
example :
    let t : Sig.GTermPattern := .const "m"
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let theory : GTheory Sig :=
      { GTheory.free Sig with
        constructorStructural := false
        constructorStructural_sound := by simp
        argwise := fun _ => false
        argwise_sound := by simp }
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.pub Sig] }
    letI : RegistryCarrier registry := ⟨theory⟩
    caseCtxs (actionOriginBranches registry (Supply.ofCtx ctx) ctx A ⟨0⟩) =
      [[.node ⟨0⟩ ⟨AttackerRules.pub Sig, [t]⟩,
        .termCondition (.isConst t), .observed A ⟨0⟩, .observed A ⟨0⟩]] := by
  rfl

/-- **The free carrier decomposes everywhere.**  Its normalizer is the identity and it is
argument-wise at every symbol: the reductions that add a node decompose the equation of the
node's pattern with its goal at every symbol (`GTheory.splitsAt`), and `decomposeTermEq` applies
to every application (`sharpTermGate`).  So the models without an equational builtin keep the
branch bodies they had. -/
example (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (f : Sig.FunSym) (as : List Sig.GTermPattern)
    (h : registry.theory = GTheory.free Sig) :
    registry.theory.splitsAt f = true ∧ sharpTermGate registry (.func f as) = true := by
  refine ⟨by rw [h]; rfl, ?_⟩
  rw [sharpTermGate, Bool.or_eq_true, Bool.or_eq_true]
  exact Or.inl (Or.inr (by rw [headArgwise, h]; rfl))

/-! Focused computations of a step's node, the origin of an action at a slot without one
(`actionOriginBranches`, as `solveAction` takes it): the step is a node at the action's slot, with
its side conditions and its actions next to it, and its premises exploited at the slots after it:
a `KU` premise is logged before the step, an `Fr` premise gets an `fr` node and an edge.  The
expansion has nothing of an attacker's step: its premises are its node's, and it records no
conclusion. -/

example :
    let t : Sig.GTermPattern := .const "m"
    let A : GActionPattern Sig := .K t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    letI : RegistryCarrier registry := .free registry
    caseCtxs (actionOriginBranches registry (Supply.ofCtx ctx) ctx A ⟨0⟩) =
      [[.node ⟨0⟩ ⟨AttackerRules.isend Sig, [t]⟩, .observed (.K t) ⟨0⟩,
        .observed (.KU t) ⟨1⟩, .ltIdx ⟨1⟩ ⟨0⟩, .observed A ⟨0⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .const "m"
    let A : GActionPattern Sig := .K t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.isend Sig] }
    letI : RegistryCarrier registry := .free registry
    (caseCtxs (actionOriginBranches registry (Supply.ofCtx ctx) ctx A ⟨0⟩)).map Ctx.expand =
      [[.observed (.K t) ⟨0⟩, .observed (.KU t) ⟨1⟩, .ltIdx ⟨1⟩ ⟨0⟩,
        .observed A ⟨0⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .const "m"
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let registry : GRuleRegistry Sig := { rules := [AttackerRules.genFresh Sig] }
    letI : RegistryCarrier registry := .free registry
    (caseCtxs (actionOriginBranches registry (Supply.ofCtx ctx) ctx A ⟨0⟩)).map Ctx.expand =
      [[.observed (.KU t) ⟨0⟩,
        .termCondition (.isFresh t),
        .observed (.Fresh t) ⟨1⟩, .edge ⟨1⟩ 0 ⟨0⟩ 0, .ltIdx ⟨1⟩ ⟨0⟩,
        .observed A ⟨0⟩]] := by
  rfl

/-! Focused computation checks for the two logical forms above. -/

example (registry : GRuleRegistry Sig) [RegistryCarrier registry] (A : GActionPattern Sig) :
    let phi : NNFFormula Sig :=
      .exT ⟨0⟩ (.atom true (.action A ⟨0⟩))
    checkReduction registry [.formula phi] (.openExistsAction phi) =
      some [[(Constraint.observed A ⟨1⟩).toNormal registry.theory,
        (Constraint.solved phi).toNormal registry.theory, .formula phi]] := by
  simp [checkReduction, checkReductionFrom, checkOpenExistsAction, Supply.ofCtx, Supply.case,
    caseCtxs, ctxSlotCeil,
    Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

example (t : Sig.GTerm) :
    let x : TermMetaId := ⟨0⟩
    let bound : TimeMetaId := ⟨0⟩
    let observed : GActionPattern Sig := .K (t.toPattern)
    let negative : GActionPattern Sig := .K (.metaVar x)
    checkCloserF true
      [.observed observed ⟨1⟩,
       .formula (.allM .msg x
         (.allT bound (.atom false (.action negative bound))))]
      .contra = true := by
  rfl

example :
    checkCloserF true
      (Ctx.sourceView [.node ⟨0⟩ ⟨AttackerRules.pub Sig, [.metaVar ⟨0⟩]⟩,
        .node ⟨0⟩ ⟨AttackerRules.genFresh Sig, [.metaVar ⟨1⟩]⟩])
      .contra = true := by
  rfl

example (f : Sig.FunSym) :
    let fresh : Sig.GTermPattern := .metaVar ⟨0⟩
    let structured : Sig.GTermPattern := .func f []
    checkCloserF true
      [.termCondition (.isFresh fresh), Constraint.eqTerm structured fresh]
      .contra = true := by
  rfl

example :
    checkCloserF true
      (Ctx.sourceView [.formula (.atom true (.tEq ⟨0⟩ ⟨1⟩)),
        .node ⟨0⟩ ⟨AttackerRules.pub Sig, [.metaVar ⟨0⟩]⟩,
        .node ⟨1⟩ ⟨AttackerRules.genFresh Sig, [.metaVar ⟨1⟩]⟩])
      .contra = true := by
  rfl

/-! **Tripwires.**  At every registry whose theory is `freshSafe` — every registry
built with the default free theory, as here at generic rules — the freshness gate reduces
away by iota, so branch pruning is *definitionally* what it was before the gate existed, on the
branch's expansion and nodes, and stored plans cannot move.  The plan checker's closer adds the six registry-aware
disjuncts of `checkCloserT`, the ones on time points and the one on irreducible applications.
If any of these stops being `rfl`, stop. -/

/-- The registry of the rules `rs`, over the free normalizer. -/
private def ofRules (rs : List (GLawfulProtocolRule Sig)) : GRuleRegistry Sig := { rules := rs }

private instance (rs : List (GLawfulProtocolRule Sig)) : RegistryCarrier (ofRules rs) := .free _

example (rs : List (GLawfulProtocolRule Sig))
    (ctx : Ctx Sig) (r : Reduction Sig) :
    checkReductionPruned (ofRules rs) ctx r
      = (checkReduction (ofRules rs) ctx r).map
          (·.filter (fun br => !checkCloserF true br.sourceView .contra)) := rfl

example (rs : List (GLawfulProtocolRule Sig)) (ctx : Ctx Sig) :
    let ex := ctx.expand
    checkCloserT (ofRules rs) ctx .contra
      = (checkCloserF true ctx.sourceView .contra || clashEquation (ofRules rs) ex
          || openContra (ofRules rs) ex || sortedClash (ofRules rs) ex
          || atomDistinctClash (ofRules rs) ex || timeGuardClash (ofRules rs) ex
          || orderClash ex || cyclicOrder ex || slotEqClash ex || adjacentClash ex
          || occursClash (ofRules rs) ex || irreducibleClash (ofRules rs) ex) := rfl

end Tamalean.Test.Checker.RefutationChecker
