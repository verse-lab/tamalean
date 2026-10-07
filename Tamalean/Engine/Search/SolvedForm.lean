import Tamalean.Engine.Search.SearchGoals
import Tamalean.Engine.Search.WitnessDiagnosis
import Tamalean.Engine.Proof.Derivations.Derivation

/-!
# Attack extraction: a trace from an open leaf

A search that fails ends in leaves it could not close.  A leaf is a set of constraints, and a
trace that realizes it and violates the lemma is an attack.  `SolvedForm.build` builds a
candidate: a witness (`Witness.StepD`), which the witness check (`Witness.check`) then decides.
`build` is untrusted and total.  Nothing is proved about it here: a trace it returns is an attack
only once the check has passed, and `certify` has the kernel run the check before it reports one.

**What a leaf lacks, and the certificate.**  A context records the rule of a step (`ruleAt`) and
the constraints the step's instance gives, not the instance: the patterns of the rule's
parameters.  And it does not say which source case solved an attacker fact.  Both are recovered
from the leaf's path (`OpenLeaf.path`), which is replayed with annotated copies of the branch
builders of the two reductions that introduce a step and of the one that takes a source case
(`producerBranchesA`, `actionOriginBranchesA`, `refinedSourceBranchesA`).  Each copy is pinned to
the checker's builder by a theorem (`annotatedBranches_ctx`).  A path step counts its case among
the branches left after pruning, so the replay prunes too.

**The construction** (`build`):

1. *The valuation.*  The context's definitions first (`ctxDefs`, `resolveN`), with the
   equations that make the instances of one step agree (`instanceEquations`).  A variable they
   leave open goes to a new fresh name when it is fresh-sorted or unsorted, and to a new public
   name when it is public-sorted.  The names are distinct and occur nowhere in the context or in
   the rules.  A message variable nothing constrains is thus a name of the attacker's own, as in
   Tamarin, which he generates with `fr` and `gen_fresh` when he needs it.
2. *The skeleton.*  One step per class of slots that has a rule (the classes are those of the
   context's slot equations), from its instance and the valuation.
3. *The layout.*  A linear extension of the context's orderings, in which a step, or an
   attacker fact, waits for the steps that supply what it needs: a premise, or the output its
   derivation starts from.
4. *The assembly.*  Every attacker fact of the leaf, in layout order, by the derivation its
   source case records (`DerivationShape.run`), through one knowledge state (`Knowledge`).  So
   each message is derived once, and deconstruction comes before construction.  A fact no case
   solved gets the generic step: `pub` for a public name, `fr` and `gen_fresh` for a name of the
   attacker's own, the construction rule for an application whose arguments are derived.  A
   missing `Fr` or `In` premise gets an inserted `fr` or `isend`.

A step is added only if it fires in the state built so far, so a failure names the first
constraint of the leaf the trace cannot meet: a premise no step supplies, an attacker fact no
case explains, a case that records no derivation, a fresh name two steps consume.

**The criteria on a witness.**  `Witness.nonRedundantB` decides the built-in redundancy criteria
on a witness: pairing, fresh names, the merges, and deconstruction before construction, each
when the criteria's data (`CriteriaData`) says the criteria include it.  Its soundness is
`Builtin.nonRedundant_of_nonRedundantB` (`SolvedFormSound.lean`).  A statement over every trace
needs none of it; a statement over non-redundant traces does.  It decides no criterion that
belongs to an equational builtin, normal construction or union elements (it does not read the
data's union symbols), so `certify` proves no statement by a trace over the non-redundant traces
of a model with such a criterion, and calls no trace an attack on one stated over those of a
model over multiset union.

**What `certify` asks** is at the end: the search's plan, or an attack built from one of its
open leaves, or the report of its failure (`certifyData`).
-/

namespace Tamalean.Core.Witness

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The redundancy criteria, decided on a witness -/

/-- What the criteria read of a step: its rule, its conclusions and its label. -/
structure StepView (Sig : GProtocolSignature) where
  rule : GLawfulProtocolRule Sig
  conclusions : List (GFact Sig)
  label : List (GAction Sig)

/-- The steps of a witness, as the criteria read them. -/
def views (registry : GRuleRegistry Sig) (w : List (StepD Sig)) : List (StepView Sig) :=
  (instances registry w).map fun p =>
    ⟨p.1, conclusionsOf registry.theory p.1 p.2,
      p.1.rule.actions.map (·.evalT registry.theory p.2)⟩

/-- `t` is an application of one of the heads, with its arity. -/
def transparentB (heads : List (Sig.FunSym × Nat)) : Sig.GTerm → Bool
  | .func f args => heads.contains (f, args.length)
  | _ => false

/-- **Pairing**: the step is no `coerce` of a transparent application. -/
def noTransparentCoerceB (heads : List (Sig.FunSym × Nat)) (v : StepView Sig) : Bool :=
  !decide (v.rule = AttackerRules.coerce Sig) || v.conclusions.all fun f => match f with
    | .KU t => !transparentB heads t
    | _ => true

/-- **Fresh names**: the step concludes no `KD` of a term without a fresh name. -/
def kdHasFreshNameB (v : StepView Sig) : Bool :=
  v.conclusions.all fun f => match f with
    | .KD t => !t.freshFree
    | _ => true

/-- The fact is a `KU`. -/
def isKUFact : GFact Sig → Bool
  | .KU _ => true
  | _ => false

/-- The fact is a `KD`. -/
def isKDFact : GFact Sig → Bool
  | .KD _ => true
  | _ => false

/-- The step derives the fact `f`, one of its conclusions: it concludes nothing else and logs
only `KU`. -/
def derivesB (v : StepView Sig) (f : GFact Sig) : Bool :=
  v.conclusions.all (fun g => decide (g = f)) && v.label.all (·.isKU)

/-- **The merges**: the step `b`, after `a`, derives no fact `P` selects that `a` concluded. -/
def mergedPairB (P : GFact Sig → Bool) (a b : StepView Sig) : Bool :=
  b.conclusions.all fun f => !(P f && derivesB b f) || !a.conclusions.contains f

/-- **Deconstruction before construction**: the step `b`, after `a`, concludes no `KD t` when `a`
concluded `KU t`, and concludes `KU t` after `a`'s `KD t` only as a `coerce`, or for a transparent
`t`. -/
def deconstructionFirstPairB (heads : List (Sig.FunSym × Nat)) (a b : StepView Sig) : Bool :=
  a.conclusions.all fun f => match f with
    | .KU t => !b.conclusions.contains (.KD t)
    | .KD t => !b.conclusions.contains (.KU t) || decide (b.rule = AttackerRules.coerce Sig) ||
        transparentB heads t
    | _ => true

/-- Every element is related to every later one. -/
def pairwiseOrderedB {α : Type} (rel : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (rel a) && pairwiseOrderedB rel as

/-- **The built-in redundancy criteria, decided on a witness**: no `coerce` of an application of
a head of `D.transparent`; and, each when `D` says the criteria include it, no `KD` of a term
without a fresh name (`D.freshNames`), no `KU` and no `KD` fact derived twice (`D.kuUnique`,
`D.kdUnique`), and deconstruction before construction (`D.kdBeforeKu`). -/
def nonRedundantB (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Bool :=
  let vs := views registry w
  vs.all (noTransparentCoerceB D.transparent) &&
    (!D.freshNames || vs.all kdHasFreshNameB) &&
    (!D.kuUnique || pairwiseOrderedB (mergedPairB isKUFact) vs) &&
    (!D.kdUnique || pairwiseOrderedB (mergedPairB isKDFact) vs) &&
    (!D.kdBeforeKu || pairwiseOrderedB (deconstructionFirstPairB D.transparent) vs)

/-- The first pair of steps, with their positions, that `rel` does not relate. -/
def firstUnordered {α : Type} (rel : α → α → Bool) (l : List α) : Option (Nat × Nat) :=
  l.zipIdx.findSome? fun (a, i) =>
    ((l.zipIdx.drop (i + 1)).find? fun (b, _) => !rel a b).map fun (_, j) => (i, j)

/-- **Why a witness is redundant**: the first criterion of `nonRedundantB` it fails, with the
steps; `none` when it passes.  Untrusted: it words messages. -/
def redundancy? (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Option String :=
  let vs := views registry w
  let name := fun (i : Nat) => match vs[i]? with
    | some v => s!"step {i} ({v.rule.name})"
    | none => s!"step {i}"
  let concl := fun (i : Nat) => match vs[i]? with
    | some v => String.intercalate ", " (v.conclusions.map toString)
    | none => ""
  match vs.findIdx? (!noTransparentCoerceB D.transparent ·) with
  | some i => some s!"{name i} coerces a transparent application: {concl i}"
  | none =>
  match if D.freshNames then vs.findIdx? (!kdHasFreshNameB ·) else none with
  | some i => some s!"{name i} concludes {concl i}, a term without a fresh name"
  | none =>
  match if D.kuUnique then firstUnordered (mergedPairB isKUFact) vs else none with
  | some (i, j) => some s!"{name j} derives {concl j}, which {name i} concluded"
  | none =>
  match if D.kdUnique then firstUnordered (mergedPairB isKDFact) vs else none with
  | some (i, j) => some s!"{name j} derives {concl j}, which {name i} concluded"
  | none =>
  match if D.kdBeforeKu then firstUnordered (deconstructionFirstPairB D.transparent) vs
    else none with
  | some (i, j) => some s!"{name j} concludes {concl j} after {name i} concluded {concl i}: \
      deconstruction comes before construction"
  | none => none

end Tamalean.Core.Witness

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness Tamalean.Core.Derivation

variable {Sig : GProtocolSignature}

/-! ## The certificate -/

/-- **A step's rule instance**: the rule of the step at `slot`, and the patterns its parameters
`⟨0⟩, ⟨1⟩, …` stand for in the context. -/
structure Node (Sig : GProtocolSignature) where
  slot : TimeMetaId
  rule : GLawfulProtocolRule Sig
  params : List Sig.GTermPattern

/-- **An explanation**: the fact `fact` in the state at `slot` was solved by the source case
`case`, whose `i`-th ingredient fact is in the state at the slot `first + i`. -/
structure Explanation (Sig : GProtocolSignature) where
  fact : GFactPattern Sig
  slot : TimeMetaId
  case : FactSourceCase Sig
  first : Nat

/-- What a branch of a reduction adds to the certificate. -/
inductive Annotation (Sig : GProtocolSignature) where
  | node (n : Node Sig)
  | explained (e : Explanation Sig)

/-- **The certificate of a leaf**: the instances of its steps, and the explanations of the
attacker facts a source case solved. -/
structure Certificate (Sig : GProtocolSignature) where
  nodes : List (Node Sig) := []
  explanations : List (Explanation Sig) := []

/-- The patterns of a rule's parameters `⟨0⟩, ⟨1⟩, …` under `subst`. -/
def paramPatterns (lr : GLawfulProtocolRule Sig) (subst : TermMetaId → Sig.GTermPattern) :
    List Sig.GTermPattern :=
  (List.range (metaCeil (lr.rule.params ++ lr.rule.metas))).map fun k => subst ⟨k⟩

/-- `producerBranches`, each branch with the instance of its rule. -/
def producerBranchesA (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) (slot : TimeMetaId) : List (Annotation Sig × Ctx Sig) :=
  let off := max (metaCeil F.metas) (ctxTermCeil ctx)
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  (registry.resolveSources refs F).rules.flatMap fun lr =>
    lr.rule.conclusions.filterMap fun fp =>
      if registry.theory.clashFact fp F then none
      else
        let σ? := if sharpFactGate registry F then matchFactPat fp F [] else none
        some (.node ⟨p, lr, paramPatterns lr ((σ?.getD []).toSubstOffset off)⟩,
          Constraint.ltIdx p slot ::
          (match σ? with
            | some σ => matchedRuleBody lr σ off p
            | none => producerConditionalBody lr fp F off p)
          ++ ctx)

/-- `actionOriginBranches`, each branch with the instance of its rule. -/
def actionOriginBranchesA (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (slot : TimeMetaId) : List (Annotation Sig × Ctx Sig) :=
  let off := max (metaCeil A.metas) (ctxTermCeil ctx)
  registry.rules.flatMap fun lr =>
    lr.rule.actions.filterMap fun ap =>
      if registry.theory.clashAction ap A then none
      else
        let σ? := if sharpActionGate registry A then matchActionPat ap A [] else none
        some (.node ⟨slot, lr, paramPatterns lr ((σ?.getD []).toSubstOffset off)⟩,
          (match σ? with
            | some σ => matchedRuleBody lr σ off slot
            | none => actionConditionalBody lr ap A off slot)
          ++ ctx)

/-- `refinedSourceBranches`, each branch with its case, as the explanation of the query `F`. -/
def refinedSourceBranchesA (ctx : Ctx Sig) (F : GFactPattern Sig) (querySlot : TimeMetaId)
    (cases : List (FactSourceCase Sig)) : List (Annotation Sig × Ctx Sig) :=
  cases.map fun c => (.explained ⟨F, querySlot, c, ctxSlotCeil ctx⟩, c.materialize querySlot ctx)

/-- **The branches of a reduction that introduces a step or takes a source case, annotated**:
`checkReduction`'s branches for `producer`, `producerAt`, `actionOrigin` and `actionOriginAt`,
each with what it adds to the certificate; `none` for every other reduction, which adds nothing
to it. -/
def annotatedBranches (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) : Reduction Sig → Option (List (Annotation Sig × Ctx Sig))
  | .producer F =>
      match consumedSlot? F ctx with
      | some slot =>
        match (registry.resolveSources refs F).refined with
        | some refined =>
            match refined.alternatives ctx with
            | some cases => some (refinedSourceBranchesA ctx F slot cases)
            | none => some (producerBranchesA registry refs ctx F slot)
        | none => some (producerBranchesA registry refs ctx F slot)
      | none => none
  | .producerAt F slot =>
      if ctx.contains (Constraint.factInState F slot) then
        match (registry.resolveSources refs F).refined with
        | some refined =>
            match refined.alternatives ctx with
            | some cases => some (refinedSourceBranchesA ctx F slot cases)
            | none => some (producerBranchesA registry refs ctx F slot)
        | none => some (producerBranchesA registry refs ctx F slot)
      else none
  | .actionOrigin A =>
      match (ctx.filterMap fun c => match c with
              | .formula (.atom true (.action A' slot)) =>
                  if A' = A then some slot else none
              | _ => none).head? with
      | none => none
      | some slot => some (actionOriginBranchesA registry ctx A slot)
  | .actionOriginAt A slot =>
      if ctx.contains (Constraint.observed A slot) then
        some (actionOriginBranchesA registry ctx A slot)
      else none
  | _ => none

theorem producerBranchesA_ctx (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    (producerBranchesA registry refs ctx F slot).map (·.2) =
      producerBranches registry refs ctx F slot := by
  simp only [producerBranchesA, producerBranches, List.map_flatMap, List.map_filterMap]
  congr 1
  funext lr
  congr 1
  funext fp
  split <;> rfl

theorem actionOriginBranchesA_ctx (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (slot : TimeMetaId) :
    (actionOriginBranchesA registry ctx A slot).map (·.2) =
      actionOriginBranches registry ctx A slot := by
  simp only [actionOriginBranchesA, actionOriginBranches, List.map_flatMap, List.map_filterMap]
  congr 1
  funext lr
  congr 1
  funext ap
  split <;> rfl

theorem refinedSourceBranchesA_ctx (ctx : Ctx Sig) (F : GFactPattern Sig)
    (querySlot : TimeMetaId) (cases : List (FactSourceCase Sig)) :
    (refinedSourceBranchesA ctx F querySlot cases).map (·.2) =
      refinedSourceBranches ctx querySlot cases := by
  simp [refinedSourceBranchesA, refinedSourceBranches]

/-- **The annotated branches are the checker's**: without the annotations, they are the branches
`checkReduction` computes.  This pins the copies above to `producerBranches`,
`actionOriginBranches` and `refinedSourceBranches`: a change to one of them that the copy does
not follow fails here. -/
theorem annotatedBranches_ctx (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (r : Reduction Sig)
    (brs : List (Annotation Sig × Ctx Sig))
    (h : annotatedBranches registry refs ctx r = some brs) :
    checkReduction registry refs ctx r = some (brs.map (·.2)) := by
  cases r <;> simp only [annotatedBranches, reduceCtorEq] at h
  case producer F =>
    simp only [checkReduction, checkProducerReduction]
    cases hs : consumedSlot? F ctx with
    | none => simp only [hs, reduceCtorEq] at h
    | some slot =>
      simp only [hs] at h ⊢
      cases hr : (registry.resolveSources refs F).refined with
      | none =>
          simp only [hr] at h ⊢
          cases h
          simp only [producerBranchesA_ctx]
      | some refined =>
          simp only [hr] at h ⊢
          cases ha : refined.alternatives ctx with
          | none =>
              simp only [ha] at h ⊢
              cases h
              simp only [producerBranchesA_ctx]
          | some cases =>
              simp only [ha] at h ⊢
              cases h
              simp only [refinedSourceBranchesA_ctx]
  case producerAt F slot =>
    simp only [checkReduction, checkProducerAtReduction]
    split at h
    · next hc =>
        simp only [hc, ↓reduceIte]
        cases hr : (registry.resolveSources refs F).refined with
        | none =>
            simp only [hr] at h ⊢
            cases h
            simp only [producerBranchesA_ctx]
        | some refined =>
            simp only [hr] at h ⊢
            cases ha : refined.alternatives ctx with
            | none =>
                simp only [ha] at h ⊢
                cases h
                simp only [producerBranchesA_ctx]
            | some cases =>
                simp only [ha] at h ⊢
                cases h
                simp only [refinedSourceBranchesA_ctx]
    · cases h
  case actionOrigin A =>
    simp only [checkReduction, checkActionOriginReduction]
    split at h
    · cases h
    · next slot hslot =>
        cases h
        split
        · next hnone => exact absurd (hslot.symm.trans hnone) (by simp)
        · next slot' hsome =>
            have hs : slot = slot' := Option.some.inj (hslot.symm.trans hsome)
            subst hs
            simp only [actionOriginBranchesA_ctx]
  case actionOriginAt A slot =>
    simp only [checkReduction, checkActionOriginAtReduction]
    split at h
    · next hc =>
        cases h
        simp only [hc, ↓reduceIte, actionOriginBranchesA_ctx]
    · cases h

/-- What the step `st` of a path adds to the certificate, `child` being the context its case
leads to: the annotation of the `st.case`-th of the branches that pruning leaves
(`checkReductionPruned`). -/
def annotationOf (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (st : PathStep Sig) (child : Ctx Sig) : Except String (Option (Annotation Sig)) :=
  match annotatedBranches registry refs st.ctx st.move with
  | none => .ok none
  | some brs =>
      let kept := brs.filter fun br =>
        !checkCloserF registry.theory.freshSafe br.2 .contra registry.theory.constructorStructural
      match kept[st.case]? with
      | some (a, c) =>
          if c.length == child.length then .ok (some a)
          else .error "the leaf's path does not replay: a step's case is not the context that \
            follows it"
      | none => .error "the leaf's path does not replay: a step has no such case"

/-- The certificate of the path `path` to the leaf `leaf`. -/
def certificateOf (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (leaf : Ctx Sig) : List (PathStep Sig) → Except String (Certificate Sig)
  | [] => .ok {}
  | st :: rest =>
      let child := match rest with
        | next :: _ => next.ctx
        | [] => leaf
      match certificateOf registry refs leaf rest, annotationOf registry refs st child with
      | .ok cert, .ok (some (.node n)) => .ok { cert with nodes := n :: cert.nodes }
      | .ok cert, .ok (some (.explained e)) =>
          .ok { cert with explanations := e :: cert.explanations }
      | .ok cert, .ok none => .ok cert
      | .error e, _ | _, .error e => .error e

/-- **The certificate of an open leaf**, recovered from its path. -/
def certificate (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (leaf : OpenLeaf Sig) : Except String (Certificate Sig) :=
  certificateOf registry refs leaf.ctx leaf.path

/-! ## The valuation -/

/-- The public names of a term. -/
def termConsts {TSig : GTermSignature} : GTerm TSig → List String
  | .fresh _ => []
  | .const c => [c]
  | .func _ args => args.attach.flatMap fun ⟨a, _⟩ => termConsts a

/-- The public names of a pattern's concrete parts. -/
def patConsts {TSig : GTermSignature} : GTermPattern TSig → List String
  | .metaVar _ => []
  | .concrete t => termConsts t
  | .func _ args => args.attach.flatMap fun ⟨a, _⟩ => patConsts a

/-- The term patterns of a fact pattern. -/
def factArgs : GFactPattern Sig → List Sig.GTermPattern
  | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  | .ProtoFact _ args => args

/-- The term patterns of an action pattern. -/
def actionArgs : GActionPattern Sig → List Sig.GTermPattern
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

/-- The term patterns of a formula. -/
def formulaArgs : NNFFormula Sig → List Sig.GTermPattern
  | .tt | .ff => []
  | .atom _ (.action A _) => actionArgs A
  | .atom _ (.mEq a b) => [a, b]
  | .atom _ _ => []
  | .and a b | .or a b => formulaArgs a ++ formulaArgs b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => formulaArgs a

/-- The term patterns of a constraint. -/
def constraintArgs : Constraint Sig → List Sig.GTermPattern
  | .formula φ => formulaArgs φ
  | .frPremise n _ => [n]
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => factArgs F
  | .termCondition (.isFresh t) | .termCondition (.isConst t) => [t]
  | .ruleAt _ _ => []

/-- The term patterns of a rule. -/
def ruleArgs (lr : GLawfulProtocolRule Sig) : List Sig.GTermPattern :=
  lr.rule.premises.flatMap factArgs ++ lr.rule.actions.flatMap actionArgs
    ++ lr.rule.conclusions.flatMap factArgs

/-- Candidate public names: `A`, …, `Z`, then `A1`, `A2`, …. -/
def publicNames (n : Nat) : List String :=
  ((List.range 26).map fun k => (Char.ofNat (65 + k)).toString)
    ++ (List.range n).map fun k => s!"A{k + 1}"

/-- **The valuation of a leaf**: a metavariable goes to what the context's definitions resolve
it to, and a variable they leave open to a name of its own: a public name if the context sorts
it public, a fresh name otherwise.  The fresh name of `?m` is `~(b + m)`, with `b` above every
fresh name of the context and the rules; the public names are among `publicNames`, in the order
of the variables, without those of the context and the rules. -/
def valuation (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Sig.TermValuation :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let pats := ctx.flatMap constraintArgs ++ registry.rules.flatMap ruleArgs
  let base := pats.foldl (fun b p => max b p.freshCeil) 0
  let used := pats.flatMap patConsts
  let pub := (ctx.filterMap fun c => match c with
    | .termCondition (.isConst p) => match resolveN defs n p with
        | .metaVar m => some m.val
        | _ => none
    | _ => none).eraseDups.mergeSort
  let names := (publicNames pub.length).filter (!used.contains ·)
  let θ : Sig.TermValuation := fun m =>
    match pub.idxOf? m.val with
    | some i => .const (names.getD i s!"P{m.val}")
    | none => .fresh (base + m.val)
  fun m => (resolveN defs n (.metaVar m)).eval θ

/-! ## The slots: classes and order

The classes are the checker's (`slotClasses`, `classRep`, in `SlotClasses.lean`), whose cycle
closer reads the same orderings between them (`classOrderings`). -/

/-- The slots a constraint places something at.  The bound slots of a formula are none. -/
def constraintSlots : Constraint Sig → List Nat
  | .formula (.atom _ (.action _ s)) => [s.val]
  | .formula (.atom true (.tLt s t)) | .formula (.atom true (.tEq s t)) => [s.val, t.val]
  | .formula _ => []
  | .frPremise _ s | .factInState _ s | .premiseAt _ s | .ruleAt _ s | .conclusionAt _ s =>
      [s.val]
  | .termCondition _ => []

/-- **The equations that make the instances of one step agree.**  Two nodes of the certificate
with one rule, at slots the leaf identifies, are one step of a trace.  The construction takes
them for one instance of the rule, parameter by parameter: where the patterns of a parameter
differ, it equates them.

The search equates what two such instances record itself, fact by fact (`Reduction.conclusionEq`,
`Reduction.instanceEq`), where the rule has a single pattern that a recorded fact can be an
instance of: a context records that a fact is a premise, an action or a conclusion of a step,
not which one.  A parameter that occurs only in facts with several candidate patterns, such as
one of three `Fr` premises and one of two outputs, gets no equation there.  The later instance
leaves it open, the valuation would give it a name of its own, and the step would have two
instances.  The certificate has what the context lacks, each instance with its parameters in
order, so the construction can equate by position.

The equations go to the valuation with the leaf's, which reads them as definitions where it can
(`ctxDefs`).  Like everything here they are a guess, which the witness check decides: two
instances that are one step under a symmetry of the rule's facts are equated wrongly, and the
leaf then gives no trace. -/
def instanceEquations (ctx : Ctx Sig) (cert : Certificate Sig) : Ctx Sig :=
  let cls := slotClasses ctx
  cert.nodes.zipIdx.flatMap fun (n, i) =>
    match (cert.nodes.take i).find? fun m =>
        classRep cls m.slot.val == classRep cls n.slot.val && decide (m.rule = n.rule) with
    | some first =>
        (first.params.zip n.params).filterMap fun (p, q) =>
          if p = q then none else some (Constraint.eqTerm p q)
    | none => []

/-- **A class of slots, instantiated**: its steps, the facts the context places in the state
there, and the actions it observes there. -/
structure Group (Sig : GProtocolSignature) where
  rep : Nat
  nodes : List (Nat × GLawfulProtocolRule Sig × StepD Sig) := []
  facts : List (Nat × GFact Sig) := []
  actions : List (Nat × GAction Sig) := []

/-- The instance of a `ruleAt` the certificate has no instance for (the `coerce` an ordering
move records): its parameters, matched against the actions observed at its slot. -/
def nodeByActions (ctx : Ctx Sig) (lr : GLawfulProtocolRule Sig) (slot : TimeMetaId) :
    Option (Node Sig) :=
  let obs := (observedList ctx).filter (·.2 == slot)
  let σ? := lr.rule.actions.foldl (fun (σ? : Option (Bindings Sig)) ap =>
    σ?.bind fun σ => obs.findSome? fun A => matchActionPat ap A.1 σ) (some [])
  σ?.bind fun σ =>
    if lr.rule.params.all (fun m => (σ.lookup m).isSome) then
      some ⟨slot, lr, paramPatterns lr σ.toSubst⟩
    else none

/-- The first of `xs` that `f` fails on, or the list of its results. -/
def mapExcept {α β : Type} (f : α → Except String β) : List α → Except String (List β)
  | [] => .ok []
  | a :: as =>
      match f a, mapExcept f as with
      | .ok b, .ok bs => .ok (b :: bs)
      | .error e, _ | _, .error e => .error e

/-- **The classes of a leaf, instantiated** by `tv`, in the order of their least slots.  A step
is its rule's index in the registry with its parameters' values; the steps of a class that are
one rule instance are one step. -/
def groups (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cert : Certificate Sig)
    (tv : Sig.TermValuation) : Except String (List (Group Sig)) :=
  let T := registry.theory
  let cls := slotClasses ctx
  let reps := ((ctx.flatMap constraintSlots).map (classRep cls)).eraseDups.mergeSort
  let ruled := ctx.filterMap fun c => match c with
    | .ruleAt lr s => some (lr, s)
    | _ => none
  let nodes := mapExcept (fun ((lr, s) : GLawfulProtocolRule Sig × TimeMetaId) =>
    match (cert.nodes.find? fun n => n.slot == s && decide (n.rule = lr)).orElse
        (fun _ => nodeByActions ctx lr s) with
    | none => .error s!"the step at #{s.val} ({lr.name}) has no recorded instance"
    | some n =>
        match registry.rules.findIdx? (decide <| · = lr) with
        | none => .error s!"the rule {lr.name} of the step at #{s.val} is not in the registry"
        | some i => .ok (s.val, lr, (⟨i, n.params.map (·.eval tv)⟩ : StepD Sig))) ruled
  nodes.map fun nodes =>
    reps.map fun r =>
      let mine := nodes.filter (classRep cls ·.1 == r)
      -- the steps of a class that are one rule instance are one step
      let distinct := mine.foldl (fun acc x =>
        if acc.any (fun y => decide (y.2.1 = x.2.1) && decide (y.2.2.vals = x.2.2.vals)) then acc
        else acc ++ [x]) []
      { rep := r
        nodes := distinct
        facts := ctx.reverse.filterMap fun c => match c with
          | .factInState F s => if classRep cls s.val == r then some (s.val, F.evalT T tv) else none
          | _ => none
        actions := ctx.reverse.filterMap fun c => match c with
          | .formula (.atom true (.action A s)) =>
              if classRep cls s.val == r then some (s.val, A.evalT T tv) else none
          | _ => none }

/-- The orderings of a context, between classes, each once. -/
def classEdges (ctx : Ctx Sig) : List (Nat × Nat) :=
  (classOrderings ctx).eraseDups

/-- Depth-first, the class `r` after the classes ordered before it. -/
def visit (edges : List (Nat × Nat)) : Nat → Nat → List Nat → List Nat
  | 0, _, order => order
  | fuel + 1, r, order =>
      if order.contains r then order
      else
        let before := ((edges.filter (·.2 == r)).map (·.1)).mergeSort
        let order := before.foldl (fun order p => visit edges fuel p order) order
        if order.contains r then order else order ++ [r]

/-- **The layout's order of preference**: the classes depth-first from those nothing comes
after, least slot first, each after the classes the context orders before it.  A linear extension
of the orderings when they have no cycle. -/
def layoutOrder (reps : List Nat) (edges : List (Nat × Nat)) : List Nat :=
  let sinks := reps.filter fun r => !edges.any (·.1 == r)
  (sinks ++ reps).foldl (fun order r => visit edges (reps.length + 1) r order) []

/-! ## The assembly -/

/-- An explanation at the leaf's instance. -/
structure Explained (Sig : GProtocolSignature) where
  fact : GFact Sig
  slot : Nat
  source : String
  shape : Option DerivationShape
  ingredients : List (GFact Sig)

/-- What the assembly reads. -/
structure Env (Sig : GProtocolSignature) where
  registry : GRuleRegistry Sig
  D : CriteriaData Sig
  explained : List (Explained Sig)
  /-- The fresh names a step of the leaf takes from a `Fr` premise: the attacker generates none
  of them himself. -/
  taken : List Sig.GTerm

/-- The trace under construction: its steps, in reverse, the state after them, what the attacker
knows there, and the fresh names generated so far. -/
structure Built (Sig : GProtocolSignature) where
  steps : List (StepD Sig) := []
  state : StateD Sig := ⟨[], []⟩
  known : Knowledge Sig := {}
  generated : List Sig.GTerm := []

/-- The assembly's monad: the trace under construction, or the first constraint it cannot
meet. -/
abbrev BuildM (Sig : GProtocolSignature) := StateT (Built Sig) (Except String)

/-- The state holds the fact. -/
def Built.holds (s : Built Sig) (f : GFact Sig) : Bool :=
  s.state.persistent.contains f || s.state.linear.contains f

/-- **Add a step**, if it fires in the state built so far; `at_` says what it is for. -/
def emit (env : Env Sig) (at_ : String) (st : StepD Sig) : BuildM Sig Unit := do
  let s ← get
  match env.registry.rules[st.rule]? with
  | none => throw s!"{at_}: the registry has no rule {st.rule}"
  | some r =>
      let T := env.registry.theory
      match fireD T s.state r st.valuation with
      | none => throw s!"{at_}: {r.name} cannot fire: {whyNot T s.state r st.valuation}"
      | some state =>
          let known := (conclusionsOf T r st.valuation).foldl (fun K f => match f with
            | .KU t => K.addKU t
            | .KD t => K.addKD t
            | _ => K) s.known
          let generated := (r.rule.actions.map (·.evalT T st.valuation)).filterMap fun a =>
            match a with
            | .Fresh t => some t
            | _ => none
          set { s with steps := st :: s.steps, state, known, generated := generated ++ s.generated }

/-- Add the step of the attacker's rule `r` with the parameter values `vals`. -/
def emitRule (env : Env Sig) (at_ : String) (r : GLawfulProtocolRule Sig)
    (vals : List Sig.GTerm) : BuildM Sig Unit :=
  match env.registry.rules.findIdx? (decide <| · = r) with
  | some i => emit env at_ ⟨i, vals⟩
  | none => throw s!"{at_}: the registry has no rule {r.name}"

/-- Add the steps of a piece of a derivation. -/
def emitPiece (env : Env Sig) (at_ : String) (none_ : String) :
    Option (Piece Sig) → BuildM Sig Unit
  | some (steps, _) => steps.forM (emit env at_)
  | none => throw s!"{at_}: {none_}"

/-- **Derive a fact the attacker or the network supplies**, unless the trace has it, with at
most `fuel` nested derivations.

* `KU t`: nothing if it is known; from public names if `t` has no fresh name;
  the lift if `KD t` is known; else by its explanation, its ingredients first; else the generic
  step: `fr` and `gen_fresh` for a fresh name no step of the leaf takes, the construction rule
  for an application, its arguments first.
* `KD t`: nothing if it is known, or if `t` has no fresh name and the criteria forbid its `KD`;
  else by its explanation.
* `In t`: `KU t`, then `isend`.  `Fr t`: `fr`, once.
* Any other fact is a step's to conclude: the layout waits for it. -/
def ensure (env : Env Sig) : Nat → String → GFact Sig → BuildM Sig Unit
  | 0, at_, f => throw s!"{at_}: the derivation of {f} is nested too deep"
  | fuel + 1, at_, .KU t => do
      let s ← get
      if s.known.ku.contains t then return
      if t.freshFree then
        emitPiece env at_ s!"the registry lacks `pub` or a construction rule for {t}"
          (publicKU env.registry t s.known)
      else if s.known.kd.contains t then
        emitPiece env at_ s!"the registry lacks a rule to lift KD({t})"
          (liftKU env.registry env.D.transparent t s.known)
      else
        match env.explained.find? (·.fact == .KU t) with
        | some e =>
            match e.shape with
            | none => throw s!"{at_}: unverifiable: KU({t}) at #{e.slot} was solved by the \
                source case \"{e.source}\", which records no derivation"
            | some shape =>
                e.ingredients.forM (ensure env fuel at_)
                emitPiece env at_ s!"the source case \"{e.source}\" gives no derivation of \
                  KU({t}) at this instance"
                  (shape.run env.registry env.D (← get).known (.KU t) e.ingredients)
        | none =>
            match t with
            | .func f args =>
                args.forM fun a => ensure env fuel at_ (.KU a)
                let K := (← get).known
                emitPiece env at_ s!"KU({t}) is not explained, and the registry has no \
                  construction rule for it"
                  ((kuD? env.registry f args).map fun st => ([st], K))
            | _ =>
                if env.taken.contains t || s.generated.contains t then
                  throw s!"{at_}: KU({t}) is not explained: no source case of the leaf derives it"
                else
                  emitRule env at_ (AttackerRules.fr Sig) [t]
                  emitRule env at_ (AttackerRules.genFresh Sig) [t]
  | fuel + 1, at_, .KD t => do
      let s ← get
      if s.known.kd.contains t then return
      if env.D.freshNames && t.freshFree then return
      match env.explained.find? (·.fact == .KD t) with
      | some e =>
          match e.shape with
          | none => throw s!"{at_}: unverifiable: KD({t}) at #{e.slot} was solved by the source \
              case \"{e.source}\", which records no derivation"
          | some shape =>
              e.ingredients.forM (ensure env fuel at_)
              emitPiece env at_ s!"the source case \"{e.source}\" gives no derivation of \
                KD({t}) at this instance"
                (shape.run env.registry env.D (← get).known (.KD t) e.ingredients)
      | none => throw s!"{at_}: KD({t}) is not explained: no source case of the leaf derives it"
  | fuel + 1, at_, .In t => do
      unless (← get).holds (.In t) do
        ensure env fuel at_ (.KU t)
        emitRule env at_ (AttackerRules.isend Sig) [t]
  | _ + 1, at_, .Fr t => do
      let s ← get
      unless s.holds (.Fr t) do
        if s.generated.contains t then
          throw s!"{at_}: the fresh name {t} is consumed a second time: two steps of the leaf \
            take Fr({t}), and the leaf does not identify them (a pending collision of fresh \
            values)"
        emitRule env at_ (AttackerRules.fr Sig) [t]
  | _ + 1, _, _ => pure ()

/-- The nesting bound of the derivations: no leaf of the corpus comes near it. -/
def ensureFuel : Nat := 64

/-- The fact is one a step of the leaf must conclude: neither the attacker's knowledge nor an
`In` or `Fr`, which `ensure` supplies. -/
def supplied : GFact Sig → Bool
  | .In _ | .Fr _ | .KU _ | .KD _ => false
  | _ => true

/-- **What the derivation of a fact still waits for**: the first fact a step of the leaf must
conclude, and the state does not hold, among what `ensure` will need for `f`: `f` itself if a
step must conclude it, the output an extraction starts from (unless its `KD` is known), and what
the ingredients of the fact's explanation, or the arguments of an application it builds, wait
for. -/
def needs (env : Env Sig) (s : Built Sig) : Nat → GFact Sig → Option (GFact Sig)
  | 0, _ => none
  | fuel + 1, f =>
      let ingredients := fun (e : Explained Sig) => e.ingredients.findSome? fun g => match g with
        | .Out o => if s.holds (.Out o) || s.known.kd.contains o then none else some (.Out o)
        | g => needs env s fuel g
      match f with
      | .KU t =>
          if s.known.ku.contains t || t.freshFree || s.known.kd.contains t then none
          else
            match env.explained.find? (·.fact == .KU t), t with
            | some e, _ => ingredients e
            | none, .func _ args => args.findSome? fun a => needs env s fuel (.KU a)
            | none, _ => none
      | .KD t =>
          if s.known.kd.contains t then none
          else (env.explained.find? (·.fact == .KD t)).bind ingredients
      | .In t => if s.holds (.In t) then none else needs env s fuel (.KU t)
      | .Fr _ => none
      | f => if s.holds f then none else some f

/-- **The first fact the class `g` waits for**: a premise of its step, or a fact the context
places in the state there, that a step must conclude and the state does not hold; or what the
derivation of one of its attacker facts waits for (`needs`). -/
def waitsFor (env : Env Sig) (s : Built Sig) (g : Group Sig) : Option (Nat × GFact Sig) :=
  let T := env.registry.theory
  match g.nodes with
  | [] =>
      (g.facts.findSome? fun (slot, f) => (needs env s ensureFuel f).map (slot, ·)).orElse fun _ =>
        g.actions.findSome? fun (slot, a) => match a with
          | .KU t | .K t => (needs env s ensureFuel (.KU t)).map (slot, ·)
          | _ => none
  | nodes => nodes.findSome? fun (slot, r, st) =>
      let prems := premisesOf T r st.valuation
      let needed := prems.filter supplied
      ((needed.find? fun f =>
        if f.isPersistent then !s.state.persistent.contains f
        else s.state.linear.count f < needed.count f).orElse fun _ =>
          prems.findSome? fun f => if supplied f then none else needs env s ensureFuel f).map
        (slot, ·)

/-- **The steps of the class `g`**, whose facts the state holds.  A class with a step: its
attacker premises, then the step, unless it is an attacker step whose knowledge the trace has
(each message is derived once) or an `fr` of a name generated already.  A class without one: its
attacker facts, and the step each observed action stands for (`KU t`: its derivation; `K t`:
`isend`; the built-in `Fresh t`: `fr`). -/
def assemble (env : Env Sig) (g : Group Sig) : BuildM Sig Unit := do
  let T := env.registry.theory
  match g.nodes with
  | [] =>
      g.facts.forM fun (slot, f) =>
        unless supplied f do ensure env ensureFuel s!"{f} in the state at #{slot}" f
      g.actions.forM fun (slot, a) =>
        let at_ := s!"{a} at #{slot}"
        match a with
        | .KU t => ensure env ensureFuel at_ (.KU t)
        | .K t => do
            ensure env ensureFuel at_ (.KU t)
            emitRule env at_ (AttackerRules.isend Sig) [t]
        | .Fresh t => do
            unless (← get).generated.contains t do emitRule env at_ (AttackerRules.fr Sig) [t]
        | _ => throw s!"{at_}: the action has no step (its origin is not solved)"
  | [(slot, r, st)] =>
      let at_ := s!"the step at #{slot} ({r.name})"
      (premisesOf T r st.valuation).forM fun f =>
        unless supplied f do ensure env ensureFuel at_ f
      let s ← get
      let concl := conclusionsOf T r st.valuation
      let known := !concl.isEmpty && concl.all fun f => match f with
        | .KU t => s.known.ku.contains t
        | .KD t => s.known.kd.contains t
        | _ => false
      let regenerates := (r.rule.actions.map (·.evalT T st.valuation)).any fun a => match a with
        | .Fresh t => s.generated.contains t
        | _ => false
      unless known || regenerates do emit env at_ st
  | (s₁, r₁, _) :: (s₂, r₂, _) :: _ =>
      throw s!"the leaf identifies the steps at #{s₁} ({r₁.name}) and #{s₂} ({r₂.name}), and \
        gives them two instances"

/-- **The layout and the assembly**: of the classes left, in the layout's order of preference,
the first that nothing left comes before and that waits for no fact; its steps; and on.  When
every class left has one of them before it, the orderings have a cycle.  A leaf of the search
has none, since the checker's closer closes such a branch (`cyclicOrder`, on the same
orderings between the same classes); a context built by hand can. -/
def schedule (env : Env Sig) (edges : List (Nat × Nat)) :
    Nat → List (Group Sig) → BuildM Sig Unit
  | _, [] => pure ()
  | 0, _ :: _ => throw "the layout did not end"
  | fuel + 1, left => do
      let s ← get
      let free := left.filter fun g =>
        edges.all fun (a, b) => b != g.rep || a == b || !left.any (·.rep == a)
      match free with
      | [] =>
          throw s!"the leaf's orderings have a cycle through \
            {String.intercalate ", " (left.map fun g => s!"#{g.rep}")}"
      | first :: _ =>
          match free.find? fun g => (waitsFor env s g).isNone with
          | none =>
              match waitsFor env s first with
              | some (slot, f) => throw s!"{f}, needed at #{slot}, is not in the state: no step \
                  of the leaf supplies it"
              | none => throw "the layout did not end"
          | some g =>
              assemble env g
              schedule env edges fuel (left.filter (·.rep != g.rep))

/-- **A trace from an open leaf**: the witness the construction above gives, or the first
constraint of the leaf it cannot meet.  Untrusted: the witness check decides whether the trace is
one, and whether it violates the lemma. -/
def build (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (leaf : OpenLeaf Sig) : Except String (List (StepD Sig)) := do
  let cert ← certificate registry refs leaf
  let ctx := instanceEquations leaf.ctx cert ++ leaf.ctx
  let T := registry.theory
  let tv := valuation registry ctx
  let gs ← groups registry ctx cert tv
  let edges := classEdges ctx
  let order := layoutOrder (gs.map (·.rep)) edges
  let sorted := order.filterMap fun r => gs.find? (·.rep == r)
  let env : Env Sig :=
    { registry, D
      explained := cert.explanations.map fun e =>
        { fact := e.fact.evalT T tv, slot := e.slot.val, source := e.case.description
          shape := e.case.derivation
          ingredients := e.case.ingredientFacts.map (·.evalT T tv) }
      taken := gs.flatMap fun g => g.nodes.flatMap fun (_, r, st) =>
        (premisesOf T r st.valuation).filterMap fun f => match f with
          | .Fr t => some t
          | _ => none }
  let ((), s) ← (schedule env edges (sorted.length + 1) sorted).run {}
  pure s.steps.reverse

end Tamalean.Core.Refutation.SolvedForm

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## What `certify` asks

`certify` asks the search for a plan.  When the search fails and the goal says what a trace must
satisfy (`Wanted`: the lemma's negation, for an attack; an exists-trace lemma's formula, for its
witness), the open leaves are tried in the order of their dead ends' ranks (`DeadEnd.priority`,
the order in which a failure is reported): a trace is built from the leaf (`SolvedForm.build`),
and checked, here by the compiled witness check.  The first trace that passes is returned,
encoded; the tactic rebuilds it as a literal term and has the kernel run the same check.  When no
leaf gives one, the failure's report says why the leaf it reports gives none. -/

/-- A witness, encoded for transport out of the elaborator: the rule of each step, and the values
of its parameters. -/
abbrev WitnessD := List (Nat × List Checker.TermD)

/-- Encode a witness. -/
def encodeWitness (w : List (StepD Sig)) : Option WitnessD :=
  w.mapM fun st => (Checker.encTermList Sig st.vals).map (st.rule, ·)

/-- **A trace, one step a line**: each step's position, its rule, and its instance as Tamarin
writes a rule instance, `[premises] --[actions]-> [conclusions]`. -/
def renderTrace (registry : GRuleRegistry Sig) (w : List (StepD Sig)) : List String :=
  let T := registry.theory
  w.zipIdx.map fun (st, k) =>
    let num := if k < 10 && w.length > 10 then s!" {k}" else toString k
    match registry.rules[st.rule]? with
    | some r =>
        let ρ := st.valuation
        let facts := fun (l : List (GFact Sig)) => String.intercalate ", " (l.map toString)
        let acts := String.intercalate ", " ((r.rule.actions.map (·.evalT T ρ)).map toString)
        s!"  {num}. {r.name}: [{facts (premisesOf T r ρ)}] --[{acts}]-> \
          [{facts (conclusionsOf T r ρ)}]"
    | none => s!"  {num}. (no rule {st.rule})"

/-- What a trace built from a leaf must be. -/
structure Wanted (Sig : GProtocolSignature) where
  /-- The formula it must satisfy: the lemma's negation, or an exists-trace lemma's formula. -/
  formula : TraceFormula Sig
  /-- It must pass the redundancy criteria (`Witness.nonRedundantB`): the statement is over
  non-redundant traces. -/
  nonRedundant : Bool
  /-- What it is called: an `attack`, or a `witness`. -/
  noun : String

/-- **The trace of a leaf**, built and checked: the witness `SolvedForm.build` gives, if the
compiled witness check passes it (and the criteria, when the statement is over non-redundant
traces); or why the leaf gives none: the first constraint the construction cannot meet, the step
of the trace that cannot fire, the part of the formula that fails, or the redundant step. -/
def leafTrace (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) (l : OpenLeaf Sig) :
    Except String (List (StepD Sig)) :=
  match SolvedForm.build registry refs D l with
  | .error e => .error s!"no trace could be built from this leaf: {e}"
  | .ok w =>
      let why := diagnose registry want.formula w
      if !why.isEmpty then .error s!"the trace built from this leaf is no {want.noun}: {why}"
      else
        match if want.nonRedundant then redundancy? registry D w else none with
        | some why => .error s!"the trace built from this leaf is redundant: {why}"
        | none => .ok w

/-- The open leaves in the order of their dead ends' ranks, highest first: nothing left to do,
then a missing source, a bound, and the fuel last. -/
def leavesByPriority (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (leaves : List (OpenLeaf Sig)) : List (OpenLeaf Sig) :=
  let judged := leaves.map fun l => (l, (leafDeadEnd registry refs D l).1.priority)
  (List.range 6).reverse.flatMap fun p => (judged.filter (·.2 == p)).map (·.1)

/-- The trace of the first leaf that gives one (`leafTrace`), or why the first leaf gives
none. -/
def firstTrace (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (want : Wanted Sig) :
    List (OpenLeaf Sig) → Except String (List (StepD Sig))
  | [] => .error "the search left no open leaf"
  | l :: ls =>
      match leafTrace registry refs D want l with
      | .ok w => .ok w
      | .error e =>
          match firstTrace registry refs D want ls with
          | .ok w => .ok w
          | .error _ => .error e

/-- What the search answers `certify`, encoded. -/
inductive CertifyD where
  /-- A plan, for `checkPlan` or `checkPlanR`. -/
  | plan (d : Checker.PlanD)
  /-- A plan with explicit, hinted leaves, for `checkLeafPlan` (`leafPlanData`). -/
  | leafPlan (d : LeafPlanData)
  /-- The search failed, and this trace, built from one of its open leaves, passes the compiled
  witness check; `text` is the trace, a step a line. -/
  | trace (w : WitnessD) (text : String)
  /-- The search failed, with this report, and no trace was asked for or none was found. -/
  | failure (report : String)
  deriving Inhabited

/-- **`synthPlanE` over the traces the criteria keep, for `certify`**: its plan, with an explicit
leaf for every case and the leaves hinted under `hints` (`leafPlanData`), or, without `hints`, as
the search found it, encoded; or, when it fails and `want` says what a trace must be, the trace of
the first open leaf that gives one (`firstTrace`); or the report of its failure (`pickFailure`),
which says after its dead end's details why the reported leaf gives no trace.  `raise` says how to
run the search again with more fuel.  `probablyFalse` is what a report adds when the leaf it
reports has nothing left to do, so that the lemma is probably false: the note of a tactic that
builds no trace (`noTraceNote`). -/
def certifyData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Option (Wanted Sig)) (probablyFalse : List String)
    (hints : Option HintPolicy) : CertifyD :=
  match synthPlanE registry refs D fuel ctx with
  | .ok plan =>
      match hints with
      | some policy =>
          match leafPlanData registry refs D policy ctx plan with
          | .ok d => .leafPlan d
          | .error e => .failure s!"the synthesized plan: {e}"
      | none =>
          match Checker.encodePlan registry plan with
          | some d => .plan d
          | none => .failure "the synthesized plan could not be encoded"
  | .error leaves =>
      let extraction := want.map fun want =>
        (want, firstTrace registry refs D want (leavesByPriority registry refs D leaves))
      match extraction with
      | some (_, .ok w) =>
          match encodeWitness w with
          | some d => .trace d (String.intercalate "\n" (renderTrace registry w))
          | none => .failure "the trace built from a leaf could not be encoded"
      | _ =>
          let others := if leaves.length ≤ 1 then ""
            else s!" (and none of the other {plural (leaves.length - 1) "open leaf" "open leaves"} \
              gives one)"
          let extra := match extraction with
            | some (want, .error e) => [s!"{want.noun} extraction: {e}{others}"]
            | _ => []
          match pickFailure registry refs D leaves with
          | some f =>
              let solved := match f.deadEnd with
                | .solved => probablyFalse
                | _ => []
              .failure (f.render registry (some (fuel, raise)) (extra ++ solved))
          | none => .failure "the search failed without an open leaf"

end Tamalean.Core.Refutation.Search
