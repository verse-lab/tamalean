module

public import Tamalean.Engine.Proof.Checker.RedundancyChecker

/-!
# A reduction run on many parts of one context, its context-free work done once

Untrusted compiled code, for the frame's and the slice's walks (`Framing.lean`,
`SliceSettle.lean`): to find what a step reads, they run the step's reduction on many parts of its
real context (`readsFor`'s tests), with one supply.  For `solveAction` most of a run does not read
the context: the constraints a case adds, renamed for the use and put in normal form, are those of
the source's data (`GraphSource.caseAtD`) or of the rules (`actionOriginBranches`), whatever the
context they are put in front of.  `Staged.of` computes them once per step, and each run reads the
context only where `checkReductionFromG` does: the source's check at the use, the node at the slot,
the observation in the expansion, the normal-form condition of the inserted node.  It gives what
`checkReductionFromG` gives, on every context.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Two cases' data that give one case at a use**: as many constraints, the same ceilings, the
same constraints; a node compared by its slot, its rule's name (one registry names each rule once)
and its instance, the rest whole. -/
def sameCaseData (a b : CaseData Sig) : Bool :=
  a.termCeil == b.termCeil && a.slotCeil == b.slotCeil && a.kept.length == b.kept.length &&
    (a.kept.zip b.kept).all fun (c, d) => match c, d with
      | .node s n, .node t m => s == t && n.rule.rule.name == m.rule.rule.name && n.inst == m.inst
      | c, d => c == d

/-- `sameCaseData`, for lists of data. -/
def sameCaseDatas (as bs : List (CaseData Sig)) : Bool :=
  as.length == bs.length && (as.zip bs).all fun (a, b) => sameCaseData a b

/-- **What a case of a source at a use adds, before the context** (`GraphSource.caseAtD`): its
supply and its constraints renamed and in normal form, which `caseAtD` puts in front of the
context. -/
def caseFront (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (u : EntryUse Sig)
    (d : CaseData Sig) : Supply × Ctx Sig :=
  (⟨max (next.term + d.termCeil) (ctxTermCeil g.goal),
      max (next.slot + (d.slotCeil - ctxSlotCeil g.goal)) d.slotCeil⟩,
    (d.kept.map (g.renameAt next u)).map (Constraint.toNormal T))

/-! ### The source's check at a use, the context's expansion computed once

`GraphSource.goalAt` and `GraphSource.casesSafeD` read the context's expansion (`Ctx.expand`) once
for each constraint of the goal and each normal-form condition of it; here it is given, computed
once per context for every source tried there: the same Booleans. -/

/-- `knownMetasAt`, the expansion `e` of `ctx` given. -/
def knownMetasAtE (goal : Ctx Sig) (e : Thunk (Ctx Sig)) (θ : TermMetaId → Sig.GTermPattern) :
    List TermMetaId :=
  (irreducibles goal).flatMap fun q =>
    if (Constraint.irreducible (q.subst θ)).foundIn e.get then q.metas else []

/-- `GraphSource.goalAt`, the expansion `e` of `ctx` given. -/
def goalAtE (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (g : GraphSource Sig) (ctx : Ctx Sig) (e : Thunk (Ctx Sig))
    (u : EntryUse Sig) : Bool :=
  let known := knownMetasAtE g.goal e u.termOf
  g.goal.all fun c =>
    (c.renameSafe registry.theory u.termOf u.slotOf known &&
      (let c' := c.rename u.termOf u.slotOf
       if c'.isNode then ctx.contains c' else c'.foundIn e.get)) ||
    c.foundAfterDefs registry.theory ctx u.termOf

/-- `GraphSource.casesSafeD`, the expansion `e` of the context given. -/
def casesSafeDE (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (e : Thunk (Ctx Sig))
    (u : EntryUse Sig) (ds : List (CaseData Sig)) : Bool :=
  let known := knownMetasAtE g.goal e u.termOf
  ds.all fun d => d.asked.all fun c =>
    c.renameSafe T (useSubst u.termOf (goalMetas g.goal) next.term)
      (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot) known

/-- **A source at a use, staged**: the source, the use, the use's own check (`useBelow`), and the
data at `ctx₀` with the fronts of their cases (`caseFront`), computed once, when first read. -/
structure StagedUse (Sig : GProtocolSignature) where
  g : GraphSource Sig
  u : EntryUse Sig
  below : Bool
  memo : Thunk (Option (List (CaseData Sig) × List (Supply × Ctx Sig)))

/-- The source `g` at the use `u`, staged, its data read at `ctx₀`. -/
def StagedUse.of (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx₀ : Ctx Sig)
    (u : EntryUse Sig) : StagedUse Sig :=
  { g, u, below := g.useBelow next u
    memo := Thunk.mk fun _ => (g.prepared u ctx₀).map fun ds => (ds, ds.map (caseFront T g next u)) }

/-- **The cases of a source at a use, staged** (`GraphSource.casesAt?`): at a context `S` (whose
expansion is `e`), the source's data at `S`, its check at `S`, and the fronts of the cases in front
of `S`, those computed once at `ctx₀` where the data at `S` are the same (`sameCaseDatas`). -/
def StagedUse.cases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (st : StagedUse Sig) (next : Supply) (S : Ctx Sig)
    (e : Thunk (Ctx Sig)) : Option (List (Supply × Ctx Sig)) :=
  match st.g.prepared st.u S with
  | some ds =>
      if st.below && goalAtE registry st.g S e st.u &&
          casesSafeDE registry.theory st.g next e st.u ds then
        let fronts := match st.memo.get with
          | some (ds₀, fs) => if sameCaseDatas ds ds₀ then fs
              else ds.map (caseFront registry.theory st.g next st.u)
          | none => ds.map (caseFront registry.theory st.g next st.u)
        some (fronts.map fun (sp, f) => (sp, f ++ S))
      else none
  | none => none

/-- **The rules' cases of `solveAction` at a slot without a node, before the context**
(`actionOriginBranches`): each case's supply and the constraints it adds in normal form, which
`Supply.case` puts in front of the context. -/
def originFronts (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (next : Supply) (A : GActionPattern Sig) (slot : TimeMetaId) :
    List (Supply × Ctx Sig) :=
  let off := max (metaCeil A.metas) next.term
  registry.rules.flatMap fun lr =>
    lr.rule.actions.filterMap fun ap =>
      if registry.theory.clashAction ap A then none
      else (unifyAction registry.theory (sortedParams lr) ap A).map fun u =>
        let new := withExploit registry (unifiedRuleBody lr u off slot) next.slot
        (next.over new, new.map (Constraint.toNormal registry.theory))

/-- **A reduction staged for runs on many parts of one context `ctx₀`, with one supply**: for
`solveAction s A`, the graph sources with a use at the action, in their order, each staged
(`StagedUse`), and the fronts of the rules' cases (`originFronts`), computed once, when first read;
any other reduction as it is.  Data, not a closure: what is computed once is held by the value
(a function returning a closure would be compiled to one that computes it again at every run). -/
inductive Staged (Sig : GProtocolSignature) where
  | action (s : TimeMetaId) (A : GActionPattern Sig) (uses : List (StagedUse Sig))
      (origin : Thunk (List (Supply × Ctx Sig)))
  | plain (r : Reduction Sig)

/-- `r` staged at `ctx₀`, with the supply `next`. -/
def Staged.of (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (next : Supply) (ctx₀ : Ctx Sig) :
    Reduction Sig → Staged Sig
  | .solveAction s A =>
      .action s A (D.graphSources.filterMap fun g =>
          (g.useAtAction? A s).map (StagedUse.of registry.theory g next ctx₀))
        (Thunk.mk fun _ => originFronts registry next A s)
  | r => .plain r

/-- **The staged reduction run on `S`**: `checkReductionFromG registry D next S r`.  For
`solveAction s A`: at a slot without a node, the first source that applies (`graphActionCases?`);
otherwise the rules' cases (`checkReductionFromR`), the node's at a slot with a node; the
expansion of `S` computed once for all. -/
def Staged.run (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (next : Supply) (S : Ctx Sig) :
    Staged Sig → Option (List (Supply × Ctx Sig))
  | .action s A uses origin =>
      let e := Thunk.mk fun _ => S.expand
      let graph := if !D.graphSources.isEmpty && (nodesAt S s).isEmpty then
          uses.findSome? (·.cases registry next S e) else none
      graph.orElse fun _ =>
        (if e.get.contains (Constraint.observed A s) then
          match (nodesAt S s).head? with
          | some n => some (nodeActionBranches registry next S n A)
          | none => some (origin.get.map fun (sp, f) => (sp, f ++ S))
        else none).map (·.map (withConstructionNormal registry D.constructionNormal s))
  | .plain r => checkReductionFromG registry D next S r

end Tamalean.Engine.Refutation.Search
