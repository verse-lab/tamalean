module

public import Tamalean.Core.Search.Invariant.Replacements
public import Tamalean.Core.Search.SearchUnmarked
import Tamalean.Core.Search.PairProgress
import Tamalean.Core.Search.EquationMoves
import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Normalized.NodeNormalSound
import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Proof.Checker.SubstituteSound
import Tamalean.Core.Proof.Checker.DefVariantsSound
import Tamalean.Core.Proof.Checker.SubstituteSlotSound
import Tamalean.Core.Proof.Checker.RedundancyCheckerSound

/-!
# What a recorded split by variants leaves in the context

The search splits an equation `l = r` by the variants of its side `l` once per path: each case
keeps `l = r`, adds the variant's equations and normal-form conditions, and the path records the
pair in its bookkeeping (`Memo.variantSplit`), so that the search does not split it again
(`variantEquationMoves`).  A substitution rewrites the recorded pair as it rewrites the context's
equations, and drops it where its side gets another root symbol (`Memo.substitute`,
`splitPairSubst?`).  This file states what every recorded pair says of the context
at every leaf the search reaches (`SplitsHeld`), and proves that the moves keep it, but for the
substitution of a definition and the replacements, which are hypotheses (`SplitMoves`), as is
that a case of a move brings in no metavariable of a recorded split that its context no longer
has free (`SplitMoves.fresh`: the search takes a case's names from its context and its supply).  The
first two follow from the third (`SplitMoves.of_fresh`, in `SplitRecordsKept.lean`).

**The statement** (`SplitCase`).  For a recorded pair `(l, r)` there are an application `f(args)`
of a symbol with a table of variants, one of its variants `v`, an instance `θ` of the variant's
metavariables, and two lists of equations of the context (`SplitCase.present`): `defs`, the
definitions the split read, and `eqs`, the case's own equations, each as the path has rewritten
and replaced them.  Under every valuation that satisfies them modulo the theory (`JoinedBy`, which
reads the values of patterns, `GTermPattern.evalT`):

* `l` is the application `f(args)` (`side`);
* each argument is the variant's argument pattern under `θ` (`arguments`);
* the variant's side equations hold (`sideEqs`);
* the context marks irreducible a pattern that is each of the variant's normal-form patterns
  under `θ` (`normal`);
* the variant's result is the application itself, or it is `r` (`result`).

For a ground equation's head the variant is the identity case, whose normal-form condition is
the application, or the rule case, whose argument equations and right-hand side's equation with
`r` the split puts among `eqs`.  The statement reads the equations through the values they give,
so that the substitution, which writes what it changes in normal form, and a replacement, which
puts in front what implies what it drops (`ReplaceFits`), can keep it.  The lists may also have
the recorded pair itself where one side is a metavariable that the other side and the context do
not have (`DroppedDef`): a substitution drops such a definition from the context where nothing else
reads its metavariable (`dropDefinition`), and the record keeps the pair.

The split establishes the statement for its own pair (`splitHeld_of_variants`); every
case that only puts constraints in front of the context keeps it, as it reads only the context's
equations and normal-form conditions, and which metavariables the context has
(`SplitCase.mono`); so does the renaming of a slot, which writes neither
(`splitsHeld_substituteSlot`).
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The record of the splits along a step -/

/-- **A recorded split under the substitution of `t` for `?x`**, as the bookkeeping writes it
(`Memo.substitute`): the defining equation of `?x` stays as it is; every other pair has each side
with `?x` replaced, read as a node's term (`normNodeTerm`) where that changes it. -/
def splitPairSubst (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (lr : Sig.GTermPattern × Sig.GTermPattern) : Sig.GTermPattern × Sig.GTermPattern :=
  let pat := fun (p : Sig.GTermPattern) =>
    let q := p.subst (substAt x t)
    if q = p then p else normNodeTerm T q
  if definesAt x t (.atom true (.mEq lr.1 lr.2)) then lr else (pat lr.1, pat lr.2)

/-- **A recorded split under the substitution of `t` for `?x`, where the bookkeeping keeps it**
(`Memo.substitute`): the pair rewritten (`splitPairSubst`), unless the substitution gives the
side another root symbol (`patHead?`), where the record is dropped. -/
def splitPairSubst? (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (lr : Sig.GTermPattern × Sig.GTermPattern) : Option (Sig.GTermPattern × Sig.GTermPattern) :=
  if definesAt x t (.atom true (.mEq lr.1 lr.2)) then some lr
  else if decide (patHead? (splitPairSubst T x t lr).1 = patHead? lr.1) then
    some (splitPairSubst T x t lr)
  else none

/-- A record the bookkeeping keeps under a substitution is the record rewritten. -/
theorem splitPairSubst?_eq {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {lr lr' : Sig.GTermPattern × Sig.GTermPattern} (h : splitPairSubst? T x t lr = some lr') :
    lr' = splitPairSubst T x t lr := by
  unfold splitPairSubst? at h
  split at h
  · rename_i hd
    cases h
    simp [splitPairSubst, hd]
  · split at h
    · cases h; rfl
    · cases h

/-- **A record the bookkeeping keeps under a substitution keeps its side's root symbol.** -/
theorem patHead?_splitPairSubst? {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {lr lr' : Sig.GTermPattern × Sig.GTermPattern} (h : splitPairSubst? T x t lr = some lr') :
    patHead? lr'.1 = patHead? lr.1 := by
  unfold splitPairSubst? at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i hh
      cases h
      exact of_decide_eq_true hh
    · cases h

/-- The records the bookkeeping keeps under a substitution are among the records rewritten. -/
theorem mem_map_of_mem_filterMap_splitPairSubst? {T : GTheory Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {ps : List (Sig.GTermPattern × Sig.GTermPattern)}
    {lr : Sig.GTermPattern × Sig.GTermPattern} (h : lr ∈ ps.filterMap (splitPairSubst? T x t)) :
    lr ∈ ps.map (splitPairSubst T x t) := by
  obtain ⟨lr₀, h₀, he⟩ := List.mem_filterMap.mp h
  exact List.mem_map.mpr ⟨lr₀, h₀, (splitPairSubst?_eq he).symm⟩

/-- **The bookkeeping under a substitution rewrites each recorded split it keeps**
(`splitPairSubst?`). -/
theorem Memo.substitute_variantSplit (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (memo : Memo Sig) :
    (memo.substitute T x t).variantSplit =
      memo.variantSplit.filterMap (splitPairSubst? T x t) := by
  simp only [Memo.substitute]
  congr 1
  funext lr
  simp only [splitPairSubst?, splitPairSubst]
  split_ifs <;> rfl

/-- **The recorded splits after the move `r`**: a split by variants records its pair, a
substitution rewrites every pair whose side keeps its root symbol and drops the others
(`splitPairSubst?`), and every other move keeps them. -/
def splitsAfter (T : GTheory Sig) : Reduction Sig →
    List (Sig.GTermPattern × Sig.GTermPattern) → List (Sig.GTermPattern × Sig.GTermPattern)
  | .variants l r, ps => (l, r) :: ps
  | .substitute x t _, ps => ps.filterMap (splitPairSubst? T x t)
  | _, ps => ps

theorem Memo.opening_variantSplit (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (memo : Memo Sig) (φ : NNFFormula Sig) (r : Reduction Sig) (b : Bool) :
    (memo.opening registry next ctx φ r b).variantSplit = memo.variantSplit := by
  unfold Memo.opening
  dsimp only
  split_ifs <;> rfl

/-- **What a move's own record does to the splits** (`Memo.updateBase`). -/
theorem Memo.updateBase_variantSplit (registry : GRuleRegistry Sig) (next : Supply)
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) :
    (memo.updateBase registry next ctx r).variantSplit =
      splitsAfter registry.theory r memo.variantSplit := by
  cases r <;> simp only [Memo.updateBase, splitsAfter, Memo.opening_variantSplit,
    Memo.substitute_variantSplit]
  case solvePremise => split <;> rfl
  case substituteSlot => rfl

/-- **The rest of a move's record leaves the splits as its own record writes them**
(`Memo.update`). -/
theorem Memo.update_variantSplit (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) (next : Supply) :
    (Memo.update registry D ctx memo r next).variantSplit =
      splitsAfter registry.theory r memo.variantSplit := by
  rw [← Memo.updateBase_variantSplit registry next ctx memo r]
  unfold Memo.update
  dsimp only
  cases r
  case solveAction s A =>
    cases A <;> dsimp only <;> split_ifs <;> rfl
  all_goals dsimp only; split_ifs <;> rfl

/-- **The splits a case of a step records** (`Memo.step`, `Memo.atCase`): the case's own
equations among the source cases' change nothing of them. -/
theorem Memo.atCase_step_variantSplit (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig)
    (c : Supply × Ctx Sig) :
    (Memo.atCase registry D next ctx (Memo.step registry D ctx memo r next) r c).variantSplit =
      splitsAfter registry.theory r memo.variantSplit :=
  Memo.update_variantSplit registry D ctx memo r next

/-! ## The statement -/

/-- **The metavariables a constraint has free**: those of a formula that no binder of it binds
(`NNFFormula.freeTermMetas`), and every metavariable of any other constraint
(`Constraint.termMetas`).  A binder's name says nothing of the metavariable of the same name
outside it: an instance that would capture renames its binders apart, to names the formula and
the bindings do not have (`NNFFormula.substApart`). -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.freeMetas : Constraint Sig → List TermMetaId
  | .formula φ | .solved φ => φ.freeTermMetas
  | c => c.termMetas

/-- **The pair is a definition whose metavariable the context `C` has dropped**: one side is a
metavariable the other does not have, and no constraint of `C` has it free
(`Constraint.freeMetas`), as a substitution leaves the context where it drops the definition
(`dropDefinition`) and the record keeps the pair. -/
def DroppedDef (C : Ctx Sig) (l r : Sig.GTermPattern) : Prop :=
  ∃ m, ((l = .metaVar m ∧ m ∉ r.metas) ∨ (r = .metaVar m ∧ m ∉ l.metas)) ∧
    ∀ c ∈ C, m ∉ c.freeMetas

/-- **The equations `G` make `a` and `b` one value modulo the theory**: every valuation under
which each equation of `G` holds gives the two one value. -/
def JoinedBy (T : GTheory Sig) (G : List (Sig.GTermPattern × Sig.GTermPattern))
    (a b : Sig.GTermPattern) : Prop :=
  ∀ θ : Sig.TermValuation, (∀ g ∈ G, g.1.evalT T θ = g.2.evalT T θ) → a.evalT T θ = b.evalT T θ

/-- **`G` has the equation of `a` with `b`, modulo the theory**: an equation of `G` whose sides
have the values of `a` and `b` under every valuation. -/
def EqOf (T : GTheory Sig) (G : List (Sig.GTermPattern × Sig.GTermPattern))
    (a b : Sig.GTermPattern) : Prop :=
  ∃ g ∈ G, (∀ θ, g.1.evalT T θ = a.evalT T θ) ∧ ∀ θ, g.2.evalT T θ = b.evalT T θ

/-- An equation `G` has, `G` makes hold. -/
theorem EqOf.joinedBy {T : GTheory Sig} {G : List (Sig.GTermPattern × Sig.GTermPattern)}
    {a b : Sig.GTermPattern} (h : EqOf T G a b) : JoinedBy T G a b := fun θ hθ => by
  obtain ⟨g, hg, h₁, h₂⟩ := h
  rw [← h₁, ← h₂]
  exact hθ g hg

/-- **What the split of `l = r` by the variant `v` of `f(args)`, at the instance `θ`, leaves in
the context `C`**: the equations `defs`, the definitions the split read, and `eqs`, the case's
own equations, each as the path has rewritten and replaced them, are equations of the context,
and make the case's statements hold modulo the theory (`JoinedBy`). -/
structure SplitCase (T : GTheory Sig) (C : Ctx Sig) (l r : Sig.GTermPattern)
    (defs eqs : List (Sig.GTermPattern × Sig.GTermPattern)) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) (v : Variant Sig.toGTermSignature)
    (θ : TermMetaId → Sig.GTermPattern) : Prop where
  /-- Each equation of `defs` and `eqs` is one of the context's, split along argument-wise heads
  (`ctxEqPairs`), or the recorded pair itself where it is a definition the context has dropped. -/
  present : ∀ g ∈ defs ++ eqs, g ∈ ctxEqPairs T C ∨ (g = (l, r) ∧ DroppedDef C l r)
  /-- `v` is a variant of `f`'s table at the arity of `args`. -/
  table : ∃ V, variantsOf T f args.length = some V ∧ v ∈ V.cases
  /-- The equations make the side `l` the application `f(args)`. -/
  side : JoinedBy T (defs ++ eqs) l (.func f args)
  /-- Where the side `l` is an application, it is one of `f`, at the arity of `args`: the split
  read `l`'s root symbol, and the bookkeeping drops a record whose side gets another
  (`Memo.substitute`). -/
  headed : ∀ g n, patHead? l = some (g, n) → g = f ∧ n = args.length
  /-- Each argument is the variant's argument pattern under `θ`, or the equations make it so. -/
  arguments : ∀ ap ∈ args.zip v.args,
    ap.1 = ap.2.subst θ ∨ JoinedBy T (defs ++ eqs) ap.1 (ap.2.subst θ)
  /-- The equations make each of the variant's side equations under `θ` hold. -/
  sideEqs : ∀ e ∈ v.eqs, JoinedBy T (defs ++ eqs) (e.1.subst θ) (e.2.subst θ)
  /-- The context marks irreducible a pattern that the equations make each of the variant's
  normal-form patterns under `θ`, an application of the normal-form pattern's root symbol where
  that pattern is an application. -/
  normal : ∀ q ∈ v.normal,
    ∃ p, Constraint.irreducible p ∈ C ∧
      (∀ h qs, q = .func h qs → ∃ ps, p = .func h ps) ∧
      JoinedBy T (defs ++ eqs) p (q.subst θ)
  /-- The variant's result under `θ` is the application, or the equations make it `r`. -/
  result : v.result.subst θ = GTermPattern.func f args ∨
    JoinedBy T (defs ++ eqs) (v.result.subst θ) r

/-- **The recorded split of `l = r` holds in the context `C`**: a variant's case of it, with
the equations of the context it reads (`SplitCase`). -/
def SplitHeld (T : GTheory Sig) (C : Ctx Sig) (l r : Sig.GTermPattern) : Prop :=
  ∃ defs eqs f args v θ, SplitCase T C l r defs eqs f args v θ

/-- **Every recorded split of `ps` holds in the context `C`.** -/
def SplitsHeld (T : GTheory Sig) (C : Ctx Sig)
    (ps : List (Sig.GTermPattern × Sig.GTermPattern)) : Prop :=
  ∀ lr ∈ ps, SplitHeld T C lr.1 lr.2

/-! ## Contexts that keep the equations and the normal-form conditions -/

/-- **The pairs `ctxEqPairs` reads grow with the equations of the context.** -/
theorem ctxEqPairs_mono {T : GTheory Sig} {C C' : Ctx Sig}
    (h : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ C →
      Constraint.formula (.atom true (.mEq a b)) ∈ C') :
    ∀ e ∈ ctxEqPairs T C, e ∈ ctxEqPairs T C' := by
  intro e he
  unfold ctxEqPairs at he ⊢
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  split at he
  · rename_i a b
    exact List.mem_flatMap.mpr ⟨_, h a b hc, he⟩
  · simp at he

/-- **The context `C'` has free no metavariable of a recorded split of `ps` that `C` does not
have free** (`Constraint.freeMetas`). -/
def RecordMetasKept (ps : List (Sig.GTermPattern × Sig.GTermPattern)) (C C' : Ctx Sig) : Prop :=
  ∀ lr ∈ ps, ∀ m, m ∈ lr.1.metas ∨ m ∈ lr.2.metas → (∀ c ∈ C, m ∉ c.freeMetas) →
    ∀ c ∈ C', m ∉ c.freeMetas

/-- **A context with the equations and the normal-form conditions of `C`, and with no metavariable
of the recorded pair that `C` does not have free, keeps every split that holds in `C`**: the
statement reads nothing else of the context. -/
theorem SplitCase.mono {T : GTheory Sig} {C C' : Ctx Sig} {l r : Sig.GTermPattern}
    {defs eqs : List (Sig.GTermPattern × Sig.GTermPattern)} {f : Sig.FunSym}
    {args : List Sig.GTermPattern} {v : Variant Sig.toGTermSignature}
    {θ : TermMetaId → Sig.GTermPattern} (h : SplitCase T C l r defs eqs f args v θ)
    (heq : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ C →
      Constraint.formula (.atom true (.mEq a b)) ∈ C')
    (hirr : ∀ p, Constraint.irreducible p ∈ C → Constraint.irreducible p ∈ C')
    (hmeta : ∀ m, m ∈ l.metas ∨ m ∈ r.metas → (∀ c ∈ C, m ∉ c.freeMetas) →
      ∀ c ∈ C', m ∉ c.freeMetas) :
    SplitCase T C' l r defs eqs f args v θ where
  present g hg := by
    rcases h.present g hg with hp | ⟨rfl, m, hm, hun⟩
    · exact .inl (ctxEqPairs_mono heq g hp)
    · refine .inr ⟨rfl, m, hm, hmeta m ?_ hun⟩
      rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  table := h.table
  side := h.side
  headed := h.headed
  arguments := h.arguments
  sideEqs := h.sideEqs
  normal q hq := by
    obtain ⟨p, hp, hph, hj⟩ := h.normal q hq
    exact ⟨p, hirr p hp, hph, hj⟩
  result := h.result

theorem SplitsHeld.mono {T : GTheory Sig} {C C' : Ctx Sig}
    {ps : List (Sig.GTermPattern × Sig.GTermPattern)} (h : SplitsHeld T C ps)
    (heq : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ C →
      Constraint.formula (.atom true (.mEq a b)) ∈ C')
    (hirr : ∀ p, Constraint.irreducible p ∈ C → Constraint.irreducible p ∈ C')
    (hmeta : RecordMetasKept ps C C') :
    SplitsHeld T C' ps := fun lr hlr => by
  obtain ⟨defs, eqs, f, args, v, θ, hc⟩ := h lr hlr
  exact ⟨defs, eqs, f, args, v, θ, hc.mono heq hirr (hmeta lr hlr)⟩

/-- **A context that grows, with no metavariable of a recorded split its context does not have free,
keeps every split.** -/
theorem SplitsHeld.of_subset {T : GTheory Sig} {C C' : Ctx Sig}
    {ps : List (Sig.GTermPattern × Sig.GTermPattern)} (h : SplitsHeld T C ps) (hC : C ⊆ C')
    (hmeta : RecordMetasKept ps C C') : SplitsHeld T C' ps :=
  h.mono (fun _ _ ha => hC ha) (fun _ hp => hC hp) hmeta

/-! ## The split records its own case -/

/-- **The pairs of the equations of `X`, as a case that puts `X` in front writes them**
(`Supply.case`: each constraint in normal form). -/
def addedPairs (T : GTheory Sig) (X : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  X.filterMap fun k => match k.toNormal T with
    | .formula (.atom true (.mEq a b)) => some (a, b)
    | _ => none

/-- The pairs of the equations a case puts in front are equations of the case. -/
theorem addedPairs_present {T : GTheory Sig} {next : Supply} {X ctx : Ctx Sig} :
    ∀ g ∈ addedPairs T X, g ∈ ctxEqPairs T (next.case T X ctx).2 := by
  intro g hg
  obtain ⟨k, hk, hkg⟩ := List.mem_filterMap.mp hg
  split at hkg
  · rename_i a b hab
    cases hkg
    refine mem_ctxEqPairs_of_mem T (a := a) (b := b) ?_
    simp only [Supply.case]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, hab⟩)
  · cases hkg

/-- **An equation a case puts in front is among its pairs, modulo the theory**: as it is, or with
each side as the engine reads a term (`Constraint.toNormal_eqTerm`). -/
theorem eqOf_addedPairs {T : GTheory Sig} {X : Ctx Sig}
    {G : List (Sig.GTermPattern × Sig.GTermPattern)} (hG : ∀ g ∈ addedPairs T X, g ∈ G)
    {a b : Sig.GTermPattern} (h : Constraint.eqTerm a b ∈ X) : EqOf T G a b := by
  rcases Constraint.toNormal_eqTerm T a b with he | he
  · refine ⟨(a, b), hG _ (List.mem_filterMap.mpr ⟨_, h, ?_⟩), fun _ => rfl, fun _ => rfl⟩
    rw [he]
    rfl
  · refine ⟨(normNodeTerm T a, normNodeTerm T b), hG _ (List.mem_filterMap.mpr ⟨_, h, ?_⟩),
      fun θ => normTerm_eval_normNodeTerm T a θ, fun θ => normTerm_eval_normNodeTerm T b θ⟩
    rw [he]
    rfl

/-- **The definitions of a context, as pairs of its equations**: each in the orientations in
which the context has it (`mem_ctxEqPairs_of_mem_ctxDefs`). -/
def defPairs (T : GTheory Sig) (ctx : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  ((ctxDefs T ctx).flatMap fun d => [(.metaVar d.1, d.2), (d.2, .metaVar d.1)]).filter
    fun e => decide (e ∈ ctxEqPairs T ctx)

theorem defPairs_present {T : GTheory Sig} {ctx : Ctx Sig} :
    ∀ g ∈ defPairs T ctx, g ∈ ctxEqPairs T ctx :=
  fun _ hg => of_decide_eq_true (List.mem_filter.mp hg).2

/-- **A valuation under which the pairs of the definitions hold gives each defined metavariable
the value of its definition.** -/
theorem defPairs_solved {T : GTheory Sig} {ctx : Ctx Sig} {θ : Sig.TermValuation}
    (h : ∀ g ∈ defPairs T ctx, g.1.evalT T θ = g.2.evalT T θ) :
    ∀ d ∈ ctxDefs T ctx, (GTermPattern.metaVar d.1).evalT T θ = d.2.evalT T θ := by
  rintro ⟨x, t⟩ hd
  rcases mem_ctxEqPairs_of_mem_ctxDefs hd with he | he
  · exact h _ (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hd, by simp⟩, decide_eq_true he⟩)
  · exact (h _ (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨_, hd, by simp⟩, decide_eq_true he⟩)).symm

/-- **A substitution that gives each metavariable its value keeps the value of a pattern.** -/
theorem evalT_subst_of_solved {T : GTheory Sig} {θ : Sig.TermValuation}
    {σ : TermMetaId → Sig.GTermPattern}
    (h : ∀ m, (σ m).evalT T θ = (GTermPattern.metaVar m).evalT T θ) (p : Sig.GTermPattern) :
    (p.subst σ).evalT T θ = p.evalT T θ := by
  unfold GTermPattern.evalT
  rw [GTermPattern.eval_subst]
  exact normTerm_eval_congr T p fun m _ => h m

/-- **Definitions that hold keep the value of a pattern they resolve** (`resolveN`). -/
theorem evalT_resolveN {T : GTheory Sig} {θ : Sig.TermValuation}
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : ∀ d ∈ defs, (GTermPattern.metaVar d.1).evalT T θ = d.2.evalT T θ) :
    ∀ n p, (resolveN defs n p).evalT T θ = p.evalT T θ
  | 0, _ => rfl
  | n + 1, p => by
      have hσ : ∀ m, (defsSubst defs m).evalT T θ = (GTermPattern.metaVar m).evalT T θ := by
        intro m
        unfold defsSubst
        split
        · rename_i d hd
          have hm := List.find?_some hd
          simp only [beq_iff_eq] at hm
          rw [← hm]
          exact (h d (List.mem_of_find?_eq_some hd)).symm
        · rfl
      simp only [resolveN]
      split
      · rfl
      · rw [evalT_resolveN h n, evalT_subst_of_solved hσ]

/-- **The split by variants records its own case** (`checkVariantsReduction`): each case is a
variant's, with the definitions the split read and the case's equations for `G`. -/
theorem splitHeld_of_variants {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
    {l r : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (h : checkVariantsReduction registry next ctx l r = some cases) {c : Supply × Ctx Sig}
    (hc : c ∈ cases) : SplitHeld registry.theory c.2 l r := by
  unfold checkVariantsReduction at h
  split_ifs at h with hmem
  dsimp only at h
  split at h
  case h_2 => simp at h
  rename_i f args hl
  split at h
  case h_2 => simp at h
  rename_i V hV
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvV := (List.mem_filter.mp hv).1
  generalize max next.term (metaCeil (args.flatMap (·.metas) ++ r.metas)) = k
  generalize hθ : variantSubst registry.theory k v.args args = θ
  have hcase : variantBranch registry.theory k args (.func f args) r v next ctx =
      next.case registry.theory
        (((args.zip (v.args.map (·.subst θ))).filter fun ap => !decide (ap.1 = ap.2)).map
            (fun ap => Constraint.eqTerm ap.1 ap.2)
          ++ v.eqs.map (fun e => Constraint.eqTerm (e.1.subst θ) (e.2.subst θ))
          ++ v.normal.map (fun p => Constraint.irreducible (p.subst θ))
          ++ (if v.result.subst θ = .func f args then []
            else [Constraint.eqTerm (v.result.subst θ) r])) ctx := by
    rw [← hθ]
    rfl
  rw [hcase]
  generalize hX : (((args.zip (v.args.map (·.subst θ))).filter fun ap => !decide (ap.1 = ap.2)).map
            (fun ap => Constraint.eqTerm ap.1 ap.2)
          ++ v.eqs.map (fun e => Constraint.eqTerm (e.1.subst θ) (e.2.subst θ))
          ++ v.normal.map (fun p => Constraint.irreducible (p.subst θ))
          ++ (if v.result.subst θ = .func f args then []
            else [Constraint.eqTerm (v.result.subst θ) r])) = X
  have hadd : ∀ g ∈ addedPairs registry.theory X,
      g ∈ defPairs registry.theory ctx ++ addedPairs registry.theory X :=
    fun _ hg => List.mem_append_right _ hg
  refine ⟨defPairs registry.theory ctx, addedPairs registry.theory X, f, args, v, θ,
    ⟨?_, ⟨V, hV, hvV⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro g hg
    left
    rcases List.mem_append.mp hg with hg | hg
    · refine ctxEqPairs_mono (fun a b hab => ?_) g (defPairs_present g hg)
      simp only [Supply.case]
      exact List.mem_append_right _ hab
    · exact addedPairs_present g hg
  · intro θ' hθ'
    rw [← hl]
    exact (evalT_resolveN (defPairs_solved fun g hg => hθ' g (List.mem_append_left _ hg)) _
      l).symm
  · intro g n hg
    cases l with
    | func g' as =>
        simp only [patHead?, Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        rw [resolveN_func_map] at hl
        obtain ⟨rfl, rfl⟩ := GTermPattern.func.inj hl
        exact ⟨rfl, by simp⟩
    | _ => simp [patHead?] at hg
  · intro ap hap
    by_cases he : ap.1 = ap.2.subst θ
    · exact .inl he
    · refine .inr (eqOf_addedPairs hadd ?_).joinedBy
      rw [← hX]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(ap.1, ap.2.subst θ), List.mem_filter.mpr ⟨?_, by simpa using he⟩,
          rfl⟩)))
      rw [List.zip_map_right]
      exact List.mem_map.mpr ⟨ap, hap, rfl⟩
  · intro e he
    refine (eqOf_addedPairs hadd ?_).joinedBy
    rw [← hX]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨e, he, rfl⟩)))
  · intro q hq
    refine ⟨q.subst θ, ?_, fun h qs hq => ⟨qs.map (·.subst θ), by rw [hq]; simp⟩,
      fun _ _ => rfl⟩
    simp only [Supply.case]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨_, ?_, Constraint.toNormal_irreducible _ _⟩)
    rw [← hX]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  · by_cases hres : v.result.subst θ = .func f args
    · exact .inl hres
    · refine .inr (eqOf_addedPairs hadd ?_).joinedBy
      rw [← hX]
      exact List.mem_append_right _ (by simp [hres])

/-! ## The renaming of a slot -/

/-- **The renaming of a slot keeps every split** where it brings in no metavariable of a recorded
split: it writes no equation and no normal-form condition, which name no slot (`slotMap`), and the
case has every constraint of the context as it writes it (`substituteSlotCtx_subset`). -/
theorem splitsHeld_substituteSlot {T : GTheory Sig} {ctx : Ctx Sig} {s t : TimeMetaId}
    {ps : List (Sig.GTermPattern × Sig.GTermPattern)} (h : SplitsHeld T ctx ps)
    (hmeta : RecordMetasKept ps ctx (substituteSlotCtx s t ctx)) :
    SplitsHeld T (substituteSlotCtx s t ctx) ps := by
  refine h.mono (fun a b hab => substituteSlotCtx_subset.2 (List.mem_map.mpr ⟨_, hab, ?_⟩))
    (fun q hq => substituteSlotCtx_subset.2 (List.mem_map.mpr ⟨_, hq, ?_⟩)) hmeta
  · simp [slotMap, renameSlotTagged, Constraint.mentionsSlot, Constraint.timeMetas,
      NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]
  · simp [slotMap, renameSlotTagged, Constraint.mentionsSlot, Constraint.timeMetas]

/-! ## Every case of a move -/

/-- **The reduction replaces constraints of its context** (`Replaced`): the solution of a group
equation, the evaluation of a definition or of a sort condition by variants, and the naming of a
group term. -/
def _root_.Tamalean.Core.Refutation.Reduction.isReplacement : Reduction Sig → Bool
  | .solveFor _ _ _ _ | .defVariants _ _ | .sortVariants _ | .nameTerm _ => true
  | _ => false

/-- **A case of a move that keeps the recorded splits as they are**: pieces in front of the
context, a replacement by a reduction that replaces, the marking of a construction node, a
case of a premise source, or pieces in front of the context with the normal-form condition of a
construction node at a table's head in front (`MarkedAtTable`), as `solveAction` and
`solvePremise` add it where they insert the node. -/
def KeptCase (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (c : Supply × Ctx Sig) : Prop :=
  Decomposed registry sources next ctx c ∨ (r.isReplacement = true ∧ Replaced registry ctx c.2) ∨
    (r.marksConstruction = true ∧ Marked registry next ctx c) ∨
    PremiseImported registry sources next ctx c ∨
    ∃ c₀, Decomposed registry sources next ctx c₀ ∧ MarkedAtTable registry c₀.1 c₀.2 c

/-- **Pieces in front of the context, with the normal-form condition of the node inserted at `s`,
keep the recorded splits as they are** (`withConstructionNormal`): the case as it is, or the
condition at a table's head in front of it (`insertedCondition?_spec`). -/
theorem KeptCase.withConstructionNormal {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {c : Supply × Ctx Sig} (h : Decomposed registry sources next ctx c)
    (syms : List Sig.FunSym) (s : TimeMetaId) :
    KeptCase registry sources next ctx r (Checker.withConstructionNormal registry syms s c) := by
  unfold Checker.withConstructionNormal
  cases hd : insertedCondition? registry syms c.2 s with
  | none => exact .inl h
  | some d =>
      obtain ⟨hcn, g, args, rfl, hg, -⟩ := insertedCondition?_spec hd
      exact .inr (.inr (.inr (.inr ⟨c, h, syms, s, g, args, hg, hcn, rfl⟩)))

/-- **Every case of a reduction but a substitution of a term or of a slot keeps the recorded
splits as they are** (`KeptCase`), by the decomposition of each reduction
(`checkReductionFromG_decompositionP`, which reads the same lemmas). -/
theorem checkReductionFromG_kept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ht : TableLaws registry) {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hr : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFromG registry D next ctx r = some cases)
    (hsub : ∀ x t pos, r ≠ .substitute x t pos) (hslot : ∀ s t, r ≠ .substituteSlot s t) :
    ∀ c ∈ cases, KeptCase registry D.graphSources next ctx r c := by
  rcases checkReductionFromG_cases h with ⟨s, A, rfl, hg⟩ | ⟨t, l, rfl, hg⟩ | h
  · exact fun c hc => .inl (graphActionCases?_decomposition registry hg c hc)
  · exact fun c hc => .inr (.inr (.inr (.inl (graphPremiseCases?_imported hg c hc))))
  have d : (∀ c ∈ cases, Decomposed registry D.graphSources next ctx c) →
      ∀ c ∈ cases, KeptCase registry D.graphSources next ctx r c := fun hd c hc => .inl (hd c hc)
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          cases hu : checkKuUnionReduction registry D.unions next ctx t j with
          | some y =>
              rw [hu] at h
              cases h
              exact d (kuUnion_decomposition registry hu)
          | none =>
              rw [hu] at h
              exact d (kuGroup_decomposition registry h)
      | some x =>
          rw [hi] at h
          cases h
          exact d (kuImplicit_decomposition registry hi)
  | kuUnique t i j => exact d (kuUnique_decomposition registry h)
  | kdUnique t i j => exact d (kdUnique_decomposition registry h)
  | kdBeforeKu t i j => exact d (kdBeforeKu_decomposition registry h)
  | constructionNormal s =>
      have h' : checkConstructionNormalReduction registry _ _ next ctx s = some cases := h
      exact fun c hc => .inr (.inr (.inl ⟨rfl, constructionNormal_marked registry h' c hc⟩))
  | chainStep s k t l => exact d (chainStepR_decomposition registry h)
  | substitute x t pos => exact absurd rfl (hsub x t pos)
  | substituteSlot s t => exact absurd rfl (hslot s t)
  | solveFor l r x t =>
      simp only [checkReductionFromR] at h
      have h' : checkSolveForReduction registry next ctx l r x t = some cases := h
      exact fun c hc => .inr (.inl ⟨rfl, solveFor_replaced registry hr h' c hc⟩)
  | defVariants x t =>
      simp only [checkReductionFromR] at h
      have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
      exact fun c hc => .inr (.inl ⟨rfl, defVariants_replaced registry ht h' c hc⟩)
  | sortVariants c =>
      simp only [checkReductionFromR] at h
      have h' : checkSortVariantsReduction registry next ctx c = some cases := h
      exact fun c hc => .inr (.inl ⟨rfl, sortVariants_replaced registry ht h' c hc⟩)
  | variants l r =>
      simp only [checkReductionFromR] at h
      have h' : checkVariantsReduction registry next ctx l r = some cases := h
      exact d (variants_decomposition registry hr h')
  | splitGroupAtoms l r u v =>
      simp only [checkReductionFromR] at h
      have h' : checkSplitGroupAtomsReduction registry next ctx l r u v = some cases := h
      exact d (splitGroupAtoms_decomposition registry h')
  | nameTerm c =>
      simp only [checkReductionFromR] at h
      have h' : checkNameTermReduction registry next ctx c = some cases := h
      exact fun c hc => .inr (.inl ⟨rfl, nameTerm_replaced registry h' c hc⟩)
  | freshUnique n =>
      simp only [checkReductionFromR] at h; exact d (freshUnique_decomposition registry h)
  | openExistsAction φ =>
      simp only [checkReductionFromR] at h; exact d (openExistsAction_decomposition registry h)
  | decomposeFormula φ =>
      simp only [checkReductionFromR] at h; exact d (decomposeFormula_decomposition registry h)
  | rewriteObserved A src dst =>
      simp only [checkReductionFromR] at h; exact d (rewriteObserved_decomposition registry h)
  | decomposeTermEq l r =>
      simp only [checkReductionFromR] at h; exact d (decomposeTermEq_decomposition registry h)
  | openExistsFormula φ =>
      simp only [checkReductionFromR] at h; exact d (openExistsFormula_decomposition registry h)
  | chainUnique A n chain off =>
      simp only [checkReductionFromR] at h; exact d (chainUnique_decomposition registry h)
  | splitEq a b =>
      simp only [checkReductionFromR] at h; exact d (splitEq_decomposition registry h)
  | consumerCollide n chain off =>
      simp only [checkReductionFromR] at h; exact d (consumerCollide_decomposition registry h)
  | splitAtoms l r =>
      simp only [checkReductionFromR] at h; exact d (splitAtoms_decomposition registry h)
  | instantiate φ σ ρ =>
      simp only [checkReductionFromR] at h; exact d (instantiate_decomposition registry hr h)
  | openExistsMsg φ =>
      simp only [checkReductionFromR] at h; exact d (openExistsMsg_decomposition registry h)
  | splitNotBefore i j =>
      simp only [checkReductionFromR] at h; exact d (splitNotBefore_decomposition registry h)
  | injectiveEdge s k t l j =>
      simp only [checkReductionFromR] at h; exact d (injectiveEdge_decomposition registry h)
  | injectiveMono i l j l' p =>
      simp only [checkReductionFromR] at h; exact d (injectiveMono_decomposition registry h)
  | nodeEq s t =>
      simp only [checkReductionFromR] at h; exact d (nodeEq_decomposition registry h)
  | solvePremise t l =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact .withConstructionNormal (solvePremise_decomposition registry hcs c₀ hc₀) _ _
  | edgeUnique e₁ e₂ =>
      simp only [checkReductionFromR] at h; exact d (edgeUnique_decomposition registry h)
  | solveAction s A =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact .withConstructionNormal (solveAction_decomposition registry hcs c₀ hc₀) _ _
  | irreducibleEq l r p q =>
      simp only [checkReductionFromR] at h; exact d (irreducibleEq_decomposition registry h)

/-- **A case that puts constraints in front of the context keeps every split**, where it brings in
no metavariable of a recorded split. -/
theorem SplitsHeld.of_case {T : GTheory Sig} {next : Supply} {X ctx : Ctx Sig}
    {ps : List (Sig.GTermPattern × Sig.GTermPattern)} (h : SplitsHeld T ctx ps)
    (hmeta : RecordMetasKept ps ctx (next.case T X ctx).2) :
    SplitsHeld T (next.case T X ctx).2 ps :=
  h.of_subset (fun _ hc => List.mem_append_right _ hc) hmeta

/-! ## Along the search -/

/-- **A move the search may take at the leaf `l`**: one `acceptedMoves` offers, whether or not
the search would close the leaf at once, or a substitution of a round (`RoundMove`), as
`SearchReachable` steps take them. -/
def SearchMove (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (l : OpenLeaf Sig)
    (m : Reduction Sig × List (Supply × Ctx Sig)) : Prop :=
  m ∈ acceptedMoves registry D l.ctx l.memo l.next ∨ RoundMove registry l.next l.ctx m

/-- **What the moves take for the recorded splits that the proofs here do not prove**: a case of
a move the search takes brings in no metavariable of a recorded split that its context does not
have free, as the search takes the names of a case from its context and from its supply
(`fresh`); and the substitution of a definition, with the record rewritten as the bookkeeping
rewrites it (`splitPairSubst`), and a case of a replacement (`Replaced`), keep the recorded
splits; each at a leaf the search reaches from `ctx₀` whose recorded splits hold.  The other moves
keep them by the proofs here (`SearchReachable.splitsHeld`). -/
structure SplitMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx₀ : Ctx Sig) :
    Prop where
  /-- A case of a move brings in no metavariable of a recorded split its context does not have
  free. -/
  fresh : ∀ {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
    {c : Supply × Ctx Sig}, SearchReachable registry D ctx₀ l → SearchMove registry D l (r, cs) →
    c ∈ cs → RecordMetasKept l.memo.variantSplit l.ctx c.2
  /-- The substitution of `t` for `?x` keeps the recorded splits, each rewritten. -/
  substitute : ∀ {l : OpenLeaf Sig} {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat}
    {cs : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig},
    SearchReachable registry D ctx₀ l → SplitsHeld registry.theory l.ctx l.memo.variantSplit →
    SearchMove registry D l (.substitute x t pos, cs) → c ∈ cs →
    SplitsHeld registry.theory c.2
      (l.memo.variantSplit.filterMap (splitPairSubst? registry.theory x t))
  /-- A case of a reduction that replaces some of the context's equations and sort conditions
  keeps them. -/
  replace : ∀ {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
    {c : Supply × Ctx Sig},
    SearchReachable registry D ctx₀ l → SplitsHeld registry.theory l.ctx l.memo.variantSplit →
    SearchMove registry D l (r, cs) → c ∈ cs → r.isReplacement = true →
    SplitsHeld registry.theory c.2 l.memo.variantSplit

/-- **A case of a move the search takes keeps the recorded splits**, the record updated by the
move (`splitsAfter`): the split records its own case (`splitHeld_of_variants`) and puts it in
front of the context; a substitution and a replacement keep them by `SplitMoves`; the renaming of
a slot by `splitsHeld_substituteSlot`; every other case puts constraints in front of the context
(`checkReductionFromG_kept`). -/
theorem splitsHeld_case {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (ht : TableLaws registry) (H : SplitMoves registry D ctx₀) {l : OpenLeaf Sig}
    (hl : SearchReachable registry D ctx₀ l)
    (ih : SplitsHeld registry.theory l.ctx l.memo.variantSplit) {r : Reduction Sig}
    {cs : List (Supply × Ctx Sig)} (hmove : SearchMove registry D l (r, cs))
    (hds : r.dataPasses ShapeTest.scope = true) {c : Supply × Ctx Sig} (hc : c ∈ cs) :
    SplitsHeld registry.theory c.2 (splitsAfter registry.theory r l.memo.variantSplit) := by
  have hk := H.fresh hl hmove hc
  have hu : r.marksConstruction = false :=
    hmove.elim (fun h => SearchUnmarked.unm_of_mem_acceptedMoves h)
      (fun h => SearchUnmarked.unm_of_roundMove h)
  have hp : prunedCasesR registry D l.next l.ctx r = some cs :=
    hmove.elim (fun h => mem_acceptedMoves_pruned h) (fun h => h.pruned)
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hc' := (List.mem_filter.mp hc).1
  have kept : (∀ x t pos, r ≠ .substitute x t pos) → (∀ s t, r ≠ .substituteSlot s t) →
      SplitsHeld registry.theory c.2 l.memo.variantSplit := fun hsub hslot => by
    rcases checkReductionFromG_kept registry ht hds hcs hsub hslot c hc' with
      ⟨ps, rfl, -⟩ | ⟨hrep, -⟩ | ⟨hm, -⟩ | ⟨g, -, n, t, l', u, cs'', leaf, -, -, -, -, -, rfl⟩ |
      ⟨c₀, ⟨ps, hc₀, -⟩, syms, s, g, args, -, -, hcm⟩
    · exact ih.of_case hk
    · exact H.replace hl ih hmove hc hrep
    · rw [hu] at hm
      cases hm
    · exact ih.of_case hk
    · subst hc₀
      rw [hcm] at hk ⊢
      exact ih.of_subset (fun _ h => List.mem_append_right _ (List.mem_append_right _ h)) hk
  have hR : (∀ s A, r ≠ .solveAction s A) → (∀ t i, r ≠ .solvePremise t i) →
      checkReductionFromR registry D l.next l.ctx r = some cs' := fun ha hp => by
    rcases checkReductionFromG_cases hcs with ⟨s, A, he, -⟩ | ⟨t, i, he, -⟩ | h
    · exact absurd he (ha s A)
    · exact absurd he (hp t i)
    · exact h
  cases r
  case variants l₀ r₀ =>
    have h := hR (fun _ _ => nofun) (fun _ _ => nofun)
    simp only [checkReductionFromR] at h
    have h' : checkVariantsReduction registry l.next l.ctx l₀ r₀ = some cs' := h
    intro lr hlr
    rcases List.mem_cons.mp hlr with rfl | hlr
    · exact splitHeld_of_variants h' hc'
    · exact kept (fun _ _ _ => nofun) (fun _ _ => nofun) lr hlr
  case substitute x t pos => exact H.substitute hl ih hmove hc
  case substituteSlot s t =>
    have h := hR (fun _ _ => nofun) (fun _ _ => nofun)
    simp only [checkReductionFromR] at h
    have h' : checkSubstituteSlotReduction l.next l.ctx s t = some cs' := h
    obtain ⟨-, rfl⟩ := checkSubstituteSlotReduction_cases h'
    rw [List.mem_singleton.mp hc'] at hk ⊢
    exact splitsHeld_substituteSlot ih hk
  all_goals exact kept (fun _ _ _ => nofun) (fun _ _ => nofun)

/-- **Every recorded split holds at every leaf the search reaches** (`SplitsHeld`), where the
tables of variants have their laws, the search's moves supply no name with a prime, and the moves
take what `SplitMoves` says: the root records none, and each case of a move keeps them, the record
updated by the move (`splitsHeld_case`, `Memo.atCase_step_variantSplit`). -/
theorem SearchReachable.splitsHeld {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry) (hs : SearchNamesUnprimed registry D ctx₀)
    (H : SplitMoves registry D ctx₀) {l : OpenLeaf Sig}
    (hl : SearchReachable registry D ctx₀ l) :
    SplitsHeld registry.theory l.ctx l.memo.variantSplit := by
  induction hl with
  | root => exact fun _ h => nomatch h
  | step hl' hhead hk' ih =>
      have hd := dataChecked_of_mem_acceptedMoves hhead
      have hds := Reduction.dataPasses_scope hd.1 (hs _ _ _ _ (hl'.reached hs) hhead) hd.2
      show SplitsHeld _ _ (Memo.atCase _ _ _ _ _ _ _).variantSplit
      rw [Memo.atCase_step_variantSplit]
      exact splitsHeld_case ht H hl' ih (.inl hhead) hds (List.mem_of_getElem? hk')
  | substitute hl' hrm hk' ih =>
      show SplitsHeld _ _ (Memo.atCase _ _ _ _ _ _ _).variantSplit
      rw [Memo.atCase_step_variantSplit]
      exact splitsHeld_case ht H hl' ih (.inr hrm) (hrm.dataPasses _) (List.mem_of_getElem? hk')

end Tamalean.Core.Refutation.Search
