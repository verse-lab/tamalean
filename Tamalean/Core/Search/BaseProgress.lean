module

public import Tamalean.Core.Search.GroundProgress
public import Tamalean.Core.Search.BaseGroupProgress
import Tamalean.Core.Proof.Checker.DefVariantsSound
import Tamalean.Core.Search.Invariant.Shape
import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Proof.Matching.UnifySound
import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Search.EquationMoves
import Tamalean.Core.Proof.Checker.SubstituteSound

/-!
# Progress at the heads of a base: applications the leaf marks irreducible

The progress cases at the ground heads hand an equation at one of a base's heads to the base's
own progress cases (the hooks of `groundEquation_of_noMove`), such as Diffie–Hellman's `exp`,
`mult`, `inv`, `one` and `DH-neutral` under WireGuard's ground equation; what they do not answer
is the residual case `base` of the gap `CarrierGaps.equation` (`BaseEquation`, in
`Completeness.lean`).  This file answers the equations at those heads one side of which is an
application the leaf marks irreducible, at a symbol with a table of variants, as Diffie–Hellman's
split of `exp` marks its case that keeps the application (`MarkedSide`):

* against a term whose normal forms are never applications of that symbol (a name, an application
  of another argument-wise symbol), a closed term whose normal form has another head, or an
  application the leaf marks irreducible of another symbol, the closer of irreducible applications
  closes the leaf (`irreducibleClash`, `leafCloses_of_irreducibleSide`): `exp(?0, ?1) = <?2, ?3>`
  and `exp(?0, ?1) = DH-neutral` with `exp(?0, ?1)` irreducible;
* against an application of the same symbol that the leaf marks irreducible too, the search's
  decomposition of the two (`irreducibleEq`) is a move, or the leaf has every equation of their
  arguments, one of which fails and is smaller (`groundSameHead`):
  `exp(?0, ?1) = exp(?2, ?3)` with both irreducible, the two exponentiations that the two splits
  of an equation `exp(?0, ?1) = exp(?2, ?3)` leave in their last case.

It also answers a side that is an application of a symbol with a table that no irreducible pattern
of the leaf denotes: the search's split of the side by its variants is a move where the path has
not split it and each case that the arguments do not prune names something new or asks an
equation of an argument with a pattern of no metavariable that the leaf lacks
(`VariantSideLeft`, `variantSideLeft_of_noMove`): `exp(?0, ~1) = exp('g', ~2)`, neither marked,
and `exp(?0, ?1·?2) = exp('g', ~2)`, whose case with the exponent `one` asks `?1·?2 = one`.

Where the irreducible pattern of the leaf that the search reads first for a side
(`irreducibleCover`) denotes the side only modulo the theory, the case is the hook's own
(`CoveredModulo`).  These are cases the proof at the ground heads answers for a rule head's
application (`groundRuleSide`); for a base's head they read neither the rule's hidden name nor its
table, only that the symbol has one.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-- **A side `p` of an equation is an application the leaf marks irreducible, which the closers
or the decomposition of two irreducible applications read against the other side `q`**: an
irreducible pattern `f(is)` of the leaf, at a symbol with a table of variants at its arity,
resolves to `p` after the definitions, and `q` is a term whose normal forms are never applications
of `f` (`mayBeHeaded`: a name, an application of another symbol at which the carrier is
argument-wise), a closed term whose normal form has another head, or an application the leaf marks
irreducible (of another symbol, which the closer of irreducible applications reads; or of `f`,
which the search decomposes).  `exp(?0, ?1) = exp(?2, ?3)` with both irreducible, and
`exp(?0, ?1) = <?2, ?3>` with `exp(?0, ?1)` irreducible. -/
@[expose] def MarkedSide (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (p q : Sig.GTermPattern) :
    Prop :=
  ∃ f is, Constraint.irreducible (.func f is) ∈ ctx ∧ resolvedIn registry ctx (.func f is) = p ∧
    (variantsOf registry.theory f is.length).isSome = true ∧
    ((∀ atoms, mayBeHeaded registry.theory atoms f q = false) ∨
      (q.metas = [] ∧ headOf (registry.theory.normTerm (q.eval fun _ => .const "")) ≠ some f) ∨
      ∃ g js, Constraint.irreducible (.func g js) ∈ ctx ∧ resolvedIn registry ctx (.func g js) = q)

/-- A pattern denotes itself modulo the theory. -/
theorem sameValue_self (T : GTheory Sig) (p : Sig.GTermPattern) : sameValue T p p = true := by
  simp [sameValue]

/-- **The irreducible pattern the search reads for a side that an irreducible application of the
leaf is**: the search finds one (`irreducibleCover`), and it is the side after the definitions, or
it denotes the side only modulo the theory (`CoveredModulo`, which `hcovered` reads), at the
side's symbol and arity, which has a table.  The side is an open normal form (`hN`). -/
theorem markedCover {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {Res : Prop}
    (hcovered : ∀ s f is, CoveredModulo registry ctx s f is → Res)
    (hsh : Passes ShapeTest.scope ctx) {f : Sig.FunSym} {is : List Sig.GTermPattern}
    {p : Sig.GTermPattern} (hi : Constraint.irreducible (.func f is) ∈ ctx)
    (hip : resolvedIn registry ctx (.func f is) = p) (hpr : resolvedIn registry ctx p = p)
    (hN : normPat registry.theory p = p)
    (htab : (variantsOf registry.theory f is.length).isSome = true)
    (k : ∀ is', irreducibleCover registry.theory (irreducibles ctx)
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) p =
          some (.func f is') →
        resolvedIn registry ctx (.func f is') = p → is'.length = is.length → Res) : Res := by
  have hres := resolveN_ctxDefs_eq_resolvedIn registry ctx
  have hmap : ∀ {g : Sig.FunSym} {cs : List Sig.GTermPattern},
      resolvedIn registry ctx (.func g cs) = .func g (cs.map (resolvedIn registry ctx)) :=
    fun {g cs} => resolveN_func_map _ g cs
  -- the search finds a cover: the pattern `f(is)` is one
  have hmem : GTermPattern.func f is ∈ irreducibles ctx :=
    List.mem_filterMap.mpr ⟨_, hi, rfl⟩
  cases hcov : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) p with
  | none =>
      have := List.find?_eq_none.mp hcov _ hmem
      simp [hres, hip, hpr, sameValue_self] at this
  | some i =>
      obtain ⟨hi', h, is', rfl, hsv⟩ := of_irreducibleCover hcov
      rw [hres, hpr] at hsv
      -- the cover's head is the side's
      have hpf : p = .func f (is.map (resolvedIn registry ctx)) := by rw [← hip, hmap]
      have hh : h = f := by
        unfold sameValue at hsv
        rw [Bool.or_eq_true, Bool.and_eq_true] at hsv
        rcases hsv with hsv | ⟨hsv, -⟩
        · have := of_decide_eq_true hsv
          rw [hmap, hpf] at this
          exact (GTermPattern.func.inj this).1.symm
        · rw [hmap, hpf] at hsv
          simpa [patHead] using (of_decide_eq_true hsv).symm
      subst hh
      have hlen : is'.length = is.length := by
        rw [GTermPattern.length_of_scope (hsh _ hi'), GTermPattern.length_of_scope (hsh _ hi)]
      by_cases hex : resolvedIn registry ctx (.func h is') = p
      · exact k is' hcov hex hlen
      · exact hcovered p h is' ⟨hi', hpr, hsv, hex,
          fun hfix => hex (eq_of_sameValue_normPat hsv hN hfix).symm, by rw [hlen]; exact htab⟩

/-- **An equation that fails, one side of which is an application the leaf marks irreducible that
the closers or the decomposition read against the other (`MarkedSide`), has a move, is closed,
has a smaller equation that fails (`ih`), or has a side an irreducible pattern denotes only modulo
the theory** (`CoveredModulo`, which `hcovered` reads), at a leaf the leaf test leaves open, whose
equations that fail are between sides the definitions leave alone.  Against a term whose normal
forms are never applications of the side's symbol, a closed term of another head, or an
irreducible application of another symbol, the closer of irreducible applications closes the leaf
(`leafCloses_of_irreducibleSide`); against an irreducible application of the same symbol, the
search's decomposition of the two is a move, or a smaller equation of their arguments fails
(`groundSameHead`). -/
theorem baseMarkedSide {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B) {Res : Prop}
    (hcovered : ∀ s f is, CoveredModulo registry ctx s f is → Res)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false) (hsh : Passes ShapeTest.scope ctx)
    (hnorm : EqSidesNormal registry ctx) {l r : Sig.GTermPattern}
    (horient : Constraint.eqTerm l r ∈ readCtx ctx ∨ Constraint.eqTerm r l ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) l r = false)
    (hlr : resolvedIn registry ctx l = l) (hrr : resolvedIn registry ctx r = r)
    (ih : ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) <
        sizeOf l + sizeOf r → Res)
    (h : MarkedSide registry ctx l r) : Res := by
  obtain ⟨f, is, hi, hil, htab, hread⟩ := h
  -- the sides are open normal forms
  obtain ⟨hlN, hrN⟩ : normPat registry.theory l = l ∧ normPat registry.theory r = r := by
    rcases horient with h | h
    · exact hnorm _ _ h
    · exact (hnorm _ _ h).symm
  have hpairR : (l, r) ∈ ctxEqPairs registry.theory (readCtx ctx) ∨
      (r, l) ∈ ctxEqPairs registry.theory (readCtx ctx) :=
    horient.imp (mem_ctxEqPairs_of_mem _) (mem_ctxEqPairs_of_mem _)
  have hclose : ((∀ atoms, mayBeHeaded registry.theory atoms f r = false) ∨
      (r.metas = [] ∧
        headOf (registry.theory.normTerm (r.eval fun _ => .const "")) ≠ some f) ∨
      (∃ g js, Constraint.irreducible (.func g js) ∈ ctx ∧
        resolvedIn registry ctx (.func g js) = r ∧ g ≠ f)) → Res :=
    fun h => absurd (leafCloses_of_irreducibleSide hi hil hpairR hlr hrr h) (by rw [hlc]; simp)
  rcases hread with h | h | ⟨g, js, hj, hjr⟩
  · exact hclose (.inl h)
  · exact hclose (.inr (.inl h))
  by_cases hgf : g = f
  swap
  · exact hclose (.inr (.inr ⟨g, js, hj, hjr, hgf⟩))
  subst hgf
  have hvar : registry.theory.variants ≠ [] := fun h => by simp [variantsOf, h] at htab
  have hlen : js.length = is.length := by
    rw [GTermPattern.length_of_scope (hsh _ hj), GTermPattern.length_of_scope (hsh _ hi)]
  -- the irreducible patterns the search reads for the two sides are the sides, or the case is
  -- the hook's
  refine markedCover hcovered hsh hi hil hlr hlN htab fun is' hca hia hlis => ?_
  refine markedCover hcovered hsh hj hjr hrr hrN (by rw [hlen]; exact htab)
    fun js' hcb hjb hljs => ?_
  have hl' : is'.length = js'.length := by rw [hlis, hljs, hlen]
  rcases horient with ho | ho
  · exact groundSameHead hG hsh hm hvar (mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx ho))
      hne hca hcb hia hjb hl' ih
  · refine groundSameHead hG hsh hm hvar (mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx ho))
      (by rw [equated_comm]; exact hne) hcb hca hjb hia hl'.symm fun p q hp hq hs => ih p q hp hq ?_
    omega

/-! ## The split of an application no irreducible pattern denotes

An equation at one of a base's heads with a side that is an application of a symbol with a table,
that no irreducible pattern of the leaf denotes, is split by the variants of that side
(`variantEquationMoves`), as the ground heads' progress cases split a rule head's application
(`groundRuleSide`).  The split is a move where each case that the arguments do not prune names
something new (`variantCaseNews`, `progresses_variantCase`) or asks an equation of an argument
with a pattern of no metavariable that the leaf lacks (`progresses_variantClosedArg`): over
Diffie–Hellman, `exp(?0, ~1) = exp('g', ~2)`, neither side marked, where the cases of
`exp(?0, ~1)` mark it irreducible or say what `?0` is, and the cases that need `~1` to be `one`
are pruned; and `exp(?0, ?1·?2) = exp('g', ~2)`, whose case with the exponent `one` asks
`?1·?2 = one`. -/

/-- **A case that equates an argument with a pattern of no metavariable, an equation the leaf
lacks, adds a constraint the leaf lacks**: the case's equations of the arguments with its argument
patterns include that one, as the pattern is the same under every naming of the case's
metavariables.  Over Diffie–Hellman, the case of `exp(?0, ?1·?2)` where the exponent is `one` asks
`?1·?2 = one`. -/
theorem progresses_variantClosedArg {T : GTheory Sig} {k : Nat} {args : List Sig.GTermPattern}
    {side r : Sig.GTermPattern} {c : Variant Sig.toGTermSignature} {next : Supply} {ctx : Ctx Sig}
    {a q : Sig.GTermPattern} (haq : (a, q) ∈ args.zip c.args) (hq : q.metas = []) (hne : a ≠ q)
    (hnot : (Constraint.eqTerm a q).toNormal T ∉ readCtx ctx) :
    progresses ctx [variantBranch T k args side r c next ctx] (readCtx ctx) = true := by
  unfold variantBranch
  generalize variantSubst T k c.args args = θ
  have hqs : q.subst θ = q := GTermPattern.subst_eq_self_of q fun m hm => by simp [hq] at hm
  refine FormulaMoves.progresses_case (k := Constraint.eqTerm a q) ?_ rfl hnot
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  refine .inl (.inl (.inl ⟨(a, q), ⟨?_, ?_⟩, rfl⟩))
  · rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨(a, q), haq, by simp [hqs]⟩
  · simpa using hne

/-- **The split of a side `s` of an equation `s = o` by its variants is no move** (`variants s o`):
where `s` is an application of a symbol with a table `V`, that no irreducible pattern of the leaf
denotes (`irreducibleCover`), and that the path has not split against `o`
(`Memo.variantSplit`), a case of `V` that the arguments do not prune names nothing new
(`variantCaseNews`), and each equation it asks of an argument with a pattern of no metavariable
the leaf has already.  Not `exp(?0, ~1)` against `exp('g', ~2)` in a leaf that marks neither, nor
`exp(?0, ?1·?2)` against it in a leaf without `?1·?2 = one`. -/
@[expose] def VariantSideLeft (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (s o : Sig.GTermPattern) : Prop :=
  ∀ f as V, s = .func f as → variantsOf registry.theory f as.length = some V →
    irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx) s = none →
    (s, o) ∉ memo.variantSplit →
    ∃ c ∈ V.cases, variantPruned registry.theory
        (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          (atomMetas ctx)) as c = false ∧
      variantCaseNews registry.theory f as c = false ∧
      ∀ a q, (a, q) ∈ as.zip c.args → q.metas = [] → a ≠ q →
        (Constraint.eqTerm a q).toNormal registry.theory ∈ readCtx ctx

/-- **The search accepts the split of an equation `l = r` of the context by the variants of its
side `l`** (`variants l r`), where the definitions resolve `l` to `f(args)`, whose symbol has the
table `V`, and every case of `V` that the arguments do not prune adds what the leaf lacks, for
every supply of new metavariables above the context's and the arguments'.  At a rule head this is
`searchAccept_ruleSplit`. -/
theorem searchAccept_variantsSide {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {l r : Sig.GTermPattern} {f : Sig.FunSym}
    {args : List Sig.GTermPattern} {V : SymbolVariants Sig.toGTermSignature}
    (hpair : (l, r) ∈ ctxEqPairs registry.theory ctx ∨ (r, l) ∈ ctxEqPairs registry.theory ctx)
    (hl : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l =
      .func f args)
    (hV : variantsOf registry.theory f args.length = some V)
    (hp : ∀ c ∈ V.cases, variantPruned registry.theory
        (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          (atomMetas ctx)) args c = false →
      ∀ k, next.term ≤ k → (∀ y ∈ args.flatMap GTermPattern.metas, y.val < k) →
        progresses ctx [variantBranch registry.theory k args (.func f args) r c next ctx]
          (readCtx ctx) = true) :
    ∃ m, searchAccept registry D next ctx (.variants l r) = some m := by
  have hcond : (decide (l = r) || (ctxEqPairs registry.theory ctx).any
      (fun e => decide (e = (l, r)) || decide (e = (r, l)))) = true := by
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ?_))
    rcases hpair with hp | hp
    · exact ⟨_, hp, by simp⟩
    · exact ⟨_, hp, by simp⟩
  cases hcv : checkVariantsReduction registry next ctx l r with
  | none =>
      unfold checkVariantsReduction at hcv
      simp [hcond, hl, hV] at hcv
  | some cases =>
      refine AttackerMoves.accept_of_progress (cases := cases) hcv ?_
      intro c hc
      unfold checkVariantsReduction at hcv
      simp only [hcond, ↓reduceIte, hl, hV, Option.some.injEq] at hcv
      subst hcv
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hv, hpr⟩ := List.mem_filter.mp hv
      exact hp v hv (by simpa using hpr) _ (Nat.le_max_left _ _)
        (fun y hy => Nat.lt_of_lt_of_le (metaCeil_gt (List.mem_append_left _ hy))
          (Nat.le_max_right _ _))

/-- **Where the search has no move, the split of a side of an equation the leaf fails by its
variants is no move** (`VariantSideLeft`): the side resolves to itself, so its arguments'
metavariables have no definition; where no irreducible pattern of the leaf denotes it, the leaf
does not mark it irreducible; so the search proposes the split
(`variants_mem_variantEquationMoves`) where the path has not split it, and accepts it where every
case that the arguments do not prune names something new (`progresses_variantCase`) or asks an
equation of an argument with a pattern of no metavariable that the leaf lacks
(`progresses_variantClosedArg`, `searchAccept_variantsSide`). -/
theorem variantSideLeft_of_noMove {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hm : acceptedMoves registry D ctx memo next = [])
    (hsh : Passes ShapeTest.scope ctx) (hb : next.Bounds ctx) {s o : Sig.GTermPattern}
    (hin : Constraint.eqTerm s o ∈ readCtx ctx ∨ Constraint.eqTerm o s ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) s o = false)
    (hsr : resolvedIn registry ctx s = s) : VariantSideLeft registry ctx memo s o := by
  intro f as V hs hV hcov hmemo
  have hres := resolveN_ctxDefs_eq_resolvedIn registry ctx
  have hdefs := ctxDefs_readCtx registry.theory ctx
  have hpass := passes_of_eqTerm hsh hin
  have hpair : (s, o) ∈ ctxEqPairs registry.theory ctx ∨ (o, s) ∈ ctxEqPairs registry.theory ctx :=
    hin.imp (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))
      (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))
  -- no metavariable of the side has a definition: it resolves to itself
  have hsund : ∀ y ∈ s.metas, hasDef (ctxDefs registry.theory ctx) y = false := fun y hy => by
    rw [← hdefs]
    exact hasDef_eq_false_of_mem_resolveN (ctxDefs_acyclic _ _) s (by
      rw [show resolveN _ _ s = s from hsr]; exact hy)
  have hund : ∀ y ∈ as.flatMap GTermPattern.metas,
      hasDef (ctxDefs registry.theory ctx) y = false :=
    fun y hy => hsund y (by rw [hs]; simpa using hy)
  have hsr' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      s = .func f as := by rw [hres, hsr, hs]
  have hcov' : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) s =
        none := by
    rw [hres]; exact hcov
  have hnew : Constraint.irreducible (.func f as) ∉ readCtx ctx :=
    irreducible_not_mem_of_cover hsr' hcov'
  -- the search proposes the split
  have hmv : Reduction.variants s o ∈ variantEquationMoves registry ctx memo :=
    variants_mem_variantEquationMoves hpair (by rw [← hdefs]; exact hne) hsr' (by rw [hV]; rfl)
      hcov' hmemo (dataChecked_variants hpass.1 hpass.2)
  -- and accepts it where every case names something new or asks an equation the leaf lacks
  by_contra hno
  obtain ⟨_, hacc⟩ := searchAccept_variantsSide (D := D) (next := next) hpair hsr' hV
    fun c hc hpr k hk has => by
      cases hn : variantCaseNews registry.theory f as c with
      | true => exact progresses_variantCase hb hk has hund hnew hn
      | false =>
          have hall : ¬ ∀ a q, (a, q) ∈ as.zip c.args → q.metas = [] → a ≠ q →
              (Constraint.eqTerm a q).toNormal registry.theory ∈ readCtx ctx :=
            fun hall => hno ⟨c, hc, hpr, hn, hall⟩
          simp only [Classical.not_forall] at hall
          obtain ⟨a, q, haq, hq, hne, hnot⟩ := hall
          exact progresses_variantClosedArg haq hq hne hnot
  exact acceptedMoves_ne_nil_of_variantEquation hmv hacc hm


/-! ## A case whose equation the leaf has already

Where the leaf has every equation of an argument with a pattern of no metavariable that a case of
the split asks, the case adds nothing there (`VariantSideLeft`).  Where that pattern is a constant
in open normal form, the leaf's equation fails and is smaller than the equation of the side, so
the proof answers it first (`SmallerFails`): over Diffie–Hellman, `exp(?0, ?1·?2) = exp('g', ~2)`
with `?1·?2 = one` in the leaf.  What is left keeps only the other patterns (`VariantSideKept`);
on DH's and WireGuard's carriers every such pattern of a table is a constant in normal form
(`one`, `DH_neutral`), so nothing is left there. -/

/-- **A pattern is a constant in open normal form, without destructors**: `one`, `DH_neutral`. -/
@[expose] def normalConstant (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .func g [] => (GTermPattern.func g [] : Sig.GTermPattern).constructorOnly &&
      decide (normPat T (.func g []) = .func g [])
  | _ => false

/-- **What is left of the split of a side `s` of an equation `s = o` by its variants, where the
leaf fails no smaller equation** (`VariantSideLeft`, sharpened by `variantSideKept_of_left`): a
case that the arguments do not prune names nothing new, and each equation it asks of an argument
with a pattern of no metavariable the leaf has already, at a pattern that is no constant in open
normal form (`normalConstant`).  Not `exp(?0, ?1·?2)` against `exp('g', ~2)` with `?1·?2 = one`
in the leaf: `one` is such a constant. -/
@[expose] def VariantSideKept (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (s o : Sig.GTermPattern) : Prop :=
  ∀ f as V, s = .func f as → variantsOf registry.theory f as.length = some V →
    irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx) s = none →
    (s, o) ∉ memo.variantSplit →
    ∃ c ∈ V.cases, variantPruned registry.theory
        (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          (atomMetas ctx)) as c = false ∧
      variantCaseNews registry.theory f as c = false ∧
      ∀ a q, (a, q) ∈ as.zip c.args → q.metas = [] → a ≠ q →
        (Constraint.eqTerm a q).toNormal registry.theory ∈ readCtx ctx ∧
          normalConstant registry.theory q = false

/-- A pattern has a positive size. -/
theorem GTermPattern.sizeOf_pos (p : Sig.GTermPattern) : 0 < sizeOf p := by
  cases p <;> simp <;> omega

/-- **Where the leaf fails no smaller equation, what is left of the split of a side by its
variants keeps only patterns that are no constants in open normal form** (`VariantSideKept`):
where a case asks `a = q` with `q` such a constant and the leaf has the equation, the leaf has it
as the checker writes it, no larger (`eqTerm_of_toNormal_mem`, under `hsize`), and it fails: the
side and so its argument `a` are open normal forms (`EqSidesNormal`, `normPat_of_mem_args`), the
definitions leave both alone, and two different open normal forms are not equal open terms
(`normPat_eq_of_openEq`).  It is smaller than `s = o`: `a` is an argument of `s`, and `q` has the
size of a constant. -/
theorem variantSideKept_of_left {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig}
    (hsize : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern),
      t.constructorOnly = true →
        sizeOf ((normNodeTerm registry.theory t).subst θ) ≤ sizeOf (t.subst θ))
    (hsh : Passes ShapeTest.scope ctx) (hnorm : EqSidesNormal registry ctx)
    {s o : Sig.GTermPattern}
    (hin : Constraint.eqTerm s o ∈ readCtx ctx ∨ Constraint.eqTerm o s ∈ readCtx ctx)
    (hsr : resolvedIn registry ctx s = s) (hsm : ¬ SmallerFails registry ctx s o)
    (h : VariantSideLeft registry ctx memo s o) : VariantSideKept registry ctx memo s o := by
  intro f as V hs hV hcov hmemo
  obtain ⟨c, hc, hpr, hn, hall⟩ := h f as V hs hV hcov hmemo
  refine ⟨c, hc, hpr, hn, fun a q haq hq hne => ⟨hall a q haq hq hne, ?_⟩⟩
  cases hk : normalConstant registry.theory q with
  | false => rfl
  | true =>
  exfalso
  apply hsm
  -- `q` is a constant in open normal form
  obtain ⟨g, rfl, hqc, hqN⟩ : ∃ g, q = .func g [] ∧
      (GTermPattern.func g [] : Sig.GTermPattern).constructorOnly = true ∧
      normPat registry.theory (.func g []) = .func g [] := by
    cases q with
    | func g qs =>
        cases qs with
        | nil =>
            simp only [normalConstant, Bool.and_eq_true, decide_eq_true_eq] at hk
            exact ⟨g, rfl, hk.1, hk.2⟩
        | cons _ _ => simp [normalConstant] at hk
    | metaVar _ | fresh _ | const _ => simp [normalConstant] at hk
  subst hs
  have ha : a ∈ as := (List.of_mem_zip haq).1
  -- the side, and so its argument, are open normal forms the definitions leave alone
  have hsN : normPat registry.theory (.func f as) = .func f as := by
    rcases hin with h | h
    · exact (hnorm _ _ h).1
    · exact (hnorm _ _ h).2
  have haN := normPat_of_mem_args hsN ha
  have har := resolvedIn_of_mem_args hsr ha
  have hqr : resolvedIn registry ctx (.func g []) = .func g [] := by
    simp only [resolvedIn]
    rw [resolveN_func_map]
    rfl
  have haco : a.constructorOnly = true := by
    have hsco := GTermPattern.constructorOnly_of_scope (passes_of_eqTerm hsh hin).1
    simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hsco
    exact hsco.2 a ha
  -- the equation fails
  have hfail : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) a (.func g []) = false := by
    have hopen : openEq registry.theory a (.func g []) = false := by
      cases ho : openEq registry.theory a (.func g [])
      · rfl
      · have := normPat_eq_of_openEq ho
        rw [haN, hqN] at this
        exact absurd this hne
    simp only [resolvedIn] at har hqr
    simp only [equated, har, hqr, hopen, Bool.or_false, beq_eq_false_iff_ne, ne_eq]
    exact hne
  obtain ⟨a', b', hin', heq, hsa, hsb⟩ := eqTerm_of_toNormal_mem hsize haco hqc
    (hall a _ haq hq hne)
  refine ⟨a', b', hin', heq.trans hfail, ?_⟩
  rw [har] at hsa
  rw [hqr] at hsb
  have h₁ := List.sizeOf_lt_of_mem ha
  have h₂ := GTermPattern.sizeOf_pos o
  have hg : sizeOf g = 0 := by simp
  simp only [GTermPattern.func.sizeOf_spec, List.nil.sizeOf_spec] at hsb ⊢
  omega

end Tamalean.Core.Refutation.Search
