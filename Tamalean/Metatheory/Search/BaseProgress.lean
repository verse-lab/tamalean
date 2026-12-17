module

public import Tamalean.Metatheory.Search.GroundProgress
import Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import Tamalean.Metatheory.Search.Invariant.Shape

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

Where the irreducible pattern of the leaf that the search reads first for a side
(`irreducibleCover`) denotes the side only modulo the theory, the case is the hook's own
(`CoveredModulo`).  These are cases the proof at the ground heads answers for a rule head's
application (`groundRuleSide`); for a base's head they read neither the rule's hidden name nor its
table, only that the symbol has one.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A side `p` of an equation is an application the leaf marks irreducible, which the closers
or the decomposition of two irreducible applications read against the other side `q`**: an
irreducible pattern `f(is)` of the leaf, at a symbol with a table of variants at its arity,
resolves to `p` after the definitions, and `q` is a term whose normal forms are never applications
of `f` (`mayBeHeaded`: a name, an application of another symbol at which the carrier is
argument-wise), a closed term whose normal form has another head, or an application the leaf marks
irreducible (of another symbol, which the closer of irreducible applications reads; or of `f`,
which the search decomposes).  `exp(?0, ?1) = exp(?2, ?3)` with both irreducible, and
`exp(?0, ?1) = <?2, ?3>` with `exp(?0, ?1)` irreducible. -/
@[expose] def MarkedSide (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (p q : Sig.GTermPattern) :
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
theorem markedCover {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {Res : Prop}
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
          exact (GTerm.func.inj this).1.symm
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
theorem baseMarkedSide {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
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

end Tamalean.Metatheory.Refutation.Search
