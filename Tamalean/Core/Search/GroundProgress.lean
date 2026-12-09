module

public import Tamalean.Core.Search.EquationMoves
public import Tamalean.Core.Theory.DestructorLayerSound
public import Tamalean.Core.Search.Invariant.SplitRecords
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Proof.Checker.DefVariantsSound
import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Proof.Matching.UnifySound
import Tamalean.Core.Search.OccursStops
import Tamalean.Core.Search.Invariant.Unifiers
import Tamalean.Core.Proof.Constraints.AtomPartitionSound

/-!
# Progress at the heads of ground equations

A model with `builtins: signing` normalizes with a ground equation, `verify(sign(m, k), m, pk(k))
= true`, with its destructor equations (`RTheory.withDestructors`); WireGuard normalizes with
`verify(k, n, a, aead(k, n, p, a)) = true` over the Diffie–Hellman group.  Such a carrier does not
normalize argument-wise at the equation's head `verify` (a **rule head**) nor at its right-hand
side's head `true` (a **right-hand-side head**), nor, over a base with equations of its own, at
the base's own symbols (the **base's heads**, `exp`, `mult`, `inv`, `one`, `DH-neutral` for
Diffie–Hellman), so the progress cases of `SearchReachable.move_of_unsolved` that read "the
carrier is argument-wise at every constructor" (`TermFacts.argwise`) do not apply to equations
at those heads.  This file states the cases of equations at the ground heads for every carrier
with ground equations over any base, from what such a carrier gives (`GroundHeads`); the cases at
the base's heads are hooks, which the base's own progress cases answer, and which are vacuous
over a base without heads of its own, such as free constructors.  The progress statement reads
them (`equation_residual`, in `Completeness.lean`): the gap `CarrierGaps.equation` names only an
equation at one of the base's heads in every description of the carrier by ground equations over
a base, and the residual cases below (`EquationResidual`).  The sort conditions at the ground
heads, and the cases at the level of the check's failures, are in `GroundFailures.lean`.

* **an equation** that fails at a leaf without a move is answered by the base's progress cases,
  where a side is at one of the base's heads, or is a residual case (`groundEquation_of_noMove`,
  `GroundResidual`): `equation_of_noMove` leaves the equations at a head the carrier does not
  normalize argument-wise, and the metavariables equated with a term that has them below such a
  head.  At a rule head's application the search's split by its variants is a move
  (`ruleSplit_absurd`: every case adds what the leaf lacks), an irreducible application of the
  leaf meets the closer by heads (`leafCloses_of_irreducibleSide`), two of one rule head are
  decomposed (`groundSameHead`); a right-hand side's constant clashes with every other head
  outside the base (`groundRhsSide`); a metavariable inside a term below argument-wise heads and
  applications the leaf says are irreducible only, such as `?z = verify(?s, <?z, ?w>, pk(?k))`
  with `verify(…)` irreducible, meets the occurs check that looks inside such applications
  (`occursClash`, `leafCloses_of_occursPairIn`); where the check stops below the term's root at an
  application with a table, the search's split of it where it stands is a move where each case
  adds what the leaf lacks (`progresses_ruleSplit`, `progresses_variantCase`): in
  `?0 = <?1, exp(?0, ?3)>`, the split of `exp(?0, ?3)`.  What is left: a side the path split
  already, each of whose recorded cases lists an equation the leaf fails (`SplitFails`); and a
  metavariable inside a term at none of the
  base's heads that the search does not split, below a head that is neither argument-wise nor an
  application the leaf says is irreducible, where no such application below the root has a split
  that is a move, such as `inv(?0)` in `?0 = <?1, inv(?0)>`, which has no table.  These two cases
  (`GroundResidual.split`, `.occursUnmarked`) are gaps left open on equations at the ground heads.
  A third, a side an irreducible pattern denotes only modulo the theory (`CoveredModulo`), goes to
  a hook of its own: `Completeness.lean` reads it as a residual case of the normal-form conditions
  (`CoveredModulo.substitutedResidual`).

A normal-form condition the leaf does not meet is the third kind (`groundNormal_of_failure`, in
`GroundNormalForms.lean`, over a base without heads of its own).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm FormulaMoves AttackerMoves

variable {Sig : GProtocolSignature}

/-! ## What a carrier with ground equations gives -/

/-- **What the progress cases read of a carrier `T` with the ground equations `G` over a base whose
own heads are `B`**: argument-wise but at the destructors, the ground heads and the base's heads,
the rule heads' tables, tables elsewhere only at the base's heads, and nullary right-hand sides
that clash with every other head outside the base.  The base's heads are where the base itself
normalizes, such as Diffie–Hellman's `exp`, `mult`, `inv`, `one` and `DH-neutral`; a base of free
constructors has none (`B = fun _ => false`).  The progress cases at the ground heads hand an
equation or a sort condition at a base's head to the progress cases of the base (the hooks of
`groundEquation_of_noMove`, and of `sortsClosed_of_ground` in `GroundFailures.lean`).  The layer of a model's equations over a
base whose normalizing constructor makes no application heavier has it, with the base's heads its
symbols at which it is not argument-wise (`GroundHeads.of_addGround`), as the frontend builds it
for `builtins: signing` over free constructors and for WireGuard over Diffie–Hellman. -/
structure GroundHeads (T : GTheory Sig) (G : GroundRules Sig.toGTermSignature)
    (B : Sig.FunSym → Bool) : Prop where
  /-- The carrier normalizes argument-wise at every symbol but the destructors, the ground
  heads and the base's heads. -/
  argwise : ∀ f, Sig.isDestructor f = false → G.hasRule f = false → G.isRhsHead f = false →
    B f = false → T.argwise f = true
  /-- A rule's head is at the rule's arity, the carrier does not normalize argument-wise there,
  and its table is the rule's two variants (`GroundRules.ruleVariants`). -/
  ruleHead : ∀ r ∈ G.rules, T.argwise r.head = false ∧ Sig.funArity r.head = r.args.length ∧
    variantsOf T r.head r.args.length = some (GroundRules.ruleVariants r)
  /-- A rule's right-hand side is a nullary application. -/
  rhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c []
  /-- A right-hand-side head is nullary, has no rule, and its constant is its own normal form. -/
  rhsHead : ∀ c, G.isRhsHead c = true →
    Sig.funArity c = 0 ∧ G.hasRule c = false ∧ T.normTerm (.func c []) = .func c []
  /-- A rule's argument patterns have a metavariable that is none of them by itself (`k` in
  `verify(sign(m, k), m, pk(k))`): a split by the rule's variants names it anew, and the engine's
  reading of every instance of the pattern (`normNodeTerm`) keeps the new name.  The proof needs
  this clause, not the search: the new name gives the rule's case a constraint the leaf cannot
  have (`progresses_ruleSplit`).  A rule without such a metavariable, such as `eq(x, x) = true`,
  has a case that adds only an equation between the arguments (`b = a` for `eq(a, b)`) and one
  with the right-hand side, both of which the leaf may have already; the proof would then have to
  find the move at another equation of the leaf.  The ground equations of Tamarin's signing and
  revealing signing have such a metavariable: the key; WireGuard's has the plaintext. -/
  hidden : ∀ r ∈ G.rules, ∃ j : TermMetaId, ∃ a ∈ r.args, j ∈ a.metas ∧
    (∀ b ∈ r.args, b ≠ .metaVar j) ∧ ∀ (θ : TermMetaId → Sig.GTermPattern) (m : TermMetaId),
      θ j = .metaVar m → m ∈ (normNodeTerm T (a.subst θ)).metas
  /-- **Normalization makes no pattern without destructors larger**, under every instance of its
  metavariables (`normNodeTerm`): a ground rule replaces an application by a constant, and the
  base makes no application heavier (`Normalization.NoHeavier`).  The decompositions add their
  equations in normal form, and the induction over the size of an equation's sides reads the size
  of these (`equation_of_noMove`). -/
  size : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern), t.constructorOnly = true →
    sizeOf ((normNodeTerm T t).subst θ) ≤ sizeOf (t.subst θ)
  /-- A rule head's application to normal forms reduces only where the rule's argument patterns
  match them (`destrTop`). -/
  reduces : ∀ r ∈ G.rules, ∀ vs : List Sig.GTerm, (∀ v ∈ vs, T.normTerm v = v) →
    T.normTerm (.func r.head vs) ≠ .func r.head vs → ∃ θ, r.args.map (·.eval θ) = vs
  /-- A rule head's table says what the application is (`SymbolVariants.Sound`): the rule's case
  normalizes to the right-hand side, the other to the application itself. -/
  sound : ∀ r ∈ G.rules, (GroundRules.ruleVariants r).Sound T.normTerm
  /-- The carrier's tables are at rule heads and at the base's heads only. -/
  tables : ∀ f n V, variantsOf T f n = some V → G.hasRule f = true ∨ B f = true
  /-- A right-hand side's constant clashes with a name and with an application of another symbol
  that is neither a destructor, nor a rule head, nor one of the base's heads
  (`GTheory.clashTerm`), either way round. -/
  rhsClash : ∀ c, G.isRhsHead c = true → ∀ q : Sig.GTermPattern,
    ((∃ n, q = .fresh n) ∨ (∃ s, q = .const s) ∨ ∃ g qs, q = .func g qs ∧
      Sig.isDestructor g = false ∧ G.hasRule g = false ∧ B g = false ∧ g ≠ c) →
    T.clashTerm (.func c []) q = true ∧ T.clashTerm q (.func c []) = true

/-! ## The split by the variants of a rule head is a move -/

/-- **A split by variants, or a decomposition of irreducible applications, that the search
accepts is a move.** -/
theorem acceptedMoves_ne_nil_of_variantEquation {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hr : r ∈ variantEquationMoves registry ctx memo)
    (ha : searchAccept registry D next ctx r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] :=
  acceptedMoves_ne_nil_of_later (by simp [laterTierMoves, hr]) ha

/-- The definitions of a context are those of its expansion. -/
theorem ctxDefs_readCtx (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxDefs T (readCtx ctx) = ctxDefs T ctx :=
  ctxDefs_expand _ _

/-- **The search proposes the split of an equation that fails by the variants of a side**, an
application of a symbol with a table that no irreducible pattern of the context denotes, which the
path has not split yet, where the equation's sides apply no destructor and are at their arities.
The side is the first of the pair (`hside`) or the second. -/
theorem variants_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {l r : Sig.GTermPattern} {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (hpair : (l, r) ∈ ctxEqPairs registry.theory ctx ∨ (r, l) ∈ ctxEqPairs registry.theory ctx)
    (hne : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) l r = false)
    (hl : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l =
      .func f as)
    (htab : (variantsOf registry.theory f as.length).isSome = true)
    (hcov : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) l = none)
    (hmemo : (l, r) ∉ memo.variantSplit)
    (hdc : (Reduction.variants l r).dataChecked = true) :
    Reduction.variants l r ∈ variantEquationMoves registry ctx memo := by
  have hvar : registry.theory.variants.isEmpty = false := by
    cases hv : registry.theory.variants with
    | nil => simp [variantsOf, hv] at htab
    | cons _ _ => rfl
  have hne' : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) r l = false := by
    simp only [equated, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hne ⊢
    refine ⟨fun h => hne.1 h.symm, ?_⟩
    simp only [openEq, decide_eq_false_iff_not] at hne ⊢
    rw [Nat.max_comm]
    exact fun h => hne.2 h.symm
  unfold variantEquationMoves
  simp only [hvar, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ?_))
  rcases hpair with hp | hp
  · refine ⟨(l, r), List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hp, ?_⟩,
      List.mem_append_left _ ?_⟩
    · simpa [equated] using hne
    · simp [hl, htab, hcov, hmemo, hdc]
  · refine ⟨(r, l), List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hp, ?_⟩,
      List.mem_append_right _ ?_⟩
    · simpa [equated] using hne'
    · simp [hl, htab, hcov, hmemo, hdc]

/-- **A constraint with a metavariable from the supply on is not in the expansion** of a context
the supply bounds. -/
theorem not_mem_readCtx_of_meta {ctx : Ctx Sig} {next : Supply} (hb : next.Bounds ctx)
    {c : Constraint Sig} {m : TermMetaId} (hm : m ∈ c.termMetas) (hk : next.term ≤ m.val) :
    c ∉ readCtx ctx := fun hc => by
  have h₁ := le_ctxTermCeil_of_mem_expand hc hm
  have h₂ := hb.1
  omega

/-- A metavariable of an equation's right side is one of the equation's. -/
theorem mem_termMetas_eqTerm_right {a b : Sig.GTermPattern} {m : TermMetaId} (h : m ∈ b.metas) :
    m ∈ (Constraint.eqTerm a b).termMetas := by
  simp [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.termMetas, h]

/-- **A metavariable of a variant that is none of its argument patterns by itself is instantiated
anew** by a split (`variantSubst`). -/
theorem variantSubst_hidden (T : GTheory Sig) (k : Nat) {cargs args : List Sig.GTermPattern}
    {m : TermMetaId} (h : ∀ c ∈ cargs, c ≠ .metaVar m) :
    variantSubst T k cargs args m = .metaVar ⟨k + m.val⟩ := by
  unfold variantSubst
  rw [List.find?_eq_none.mpr]
  intro pa hpa
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  exact fun h₁ => absurd h₁ (h _ (List.of_mem_zip hpa).1)

/-- **A split by the variant of the application to `?0`, …, instantiates `?i` by the `i`-th
argument, or anew.** -/
theorem variantSubst_bare (T : GTheory Sig) (k : Nat) {args : List Sig.GTermPattern} {i : Nat}
    (hi : i < args.length) :
    variantSubst T k ((List.range args.length).map fun j => .metaVar ⟨j⟩) args ⟨i⟩ = args[i] ∨
      variantSubst T k ((List.range args.length).map fun j => .metaVar ⟨j⟩) args ⟨i⟩ =
        .metaVar ⟨k + i⟩ := by
  unfold variantSubst
  split
  · rename_i pa hf
    left
    have hpa := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hpa
    rw [List.getElem_zip] at hje
    subst hje
    simp only [List.getElem_map, List.getElem_range, GTermPattern.metaVar.injEq,
      TermMetaId.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    rfl
  · exact .inr rfl

/-- **The split of a rule head's application by its two variants: every case adds something the
leaf lacks**, from a supply that bounds the context.  The rule's case equates an argument with a
pattern that has the rule's hidden metavariable, named anew (`GroundHeads.hidden`); the normal
form's case says the application, at its arguments or at new metavariables, is irreducible, which
the leaf does not say where no irreducible pattern of it denotes the application (`hnew`). -/
theorem progresses_ruleSplit {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
    {G : GroundRules Sig.toGTermSignature} {B : Sig.FunSym → Bool}
    (hG : GroundHeads registry.theory G B)
    (hb : next.Bounds ctx) {r₀ : GRewriteRule Sig.toGTermSignature} (hr₀ : r₀ ∈ G.rules)
    {as : List Sig.GTermPattern} (hlen : as.length = r₀.args.length) {side r : Sig.GTermPattern}
    {k : Nat} (hk : next.term ≤ k) (has : ∀ x ∈ as.flatMap GTermPattern.metas, x.val < k)
    (hnew : Constraint.irreducible (.func r₀.head as) ∉ readCtx ctx)
    {v : Variant Sig.toGTermSignature} (hv : v ∈ (GroundRules.ruleVariants r₀).cases) :
    progresses ctx [variantBranch registry.theory k as side r v next ctx] (readCtx ctx) = true := by
  simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · -- the rule's case: an argument equated with a pattern that has the hidden metavariable
    obtain ⟨j, a, ha, hja, hbare, hkeep⟩ := hG.hidden r₀ hr₀
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hθ := variantSubst_hidden registry.theory k (args := as) hbare
    have hmem : (⟨k + j.val⟩ : TermMetaId) ∈ (r₀.args[i].subst
        (variantSubst registry.theory k r₀.args as)).metas :=
      mem_metas_subst_of_mem _ _ hja (by rw [hθ]; simp)
    have hia : i < as.length := hlen ▸ hi
    have hne : as[i] ≠ r₀.args[i].subst (variantSubst registry.theory k r₀.args as) := by
      intro h
      rw [← h] at hmem
      have := has _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hia, hmem⟩)
      simp at this
      omega
    refine progresses_case (k := Constraint.eqTerm as[i]
      (r₀.args[i].subst (variantSubst registry.theory k r₀.args as))) ?_ rfl
      (not_mem_readCtx_of_meta hb (m := ⟨k + j.val⟩) ?_ (by simp; omega))
    rotate_left
    · -- the new name survives normalization (`GroundHeads.hidden`)
      rcases Constraint.toNormal_eqTerm registry.theory as[i]
        (r₀.args[i].subst (variantSubst registry.theory k r₀.args as)) with e | e <;> rw [e]
      · exact mem_termMetas_eqTerm_right hmem
      · exact mem_termMetas_eqTerm_right (hkeep _ _ hθ)
    simp only [List.mem_append, List.mem_map, List.mem_filter]
    refine .inl (.inl (.inl ⟨(as[i], r₀.args[i].subst (variantSubst registry.theory k r₀.args as)),
      ⟨?_, by simpa using hne⟩, rfl⟩))
    have hz : i < (as.zip (r₀.args.map (·.subst (variantSubst registry.theory k r₀.args as)))).length := by
      simp [hia, hi]
    have := List.getElem_mem hz
    simpa [List.getElem_zip] using this
  · -- the normal form's case: the application is irreducible, at its arguments or anew
    generalize hθ : variantSubst registry.theory k ((List.range r₀.args.length).map
      fun i => GTermPattern.metaVar ⟨i⟩) as = θ
    refine progresses_case (k := Constraint.irreducible
      ((GroundRules.bareApp r₀.head r₀.args.length).subst θ)) ?_ rfl ?_
    · simp [hθ]
    · -- a normal-form condition is written as it is
      rw [Constraint.toNormal_irreducible]
      by_cases hf : ∃ i, ∃ hi : i < as.length, θ ⟨i⟩ = .metaVar ⟨k + i⟩
      · obtain ⟨i, hi, hθi⟩ := hf
        refine not_mem_readCtx_of_meta hb (m := ⟨k + i⟩) ?_ (by simp; omega)
        simp only [Constraint.termMetas, GroundRules.bareApp, GTermPattern.subst_func,
          GTermPattern.metas_func, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨_, ⟨_, ⟨i, hlen ▸ hi, rfl⟩, rfl⟩, by simp [GTermPattern.subst_metaVar, hθi]⟩
      · -- at its arguments: the application itself
        have hargs : (GroundRules.bareApp r₀.head r₀.args.length).subst θ = .func r₀.head as := by
          simp only [GroundRules.bareApp, GTermPattern.subst_func, List.map_map]
          congr 1
          refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
            GTermPattern.subst_metaVar]
          rcases variantSubst_bare registry.theory k h₂ with h | h
          · rw [← hθ, ← hlen, h]
          · exact absurd ⟨i, h₂, by rw [← hθ, ← hlen, h]⟩ hf
        rw [hargs]
        exact hnew

/-- An irreducible pattern of the expansion is one of the context. -/
theorem irreducible_mem_of_mem_readCtx {ctx : Ctx Sig} {p : Sig.GTermPattern}
    (h : Constraint.irreducible p ∈ readCtx ctx) : Constraint.irreducible p ∈ ctx := by
  rcases Ctx.mem_expand h with h | ⟨s, k, t, l, -, he⟩
  · exact h
  · cases he

/-- **No irreducible pattern of the context denotes the application**, where the search finds
none that does (`irreducibleCover`): the leaf does not say it is irreducible. -/
theorem irreducible_not_mem_of_cover {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {l : Sig.GTermPattern} {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (hl : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l =
      .func f as)
    (hcov : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) l =
        none) :
    Constraint.irreducible (.func f as) ∉ readCtx ctx := by
  intro h
  have hi : GTermPattern.func f as ∈ irreducibles ctx :=
    List.mem_filterMap.mpr ⟨_, irreducible_mem_of_mem_readCtx h, rfl⟩
  have := List.find?_eq_none.mp hcov _ hi
  have hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.func f as) = .func f as := by
    rw [← hl, resolveN_ctxDefs_resolveN]
  simp [hl, hres, sameValue] at this

/-- **The search accepts the split of an equation by the variants of a rule head's application**
`f(as)`, at its arity, from a supply that bounds the context, where the leaf does not say the
application is irreducible: each case adds something the leaf lacks (`progresses_ruleSplit`). -/
theorem searchAccept_ruleSplit {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B) (hb : next.Bounds ctx)
    {r₀ : GRewriteRule Sig.toGTermSignature} (hr₀ : r₀ ∈ G.rules) {l r : Sig.GTermPattern}
    {as : List Sig.GTermPattern}
    (hpair : (l, r) ∈ ctxEqPairs registry.theory ctx ∨ (r, l) ∈ ctxEqPairs registry.theory ctx)
    (hl : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l =
      .func r₀.head as)
    (hlen : as.length = r₀.args.length)
    (hnew : Constraint.irreducible (.func r₀.head as) ∉ readCtx ctx) :
    ∃ m, searchAccept registry D next ctx (.variants l r) = some m := by
  obtain ⟨-, -, htab⟩ := hG.ruleHead r₀ hr₀
  rw [← hlen] at htab
  have hcond : (decide (l = r) || (ctxEqPairs registry.theory ctx).any
      (fun e => decide (e = (l, r)) || decide (e = (r, l)))) = true := by
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ?_))
    rcases hpair with hp | hp
    · exact ⟨_, hp, by simp⟩
    · exact ⟨_, hp, by simp⟩
  cases hcv : checkVariantsReduction registry next ctx l r with
  | none =>
      unfold checkVariantsReduction at hcv
      simp [hcond, hl, htab] at hcv
  | some cases =>
      refine accept_of_progress (cases := cases) hcv ?_
      intro c hc
      unfold checkVariantsReduction at hcv
      simp only [hcond, ↓reduceIte, hl, htab, Option.some.injEq] at hcv
      subst hcv
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      exact progresses_ruleSplit hG hb hr₀ hlen (Nat.le_max_left _ _)
        (fun x hx => Nat.lt_of_lt_of_le (metaCeil_gt (List.mem_append_left _ hx))
          (Nat.le_max_right _ _)) hnew (List.mem_of_mem_filter hv)

/-! ## Closers at the ground heads -/

/-- **An equation of the leaf whose sides clash closes it** (`clashEquation`). -/
theorem leafCloses_of_clashTerm {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} (h : Constraint.eqTerm a b ∈ readCtx ctx)
    (hc : registry.theory.clashTerm a b = true) : leafCloses registry ctx = true := by
  have : clashEquation registry (readCtx ctx) = true :=
    List.any_eq_true.mpr ⟨_, h, by simpa [clashEqConstraint, Constraint.eqTerm] using hc⟩
  rw [leafCloses_eq]
  simp [this]

/-- **An irreducible application of `f` equated with a term whose normal forms are never
applications of `f` closes the leaf** (`irreducibleClash`): a name or an application of an
argument-wise symbol other than `f` (`mayBeHeaded`), a closed term whose normal form has another
head, or another irreducible application of another symbol. -/
theorem leafCloses_of_irreducibleSide {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {f : Sig.FunSym} {is : List Sig.GTermPattern} {l r : Sig.GTermPattern}
    (hi : Constraint.irreducible (.func f is) ∈ ctx)
    (hl : resolvedIn registry ctx (.func f is) = l)
    (hpair : (l, r) ∈ ctxEqPairs registry.theory (readCtx ctx) ∨
      (r, l) ∈ ctxEqPairs registry.theory (readCtx ctx))
    (hlr : resolvedIn registry ctx l = l) (hrr : resolvedIn registry ctx r = r)
    (hnever : (∀ atoms, mayBeHeaded registry.theory atoms f r = false) ∨
      (r.metas = [] ∧ headOf (registry.theory.normTerm (r.eval fun _ => .const "")) ≠ some f) ∨
      (∃ g js, Constraint.irreducible (.func g js) ∈ ctx ∧
        resolvedIn registry ctx (.func g js) = r ∧ g ≠ f)) :
    leafCloses registry ctx = true := by
  have happs : ∀ {g js}, Constraint.irreducible (.func g js) ∈ ctx →
      GTermPattern.func g js ∈ irreducibleApps (readCtx ctx) := fun h =>
    List.mem_filterMap.mpr ⟨_, Ctx.mem_expand_of_mem h rfl, rfl⟩
  have hmem := happs hi
  have hlf : l = .func f (is.map (resolvedIn registry ctx)) := by
    rw [← hl]
    exact resolveN_func_map _ f is
  have hclash : irreducibleClash registry (readCtx ctx) = true := by
    unfold irreducibleClash
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true,
      List.mem_map]
    refine ⟨List.ne_nil_of_mem hmem, l, ⟨_, hmem, hl⟩, ?_⟩
    rw [hlf]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine .inl (.inr ?_)
    have hrr' : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) r = r := hrr
    rcases hpair with hp | hp
    · refine ⟨_, List.mem_map.mpr ⟨_, hp, rfl⟩,
        .inl ⟨by simpa [resolvedIn] using hlr.trans hlf, ?_⟩⟩
      simp only [hrr']
      rcases hnever with h | ⟨h₁, h₂⟩ | ⟨g, js, hj, hjr, hgf⟩
      · exact .inl (.inl (by simp [h]))
      · exact .inr ⟨by simp [h₁], by simpa using h₂⟩
      · refine .inl (.inr ⟨r, List.mem_map.mpr ⟨_, happs hj, hjr⟩, ?_⟩)
        rw [← hjr, show resolvedIn registry ctx (.func g js) =
          .func g (js.map (resolvedIn registry ctx)) from resolveN_func_map _ g js]
        simp [hgf]
    · refine ⟨_, List.mem_map.mpr ⟨_, hp, rfl⟩,
        .inr ⟨by simpa [resolvedIn] using hlr.trans hlf, ?_⟩⟩
      simp only [hrr']
      rcases hnever with h | ⟨h₁, h₂⟩ | ⟨g, js, hj, hjr, hgf⟩
      · exact .inl (.inl (by simp [h]))
      · exact .inr ⟨by simp [h₁], by simpa using h₂⟩
      · refine .inl (.inr ⟨r, List.mem_map.mpr ⟨_, happs hj, hjr⟩, ?_⟩)
        rw [← hjr, show resolvedIn registry ctx (.func g js) =
          .func g (js.map (resolvedIn registry ctx)) from resolveN_func_map _ g js]
        simp [hgf]
  rw [leafCloses_eq]
  simp [hclash]

/-! ## Two irreducible applications of one head -/

/-- **`equated` is a congruence at every head**: two applications of one head and arity whose
arguments are `equated` one by one are.  Where every pair is one term after the definitions, so
are the applications; else the encodings of the applications at an offset above both normalize
alike, since normalizing an application reads the normal forms of its arguments only
(`GTheory.normFunc_congr`), and `openEq` does not depend on the offset (`openEq_iff_offset`). -/
theorem equated_func_congr {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} (f : Sig.FunSym)
    {as bs : List Sig.GTermPattern} (hl : as.length = bs.length)
    (h : ∀ x ∈ as.zip bs, equated registry defs (defs.length + 1) x.1 x.2 = true) :
    equated registry defs (defs.length + 1) (.func f as) (.func f bs) = true := by
  simp only [equated, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rw [resolveN_func_map _, resolveN_func_map _]
  by_cases hall : ∀ x ∈ as.zip bs,
      resolveN defs (defs.length + 1) x.1 = resolveN defs (defs.length + 1) x.2
  · exact .inl (by rw [map_eq_map_of_zip hl hall])
  refine .inr ?_
  generalize hoff : max (GTermPattern.func f (as.map (resolveN defs (defs.length + 1)))).freshCeil
    (GTermPattern.func f (bs.map (resolveN defs (defs.length + 1)))).freshCeil = off
  have hle : ∀ {cs : List Sig.GTermPattern} {c : Sig.GTermPattern}, c ∈ cs →
      (GTermPattern.func f cs).freshCeil ≤ off → c.freshCeil ≤ off := fun hc h =>
    Nat.le_trans (GTermPattern.freshCeil_le_of_mem hc) h
  rw [openEq_iff_offset registry.theory (hoff ▸ Nat.le_max_left _ _)
    (hoff ▸ Nat.le_max_right _ _)]
  simp only [GTermPattern.encodeMetas_func, List.map_map]
  apply registry.theory.normFunc_congr
  rw [List.map_map, List.map_map]
  have key : ∀ x ∈ as.zip bs,
      (registry.theory.normTerm ∘ GTermPattern.encodeMetas off ∘
        resolveN defs (defs.length + 1)) x.1 =
      (registry.theory.normTerm ∘ GTermPattern.encodeMetas off ∘
        resolveN defs (defs.length + 1)) x.2 := by
    intro x hx
    simp only [Function.comp_apply]
    rcases h x hx with he | ho
    · rw [he]
    · refine (openEq_iff_offset registry.theory ?_ ?_).mp ho
      · exact hle (List.mem_map.mpr ⟨x.1, (List.of_mem_zip hx).1, rfl⟩)
          (hoff ▸ Nat.le_max_left _ _)
      · exact hle (List.mem_map.mpr ⟨x.2, (List.of_mem_zip hx).2, rfl⟩)
          (hoff ▸ Nat.le_max_right _ _)
  exact map_eq_map_of_zip hl key

/-- **The search proposes the decomposition of an equation that fails whose sides two irreducible
applications of one symbol and arity denote** (`irreducibleEq`), the ones it finds
(`irreducibleCover`). -/
theorem irreducibleEq_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {l r : Sig.GTermPattern} {f : Sig.FunSym} {is js : List Sig.GTermPattern}
    (hpair : (l, r) ∈ ctxEqPairs registry.theory ctx)
    (hne : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) l r = false)
    (hvar : registry.theory.variants ≠ [])
    (hcl : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) l =
        some (.func f is))
    (hcr : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) r =
        some (.func f js))
    (hlen : is.length = js.length) :
    Reduction.irreducibleEq l r (.func f is) (.func f js) ∈
      variantEquationMoves registry ctx memo := by
  have hv : registry.theory.variants.isEmpty = false := by
    cases h : registry.theory.variants with
    | nil => exact absurd h hvar
    | cons _ _ => rfl
  unfold variantEquationMoves
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(l, r),
    List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hpair, by simpa [equated] using hne⟩, ?_⟩))
  simp [hcl, hcr, hlen]

/-- **The search accepts the decomposition of two irreducible applications of one symbol, or the
leaf has every equation of their arguments.** -/
theorem irreducibleEq_accept_or {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {l r : Sig.GTermPattern} {f : Sig.FunSym}
    {is js : List Sig.GTermPattern}
    (hpair : (l, r) ∈ ctxEqPairs registry.theory ctx)
    (hi : Constraint.irreducible (.func f is) ∈ ctx)
    (hj : Constraint.irreducible (.func f js) ∈ ctx) (hlen : is.length = js.length)
    (hsl : sameValue registry.theory
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        (.func f is)) = true)
    (hsr : sameValue registry.theory
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        (.func f js)) = true) :
    (∃ m, searchAccept registry D next ctx (.irreducibleEq l r (.func f is) (.func f js)) =
      some m) ∨ ∀ x ∈ is.zip js,
        (Constraint.eqTerm x.1 x.2).toNormal registry.theory ∈ readCtx ctx := by
  by_cases hall : ∀ x ∈ is.zip js,
      (Constraint.eqTerm x.1 x.2).toNormal registry.theory ∈ readCtx ctx
  · exact .inr hall
  left
  simp only [not_forall] at hall
  obtain ⟨x, hx, hxn⟩ := hall
  have hc : checkIrreducibleEqReduction registry next ctx l r (.func f is) (.func f js) =
      some [next.case registry.theory ((is.zip js).map fun e => Constraint.eqTerm e.1 e.2)
        ctx] := by
    unfold checkIrreducibleEqReduction
    have h₁ : (ctxEqPairs registry.theory ctx).any (fun e => decide (e = (l, r))) = true :=
      List.any_eq_true.mpr ⟨_, hpair, by simp⟩
    simp [h₁, hlen, hsl, hsr]
    exact ⟨hi, hj⟩
  refine accept_of_progress hc ?_
  intro c hc'
  rw [List.mem_singleton.mp hc']
  exact progresses_case (List.mem_map.mpr ⟨x, hx, rfl⟩) rfl hxn

/-! ## The cases of a split that add what no leaf has -/

/-- **The argument a split by variants instantiates the metavariable `?j` of a case with**, with no
new name (`variantSubst`): the first argument whose argument pattern in the case is `?j` by itself
and whose instance is a normal form under normal values (`evalNormal`). -/
@[expose] def variantArg (T : GTheory Sig) (cargs args : List Sig.GTermPattern) (j : TermMetaId) :
    Option Sig.GTermPattern :=
  ((cargs.zip args).find? fun pa => decide (pa.1 = .metaVar j) && evalNormal T pa.2).map (·.2)

/-- **The case `c` of the split of `f(args)` where it stands adds a constraint the leaf lacks**,
whatever the leaf, where no metavariable of `f(args)` has a definition and the leaf does not say
the application is irreducible (`progresses_variantCase`):
* a normal-form pattern of the case has a metavariable the split names anew (`variantArg` finds
  no argument for it): Diffie–Hellman's two cases of a tower of exponentiations, which name the
  base `exp(?0, ?1)` of the argument;
* or a normal-form pattern of the case is the application itself, as in the case that keeps it;
* or an argument is a metavariable `?x` that the case's argument pattern, as the split
  instantiates it, does not mention: the case equates `?x` with it, which the leaf's definitions
  would read as a definition of `?x` or of one of the pattern's metavariables
  (`mem_metas_of_ctxEqPairs`).  `exp(?0, ?3)`'s cases `?3 = one` and `?0 = DH-neutral`.
The rule's case of a rule head's table names the rule's hidden metavariable in an argument
instead, which the proof reads off the carrier (`GroundHeads.hidden`, `progresses_ruleSplit`). -/
@[expose] def variantCaseNews (T : GTheory Sig) (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (c : Variant Sig.toGTermSignature) : Bool :=
  c.normal.any (fun p => p.metas.any (fun j => (variantArg T c.args args j).isNone)
      || decide (p.subst (fun j => (variantArg T c.args args j).getD (.metaVar j)) =
        .func f args))
    || (args.zip c.args).any fun ap => match ap.1 with
      | .metaVar x => ap.2.metas.all fun j => match variantArg T c.args args j with
          | some a => !a.metas.contains x
          | none => true
      | _ => false

/-! ## The equations at the ground heads -/

/-- **An irreducible pattern of the leaf denotes the side `s` of an equation that fails only modulo
the theory**, at a rule head: the condition `irreducible f(is)` of the leaf, after the
definitions, has the side's value (`sameValue`) without being the side, so the search neither
splits the side again nor do the closers by heads, which compare patterns as they stand, read it.
The side is an open normal form, as every side of an equation of a leaf in normal form is
(`EqSidesNormal`), so the irreducible pattern after the definitions is not one
(`eq_of_sameValue_normPat`): two open normal forms equal modulo the theory are one pattern.  Its
head is the side's, a rule head, which has a table of variants (`GroundHeads.ruleHead`).  Example:
below `irreducible (verify(?0, ?1, pk(?2)))`, the definitions `?2 = exp(?3, ?4)` and
`?3 = exp(?5, inv(?4))` resolve `?2` to `exp(exp(?5, inv(?4)), ?4)`, whose open normal form is
`?5`.  The moves and closers at the ground heads hand it to a hook of its own
(`groundEquation_of_noMove`); where the search has no move, it is a residual case of the
normal-form conditions (`CoveredModulo.substitutedResidual`, in `Completeness.lean`): the
definitions in the example are not substituted as far as the search substitutes them. -/
structure CoveredModulo (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (s : Sig.GTermPattern)
    (f : Sig.FunSym) (is : List Sig.GTermPattern) : Prop where
  /-- The leaf marks the application irreducible. -/
  irreducible : Constraint.irreducible (.func f is) ∈ ctx
  /-- The definitions leave the side alone. -/
  side : resolvedIn registry ctx s = s
  /-- The application after the definitions has the side's value modulo the theory. -/
  same : sameValue registry.theory s (resolvedIn registry ctx (.func f is)) = true
  /-- It is not the side. -/
  ne : resolvedIn registry ctx (.func f is) ≠ s
  /-- It is no open normal form. -/
  unnormal : normPat registry.theory (resolvedIn registry ctx (.func f is)) ≠
    resolvedIn registry ctx (.func f is)
  /-- Its head has a table of variants at its arity. -/
  tabled : (variantsOf registry.theory f is.length).isSome = true

/-- **Every case of the recorded split of `l = r` lists an equation the leaf does not equate**: for
every case the record's split holds in (`SplitCase`), one of the equations it reads (`defs`, `eqs`)
fails at the leaf (`equated`).  Where every equation a case reads holds, the case says what `l` is:
an irreducible application the leaf marks (the table's identity case), or the rule's right-hand
side, which is `r` (a rule case); so the leaf would cover `l` or equate `l` with `r`
(`splitFails_of_leaf`, in `Completeness.lean`).  A record whose split holds in no case has it. -/
@[expose] def SplitFails (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (l r : Sig.GTermPattern) :
    Prop :=
  ∀ defs eqs f args v θ, SplitCase registry.theory ctx l r defs eqs f args v θ →
    ∃ g ∈ defs ++ eqs, equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) g.1 g.2 = false

/-- **What the progress statement proves where the leaf leaves a recorded split**: at an equation
of the leaf that fails, whose side is resolved, an application of the head of a ground rule of `G`
at the rule's arity, and covered by no irreducible pattern of the leaf, each case of the record's
split lists an equation that fails there (`SplitFails`, proved at the leaf by
`splitFails_of_leaf`). -/
@[expose] def SplitsFailAt (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (G : GroundRules Sig.toGTermSignature) : Prop :=
  ∀ {l r : Sig.GTermPattern},
    (Constraint.eqTerm l r ∈ readCtx ctx ∨ Constraint.eqTerm r l ∈ readCtx ctx) →
    equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) l r = false →
    resolvedIn registry ctx l = l →
    (∃ r₀ ∈ G.rules, ∃ as, l = .func r₀.head as ∧ as.length = r₀.args.length) →
    irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) l =
        none →
    SplitFails registry ctx l r

/-- **What the moves and closers at the ground heads leave**, at a leaf without a move, but a side
an irreducible pattern denotes only modulo the theory (`CoveredModulo`, a hook of its own): an
equation of the leaf that fails and is one of these.

* **`split`**: the search split the equation by the variants of its side `l` on the path already
  (`Memo.variantSplit`), so it does not split it again, and each case the record's split holds in
  lists an equation the leaf does not equate (`SplitFails`): a case whose equations all hold would
  cover the side by an irreducible application of the leaf (the table's identity case) or equate
  the sides (the rule's case, `splitFails_of_leaf`).  The leaf has the case the path took
  (`SplitsHeld`, at every leaf the search reaches, `SearchReachable.splitsHeld`); what is left is
  an equation that case reads and the leaf fails.
* **`occursUnmarked`**: a metavariable equated with a term `R` that has it inside, and that the
  search does not split: `R` is an application of a head without a table, or an irreducible
  pattern of the leaf denotes it.  The occurs check follows the metavariable below argument-wise
  heads and below applications the leaf marks irreducible (`occursClash`), so it closes the leaf
  where every head on the way to the metavariable is one of these (`groundOccurs`):
  `?z = verify(?s, <?z, ?w>, pk(?k))`, which `Accepted(<z, w>, z)` against a rule that logs
  `Accepted(m, verify(s, m, pk(k)))` leaves in the case of the irreducible `verify`, is no longer
  a residual case.  Below `R`'s root, where the check stops at an application with a table that
  no irreducible pattern of the leaf denotes and that the path has not split
  (`occursSplitTargets`), the search splits it where it stands, by its variants, and that split
  is a move where each case the arguments do not prune adds what the leaf lacks: at a rule head
  always (`progresses_ruleSplit`), elsewhere where the case names something new
  (`variantCaseNews`, `progresses_variantCase`).  So `?0 = <?1, exp(?0, ?3)>` is no longer a
  residual case either: the check stops at `exp(?0, ?3)` below the pair, and each of `exp`'s five
  cases names something new.  In a leaf the search reaches, the arguments of an application the
  leaf marks irreducible have no head but argument-wise ones (`Invariant.normalConditions`), so
  the check stops only at an application it reaches from the root through argument-wise heads.
  What is left is a metavariable below a head that is neither argument-wise nor an application
  the leaf marks irreducible, as it stands after the definitions, where every such application on
  the way below the root has no table, is denoted by an irreducible pattern of the leaf, was split
  on the path already, or has a case that names nothing new; and a root that an irreducible
  pattern of the leaf denotes only modulo the theory.  Example: `?0 = <?1, inv(?0)>`, where `inv`
  has no table.  Such an equation may have no solution all the same, but the proof would read
  what the head in between does to its arguments' normal forms. -/
inductive GroundResidual (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig) :
    Prop where
  | split (l r : Sig.GTermPattern) :
      ((l, r) ∈ ctxEqPairs registry.theory ctx ∨ (r, l) ∈ ctxEqPairs registry.theory ctx) →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) l r = false →
      (l, r) ∈ memo.variantSplit → SplitFails registry ctx l r →
      GroundResidual registry ctx memo
  | occursUnmarked (m : TermMetaId) (R : Sig.GTermPattern) :
      (Constraint.eqTerm (.metaVar m) R ∈ readCtx ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx ctx) →
      resolvedIn registry ctx R = R → R ≠ .metaVar m →
      occursPairIn registry.theory.argwise
        ((irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx)) (.metaVar m) R = false →
      (∀ f as, R = .func f as → (variantsOf registry.theory f as.length).isSome = true →
        (irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx) R).isSome =
          true) →
      (∀ t ∈ occursSplitTargets registry.theory.argwise
          ((irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx)) m R,
        ∀ g as V, t = .func g as → variantsOf registry.theory g as.length = some V →
          irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx) t =
            none →
          (∀ r, (t, r) ∉ memo.variantSplit) →
          ∃ c ∈ V.cases, variantPruned registry.theory (closeUnderDefs (ctxDefs registry.theory ctx)
              ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx)) as c = false ∧
            variantCaseNews registry.theory g as c = false) →
      GroundResidual registry ctx memo

/-- **The sides of the equations of a leaf are open normal forms** (`normPat`), as the sides of
every equation of a leaf in normal form the search reaches are (`eqSidesNormal_of_normal`, in
`Completeness.lean`). -/
@[expose] def EqSidesNormal (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Prop :=
  ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
    normPat registry.theory p = p ∧ normPat registry.theory q = q

/-- **Two open normal forms that denote the same value modulo the theory are one pattern**: their
open normal forms are equal (`normPat_eq_of_openEq`). -/
theorem eq_of_sameValue_normPat {T : GTheory Sig} {p q : Sig.GTermPattern}
    (h : sameValue T p q = true) (hp : normPat T p = p) (hq : normPat T q = q) : p = q := by
  unfold sameValue at h
  rw [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact of_decide_eq_true h
  · have := normPat_eq_of_openEq h
    rwa [hp, hq] at this

/-- The search's resolution of a context is the one of its expansion. -/
theorem resolveN_ctxDefs_eq_resolvedIn (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) =
      resolvedIn registry ctx := by
  funext x
  simp only [resolvedIn, ctxDefs_readCtx]

/-- The data of a split by variants between two patterns of the scope pass the search's tests. -/
theorem dataChecked_variants {l r : Sig.GTermPattern} (hl : l.passes ShapeTest.scope = true)
    (hr : r.passes ShapeTest.scope = true) : (Reduction.variants l r).dataChecked = true := by
  simp only [Reduction.dataChecked, Reduction.dataPasses, Bool.and_eq_true]
  exact ⟨⟨(GTermPattern.passes_noDestructor l).trans (GTermPattern.constructorOnly_of_scope hl),
      (GTermPattern.passes_noDestructor r).trans (GTermPattern.constructorOnly_of_scope hr)⟩,
    ⟨(GTermPattern.passes_wellFormed l).trans (GTermPattern.wellFormed_of_scope hl),
      (GTermPattern.passes_wellFormed r).trans (GTermPattern.wellFormed_of_scope hr)⟩⟩

/-- The two sides of an equation of the leaf pass the scope's tests. -/
theorem passes_of_eqTerm {ctx : Ctx Sig} (hsh : Passes ShapeTest.scope ctx)
    {l r : Sig.GTermPattern}
    (h : Constraint.eqTerm l r ∈ readCtx ctx ∨ Constraint.eqTerm r l ∈ readCtx ctx) :
    l.passes ShapeTest.scope = true ∧ r.passes ShapeTest.scope = true := by
  rcases h with h | h
  · have hw := hsh _ (eqTerm_mem_of_mem_readCtx h)
    simp only [Constraint.eqTerm, Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace,
      TraceFormula.passes, Bool.and_eq_true] at hw
    exact hw
  · have hw := hsh _ (eqTerm_mem_of_mem_readCtx h)
    simp only [Constraint.eqTerm, Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace,
      TraceFormula.passes, Bool.and_eq_true] at hw
    exact ⟨hw.2, hw.1⟩

/-- **The split by the variants of a rule head's application that the search proposes is a
move**: where no irreducible pattern of the leaf denotes the side and the path has not split it,
the search proposes it (`variants_mem_variantEquationMoves`) and accepts it
(`searchAccept_ruleSplit`). -/
theorem ruleSplit_absurd {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hb : next.Bounds ctx) {a b : Sig.GTermPattern}
    (hpair : (a, b) ∈ ctxEqPairs registry.theory ctx ∨ (b, a) ∈ ctxEqPairs registry.theory ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) a b = false)
    {r₁ : GRewriteRule Sig.toGTermSignature} (hr₁ : r₁ ∈ G.rules) {bs : List Sig.GTermPattern}
    (ha : resolvedIn registry ctx a = .func r₁.head bs) (hlen : bs.length = r₁.args.length)
    (hcov : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) a =
        none)
    (hmemo : (a, b) ∉ memo.variantSplit) (hdc : (Reduction.variants a b).dataChecked = true) :
    False := by
  have ha' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a =
      .func r₁.head bs := by
    rw [resolveN_ctxDefs_eq_resolvedIn]; exact ha
  have hne' : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) a b = false := by
    rw [← ctxDefs_readCtx]; exact hne
  obtain ⟨-, -, htab⟩ := hG.ruleHead r₁ hr₁
  have htab' : (variantsOf registry.theory r₁.head bs.length).isSome = true := by
    rw [hlen, htab]; rfl
  obtain ⟨m, hacc⟩ := searchAccept_ruleSplit (D := D) hG hb hr₁ hpair ha' hlen
    (irreducible_not_mem_of_cover ha' hcov)
  exact acceptedMoves_ne_nil_of_variantEquation
    (variants_mem_variantEquationMoves hpair hne' ha' htab' hcov hmemo hdc) hacc hm

/-- A pattern among the context's irreducible patterns has its normal-form condition there. -/
theorem irreducible_of_mem_irreducibles {ctx : Ctx Sig} {p : Sig.GTermPattern}
    (h : p ∈ irreducibles ctx) : Constraint.irreducible p ∈ ctx := by
  obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp h
  cases c <;> simp at hce
  subst hce
  exact hc

/-- What the search finds covering a side is an irreducible application of the context that
denotes it. -/
theorem of_irreducibleCover {T : GTheory Sig} {ctx : Ctx Sig}
    {res : Sig.GTermPattern → Sig.GTermPattern} {a i : Sig.GTermPattern}
    (h : irreducibleCover T (irreducibles ctx) res a = some i) :
    Constraint.irreducible i ∈ ctx ∧ ∃ f is, i = .func f is ∧ sameValue T (res a) (res i) = true := by
  refine ⟨irreducible_of_mem_irreducibles (List.mem_of_find?_eq_some h), ?_⟩
  have hp := List.find?_some h
  cases i with
  | func f is => exact ⟨f, is, rfl, by simpa using hp⟩
  | _ => simp at hp

/-- **An irreducible application that denotes a rule head's application only modulo the theory has
a table at its arity**: the two have one head (`sameValue`), whose arity is the rule's
(`GroundHeads.ruleHead`), at which it has the rule's table. -/
theorem tabled_of_sameValue {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {G : GroundRules Sig.toGTermSignature} {B : Sig.FunSym → Bool}
    (hG : GroundHeads registry.theory G B) (hsh : Passes ShapeTest.scope ctx)
    {r₀ : GRewriteRule Sig.toGTermSignature} (hr₀ : r₀ ∈ G.rules) {as : List Sig.GTermPattern}
    {h : Sig.FunSym} {is : List Sig.GTermPattern} (hi : Constraint.irreducible (.func h is) ∈ ctx)
    (hsv : sameValue registry.theory (.func r₀.head as) (resolvedIn registry ctx (.func h is)) =
      true)
    (hne : resolvedIn registry ctx (.func h is) ≠ .func r₀.head as) :
    (variantsOf registry.theory h is.length).isSome = true := by
  have hres : resolvedIn registry ctx (.func h is) =
      .func h (is.map (resolvedIn registry ctx)) := resolveN_func_map _ h is
  have hh : r₀.head = h := by
    unfold sameValue at hsv
    rw [Bool.or_eq_true, Bool.and_eq_true] at hsv
    rcases hsv with hsv | ⟨hsv, -⟩
    · exact absurd (of_decide_eq_true hsv).symm hne
    · rw [hres] at hsv
      simpa [patHead] using hsv
  subst hh
  obtain ⟨-, har, htab⟩ := hG.ruleHead r₀ hr₀
  rw [GTermPattern.length_of_scope (hsh _ hi), har, htab]
  rfl

/-- **Two irreducible applications of one symbol that the sides of an equation that fails are**:
the search's decomposition of them (`irreducibleEq`) is a move, or the leaf has every equation of
their arguments, one of which fails, and is smaller (`ih`): where none fails, the applications are
`equated`, by congruence (`equated_func_congr`), and so are the sides. -/
theorem groundSameHead {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {Res : Prop} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B)
    (hsh : Passes ShapeTest.scope ctx)
    (hm : acceptedMoves registry D ctx memo next = []) (hvar : registry.theory.variants ≠ [])
    {a b : Sig.GTermPattern} (hpair : (a, b) ∈ ctxEqPairs registry.theory ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) a b = false)
    {f : Sig.FunSym} {is js : List Sig.GTermPattern}
    (hca : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) a =
        some (.func f is))
    (hcb : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) b =
        some (.func f js))
    (hia : resolvedIn registry ctx (.func f is) = a)
    (hjb : resolvedIn registry ctx (.func f js) = b) (hlen : is.length = js.length)
    (ih : ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) <
        sizeOf a + sizeOf b → Res) : Res := by
  obtain ⟨hi, -, -, -, hsl⟩ := of_irreducibleCover hca
  obtain ⟨hj, -, -, -, hsr⟩ := of_irreducibleCover hcb
  have hne' : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) a b = false := by
    rw [← ctxDefs_readCtx]; exact hne
  rcases irreducibleEq_accept_or (D := D) (next := next) hpair hi hj hlen hsl hsr with
    ⟨m, hacc⟩ | hall
  · exact absurd hm (acceptedMoves_ne_nil_of_variantEquation
      (irreducibleEq_mem_variantEquationMoves hpair hne' hvar hca hcb hlen) hacc)
  · have hmap : ∀ {cs : List Sig.GTermPattern}, resolvedIn registry ctx (.func f cs) =
        .func f (cs.map (resolvedIn registry ctx)) := fun {cs} => resolveN_func_map _ f cs
    by_cases hfail : ∃ x ∈ is.zip js, equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) x.1 x.2 = false
    · obtain ⟨x, hx, hxf⟩ := hfail
      -- the leaf has the arguments' equation as the checker writes it: their patterns have no
      -- destructor, so it fails as theirs does and is no larger (`GroundHeads.size`)
      have hargs : ∀ {cs : List Sig.GTermPattern}, Constraint.irreducible (.func f cs) ∈ ctx →
          ∀ c ∈ cs, c.constructorOnly = true := fun {cs} hc c hcs => by
        have h0 : (GTermPattern.func f cs).passes ShapeTest.scope = true := hsh _ hc
        have := GTermPattern.constructorOnly_of_scope h0
        simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at this
        exact this.2 c hcs
      obtain ⟨a', b', hin', heq', hsa, hsb⟩ := eqTerm_of_toNormal_mem hG.size
        (hargs hi _ (List.of_mem_zip hx).1) (hargs hj _ (List.of_mem_zip hx).2) (hall x hx)
      refine ih a' b' hin' (heq'.trans hxf) ?_
      have h₁ : sizeOf (resolvedIn registry ctx x.1) < sizeOf a := by
        rw [← hia, hmap]
        exact sizeOf_lt_func (List.mem_map_of_mem (List.of_mem_zip hx).1)
      have h₂ : sizeOf (resolvedIn registry ctx x.2) < sizeOf b := by
        rw [← hjb, hmap]
        exact sizeOf_lt_func (List.mem_map_of_mem (List.of_mem_zip hx).2)
      omega
    · simp only [not_exists, not_and, Bool.not_eq_false] at hfail
      have hc := equated_func_congr (registry := registry) f hlen hfail
      have := equated_resolveN (registry := registry) (ctx := readCtx ctx) (.func f is) (.func f js)
      simp only [resolvedIn] at hia hjb
      rw [hia, hjb, hc] at this
      rw [this] at hne
      cases hne

/-- **An equation that fails, one side of which is an application of a rule head, has a move, is
closed, or is a residual case** (`GroundResidual`, which `hground` reads as the result `Res`, or
`CoveredModulo`, which `hcovered` reads), at a leaf the leaf test leaves open, whose equations
that fail are between sides the definitions leave alone, the other side no metavariable and at
none of the base's heads.  The search's split by the side's variants is a move unless an
irreducible pattern of the leaf denotes the side or the path split it (`ruleSplit_absurd`); one
that denotes it only modulo the theory is `CoveredModulo`.  Where an irreducible application is
the side, the closer by heads closes an other side that is a name, an application of an
argument-wise symbol, a constant of a right-hand side or an irreducible application of another
rule head (`leafCloses_of_irreducibleSide`); an other side at a rule head is split by its own
variants; two irreducible applications of one rule head are decomposed, or a smaller equation of
their arguments fails (`groundSameHead`, `ih`). -/
theorem groundRuleSide {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B) {Res : Prop}
    (hground : GroundResidual registry ctx memo → Res)
    (hcovered : ∀ s f is, CoveredModulo registry ctx s f is → Res)
    (hfails : SplitsFailAt registry ctx G)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false) (hsh : Passes ShapeTest.scope ctx)
    (hnorm : EqSidesNormal registry ctx)
    (hb : next.Bounds ctx) {l r : Sig.GTermPattern}
    (horient : Constraint.eqTerm l r ∈ readCtx ctx ∨ Constraint.eqTerm r l ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) l r = false)
    (hlr : resolvedIn registry ctx l = l) (hrr : resolvedIn registry ctx r = r)
    (hrm : ∀ m, r ≠ .metaVar m) (hrB : ∀ g bs, r = .func g bs → B g = false)
    {r₀ : GRewriteRule Sig.toGTermSignature} (hr₀ : r₀ ∈ G.rules)
    {as : List Sig.GTermPattern} (hl : l = .func r₀.head as)
    (ih : ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) <
        sizeOf l + sizeOf r → Res) :
    Res := by
  have hpass := passes_of_eqTerm hsh horient
  -- the sides are open normal forms
  obtain ⟨hlN, hrN⟩ : normPat registry.theory l = l ∧ normPat registry.theory r = r := by
    rcases horient with h | h
    · exact hnorm _ _ h
    · exact (hnorm _ _ h).symm
  have hres := resolveN_ctxDefs_eq_resolvedIn registry ctx
  have hpairE : (l, r) ∈ ctxEqPairs registry.theory ctx ∨ (r, l) ∈ ctxEqPairs registry.theory ctx :=
    horient.imp (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))
      (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))
  have hpairR : (l, r) ∈ ctxEqPairs registry.theory (readCtx ctx) ∨
      (r, l) ∈ ctxEqPairs registry.theory (readCtx ctx) :=
    horient.imp (mem_ctxEqPairs_of_mem _) (mem_ctxEqPairs_of_mem _)
  obtain ⟨hfarg, har, htab⟩ := hG.ruleHead r₀ hr₀
  have hvar : registry.theory.variants ≠ [] := fun h => by simp [variantsOf, h] at htab
  have hlen : as.length = r₀.args.length := by
    have := GTermPattern.length_of_scope (hl ▸ hpass.1)
    rw [this, har]
  have hclose : ((∀ atoms, mayBeHeaded registry.theory atoms r₀.head r = false) ∨
      (r.metas = [] ∧
        headOf (registry.theory.normTerm (r.eval fun _ => .const "")) ≠ some r₀.head) ∨
      (∃ g js, Constraint.irreducible (.func g js) ∈ ctx ∧
        resolvedIn registry ctx (.func g js) = r ∧ g ≠ r₀.head)) →
      ∀ {is}, Constraint.irreducible (.func r₀.head is) ∈ ctx →
        resolvedIn registry ctx (.func r₀.head is) = l → Res :=
    fun h _ hi hil => absurd (leafCloses_of_irreducibleSide hi hil hpairR hlr hrr h)
      (by rw [hlc]; simp)
  cases hcov : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) l with
  | none =>
      by_cases hmemo : (l, r) ∈ memo.variantSplit
      · exact hground (.split l r hpairE hne hmemo
          (hfails horient hne hlr ⟨r₀, hr₀, as, hl, hlen⟩ hcov))
      · exact (ruleSplit_absurd hG hm hb hpairE hne hr₀ (hlr.trans hl) hlen hcov hmemo
          (dataChecked_variants hpass.1 hpass.2)).elim
  | some i =>
      obtain ⟨hi, h, is, rfl, hsv⟩ := of_irreducibleCover hcov
      rw [hres, hlr] at hsv
      by_cases hil : resolvedIn registry ctx (.func h is) = l
      · have hh : h = r₀.head := by
          have := hil.trans hl
          rw [show resolvedIn registry ctx (.func h is) =
            .func h (is.map (resolvedIn registry ctx)) from resolveN_func_map _ h is] at this
          exact (GTermPattern.func.inj this).1
        subst hh
        cases r with
        | metaVar m => exact absurd rfl (hrm m)
        | fresh n => exact hclose (.inl fun _ => rfl) hi hil
        | const c => exact hclose (.inl fun _ => rfl) hi hil
        | func g bs =>
            have hco := GTermPattern.constructorOnly_of_scope hpass.2
            simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true,
              Bool.not_eq_true'] at hco
            have hgw := GTermPattern.length_of_scope hpass.2
            cases hgr : G.hasRule g with
            | false =>
                cases hgh : G.isRhsHead g with
                | false =>
                    have hga := hG.argwise g hco.1 hgr hgh (hrB g bs rfl)
                    have hgf : g ≠ r₀.head := fun e => by
                      rw [e, hfarg] at hga
                      cases hga
                    exact hclose (.inl fun atoms => by simp [mayBeHeaded, hga, hgf]) hi hil
                | true =>
                    obtain ⟨h0, -, hn⟩ := hG.rhsHead g hgh
                    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (hgw.trans h0)
                    subst hbs
                    have hgf : g ≠ r₀.head := fun e => by
                      rw [e, G.hasRule_of_mem hr₀] at hgr
                      cases hgr
                    exact hclose (.inr (.inl ⟨rfl, by simp [hn, headOf, hgf]⟩)) hi hil
            | true =>
                obtain ⟨r₁, hrf⟩ := G.hasRule_iff.mp hgr
                obtain ⟨hr₁m, hg⟩ := G.ruleFor_some hrf
                obtain ⟨-, har₁, -⟩ := hG.ruleHead r₁ hr₁m
                have hlen₁ : bs.length = r₁.args.length := by rw [hgw, ← hg, har₁]
                cases hcovr : irreducibleCover registry.theory (irreducibles ctx)
                    (resolveN (ctxDefs registry.theory ctx)
                      ((ctxDefs registry.theory ctx).length + 1)) (.func g bs) with
                | none =>
                    by_cases hmemo : (GTermPattern.func g bs, l) ∈ memo.variantSplit
                    · have hne' : equated registry (ctxDefs registry.theory (readCtx ctx))
                          ((ctxDefs registry.theory (readCtx ctx)).length + 1)
                          (GTermPattern.func g bs) l = false := by rw [equated_comm]; exact hne
                      exact hground (.split _ l hpairE.symm hne' hmemo
                        (hfails horient.symm hne' hrr ⟨r₁, hr₁m, bs, by rw [hg], hlen₁⟩
                          hcovr))
                    · exact (ruleSplit_absurd hG hm hb hpairE.symm
                        (by rw [equated_comm]; exact hne) hr₁m (by rw [hrr, hg]) hlen₁ hcovr
                        hmemo (dataChecked_variants hpass.2 hpass.1)).elim
                | some i' =>
                    obtain ⟨hi', h', js, rfl, hsv'⟩ := of_irreducibleCover hcovr
                    rw [hres, hrr] at hsv'
                    by_cases hir : resolvedIn registry ctx (.func h' js) = .func g bs
                    · have hh' : h' = g := by
                        have := hir
                        rw [show resolvedIn registry ctx (.func h' js) =
                          .func h' (js.map (resolvedIn registry ctx)) from
                            resolveN_func_map _ h' js] at this
                        exact (GTermPattern.func.inj this).1
                      subst hh'
                      by_cases hgf : h' = r₀.head
                      · -- two irreducible applications of one rule head
                        subst hgf
                        have hlis : is.length = as.length := by
                          have := hil.trans hl
                          rw [show resolvedIn registry ctx (.func r₀.head is) =
                            .func r₀.head (is.map (resolvedIn registry ctx)) from
                              resolveN_func_map _ r₀.head is] at this
                          simpa using congrArg List.length (GTermPattern.func.inj this).2
                        have hljs : js.length = bs.length := by
                          have := hir
                          rw [show resolvedIn registry ctx (.func r₀.head js) =
                            .func r₀.head (js.map (resolvedIn registry ctx)) from
                              resolveN_func_map _ r₀.head js] at this
                          simpa using congrArg List.length (GTermPattern.func.inj this).2
                        have hl' : is.length = js.length := by
                          rw [hlis, hljs, hlen, hgw, har]
                        rcases horient with ho | ho
                        · exact groundSameHead hG hsh hm hvar (mem_ctxEqPairs_of_mem _
                            (eqTerm_mem_of_mem_readCtx ho)) hne hcov hcovr hil hir hl' ih
                        · refine groundSameHead hG hsh hm hvar (mem_ctxEqPairs_of_mem _
                            (eqTerm_mem_of_mem_readCtx ho)) (by rw [equated_comm]; exact hne)
                            hcovr hcov hir hil hl'.symm fun p q hp hq hs => ih p q hp hq ?_
                          omega
                      · exact hclose (.inr (.inr ⟨_, js, hi', hir, hgf⟩)) hi hil
                    · exact hcovered _ _ _ ⟨hi', hrr, hsv', hir,
                        fun hfix => hir (eq_of_sameValue_normPat hsv' hrN hfix).symm,
                        tabled_of_sameValue hG hsh hr₁m hi' (by rw [hg]; exact hsv')
                          (by rw [hg]; exact hir)⟩
      · exact hcovered l _ _ ⟨hi, hlr, hsv, hil,
          fun hfix => hil (eq_of_sameValue_normPat hsv hlN hfix).symm,
          tabled_of_sameValue hG hsh hr₀ hi (by rw [← hl]; exact hsv) (by rw [← hl]; exact hil)⟩

/-- **An equation that fails, one side of which is the constant of a right-hand side, is closed
or is one at a rule head**, the other side at none of the base's heads: against a name, or an
application of another symbol that is no rule head, the two sides clash (`GroundHeads.rhsClash`,
`clashEquation`); against the constant itself it holds; against a rule head's application it is
that side's case (`groundRuleSide`). -/
theorem groundRhsSide {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B) {Res : Prop}
    (hground : GroundResidual registry ctx memo → Res)
    (hcovered : ∀ s f is, CoveredModulo registry ctx s f is → Res)
    (hfails : SplitsFailAt registry ctx G)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false) (hsh : Passes ShapeTest.scope ctx)
    (hnorm : EqSidesNormal registry ctx)
    (hb : next.Bounds ctx) {l r : Sig.GTermPattern}
    (horient : Constraint.eqTerm l r ∈ readCtx ctx ∨ Constraint.eqTerm r l ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) l r = false)
    (hlr : resolvedIn registry ctx l = l) (hrr : resolvedIn registry ctx r = r)
    (hrm : ∀ m, r ≠ .metaVar m) (hrB : ∀ g bs, r = .func g bs → B g = false)
    {c : Sig.FunSym} (hc : G.isRhsHead c = true) (hcB : B c = false)
    (hl : l = .func c [])
    (ih : ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) <
        sizeOf l + sizeOf r → Res) :
    Res := by
  have hpass := passes_of_eqTerm hsh horient
  have hclosed : ∀ q, ((∃ n, q = .fresh n) ∨ (∃ s, q = .const s) ∨ ∃ g qs, q = .func g qs ∧
      Sig.isDestructor g = false ∧ G.hasRule g = false ∧ B g = false ∧ g ≠ c) → r = q →
      Res := fun q hq hrq => by
    obtain ⟨h₁, h₂⟩ := hG.rhsClash c hc q hq
    subst hrq hl
    rcases horient with ho | ho
    · exact absurd (leafCloses_of_clashTerm ho h₁) (by rw [hlc]; simp)
    · exact absurd (leafCloses_of_clashTerm ho h₂) (by rw [hlc]; simp)
  cases r with
  | metaVar m => exact absurd rfl (hrm m)
  | fresh n => exact hclosed _ (.inl ⟨n, rfl⟩) rfl
  | const s => exact hclosed _ (.inr (.inl ⟨s, rfl⟩)) rfl
  | func g bs =>
      have hco := GTermPattern.constructorOnly_of_scope hpass.2
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_true'] at hco
      cases hgr : G.hasRule g with
      | true =>
          obtain ⟨r₁, hrf⟩ := G.hasRule_iff.mp hgr
          obtain ⟨hr₁m, hg⟩ := G.ruleFor_some hrf
          exact groundRuleSide hG hground hcovered hfails hm hlc hsh hnorm hb horient.symm
            (by rw [equated_comm]; exact hne) hrr hlr (by rw [hl]; intro m h; cases h)
            (fun g' bs' h => by rw [hl] at h; cases h; exact hcB) hr₁m (by rw [hg])
            fun p q hp hq hs => ih p q hp hq (by omega)
      | false =>
          by_cases hgc : g = c
          · subst hgc hl
            have hbs : bs = [] := List.eq_nil_of_length_eq_zero
              ((GTermPattern.length_of_scope hpass.2).trans (hG.rhsHead g hc).1)
            subst hbs
            simp [equated] at hne
          · exact hclosed _ (.inr (.inr ⟨g, bs, rfl, hco.1, hgr, hrB g bs rfl, hgc⟩)) rfl

/-- **An equation that fails, between sides the definitions leave alone and the checker does not
decompose, one of which has a head the carrier does not normalize argument-wise, neither at one of
the base's heads, has a move, is closed, or is a residual case**: that head is a ground head
(`GroundHeads.argwise`), a rule head's (`groundRuleSide`) or a right-hand side's
(`groundRhsSide`).  The step of `equation_of_noMove` over a carrier with ground equations, at the
equations the base's progress cases do not answer. -/
theorem groundStep {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B) {Res : Prop}
    (hground : GroundResidual registry ctx memo → Res)
    (hcovered : ∀ s f is, CoveredModulo registry ctx s f is → Res)
    (hfails : SplitsFailAt registry ctx G)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false) (hsh : Passes ShapeTest.scope ctx)
    (hnorm : EqSidesNormal registry ctx)
    (hb : next.Bounds ctx) (n : Nat)
    (ih : ∀ k < n, ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) ≤ k → Res)
    {p q : Sig.GTermPattern} (hp : Constraint.eqTerm p q ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false)
    (hpr : resolvedIn registry ctx p = p) (hqr : resolvedIn registry ctx q = q)
    (hcs : checkDecomposeTermEqReduction registry next ctx p q = none)
    (hside : ∃ f as, (p = .func f as ∨ q = .func f as) ∧ registry.theory.argwise f = false)
    (hnB : ∀ f as, (p = .func f as ∨ q = .func f as) → B f = false)
    (hn : sizeOf p + sizeOf q ≤ n) : Res := by
  obtain ⟨hpm, hqm⟩ := not_metaVar_of_undecomposed hp hpr hqr hcs
  have hpass := passes_of_eqTerm hsh (.inl hp)
  have ih' : ∀ p' q', Constraint.eqTerm p' q' ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p' q' = false →
      sizeOf (resolvedIn registry ctx p') + sizeOf (resolvedIn registry ctx q') <
        sizeOf p + sizeOf q → Res :=
    fun p' q' h₁ h₂ h₃ => ih _ (by omega) p' q' h₁ h₂ le_rfl
  obtain ⟨f, as, hside, hf⟩ := hside
  have hfB : B f = false := hnB f as hside
  -- the side's head is a ground head: a rule's, or a right-hand side's
  have hground' : ∀ {x : Sig.GTermPattern}, x = .func f as → x.passes ShapeTest.scope = true →
      (∃ r₀ ∈ G.rules, r₀.head = f) ∨ (G.isRhsHead f = true ∧ as = []) := by
    intro x hx hxp
    subst hx
    have hco := GTermPattern.constructorOnly_of_scope hxp
    simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_true'] at hco
    cases hgr : G.hasRule f with
    | true =>
        obtain ⟨r₀, hrf⟩ := G.hasRule_iff.mp hgr
        exact .inl ⟨r₀, G.ruleFor_some hrf⟩
    | false =>
        cases hrh : G.isRhsHead f with
        | false =>
            rw [hG.argwise f hco.1 hgr hrh hfB] at hf
            cases hf
        | true =>
            exact .inr ⟨rfl, List.eq_nil_of_length_eq_zero
              ((GTermPattern.length_of_scope hxp).trans (hG.rhsHead f hrh).1)⟩
  rcases hside with rfl | rfl
  · have hqB : ∀ g bs, q = .func g bs → B g = false := fun g bs h => hnB g bs (.inr h)
    rcases hground' rfl hpass.1 with ⟨r₀, hr₀, hrf⟩ | ⟨hrh, rfl⟩
    · exact groundRuleSide hG hground hcovered hfails hm hlc hsh hnorm hb (.inl hp) hne hpr hqr
        hqm hqB
        hr₀ (by rw [hrf]) ih'
    · exact groundRhsSide hG hground hcovered hfails hm hlc hsh hnorm hb (.inl hp) hne hpr hqr
        hqm hqB
        hrh hfB rfl ih'
  · have hne' := (equated_comm _ _ _ _ _).symm.trans hne
    have hpB : ∀ g bs, p = .func g bs → B g = false := fun g bs h => hnB g bs (.inl h)
    have ih'' : ∀ p' q', Constraint.eqTerm p' q' ∈ readCtx ctx →
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p' q' = false →
        sizeOf (resolvedIn registry ctx p') + sizeOf (resolvedIn registry ctx q') <
          sizeOf (GTermPattern.func f as) + sizeOf p → Res :=
      fun p' q' h₁ h₂ h₃ => ih' p' q' h₁ h₂ (by omega)
    rcases hground' rfl hpass.2 with ⟨r₀, hr₀, hrf⟩ | ⟨hrh, rfl⟩
    · exact groundRuleSide hG hground hcovered hfails hm hlc hsh hnorm hb (.inr hp) hne' hqr hpr
        hpm hpB
        hr₀ (by rw [hrf]) ih''
    · exact groundRhsSide hG hground hcovered hfails hm hlc hsh hnorm hb (.inr hp) hne' hqr hpr
        hpm hpB
        hrh hfB rfl ih''

/-- **A metavariable equated with a term that has it inside, below argument-wise heads and
applications the leaf marks irreducible only, closes the leaf** (`occursClash`), where the two
sides resolve to themselves: the closer reads the leaf's irreducible applications after the
definitions (`irreducibleApps`), and either orientation of the equation. -/
theorem leafCloses_of_occursPairIn {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {m : TermMetaId} {R : Sig.GTermPattern}
    (hin : Constraint.eqTerm (.metaVar m) R ∈ readCtx ctx ∨
      Constraint.eqTerm R (.metaVar m) ∈ readCtx ctx)
    (hmr : resolvedIn registry ctx (.metaVar m) = .metaVar m)
    (hRr : resolvedIn registry ctx R = R)
    (h : occursPairIn registry.theory.argwise
      ((irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx)) (.metaVar m) R = true) :
    leafCloses registry ctx = true := by
  obtain ⟨f, as, rfl⟩ : ∃ f as, R = .func f as := by
    cases R with
    | func f as => exact ⟨f, as, rfl⟩
    | _ => simp [occursPairIn] at h
  have hs : occursClash registry (readCtx ctx) = true := by
    unfold occursClash
    generalize hF : List.filter _ (ctxEqPairs registry.theory (readCtx ctx)) = F
    obtain ⟨a, b, hpair, hab⟩ : ∃ a b, (a, b) ∈ F ∧
        occursPairIn registry.theory.argwise
          ((irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx))
          (resolvedIn registry ctx a) (resolvedIn registry ctx b) = true := by
      rw [← hF]
      rcases hin with hin | hin
      · refine ⟨_, _, List.mem_filter.mpr ⟨mem_ctxEqPairs_of_mem _ hin, rfl⟩, ?_⟩
        rw [hmr, hRr]
        exact h
      · refine ⟨_, _, List.mem_filter.mpr ⟨mem_ctxEqPairs_of_mem _ hin, rfl⟩, ?_⟩
        rw [hmr, hRr]
        simpa [occursPairIn] using h
    simp only [Bool.and_eq_true]
    refine ⟨?_, List.any_eq_true.mpr ⟨(a, b), hpair, hab⟩⟩
    cases F with
    | nil => cases hpair
    | cons _ _ => rfl
  rw [leafCloses_eq]
  simp [hs]

/-! ## The split of an application where the occurs check stops -/

/-- `variantSubst` instantiates a metavariable with the argument `variantArg` finds, or anew. -/
theorem variantSubst_eq_getD (T : GTheory Sig) (k : Nat) (cargs args : List Sig.GTermPattern)
    (j : TermMetaId) :
    variantSubst T k cargs args j = (variantArg T cargs args j).getD (.metaVar ⟨k + j.val⟩) := by
  unfold variantSubst variantArg
  split <;> rename_i h <;> simp [h]

/-- The argument `variantArg` finds is one of the arguments. -/
theorem variantArg_mem {T : GTheory Sig} {cargs args : List Sig.GTermPattern} {j : TermMetaId}
    {a : Sig.GTermPattern} (h : variantArg T cargs args j = some a) : a ∈ args := by
  unfold variantArg at h
  obtain ⟨pa, hpa, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (List.of_mem_zip (List.mem_of_find?_eq_some hpa)).2

/-- **A case that names something new adds a constraint the leaf lacks** (`variantCaseNews`), for
a supply that bounds the context and new metavariables from `k` on, above the arguments' own,
where no metavariable of the arguments has a definition and the leaf does not say the application
is irreducible: a normal-form condition on a new name; the condition on the application itself;
or the equation of an argument `?x` with a pattern that does not mention it, which the leaf's
definitions would have read (`mem_metas_of_ctxEqPairs`), had the leaf it. -/
theorem progresses_variantCase {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
    (hb : next.Bounds ctx) {f : Sig.FunSym} {args : List Sig.GTermPattern}
    {side r : Sig.GTermPattern} {k : Nat} (hk : next.term ≤ k)
    (hargs : ∀ y ∈ args.flatMap GTermPattern.metas, y.val < k)
    (hund : ∀ y ∈ args.flatMap GTermPattern.metas,
      hasDef (ctxDefs registry.theory ctx) y = false)
    (hnew : Constraint.irreducible (.func f args) ∉ readCtx ctx)
    {c : Variant Sig.toGTermSignature} (hc : variantCaseNews registry.theory f args c = true) :
    progresses ctx [variantBranch registry.theory k args side r c next ctx] (readCtx ctx) =
      true := by
  have hθ := variantSubst_eq_getD registry.theory k c.args args
  unfold variantBranch
  generalize variantSubst registry.theory k c.args args = θ at hθ ⊢
  -- a metavariable of the case that `variantArg` finds no argument for is named anew
  have hfresh : ∀ (p : Sig.GTermPattern) (j : TermMetaId), j ∈ p.metas →
      variantArg registry.theory c.args args j = none →
        (⟨k + j.val⟩ : TermMetaId) ∈ (p.subst θ).metas :=
    fun p j hj hn => mem_metas_subst_of_mem θ p hj (by rw [hθ, hn]; simp)
  -- every other metavariable of an instantiated pattern is an argument's
  have hold : ∀ (p : Sig.GTermPattern) (y : TermMetaId), y ∈ (p.subst θ).metas → y.val < k →
      y ∈ args.flatMap GTermPattern.metas := by
    intro p y hy hyk
    obtain ⟨j, -, hyj⟩ := GTermPatternRename.mem_metas_subst θ p hy
    rw [hθ] at hyj
    cases ha : variantArg registry.theory c.args args j with
    | none =>
        rw [ha] at hyj
        simp only [Option.getD_none, GTermPattern.metas_metaVar, List.mem_singleton] at hyj
        subst hyj
        simp only at hyk
        omega
    | some a =>
        rw [ha, Option.getD_some] at hyj
        exact List.mem_flatMap.mpr ⟨a, variantArg_mem ha, hyj⟩
  unfold variantCaseNews at hc
  rcases Bool.or_eq_true_iff.mp hc with hn | ha
  · -- a normal-form pattern: a new name, or the application itself
    obtain ⟨p, hp, hpn⟩ := List.any_eq_true.mp hn
    refine progresses_case (k := Constraint.irreducible (p.subst θ))
      (by simp only [List.mem_append, List.mem_map]; exact .inl (.inr ⟨p, hp, rfl⟩)) rfl ?_
    rw [Constraint.toNormal_irreducible]
    by_cases hj : ∃ j ∈ p.metas, variantArg registry.theory c.args args j = none
    · obtain ⟨j, hjp, hjn⟩ := hj
      exact not_mem_readCtx_of_meta hb (m := ⟨k + j.val⟩)
        (by simpa [Constraint.termMetas] using hfresh p j hjp hjn) (by simp only; omega)
    · have hsub : p.subst θ = .func f args := by
        rcases Bool.or_eq_true_iff.mp hpn with h₁ | h₂
        · obtain ⟨j, hjp, hjn⟩ := List.any_eq_true.mp h₁
          exact absurd ⟨j, hjp, Option.isNone_iff_eq_none.mp hjn⟩ hj
        · rw [← of_decide_eq_true h₂]
          refine GTermPattern.subst_congr p fun j hjp => ?_
          rw [hθ]
          cases ha : variantArg registry.theory c.args args j with
          | none => exact absurd ⟨j, hjp, ha⟩ hj
          | some a => rfl
      rw [hsub]
      exact hnew
  · -- an argument `?x` the instantiated pattern does not mention
    obtain ⟨⟨a, q⟩, haq, hx⟩ := List.any_eq_true.mp ha
    cases a with
    | fresh _ | const _ | func _ _ => simp at hx
    | metaVar x =>
    simp only [List.all_eq_true] at hx
    have hxa : x ∈ args.flatMap GTermPattern.metas :=
      List.mem_flatMap.mpr ⟨_, (List.of_mem_zip haq).1, by simp⟩
    have hxk := hargs x hxa
    have hxq : x ∉ (q.subst θ).metas := by
      intro hxin
      obtain ⟨j, hjq, hxj⟩ := GTermPatternRename.mem_metas_subst θ q hxin
      have hj := hx j hjq
      rw [hθ] at hxj
      cases hv : variantArg registry.theory c.args args j with
      | none =>
          rw [hv] at hxj
          simp only [Option.getD_none, GTermPattern.metas_metaVar, List.mem_singleton] at hxj
          rw [hxj] at hxk
          simp only at hxk
          omega
      | some b =>
          rw [hv, Option.getD_some] at hxj
          rw [hv] at hj
          simp only [Bool.not_eq_true'] at hj
          rw [List.contains_iff_mem.mpr hxj] at hj
          cases hj
    refine progresses_case (k := Constraint.eqTerm (.metaVar x) (q.subst θ)) ?_ rfl ?_
    · simp only [List.mem_append, List.mem_map, List.mem_filter]
      refine .inl (.inl (.inl ⟨(.metaVar x, q.subst θ), ⟨?_, ?_⟩, rfl⟩))
      · rw [List.zip_map_right]
        exact List.mem_map.mpr ⟨_, haq, rfl⟩
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro h
        exact hxq (by rw [← h]; simp)
    · -- the normal form of the equation is `?x = s`, with the metavariables of `s` among those of
      -- the instantiated pattern
      obtain ⟨s, hs, hsq⟩ : ∃ s, (Constraint.eqTerm (.metaVar x) (q.subst θ)).toNormal
          registry.theory = Constraint.eqTerm (.metaVar x) s ∧
          ∀ y ∈ s.metas, y ∈ (q.subst θ).metas := by
        rcases Constraint.toNormal_eqTerm registry.theory (.metaVar x) (q.subst θ) with e | e
        · exact ⟨_, e, fun _ h => h⟩
        · refine ⟨_, e.trans (by rw [normNodeTerm_metaVar]), fun _ h => ?_⟩
          exact mem_metas_normNodeTerm _ h
      rw [hs]
      intro hin
      by_cases hbig : ∃ y ∈ s.metas, next.term ≤ y.val
      · obtain ⟨y, hys, hy⟩ := hbig
        exact not_mem_readCtx_of_meta hb (mem_termMetas_eqTerm_right hys) hy hin
      · simp only [not_exists, not_and, Nat.not_le] at hbig
        have hsund : ∀ y ∈ s.metas, hasDef (ctxDefs registry.theory ctx) y = false :=
          fun y hy => hund y (hold q y (hsq y hy) (by have := hbig y hy; omega))
        exact hxq (hsq x (mem_metas_of_ctxEqPairs
          (.inl (mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx hin))) (hund x hxa) hsund))

/-- **The search accepts the split of an application where it stands** (`variants t t`), where
the definitions resolve `t` to `f(args)`, whose symbol has the table `V`, and every case of `V`
that the arguments do not prune adds what the leaf lacks, for every supply of new metavariables
above the context's and the arguments'. -/
theorem searchAccept_variantsSelf {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {next : Supply} {ctx : Ctx Sig} {t : Sig.GTermPattern} {f : Sig.FunSym}
    {args : List Sig.GTermPattern} {V : SymbolVariants Sig.toGTermSignature}
    (ht : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) t =
      .func f args)
    (hV : variantsOf registry.theory f args.length = some V)
    (hp : ∀ c ∈ V.cases, variantPruned registry.theory
        (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          (atomMetas ctx)) args c = false →
      ∀ k, next.term ≤ k → (∀ y ∈ args.flatMap GTermPattern.metas, y.val < k) →
        progresses ctx [variantBranch registry.theory k args (.func f args) t c next ctx]
          (readCtx ctx) = true) :
    ∃ m, searchAccept registry D next ctx (.variants t t) = some m := by
  cases hcv : checkVariantsReduction registry next ctx t t with
  | none =>
      unfold checkVariantsReduction at hcv
      simp [ht, hV] at hcv
  | some cases =>
      refine accept_of_progress (cases := cases) hcv ?_
      intro c hc
      unfold checkVariantsReduction at hcv
      simp only [decide_true, Bool.true_or, ↓reduceIte, ht, hV, Option.some.injEq] at hcv
      subst hcv
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hv, hpr⟩ := List.mem_filter.mp hv
      exact hp v hv (by simpa using hpr) _ (Nat.le_max_left _ _)
        (fun y hy => Nat.lt_of_lt_of_le (metaCeil_gt (List.mem_append_left _ hy))
          (Nat.le_max_right _ _))

/-- The applications a context marks irreducible are those its expansion marks. -/
theorem mem_irreducibleApps_readCtx {ctx : Ctx Sig} {p : Sig.GTermPattern} :
    p ∈ irreducibleApps (readCtx ctx) ↔ p ∈ irreducibleApps ctx := by
  simp only [irreducibleApps, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, hcp⟩
    refine ⟨c, ?_, hcp⟩
    split at hcp
    · exact irreducible_mem_of_mem_readCtx hc
    · cases hcp
  · rintro ⟨c, hc, hcp⟩
    refine ⟨c, Ctx.mem_expand_of_mem hc ?_, hcp⟩
    split at hcp
    · rfl
    · cases hcp

/-- **The search proposes the split of an application where the occurs check stops**
(`occursSplitTargets`), on the way to a metavariable `?x` that an equation of the context which
fails equates with `R`, both as the definitions leave them, where the application has a table, no
irreducible pattern of the context denotes it, the path has not split it, and it applies no
destructor and is at its arity. -/
theorem occursSplit_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {x : TermMetaId} {R t : Sig.GTermPattern} {g : Sig.FunSym}
    {as : List Sig.GTermPattern}
    (hpair : (GTermPattern.metaVar x, R) ∈ ctxEqPairs registry.theory ctx ∨
      (R, GTermPattern.metaVar x) ∈ ctxEqPairs registry.theory ctx)
    (hne : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (.metaVar x) R = false)
    (hx : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.metaVar x) = .metaVar x)
    (hR : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) R = R)
    (ht : t ∈ occursSplitTargets registry.theory.argwise
      ((irreducibleApps ctx).map
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1))) x R)
    (htg : t = .func g as) (htab : (variantsOf registry.theory g as.length).isSome = true)
    (hcov : irreducibleCover registry.theory (irreducibles ctx)
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) t =
        none)
    (hmemo : ∀ r, (t, r) ∉ memo.variantSplit)
    (hdc : (Reduction.variants t t).dataChecked = true) :
    Reduction.variants t t ∈ variantEquationMoves registry ctx memo := by
  subst htg
  obtain ⟨⟨f, rs, rfl⟩, -, -, -⟩ := of_mem_occursSplitTargets (P := ShapeTest.scope) ht
  have hvar : registry.theory.variants.isEmpty = false := by
    cases hv : registry.theory.variants with
    | nil => simp [variantsOf, hv] at htab
    | cons _ _ => rfl
  have hany : memo.variantSplit.any (fun e => e.1 == GTermPattern.func g as) = false :=
    List.any_eq_false.mpr fun e he h => hmemo e.2 (by
      rw [show GTermPattern.func g as = e.1 from (beq_iff_eq.mp h).symm]; exact he)
  have hne' : equated registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (.func f rs) (.metaVar x) = false := by
    rw [equated_comm]; exact hne
  unfold variantEquationMoves
  simp only [hvar, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨.func g as,
    List.mem_append_left _ (List.mem_flatMap.mpr ?_), by simp [htab, hcov, hany, hdc]⟩)
  rcases hpair with hp | hp
  · refine ⟨(.metaVar x, .func f rs), List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hp, ?_⟩, ?_⟩
    · simpa [equated] using hne
    · dsimp only
      rw [hx, hR]
      exact List.mem_append_left _ ht
  · refine ⟨(.func f rs, .metaVar x), List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hp, ?_⟩, ?_⟩
    · simpa [equated] using hne'
    · dsimp only
      rw [hx, hR]
      exact List.mem_append_left _ ht

/-- **A metavariable equated with a term that has it inside, below heads that are neither
argument-wise nor applications the leaf marks irreducible, and is at none of the base's heads, has
a move or is a residual case**: where the term has it below argument-wise heads and marked
irreducible applications only, the occurs check closes the leaf (`leafCloses_of_occursPairIn`);
where the term is an application with a table that no irreducible pattern of the leaf denotes, a
rule head's (the base's heads having the carrier's other tables, `GroundHeads.tables`), the
search's split by its variants is a move unless the path split it (`ruleSplit_absurd`); where the
occurs check stops below the root at an application with a table that no irreducible pattern of
the leaf denotes and that the path has not split (`occursSplitTargets`), the search's split of it
where it stands is a move (`occursSplit_mem_variantEquationMoves`, `searchAccept_variantsSelf`) at
a rule head (`progresses_ruleSplit`) and where each case the arguments do not prune names
something new (`progresses_variantCase`); else it is the residual `occursUnmarked`. -/
theorem groundOccurs {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B) {Res : Prop}
    (hground : GroundResidual registry ctx memo → Res) (hfails : SplitsFailAt registry ctx G)
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false)
    (hsh : Passes ShapeTest.scope ctx) (hb : next.Bounds ctx) (m : TermMetaId)
    (R : Sig.GTermPattern)
    (hin : Constraint.eqTerm (.metaVar m) R ∈ readCtx ctx ∨
      Constraint.eqTerm R (.metaVar m) ∈ readCtx ctx)
    (heq : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar m) R = false)
    (hmr : resolvedIn registry ctx (.metaVar m) = .metaVar m)
    (hRr : resolvedIn registry ctx R = R) (hne : R ≠ .metaVar m)
    (hRB : ∀ f as, R = .func f as → B f = false) : Res := by
  have ho : occursPairIn registry.theory.argwise
      ((irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx)) (.metaVar m) R = false := by
    cases hc : occursPairIn registry.theory.argwise
      ((irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx)) (.metaVar m) R
    · rfl
    · rw [leafCloses_of_occursPairIn hin hmr hRr hc] at hlc
      cases hlc
  by_cases hsp : ∃ f as, R = .func f as ∧ (variantsOf registry.theory f as.length).isSome = true ∧
      irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx) R = none
  · obtain ⟨f, as, rfl, htab, hcov⟩ := hsp
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp htab
    have hfr : G.hasRule f = true :=
      (hG.tables f _ V hV).resolve_right (by rw [hRB f as rfl]; simp)
    obtain ⟨r₀, hrf⟩ := G.hasRule_iff.mp hfr
    obtain ⟨hr₀, hg⟩ := G.ruleFor_some hrf
    obtain ⟨-, har, -⟩ := hG.ruleHead r₀ hr₀
    have horient := hin.symm
    have hpass := passes_of_eqTerm hsh horient
    have hpairE : (GTermPattern.func f as, GTermPattern.metaVar m) ∈
        ctxEqPairs registry.theory ctx ∨
        (GTermPattern.metaVar m, GTermPattern.func f as) ∈ ctxEqPairs registry.theory ctx :=
      horient.imp (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))
        (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))
    have hlen : as.length = r₀.args.length := by
      rw [GTermPattern.length_of_scope hpass.1, ← hg, har]
    by_cases hmemo : (GTermPattern.func f as, GTermPattern.metaVar m) ∈ memo.variantSplit
    · have heq' : equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1)
          (GTermPattern.func f as) (.metaVar m) = false := by rw [equated_comm]; exact heq
      exact hground (.split _ _ hpairE heq' hmemo
        (hfails horient heq' hRr ⟨r₀, hr₀, as, by rw [hg], hlen⟩
          (by rw [resolveN_ctxDefs_eq_resolvedIn]; exact hcov)))
    · exact (ruleSplit_absurd hG hm hb hpairE (by rw [equated_comm]; exact heq) hr₀
        (by rw [hRr, hg]) hlen (by rw [resolveN_ctxDefs_eq_resolvedIn]; exact hcov) hmemo
        (dataChecked_variants hpass.1 hpass.2)).elim
  · refine hground (.occursUnmarked m R hin hRr hne ho (fun f as hR htab => ?_)
      fun t ht g as V htg hV hcov hmemo => ?_)
    · cases hc : irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx) R
      · exact absurd ⟨f, as, hR, htab, hc⟩ hsp
      · rfl
    -- below the root, the split of an application where the occurs check stops is a move where
    -- each case adds what the leaf lacks
    have hres := resolveN_ctxDefs_eq_resolvedIn registry ctx
    have hdefs := ctxDefs_readCtx registry.theory ctx
    obtain ⟨-, -, htm, htp⟩ := of_mem_occursSplitTargets (P := ShapeTest.scope) ht
    have htsc : t.passes ShapeTest.scope = true := htp (passes_of_eqTerm hsh hin).2
    -- no metavariable of `R` has a definition: `R` resolves to itself
    have htund : ∀ y ∈ t.metas, hasDef (ctxDefs registry.theory ctx) y = false := fun y hy => by
      rw [← hdefs]
      exact hasDef_eq_false_of_mem_resolveN (ctxDefs_acyclic _ _) R (by
        rw [show resolveN _ _ R = R from hRr]; exact htm y hy)
    have htr : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        t = t := resolveN_of_undefined htund _
    have hund : ∀ y ∈ as.flatMap GTermPattern.metas,
        hasDef (ctxDefs registry.theory ctx) y = false :=
      fun y hy => htund y (by rw [htg]; simpa using hy)
    have hcov' : irreducibleCover registry.theory (irreducibles ctx)
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)) t =
          none := by
      rw [hres]; exact hcov
    have hnew : Constraint.irreducible (.func g as) ∉ readCtx ctx :=
      irreducible_not_mem_of_cover (by rw [htr, htg]) hcov'
    -- the search proposes it
    have hirrs : ∀ q, ((irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx)).contains q =
        ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
          ((ctxDefs registry.theory ctx).length + 1))).contains q := fun q => by
      rw [hres]
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map, mem_irreducibleApps_readCtx]
    have hmv : Reduction.variants t t ∈ variantEquationMoves registry ctx memo :=
      occursSplit_mem_variantEquationMoves
        (hin.imp (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h))
          (fun h => mem_ctxEqPairs_of_mem _ (eqTerm_mem_of_mem_readCtx h)))
        (by rw [← hdefs]; exact heq) (by rw [hres]; exact hmr) (by rw [hres]; exact hRr)
        (by rw [← occursSplitTargets_congr hirrs]; exact ht) htg (by rw [hV]; rfl) hcov' hmemo
        (dataChecked_variants htsc htsc)
    have hacc : (∃ mv, searchAccept registry D next ctx (.variants t t) = some mv) → False :=
      fun ⟨_, hmv'⟩ => acceptedMoves_ne_nil_of_variantEquation hmv hmv' hm
    by_cases hrule : ∃ r₀ ∈ G.rules, r₀.head = g
    · -- at a rule head, every case adds what the leaf lacks (`progresses_ruleSplit`)
      exfalso
      obtain ⟨r₀, hr₀, rfl⟩ := hrule
      obtain ⟨-, har, htab₀⟩ := hG.ruleHead r₀ hr₀
      have hlen : as.length = r₀.args.length := by
        rw [GTermPattern.length_of_scope (htg ▸ htsc), har]
      rw [hlen, htab₀, Option.some.injEq] at hV
      subst hV
      exact hacc (searchAccept_variantsSelf (by rw [htr, htg]) (by rw [hlen]; exact htab₀)
        fun c hc _ k hk has => progresses_ruleSplit hG hb hr₀ hlen hk has hnew hc)
    · -- elsewhere, where each case names something new (`progresses_variantCase`)
      by_contra hno
      simp only [not_exists, not_and, Bool.not_eq_false] at hno
      exact hacc (searchAccept_variantsSelf (by rw [htr, htg]) hV
        fun c hc hpr k hk has => progresses_variantCase hb hk has hund hnew (hno c hc hpr))

/-- **Where the search has no move, an equation of the leaf that fails is answered by the base's
progress cases or is a residual case** (`GroundResidual`, or a side an irreducible pattern of the
leaf denotes only modulo the theory, `CoveredModulo`, which `hcovered` reads), over a carrier
with ground equations over a base with heads `B` (`GroundHeads`), in a well-formed context
without destructors, from a supply that bounds it, where every equation that fails is between
sides the definitions leave alone (`hres`: where the search substitutes definitions, outside a
sorted metavariable whose sort condition is a residual case, `equation_residual`; or with the
closers of sort conditions at the ground heads, `groundEquation_of_failure`):
`equation_of_noMove`, whose two kinds of equation the moves and closers at the ground heads answer
(`groundStep`, `groundOccurs`) where no side is at one of the base's heads, and the base's
progress cases answer otherwise (`hbase`, `hbaseOccurs`, which read the same induction).  Over a
base without heads of its own, every such equation is a residual case
(`groundEquation_of_failure_free`, in `GroundFailures.lean`). -/
theorem groundEquation_of_noMove {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B) {Res : Prop}
    (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false) (hsh : Passes ShapeTest.scope ctx)
    (hnorm : EqSidesNormal registry ctx)
    (hb : next.Bounds ctx)
    (hres : ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      resolvedIn registry ctx p = p ∧ resolvedIn registry ctx q = q)
    (hbase : ∀ n, (∀ k < n, ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
        sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) ≤ k → Res) →
      ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
        resolvedIn registry ctx p = p → resolvedIn registry ctx q = q →
        checkDecomposeTermEqReduction registry next ctx p q = none →
        HeadsClash registry ctx p q = false →
        (∃ f as, (p = .func f as ∨ q = .func f as) ∧ B f = true) →
        sizeOf p + sizeOf q ≤ n → Res)
    (hbaseOccurs : ∀ m R, (Constraint.eqTerm (.metaVar m) R ∈ readCtx ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx ctx) →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar m) R = false →
      resolvedIn registry ctx (.metaVar m) = .metaVar m → resolvedIn registry ctx R = R →
      R ≠ .metaVar m → occursPair registry.theory.argwise (.metaVar m) R = false →
      (∃ f as, R = .func f as ∧ B f = true) → Res)
    (hground : GroundResidual registry ctx memo → Res)
    (hcovered : ∀ s f is, CoveredModulo registry ctx s f is → Res)
    (hfails : SplitsFailAt registry ctx G) :
    ∀ n p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) ≤ n → Res :=
  equation_of_noMove hm hlc hsh hG.size hres
    (fun n ih p q hp hne hpr hqr hcs hc hside hn => by
      by_cases hB : ∃ f as, (p = .func f as ∨ q = .func f as) ∧ B f = true
      · exact hbase n ih p q hp hne hpr hqr hcs hc hB hn
      · refine groundStep hG hground hcovered hfails hm hlc hsh hnorm hb n ih hp hne hpr hqr hcs
          hside
          (fun f as h => ?_) hn
        cases hf : B f
        · rfl
        · exact absurd ⟨f, as, h, hf⟩ hB)
    (fun m R hin heq hmr hRr hne ho => by
      by_cases hB : ∃ f as, R = .func f as ∧ B f = true
      · exact hbaseOccurs m R hin heq hmr hRr hne ho hB
      · refine groundOccurs hG hground hfails hm hlc hsh hb m R hin heq hmr hRr hne
          fun f as h => ?_
        cases hf : B f
        · rfl
        · exact absurd ⟨f, as, h, hf⟩ hB)

end Tamalean.Core.Refutation.Search
