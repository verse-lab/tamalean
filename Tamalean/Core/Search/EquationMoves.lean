module

import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Search.FreshMoves
import Tamalean.Core.Theory.FreshSubstSound
import Tamalean.Core.Search.Invariant.Unifiers
public import Tamalean.Engine.Search.Driver
public import Tamalean.Core.Search.Resolution
import Tamalean.Core.Proof.Checker.DefVariantsSound
import Tamalean.Core.Proof.Constraints.AtomDistinctSound
import Tamalean.Core.Proof.Constraints.OccursCheckSound
import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Search.GoalReader
import Tamalean.Core.Search.GraphProgress
import Tamalean.Core.Search.Invariant.Shape
import Tamalean.Core.Normalized.NodeNormalSound
import Tamalean.Core.Search.ReachedSound
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# An equation the leaf does not satisfy, and the decomposition the search takes

The solved check fails a leaf with an equation whose sides differ after its definitions, as the
search reads them (`equated`: one term after the definitions, or equal modulo the theory then;
`Failure.equation`).  The search answers it by its
decomposition on the substituted sides (`decomposeTermEq`, from `resolvedEquationMoves`, among
the completion moves).  The checker accepts it at two applications of one head with the
equations of their arguments, where the carrier normalizes argument-wise at the head
(`sharpTermGate`), and at a side that is a metavariable after the definitions, with the
equation of the two sides as resolved (`decomposeResolved`).  This file shows that where the
search has no move, no equation of the leaf fails so, in a well-formed context without destructors
over a carrier argument-wise at every constructor, where every equation that fails is between
sides the definitions leave alone (which the search's substitution of definitions gives,
`resolved_of_eager`, in `Completeness.lean`) (`not_equation_of_noMove`).  Over any carrier, an
equation that fails there is at a head the carrier does not normalize argument-wise, or equates a
metavariable with a term that has it below such a head (`equation_of_noMove`), which the moves at
the heads of ground equations answer where no side is at a head of the base they are over
(`groundEquation_of_noMove`, in `GroundProgress.lean`).

* **Comparing open terms does not depend on the offset of the encoding** above the fresh names
  of the two sides (`openEq_iff_offset`): under the open-comparison law, renaming the encoding's
  names keeps two normal forms equal (`normEval_of_normEncode`, which `openEq_sound` is at one
  offset).
* **`equated` is a congruence at a head the carrier normalizes argument-wise** (`equated_func`):
  the encodings of the two applications, at an offset above both, normalize to the applications
  of the arguments' normal forms, each at that same offset.
* **The definitions read every equation of a metavariable they can**
  (`mem_metas_of_ctxEqPairs`): where `?m` and the metavariables of `R` have no definition, the
  equation of `?m` with `R` was read as one, but for the occurs check (`addDef`), so `R`
  mentions `?m`.  In a context without destructors, over a carrier argument-wise at every
  constructor, `?m` is then below argument-wise heads only, and the occurs check closes the leaf
  (`occursPair_of_unread`).
* **The decomposition adds what the leaf lacks, or a smaller equation of the leaf fails**: where
  its case adds nothing, the leaf has every argument equation, and one of them fails, the
  arguments being smaller (`sizeOf` after the definitions); so by induction on the size, the
  search has a move, the decomposition of the smallest equation that fails.  Where a side is a
  metavariable after the definitions, the case adds its equation with the other side as
  resolved, which the definitions do not read where the leaf has it already, and the occurs check
  closes the leaf (`occursClash`, `leafCloses_of_occursPair`).  Where the checker does not
  decompose an equation, two heads that clash close the leaf (`sortedClash`,
  `leafCloses_of_headsClash`); else, between sides the definitions leave alone, the two sides are
  two applications of one head with two arities, or two names (`shape_of_undecomposed`): two
  different names close it by `atomDistinctClash`, which compares two sides without metavariables
  by their values, and two arities never occur in a well-formed context, where every application
  is at its symbol's arity (`Invariant.shape`).

A context's expansion has its definitions (`ctxDefs_expand`, in `FormulaMoves.lean`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open AttackerMoves FormulaMoves

variable {Sig : GProtocolSignature}

/-- **Resolving an application resolves its arguments.** -/
theorem resolveN_func_map (defs : List (TermMetaId × Sig.GTermPattern))
    (f : Sig.FunSym) (as : List Sig.GTermPattern) :
    resolveN defs (defs.length + 1) (.func f as) =
      .func f (as.map (resolveN defs (defs.length + 1))) := by
  rw [resolveN_eq_subst, GTermPattern.subst_func]
  congr 1
  exact List.map_congr_left fun a _ => (resolveN_eq_subst _ _ a).symm

/-! ## Comparing open terms does not depend on the offset of the encoding -/

/-- **Two patterns whose encodings at an offset above their fresh names have one normal form
have one at every valuation**, under the open-comparison law: putting the valuation in for the
encoding's names keeps the two normal forms equal.  `openEq_sound` is this at the offset `openEq`
takes. -/
theorem normEval_of_normEncode (T : GTheory Sig)
    {p q : Sig.GTermPattern} {off : Nat} (hp : p.freshCeil ≤ off) (hq : q.freshCeil ≤ off)
    (h : T.normTerm (p.encodeMetas off) = T.normTerm (q.encodeMetas off))
    (tv : Sig.TermValuation) : T.normTerm (p.eval tv) = T.normTerm (q.eval tv) := by
  have hp' := GTermPattern.freshBelow_of_freshCeil_le p hp
  have hq' := GTermPattern.freshBelow_of_freshCeil_le q hq
  have := T.freshSubstStable (fun n => if off ≤ n then tv ⟨n - off⟩ else .fresh n) _ _ h
  rwa [GTermPattern.encodeMetas_substFresh _ tv p hp',
    GTermPattern.encodeMetas_substFresh _ tv q hq'] at this

/-- **`openEq` does not depend on the offset of its encoding**: under the open-comparison law, it
holds of two patterns exactly when their encodings at any offset above the fresh names of both
have one normal form. -/
theorem openEq_iff_offset (T : GTheory Sig) {p q : Sig.GTermPattern} {off : Nat}
    (hp : p.freshCeil ≤ off) (hq : q.freshCeil ≤ off) :
    openEq T p q = true ↔ T.normTerm (p.encodeMetas off) = T.normTerm (q.encodeMetas off) := by
  unfold openEq
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have := normEval_of_normEncode T (Nat.le_max_left _ _) (Nat.le_max_right _ _) h
      fun m => .fresh (off + m.val)
    rwa [← SolvedForm.encodeMetas_eq_eval, ← SolvedForm.encodeMetas_eq_eval] at this
  · intro h
    have := normEval_of_normEncode T hp hq h
      fun m => .fresh (max p.freshCeil q.freshCeil + m.val)
    rwa [← SolvedForm.encodeMetas_eq_eval, ← SolvedForm.encodeMetas_eq_eval] at this

/-- **Two terms equal modulo the theory have one open normal form**: the normal forms the
matchers compare (`normPat`).  Their encodings at the offset `openEq` compares, renamed into the
normalizer's atoms of their atoms, are their encodings (`encodeMetas_substFresh_encode`), so by
the carrier's law `freshSubstStable` the two normalize alike. -/
theorem normPat_eq_of_openEq {T : GTheory Sig} {p q : Sig.GTermPattern}
    (h : openEq T p q = true) : normPat T p = normPat T q := by
  unfold openEq at h
  simp only [decide_eq_true_eq] at h
  have := T.freshSubstStable (fun a => .fresh (if max p.freshCeil q.freshCeil ≤ a then
    OpenAtom.metaVar (a - max p.freshCeil q.freshCeil) else OpenAtom.name a).toNat) _ _ h
  rw [GTermPattern.encodeMetas_substFresh_encode _ p
      (GTermPattern.freshBelow_of_freshCeil_le _ (Nat.le_max_left _ _)),
    GTermPattern.encodeMetas_substFresh_encode _ q
      (GTermPattern.freshBelow_of_freshCeil_le _ (Nat.le_max_right _ _))] at this
  unfold normPat
  rw [this]

/-! ## `equated` is a congruence at a head the carrier normalizes argument-wise -/

/-- Two lists of one length whose pairs a function maps alike are mapped alike. -/
theorem map_eq_map_of_zip {α β : Type} {g : α → β} :
    ∀ {as bs : List α}, as.length = bs.length → (∀ x ∈ as.zip bs, g x.1 = g x.2) →
      as.map g = bs.map g
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h (a, b) (by simp), map_eq_map_of_zip (by simpa using hl)
        fun x hx => h x (by simp [hx])⟩

/-- **`equated` is a congruence at a head `f` the carrier normalizes argument-wise**: two
applications of `f` of one arity whose arguments are `equated` one by one are.  Where every pair
is one term after the definitions, so are the applications; else the encodings of the
applications at an offset above both normalize to the applications of the arguments' normal
forms, at that same offset, which `openEq` does not depend on (`openEq_iff_offset`). -/
theorem equated_func {registry : GRuleRegistry Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {f : Sig.FunSym}
    (hf : ∀ args : List Sig.GTerm,
      registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm))
    {as bs : List Sig.GTermPattern} (hl : as.length = bs.length)
    (h : ∀ x ∈ as.zip bs, equated registry defs (defs.length + 1) x.1 x.2 = true) :
    equated registry defs (defs.length + 1) (.func f as) (.func f bs) = true := by
  simp only [equated, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rw [resolveN_func_map _, resolveN_func_map _]
  by_cases hall : ∀ x ∈ as.zip bs,
      resolveN defs (defs.length + 1) x.1 = resolveN defs (defs.length + 1) x.2
  · exact .inl (by rw [map_eq_map_of_zip hl hall])
  refine .inr ?_
  -- the encodings at an offset above both applications
  generalize hoff : max (GTermPattern.func f (as.map (resolveN defs (defs.length + 1)))).freshCeil
    (GTermPattern.func f (bs.map (resolveN defs (defs.length + 1)))).freshCeil = off
  have hle : ∀ {cs : List Sig.GTermPattern} {c : Sig.GTermPattern}, c ∈ cs →
      (GTermPattern.func f cs).freshCeil ≤ off → c.freshCeil ≤ off := fun hc h =>
    Nat.le_trans (GTermPattern.freshCeil_le_of_mem hc) h
  rw [openEq_iff_offset registry.theory (hoff ▸ Nat.le_max_left _ _)
    (hoff ▸ Nat.le_max_right _ _)]
  simp only [GTermPattern.encodeMetas_func, hf, List.map_map]
  congr 1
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

/-- **Two applications of a head the carrier normalizes argument-wise that are not `equated` have
a pair of arguments that is not.** -/
theorem exists_not_equated_of_func {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {f : Sig.FunSym}
    (hf : ∀ args : List Sig.GTerm,
      registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm))
    {as bs : List Sig.GTermPattern} (hl : as.length = bs.length)
    (h : equated registry defs (defs.length + 1) (.func f as) (.func f bs) = false) :
    ∃ x ∈ as.zip bs, equated registry defs (defs.length + 1) x.1 x.2 = false := by
  by_contra hno
  simp only [not_exists, not_and, Bool.not_eq_false] at hno
  rw [equated_func hf hl hno] at h
  cases h

/-! ## The definitions read every equation of a metavariable they can

A context's definitions are read from its equations, oldest first, each accepted where its
metavariable has no definition yet and does not occur in what the other side resolves to then
(`addDef`).  So an equation of `?m` with `R`, where neither `?m` nor a metavariable of `R` has a
definition at the end, was refused only by that occurs check: `R` mentions `?m`
(`mem_metas_of_ctxEqPairs`).  Without destructors, over a carrier argument-wise at every
constructor, `?m` is then in `R` below argument-wise heads only, and the occurs check closes the
leaf (`occursPair_of_unread`). -/

/-- **No metavariable of a resolved pattern has a definition**, where the definitions have no
cycle: resolution ends at a pattern they leave alone (`resolveN_fixed`), and no definition is its
own metavariable. -/
theorem hasDef_eq_false_of_mem_resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (p : Sig.GTermPattern) {y : TermMetaId}
    (hy : y ∈ (resolveN defs (defs.length + 1) p).metas) : hasDef defs y = false := by
  have hσ := subst_eq_self_metaVar _ (resolveN_fixed hac p) y hy
  cases hd : hasDef defs y
  · rfl
  · exact absurd (Relation.TransGen.single ⟨hd, by rw [hσ]; simp⟩) (hac y)

/-- A pattern whose metavariables have no definition resolves to itself. -/
theorem resolveN_of_undefined {defs : List (TermMetaId × Sig.GTermPattern)}
    {R : Sig.GTermPattern} (h : ∀ y ∈ R.metas, hasDef defs y = false) (n : Nat) :
    resolveN defs n R = R :=
  resolveN_of_fixed (subst_eq_self R fun m hm => defsSubst_of_hasDef_eq_false (h m hm)) n

variable {sorted : List TermMetaId}

/-- A definition read before is still there after one more equation: `addDef` only adds. -/
theorem hasDef_addDef {defs : List (TermMetaId × Sig.GTermPattern)} {x : TermMetaId}
    (e : Sig.GTermPattern × Sig.GTermPattern) (h : hasDef defs x = true) :
    hasDef (addDef sorted defs e) x = true := by
  unfold addDef
  split
  · exact h
  · split
    · exact h
    · rw [hasDef_cons, h, Bool.or_true]

/-- A definition read before is still there after more equations. -/
theorem hasDef_foldl_addDef {x : TermMetaId} :
    ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      hasDef defs x = true → hasDef (ps.foldl (addDef sorted) defs) x = true
  | [], _, h => h
  | e :: ps, _, h => hasDef_foldl_addDef ps _ (hasDef_addDef e h)

/-- **How the definitions read an equation of `?m` with `R`**, where neither `?m` nor a
metavariable of `R` has a definition yet, and `R` is not `?m`: as the definition of `?m` by `R`,
or, where `R` is a metavariable `?b`, as the one of `?b` by `?m`. -/
theorem orientWith_of_undefined {defs : List (TermMetaId × Sig.GTermPattern)} {m : TermMetaId}
    {R : Sig.GTermPattern} {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e = (.metaVar m, R) ∨ e = (R, .metaVar m)) (hm : hasDef defs m = false)
    (hR : ∀ y ∈ R.metas, hasDef defs y = false) (hmR : R ≠ .metaVar m) :
    orientWith sorted defs e = some (m, R) ∨
      ∃ b, R = .metaVar b ∧ orientWith sorted defs e = some (b, .metaVar m) := by
  cases R with
  | metaVar b =>
      have hb : hasDef defs b = false := hR b (by simp)
      have hmb : m ≠ b := fun h => hmR (by rw [h])
      rcases he with rfl | rfl
      · simp only [orientWith, hmb, hm, hb, ↓reduceIte, Bool.false_eq_true]
        split_ifs <;> first | exact .inl rfl | exact .inr ⟨b, rfl, rfl⟩
      · simp only [orientWith, Ne.symm hmb, hm, hb, ↓reduceIte, Bool.false_eq_true]
        split_ifs <;> first | exact .inl rfl | exact .inr ⟨b, rfl, rfl⟩
  | fresh _ | const _ | func _ _ =>
      rcases he with rfl | rfl <;> exact .inl (by simp [orientWith])

/-- **The definitions read an equation of `?m` with `R` as a definition** of `?m` or of a
metavariable of `R`, where none of them has a definition yet and `R` does not mention `?m`. -/
theorem hasDef_addDef_of_undefined {defs : List (TermMetaId × Sig.GTermPattern)}
    {m : TermMetaId} {R : Sig.GTermPattern} {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e = (.metaVar m, R) ∨ e = (R, .metaVar m)) (hm : hasDef defs m = false)
    (hR : ∀ y ∈ R.metas, hasDef defs y = false) (hmR : m ∉ R.metas) :
    ∃ x, (x = m ∨ x ∈ R.metas) ∧ hasDef (addDef sorted defs e) x = true := by
  have hRm : R ≠ .metaVar m := fun h => hmR (by rw [h]; simp)
  rcases orientWith_of_undefined he hm hR hRm with ho | ⟨b, rfl, ho⟩
  · refine ⟨m, .inl rfl, ?_⟩
    have hocc : m ∉ (resolveN defs (defs.length + 1) R).metas := by
      rw [resolveN_of_undefined hR]
      exact hmR
    unfold addDef
    rw [ho]
    simp [hm, hocc, hasDef_cons]
  · have hb : hasDef defs b = false := hR b (by simp)
    refine ⟨b, .inr (by simp), ?_⟩
    have hocc : b ∉ (resolveN defs (defs.length + 1) (.metaVar m)).metas := by
      rw [resolveN_of_undefined (R := .metaVar m) (fun y hy => by
        simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hy
        rw [hy]; exact hm)]
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hmR ⊢
      exact fun h => hmR h.symm
    unfold addDef
    rw [ho]
    simp [hb, hocc, hasDef_cons]

/-- The head case of `mem_metas_of_foldl_addDef`: the equation read first. -/
theorem mem_metas_of_addDef {m : TermMetaId} {R : Sig.GTermPattern}
    {e : Sig.GTermPattern × Sig.GTermPattern} (he : e = (.metaVar m, R) ∨ e = (R, .metaVar m))
    (ps : List (Sig.GTermPattern × Sig.GTermPattern))
    (defs : List (TermMetaId × Sig.GTermPattern))
    (hm : hasDef (ps.foldl (addDef sorted) (addDef sorted defs e)) m = false)
    (hR : ∀ y ∈ R.metas, hasDef (ps.foldl (addDef sorted) (addDef sorted defs e)) y = false) :
    m ∈ R.metas := by
  by_contra hmR
  -- before the equation, none of them had a definition either
  have undef : ∀ y, hasDef (ps.foldl (addDef sorted) (addDef sorted defs e)) y = false →
      hasDef defs y = false := fun y hy => by
    cases h : hasDef defs y
    · rfl
    · rw [hasDef_foldl_addDef ps _ (hasDef_addDef (sorted := sorted) e h)] at hy
      cases hy
  obtain ⟨x, hx, hxd⟩ := hasDef_addDef_of_undefined (sorted := sorted) he (undef m hm)
    (fun y hy => undef y (hR y hy)) hmR
  have hfin := hasDef_foldl_addDef (sorted := sorted) ps _ hxd
  rcases hx with rfl | hx
  · rw [hfin] at hm
    cases hm
  · have := hR x hx
    rw [hfin] at this
    cases this

/-- **The definitions read every equation of a metavariable they can**: an equation of `?m` with
`R`, among those the definitions are read from, where neither `?m` nor a metavariable of `R` has a
definition at the end, has `?m` in `R` (`addDef`'s occurs check refused it). -/
theorem mem_metas_of_foldl_addDef {m : TermMetaId} {R : Sig.GTermPattern} :
    ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      ((.metaVar m, R) ∈ ps ∨ (R, .metaVar m) ∈ ps) →
      hasDef (ps.foldl (addDef sorted) defs) m = false →
      (∀ y ∈ R.metas, hasDef (ps.foldl (addDef sorted) defs) y = false) → m ∈ R.metas
  | [], _, h, _, _ => by simp at h
  | e :: ps, defs, h, hm, hR => by
      rw [List.foldl_cons] at hm hR
      rcases h with h | h <;> rcases List.mem_cons.mp h with rfl | h
      · exact mem_metas_of_addDef (.inl rfl) ps defs hm hR
      · exact mem_metas_of_foldl_addDef ps _ (.inl h) hm hR
      · exact mem_metas_of_addDef (.inr rfl) ps defs hm hR
      · exact mem_metas_of_foldl_addDef ps _ (.inr h) hm hR

/-- **The definitions of a context read every equation of a metavariable they can**
(`mem_metas_of_foldl_addDef`, over the context's equations split along argument-wise heads). -/
theorem mem_metas_of_ctxEqPairs {T : GTheory Sig} {ctx : Ctx Sig} {m : TermMetaId}
    {R : Sig.GTermPattern}
    (h : (.metaVar m, R) ∈ ctxEqPairs T ctx ∨ (R, .metaVar m) ∈ ctxEqPairs T ctx)
    (hm : hasDef (ctxDefs T ctx) m = false)
    (hR : ∀ y ∈ R.metas, hasDef (ctxDefs T ctx) y = false) : m ∈ R.metas := by
  rw [ctxDefs_eq_foldl] at hm hR
  exact mem_metas_of_foldl_addDef _ [] (h.imp List.mem_reverse.mpr List.mem_reverse.mpr) hm hR

/-- **A metavariable of a pattern without destructors occurs in it below argument-wise heads
only**, over a carrier argument-wise at every symbol that is no destructor. -/
theorem occursBelow_of_mem_metas {argwise : Sig.FunSym → Bool}
    (hargwise : ∀ f, Sig.isDestructor f = false → argwise f = true) {x : TermMetaId} :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → x ∈ p.metas →
      GTermPattern.occursBelow argwise x p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro _ hx
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hx
      subst hx
      simp [GTermPattern.occursBelow]
  | fresh _ | const _ => intro _ hx; simp at hx
  | func f args ih =>
      intro hco hx
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true] at hco
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      have hlist : ∀ as : List Sig.GTermPattern, (∀ b ∈ as, b ∈ args) → a ∈ as →
          GTermPattern.occursBelowList argwise x as = true := by
        intro as has hamem
        induction as with
        | nil => cases hamem
        | cons b bs ihb =>
            simp only [GTermPattern.occursBelowList, Bool.or_eq_true]
            rcases List.mem_cons.mp hamem with rfl | hb
            · exact .inl (ih _ ha (List.all_eq_true.mp hco.2 _ ha) hxa)
            · exact .inr (ihb (fun c hc => has c (List.mem_cons_of_mem _ hc)) hb)
      simp only [GTermPattern.occursBelow, Bool.and_eq_true]
      exact ⟨hargwise f (by simpa using hco.1), hlist args (fun _ h => h) ha⟩

/-! ## The decomposition of an equation that fails -/

/-- What the definitions of a context's expansion resolve a pattern to. -/
abbrev resolvedIn (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (p : Sig.GTermPattern) :
    Sig.GTermPattern :=
  resolveN (ctxDefs registry.theory (readCtx ctx))
    ((ctxDefs registry.theory (readCtx ctx)).length + 1) p

/-- **A metavariable's equation that the definitions do not read has the metavariable inside the
other side, below argument-wise heads only**, in a context without destructors over a carrier
argument-wise at every symbol that is no destructor.  Where `?m` and the other side `R` resolve to
themselves, none of their metavariables has a definition, so the definitions refused to read the
equation only by their occurs check (`mem_metas_of_ctxEqPairs`), and `R`, an application without
destructors that mentions `?m`, has it below constructors only.  So the occurs check closes the
leaf (`occursClash`). -/
theorem occursPair_of_unread {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {m : TermMetaId}
    {R : Sig.GTermPattern}
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hsh : Passes ShapeTest.scope ctx)
    (hin : Constraint.eqTerm (.metaVar m) R ∈ readCtx ctx ∨
      Constraint.eqTerm R (.metaVar m) ∈ readCtx ctx)
    (hm : resolvedIn registry ctx (.metaVar m) = .metaVar m)
    (hR : resolvedIn registry ctx R = R) (hne : R ≠ .metaVar m) :
    occursPair registry.theory.argwise (.metaVar m) R = true ∧
      occursPair registry.theory.argwise R (.metaVar m) = true := by
  have hac := ctxDefs_acyclic registry.theory (readCtx ctx)
  have hmd : hasDef (ctxDefs registry.theory (readCtx ctx)) m = false :=
    hasDef_eq_false_of_mem_resolveN hac (.metaVar m) (by
      simp only [resolvedIn] at hm
      rw [hm]
      simp)
  have hRd : ∀ y ∈ R.metas, hasDef (ctxDefs registry.theory (readCtx ctx)) y = false :=
    fun y hy => hasDef_eq_false_of_mem_resolveN hac R (by
      simp only [resolvedIn] at hR
      rw [hR]
      exact hy)
  have hmR : m ∈ R.metas := mem_metas_of_ctxEqPairs
    (hin.imp (mem_ctxEqPairs_of_mem _) (mem_ctxEqPairs_of_mem _)) hmd hRd
  -- `R` applies no destructor
  have hco : R.constructorOnly = true := by
    rcases hin with hin | hin
    · have := hsh.expand _ hin
      simp only [Constraint.eqTerm, Constraint.passes, NNFFormula.passes,
        FormulaAtom.toTrace, TraceFormula.passes, Bool.and_eq_true] at this
      exact GTermPattern.constructorOnly_of_scope this.2
    · have := hsh.expand _ hin
      simp only [Constraint.eqTerm, Constraint.passes, NNFFormula.passes,
        FormulaAtom.toTrace, TraceFormula.passes, Bool.and_eq_true] at this
      exact GTermPattern.constructorOnly_of_scope this.1
  cases R with
  | metaVar b =>
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hmR
      exact absurd (by rw [hmR]) hne
  | fresh _ | const _ => simp at hmR
  | func f as =>
      have ho := occursBelow_of_mem_metas hargwise _ hco hmR
      simp only [GTermPattern.occursBelow, Bool.and_eq_true] at ho
      simpa [occursPair, ho.1] using ho.2

/-- **The heads of two patterns clash as `sortedClash` reads them**: one has a head at which the
carrier normalizes argument-wise, and the other's normal form is never headed so (`headClash`),
the metavariables the leaf pins to atoms (`atomMetas`) read as atoms. -/
@[expose] def HeadsClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (a b : Sig.GTermPattern) :
    Bool :=
  let defs := ctxDefs registry.theory (readCtx ctx)
  let atoms := closeUnderDefs defs (defs.length + 1) (atomMetas (readCtx ctx))
  headClash registry.theory atoms a b || headClash registry.theory atoms b a

/-- The pattern is a name: a fresh name (`~n`) or a public one (`'c'`). -/
def IsName (p : Sig.GTermPattern) : Prop := (∃ n, p = .fresh n) ∨ ∃ c, p = .const c

/-- **Two sides of an equation of the leaf whose heads clash close it** (`sortedClash`). -/
theorem leafCloses_of_headsClash {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {p q : Sig.GTermPattern} (hp : Constraint.eqTerm p q ∈ readCtx ctx)
    (h : HeadsClash registry ctx (resolvedIn registry ctx p) (resolvedIn registry ctx q) = true) :
    leafCloses registry ctx = true := by
  have hs : sortedClash registry (readCtx ctx) = true := by
    unfold sortedClash sortedClashWith
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨(p, q), mem_ctxEqPairs_of_mem _ hp, ?_⟩))
    exact h
  rw [leafCloses_eq]
  simp [hs]

/-- **A metavariable equated with a term that has it below argument-wise heads only closes the
leaf** (`occursClash`), where the two sides resolve to themselves. -/
theorem leafCloses_of_occursPair {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} (hab : Constraint.eqTerm a b ∈ readCtx ctx)
    (hv : (∃ m, a = .metaVar m) ∨ ∃ m, b = .metaVar m)
    (ha : resolvedIn registry ctx a = a) (hb : resolvedIn registry ctx b = b)
    (h : occursPair registry.theory.argwise a b = true) : leafCloses registry ctx = true := by
  have hs : occursClash registry (readCtx ctx) = true := by
    unfold occursClash
    generalize hF : List.filter _ (ctxEqPairs registry.theory (readCtx ctx)) = F
    have hpair : (a, b) ∈ F := by
      rw [← hF]
      refine List.mem_filter.mpr ⟨mem_ctxEqPairs_of_mem _ hab, ?_⟩
      rcases hv with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rfl
      · cases a <;> rfl
    simp only [Bool.and_eq_true]
    refine ⟨?_, List.any_eq_true.mpr ⟨(a, b), hpair, ?_⟩⟩
    · cases F with
      | nil => cases hpair
      | cons _ _ => rfl
    · simp only [resolvedIn] at ha hb
      simp only [ha, hb]
      exact occursPairIn_of_occursPair h
  rw [leafCloses_eq]
  simp [hs]

/-- **An equation of two different names closes the leaf** (`atomDistinctClash`), under every
carrier: its sides have no metavariable, so the closer compares their values, fresh names or
public, and every carrier fixes names (`GTheory.atomsFixed`), so their normal forms differ. -/
theorem leafCloses_of_names {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {p q : Sig.GTermPattern} (hp : Constraint.eqTerm p q ∈ readCtx ctx) (hpn : IsName p)
    (hqn : IsName q) (hpq : p ≠ q) : leafCloses registry ctx = true := by
  obtain ⟨hfr, hcn⟩ := registry.theory.atomsFixed
  have hc : atomDistinctClash registry (readCtx ctx) = true := by
    unfold atomDistinctClash
    refine Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr
      ⟨_, mem_ctxEqPairs_of_mem _ hp, ?_⟩))
    rcases hpn with ⟨n, rfl⟩ | ⟨c, rfl⟩ <;> rcases hqn with ⟨k, rfl⟩ | ⟨d, rfl⟩ <;>
      simp only [ne_eq, GTermPattern.fresh.injEq, GTermPattern.const.injEq, reduceCtorEq,
        not_false_eq_true] at hpq <;>
      simp [distinctClash, resolveN_fresh, resolveN_const, openEq, GTermPattern.encodeMetas,
        pairwiseDistinct, hfr, hcn, hpq]
  rw [leafCloses_eq]
  simp [hc]

/-- The checker's gate for decomposing an equation of two applications asks that the carrier
normalize argument-wise at their head. -/
theorem argwise_of_sharpTermGate {registry : GRuleRegistry Sig} {f : Sig.FunSym}
    {as : List Sig.GTermPattern} (h : sharpTermGate registry (.func f as) = true) :
    ∀ args : List Sig.GTerm,
      registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm) := by
  unfold sharpTermGate at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨hs, hco⟩ := Bool.and_eq_true_iff.mp h
    rw [GTermPattern.constructorOnly_func] at hco
    have hd : Sig.isDestructor f = false := by simpa using (Bool.and_eq_true_iff.mp hco).1
    exact (registry.theory.constructorStructural_sound hs).2.2 f hd
  · exact registry.theory.argwise_sound f h

/-- **The cases the checker gives the decomposition of an equation**: the equations of the
arguments of two applications of one head and arity, as recorded or as resolved, where the
carrier normalizes argument-wise at the head; or the equation of a side that is a metavariable
after the definitions with the other side as resolved. -/
theorem checkDecomposeTermEq_cases {registry : GRuleRegistry Sig} {next : Supply}
    {ctx : Ctx Sig} {p q : Sig.GTermPattern} {cs : List (Supply × Ctx Sig)}
    (h : checkDecomposeTermEqReduction registry next ctx p q = some cs) :
    (∃ f as bs, p = .func f as ∧ q = .func f bs ∧ as.length = bs.length ∧
        sharpTermGate registry (.func f as) = true ∧
        cs = [next.case registry.theory
          ((as.zip bs).map fun e => Constraint.eqTerm e.1 e.2) ctx]) ∨
      (∃ f as bs, resolvedIn registry ctx p = .func f as ∧
        resolvedIn registry ctx q = .func f bs ∧ as.length = bs.length ∧
        sharpTermGate registry (.func f as) = true ∧
        cs = [next.case registry.theory
          ((as.zip bs).map fun e => Constraint.eqTerm e.1 e.2) ctx]) ∨
      (∃ m, resolvedIn registry ctx p = .metaVar m ∧
        cs = [next.case registry.theory
          [Constraint.eqTerm (.metaVar m) (resolvedIn registry ctx q)] ctx]) ∨
      (∃ m, resolvedIn registry ctx q = .metaVar m ∧
        cs = [next.case registry.theory
          [Constraint.eqTerm (resolvedIn registry ctx p) (.metaVar m)] ctx]) := by
  have hd : ctxDefs registry.theory ctx = ctxDefs registry.theory (readCtx ctx) :=
    (ctxDefs_expand _ _).symm
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i hg
      split at h
      · rename_i hfl
        obtain ⟨rfl, hl⟩ := hfl
        cases h
        exact .inl ⟨f, as, bs, rfl, rfl, hl, (Bool.and_eq_true_iff.mp hg).1, rfl⟩
      · cases h
    · cases h
  · unfold decomposeResolved at h
    split at h
    · simp only [hd] at h
      generalize hP : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = P at h
      generalize hQ : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) q = Q at h
      cases P with
      | metaVar a =>
          dsimp only at h
          cases h
          subst hQ
          exact .inr (.inr (.inl ⟨a, hP, rfl⟩))
      | fresh _ | const _ =>
          cases Q with
          | metaVar b =>
              dsimp only at h
              cases h
              exact .inr (.inr (.inr ⟨b, hQ, by rw [show resolvedIn registry ctx p = _ from hP]⟩))
          | fresh _ | const _ => cases h
          | func _ _ => cases h
      | func f as =>
          cases Q with
          | metaVar b =>
              dsimp only at h
              cases h
              exact .inr (.inr (.inr ⟨b, hQ, by rw [show resolvedIn registry ctx p = _ from hP]⟩))
          | fresh _ | const _ => cases h
          | func g bs =>
              dsimp only at h
              split at h
              · rename_i hif
                have hgate := (Bool.and_eq_true_iff.mp hif).1
                obtain ⟨rfl, hl⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hif).2
                cases h
                exact .inr (.inl ⟨f, as, bs, hP, hQ, hl, hgate, rfl⟩)
              · cases h
    · cases h

/-- An equation of the expansion is one of the context: the record of a node has no formula. -/
theorem eqTerm_mem_of_mem_readCtx {ctx : Ctx Sig} {p q : Sig.GTermPattern}
    (h : Constraint.eqTerm p q ∈ readCtx ctx) : Constraint.eqTerm p q ∈ ctx := by
  rcases formula_mem_of_mem_readCtx h with h | ⟨s, t, h⟩
  · exact h
  · cases h

/-- **An equation the checker does not decompose, between sides the definitions leave alone and
whose heads do not clash**, where the carrier is argument-wise at the head of each side that is an
application, is of two applications of one head with two arities, or of two names.  A
metavariable side the checker decomposes on the resolved sides (`decomposeResolved`), and the gate
is open at two applications of one head (`sharpTermGate`, at an argument-wise head); two heads of
which one is argument-wise and the other another symbol or a name clash (`headClash`). -/
theorem shape_of_undecomposed {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
    {p q : Sig.GTermPattern}
    (hsides : ∀ f as, (p = .func f as ∨ q = .func f as) → registry.theory.argwise f = true)
    (hp : Constraint.eqTerm p q ∈ readCtx ctx)
    (hpr : resolvedIn registry ctx p = p) (hqr : resolvedIn registry ctx q = q)
    (hcs : checkDecomposeTermEqReduction registry next ctx p q = none)
    (hc : HeadsClash registry ctx p q = false) :
    (∃ f as bs, p = .func f as ∧ q = .func f bs ∧ as.length ≠ bs.length) ∨
      (IsName p ∧ IsName q) := by
  have hpc := eqTerm_mem_of_mem_readCtx hp
  have hcon : ctx.contains (Constraint.eqTerm p q) = true := List.contains_iff_mem.mpr hpc
  have hdefs : ctxDefs registry.theory ctx = ctxDefs registry.theory (readCtx ctx) :=
    (ctxDefs_expand _ _).symm
  have hpr' : resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) p = p := by
    rw [hdefs]
    exact hpr
  have hqr' : resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) q = q := by
    rw [hdefs]
    exact hqr
  -- the checker decomposes an equation with a metavariable side, on the resolved sides
  have hdr : decomposeResolved registry next ctx p q = none →
      (∀ m, p ≠ .metaVar m) ∧ ∀ m, q ≠ .metaVar m := by
    intro h
    unfold decomposeResolved at h
    simp only [hcon, Bool.true_or, ↓reduceIte, hpr', hqr'] at h
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · subst hm
      simp at h
    · subst hm
      cases p <;> simp at h
  cases p with
  | metaVar m =>
      exact absurd rfl ((hdr (by simpa [checkDecomposeTermEqReduction] using hcs)).1 m)
  | fresh n =>
      cases q with
      | metaVar m =>
          exact absurd rfl ((hdr (by simpa [checkDecomposeTermEqReduction] using hcs)).2 m)
      | fresh k => exact .inr ⟨.inl ⟨n, rfl⟩, .inl ⟨k, rfl⟩⟩
      | const d => exact .inr ⟨.inl ⟨n, rfl⟩, .inr ⟨d, rfl⟩⟩
      | func g bs =>
          exfalso
          simp [HeadsClash, headClash, rigidHead, mayBeHeaded, hsides g bs (.inr rfl)] at hc
  | const c =>
      cases q with
      | metaVar m =>
          exact absurd rfl ((hdr (by simpa [checkDecomposeTermEqReduction] using hcs)).2 m)
      | fresh k => exact .inr ⟨.inr ⟨c, rfl⟩, .inl ⟨k, rfl⟩⟩
      | const d => exact .inr ⟨.inr ⟨c, rfl⟩, .inr ⟨d, rfl⟩⟩
      | func g bs =>
          exfalso
          simp [HeadsClash, headClash, rigidHead, mayBeHeaded, hsides g bs (.inr rfl)] at hc
  | func f as =>
      cases q with
      | metaVar m =>
          exact absurd rfl ((hdr (by simpa [checkDecomposeTermEqReduction] using hcs)).2 m)
      | fresh _ | const _ =>
          exfalso
          simp [HeadsClash, headClash, rigidHead, mayBeHeaded, hsides f as (.inl rfl)] at hc
      | func g bs =>
          by_cases hfg : f = g
          · subst hfg
            refine .inl ⟨f, as, bs, rfl, rfl, fun hl => ?_⟩
            have hgate : sharpTermGate registry (.func f as) = true := by
              simp [sharpTermGate, headArgwise, hsides f as (.inl rfl)]
            simp [checkDecomposeTermEqReduction, hgate, hpc, hl] at hcs
          · exfalso
            simp [HeadsClash, headClash, rigidHead, mayBeHeaded, hsides f as (.inl rfl),
              hsides g bs (.inr rfl), Ne.symm hfg] at hc

/-- **The search proposes the decomposition of an equation of the leaf that fails**, where the
sides after the definitions are two applications of one head and arity, or one of them a
metavariable. -/
theorem decomposeTermEq_mem_completionMoves {registry : GRuleRegistry Sig}
    {ctx : Ctx Sig} {memo : Memo Sig}
    {p q : Sig.GTermPattern} (hp : Constraint.eqTerm p q ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false)
    (hshape : (∃ f as bs, resolvedIn registry ctx p = .func f as ∧
        resolvedIn registry ctx q = .func f bs ∧ as.length = bs.length) ∨
      (∃ m, resolvedIn registry ctx p = .metaVar m) ∨
      (∃ m, resolvedIn registry ctx q = .metaVar m)) :
    Reduction.decomposeTermEq p q ∈ completionMoves registry ctx memo := by
  have hmem : Reduction.decomposeTermEq p q ∈ resolvedEquationMoves registry ctx := by
    have hpq : (p, q) ∈ eqTermList (readCtx ctx) := List.mem_filterMap.mpr ⟨_, hp, rfl⟩
    unfold resolvedEquationMoves
    dsimp only
    split
    · rename_i hnil
      rw [hnil] at hpq
      cases hpq
    · refine List.mem_filterMap.mpr ⟨(p, q), List.mem_eraseDups.mpr hpq, ?_⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rcases hshape with ⟨f, as, bs, hf, hg, hl⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
      · simp only [resolvedIn] at hf hg
        simp [hf, hg, hl]
      · simp only [resolvedIn] at hm
        simp [hm]
      · simp only [resolvedIn] at hm
        split <;> simp_all
  unfold completionMoves
  simp [hmem]

/-- **Where the search has no move, the case of a decomposition it proposes adds nothing the leaf
lacks**: the leaf has each constraint it adds, as the checker writes it (`Supply.case`, in normal
form). -/
theorem mem_readCtx_of_noMove {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hm : acceptedMoves registry D ctx memo next = []) {p q : Sig.GTermPattern}
    (hr : Reduction.decomposeTermEq p q ∈ completionMoves registry ctx memo)
    {new : Ctx Sig} (hc : checkDecomposeTermEqReduction registry next ctx p q =
      some [next.case registry.theory new ctx]) (hn : ∀ k ∈ new, k.isNode = false) :
    ∀ k ∈ new, k.toNormal registry.theory ∈ readCtx ctx := by
  intro k hk
  by_contra hkr
  obtain ⟨m, ha⟩ := accept_of_progress (registry := registry) (D := D)
    (r := .decomposeTermEq p q) (cases := [next.case registry.theory new ctx]) hc
    (List.forall_mem_singleton.mpr (progresses_case hk (hn k hk) hkr))
  exact AttackerMoves.acceptedMoves_ne_nil_of_completion hr ha hm

/-- An argument of an application is smaller than it. -/
theorem sizeOf_lt_func {f : Sig.FunSym} {cs : List Sig.GTermPattern} {c : Sig.GTermPattern}
    (hc : c ∈ cs) : sizeOf c < sizeOf (GTermPattern.func f cs) := by
  have := List.sizeOf_lt_of_mem hc
  simp only [GTermPattern.func.sizeOf_spec]
  omega

/-- `equated` reads two patterns as it reads what the definitions resolve them to. -/
theorem equated_resolveN {registry : GRuleRegistry Sig} {ctx : Ctx Sig} (p q : Sig.GTermPattern) :
    equated registry (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p)
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) q) =
      equated registry (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        p q := by
  simp only [equated, resolveN_ctxDefs_resolveN]

/-- Two patterns the definitions resolve alike are `equated`. -/
theorem equated_of_resolvedIn {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {p q : Sig.GTermPattern} (h : resolvedIn registry ctx p = resolvedIn registry ctx q) :
    equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = true := by
  simp only [resolvedIn] at h
  simp [equated, h]

/-- `equated` does not read the order of its two sides. -/
theorem equated_comm (registry : GRuleRegistry Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (k : Nat) (a b : Sig.GTermPattern) :
    equated registry defs k a b = equated registry defs k b a := by
  simp only [equated, openEq]
  rw [Nat.max_comm (GTermPattern.freshCeil (resolveN defs k b))]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- **Two sides the checker does not decompose are no metavariables**, where they are an
equation of the leaf the definitions leave alone: the checker decomposes a metavariable side on
the resolved sides (`decomposeResolved`). -/
theorem not_metaVar_of_undecomposed {registry : GRuleRegistry Sig} {next : Supply}
    {ctx : Ctx Sig} {p q : Sig.GTermPattern} (hp : Constraint.eqTerm p q ∈ readCtx ctx)
    (hpr : resolvedIn registry ctx p = p) (hqr : resolvedIn registry ctx q = q)
    (hcs : checkDecomposeTermEqReduction registry next ctx p q = none) :
    (∀ m, p ≠ .metaVar m) ∧ ∀ m, q ≠ .metaVar m := by
  have hcon : ctx.contains (Constraint.eqTerm p q) = true :=
    List.contains_iff_mem.mpr (eqTerm_mem_of_mem_readCtx hp)
  have hdefs : ctxDefs registry.theory (readCtx ctx) = ctxDefs registry.theory ctx :=
    ctxDefs_expand _ _
  have hpr' : resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) p = p := by
    rw [← hdefs]; exact hpr
  have hqr' : resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) q = q := by
    rw [← hdefs]; exact hqr
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · subst hm
    simp [checkDecomposeTermEqReduction, decomposeResolved, hpr'] at hcs
    exact hcs.1 (eqTerm_mem_of_mem_readCtx hp)
  · subst hm
    cases p <;> simp_all [checkDecomposeTermEqReduction, decomposeResolved]

/-- `occursPair` does not read the order of its two sides. -/
theorem occursPair_metaVar_comm (argwise : Sig.FunSym → Bool) (m : TermMetaId)
    (R : Sig.GTermPattern) : occursPair argwise R (.metaVar m) = occursPair argwise (.metaVar m) R := by
  cases R <;> rfl

/-- **An equation of patterns without destructors that the leaf has as the checker writes it**:
the leaf has it as it is, or with each side as the engine reads a term, which fails where the
equation does (`equated_of_toNormal_eqTerm`) and is no larger after the definitions, where
normalization makes no such pattern larger under any instance (`hsize`). -/
theorem eqTerm_of_toNormal_mem {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hsize : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern),
      t.constructorOnly = true →
        sizeOf ((normNodeTerm registry.theory t).subst θ) ≤ sizeOf (t.subst θ))
    {a b : Sig.GTermPattern} (ha : a.constructorOnly = true) (hb : b.constructorOnly = true)
    (h : (Constraint.eqTerm a b).toNormal registry.theory ∈ readCtx ctx) :
    ∃ a' b', Constraint.eqTerm a' b' ∈ readCtx ctx ∧
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) a' b' =
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) a b ∧
      sizeOf (resolvedIn registry ctx a') ≤ sizeOf (resolvedIn registry ctx a) ∧
      sizeOf (resolvedIn registry ctx b') ≤ sizeOf (resolvedIn registry ctx b) := by
  rcases Constraint.toNormal_eqTerm registry.theory a b with e | e
  · rw [e] at h
    exact ⟨a, b, h, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · have he := equated_of_toNormal_eqTerm registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) e
    rw [e] at h
    refine ⟨_, _, h, he, ?_, ?_⟩
    · simp only [resolvedIn]
      rw [resolveN_eq_subst _ _ (normNodeTerm registry.theory a), resolveN_eq_subst _ _ a]
      exact hsize _ a ha
    · simp only [resolvedIn]
      rw [resolveN_eq_subst _ _ (normNodeTerm registry.theory b), resolveN_eq_subst _ _ b]
      exact hsize _ b hb

/-- **The engine reads a metavariable as itself**: it encodes it as a name, which the carrier
fixes. -/
theorem normNodeTerm_metaVar (T : GTheory Sig) (m : TermMetaId) :
    normNodeTerm T (.metaVar m) = .metaVar m := by
  have hq : normPat T (.metaVar m) = .metaVar m := by
    unfold normPat
    have hn : T.normTerm (GTermPattern.metaVar m : Sig.GTermPattern).encode =
        (GTermPattern.metaVar m : Sig.GTermPattern).encode := by
      simp only [GTermPattern.encode]
      exact T.atomsFixed.1 _
    rw [hn, GTermPattern.decode_encode]
  unfold normNodeTerm
  split
  · rfl
  · rw [normBelow_eq, hq]
    split <;> rfl

/-- **A fresh name is read as it stands**, as a metavariable is (`normNodeTerm_metaVar`): the
normalizer fixes the atom that encodes it (`GTheory.atomsFixed`). -/
theorem normNodeTerm_fresh (T : GTheory Sig) (k : Nat) :
    normNodeTerm T (.fresh k) = .fresh k := by
  have hq : normPat T (.fresh k) = .fresh k := by
    unfold normPat
    have hn : T.normTerm (GTermPattern.fresh k : Sig.GTermPattern).encode =
        (GTermPattern.fresh k : Sig.GTermPattern).encode := by
      simp only [GTermPattern.encode]
      exact T.atomsFixed.1 _
    rw [hn, GTermPattern.decode_encode]
  unfold normNodeTerm
  split
  · rfl
  · rw [normBelow_eq, hq]
    split <;> rfl

/-- **Where the search has no move, an equation of the leaf that fails is one of two kinds**, in a
well-formed context without destructors, where every equation that fails is between sides the
definitions leave alone (`hres`, which the search's substitution of definitions gives,
`resolved_of_eager`): an equation the checker does not decompose whose heads do not clash and one
of whose sides has a head the carrier does not normalize argument-wise (`hstep`), or the equation
of a metavariable with a term that has it inside, not below argument-wise heads only (`hoccurs`).
Each kind answers with `Res`, and may read the same conclusion for every smaller equation.  By
induction on the size of the two sides after the definitions: the decomposition of an equation that
fails, which the search proposes, adds nothing the leaf lacks, so the leaf has the equations of
the arguments, one of which fails, and is smaller; of a metavariable's equation, the leaf has the
resolved one, which the definitions do not read, and the occurs check closes the leaf where the
metavariable is below argument-wise heads only (`occursClash`).  An equation the checker does not
decompose is closed where its heads clash; else, at argument-wise heads, it is of two applications
of one head with two arities or of two names (`shape_of_undecomposed`): two different names close
the leaf by `atomDistinctClash` (`leafCloses_of_names`), and two applications of one head have one
arity in a well-formed context, each at the head's arity.  Over a carrier argument-wise at every
constructor neither kind occurs (`not_equation_of_noMove`); over one with ground equations, the
moves and closers at the ground heads answer them where no side is at a head of the base
(`groundEquation_of_noMove`).  A case adds its
equations in normal form: the leaf has each with its sides as the engine reads terms, which fails
where the equation does (`equated_of_toNormal_eqTerm`), and which the carrier's normalization
makes no larger after the definitions (`hsize`), so the induction goes on with it. -/
theorem equation_of_noMove {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {Res : Prop} (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false)
    (hsh : Passes ShapeTest.scope ctx)
    (hsize : ∀ (θ : TermMetaId → Sig.GTermPattern) (t : Sig.GTermPattern),
      t.constructorOnly = true →
        sizeOf ((normNodeTerm registry.theory t).subst θ) ≤ sizeOf (t.subst θ))
    (hres : ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      resolvedIn registry ctx p = p ∧ resolvedIn registry ctx q = q)
    (hstep : ∀ n, (∀ k < n, ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
        sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) ≤ k → Res) →
      ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
        resolvedIn registry ctx p = p → resolvedIn registry ctx q = q →
        checkDecomposeTermEqReduction registry next ctx p q = none →
        HeadsClash registry ctx p q = false →
        (∃ f as, (p = .func f as ∨ q = .func f as) ∧ registry.theory.argwise f = false) →
        sizeOf p + sizeOf q ≤ n → Res)
    (hoccurs : ∀ m R, (Constraint.eqTerm (.metaVar m) R ∈ readCtx ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx ctx) →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar m) R = false →
      resolvedIn registry ctx (.metaVar m) = .metaVar m → resolvedIn registry ctx R = R →
      R ≠ .metaVar m → occursPair registry.theory.argwise (.metaVar m) R = false →
      (∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
        sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) <
          sizeOf (GTermPattern.metaVar m : Sig.GTermPattern) + sizeOf R → Res) → Res) :
    ∀ n p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) ≤ n → Res := by
  -- the sides of an equation of the leaf, and what the definitions resolve them to, have no
  -- destructor
  have hsc : ∀ {p q}, Constraint.eqTerm p q ∈ readCtx ctx →
      p.passes ShapeTest.scope = true ∧ q.passes ShapeTest.scope = true := fun hpq => by
    have := hsh.expand _ hpq
    simpa only [Constraint.eqTerm, Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace,
      TraceFormula.passes, Bool.and_eq_true] using this
  have hrsc : ∀ r : Sig.GTermPattern, r.passes ShapeTest.scope = true →
      (resolvedIn registry ctx r).constructorOnly = true := fun r hr =>
    GTermPattern.constructorOnly_of_scope (Passes.resolveN registry.theory hsh.expand _ hr)
  have hargs : ∀ {f : Sig.FunSym} {cs : List Sig.GTermPattern},
      (GTermPattern.func f cs).constructorOnly = true → ∀ c ∈ cs, c.constructorOnly = true :=
    fun h c hc => by
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      exact h.2 c hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hp hne hn
  have hfix : ∀ x, resolvedIn registry ctx (resolvedIn registry ctx x) =
      resolvedIn registry ctx x := resolveN_ctxDefs_resolveN _ _
  cases hcs : checkDecomposeTermEqReduction registry next ctx p q with
  | none =>
      cases hc : HeadsClash registry ctx (resolvedIn registry ctx p) (resolvedIn registry ctx q)
      · -- the sides are as the leaf records them
        obtain ⟨hpr, hqr⟩ := hres p q hp hne
        rw [hpr, hqr] at hc
        by_cases hsides : ∀ f as, (p = .func f as ∨ q = .func f as) →
            registry.theory.argwise f = true
        · -- at argument-wise heads: two names, which a closer closes, since two applications of
          -- one head have one arity in a well-formed context
          rcases shape_of_undecomposed hsides hp hpr hqr hcs hc with
            ⟨f, as, bs, rfl, rfl, hl⟩ | ⟨hpn, hqn⟩
          · have hw := hsh _ (eqTerm_mem_of_mem_readCtx hp)
            simp only [Constraint.eqTerm, Constraint.passes, NNFFormula.passes,
              FormulaAtom.toTrace, TraceFormula.passes, Bool.and_eq_true] at hw
            exact absurd ((GTermPattern.length_of_scope hw.1).trans
              (GTermPattern.length_of_scope hw.2).symm) hl
          · -- two names, different since the equation fails: the closer of distinct names
            have hpq : p ≠ q := fun h => by
              subst h
              rw [equated_of_resolvedIn rfl] at hne
              cases hne
            rw [leafCloses_of_names hp hpn hqn hpq] at hlc
            cases hlc
        · -- a side at a head the carrier does not normalize argument-wise
          simp only [not_forall, Bool.not_eq_true] at hsides
          obtain ⟨f, as, hside, hf⟩ := hsides
          exact hstep n ih p q hp hne hpr hqr hcs hc ⟨f, as, hside, hf⟩ (by rwa [hpr, hqr] at hn)
      · rw [leafCloses_of_headsClash hp hc] at hlc
        cases hlc
  | some cs =>
  rcases checkDecomposeTermEq_cases hcs with
    ⟨f, as, bs, rfl, rfl, hl, hg, rfl⟩ | ⟨f, as, bs, hpf, hqf, hl, hg, rfl⟩ |
      ⟨m, hpm, rfl⟩ | ⟨m, hqm, rfl⟩
  · -- two applications as recorded: the leaf has every argument equation, and one fails
    have hr := decomposeTermEq_mem_completionMoves (memo := memo) hp hne
      (.inl ⟨f, _, _, resolveN_func_map _ f as, resolveN_func_map _ f bs, by simp [hl]⟩)
    have hall := mem_readCtx_of_noMove hm hr hcs fun k hk => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk
      rfl
    obtain ⟨x, hx, hxne⟩ := exists_not_equated_of_func (argwise_of_sharpTermGate hg) hl hne
    have hpq := hsc hp
    obtain ⟨a', b', hin', heq', hsa, hsb⟩ := eqTerm_of_toNormal_mem hsize
      (hargs (GTermPattern.constructorOnly_of_scope hpq.1) _ (List.of_mem_zip hx).1)
      (hargs (GTermPattern.constructorOnly_of_scope hpq.2) _ (List.of_mem_zip hx).2)
        (hall (Constraint.eqTerm x.1 x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩))
    refine ih _ ?_ a' b' hin' (heq'.trans hxne) le_rfl
    have h₁ : sizeOf (resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) x.1) <
        sizeOf (GTermPattern.func f (as.map (resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1)))) :=
      sizeOf_lt_func (List.mem_map.mpr ⟨x.1, (List.of_mem_zip hx).1, rfl⟩)
    have h₂ : sizeOf (resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) x.2) <
        sizeOf (GTermPattern.func f (bs.map (resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1)))) :=
      sizeOf_lt_func (List.mem_map.mpr ⟨x.2, (List.of_mem_zip hx).2, rfl⟩)
    simp only [resolvedIn] at hn hsa hsb ⊢
    rw [resolveN_func_map _, resolveN_func_map _] at hn
    omega
  · -- two applications as resolved: the same, with the resolved arguments, which resolve to
    -- themselves
    have hr := decomposeTermEq_mem_completionMoves (memo := memo) hp hne
      (.inl ⟨f, as, bs, hpf, hqf, hl⟩)
    have hall := mem_readCtx_of_noMove hm hr hcs fun k hk => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk
      rfl
    have hpq := hsc hp
    have hpco := hrsc p hpq.1
    have hqco := hrsc q hpq.2
    rw [hpf] at hpco
    rw [hqf] at hqco
    have hne' := equated_resolveN (registry := registry) (ctx := readCtx ctx) p q
    simp only [resolvedIn] at hpf hqf
    rw [hpf, hqf, hne] at hne'
    obtain ⟨x, hx, hxne⟩ := exists_not_equated_of_func (argwise_of_sharpTermGate hg) hl hne'
    -- the arguments of a resolved application resolve to themselves
    have hfixa : ∀ {cs : List Sig.GTermPattern}, resolvedIn registry ctx (.func f cs) = .func f cs →
        ∀ c ∈ cs, resolvedIn registry ctx c = c := by
      intro cs hcs c hc
      simp only [resolvedIn] at hcs ⊢
      rw [resolveN_func_map _] at hcs
      simp only [GTermPattern.func.injEq, true_and] at hcs
      exact eq_of_map_eq_self hcs c hc
    have hpr : resolvedIn registry ctx (.func f as) = .func f as := by
      simp only [resolvedIn]
      rw [← hpf, resolveN_ctxDefs_resolveN]
    have hqr : resolvedIn registry ctx (.func f bs) = .func f bs := by
      simp only [resolvedIn]
      rw [← hqf, resolveN_ctxDefs_resolveN]
    obtain ⟨a', b', hin', heq', hsa, hsb⟩ := eqTerm_of_toNormal_mem hsize
      (hargs hpco _ (List.of_mem_zip hx).1) (hargs hqco _ (List.of_mem_zip hx).2)
        (hall (Constraint.eqTerm x.1 x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩))
    refine ih _ ?_ a' b' hin' (heq'.trans hxne) le_rfl
    rw [hfixa hpr x.1 (List.of_mem_zip hx).1] at hsa
    rw [hfixa hqr x.2 (List.of_mem_zip hx).2] at hsb
    have h₁ := sizeOf_lt_func (f := f) (List.of_mem_zip hx).1
    have h₂ := sizeOf_lt_func (f := f) (List.of_mem_zip hx).2
    simp only [resolvedIn] at hn hsa hsb ⊢
    rw [hpf, hqf] at hn
    omega
  · -- a metavariable after the definitions: the leaf has its resolved equation, which the
    -- definitions do not read, so the occurs check closes the leaf where it applies
    have hr := decomposeTermEq_mem_completionMoves (memo := memo) hp hne
      (.inr (.inl ⟨m, hpm⟩))
    have hall := mem_readCtx_of_noMove hm hr hcs fun k hk => by
      rw [List.mem_singleton.mp hk]
      rfl
    have heq : equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar m)
          (resolvedIn registry ctx q) = false := by
      have := equated_resolveN (registry := registry) (ctx := readCtx ctx) p q
      simp only [resolvedIn] at hpm
      rw [hpm, hne] at this
      exact this
    -- the leaf has the equation as the checker writes it: of `?m`, which the engine reads as
    -- itself, with a side that fails as the resolved one does
    obtain ⟨R, hin, heqR, hRs⟩ : ∃ R, Constraint.eqTerm (.metaVar m) R ∈ readCtx ctx ∧
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar m) R = false ∧
        sizeOf (resolvedIn registry ctx R) ≤
          sizeOf (resolvedIn registry ctx (resolvedIn registry ctx q)) := by
      have hin := hall _ (List.mem_singleton_self _)
      rcases Constraint.toNormal_eqTerm registry.theory (.metaVar m) (resolvedIn registry ctx q)
        with e | e
      · rw [e] at hin
        exact ⟨_, hin, heq, Nat.le_refl _⟩
      · have he := equated_of_toNormal_eqTerm registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) e
        rw [e, normNodeTerm_metaVar] at hin
        rw [normNodeTerm_metaVar] at he
        refine ⟨_, hin, he.trans heq, ?_⟩
        simp only [resolvedIn]
        rw [resolveN_eq_subst _ _ (normNodeTerm registry.theory _),
          resolveN_eq_subst _ _ (resolveN _ _ q)]
        exact hsize _ _ (hrsc q (hsc hp).2)
    obtain ⟨hmr, hRr⟩ := hres _ _ hin heqR
    have hR : R ≠ .metaVar m := fun h => by
      rw [h, equated_of_resolvedIn rfl] at heqR
      cases heqR
    -- the equation of `?m` is no larger than the one the induction is at
    have hbound : sizeOf (GTermPattern.metaVar m : Sig.GTermPattern) + sizeOf R ≤ n := by
      rw [hRr, hfix] at hRs
      rw [hpm] at hn
      omega
    cases ho : occursPair registry.theory.argwise (.metaVar m) R
    · exact hoccurs m _ (.inl hin) heqR hmr hRr hR ho fun p' q' h₁ h₂ h₃ =>
        ih _ (by omega) p' q' h₁ h₂ le_rfl
    · rw [leafCloses_of_occursPair hin (.inl ⟨m, rfl⟩) hmr hRr ho] at hlc
      cases hlc
  · have hr := decomposeTermEq_mem_completionMoves (memo := memo) hp hne
      (.inr (.inr ⟨m, hqm⟩))
    have hall := mem_readCtx_of_noMove hm hr hcs fun k hk => by
      rw [List.mem_singleton.mp hk]
      rfl
    have heq : equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar m)
          (resolvedIn registry ctx p) = false := by
      have := equated_resolveN (registry := registry) (ctx := readCtx ctx) p q
      simp only [resolvedIn] at hqm
      rw [hqm, hne, equated_comm] at this
      exact this
    obtain ⟨R, hin, heqR, hRs⟩ : ∃ R, Constraint.eqTerm R (.metaVar m) ∈ readCtx ctx ∧
        equated registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar m) R = false ∧
        sizeOf (resolvedIn registry ctx R) ≤
          sizeOf (resolvedIn registry ctx (resolvedIn registry ctx p)) := by
      have hin := hall _ (List.mem_singleton_self _)
      rcases Constraint.toNormal_eqTerm registry.theory (resolvedIn registry ctx p) (.metaVar m)
        with e | e
      · rw [e] at hin
        exact ⟨_, hin, heq, Nat.le_refl _⟩
      · have he := equated_of_toNormal_eqTerm registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) e
        rw [e, normNodeTerm_metaVar] at hin
        rw [normNodeTerm_metaVar] at he
        refine ⟨_, hin, ?_, ?_⟩
        · rw [equated_comm, he, equated_comm]
          exact heq
        · simp only [resolvedIn]
          rw [resolveN_eq_subst _ _ (normNodeTerm registry.theory _),
            resolveN_eq_subst _ _ (resolveN _ _ p)]
          exact hsize _ _ (hrsc p (hsc hp).1)
    obtain ⟨hRr, hmr⟩ := hres _ _ hin (by rw [equated_comm]; exact heqR)
    have hR : R ≠ .metaVar m := fun h => by
      rw [h, equated_of_resolvedIn rfl] at heqR
      cases heqR
    -- the equation of `?m` is no larger than the one the induction is at
    have hbound : sizeOf (GTermPattern.metaVar m : Sig.GTermPattern) + sizeOf R ≤ n := by
      rw [hRr, hfix] at hRs
      rw [hqm] at hn
      omega
    cases ho : occursPair registry.theory.argwise (.metaVar m) R
    · exact hoccurs m _ (.inr hin) heqR hmr hRr hR ho fun p' q' h₁ h₂ h₃ =>
        ih _ (by omega) p' q' h₁ h₂ le_rfl
    · rw [← occursPair_metaVar_comm] at ho
      rw [leafCloses_of_occursPair hin (.inr ⟨m, rfl⟩) hRr hmr ho] at hlc
      cases hlc

/-- **Where the search has no move, every equation of the leaf holds after the definitions**, as
the search reads them, in a well-formed context without destructors over a carrier argument-wise
at every symbol that is no destructor, where every equation that fails is between sides the
definitions leave alone (`hres`, which the search's substitution of definitions gives,
`resolved_of_eager`): of the two kinds of equation `equation_of_noMove` leaves, neither occurs.
A side's head applies no destructor, so the carrier is argument-wise there; and a metavariable
the definitions do not read is below constructors only in the other side
(`occursPair_of_unread`). -/
theorem not_equation_of_noMove {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hm : acceptedMoves registry D ctx memo next = [])
    (hlc : leafCloses registry ctx = false)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hsh : Passes ShapeTest.scope ctx)
    (hres : ∀ p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      resolvedIn registry ctx p = p ∧ resolvedIn registry ctx q = q) :
    ∀ n p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) ≤ n → False := by
  -- the carrier normalizes an application of a constructor argument by argument, so the engine
  -- reads a pattern without destructors as it is
  have hcn : registry.theory.NormArgwiseOnConstructors := fun f hf args =>
    registry.theory.argwise_sound f (hargwise f hf) args
  refine equation_of_noMove hm hlc hsh
    (fun θ t ht => Nat.le_of_eq (by rw [normNodeTerm_of_constructorOnly hcn ht])) hres ?_ ?_
  · -- every head of a side applies no destructor, so the carrier is argument-wise there
    intro _ _ p q hp _ _ _ _ _ ⟨f, as, hside, hf⟩ _
    have hw := Constraint.constructorOnly_of_scope (hsh _ (eqTerm_mem_of_mem_readCtx hp))
    simp only [Constraint.eqTerm, Constraint.constructorOnly, NNFFormula.constructorOnly,
      FormulaAtom.toTrace, TraceFormula.constructorOnly, Bool.and_eq_true] at hw
    have hco : (GTermPattern.func f as).constructorOnly = true := by
      rcases hside with rfl | rfl
      · exact hw.1
      · exact hw.2
    rw [GTermPattern.constructorOnly_func, Bool.and_eq_true] at hco
    rw [hargwise f (by simpa using hco.1)] at hf
    cases hf
  · intro m R hin _ hm' hR hne ho _
    rw [(occursPair_of_unread hargwise hsh hin hm' hR hne).1] at ho
    cases ho

end Tamalean.Core.Refutation.Search
