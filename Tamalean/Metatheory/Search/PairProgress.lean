module

public import Tamalean.Metatheory.Search.AttackerMoves
import Tamalean.Metatheory.Search.ArgwiseMatch
import Tamalean.Metatheory.Search.EvaluationProgress
import Tamalean.Metatheory.Search.Resolution
import Tamalean.Metatheory.Search.UniversalsHold
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound

/-!
# Progress at an equation between pairs

The definitions of a leaf are read off its equations below the symbols at which the carrier
normalizes argument-wise (`ctxEqPairs`, `alignArgwise`): `<exp(?2, ?3), ?1> = <?0, ?1>` defines
`?0` as `exp(?2, ?3)`, and `<?2·?3, ?1> = <?0, ?1>` as `?2·?3`.  Where the leaf does not have the
equation of such a definition as it stands, by an application of a symbol with a table the search
splits on or of a group's symbol, the search decomposes the equation it is read off, at every step
(`argwiseEquationMoves`, among `equationMoves`), as Tamarin's unification splits an equation
between pairs where it adds it, and its equation store again after every substitution
(`solveTermEqs`).

This file proves that such a leaf has a move (`acceptedMoves_ne_nil_of_aligned`).  Along the
alignment from the equation of the leaf down to the pair of the definition, the first equation of
two arguments the leaf lacks is one the decomposition of the equation above it adds; the leaf is
in normal form (`Ctx.Normal`), and the arguments of an application in normal form at an
argument-wise symbol are in normal form (`normNodeTerm_args_of_argwise`), so it adds that
equation as it stands, which the progress test reads.  The decomposition is `decomposeTermEq`,
whose soundness the checker has (`decomposeTermEq_sound`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Metatheory.Refutation.Search.AttackerMoves

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Normal forms below an argument-wise head -/

/-- **The arguments of an application read as it stands at an argument-wise symbol are read as
they stand** (`normNodeTerm`): where the reading takes the open normal form, the arguments are
open normal forms (`normPat_args_of_gate`) and pass the shape tests the application passes, and
where it does not, it reads each argument. -/
theorem normNodeTerm_args_of_argwise {T : GTheory Sig} {f : Sig.FunSym}
    (hf : T.argwise f = true) {as : List Sig.GTermPattern}
    (h : normNodeTerm T (.func f as) = .func f as) : ∀ a ∈ as, normNodeTerm T a = a := by
  intro a ha
  unfold normNodeTerm at h ⊢
  split
  · rfl
  rename_i hs
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
  cases hacc : normAccepts (Search.normPat T (.func f as)) (.func f as)
  · rw [normBelow_of_not_accepts hacc] at h
    simp only [belowArgs, GTerm.func.injEq, true_and] at h
    exact eq_of_map_eq_self h a ha
  · rw [normBelow_of_accepts hacc] at h
    have hgate : argwiseGate T f = true := by simp [argwiseGate, hf]
    have hpa := normPat_args_of_gate hgate h a ha
    have hpass : a.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) = true := by
      rw [h] at hacc
      simp only [normAccepts, Bool.and_eq_true, GTermPattern.passes_func,
        List.all_eq_true] at hacc
      exact hacc.1.1.2 a ha
    have hacc' : normAccepts (Search.normPat T a) a = true := by
      rw [hpa]
      simp [normAccepts, hpass]
    rw [normBelow_of_accepts hacc', hpa]

/-- An equation in normal form has its sides read as they stand. -/
theorem normNodeTerm_of_toNormal_eqTerm {T : GTheory Sig} {l r : Sig.GTermPattern}
    (h : (Constraint.eqTerm l r).toNormal T = Constraint.eqTerm l r) :
    normNodeTerm T l = l ∧ normNodeTerm T r = r := by
  by_cases hs : T.constructorStructural = true
  · simp [normNodeTerm, hs]
  by_cases ha : (Constraint.eqTerm l r).argwiseOnly T = true
  · simp only [Constraint.eqTerm, Constraint.argwiseOnly, NNFFormula.argwiseOnly,
      Bool.and_eq_true] at ha
    exact ⟨normNodeTerm_of_evalNormal T ha.1, normNodeTerm_of_evalNormal T ha.2⟩
  · have ha' : Constraint.argwiseOnly T (.formula (.atom true (.mEq l r))) = false := by
      simpa [Constraint.eqTerm] using ha
    simp only [Constraint.toNormal, hs, Bool.false_or, Constraint.eqTerm, ha', Bool.false_eq_true,
      ↓reduceIte, NNFFormula.toNormal, FormulaAtom.toNormal, GTermPattern.normFree_nil,
      Constraint.formula.injEq, NNFFormula.atom.injEq, FormulaAtom.mEq.injEq, true_and] at h
    exact h

/-- An equation whose sides are read as they stand is in normal form. -/
theorem toNormal_eqTerm_of_normNodeTerm {T : GTheory Sig} {l r : Sig.GTermPattern}
    (hl : normNodeTerm T l = l) (hr : normNodeTerm T r = r) :
    (Constraint.eqTerm l r).toNormal T = Constraint.eqTerm l r := by
  unfold Constraint.toNormal
  split
  · rfl
  · simp [Constraint.eqTerm, NNFFormula.toNormal, FormulaAtom.toNormal, hl, hr]

/-- **An equation of two arguments of an equation in normal form between applications of an
argument-wise symbol is in normal form.** -/
theorem toNormal_eqTerm_arg {T : GTheory Sig} {f : Sig.FunSym} (hf : T.argwise f = true)
    {as bs : List Sig.GTermPattern}
    (h : (Constraint.eqTerm (.func f as) (.func f bs)).toNormal T =
      Constraint.eqTerm (.func f as) (.func f bs))
    {a b : Sig.GTermPattern} (hab : (a, b) ∈ as.zip bs) :
    (Constraint.eqTerm a b).toNormal T = Constraint.eqTerm a b := by
  obtain ⟨hl, hr⟩ := normNodeTerm_of_toNormal_eqTerm h
  exact toNormal_eqTerm_of_normNodeTerm
    (normNodeTerm_args_of_argwise hf hl a (List.of_mem_zip hab).1)
    (normNodeTerm_args_of_argwise hf hr b (List.of_mem_zip hab).2)

/-! ## The alignment of an equation -/

/-- A pair of a list zipped with itself is one element twice. -/
theorem eq_of_mem_zip_self {α : Type} : ∀ {l : List α} {a b : α}, (a, b) ∈ l.zip l → a = b
  | [], _, _, h => by cases h
  | c :: cs, a, b, h => by
      rw [List.zip_cons_cons] at h
      rcases List.mem_cons.mp h with h | h
      · cases h; rfl
      · exact eq_of_mem_zip_self h

/-- **The alignment of an equation of a term with itself pairs each part with itself.** -/
theorem eq_of_mem_alignArgwise_self {argwise : Sig.FunSym → Bool} :
    ∀ (n : Nat) (t : Sig.GTermPattern) {p q : Sig.GTermPattern},
      (p, q) ∈ alignArgwise argwise n t t → p = q
  | 0, t, p, q, h => by
      simp only [alignArgwise, List.mem_singleton, Prod.mk.injEq] at h
      rw [h.1, h.2]
  | n + 1, t, p, q, h => by
      simp only [alignArgwise] at h
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h
        rw [h.1, h.2]
      · cases t with
        | func f as =>
            simp only at h
            split at h
            · obtain ⟨⟨a, b⟩, hab, h⟩ := List.mem_flatMap.mp h
              obtain rfl := eq_of_mem_zip_self hab
              exact eq_of_mem_alignArgwise_self n a h
            · cases h
        | metaVar _ | fresh _ | const _ => simp at h

/-- **The alignment to a depth is part of the alignment to a larger one.** -/
theorem alignArgwise_mono {argwise : Sig.FunSym → Bool} :
    ∀ {n m : Nat} {l r p q : Sig.GTermPattern}, (p, q) ∈ alignArgwise argwise n l r → n ≤ m →
      (p, q) ∈ alignArgwise argwise m l r
  | 0, m, l, r, p, q, h, _ => by
      simp only [alignArgwise, List.mem_singleton] at h
      rw [h]
      cases m <;> simp [alignArgwise]
  | n + 1, 0, _, _, _, _, _, hle => absurd hle (by omega)
  | n + 1, m + 1, l, r, p, q, h, hle => by
      simp only [alignArgwise] at h ⊢
      rcases List.mem_cons.mp h with h | h
      · exact List.mem_cons.mpr (.inl h)
      refine List.mem_cons_of_mem _ ?_
      cases l with
      | metaVar _ | fresh _ | const _ => simp at h
      | func f as =>
      cases r with
      | metaVar _ | fresh _ | const _ => simp at h
      | func g bs =>
        simp only at h ⊢
        split at h
        · rename_i hc
          split
          · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp h
            exact List.mem_flatMap.mpr ⟨x, hx, alignArgwise_mono hm (by omega)⟩
          · rename_i hn
            exact absurd hc hn
        · cases h

/-! ## The tier that applies the equations -/

/-- **Where `rankedMoves` offers no move, every move on the equations the checker accepts adds
nothing the expansion lacks**: the simplification tiers take the first move of `equationMoves`
whose cases they keep are none or progress, alone, where every tier before it has no move
(`simplificationMove?`). -/
theorem equationTier_of_rankedMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : rankedMoves registry D ctx memo next = []) {r : Reduction Sig}
    (hr : r ∈ equationMoves registry ctx) {cs : List (Supply × Ctx Sig)}
    (hc : prunedCases registry next ctx r = some cs) :
    cs ≠ [] ∧ progresses ctx cs (readCtx ctx) = false := by
  have hs : simplificationMove? registry D ctx memo next = none := by
    unfold rankedMoves at h
    split at h
    · cases h
    · assumption
  unfold simplificationMove? laterSimplificationMove? at hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  rename_i hnone
  have := List.findSome?_eq_none_iff.mp hnone r hr
  rw [hc] at this
  cases cs with
  | nil => simp at this
  | cons c cs =>
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      simp only at this
      split at this
      · cases this
      · rename_i hp
        simpa using hp

/-- **The decomposition of an equation between applications of one symbol at which the carrier
normalizes argument-wise is a move on the equations**, where the expansion lacks the equation of
two different arguments as it stands and the equation hides a definition the evaluation reads:
past the first step, `argwiseEquationMoves` proposes it, and before it, `decomposeTermEqMoves`
proposes every such decomposition. -/
theorem decomposeTermEq_mem_equationMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {f : Sig.FunSym} {as bs : List Sig.GTermPattern}
    (hp : Constraint.eqTerm (.func f as) (.func f bs) ∈ readCtx ctx)
    (hlen : as.length = bs.length) (hg : sharpTermGate registry (.func f as) = true)
    {a b : Sig.GTermPattern} (hab : (a, b) ∈ as.zip bs) (hne : a ≠ b)
    (hnot : Constraint.eqTerm a b ∉ readCtx ctx)
    (hhid : ∃ p q, (p, q) ∈ alignArgwise registry.theory.argwise alignDepth (.func f as)
      (.func f bs) ∧ hidesDefinition registry.theory (readCtx ctx) p q = true) :
    Reduction.decomposeTermEq (.func f as) (.func f bs) ∈ equationMoves registry ctx := by
  have hpq : (GTermPattern.func f as, GTermPattern.func f bs) ∈ eqTermList (readCtx ctx) :=
    List.mem_filterMap.mpr ⟨_, hp, rfl⟩
  unfold equationMoves
  dsimp only
  split
  · unfold argwiseEquationMoves
    refine List.mem_filterMap.mpr ⟨_, hpq, ?_⟩
    dsimp only
    split
    · rfl
    · rename_i hn
      exfalso
      apply hn
      simp only [Bool.and_eq_true]
      obtain ⟨p, q, hm, hh⟩ := hhid
      refine ⟨⟨⟨⟨by simp, by simp [hlen]⟩, hg⟩, List.any_eq_true.mpr ⟨(a, b), hab, ?_⟩⟩,
        List.any_eq_true.mpr ⟨(p, q), hm, hh⟩⟩
      simp [hne, hnot]
  · split
    · rename_i hnil
      rw [List.isEmpty_iff.mp hnil] at hpq
      cases hpq
    · refine List.mem_append_left _ ?_
      unfold decomposeTermEqMoves
      rw [SolvedForm.readCtx_readCtx]
      refine List.mem_filterMap.mpr ⟨_, hpq, ?_⟩
      simp [hlen]

/-- **The checker decomposes an equation of the context between applications of one symbol at
which the carrier normalizes argument-wise** into the equations of their arguments. -/
theorem checkDecomposeTermEqReduction_func {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {f : Sig.FunSym} {as bs : List Sig.GTermPattern}
    (hp : Constraint.eqTerm (.func f as) (.func f bs) ∈ ctx)
    (hlen : as.length = bs.length) (hg : sharpTermGate registry (.func f as) = true) :
    checkDecomposeTermEqReduction registry next ctx (.func f as) (.func f bs) =
      some [next.case registry.theory
        ((as.zip bs).map fun e => Constraint.eqTerm e.1 e.2) ctx] := by
  simp [checkDecomposeTermEqReduction, hg, hp, hlen]

/-! ## The move -/

/-- **A leaf in normal form that lacks the equation of a part of one of its equations, along the
alignment below argument-wise symbols, has a move**: the decomposition of the equation, or of
one of its arguments' equations the leaf has, that adds the first such equation it lacks. -/
theorem acceptedMoves_ne_nil_of_aligned {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hN : Ctx.Normal registry.theory ctx) :
    ∀ (n : Nat) (L R : Sig.GTermPattern) {p q : Sig.GTermPattern}, n ≤ alignDepth →
      (p, q) ∈ alignArgwise registry.theory.argwise n L R →
      Constraint.eqTerm L R ∈ ctx → p ≠ q → Constraint.eqTerm p q ∉ ctx →
      hidesDefinition registry.theory (readCtx ctx) p q = true →
      acceptedMoves registry D ctx memo next ≠ []
  | 0, L, R, p, q, _, h, hLR, _, hpq, _ => by
      simp only [alignArgwise, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact absurd hLR hpq
  | n + 1, L, R, p, q, hn, h, hLR, hne, hpq, hhid => by
      have hfull := alignArgwise_mono h hn
      simp only [alignArgwise] at h
      rcases List.mem_cons.mp h with h' | h'
      · simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact absurd hLR hpq
      clear h
      cases L with
      | metaVar _ | fresh _ | const _ => simp at h'
      | func f as =>
      cases R with
      | metaVar _ | fresh _ | const _ => simp at h'
      | func g bs =>
        simp only at h'
        split at h'
        · rename_i hcond
          obtain ⟨rfl, hf, hlen⟩ := hcond
          obtain ⟨⟨a, b⟩, hab, h⟩ := List.mem_flatMap.mp h'
          by_cases hin : Constraint.eqTerm a b ∈ ctx
          · exact acceptedMoves_ne_nil_of_aligned hN n a b (by omega) h hin hne hpq hhid
          -- the decomposition adds the equation of `a` and `b`, which the leaf lacks
          have hab' : a ≠ b := fun e => hne (eq_of_mem_alignArgwise_self n a (by subst e; exact h))
          have hnorm := toNormal_eqTerm_arg hf (hN _ hLR) hab
          have hraw : Constraint.eqTerm a b ∉ readCtx ctx := by
            intro hm
            rcases Ctx.mem_expand hm with hm | ⟨_, _, _, _, _, hm⟩
            · exact hin hm
            · simp [Constraint.eqTerm, Constraint.ltIdx] at hm
          have hnot : (Constraint.eqTerm a b).toNormal registry.theory ∉ readCtx ctx := by
            rw [hnorm]
            exact hraw
          have hg : sharpTermGate registry (.func f as) = true := by
            simp [sharpTermGate, headArgwise, hf]
          have hmem := decomposeTermEq_mem_equationMoves (Ctx.mem_expand_of_mem hLR rfl) hlen
            hg hab hab' hraw ⟨p, q, hfull, hhid⟩
          have hck := checkDecomposeTermEqReduction_func (next := next) hLR hlen hg
          rw [acceptedMoves_eq_rankedMoves]
          intro hr
          have hpr : progresses ctx [next.case registry.theory
              ((as.zip bs).map fun e => Constraint.eqTerm e.1 e.2) ctx] (readCtx ctx) = true :=
            FormulaMoves.progresses_case (k := Constraint.eqTerm a b)
              (List.mem_map.mpr ⟨(a, b), hab, rfl⟩) rfl hnot
          rcases FormulaMoves.progresses_filter (List.forall_mem_singleton.mpr hpr)
            (fun br => !prunedCase registry br.2) with hf' | hf'
          · have := (equationTier_of_rankedMoves hr hmem
              (by simp only [prunedCases, checkReductionFrom, hck, Option.map_some]; rw [hf'])).1
            exact this rfl
          · have := (equationTier_of_rankedMoves hr hmem
              (by simp only [prunedCases, checkReductionFrom, hck, Option.map_some]; rfl)).2
            rw [hf'] at this
            cases this
        · cases h'

/-! ## A definition read off an equation between pairs -/

variable {sorted : List TermMetaId}

/-- A definition reads one equation of the context, in one orientation or the other. -/
theorem orientWith_eq_some {defs : List (TermMetaId × Sig.GTermPattern)}
    {p : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (h : orientWith sorted defs p = some d) : p = (.metaVar d.1, d.2) ∨ p = (d.2, .metaVar d.1) := by
  obtain ⟨a, b⟩ := p
  unfold orientWith at h
  split at h <;> (repeat' split at h) <;> first | (cases h; done) | (cases h; simp_all)

/-- The definitions read off a list of equations, after those already read, are those, or
definitions of equations of the list. -/
theorem mem_foldl_addDef :
    ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern)) (defs : List (TermMetaId × Sig.GTermPattern))
      (d : TermMetaId × Sig.GTermPattern), d ∈ ps.foldl (addDef sorted) defs →
      d ∈ defs ∨ ((.metaVar d.1 : Sig.GTermPattern), d.2) ∈ ps ∨ (d.2, .metaVar d.1) ∈ ps
  | [], defs, d, h => .inl h
  | p :: ps, defs, d, h => by
      rw [List.foldl_cons] at h
      rcases mem_foldl_addDef ps _ d h with h | h | h
      · unfold addDef at h
        split at h
        · exact .inl h
        · rename_i d' hd'
          split at h
          · exact .inl h
          · rcases List.mem_cons.mp h with rfl | h
            · rcases orientWith_eq_some hd' with rfl | rfl
              · exact .inr (.inl List.mem_cons_self)
              · exact .inr (.inr List.mem_cons_self)
            · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr (List.mem_cons_of_mem _ h))

/-- **A definition of a context is one of its equations**, below the symbols at which the
carrier normalizes argument-wise (`ctxEqPairs`), in one orientation or the other. -/
theorem mem_ctxEqPairs_of_mem_ctxDefs {T : GTheory Sig} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : (x, t) ∈ ctxDefs T ctx) :
    (.metaVar x, t) ∈ ctxEqPairs T ctx ∨ (t, .metaVar x) ∈ ctxEqPairs T ctx := by
  rw [ctxDefs_eq_foldl] at h
  rcases mem_foldl_addDef _ [] _ h with h | h | h
  · cases h
  · exact .inl (List.mem_reverse.mp h)
  · exact .inr (List.mem_reverse.mp h)

/-- **A metavariable defined by an application, without the definition's equation as it stands,
has a move**, at a leaf in normal form, where the application's symbol has a table the search
splits on or is a symbol of a group the carrier records: the definition is read off an equation of
the leaf below argument-wise symbols (`mem_ctxEqPairs_of_mem_ctxDefs`), and the decomposition that
adds the first equation along that alignment the leaf lacks is a move
(`acceptedMoves_ne_nil_of_aligned`).  `isFresh(?0)` with `<exp(?2, ?3), ?1> = <?0, ?1>`, which
the substitution makes past the first step from `?5 = <?0, ?1>` and `?5 = <exp(?2, ?3), ?4>`: the
decomposition adds `exp(?2, ?3) = ?0`, whose evaluation (`defVariants`) is then a move.  With
`?2·?3` in place of `exp(?2, ?3)`, the decomposition adds `?2·?3 = ?0`, which the group solution
then solves for `?3` (`acceptedMoves_ne_nil_of_groupSolution`), and whose solution, which the
definitions skip, the search substitutes (`skippedSolutionMove?`). -/
theorem acceptedMoves_ne_nil_of_unequated {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} (hN : Ctx.Normal registry.theory ctx)
    {x : TermMetaId} {h : Sig.FunSym} {bs : List Sig.GTermPattern}
    (hd : defsSubst (ctxDefs registry.theory ctx) x = .func h bs)
    (hs : (splitVariantsOf registry.theory h bs.length).isSome = true ∨
      registry.theory.groups.any (·.headed (.func h bs)) = true)
    (heq : ¬ ∃ d ∈ ctx, isEquationOf (.func h bs) (.metaVar x) d = true) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  -- the expansion lacks the definition's equation, in either orientation
  have hnr : ∀ d, isEquationOf (.func h bs) (.metaVar x) d = true → d ∉ readCtx ctx :=
    fun d hd' hm => by
      rcases Ctx.mem_expand hm with hm | ⟨_, _, _, _, _, hm⟩
      · exact heq ⟨d, hm, hd'⟩
      · subst hm
        simp [isEquationOf, Constraint.ltIdx, Constraint.eqTerm] at hd'
  have h1 := hnr (Constraint.eqTerm (.metaVar x) (.func h bs)) (by simp [isEquationOf])
  have h2 := hnr (Constraint.eqTerm (.func h bs) (.metaVar x)) (by simp [isEquationOf])
  have hh : ∀ p q : Sig.GTermPattern, (p = .metaVar x ∧ q = .func h bs) ∨
      (p = .func h bs ∧ q = .metaVar x) →
      hidesDefinition registry.theory (readCtx ctx) p q = true := by
    rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hs with hs | hs <;>
      simp [hidesDefinition, hs, h1, h2]
  have hne : ∀ p q : Sig.GTermPattern, (p = .metaVar x ∧ q = .func h bs) ∨
      (p = .func h bs ∧ q = .metaVar x) → p ≠ q ∧ Constraint.eqTerm p q ∉ ctx := by
    rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨(fun e => by cases e), fun hm => heq ⟨_, hm, ?_⟩⟩ <;> simp [isEquationOf]
  have hpair : ∃ p q, ((p = .metaVar x ∧ q = .func h bs) ∨ (p = .func h bs ∧ q = .metaVar x)) ∧
      (p, q) ∈ ctxEqPairs registry.theory ctx := by
    rcases mem_ctxEqPairs_of_mem_ctxDefs (mem_of_defsSubst_eq_func hd) with hm | hm
    · exact ⟨_, _, .inl ⟨rfl, rfl⟩, hm⟩
    · exact ⟨_, _, .inr ⟨rfl, rfl⟩, hm⟩
  obtain ⟨p, q, hpq, hm⟩ := hpair
  obtain ⟨hpq', hnot⟩ := hne p q hpq
  obtain ⟨c, hc, hcm⟩ := List.mem_flatMap.mp hm
  split at hcm
  · rename_i L R
    exact acceptedMoves_ne_nil_of_aligned hN _ L R (Nat.le_refl _) hcm hc hpq' hnot (hh p q hpq)
  · cases hcm

end Tamalean.Metatheory.Refutation.Search
