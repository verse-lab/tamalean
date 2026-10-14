import Tamalean.Core.Search.EagerMoves
import Tamalean.Core.Search.RealizationSound

/-!
# An equation the leaf does not satisfy, and the decomposition the search takes

The solved check fails a leaf with an equation whose sides differ after its definitions, as the
search reads them (`equated`: one term after the definitions, or, where the carrier compares
open terms, equal modulo the theory; `Failure.equation`).  The search answers it by its
decomposition on the substituted sides (`decomposeTermEq`, from `resolvedEquationMoves`, among
the completion moves).  The checker accepts it at two applications of one head with the
equations of their arguments, where the carrier normalizes argument-wise at the head
(`sharpTermGate`), and at a side that is a metavariable after the definitions, with the
equation of the two sides as resolved (`decomposeResolved`).  This file shows that where the
search has no move, no equation of the leaf fails so, unless one of them is of a shape the
checker does not decompose, or is a metavariable's whose resolved equation the leaf has already
(`EquationUnanswered`; `not_equation_of_noMove`).

* **Comparing open terms does not depend on the offset of the encoding** above the fresh names
  of the two sides (`openEq_iff_offset`): under the open-comparison law, renaming the encoding's
  names keeps two normal forms equal (`normEval_of_normEncode`, which `openEq_sound` is at one
  offset).
* **`equated` is a congruence at a head the carrier normalizes argument-wise** (`equated_func`):
  the encodings of the two applications, at an offset above both, normalize to the applications
  of the arguments' normal forms, each at that same offset.
* **The decomposition adds what the leaf lacks, or a smaller equation of the leaf fails**: where
  its case adds nothing, the leaf has every argument equation, and one of them fails, the
  arguments being smaller (`sizeOf` after the definitions); so by induction on the size, the
  search has a move, the decomposition of the smallest equation that fails.  Where the checker
  does not decompose an equation, two heads that clash close the leaf (`sortedClash`,
  `leafCloses_of_headsClash`), and where a metavariable's resolved equation is the leaf's
  already, its occurring in the other side below argument-wise heads only does
  (`occursClash`, `leafCloses_of_occursPair`).

The resolution lemmas the proofs share with `Completeness.lean` are here (`resolveN_eq_subst`,
`ctxDefs_expand`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Resolution, as one substitution -/

/-- Substituting `σ` and then `τ` substitutes, for each metavariable, `τ` in its image. -/
theorem subst_subst (σ τ : TermMetaId → Sig.GTermPattern) :
    ∀ p : Sig.GTermPattern, (p.subst σ).subst τ = p.subst fun m => (σ m).subst τ := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => rfl
  | concrete t => rfl
  | func f args ih =>
      simp only [GTermPattern.subst_func, List.map_map, GTermPattern.func.injEq, true_and]
      exact List.map_congr_left fun a ha => ih a ha

/-- Two substitutions that agree on the metavariables of a pattern agree on it. -/
theorem subst_congr_metas {σ τ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, (∀ m ∈ p.metas, σ m = τ m) → p.subst σ = p.subst τ := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro h; exact h id (by simp)
  | concrete t => intro _; rfl
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func, GTermPattern.func.injEq, true_and]
      exact List.map_congr_left fun a ha => ih a ha fun m hm =>
        h m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)

/-- Substituting `σ` `k` times substitutes each metavariable's `k`-fold substitution. -/
theorem substIter_eq_subst (σ : TermMetaId → Sig.GTermPattern) :
    ∀ (k : Nat) (p : Sig.GTermPattern),
      substIter σ k p = p.subst fun m => substIter σ k (.metaVar m)
  | 0, p => (subst_eq_self p fun _ _ => rfl).symm
  | k + 1, p => by
      rw [substIter_succ', substIter_eq_subst σ k p, subst_subst]
      congr 1
      funext m
      rw [substIter_succ']

/-- Resolution is the substitution applied as often as there are definitions, where they have no
cycle. -/
theorem resolveN_eq_substIter_length {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (q : Sig.GTermPattern) :
    resolveN defs (defs.length + 1) q = substIter (defsSubst defs) defs.length q := by
  obtain ⟨j, he, hk⟩ := resolveN_eq_substIter_fixed hac q
  have hL := substIter_of_fixed (substIter_fixed hac q)
  rw [he, ← hk (max j defs.length) (Nat.le_max_left _ _),
    hL (max j defs.length) (Nat.le_max_right _ _)]

/-- **Resolving a metavariable resolves its definition**, where the definitions have no
cycle. -/
theorem resolveN_metaVar_step {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (a : TermMetaId) :
    resolveN defs (defs.length + 1) (.metaVar a) =
      resolveN defs (defs.length + 1) (defsSubst defs a) := by
  rw [resolveN_eq_substIter_length hac, resolveN_eq_substIter_length hac,
    ← substIter_of_fixed (substIter_fixed hac (.metaVar a)) (defs.length + 1) (Nat.le_succ _)]
  rfl

/-- **Resolving a pattern resolves each of its metavariables**, where the definitions have no
cycle: both are the substitution applied as often as there are definitions. -/
theorem resolveN_eq_subst {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs)
    (p : Sig.GTermPattern) :
    resolveN defs (defs.length + 1) p =
      p.subst fun m => resolveN defs (defs.length + 1) (.metaVar m) := by
  have key := resolveN_eq_substIter_length hac (defs := defs)
  rw [key p, substIter_eq_subst]
  congr 1
  funext m
  rw [key]

/-- The expansion of a context has its equations, in its order. -/
theorem ctxEqPairs_expand (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxEqPairs T ctx.expand = ctxEqPairs T ctx := by
  rcases Ctx.expand_eq_flatMap_or ctx with he | he
  swap
  · rw [he]
  rw [he]
  unfold ctxEqPairs
  rw [List.flatMap_assoc]
  congr 1
  funext c
  cases c
  case node s n =>
    refine List.flatMap_eq_nil_iff.mpr fun d hd => ?_
    simp only [Constraint.expandOne, Node.record, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hd
    rcases hd with rfl | ⟨F, -, hF⟩ | ⟨_, -, rfl⟩
    · rfl
    · unfold Node.recordPremise at hF
      split at hF <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hF <;>
        rcases hF with rfl | rfl <;> rfl
    · rfl
  all_goals simp [Constraint.expandOne, Constraint.ltIdx]

/-- The definitions of a context are its expansion's. -/
theorem ctxDefs_expand (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxDefs T ctx.expand = ctxDefs T ctx := by
  simp only [ctxDefs, ctxEqPairs_expand]

/-- A formula of a context's expansion that no node, edge or chain records is the context's:
the expansion adds rules, facts and positive orderings only. -/
theorem formula_mem_of_mem_readCtx {ctx : Ctx Sig} {φ : NNFFormula Sig}
    (h : Constraint.formula φ ∈ readCtx ctx) (hφ : ∀ s t, φ ≠ .atom true (.tLt s t)) :
    Constraint.formula φ ∈ ctx := by
  rcases Ctx.mem_expand h with h | ⟨u, n, -, hr⟩ | ⟨_, _, _, _, _, hr⟩
  · exact h
  · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hr
    rcases hr with hr | ⟨F, -, hF⟩ | ⟨_, -, hr⟩
    · cases hr
    · unfold Node.recordPremise at hF
      split at hF <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hF <;>
        rcases hF with hF | hF <;> cases hF
    · cases hr
  · cases hr
    exact absurd rfl (hφ _ _)

/-- **Resolving an application resolves its arguments**, where the definitions have no cycle. -/
theorem resolveN_func_map {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs)
    (f : Sig.FunSym) (as : List Sig.GTermPattern) :
    resolveN defs (defs.length + 1) (.func f as) =
      .func f (as.map (resolveN defs (defs.length + 1))) := by
  rw [resolveN_eq_subst hac, GTermPattern.subst_func]
  congr 1
  exact List.map_congr_left fun a _ => (resolveN_eq_subst hac a).symm

/-! ## Comparing open terms does not depend on the offset of the encoding -/

/-- **Encoding a pattern is evaluating it** under the valuation that gives `?i` the fresh name
`~(off + i)`. -/
theorem eval_encodingNames (off : Nat) :
    ∀ p : Sig.GTermPattern, p.eval (fun m => .fresh (off + m.val)) = p.encodeMetas off := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => simp [GTermPattern.encodeMetas]
  | concrete t => simp [GTermPattern.encodeMetas]
  | func f args ih =>
      simp only [GTermPattern.eval_func, GTermPattern.encodeMetas_func]
      congr 1
      exact List.map_congr_left ih

/-- **Two patterns whose encodings at an offset above their fresh names have one normal form
have one at every valuation**, under the open-comparison law: putting the valuation in for the
encoding's names keeps the two normal forms equal.  `openEq_sound` is this at the offset `openEq`
takes. -/
theorem normEval_of_normEncode (T : GTheory Sig) (hs : T.openSubst = true)
    {p q : Sig.GTermPattern} {off : Nat} (hp : p.freshCeil ≤ off) (hq : q.freshCeil ≤ off)
    (h : T.normTerm (p.encodeMetas off) = T.normTerm (q.encodeMetas off))
    (tv : Sig.TermValuation) : T.normTerm (p.eval tv) = T.normTerm (q.eval tv) := by
  have hp' := GTermPattern.freshBelow_of_freshCeil_le p hp
  have hq' := GTermPattern.freshBelow_of_freshCeil_le q hq
  have := T.openSubst_sound hs (fun n => if off ≤ n then tv ⟨n - off⟩ else .fresh n) _ _ h
  rwa [GTermPattern.encodeMetas_substFresh _ tv p hp',
    GTermPattern.encodeMetas_substFresh _ tv q hq'] at this

/-- **`openEq` does not depend on the offset of its encoding**: under the open-comparison law, it
holds of two patterns exactly when their encodings at any offset above the fresh names of both
have one normal form. -/
theorem openEq_iff_offset (T : GTheory Sig) (hs : T.openSubst = true) {p q : Sig.GTermPattern}
    {off : Nat} (hp : p.freshCeil ≤ off) (hq : q.freshCeil ≤ off) :
    openEq T p q = true ↔ T.normTerm (p.encodeMetas off) = T.normTerm (q.encodeMetas off) := by
  unfold openEq
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have := normEval_of_normEncode T hs (Nat.le_max_left _ _) (Nat.le_max_right _ _) h
      fun m => .fresh (off + m.val)
    rwa [eval_encodingNames, eval_encodingNames] at this
  · intro h
    have := normEval_of_normEncode T hs hp hq h
      fun m => .fresh (max p.freshCeil q.freshCeil + m.val)
    rwa [eval_encodingNames, eval_encodingNames] at this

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
is one term after the definitions, so are the applications; else the carrier compares open terms,
and the encodings of the applications at an offset above both normalize to the applications of
the arguments' normal forms, at that same offset, which `openEq` does not depend on
(`openEq_iff_offset`). -/
theorem equated_func {registry : GRuleRegistry Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) {f : Sig.FunSym}
    (hf : ∀ args : List Sig.GTerm,
      registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm))
    {as bs : List Sig.GTermPattern} (hl : as.length = bs.length)
    (h : ∀ x ∈ as.zip bs, equated registry defs (defs.length + 1) x.1 x.2 = true) :
    equated registry defs (defs.length + 1) (.func f as) (.func f bs) = true := by
  simp only [equated, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h ⊢
  rw [resolveN_func_map hac, resolveN_func_map hac]
  by_cases hall : ∀ x ∈ as.zip bs,
      resolveN defs (defs.length + 1) x.1 = resolveN defs (defs.length + 1) x.2
  · exact .inl (by rw [map_eq_map_of_zip hl hall])
  -- a pair that is not one term is equated by `openEq`: the carrier compares open terms
  have hs : registry.theory.openSubst = true := by
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ as.zip bs,
        resolveN defs (defs.length + 1) x.1 ≠ resolveN defs (defs.length + 1) x.2 := by
      by_contra hc
      exact hall fun x hx => by_contra fun hne => hc ⟨x, hx, hne⟩
    exact ((h x hx).resolve_left hne).1
  refine .inr ⟨hs, ?_⟩
  -- the encodings at an offset above both applications
  generalize hoff : max (GTermPattern.func f (as.map (resolveN defs (defs.length + 1)))).freshCeil
    (GTermPattern.func f (bs.map (resolveN defs (defs.length + 1)))).freshCeil = off
  have hle : ∀ {cs : List Sig.GTermPattern} {c : Sig.GTermPattern}, c ∈ cs →
      (GTermPattern.func f cs).freshCeil ≤ off → c.freshCeil ≤ off := fun hc h =>
    Nat.le_trans (GTermPattern.freshCeil_le_of_mem hc) h
  rw [openEq_iff_offset registry.theory hs (hoff ▸ Nat.le_max_left _ _)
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
    rcases h x hx with he | ⟨-, ho⟩
    · rw [he]
    · refine (openEq_iff_offset registry.theory hs ?_ ?_).mp ho
      · exact hle (List.mem_map.mpr ⟨x.1, (List.of_mem_zip hx).1, rfl⟩)
          (hoff ▸ Nat.le_max_left _ _)
      · exact hle (List.mem_map.mpr ⟨x.2, (List.of_mem_zip hx).2, rfl⟩)
          (hoff ▸ Nat.le_max_right _ _)
  exact map_eq_map_of_zip hl key

/-- **Two applications of a head the carrier normalizes argument-wise that are not `equated` have
a pair of arguments that is not.** -/
theorem exists_not_equated_of_func {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs) {f : Sig.FunSym}
    (hf : ∀ args : List Sig.GTerm,
      registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm))
    {as bs : List Sig.GTermPattern} (hl : as.length = bs.length)
    (h : equated registry defs (defs.length + 1) (.func f as) (.func f bs) = false) :
    ∃ x ∈ as.zip bs, equated registry defs (defs.length + 1) x.1 x.2 = false := by
  by_contra hno
  simp only [not_exists, not_and, Bool.not_eq_false] at hno
  rw [equated_func hac hf hl hno] at h
  cases h

/-! ## The decomposition of an equation that fails -/

/-- What the definitions of a context's expansion resolve a pattern to. -/
abbrev resolvedIn (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (p : Sig.GTermPattern) :
    Sig.GTermPattern :=
  resolveN (ctxDefs registry.theory (readCtx ctx))
    ((ctxDefs registry.theory (readCtx ctx)).length + 1) p

/-- **The heads of two patterns clash as `sortedClash` reads them**: one has a head at which the
carrier normalizes argument-wise, and the other's normal form is never headed so (`headClash`),
the metavariables the leaf pins to atoms (`atomMetas`) read as atoms. -/
def HeadsClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (a b : Sig.GTermPattern) : Bool :=
  let defs := ctxDefs registry.theory (readCtx ctx)
  let atoms := closeUnderDefs defs (defs.length + 1) (atomMetas (readCtx ctx))
  headClash registry.theory atoms a b || headClash registry.theory atoms b a

/-- **An equation of the leaf the search does not answer**: its sides differ after the
definitions, as the search reads them (`equated`), and the checker does not decompose it
(`checkDecomposeTermEqReduction`: two applications of different heads or arities, a closed
compound term, or two applications of a head at which the carrier does not normalize
argument-wise; two sides that are applications as recorded are read as recorded), while their
heads after the definitions do not clash as `sortedClash` reads them (`HeadsClash`); or a side is
a metavariable `?m` after the definitions, the leaf has already the equation of `?m` with the
other side's resolution, which its definitions do not read as `?m`'s, and `?m` does not occur in
the other side below argument-wise heads only, as `occursClash` reads it (`occursPair`). -/
def EquationUnanswered (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (next : Supply) : Prop :=
  ∃ p q, Constraint.eqTerm p q ∈ readCtx ctx ∧
    equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false ∧
    ((checkDecomposeTermEqReduction registry next ctx p q = none ∧
        HeadsClash registry ctx (resolvedIn registry ctx p) (resolvedIn registry ctx q) = false) ∨
      (∃ m, resolvedIn registry ctx p = .metaVar m ∧
        Constraint.eqTerm (.metaVar m) (resolvedIn registry ctx q) ∈ readCtx ctx ∧
        occursPair registry.theory.argwise (.metaVar m) (resolvedIn registry ctx q) = false) ∨
      (∃ m, resolvedIn registry ctx q = .metaVar m ∧
        Constraint.eqTerm (resolvedIn registry ctx p) (.metaVar m) ∈ readCtx ctx ∧
        occursPair registry.theory.argwise (resolvedIn registry ctx p) (.metaVar m) = false))

/-- An equation of a context is among the pairs its definitions are read from. -/
theorem mem_ctxEqPairs {T : GTheory Sig} {ctx : Ctx Sig} {a b : Sig.GTermPattern}
    (h : Constraint.eqTerm a b ∈ ctx) : (a, b) ∈ ctxEqPairs T ctx :=
  List.mem_flatMap.mpr ⟨_, h, List.mem_cons_self ..⟩

/-- **Two sides of an equation of the leaf whose heads clash close it** (`sortedClash`). -/
theorem leafCloses_of_headsClash {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {p q : Sig.GTermPattern} (hp : Constraint.eqTerm p q ∈ readCtx ctx)
    (h : HeadsClash registry ctx (resolvedIn registry ctx p) (resolvedIn registry ctx q) = true) :
    leafCloses registry ctx = true := by
  have hs : sortedClash registry (readCtx ctx) = true := by
    unfold sortedClash sortedClashWith
    refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨(p, q), mem_ctxEqPairs hp, ?_⟩))
    exact h
  unfold leafCloses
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
      refine List.mem_filter.mpr ⟨mem_ctxEqPairs hab, ?_⟩
      rcases hv with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rfl
      · cases a <;> rfl
    simp only [Bool.and_eq_true]
    refine ⟨?_, List.any_eq_true.mpr ⟨(a, b), hpair, ?_⟩⟩
    · cases F with
      | nil => cases hpair
      | cons _ _ => rfl
    · simp only [resolvedIn] at ha hb
      simp only [ha, hb, h]
  unfold leafCloses
  simp [hs]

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
        cs = [next.case ((as.zip bs).map fun e => Constraint.eqTerm e.1 e.2) ctx]) ∨
      (∃ f as bs, resolvedIn registry ctx p = .func f as ∧
        resolvedIn registry ctx q = .func f bs ∧ as.length = bs.length ∧
        sharpTermGate registry (.func f as) = true ∧
        cs = [next.case ((as.zip bs).map fun e => Constraint.eqTerm e.1 e.2) ctx]) ∨
      (∃ m, resolvedIn registry ctx p = .metaVar m ∧
        cs = [next.case [Constraint.eqTerm (.metaVar m) (resolvedIn registry ctx q)] ctx]) ∨
      (∃ m, resolvedIn registry ctx q = .metaVar m ∧
        cs = [next.case [Constraint.eqTerm (resolvedIn registry ctx p) (.metaVar m)] ctx]) := by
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
      | concrete t =>
          cases Q with
          | metaVar b =>
              dsimp only at h
              cases h
              exact .inr (.inr (.inr ⟨b, hQ, by rw [show resolvedIn registry ctx p = _ from hP]⟩))
          | concrete _ => cases h
          | func _ _ => cases h
      | func f as =>
          cases Q with
          | metaVar b =>
              dsimp only at h
              cases h
              exact .inr (.inr (.inr ⟨b, hQ, by rw [show resolvedIn registry ctx p = _ from hP]⟩))
          | concrete _ => cases h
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

/-- **The search proposes the decomposition of an equation of the leaf that fails**, where the
sides after the definitions are two applications of one head and arity, or one of them a
metavariable. -/
theorem decomposeTermEq_mem_completionMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {p q : Sig.GTermPattern} (hp : Constraint.eqTerm p q ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false)
    (hshape : (∃ f as bs, resolvedIn registry ctx p = .func f as ∧
        resolvedIn registry ctx q = .func f bs ∧ as.length = bs.length) ∨
      (∃ m, resolvedIn registry ctx p = .metaVar m) ∨
      (∃ m, resolvedIn registry ctx q = .metaVar m)) :
    Reduction.decomposeTermEq p q ∈ completionMoves registry refs ctx memo := by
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
  generalize stepActionMoves registry ctx = pr
  obtain ⟨eqs, origs⟩ := pr
  simp [hmem]

/-- **Where the search has no move, the case of a decomposition it proposes adds nothing the leaf
lacks.** -/
theorem mem_readCtx_of_noMove {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hm : acceptedMoves registry refs D ctx memo next = [])
    {p q : Sig.GTermPattern} (hr : Reduction.decomposeTermEq p q ∈ completionMoves registry refs ctx memo)
    {new : Ctx Sig} (hc : checkDecomposeTermEqReduction registry next ctx p q =
      some [next.case new ctx]) (hn : ∀ k ∈ new, k.isNode = false) :
    ∀ k ∈ new, k ∈ readCtx ctx := by
  intro k hk
  by_contra hkr
  have hprog : progresses ctx [next.case new ctx] (readCtx ctx) = true := by
    simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel, List.take_left',
      List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
    exact ⟨k, hk, by simp [hn k hk, hkr]⟩
  refine acceptedMoves_ne_nil_of_completion hr ?_ hm
  refine acceptR_isSome (cases := [next.case new ctx].filter fun br => !prunedCase registry br.2)
    (by simp only [prunedCasesR, checkReductionFromR, checkReductionFrom, hc, Option.map_some])
    (progresses_filter (fun c hc' => by rw [List.mem_singleton.mp hc']; exact hprog) _)

/-- A list a function maps to itself has each of its members fixed by it. -/
theorem eq_of_map_eq_self {α : Type} {g : α → α} :
    ∀ {cs : List α}, cs.map g = cs → ∀ c ∈ cs, g c = c
  | [], _, c, hc => absurd hc List.not_mem_nil
  | a :: cs, h, c, hc => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact eq_of_map_eq_self h.2 c hc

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

/-- **Where the search has no move, every equation of the leaf holds after the definitions**, as
the search reads them, unless one is unanswered (`EquationUnanswered`): by induction on the size
of the two sides after the definitions, the decomposition of an equation that fails, which the
search proposes, adds nothing the leaf lacks, so the leaf has the equations of the arguments,
one of which fails, and is smaller; and of a metavariable's equation, the leaf has the resolved
one. -/
theorem not_equation_of_noMove {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hm : acceptedMoves registry refs D ctx memo next = [])
    (hlc : leafCloses registry ctx = false) (hu : ¬EquationUnanswered registry ctx next) :
    ∀ n p q, Constraint.eqTerm p q ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false →
      sizeOf (resolvedIn registry ctx p) + sizeOf (resolvedIn registry ctx q) ≤ n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hp hne hn
  have hac := ctxDefs_acyclic registry.theory (readCtx ctx)
  cases hcs : checkDecomposeTermEqReduction registry next ctx p q with
  | none =>
      cases hc : HeadsClash registry ctx (resolvedIn registry ctx p) (resolvedIn registry ctx q)
      · exact hu ⟨p, q, hp, hne, .inl ⟨hcs, hc⟩⟩
      · rw [leafCloses_of_headsClash hp hc] at hlc
        cases hlc
  | some cs =>
  rcases checkDecomposeTermEq_cases hcs with
    ⟨f, as, bs, rfl, rfl, hl, hg, rfl⟩ | ⟨f, as, bs, hpf, hqf, hl, hg, rfl⟩ |
      ⟨m, hpm, rfl⟩ | ⟨m, hqm, rfl⟩
  · -- two applications as recorded: the leaf has every argument equation, and one fails
    have hr := decomposeTermEq_mem_completionMoves (refs := refs) (memo := memo) hp hne
      (.inl ⟨f, _, _, resolveN_func_map hac f as, resolveN_func_map hac f bs, by simp [hl]⟩)
    have hall := mem_readCtx_of_noMove hm hr hcs fun k hk => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk
      rfl
    obtain ⟨x, hx, hxne⟩ := exists_not_equated_of_func hac (argwise_of_sharpTermGate hg) hl hne
    refine ih _ ?_ x.1 x.2 (hall _ (List.mem_map.mpr ⟨x, hx, rfl⟩)) hxne le_rfl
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
    simp only [resolvedIn] at hn ⊢
    rw [resolveN_func_map hac, resolveN_func_map hac] at hn
    omega
  · -- two applications as resolved: the same, with the resolved arguments, which resolve to
    -- themselves
    have hr := decomposeTermEq_mem_completionMoves (refs := refs) (memo := memo) hp hne
      (.inl ⟨f, as, bs, hpf, hqf, hl⟩)
    have hall := mem_readCtx_of_noMove hm hr hcs fun k hk => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk
      rfl
    have hne' := equated_resolveN (registry := registry) (ctx := readCtx ctx) p q
    simp only [resolvedIn] at hpf hqf
    rw [hpf, hqf, hne] at hne'
    obtain ⟨x, hx, hxne⟩ := exists_not_equated_of_func hac (argwise_of_sharpTermGate hg) hl hne'
    -- the arguments of a resolved application resolve to themselves
    have hfix : ∀ {cs : List Sig.GTermPattern}, resolvedIn registry ctx (.func f cs) = .func f cs →
        ∀ c ∈ cs, resolvedIn registry ctx c = c := by
      intro cs hcs c hc
      simp only [resolvedIn] at hcs ⊢
      rw [resolveN_func_map hac] at hcs
      simp only [GTermPattern.func.injEq, true_and] at hcs
      exact eq_of_map_eq_self hcs c hc
    have hpr : resolvedIn registry ctx (.func f as) = .func f as := by
      simp only [resolvedIn]
      rw [← hpf, resolveN_ctxDefs_resolveN]
    have hqr : resolvedIn registry ctx (.func f bs) = .func f bs := by
      simp only [resolvedIn]
      rw [← hqf, resolveN_ctxDefs_resolveN]
    refine ih _ ?_ x.1 x.2 (hall _ (List.mem_map.mpr ⟨x, hx, rfl⟩)) hxne le_rfl
    rw [hfix hpr x.1 (List.of_mem_zip hx).1, hfix hqr x.2 (List.of_mem_zip hx).2]
    have h₁ := sizeOf_lt_func (f := f) (List.of_mem_zip hx).1
    have h₂ := sizeOf_lt_func (f := f) (List.of_mem_zip hx).2
    simp only [resolvedIn] at hn
    rw [hpf, hqf] at hn
    omega
  · -- a metavariable after the definitions: the leaf has its resolved equation
    have hr := decomposeTermEq_mem_completionMoves (refs := refs) (memo := memo) hp hne
      (.inr (.inl ⟨m, hpm⟩))
    have hall := mem_readCtx_of_noMove hm hr hcs fun k hk => by
      rw [List.mem_singleton.mp hk]
      rfl
    have hin := hall _ (List.mem_singleton_self _)
    cases ho : occursPair registry.theory.argwise (.metaVar m) (resolvedIn registry ctx q)
    · exact hu ⟨p, q, hp, hne, .inr (.inl ⟨m, hpm, hin, ho⟩)⟩
    · have hfix : ∀ x, resolvedIn registry ctx (resolvedIn registry ctx x) =
          resolvedIn registry ctx x := resolveN_ctxDefs_resolveN _ _
      rw [leafCloses_of_occursPair hin (.inl ⟨m, rfl⟩) (hpm ▸ hfix p) (hfix q) ho] at hlc
      cases hlc
  · have hr := decomposeTermEq_mem_completionMoves (refs := refs) (memo := memo) hp hne
      (.inr (.inr ⟨m, hqm⟩))
    have hall := mem_readCtx_of_noMove hm hr hcs fun k hk => by
      rw [List.mem_singleton.mp hk]
      rfl
    have hin := hall _ (List.mem_singleton_self _)
    cases ho : occursPair registry.theory.argwise (resolvedIn registry ctx p) (.metaVar m)
    · exact hu ⟨p, q, hp, hne, .inr (.inr ⟨m, hqm, hin, ho⟩)⟩
    · have hfix : ∀ x, resolvedIn registry ctx (resolvedIn registry ctx x) =
          resolvedIn registry ctx x := resolveN_ctxDefs_resolveN _ _
      rw [leafCloses_of_occursPair hin (.inr ⟨m, rfl⟩) (hfix p) (hqm ▸ hfix q) ho] at hlc
      cases hlc

end Tamalean.Core.Refutation.Search
