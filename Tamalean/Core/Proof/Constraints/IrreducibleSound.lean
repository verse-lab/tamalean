import Tamalean.Engine.Proof.Constraints.Irreducible
import Tamalean.Core.Proof.Constraints.AtomDistinctSound
import Tamalean.Core.Proof.Constraints.ConstraintSound

/-!
# Irreducible applications, and the variants of an exponentiation: the proofs

The soundness of the two reductions that read the normal-form condition
(`Constraint.irreducible`): decomposition under irreducibility
(`checkIrreducibleEqReduction_sound`), and the split on the variants of an exponentiation
(`checkExpVariantsReduction_sound`).  The split is a covering argument: every solution of the
equation, which is a valuation realizing the context, extends to the new metavariables of one of
the cases.  The case comes from the carrier's law (`ExpVariants.cases`); nothing is claimed about
the cases a solution does not reach.  The code they are about is in `Irreducible.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The normal-form condition -/

/-- The valuation of the normal forms of `tv`'s values. -/
abbrev normVal (T : GTheory Sig) (tv : Sig.TermValuation) : Sig.TermValuation :=
  fun x => T.normTerm (tv x)

/-- Normalized evaluation reads a valuation only through the normal forms of its values. -/
theorem normTerm_eval_normVal (T : GTheory Sig) (tv : Sig.TermValuation) (p : Sig.GTermPattern) :
    T.normTerm (p.eval (normVal T tv)) = T.normTerm (p.eval tv) :=
  normEval_congr T p fun id _ => T.normTerm_idempotent (tv id)

/-- **An irreducible pattern's normal form is its instance under the normal forms.** -/
theorem Irreducible.normTerm_eval {T : GTheory Sig} {p : Sig.GTermPattern}
    {tv : Sig.TermValuation} (h : Irreducible T p tv) :
    T.normTerm (p.eval tv) = p.eval (normVal T tv) := by
  rw [← normTerm_eval_normVal T tv p]
  exact h

/-! ## Patterns that denote one term -/

theorem sameValue_sound (T : GTheory Sig) (hs : T.openSubst = true) {p q : Sig.GTermPattern}
    (h : sameValue T p q = true) (tv : Sig.TermValuation) :
    T.normTerm (p.eval tv) = T.normTerm (q.eval tv) := by
  simp only [sameValue, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨-, h⟩
  · rfl
  · exact openEq_sound T hs h tv

/-! ## Decomposition -/

/-- Equal images of two lists under `g` give equal images of the pairs of their zip. -/
theorem eq_of_mem_zip_of_map_eq {α β : Type _} (g : α → β) : ∀ {as bs : List α},
    as.map g = bs.map g → ∀ {x y}, (x, y) ∈ as.zip bs → g x = g y
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: as, b :: bs, h, x, y, hm => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact h.1
      · exact eq_of_mem_zip_of_map_eq g h.2 hm

theorem eqTerm_holds_iff (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).holds registry dt tv iv ↔
      registry.theory.normTerm (a.eval tv) = registry.theory.normTerm (b.eval tv) := by
  simp [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq]

/-- **`irreducibleEq` soundness**: the normal forms of the equation's sides are the instances of
the two irreducible applications under the normal forms, so their arguments agree there, and
hence modulo the theory. -/
theorem checkIrreducibleEqReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig) (l r p q : Sig.GTermPattern)
    (ctxs : List (Ctx Sig)) (hred : checkIrreducibleEqReduction registry ctx l r p q = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  unfold checkIrreducibleEqReduction at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    at hg
  obtain ⟨⟨⟨hs, ⟨_, he, rfl⟩⟩, hpmem⟩, hqmem⟩ := hg
  have hdefs := ctxDefs_sound registry henv
  have hres := resolveN_sound registry.theory tv hdefs ((ctxDefs registry.theory ctx).length + 1)
  have hlr := ctxEqPairs_sound registry henv _ he
  match p, q, hred, hpmem, hqmem with
  | .func f as, .func g bs, hred, hpmem, hqmem =>
    simp only at hred
    split_ifs at hred with hc
    simp only [Option.some.injEq] at hred
    subst hred
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, -⟩, hlp⟩, hrq⟩ := hc
    have hpi : Irreducible registry.theory (.func f as) tv := henv _ hpmem
    have hqi : Irreducible registry.theory (.func f bs) tv := henv _ hqmem
    have hpq : (GTermPattern.func f as).eval (normVal registry.theory tv) =
        (GTermPattern.func f bs).eval (normVal registry.theory tv) := by
      rw [← hpi.normTerm_eval, ← hqi.normTerm_eval, ← hres (.func f as), ← hres (.func f bs),
        ← sameValue_sound registry.theory hs hlp tv, ← sameValue_sound registry.theory hs hrq tv,
        hres, hres]
      exact hlr
    simp only [GTermPattern.eval_func, GTerm.func.injEq, true_and] at hpq
    refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hc
      have := eq_of_mem_zip_of_map_eq (·.eval (normVal registry.theory tv)) hpq hab
      rw [eqTerm_holds_iff, ← normTerm_eval_normVal registry.theory tv a,
        ← normTerm_eval_normVal registry.theory tv b]
      exact congrArg registry.theory.normTerm this
    · exact henv c hc

/-! ## The variants of an exponentiation -/

@[simp] theorem evalNormalList_eq (T : GTheory Sig) (ps : List Sig.GTermPattern) :
    evalNormalList T ps = ps.all (evalNormal T) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [evalNormalList, ih]

theorem evalNormal_func (T : GTheory Sig) (f : Sig.FunSym) (args : List Sig.GTermPattern) :
    evalNormal T (.func f args) = (T.argwise f && args.all (evalNormal T)) := by
  rw [show evalNormal T (.func f args) = (T.argwise f && evalNormalList T args) from rfl,
    evalNormalList_eq]

/-- **`evalNormal` is sound**: under a valuation of normal forms, the instance is a normal
form. -/
theorem evalNormal_sound (T : GTheory Sig) {nv : Sig.TermValuation}
    (hnv : ∀ x, T.normTerm (nv x) = nv x) :
    ∀ p : Sig.GTermPattern, evalNormal T p = true → T.normTerm (p.eval nv) = p.eval nv := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hnv m
  | concrete t => intro h; simpa [evalNormal] using h
  | func f args ih =>
      intro h
      rw [evalNormal_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.eval_func, T.argwise_sound f h.1, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha (h.2 a ha)

/-- **`atomPattern` is sound**: the value's normal form is an atom. -/
theorem atomPattern_sound (T : GTheory Sig) {atoms : List TermMetaId} {tv : Sig.TermValuation}
    (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m)) :
    ∀ {p : Sig.GTermPattern}, atomPattern T atoms p = true → IsAtomNorm T (p.eval tv)
  | .metaVar m, h => hat m (by simpa [atomPattern] using h)
  | .concrete (.fresh n), h => .inl (by
      rw [GTermPattern.eval_concrete, (T.openAtoms_sound (by simpa [atomPattern] using h)).1 n]
      trivial)
  | .concrete (.const c), h => .inr (by
      rw [GTermPattern.eval_concrete, (T.openAtoms_sound (by simpa [atomPattern] using h)).2 c]
      trivial)
  | .concrete (.func _ _), h => by simp [atomPattern] at h
  | .func _ _, h => by simp [atomPattern] at h

/-- `tv`, with the values `vs` at the metavariables `k`, `k + 1`, …. -/
def extendFrom (tv : Sig.TermValuation) (k : Nat) (vs : List Sig.GTerm) : Sig.TermValuation :=
  fun m => if k ≤ m.val then vs.getD (m.val - k) (.const "") else tv m

theorem extendFrom_lt {tv : Sig.TermValuation} {k : Nat} {vs : List Sig.GTerm}
    {m : TermMetaId} (h : m.val < k) : extendFrom tv k vs m = tv m := by
  simp [extendFrom, Nat.not_le.mpr h]

theorem eval_extendFrom {tv : Sig.TermValuation} {k : Nat} {vs : List Sig.GTerm}
    {p : Sig.GTermPattern} (hp : ∀ m ∈ p.metas, m.val < k) :
    p.eval (extendFrom tv k vs) = p.eval tv :=
  GTermPattern.eval_congr p fun _ hm => extendFrom_lt (hp _ hm)

/-- A context realized under `tv` has new constraints added realized under `tv'`, which agrees
with `tv` on the context's metavariables. -/
theorem realized_of_extend (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv tv' : Sig.TermValuation} {iv : TimeValuation} {k : Nat}
    (hk : ctxTermCeil ctx ≤ k) (hag : ∀ m : TermMetaId, m.val < k → tv' m = tv m)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {new : Ctx Sig}
    (hnew : ∀ c ∈ new, c.holds registry dt tv' iv) : CtxRealized registry dt (new ++ ctx) := by
  refine ⟨tv', iv, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hnew c hc
  · exact (Constraint.holds_congr registry dt iv c fun id hid =>
      hag id (Nat.lt_of_lt_of_le (le_ctxTermCeil_of_mem hc hid) hk)).mpr (henv c hc)

/-- The normal form of a binary application depends on its arguments' normal forms only. -/
theorem normTerm_func2 (T : GTheory Sig) (f : Sig.FunSym) (x y : Sig.GTerm) :
    T.normTerm (.func f [x, y]) = T.normTerm (.func f [T.normTerm x, T.normTerm y]) :=
  T.normFunc_congr f _ _ (by simp [T.normTerm_idempotent])

/-- **The cases of the variants cover every solution**: a valuation realizing the context, under
which `exp(b, e) = r` holds, extends to the new metavariables of one case. -/
theorem expVariantBranches_cover (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {S : ExpSymbols Sig.toGTermSignature}
    (hlaw : ExpVariants registry.theory.normTerm S) {tv : Sig.TermValuation}
    {iv : TimeValuation} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {atoms : List TermMetaId} (hat : ∀ m ∈ atoms, IsAtomNorm registry.theory (tv m))
    {k : Nat} (hk : ctxTermCeil ctx ≤ k) {b e r : Sig.GTermPattern}
    (hbk : ∀ m ∈ b.metas, m.val < k) (hek : ∀ m ∈ e.metas, m.val < k)
    (hrk : ∀ m ∈ r.metas, m.val < k)
    (heq : registry.theory.normTerm ((GTermPattern.func S.exp [b, e]).eval tv) =
      registry.theory.normTerm (r.eval tv)) :
    ∃ ctx' ∈ expVariantBranches registry.theory S atoms k b e r ctx,
      CtxRealized registry dt ctx' := by
  have hidem := registry.theory.normTerm_idempotent
  have hL : registry.theory.normTerm (.func S.exp [registry.theory.normTerm (b.eval tv),
      registry.theory.normTerm (e.eval tv)]) = registry.theory.normTerm (r.eval tv) := by
    rw [← normTerm_func2, ← heq, GTermPattern.eval_func]; rfl
  -- a value whose normal form is an application is no atom
  have hnotAtom : ∀ {p : Sig.GTermPattern} {f : Sig.FunSym} {args : List Sig.GTerm},
      registry.theory.normTerm (p.eval tv) = .func f args →
        atomPattern registry.theory atoms p = false := by
    intro p f args h
    cases ha : atomPattern registry.theory atoms p
    · rfl
    · exact absurd h (atomPattern_sound registry.theory hat ha).not_func
  -- a normal-form application is its own normal form
  have hnorm_of : ∀ {t : Sig.GTerm} {p : Sig.GTermPattern},
      registry.theory.normTerm (p.eval tv) = t → registry.theory.normTerm t = t := by
    intro t p h; rw [← h, hidem]
  have hag : ∀ vs (m : TermMetaId), m.val < k → extendFrom tv k vs m = tv m :=
    fun _ _ hm => extendFrom_lt hm
  rcases hlaw.cases _ _ (hidem (b.eval tv)) (hidem (e.eval tv)) with
    ⟨he1, hv⟩ | ⟨hbn, hv⟩ | ⟨b₁, e₁, hbb, hnb₁, hne₁, ⟨hm, hv⟩ | ⟨hirr, hv⟩⟩ | hv
  · -- the exponent is `one`, and `exp(b, one)` is `b`
    simp only [ExpSymbols.expT, ExpSymbols.oneT] at he1 hv
    have hna := hnotAtom he1
    refine ⟨[Constraint.eqTerm e (.func S.one []), Constraint.eqTerm b r] ++ ctx,
      by simp [expVariantBranches, hna],
      realized_of_extend registry hk (fun _ _ => rfl) henv ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [eqTerm_holds_iff, he1]
      exact (hnorm_of he1).symm
    · rw [eqTerm_holds_iff]
      exact hv.symm.trans hL
  · -- the base is `DH-neutral`
    simp only [ExpSymbols.expT, ExpSymbols.neutralT] at hbn hv
    have hna := hnotAtom hbn
    refine ⟨[Constraint.eqTerm b (.func S.neutral []), Constraint.eqTerm (.func S.neutral []) r]
      ++ ctx, by simp [expVariantBranches, hna],
      realized_of_extend registry hk (fun _ _ => rfl) henv ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [eqTerm_holds_iff, hbn]
      exact (hnorm_of hbn).symm
    · rw [eqTerm_holds_iff, ← hL, hv, hbn]
      exact hnorm_of hbn
  · -- the base is an exponentiation, and the tower collapses
    simp only [ExpSymbols.expT, ExpSymbols.multT, ExpSymbols.oneT] at hbb hm hv
    have hna := hnotAtom hbb
    have hb' : b.eval (extendFrom tv k [b₁, e₁]) = b.eval tv := eval_extendFrom hbk
    have he' : e.eval (extendFrom tv k [b₁, e₁]) = e.eval tv := eval_extendFrom hek
    have hr' : r.eval (extendFrom tv k [b₁, e₁]) = r.eval tv := eval_extendFrom hrk
    have hB : extendFrom tv k [b₁, e₁] ⟨k⟩ = b₁ := by simp [extendFrom]
    have hE : extendFrom tv k [b₁, e₁] ⟨k + 1⟩ = e₁ := by simp [extendFrom]
    refine ⟨[Constraint.eqTerm b (.func S.exp [.metaVar ⟨k⟩, .metaVar ⟨k + 1⟩]),
      .irreducible (.func S.exp [.metaVar ⟨k⟩, .metaVar ⟨k + 1⟩]),
      Constraint.eqTerm (.func S.mult [.metaVar ⟨k + 1⟩, e]) (.func S.one []),
      Constraint.eqTerm (.metaVar ⟨k⟩) r] ++ ctx,
      by simp [expVariantBranches, hna],
      realized_of_extend registry hk (hag [b₁, e₁]) henv ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [eqTerm_holds_iff, hb', hbb]
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
        hB, hE]
      exact (hnorm_of hbb).symm
    · show registry.theory.normTerm _ = _
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
        hB, hE, hnb₁, hne₁]
      exact hnorm_of hbb
    · rw [eqTerm_holds_iff]
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
        hE, he']
      rw [normTerm_func2, hne₁, hm, ← hm, hidem]
    · rw [eqTerm_holds_iff]
      simp only [GTermPattern.eval_metaVar, hB, hnb₁, hr']
      rw [← hL, hv]
  · -- the base is an exponentiation, and the tower is the irreducible `exp(b₁, e₁·e)`
    simp only [ExpSymbols.expT, ExpSymbols.multT] at hbb hirr hv
    have hna := hnotAtom hbb
    obtain ⟨F, hF⟩ : ∃ F, F = registry.theory.normTerm
        (.func S.mult [e₁, registry.theory.normTerm (e.eval tv)]) := ⟨_, rfl⟩
    rw [← hF] at hirr hv
    have hFn : registry.theory.normTerm F = F := by rw [hF, hidem]
    have hb' : b.eval (extendFrom tv k [b₁, e₁, F]) = b.eval tv := eval_extendFrom hbk
    have he' : e.eval (extendFrom tv k [b₁, e₁, F]) = e.eval tv := eval_extendFrom hek
    have hr' : r.eval (extendFrom tv k [b₁, e₁, F]) = r.eval tv := eval_extendFrom hrk
    have hB : extendFrom tv k [b₁, e₁, F] ⟨k⟩ = b₁ := by simp [extendFrom]
    have hE : extendFrom tv k [b₁, e₁, F] ⟨k + 1⟩ = e₁ := by simp [extendFrom]
    have hF' : extendFrom tv k [b₁, e₁, F] ⟨k + 2⟩ = F := by simp [extendFrom]
    refine ⟨[Constraint.eqTerm b (.func S.exp [.metaVar ⟨k⟩, .metaVar ⟨k + 1⟩]),
      .irreducible (.func S.exp [.metaVar ⟨k⟩, .metaVar ⟨k + 1⟩]),
      Constraint.eqTerm (.metaVar ⟨k + 2⟩) (.func S.mult [.metaVar ⟨k + 1⟩, e]),
      .irreducible (.func S.exp [.metaVar ⟨k⟩, .metaVar ⟨k + 2⟩]),
      Constraint.eqTerm (.func S.exp [.metaVar ⟨k⟩, .metaVar ⟨k + 2⟩]) r] ++ ctx,
      by simp [expVariantBranches, hna],
      realized_of_extend registry hk (hag [b₁, e₁, F]) henv ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [eqTerm_holds_iff, hb', hbb]
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
        hB, hE]
      exact (hnorm_of hbb).symm
    · show registry.theory.normTerm _ = _
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
        hB, hE, hnb₁, hne₁]
      exact hnorm_of hbb
    · rw [eqTerm_holds_iff]
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
        hE, hF', he']
      rw [hFn, normTerm_func2, hne₁, hF]
    · show registry.theory.normTerm _ = _
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
        hB, hF', hnb₁, hFn]
      exact hirr
    · rw [eqTerm_holds_iff]
      simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
        hB, hF', hr']
      rw [hirr, ← hL, hv]
  · -- `exp(b, e)` is irreducible
    simp only [ExpSymbols.expT] at hv
    let vs : List Sig.GTerm := [.const "", .const "", .const "",
      registry.theory.normTerm (b.eval tv), registry.theory.normTerm (e.eval tv)]
    have hb' : b.eval (extendFrom tv k vs) = b.eval tv := eval_extendFrom hbk
    have he' : e.eval (extendFrom tv k vs) = e.eval tv := eval_extendFrom hek
    have hX : extendFrom tv k vs ⟨k + 3⟩ = registry.theory.normTerm (b.eval tv) := by
      simp [vs, extendFrom]
    have hY : extendFrom tv k vs ⟨k + 4⟩ = registry.theory.normTerm (e.eval tv) := by
      simp [vs, extendFrom]
    have hnv : ∀ x, registry.theory.normTerm (normVal registry.theory (extendFrom tv k vs) x) =
        normVal registry.theory (extendFrom tv k vs) x := fun x => hidem _
    -- the instances of the two arguments under the normal forms are their normal forms
    have hbv : (if evalNormal registry.theory b then b else .metaVar ⟨k + 3⟩).eval
        (normVal registry.theory (extendFrom tv k vs)) = registry.theory.normTerm (b.eval tv) := by
      split
      · rename_i hb
        rw [← evalNormal_sound registry.theory hnv b hb, normTerm_eval_normVal, hb']
      · simp only [GTermPattern.eval_metaVar, normVal, hX, hidem]
    have hev : (if evalNormal registry.theory e then e else .metaVar ⟨k + 4⟩).eval
        (normVal registry.theory (extendFrom tv k vs)) = registry.theory.normTerm (e.eval tv) := by
      split
      · rename_i he
        rw [← evalNormal_sound registry.theory hnv e he, normTerm_eval_normVal, he']
      · simp only [GTermPattern.eval_metaVar, normVal, hY, hidem]
    refine ⟨_, by simp only [expVariantBranches]; exact List.mem_append_right _ (List.mem_singleton_self _),
      realized_of_extend registry hk (hag vs) henv ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · show registry.theory.normTerm _ = _
      rw [GTermPattern.eval_func]
      simp only [List.map_cons, List.map_nil, hbv, hev]
      exact hv
    · rcases List.mem_append.mp hc with hc | hc
      · split at hc
        · simp at hc
        · simp only [List.mem_singleton] at hc
          subst hc
          rw [eqTerm_holds_iff, GTermPattern.eval_metaVar, hX, hidem, hb']
      · split at hc
        · simp at hc
        · simp only [List.mem_singleton] at hc
          subst hc
          rw [eqTerm_holds_iff, GTermPattern.eval_metaVar, hY, hidem, he']


/-- **`expVariants` soundness**: the context's equation `l = r`, with `l` resolving to
`exp(b, e)`, holds under the realizing valuation, and the cases cover it
(`expVariantBranches_cover`). -/
theorem checkExpVariantsReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig) (l r : Sig.GTermPattern) (ctxs : List (Ctx Sig))
    (hred : checkExpVariantsReduction registry ctx l r = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  unfold checkExpVariantsReduction at hred
  split at hred
  · simp at hred
  rename_i S hS
  have hlaw := registry.theory.expSyms_sound S hS
  split_ifs at hred with hmem
  simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmem
  have hdefs := ctxDefs_sound registry henv
  have hlr : registry.theory.normTerm (l.eval tv) = registry.theory.normTerm (r.eval tv) := by
    obtain ⟨_, hmem, rfl | rfl⟩ := hmem
    · exact ctxEqPairs_sound registry henv _ hmem
    · exact (ctxEqPairs_sound registry henv _ hmem).symm
  have hres := resolveN_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) l
  dsimp only at hred
  split at hred
  · rename_i g b e hl
    split_ifs at hred with hg
    subst hg
    simp only [Option.some.injEq] at hred
    subst hred
    have hk := Nat.le_max_left (ctxTermCeil ctx) (metaCeil (b.metas ++ e.metas ++ r.metas))
    have hmk : ∀ m ∈ b.metas ++ e.metas ++ r.metas,
        m.val < max (ctxTermCeil ctx) (metaCeil (b.metas ++ e.metas ++ r.metas)) :=
      fun m hm => Nat.lt_of_lt_of_le (metaCeil_gt hm) (Nat.le_max_right _ _)
    refine expVariantBranches_cover registry hlaw henv
      (closeUnderDefs_sound registry.theory tv hdefs _ (IsAtomNorm registry.theory)
        (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv))
      hk (fun m hm => hmk m (by simp [hm])) (fun m hm => hmk m (by simp [hm]))
      (fun m hm => hmk m (by simp [hm])) ?_
    rw [← hl, hres]
    exact hlr
  · simp at hred

end Tamalean.Core.Refutation.Checker
