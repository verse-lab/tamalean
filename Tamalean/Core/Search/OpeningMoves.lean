module

public import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Search.AttackerMoves
public import Tamalean.Core.Search.Invariant.BindersOccur
public import Tamalean.Core.Search.Invariant.InstanceSim
public import Tamalean.Core.Search.ReachedSound
public import Tamalean.Core.Search.Invariant.DecidedFormulas
import Tamalean.Core.Proof.Checker.RefutationCheckerSound

/-!
# The opening of an existential whose opening may not progress

The solved check reports a formula of the leaf that the leaf has not opened (`openedIn`).  For a
conjunction, a disjunction, and an existential of a time point over atoms one of which is at the
bound slot (`opensWithProgress`), the search's opening adds a part or an atom the leaf lacks
(`FormulaMoves.acceptedMoves_ne_nil_of_unopened`).  This module proves the same for the other
existentials: an existential of a message, and an existential of a time point over another body,
which the checker opens by a substitution it asks to be capture-free.  Two facts close the gap.

* **The search reads a formula as the check does** (`formulaMove?`): a formula counts as solved
  only where the check reads it as opened (`openedIn`), whatever the path's bookkeeping says.  So
  a formula whose instance a substitution changed, as the search's eager
  substitution of definitions does (`CriteriaData.eagerSubstitution`), is opened again.
* **The binders occur in their bodies** (`Invariant.bindersOccur`), on a seed and a source table
  whose binders occur.  A binder of the formula is then below the supply, so the checker's
  substitution is capture-free (`captureFree_of_lt`).  The bound slot of a time point occurs in
  the body, so the instance mentions the supply's next slot, which the leaf lacks
  (`mem_timeMetas_subst_of_free`), and the opening progresses.
* **The witness of a message stays in the instance in normal form, or the body is false**, at a
  leaf whose formulas the witness evaluator decides (`Invariant.decidedFormulas`).  The checker
  writes the instance in normal form, which can drop the witness over a carrier whose
  constructors have equations (`x * inv(x)` is `one`).  The evaluator's guards of the bound
  variable put it at an argument-wise path of an atom, which every carrier normalizes argument by
  argument, so the instance in normal form mentions the supply's next name
  (`mem_termMetas_toNormal_of_argwiseIn`); or there are none, and then every disjunct of the body
  has `⊥` as a conjunct (`argwiseIn_or_falsish_of_posGuards`).  A false formula of the leaf has a
  move: `⊥`'s instance, or an opening (`acceptedMoves_ne_nil_of_falsish`).

So a formula the leaf has not opened, whose opening may not progress, has a move, at a leaf in
normal form (`acceptedMoves_ne_nil_of_unopened_msg`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm Tamalean.Core.TraceEval

variable {Sig : GProtocolSignature}

/-! ## Tiers that offer nothing over the carriers of the scope -/

namespace OpeningMoves

open FormulaMoves (mem_of_mem_dedupFirstAux searchAccept searchAccept_fst)
open AttackerMoves (mem_of_mem_kuDiscipline mem_of_partition mem_of_mem_filterMap_searchAccept)

/-- No equation is solved in a group over a carrier without one. -/
theorem groupSolveMove?_eq_none {registry : GRuleRegistry Sig}
    (h : registry.theory.groups = []) {ctx : Ctx Sig} {next : Supply} :
    groupSolveMove? registry ctx next = none := by
  simp [groupSolveMove?, groupEquationMoves, h]

/-- No naming over a carrier without a group. -/
theorem nameTermMove?_eq_none {registry : GRuleRegistry Sig}
    (h : registry.theory.groups = []) {ctx : Ctx Sig} {next : Supply} :
    nameTermMove? registry ctx next = none := by
  simp [nameTermMove?, nameTermMoves, h]

/-- No variants without a table of variants. -/
theorem variantEquationMoves_eq_nil {registry : GRuleRegistry Sig}
    (h : registry.theory.variants = []) {ctx : Ctx Sig} {memo : Memo Sig} :
    variantEquationMoves registry ctx memo = [] := by
  simp [variantEquationMoves, h]

/-- No evaluation without a table of variants. -/
theorem evaluationMove?_eq_none {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    (h : registry.theory.variants = []) {ctx : Ctx Sig} {next : Supply} :
    evaluationMove? registry ctx next = none := by
  simp [evaluationMove?, evaluationMoves, h]

end OpeningMoves

/-! ## Binders below the supply: a capture-free opening that progresses -/

/-- A free metavariable of a formula is one of its metavariables. -/
theorem mem_termMetas_of_mem_free : ∀ (φ : NNFFormula Sig) {x : TermMetaId},
    x ∈ φ.freeTermMetas → x ∈ φ.termMetas
  | .tt, _, h | .ff, _, h => by simp [NNFFormula.freeTermMetas] at h
  | .atom b a, _, h => by
      cases b <;> simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.freeTermMetas] using h
  | .and l r, _, h | .or l r, _, h => by
      simp only [NNFFormula.freeTermMetas, List.mem_append] at h
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        List.mem_append]
      exact h.imp (mem_termMetas_of_mem_free l) (mem_termMetas_of_mem_free r)
  | .allM _ _ b, _, h | .exM _ _ b, _, h => by
      simp only [NNFFormula.freeTermMetas, List.mem_filter] at h
      exact mem_termMetas_of_mem_free b h.1
  | .allT _ b, _, h | .exT _ b, _, h => mem_termMetas_of_mem_free b h

/-- A free slot of a formula is one of its slots. -/
theorem mem_timeMetas_of_mem_free : ∀ (φ : NNFFormula Sig) {i : TimeMetaId},
    i ∈ φ.freeTimeMetas → i ∈ φ.timeMetas
  | .tt, _, h | .ff, _, h => by simp [NNFFormula.freeTimeMetas] at h
  | .atom b a, _, h => by
      cases b <;> simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.freeTimeMetas] using h
  | .and l r, _, h | .or l r, _, h => by
      simp only [NNFFormula.freeTimeMetas, List.mem_append] at h
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        List.mem_append]
      exact h.imp (mem_timeMetas_of_mem_free l) (mem_timeMetas_of_mem_free r)
  | .allM _ _ b, _, h | .exM _ _ b, _, h => mem_timeMetas_of_mem_free b h
  | .allT _ b, _, h | .exT _ b, _, h => by
      simp only [NNFFormula.freeTimeMetas, List.mem_filter] at h
      exact mem_timeMetas_of_mem_free b h.1

/-- **A substitution that brings in no binder of a formula is capture-free**, where the binders
occur in their bodies: a binder of the formula is one of its metavariables or slots, below `k`
and `p`, and the substitution maps each variable to itself or to names from `k` on, each slot
to itself or to a slot from `p` on. -/
theorem captureFree_of_lt : ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {k p : Nat}, φ.bindersOccur = true →
    (∀ z ∈ φ.termMetas, z.val < k) → (∀ i ∈ φ.timeMetas, i.val < p) →
    (∀ y, ∀ z ∈ (σ y).metas, z = y ∨ k ≤ z.val) → (∀ j, ρ j = j ∨ p ≤ (ρ j).val) →
    φ.captureFree σ ρ = true
  | .tt, _, _, _, _, _, _, _, _, _ | .ff, _, _, _, _, _, _, _, _, _
  | .atom _ _, _, _, _, _, _, _, _, _, _ => rfl
  | .and l r, σ, ρ, k, p, hb, hk, hp, hσ, hρ | .or l r, σ, ρ, k, p, hb, hk, hp, hσ, hρ => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at hb
      have hk' : ∀ z, z ∈ l.termMetas ∨ z ∈ r.termMetas → z.val < k := fun z hz =>
        hk z (by simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas]
          using hz)
      have hp' : ∀ i, i ∈ l.timeMetas ∨ i ∈ r.timeMetas → i.val < p := fun i hi =>
        hp i (by simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas]
          using hi)
      simp only [NNFFormula.captureFree, Bool.and_eq_true]
      exact ⟨captureFree_of_lt l hb.1 (fun z hz => hk' z (.inl hz)) (fun i hi => hp' i (.inl hi))
          hσ hρ,
        captureFree_of_lt r hb.2 (fun z hz => hk' z (.inr hz)) (fun i hi => hp' i (.inr hi))
          hσ hρ⟩
  | .allM s z b, σ, ρ, k, p, hb, hk, hp, hσ, hρ | .exM s z b, σ, ρ, k, p, hb, hk, hp, hσ, hρ => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hb
      have hz : z.val < k := hk z (mem_termMetas_of_mem_free b hb.1)
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨fun y _ => ?_, captureFree_of_lt b hb.2 hk hp (fun y m hm => ?_) hρ⟩
      · by_cases hyz : y = z
        · exact .inl hyz
        · right
          cases hmem : (σ y).metas.contains z
          · rfl
          · rcases hσ y z (List.contains_iff_mem.mp hmem) with h | h
            · exact absurd h.symm hyz
            · exact absurd hz (Nat.not_lt.mpr h)
      · simp only [shadowT] at hm
        split at hm
        · rename_i hyz
          simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
          exact .inl (hm.trans hyz.symm)
        · exact hσ y m hm
  | .allT i b, σ, ρ, k, p, hb, hk, hp, hσ, hρ | .exT i b, σ, ρ, k, p, hb, hk, hp, hσ, hρ => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hb
      have hi : i.val < p := hp i (mem_timeMetas_of_mem_free b hb.1)
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]
      refine ⟨fun j _ => ?_, captureFree_of_lt b hb.2 hk hp hσ (fun j => ?_)⟩
      · by_cases hji : j = i
        · exact .inl hji
        · right
          intro hρj
          rcases hρ j with h | h
          · exact hji (h.symm.trans hρj)
          · rw [hρj] at h
            exact absurd hi (Nat.not_lt.mpr h)
      · simp only [shadowI]
        split
        · rename_i hji; exact .inl hji.symm
        · exact hρ j

/-- A metavariable a substitution puts for a free variable of a pattern is one of the
instance's. -/
theorem GActionPattern.mem_metas_subst_of_mem (σ : TermMetaId → Sig.GTermPattern)
    {x m : TermMetaId} (hm : m ∈ (σ x).metas) (A : GActionPattern Sig) (hx : x ∈ A.metas) :
    m ∈ (A.subst σ).metas := by
  cases A with
  | Fresh t | K t | KU t => exact GTermPattern.mem_metas_subst_of_mem σ hm t hx
  | ProtoAction s args =>
      simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      simp only [GActionPattern.subst, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, GTermPattern.mem_metas_subst_of_mem σ hm a hxa⟩

/-- **A metavariable a substitution puts for a free variable of a formula is one of the
instance's.** -/
theorem mem_termMetas_subst_of_free : ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {x m : TermMetaId}, x ∈ φ.freeTermMetas →
    m ∈ (σ x).metas → m ∈ (φ.subst σ ρ).termMetas
  | .tt, _, _, _, _, h, _ | .ff, _, _, _, _, h, _ => by simp [NNFFormula.freeTermMetas] at h
  | .atom b a, σ, ρ, x, m, hx, hm => by
      have key : m ∈ (a.subst σ ρ).toTrace.termMetas := by
        cases a with
        | action A i =>
            simp only [NNFFormula.freeTermMetas, FormulaAtom.toTrace,
              TraceFormula.termMetas] at hx
            simpa [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas] using
              GActionPattern.mem_metas_subst_of_mem σ hm A hx
        | mEq l r =>
            simp only [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas,
              List.mem_append] at hx
            simp only [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas,
              List.mem_append]
            exact hx.imp (GTermPattern.mem_metas_subst_of_mem σ hm l)
              (GTermPattern.mem_metas_subst_of_mem σ hm r)
        | tLt _ _ | tEq _ _ =>
            simp [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas] at hx
      cases b <;> simpa [NNFFormula.subst, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] using key
  | .and l r, σ, ρ, x, m, hx, hm | .or l r, σ, ρ, x, m, hx, hm => by
      simp only [NNFFormula.freeTermMetas, List.mem_append] at hx
      simp only [NNFFormula.subst, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas, List.mem_append]
      exact hx.imp (fun h => mem_termMetas_subst_of_free l h hm)
        (fun h => mem_termMetas_subst_of_free r h hm)
  | .allM s y b, σ, ρ, x, m, hx, hm | .exM s y b, σ, ρ, x, m, hx, hm => by
      simp only [NNFFormula.freeTermMetas, List.mem_filter, decide_eq_true_eq] at hx
      have hm' : m ∈ (shadowT σ y x).metas := by simp only [shadowT, hx.2, ↓reduceIte]; exact hm
      exact mem_termMetas_subst_of_free b hx.1 hm'
  | .allT i b, σ, ρ, x, m, hx, hm | .exT i b, σ, ρ, x, m, hx, hm =>
      mem_termMetas_subst_of_free b hx hm

/-- **The slot a substitution puts for a free slot of a formula is one of the instance's.** -/
theorem mem_timeMetas_subst_of_free : ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {i : TimeMetaId}, i ∈ φ.freeTimeMetas →
    ρ i ∈ (φ.subst σ ρ).timeMetas
  | .tt, _, _, _, h | .ff, _, _, _, h => by simp [NNFFormula.freeTimeMetas] at h
  | .atom b a, σ, ρ, i, hi => by
      have key : ρ i ∈ (a.subst σ ρ).toTrace.timeMetas := by
        cases a <;> simp only [NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
            TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at hi <;>
          simp only [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.timeMetas,
            List.mem_cons, List.not_mem_nil, or_false]
        all_goals first
          | (subst hi; simp)
          | (rcases hi with rfl | rfl <;> simp)
      cases b <;> simpa [NNFFormula.subst, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas] using key
  | .and l r, σ, ρ, i, hi | .or l r, σ, ρ, i, hi => by
      simp only [NNFFormula.freeTimeMetas, List.mem_append] at hi
      simp only [NNFFormula.subst, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas, List.mem_append]
      exact hi.imp (fun h => mem_timeMetas_subst_of_free l h)
        (fun h => mem_timeMetas_subst_of_free r h)
  | .allM s y b, σ, ρ, i, hi | .exM s y b, σ, ρ, i, hi => mem_timeMetas_subst_of_free b hi
  | .allT j b, σ, ρ, i, hi | .exT j b, σ, ρ, i, hi => by
      simp only [NNFFormula.freeTimeMetas, List.mem_filter, decide_eq_true_eq] at hi
      have h := mem_timeMetas_subst_of_free b (σ := σ) (ρ := shadowI ρ j) hi.1
      simp only [shadowI, hi.2, ↓reduceIte] at h
      exact h


/-! ## The witness of an opened existential in normal form

A metavariable at an argument-wise path of a pattern stays in its normal form, over every carrier:
the carrier normalizes an application at such a symbol argument by argument
(`GTheory.argwise_sound`) and fixes the atom that encodes the metavariable. -/

theorem argwisePathList_isSome_iff {argwise : Sig.FunSym → Bool} {x : TermMetaId} :
    ∀ (n : Nat) (ps : List Sig.GTermPattern),
      (argwisePathList argwise x n ps).isSome = true ↔
        ∃ p ∈ ps, (argwisePath? argwise x p).isSome = true
  | _, [] => by simp [argwisePathList]
  | n, p :: ps => by
      simp only [argwisePathList]
      cases h : argwisePath? argwise x p with
      | some q => exact ⟨fun _ => ⟨p, List.mem_cons_self, by simp [h]⟩, fun _ => rfl⟩
      | none =>
          rw [argwisePathList_isSome_iff (n + 1) ps]
          constructor
          · rintro ⟨a, ha, hs⟩; exact ⟨a, List.mem_cons_of_mem _ ha, hs⟩
          · rintro ⟨a, ha, hs⟩
            rcases List.mem_cons.mp ha with rfl | ha
            · simp [h] at hs
            · exact ⟨a, ha, hs⟩

theorem argwisePath?_func_isSome_iff {argwise : Sig.FunSym → Bool} {x : TermMetaId}
    {f : Sig.FunSym} {args : List Sig.GTermPattern} :
    (argwisePath? argwise x (.func f args)).isSome = true ↔
      argwise f = true ∧ ∃ a ∈ args, (argwisePath? argwise x a).isSome = true := by
  simp only [argwisePath?]
  split
  · rename_i hf; rw [argwisePathList_isSome_iff]; simp [hf]
  · rename_i hf; simp [hf]

/-- A variable at an argument-wise path of a pattern is one of its metavariables. -/
theorem mem_metas_of_argwisePath {argwise : Sig.FunSym → Bool} {x : TermMetaId} :
    ∀ u : Sig.GTermPattern, (argwisePath? argwise x u).isSome = true → x ∈ u.metas := by
  intro u
  induction u using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      simp only [argwisePath?] at h
      split at h
      · subst_vars; simp
      · cases h
  | fresh _ | const _ => intro h; simp [argwisePath?] at h
  | func f args ih =>
      intro h
      obtain ⟨-, a, ha, hs⟩ := argwisePath?_func_isSome_iff.mp h
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨a, ha, ih a ha hs⟩

/-- **A metavariable at an argument-wise path stays in the open normal form.** -/
theorem mem_metas_normPat_of_argwisePath (T : GTheory Sig) {k : TermMetaId} :
    ∀ u : Sig.GTermPattern, (argwisePath? T.argwise k u).isSome = true →
      k ∈ (Search.normPat T u).metas := by
  intro u
  induction u using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      have hk := mem_metas_of_argwisePath _ h
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hk
      subst hk
      unfold Search.normPat
      have hn : T.normTerm (GTermPattern.metaVar k : Sig.GTermPattern).encode =
          (GTermPattern.metaVar k : Sig.GTermPattern).encode := by
        simp only [GTermPattern.encode]
        exact T.atomsFixed.1 _
      rw [hn, GTermPattern.decode_encode]
      simp
  | fresh _ | const _ => intro h; simp [argwisePath?] at h
  | func f args ih =>
      intro h
      obtain ⟨hf, a, ha, hs⟩ := argwisePath?_func_isSome_iff.mp h
      have ha' := ih a ha hs
      unfold Search.normPat at ha' ⊢
      rw [GTermPattern.encode_func, T.argwise_sound f hf, GTermPattern.decode_func]
      simp only [GTermPattern.metas_func, List.mem_flatMap, List.map_map]
      exact ⟨_, List.mem_map_of_mem ha, ha'⟩

/-- **A metavariable at an argument-wise path stays in a node's reading of the term**
(`normNodeTerm`), over every carrier: in the open normal form where that is taken, and below a
head kept as it stands otherwise. -/
theorem mem_metas_normNodeTerm_of_argwisePath (T : GTheory Sig) {k : TermMetaId}
    {u : Sig.GTermPattern} (h : (argwisePath? T.argwise k u).isSome = true) :
    k ∈ (normNodeTerm T u).metas := by
  unfold normNodeTerm
  split
  · exact mem_metas_of_argwisePath u h
  · revert h
    induction u using GTermPattern.inductionOn with
    | func f args ih =>
        intro h
        rw [normBelow_eq]
        split
        · exact mem_metas_normPat_of_argwisePath T _ h
        · obtain ⟨-, a, ha, hs⟩ := argwisePath?_func_isSome_iff.mp h
          show k ∈ (GTermPattern.func f (args.map (normBelow T))).metas
          simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map]
          exact ⟨_, ⟨a, ha, rfl⟩, ih a ha hs⟩
    | metaVar y =>
        intro h
        rw [normBelow_eq]
        split
        · exact mem_metas_normPat_of_argwisePath T _ h
        · exact mem_metas_of_argwisePath _ h
    | fresh _ | const _ => intro h; simp [argwisePath?] at h

/-- **A metavariable at an argument-wise path, bound nowhere around it, stays in the term read
with its largest subterms without a bound variable in normal form** (`GTermPattern.normFree`). -/
theorem mem_metas_normFree_of_argwisePath (T : GTheory Sig) {k : TermMetaId}
    {bound : List TermMetaId} (hk : k ∉ bound) :
    ∀ u : Sig.GTermPattern, (argwisePath? T.argwise k u).isSome = true →
      k ∈ (u.normFree T bound).metas := by
  intro u
  induction u using GTermPattern.inductionOn with
  | func f args ih =>
      intro h
      obtain ⟨-, a, ha, hs⟩ := argwisePath?_func_isSome_iff.mp h
      simp only [GTermPattern.normFree]
      split
      · rw [GTermPattern.normFreeList_eq_map]
        simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map]
        exact ⟨_, ⟨a, ha, rfl⟩, ih a ha hs⟩
      · exact mem_metas_normNodeTerm_of_argwisePath T h
  | metaVar y =>
      intro h
      have hy := mem_metas_of_argwisePath _ h
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hy
      subst hy
      simp only [GTermPattern.normFree, GTermPattern.metas_metaVar, List.any_cons,
        List.any_nil, Bool.or_false, List.contains_iff_mem, hk, ↓reduceIte]
      rw [normNodeTerm_of_evalNormal T (t := .metaVar k) rfl]
      simp
  | fresh _ | const _ => intro h; simp [argwisePath?] at h

/-! ## Formulas whose existential's witness stays, and formulas that are false -/

/-- **The variable `x` is at an argument-wise path of an atom of the formula**, with no binder of
`x` around the atom: at its path in an action (`actionPath?`), or in a side of an equation
(`argwisePath?`). -/
def _root_.Tamalean.Core.NNFFormula.argwiseIn (T : GTheory Sig) (x : TermMetaId) :
    NNFFormula Sig → Bool
  | .atom _ (.action A _) => (actionPath? T.argwise x A).isSome
  | .atom _ (.mEq a b) =>
      (argwisePath? T.argwise x a).isSome || (argwisePath? T.argwise x b).isSome
  | .and a b | .or a b => a.argwiseIn T x || b.argwiseIn T x
  | .allM _ y b | .exM _ y b => y != x && b.argwiseIn T x
  | .allT _ b | .exT _ b => b.argwiseIn T x
  | _ => false

/-- **Every disjunct of the formula has `⊥` as a conjunct**, through its existentials: the formula
holds nowhere, and its openings lead to `⊥`. -/
def _root_.Tamalean.Core.NNFFormula.falsish : NNFFormula Sig → Bool
  | .ff => true
  | .and a b => a.falsish || b.falsish
  | .or a b => a.falsish && b.falsish
  | .exM _ _ b | .exT _ b => b.falsish
  | _ => false

/-- The connectives and quantifiers of a formula, counted. -/
def _root_.Tamalean.Core.NNFFormula.skel : NNFFormula Sig → Nat
  | .and a b | .or a b => a.skel + b.skel + 1
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.skel + 1
  | _ => 1

theorem skel_subst (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, (φ.subst σ ρ).skel = φ.skel
  | .tt | .ff | .atom _ _ => rfl
  | .and a b | .or a b => by simp [NNFFormula.subst, NNFFormula.skel, skel_subst σ ρ a, skel_subst σ ρ b]
  | .allM _ x b | .exM _ x b => by simp [NNFFormula.subst, NNFFormula.skel, skel_subst _ ρ b]
  | .allT i b | .exT i b => by simp [NNFFormula.subst, NNFFormula.skel, skel_subst σ _ b]

theorem falsish_subst (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, (φ.subst σ ρ).falsish = φ.falsish
  | .tt | .ff | .atom _ _ => rfl
  | .and a b | .or a b => by
      simp [NNFFormula.subst, NNFFormula.falsish, falsish_subst σ ρ a, falsish_subst σ ρ b]
  | .allM _ x b | .exM _ x b => by simp [NNFFormula.subst, NNFFormula.falsish, falsish_subst _ ρ b]
  | .allT i b | .exT i b => by simp [NNFFormula.subst, NNFFormula.falsish, falsish_subst σ _ b]

theorem skel_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), (φ.toNormal T bound).skel = φ.skel
  | .tt, _ | .ff, _ | .atom _ _, _ => rfl
  | .and a b, bound | .or a b, bound => by
      simp [NNFFormula.toNormal, NNFFormula.skel, skel_toNormal T a, skel_toNormal T b]
  | .allM _ x b, bound | .exM _ x b, bound => by
      simp [NNFFormula.toNormal, NNFFormula.skel, skel_toNormal T b]
  | .allT i b, bound | .exT i b, bound => by
      simp [NNFFormula.toNormal, NNFFormula.skel, skel_toNormal T b]

theorem falsish_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), (φ.toNormal T bound).falsish = φ.falsish
  | .tt, _ | .ff, _ | .atom _ _, _ => rfl
  | .and a b, bound | .or a b, bound => by
      simp [NNFFormula.toNormal, NNFFormula.falsish, falsish_toNormal T a, falsish_toNormal T b]
  | .allM _ x b, bound | .exM _ x b, bound => by
      simp [NNFFormula.toNormal, NNFFormula.falsish, falsish_toNormal T b]
  | .allT i b, bound | .exT i b, bound => by
      simp [NNFFormula.toNormal, NNFFormula.falsish, falsish_toNormal T b]

/-- A formula in normal form is the formula, or the formula with its atoms in normal form. -/
theorem formula_toNormal_cases (T : GTheory Sig) (φ : NNFFormula Sig) :
    ∃ ψ, (Constraint.formula φ).toNormal T = .formula ψ ∧ (ψ = φ ∨ ψ = φ.toNormal T []) := by
  unfold Constraint.toNormal
  split
  · exact ⟨φ, rfl, .inl rfl⟩
  · exact ⟨_, rfl, .inr rfl⟩

/-- Of two guard sets, the one `preferGuards` takes is one of them. -/
theorem preferGuards_cases {G : Type} {cost : G → Nat} {a b : Option (List G)} {gs : List G}
    (h : preferGuards cost a b = some gs) : a = some gs ∨ b = some gs := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [preferGuards] at h
  · cases h
  · exact .inr h
  · exact .inl h
  · split at h
    · exact .inr h
    · exact .inl h

/-- **A variable with guards in a formula is at an argument-wise path of one of its atoms, or the
formula is false** (`NNFFormula.falsish`): every guard the evaluator reads is an atom with the
variable at an argument-wise path, or reads through one of a variable bound inside, and only a
`⊥` gives a formula no guard. -/
theorem argwiseIn_or_falsish_of_posGuards (T : GTheory Sig) (x : TermMetaId) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) {gs : List (Guard Sig)},
      posGuards T x bound φ = some gs → φ.argwiseIn T x = true ∨ φ.falsish = true
  | .ff, _, _, _ => .inr rfl
  | .tt, _, _, h => by simp [posGuards] at h
  | .atom true (.action A i), _, _, h => by
      left
      simp only [posGuards, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, -⟩ := h
      simp [NNFFormula.argwiseIn, hp]
  | .atom true (.mEq a b), bound, _, h => by
      left
      simp only [posGuards, eqGuard] at h
      simp only [NNFFormula.argwiseIn, Bool.or_eq_true]
      cases ha : argwisePath? T.argwise x a <;> cases hb : argwisePath? T.argwise x b <;>
        simp_all
  | .atom true (.tLt _ _), _, _, h | .atom true (.tEq _ _), _, _, h => by simp [posGuards] at h
  | .atom false _, _, _, h => by simp [posGuards] at h
  | .and a b, bound, _, h => by
      simp only [posGuards] at h
      rcases preferGuards_cases h with h | h
      · rcases argwiseIn_or_falsish_of_posGuards T x a bound h with h | h <;>
          simp [NNFFormula.argwiseIn, NNFFormula.falsish, h]
      · rcases argwiseIn_or_falsish_of_posGuards T x b bound h with h | h <;>
          simp [NNFFormula.argwiseIn, NNFFormula.falsish, h]
  | .or a b, bound, _, h => by
      simp only [posGuards, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨ga, ha, gb, hb, -⟩ := h
      rcases argwiseIn_or_falsish_of_posGuards T x a bound ha with h₁ | h₁ <;>
        rcases argwiseIn_or_falsish_of_posGuards T x b bound hb with h₂ | h₂ <;>
          simp [NNFFormula.argwiseIn, NNFFormula.falsish, h₁, h₂]
  | .exM _ y body, bound, _, h => by
      simp only [posGuards, guardsUnder] at h
      split at h
      · cases h
      rename_i hyx
      have hbody : ∃ bs gs', posGuards T x bs body = some gs' := by
        cases hg : posGuards T x (y :: bound) body with
        | some gs' => exact ⟨_, _, hg⟩
        | none =>
            rw [hg] at h
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨gs', hg', -⟩ := h
            exact ⟨_, _, hg'⟩
      obtain ⟨bs, gs', hg⟩ := hbody
      rcases argwiseIn_or_falsish_of_posGuards T x body bs hg with h | h
      · left; simp [NNFFormula.argwiseIn, h, hyx]
      · right; simpa [NNFFormula.falsish] using h
  | .exT _ body, bound, _, h => by
      simp only [posGuards] at h
      simpa [NNFFormula.argwiseIn, NNFFormula.falsish] using
        argwiseIn_or_falsish_of_posGuards T x body bound h
  | .allM _ _ _, _, _, h | .allT _ _, _, _, h => by simp [posGuards] at h

/-- A substitution that puts `k` for `x` keeps an argument-wise path of `x` one of `k`. -/
theorem argwisePath?_subst_witness {argwise : Sig.FunSym → Bool} {x k : TermMetaId}
    {σ : TermMetaId → Sig.GTermPattern} (hσ : σ x = .metaVar k) :
    ∀ u : Sig.GTermPattern, (argwisePath? argwise x u).isSome = true →
      (argwisePath? argwise k (u.subst σ)).isSome = true := by
  intro u
  induction u using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      have hy := mem_metas_of_argwisePath _ h
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hy
      subst hy
      rw [GTermPattern.subst_metaVar, hσ]
      simp [argwisePath?]
  | fresh _ | const _ => intro h; simp [argwisePath?] at h
  | func f args ih =>
      intro h
      obtain ⟨hf, a, ha, hs⟩ := argwisePath?_func_isSome_iff.mp h
      rw [GTermPattern.subst_func]
      refine argwisePath?_func_isSome_iff.mpr ⟨hf, _, ?_, ih a ha hs⟩
      exact List.mem_map_of_mem ha

theorem actionPath?_subst_witness {argwise : Sig.FunSym → Bool} {x k : TermMetaId}
    {σ : TermMetaId → Sig.GTermPattern} (hσ : σ x = .metaVar k) (A : GActionPattern Sig)
    (h : (actionPath? argwise x A).isSome = true) :
    (actionPath? argwise k (A.subst σ)).isSome = true := by
  cases A with
  | Fresh t | K t | KU t =>
      simp only [actionPath?, Option.isSome_map, GActionPattern.subst] at h ⊢
      exact argwisePath?_subst_witness hσ t h
  | ProtoAction a args =>
      simp only [actionPath?, GActionPattern.subst] at h ⊢
      obtain ⟨b, hb, hs⟩ := (argwisePathList_isSome_iff 0 args).mp h
      exact (argwisePathList_isSome_iff 0 _).mpr
        ⟨_, List.mem_map_of_mem hb, argwisePath?_subst_witness hσ b hs⟩

/-- **The instance of a formula keeps its free variable's argument-wise paths, at the variable put
for it**, where every binder of the formula occurs in its body and every variable of the formula
is below that variable (`k`), so that no binder is `k`. -/
theorem argwiseIn_subst (T : GTheory Sig) {x k : TermMetaId} :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId},
      σ x = .metaVar k → φ.bindersOccur = true → (∀ z ∈ φ.termMetas, z.val < k.val) →
        φ.argwiseIn T x = true → (φ.subst σ ρ).argwiseIn T k = true
  | .tt, _, _, _, _, _, h | .ff, _, _, _, _, _, h => by simp [NNFFormula.argwiseIn] at h
  | .atom b (.action A i), σ, ρ, hσ, _, _, h => by
      simp only [NNFFormula.argwiseIn] at h
      simpa [NNFFormula.subst, FormulaAtom.subst, NNFFormula.argwiseIn] using
        actionPath?_subst_witness hσ A h
  | .atom b (.mEq l r), σ, ρ, hσ, _, _, h => by
      simp only [NNFFormula.argwiseIn, Bool.or_eq_true] at h
      simp only [NNFFormula.subst, FormulaAtom.subst, NNFFormula.argwiseIn, Bool.or_eq_true]
      exact h.imp (argwisePath?_subst_witness hσ l) (argwisePath?_subst_witness hσ r)
  | .atom _ (.tLt _ _), _, _, _, _, _, h | .atom _ (.tEq _ _), _, _, _, _, _, h => by
      simp [NNFFormula.argwiseIn] at h
  | .and a b, σ, ρ, hσ, hb, hlt, h | .or a b, σ, ρ, hσ, hb, hlt, h => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at hb
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        List.mem_append] at hlt
      simp only [NNFFormula.argwiseIn, Bool.or_eq_true] at h
      simp only [NNFFormula.subst, NNFFormula.argwiseIn, Bool.or_eq_true]
      exact h.imp
        (argwiseIn_subst T a hσ hb.1 (fun z hz => hlt z (.inl hz)))
        (argwiseIn_subst T b hσ hb.2 (fun z hz => hlt z (.inr hz)))
  | .allM s y b, σ, ρ, hσ, hb, hlt, h | .exM s y b, σ, ρ, hσ, hb, hlt, h => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hb
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] at hlt
      simp only [NNFFormula.argwiseIn, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have hyk : y ≠ k := fun hyk => by
        have := hlt y (mem_termMetas_of_mem_free b hb.1)
        rw [hyk] at this
        exact Nat.lt_irrefl _ this
      have hσ' : shadowT σ y x = .metaVar k := by
        simp only [shadowT, Ne.symm h.1, ↓reduceIte]; exact hσ
      simp only [NNFFormula.subst, NNFFormula.argwiseIn, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hyk, argwiseIn_subst T b hσ' hb.2 hlt h.2⟩
  | .allT i b, σ, ρ, hσ, hb, hlt, h | .exT i b, σ, ρ, hσ, hb, hlt, h => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at hb
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] at hlt
      simp only [NNFFormula.argwiseIn] at h
      simpa [NNFFormula.subst, NNFFormula.argwiseIn] using argwiseIn_subst T b hσ hb.2 hlt h

/-- **A variable at an argument-wise path of an atom of a formula, bound nowhere around it, stays
in the formula in normal form** (`NNFFormula.toNormal`). -/
theorem mem_termMetas_toNormal_of_argwiseIn (T : GTheory Sig) {k : TermMetaId} :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), k ∉ bound → φ.argwiseIn T k = true →
      k ∈ (φ.toNormal T bound).termMetas
  | .tt, _, _, h | .ff, _, _, h => by simp [NNFFormula.argwiseIn] at h
  | .atom b (.action A i), bound, hk, h => by
      simp only [NNFFormula.argwiseIn] at h
      have key : k ∈ (A.normFree T bound).metas := by
        cases A with
        | Fresh t | K t | KU t =>
            simp only [actionPath?, Option.isSome_map] at h
            simpa [GActionPattern.normFree] using mem_metas_normFree_of_argwisePath T hk t h
        | ProtoAction a args =>
            simp only [actionPath?] at h
            obtain ⟨c, hc, hs⟩ := (argwisePathList_isSome_iff 0 args).mp h
            simp only [GActionPattern.normFree, GActionPattern.metas_ProtoAction, List.mem_flatMap,
              List.mem_map]
            exact ⟨_, ⟨c, hc, rfl⟩, mem_metas_normFree_of_argwisePath T hk c hs⟩
      cases b <;> simpa [NNFFormula.toNormal, FormulaAtom.toNormal, NNFFormula.termMetas,
        NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using key
  | .atom b (.mEq l r), bound, hk, h => by
      simp only [NNFFormula.argwiseIn, Bool.or_eq_true] at h
      have key : k ∈ (l.normFree T bound).metas ∨ k ∈ (r.normFree T bound).metas :=
        h.imp (mem_metas_normFree_of_argwisePath T hk l) (mem_metas_normFree_of_argwisePath T hk r)
      cases b <;> simpa [NNFFormula.toNormal, FormulaAtom.toNormal, NNFFormula.termMetas,
        NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using key
  | .atom _ (.tLt _ _), _, _, h | .atom _ (.tEq _ _), _, _, h => by
      simp [NNFFormula.argwiseIn] at h
  | .and a b, bound, hk, h | .or a b, bound, hk, h => by
      simp only [NNFFormula.argwiseIn, Bool.or_eq_true] at h
      have := h.imp (mem_termMetas_toNormal_of_argwiseIn T a bound hk)
        (mem_termMetas_toNormal_of_argwiseIn T b bound hk)
      simpa [NNFFormula.toNormal, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] using this
  | .allM s y b, bound, hk, h | .exM s y b, bound, hk, h => by
      simp only [NNFFormula.argwiseIn, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      have hk' : k ∉ y :: bound := by
        simp only [List.mem_cons, not_or]; exact ⟨Ne.symm h.1, hk⟩
      simpa [NNFFormula.toNormal, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] using mem_termMetas_toNormal_of_argwiseIn T b _ hk' h.2
  | .allT i b, bound, hk, h | .exT i b, bound, hk, h => by
      simp only [NNFFormula.argwiseIn] at h
      simpa [NNFFormula.toNormal, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] using mem_termMetas_toNormal_of_argwiseIn T b bound hk h

/-- A conjunction of atoms is not false. -/
theorem falsish_of_conjSignedAtoms : ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
    conjSignedAtoms φ = some atoms → φ.falsish = false
  | .atom _ _, _, _ => rfl
  | .and l r, atoms, h => by
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        simp [NNFFormula.falsish, falsish_of_conjSignedAtoms hl, falsish_of_conjSignedAtoms hr]
      · cases h
  | .tt, _, h | .ff, _, h | .or _ _, _, h | .allM _ _ _, _, h | .exM _ _ _, _, h
  | .allT _ _, _, h | .exT _ _, _, h => by simp [conjSignedAtoms] at h

/-- **A time existential whose bound slot occurs in a body of atoms opens with progress**: one
of the atoms mentions the bound slot. -/
theorem any_timeMetas_of_conjSignedAtoms : ∀ (body : NNFFormula Sig)
    {atoms : List (Bool × FormulaAtom Sig)} {i : TimeMetaId},
    conjSignedAtoms body = some atoms → i ∈ body.freeTimeMetas →
    (atoms.any fun sa => (NNFFormula.atom sa.1 sa.2).timeMetas.contains i) = true
  | .atom b a, atoms, i, h, hi => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      refine List.any_eq_true.mpr ⟨(b, a), List.mem_singleton_self _, ?_⟩
      refine List.contains_iff_mem.mpr ?_
      cases b <;> simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.freeTimeMetas] using hi
  | .and l r, atoms, i, h, hi => by
      simp only [conjSignedAtoms] at h
      cases hl : conjSignedAtoms l <;> cases hr : conjSignedAtoms r <;> rw [hl, hr] at h <;>
        try cases h
      rename_i ls rs
      simp only [NNFFormula.freeTimeMetas, List.mem_append] at hi
      simp only [List.any_append, Bool.or_eq_true]
      exact hi.imp (any_timeMetas_of_conjSignedAtoms l hl) (any_timeMetas_of_conjSignedAtoms r hr)
  | .tt, _, _, h, _ | .ff, _, _, h, _ | .or _ _, _, _, h, _ | .allM _ _ _, _, _, h, _
  | .exM _ _ _, _, _, h, _ | .allT _ _, _, _, h, _ | .exT _ _, _, _, h, _ => by
      simp [conjSignedAtoms] at h

/-! ## The opening is a move -/

/-- **A formula of the leaf that the leaf has not opened, whose opening may not progress, has a
move**: its opening, an existential of a time point over another body, or one of a message whose
instance in normal form the leaf's expansion lacks (`hnew`).

* The search proposes the opening (`formulaMove?`), among the chases: it reads the formula as the
  check does (`openedIn`), whatever the path's bookkeeping says, so that a formula whose
  instance a substitution changed is opened again.
* The checker accepts it: the formula's binders occur in their bodies (`Invariant.bindersOccur`),
  so they are below the supply, and the substitution is capture-free (`captureFree_of_lt`).
* Its case progresses: of a time point, the bound slot occurs in the body, so the instance
  mentions the supply's next slot, which the leaf lacks; of a message, the case adds the instance
  in normal form, which the expansion lacks.

The scope gives the condition that the binders occur in the contexts the checker reaches. -/
theorem acceptedMoves_ne_nil_of_not_openedIn_msg {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (hnew : ∀ s x body, φ = .exM s x body →
      (Constraint.formula (body.subst (openMsgSubst x ⟨l.next.term⟩) id)).toNormal
        registry.theory ∉ readCtx l.ctx)
    (hb : ∀ ctx, Reached registry D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀)
    (hl : SearchReachable registry D ctx₀ l)
    (hmem : Constraint.formula φ ∈ readCtx l.ctx)
    (hop : openedIn registry.theory (readCtx l.ctx)
      ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ = false)
    (hff : φ ≠ .ff) (hp : opensWithProgress φ = false) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  have hbounds : l.next.Bounds l.ctx := hl.bounds
  have hin : Constraint.formula φ ∈ l.ctx := by
    rcases formula_mem_of_mem_readCtx hmem with h | ⟨s, t, rfl⟩
    · exact h
    · simp [openedIn] at hop
  have hφb : φ.bindersOccur = true := hb _ (hl.reached hsn) _ hin
  -- the search reads the formula as the check does: not opened, whatever the bookkeeping says
  have hsolved' : ∀ c : Bool, (c && openedIn registry.theory (readCtx (readCtx l.ctx))
      ((readCtx (readCtx l.ctx)).flatMap Constraint.timeMetas).eraseDups φ) = false := by
    rw [AttackerMoves.readCtx_idem]; intro c; rw [hop]; simp
  -- the opening, the chase it is, and that the search accepts it
  suffices ∃ r, formulaMove? registry.theory (readCtx l.ctx) l.memo φ = some (some r) ∧
      (∀ s A, r ≠ .solveAction s A) ∧ r.dataChecked = true ∧
      (FormulaMoves.searchAccept registry D l.next l.ctx r).isSome = true by
    obtain ⟨r, hr, -, hd, ha⟩ := this
    exact FormulaMoves.acceptedMoves_ne_nil_of_chase
      (FormulaMoves.mem_chaseMoves_of_mem_formulaMoves (FormulaMoves.mem_formulaMoves hmem hr))
      hd ha
  have hlt : ∀ z ∈ φ.termMetas, z.val < l.next.term := fun z hz =>
    hbounds.term_lt hin hz
  have hslt : ∀ i ∈ φ.timeMetas, i.val < l.next.slot := fun i hi =>
    hbounds.slot_lt hin hi
  cases φ with
  | ff => exact absurd rfl hff
  | and _ _ | or _ _ => simp [opensWithProgress] at hp
  | tt | atom _ _ | allM _ _ _ | allT _ _ => simp [openedIn] at hop
  | exM s x body =>
      have hbody := hφb
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hbody
      have hcf : body.captureFree (openMsgSubst x ⟨l.next.term⟩) id = true :=
        captureFree_of_lt body (k := l.next.term) (p := l.next.slot) hbody.2 hlt hslt
          (fun y z hz => by
            simp only [openMsgSubst] at hz
            split at hz <;> simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hz <;>
              subst hz
            · exact .inr (Nat.le_refl _)
            · exact .inl rfl)
          (fun j => .inl rfl)
      refine ⟨.openExistsMsg (.exM s x body), by simp [formulaMove?, hsolved'], fun _ _ => nofun,
        rfl,
        ?_⟩
      have hc : checkReductionFrom registry l.next l.ctx (.openExistsMsg (.exM s x body)) =
          some [l.next.case registry.theory
            (.formula (body.subst (openMsgSubst x ⟨l.next.term⟩) id) ::
              sortConditions s ⟨l.next.term⟩) l.ctx] := by
        simp [checkReductionFrom, checkOpenExistsMsg, hin, hcf]
      refine FormulaMoves.searchAccept_of_progress (r := .openExistsMsg (.exM s x body))
        (fun _ _ => nofun) (fun _ _ => nofun) (fun _ _ _ _ => nofun) hc fun c hc' => ?_
      rw [List.mem_singleton.mp hc']
      exact FormulaMoves.progresses_case List.mem_cons_self rfl (hnew s x body rfl)
  | exT bound body =>
      have hbody := hφb
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hbody
      have ha : conjSignedAtoms body = none := by
        cases ha : conjSignedAtoms body with
        | none => rfl
        | some atoms =>
            simp only [opensWithProgress, ha] at hp
            rw [any_timeMetas_of_conjSignedAtoms body ha hbody.1] at hp
            cases hp
      have hcf : body.captureFree (fun y => .metaVar y)
          (fun j => if j = bound then ⟨l.next.slot⟩ else j) = true :=
        captureFree_of_lt body (k := l.next.term) (p := l.next.slot) hbody.2 hlt hslt
          (fun y z hz => by simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hz
                            exact .inl hz)
          (fun j => by
            split
            · exact .inr (Nat.le_refl _)
            · exact .inl rfl)
      refine ⟨.openExistsFormula (.exT bound body), ?_, fun _ _ => nofun, rfl, ?_⟩
      · cases body
        case atom b a => simp [conjSignedAtoms] at ha
        all_goals simp [formulaMove?, hsolved']
      · have hc : checkReductionFrom registry l.next l.ctx
            (.openExistsFormula (.exT bound body)) =
            some [l.next.case registry.theory [.formula (body.subst (fun y => .metaVar y)
              (fun j => if j = bound then ⟨l.next.slot⟩ else j))] l.ctx] := by
          simp [checkReductionFrom, checkOpenExistsFormula, hin, ha, openExistsGeneral, hcf]
        refine FormulaMoves.searchAccept_of_progress (r := .openExistsFormula (.exT bound body))
          (fun _ _ => nofun) (fun _ _ => nofun) (fun _ _ _ _ => nofun) hc fun c hc' => ?_
        rw [List.mem_singleton.mp hc']
        refine FormulaMoves.progresses_case (List.mem_singleton_self _) rfl
          (FormulaMoves.not_mem_readCtx_of_slot hbounds ?_)
        have := mem_timeMetas_subst_of_free body (σ := fun y => .metaVar y)
          (ρ := fun j => if j = bound then ⟨l.next.slot⟩ else j) hbody.1
        rw [Constraint.timeMetas_toNormal]
        simpa [Constraint.timeMetas] using this


/-- **A formula the context has as given or in normal form** (`Ctx.containsNormal`, as the
solved check reads an opened instance) is a formula of the context with the same connectives and
the same falsity (`skel_toNormal`, `falsish_toNormal`). -/
theorem exists_mem_of_containsNormal {T : GTheory Sig} {ctx : Ctx Sig} {χ : NNFFormula Sig}
    (h : ctx.containsNormal T (.formula χ) = true) :
    ∃ χ', Constraint.formula χ' ∈ ctx ∧ χ'.skel = χ.skel ∧ χ'.falsish = χ.falsish := by
  obtain ⟨χ', h', rfl | rfl⟩ := Ctx.mem_of_containsNormal h
  · exact ⟨_, h', rfl, rfl⟩
  · exact ⟨_, h', skel_toNormal T χ [], falsish_toNormal T χ []⟩

/-- **A false formula of the leaf's expansion has a move**, at a leaf in normal form: `⊥` its
instance; a conjunction, a disjunction or an existential the leaf has not opened its opening,
which progresses (`FormulaMoves.acceptedMoves_ne_nil_of_not_openedIn`,
`acceptedMoves_ne_nil_of_not_openedIn_msg`), or whose instance in normal form is a false formula
of the expansion already; and one the leaf has opened has a false part or instance in the
expansion.  By induction on the formula's connectives and quantifiers (`NNFFormula.skel`). -/
theorem acceptedMoves_ne_nil_of_falsish {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} (hnf : Ctx.Normal registry.theory l.ctx)
    (hb : ∀ ctx, Reached registry D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀) (hl : SearchReachable registry D ctx₀ l) :
    ∀ (n : Nat) (ψ : NNFFormula Sig), ψ.skel < n → ψ.falsish = true →
      Constraint.formula ψ ∈ readCtx l.ctx → acceptedMoves registry D l.ctx l.memo l.next ≠ []
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, ψ, hs, hψ, hmem => by
      have ih := acceptedMoves_ne_nil_of_falsish hnf hb hsn hl n
      cases hop : openedIn registry.theory (readCtx l.ctx)
          ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups ψ with
      | false =>
          by_cases hff : ψ = .ff
          · subst hff
            rcases formula_mem_of_mem_readCtx hmem with h | ⟨_, _, h⟩
            · exact FormulaMoves.acceptedMoves_ne_nil_of_mem_falsum h
            · cases h
          cases hp : opensWithProgress ψ
          · by_cases hnew : ∀ s x body, ψ = .exM s x body →
                (Constraint.formula (body.subst (openMsgSubst x ⟨l.next.term⟩) id)).toNormal
                  registry.theory ∉ readCtx l.ctx
            · exact acceptedMoves_ne_nil_of_not_openedIn_msg hnew hb hsn hl hmem hop hff hp
            · simp only [not_forall, not_not] at hnew
              obtain ⟨s, x, body, rfl, hin⟩ := hnew
              obtain ⟨χ, hχ, hχe⟩ := formula_toNormal_cases registry.theory
                (body.subst (openMsgSubst x ⟨l.next.term⟩) id)
              rw [hχ] at hin
              simp only [NNFFormula.skel, NNFFormula.falsish] at hs hψ
              refine ih χ ?_ ?_ hin
              · rcases hχe with rfl | rfl
                · rw [skel_subst]; omega
                · rw [skel_toNormal, skel_subst]; omega
              · rcases hχe with rfl | rfl
                · rw [falsish_subst]; exact hψ
                · rw [falsish_toNormal, falsish_subst]; exact hψ
          · exact FormulaMoves.acceptedMoves_ne_nil_of_not_openedIn hl.bounds hnf hmem hop hp
      | true =>
          cases ψ with
          | and a b =>
              simp only [openedIn, Bool.and_eq_true, List.contains_iff_mem] at hop
              simp only [NNFFormula.falsish, Bool.or_eq_true] at hψ
              simp only [NNFFormula.skel] at hs
              rcases hψ with h | h
              · exact ih a (by omega) h hop.1
              · exact ih b (by omega) h hop.2
          | or a b =>
              simp only [openedIn, Bool.or_eq_true, List.contains_iff_mem] at hop
              simp only [NNFFormula.falsish, Bool.and_eq_true] at hψ
              simp only [NNFFormula.skel] at hs
              rcases hop with h | h
              · exact ih a (by omega) hψ.1 h
              · exact ih b (by omega) hψ.2 h
          | exT i body =>
              simp only [NNFFormula.falsish] at hψ
              simp only [NNFFormula.skel] at hs
              simp only [openedIn] at hop
              split at hop
              · rename_i atoms ha
                rw [falsish_of_conjSignedAtoms ha] at hψ
                cases hψ
              · obtain ⟨p, -, hp⟩ := List.any_eq_true.mp hop
                simp only [Bool.and_eq_true] at hp
                obtain ⟨χ, hχ, hsk, hfs⟩ := exists_mem_of_containsNormal hp.1
                exact ih χ (by rw [hsk, skel_subst]; omega) (by rw [hfs, falsish_subst]; exact hψ)
                  hχ
          | exM s x body =>
              simp only [NNFFormula.falsish] at hψ
              simp only [NNFFormula.skel] at hs
              simp only [openedIn, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hop
              rcases hop with ⟨k, -, ⟨hk, -⟩, -⟩ | hop
              · obtain ⟨χ, hχ, hsk, hfs⟩ := exists_mem_of_containsNormal hk
                exact ih χ (by rw [hsk, skel_subst]; omega) (by rw [hfs, falsish_subst]; exact hψ)
                  hχ
              · split at hop
                · obtain ⟨c, -, hc⟩ := List.any_eq_true.mp hop
                  split at hc
                  · obtain ⟨t, -, ht⟩ := List.any_eq_true.mp hc
                    simp only [Bool.and_eq_true] at ht
                    obtain ⟨χ, hχ, hsk, hfs⟩ := exists_mem_of_containsNormal ht.1
                    exact ih χ (by rw [hsk, skel_subst]; omega)
                      (by rw [hfs, falsish_subst]; exact hψ) hχ
                  · cases hc
                · cases hop
          | ff => simp [openedIn] at hop
          | tt | atom _ _ | allM _ _ _ | allT _ _ => simp [NNFFormula.falsish] at hψ

/-- **An existential the leaf has not opened, whose opening may not progress, has a move**, at a
leaf in normal form whose formulas the witness evaluator decides, over every carrier: its opening,
whose instance in normal form the expansion lacks (`acceptedMoves_ne_nil_of_not_openedIn_msg`).
Where the expansion has that instance, the existential is of a message, and its variable has
guards (`posGuards`): at an argument-wise path of an atom, where the instance in normal form
mentions the opening's new metavariable (`mem_termMetas_toNormal_of_argwiseIn`), which the
expansion lacks; or the body is false (`NNFFormula.falsish`), and so is the instance the expansion
has, which has a move (`acceptedMoves_ne_nil_of_falsish`). -/
theorem acceptedMoves_ne_nil_of_not_openedIn_msg_normal {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (hnf : Ctx.Normal registry.theory l.ctx) (hdec : DecidedIn registry.theory false l.ctx)
    (hb : ∀ ctx, Reached registry D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀)
    (hl : SearchReachable registry D ctx₀ l)
    (hmem : Constraint.formula φ ∈ readCtx l.ctx)
    (hop : openedIn registry.theory (readCtx l.ctx)
      ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ = false)
    (hff : φ ≠ .ff) (hp : opensWithProgress φ = false) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  by_cases hnew : ∀ s x body, φ = .exM s x body →
      (Constraint.formula (body.subst (openMsgSubst x ⟨l.next.term⟩) id)).toNormal
        registry.theory ∉ readCtx l.ctx
  · exact acceptedMoves_ne_nil_of_not_openedIn_msg hnew hb hsn hl hmem hop hff hp
  simp only [not_forall, not_not] at hnew
  obtain ⟨s, x, body, rfl, hin⟩ := hnew
  have hin' : Constraint.formula (.exM s x body) ∈ l.ctx := by
    rcases formula_mem_of_mem_readCtx hmem with h | ⟨_, _, h⟩
    · exact h
    · cases h
  obtain ⟨χ, hχ, hχe⟩ := formula_toNormal_cases registry.theory
    (body.subst (openMsgSubst x ⟨l.next.term⟩) id)
  rw [hχ] at hin
  -- the evaluator's guards of the existential's variable
  have hg : (posGuards registry.theory x [] body).isSome = true := by
    have := hdec _ hin'
    simp only [Constraint.decOK, Bool.false_and, Bool.or_false, decidesB,
      Bool.and_eq_true] at this
    exact this.1
  obtain ⟨gs, hgs⟩ := Option.isSome_iff_exists.mp hg
  rcases argwiseIn_or_falsish_of_posGuards registry.theory x body [] hgs with harg | hfal
  · -- the instance in normal form mentions the new metavariable, which the expansion lacks
    exfalso
    have hφb : (NNFFormula.exM s x body).bindersOccur = true := hb _ (hl.reached hsn) _ hin'
    simp only [NNFFormula.bindersOccur, Bool.and_eq_true, List.contains_iff_mem] at hφb
    have hlt : ∀ z ∈ body.termMetas, z.val < (⟨l.next.term⟩ : TermMetaId).val := fun z hz =>
      hl.bounds.term_lt hin' hz
    have hsub := argwiseIn_subst registry.theory body (σ := openMsgSubst x ⟨l.next.term⟩)
      (ρ := id) (by simp [openMsgSubst]) hφb.2 hlt harg
    have hk : (⟨l.next.term⟩ : TermMetaId) ∈ (Constraint.formula χ).termMetas := by
      rcases hχe with rfl | rfl
      · exact mem_termMetas_subst_of_free body hφb.1 (by simp [openMsgSubst])
      · exact mem_termMetas_toNormal_of_argwiseIn _ _ [] (by simp) hsub
    exact Nat.lt_irrefl _ (hl.bounds.term_lt_expand hin hk)
  · refine acceptedMoves_ne_nil_of_falsish hnf hb hsn hl _ χ (Nat.lt_succ_self _) ?_ hin
    rcases hχe with rfl | rfl
    · rw [falsish_subst]; exact hfal
    · rw [falsish_toNormal, falsish_subst]; exact hfal

/-- **A formula not opened, whose opening may not progress, has a move**: the check reports it at
a formula of the leaf that the leaf has not opened (`FormulaMoves.formulaFailure_unopened`),
which has a move at a leaf in normal form whose formulas the witness evaluator decides
(`acceptedMoves_ne_nil_of_not_openedIn_msg_normal`). -/
theorem acceptedMoves_ne_nil_of_unopened_msg {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (hnf : Ctx.Normal registry.theory l.ctx) (hdec : DecidedIn registry.theory false l.ctx)
    (hb : ∀ ctx, Reached registry D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀)
    (hl : SearchReachable registry D ctx₀ l)
    (hf : leafFailure registry D lemmas l = .ok (some (.goal (.formula (.unopened φ)))))
    (hff : φ ≠ .ff) (hp : opensWithProgress φ = false) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨hmem, hop⟩ :=
    FormulaMoves.formulaFailure_unopened (leafFailure_eq_formula hf)
  exact acceptedMoves_ne_nil_of_not_openedIn_msg_normal hnf hdec hb hsn hl hmem hop hff hp

/-- **A leaf with a formula it has not opened has a move**, the formula's opening: the instance
of `⊥` (`FormulaMoves.acceptedMoves_ne_nil_of_mem_falsum`), the opening of a formula whose
opening progresses (`FormulaMoves.acceptedMoves_ne_nil_of_not_openedIn`), or of another
existential, or a move of a false formula of the leaf
(`acceptedMoves_ne_nil_of_not_openedIn_msg_normal`).  Every formula of the leaf
counts, a seeded lemma too, whatever condition of the check the leaf fails first. -/
theorem acceptedMoves_ne_nil_of_not_openedIn_any {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (hnf : Ctx.Normal registry.theory l.ctx) (hdec : DecidedIn registry.theory false l.ctx)
    (hb : ∀ ctx, Reached registry D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀)
    (hl : SearchReachable registry D ctx₀ l)
    (hmem : Constraint.formula φ ∈ readCtx l.ctx)
    (hop : openedIn registry.theory (readCtx l.ctx)
      ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ = false) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  by_cases hff : φ = .ff
  · subst hff
    rcases formula_mem_of_mem_readCtx hmem with h | ⟨_, _, h⟩
    · exact FormulaMoves.acceptedMoves_ne_nil_of_mem_falsum h
    · cases h
  · cases hp : opensWithProgress φ
    · exact acceptedMoves_ne_nil_of_not_openedIn_msg_normal hnf hdec hb hsn hl hmem hop hff hp
    · exact FormulaMoves.acceptedMoves_ne_nil_of_not_openedIn hl.bounds hnf hmem hop hp

end Tamalean.Core.Refutation.Search
