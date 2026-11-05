module

public import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Search.AttackerMoves
public import Tamalean.Core.Search.Invariant.BindersOccur
public import Tamalean.Core.Search.Invariant.InstanceSim
public import Tamalean.Core.Search.ReachedSound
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
  a formula whose instance a substitution or a rewriting changed, as the search's eager
  substitution of definitions does (`CriteriaData.eagerSubstitution`), is opened again.
* **The binders occur in their bodies** (`Invariant.bindersOccur`), on a seed and a source table
  whose binders occur.  A binder of the formula is then below the supply, so the checker's
  substitution is capture-free (`captureFree_of_lt`).  The bound variable occurs in the body, so
  the instance mentions the supply's next name, which the leaf lacks
  (`mem_termMetas_subst_of_free`, `mem_timeMetas_subst_of_free`), and the opening progresses.

So a formula the leaf has not opened, whose opening may not progress, has its opening among the
search's moves (`acceptedMoves_ne_nil_of_unopened_msg`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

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
move**: its opening, an existential of a message or of a time point over another body.

* The search proposes the opening (`formulaMove?`), among the chases: it reads the formula as the
  check does (`openedIn`), whatever the path's bookkeeping says, so that a formula whose
  instance a substitution or a rewriting changed is opened again.
* The checker accepts it: the formula's binders occur in their bodies (`Invariant.bindersOccur`),
  so they are below the supply, and the substitution is capture-free (`captureFree_of_lt`).
* Its case progresses: the bound variable occurs in the body, so the instance mentions the
  supply's next name, which the leaf lacks.

The scope gives the condition that the binders occur in the contexts the checker reaches. -/
theorem acceptedMoves_ne_nil_of_not_openedIn_msg {registry : GRuleRegistry Sig}
    (hcn : registry.theory.NormArgwiseOnConstructors)
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (hsh : Passes ShapeTest.scope l.ctx)
    (hb : ∀ ctx, Reached registry D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀) (hT : OpenEqSyntactic registry.theory)
    (hl : SearchReachable registry D ctx₀ l)
    (hmem : Constraint.formula φ ∈ readCtx l.ctx)
    (hop : openedIn (readCtx l.ctx) ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ =
      false)
    (hff : φ ≠ .ff) (hp : opensWithProgress φ = false) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  have hbounds : l.next.Bounds l.ctx := hl.bounds
  have hin : Constraint.formula φ ∈ l.ctx := by
    rcases formula_mem_of_mem_readCtx hmem with h | ⟨s, t, rfl⟩
    · exact h
    · simp [openedIn] at hop
  have hφb : φ.bindersOccur = true := hb _ (hl.reached hsn hT) _ hin
  -- the search reads the formula as the check does: not opened, whatever the bookkeeping says
  have hsolved' : ∀ c : Bool, (c && openedIn (readCtx (readCtx l.ctx))
      ((readCtx (readCtx l.ctx)).flatMap Constraint.timeMetas).eraseDups φ) = false := by
    rw [AttackerMoves.readCtx_idem]; intro c; rw [hop]; simp
  -- the opening, the chase it is, and that the search accepts it
  suffices ∃ r, formulaMove? (readCtx l.ctx) l.memo φ = some (some r) ∧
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
        (fun _ _ => nofun) (fun _ _ => nofun) hc fun c hc' => ?_
      rw [List.mem_singleton.mp hc']
      refine FormulaMoves.progresses_case List.mem_cons_self rfl fun hm => ?_
      -- the instance has no destructor, so the checker writes it as it is
      have hφp : body.passes .noDestructor = true := by
        have h := hsh _ hin
        simp only [ShapeTest.scope, Constraint.passes_inf, Bool.and_eq_true] at h
        exact h.1
      have hinst : (body.subst (openMsgSubst x ⟨l.next.term⟩) id).passes .noDestructor = true :=
        NNFFormula.passes_subst body id
          (fun m => by simp only [openMsgSubst]; split <;> rfl) hφp
      rw [Constraint.toNormal_formula_of_noDestructor hcn hinst] at hm
      have hk : (⟨l.next.term⟩ : TermMetaId) ∈
          (body.subst (openMsgSubst x ⟨l.next.term⟩) id).termMetas :=
        mem_termMetas_subst_of_free body hbody.1 (by simp [openMsgSubst])
      exact Nat.lt_irrefl _ (hbounds.term_lt_expand hm hk)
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
          (fun _ _ => nofun) (fun _ _ => nofun) hc fun c hc' => ?_
        rw [List.mem_singleton.mp hc']
        refine FormulaMoves.progresses_case (List.mem_singleton_self _) rfl
          (FormulaMoves.not_mem_readCtx_of_slot hbounds ?_)
        have := mem_timeMetas_subst_of_free body (σ := fun y => .metaVar y)
          (ρ := fun j => if j = bound then ⟨l.next.slot⟩ else j) hbody.1
        rw [Constraint.timeMetas_toNormal]
        simpa [Constraint.timeMetas] using this


/-- **A formula not opened, whose opening may not progress, has a move**: the check reports it at
a formula of the leaf that the leaf has not opened (`FormulaMoves.formulaFailure_unopened`),
whose opening is a move (`acceptedMoves_ne_nil_of_not_openedIn_msg`). -/
theorem acceptedMoves_ne_nil_of_unopened_msg {registry : GRuleRegistry Sig}
    (hcn : registry.theory.NormArgwiseOnConstructors) {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (hsh : Passes ShapeTest.scope l.ctx)
    (hb : ∀ ctx, Reached registry D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀) (hT : OpenEqSyntactic registry.theory)
    (hl : SearchReachable registry D ctx₀ l)
    (hf : leafFailure registry D lemmas l = .ok (some (.goal (.formula (.unopened φ)))))
    (hff : φ ≠ .ff) (hp : opensWithProgress φ = false) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨hmem, hop⟩ :=
    FormulaMoves.formulaFailure_unopened (leafFailure_eq_formula hf)
  exact acceptedMoves_ne_nil_of_not_openedIn_msg hcn hsh hb hsn hT hl hmem hop hff hp

/-- **A leaf with a formula it has not opened has a move**, the formula's opening: the instance
of `⊥` (`FormulaMoves.acceptedMoves_ne_nil_of_mem_falsum`), the opening of a formula whose
opening progresses (`FormulaMoves.acceptedMoves_ne_nil_of_not_openedIn`), or the opening of
another existential (`acceptedMoves_ne_nil_of_not_openedIn_msg`).  Every formula of the leaf
counts, a seeded lemma too, whatever condition of the check the leaf fails first. -/
theorem acceptedMoves_ne_nil_of_not_openedIn_any {registry : GRuleRegistry Sig}
    (hcn : registry.theory.NormArgwiseOnConstructors)
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {φ : NNFFormula Sig}
    (hsh : Passes ShapeTest.scope l.ctx) (hnf : Ctx.Normal registry.theory l.ctx)
    (hb : ∀ ctx, Reached registry D ctx₀ ctx → BindersIn ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀) (hT : OpenEqSyntactic registry.theory)
    (hl : SearchReachable registry D ctx₀ l)
    (hmem : Constraint.formula φ ∈ readCtx l.ctx)
    (hop : openedIn (readCtx l.ctx) ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ =
      false) :
    acceptedMoves registry D l.ctx l.memo l.next ≠ [] := by
  by_cases hff : φ = .ff
  · subst hff
    rcases formula_mem_of_mem_readCtx hmem with h | ⟨_, _, h⟩
    · exact FormulaMoves.acceptedMoves_ne_nil_of_mem_falsum h
    · cases h
  · cases hp : opensWithProgress φ
    · exact acceptedMoves_ne_nil_of_not_openedIn_msg hcn hsh hb hsn hT hl hmem hop hff hp
    · exact FormulaMoves.acceptedMoves_ne_nil_of_not_openedIn hl.bounds hnf hmem hop hp

end Tamalean.Core.Refutation.Search
