module

public import Tamalean.Core.Search.CaseNames
import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Normalized.NodeNormalSound
import Tamalean.Core.Search.GuardsMatch
import Tamalean.Core.Search.Resolution
import Tamalean.Core.Search.PairProgress
import Tamalean.Core.Search.Invariant.SplitRecordsKept

/-!
# The names the steps of rules and the splits by variants bring in

The cases of the reductions that add a step of a rule, extend a chain, split by variants, or that
hold over the traces the criteria keep bring in no name below the supply that their context lacks
(`CaseFrom`): a rule's parameters are bound to parts of the context's patterns or renamed from the
supply up (`unifyTerm_inv`, `mem_metas_toSubstOffset`), and a variant's own metavariables are from
the supply up (`mem_metas_variantSubst`).  With the reductions of `CaseNames.lean`, every case of
every reduction the checker accepts (`checkReductionFromR_caseFrom`), and of a plan's reduction
where the data's graph sources bring in no such name (`checkReductionFromG_caseFrom`,
`GraphCasesFrom`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

section Checkers

variable {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-! ### Steps of rules -/

/-- **What a unification against a goal keeps**: every binding and the goal's side of every
equation have their metavariables in `S`. -/
def UnifInv (S : TermMetaId → Prop) (u : Unified Sig) : Prop :=
  BindMetasIn S u.1 ∧ ∀ e ∈ u.2, MetasIn S e.2

theorem UnifInv.empty {S : TermMetaId → Prop} : UnifInv (Sig := Sig) S ([], []) :=
  ⟨nofun, nofun⟩

theorem UnifInv.eqn {S : TermMetaId → Prop} {u : Unified Sig} (hu : UnifInv S u)
    {l q : Sig.GTermPattern} (hq : MetasIn S q) : UnifInv S (u.1, (l, q) :: u.2) :=
  ⟨hu.1, List.forall_mem_cons.mpr ⟨hq, hu.2⟩⟩

/-- **A unification against a goal keeps its bindings and equations within the goal**: it binds
a parameter of the rule to a part of the goal, or keeps an equation of a part of the rule with a
part of the goal. -/
theorem unifyTerm_inv {T : GTheory Sig} {sorted : List TermMetaId} {S : TermMetaId → Prop} :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), MetasIn S q → UnifInv S u →
      unifyTerm T sorted p q u = some u' → UnifInv S u' := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x =>
      intro q u u' hq hu h
      simp only [unifyTerm] at h
      split at h
      · split at h
        · cases h; exact hu.eqn hq
        · cases h; exact ⟨hu.1.cons hq, hu.2⟩
      · split at h
        · cases h; exact hu
        · split at h
          · cases h
          · cases h; exact hu.eqn hq
  | fresh n =>
      intro q u u' hq hu h
      cases q <;> simp only [unifyTerm] at h <;> (try split at h) <;> cases h <;>
        first | exact hu | exact hu.eqn hq
  | const c =>
      intro q u u' hq hu h
      cases q <;> simp only [unifyTerm] at h <;> (try split at h) <;> cases h <;>
        first | exact hu | exact hu.eqn hq
  | func f xs ih =>
      intro q u u' hq hu h
      cases q with
      | func g ys =>
          simp only [unifyTerm] at h
          split at h
          · have key : ∀ (xs : List Sig.GTermPattern), (∀ x ∈ xs, ∀ q u u', MetasIn S q →
                UnifInv S u → unifyTerm T sorted x q u = some u' → UnifInv S u') →
                ∀ (ys : List Sig.GTermPattern) (u u' : Unified Sig),
                (∀ y ∈ ys, MetasIn S y) →
                UnifInv S u → unifyTermList T sorted xs ys u = some u' → UnifInv S u' := by
              intro xs
              induction xs with
              | nil =>
                  intro _ ys u u' _ hu h
                  cases ys <;> simp only [unifyTermList] at h
                  · cases h; exact hu
                  · cases h
              | cons x xs ihx =>
                  intro hx ys u u' hys hu h
                  cases ys with
                  | nil => simp only [unifyTermList] at h; cases h
                  | cons y ys =>
                      simp only [unifyTermList] at h
                      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                      exact ihx (fun x' hx' => hx x' (List.mem_cons_of_mem _ hx')) ys u₁ u'
                        (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy'))
                        (hx x List.mem_cons_self y u u₁ (hys y List.mem_cons_self) hu h₁) h₂
            exact key xs ih ys u u' (fun y hy => hq.arg hy) hu h
          · cases h; exact hu.eqn hq
      | _ => simp only [unifyTerm] at h; cases h; exact hu.eqn hq

theorem unifyTermList_inv {T : GTheory Sig} {sorted : List TermMetaId} {S : TermMetaId → Prop} :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig), (∀ y ∈ ys, MetasIn S y) →
      UnifInv S u → unifyTermList T sorted xs ys u = some u' → UnifInv S u'
  | [], [], u, u', _, hu, h => by simp only [unifyTermList] at h; cases h; exact hu
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by
      simp only [unifyTermList] at h; cases h
  | x :: xs, y :: ys, u, u', hys, hu, h => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact unifyTermList_inv xs ys u₁ u' (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy'))
        (unifyTerm_inv x y u u₁ (hys y List.mem_cons_self) hu h₁) h₂

theorem unifyFact_inv {T : GTheory Sig} {sorted : List TermMetaId} {S : TermMetaId → Prop}
    {fp F : GFactPattern Sig} {u : Unified Sig} (hF : ∀ m ∈ F.metas, S m)
    (h : unifyFact T sorted fp F = some u) : UnifInv S u := by
  cases fp <;> cases F <;> simp only [unifyFact] at h <;> (try split at h) <;>
    (try cases h) <;>
    first
    | exact unifyTerm_inv _ _ _ _ hF UnifInv.empty h
    | exact unifyTermList_inv _ _ _ _ (fun y hy m hm => hF m (by
        simp only [GFactPattern.metas_ProtoFact, List.mem_flatMap]; exact ⟨y, hy, hm⟩))
        UnifInv.empty h

theorem unifyAction_inv {T : GTheory Sig} {sorted : List TermMetaId} {S : TermMetaId → Prop}
    {ap A : GActionPattern Sig} {u : Unified Sig} (hA : ∀ m ∈ A.metas, S m)
    (h : unifyAction T sorted ap A = some u) : UnifInv S u := by
  cases ap <;> cases A <;> simp only [unifyAction] at h <;> (try split at h) <;>
    (try cases h) <;>
    first
    | exact unifyTerm_inv _ _ _ _ hA UnifInv.empty h
    | exact unifyTermList_inv _ _ _ _ (fun y hy m hm => hA m (by
        simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]; exact ⟨y, hy, hm⟩))
        UnifInv.empty h

/-- **A pattern of a rule at bindings within `S`, renamed above `off`, names only metavariables
of `S` and from `off` up.** -/
theorem mem_metas_toSubstOffset {S : TermMetaId → Prop} {σ : Bindings Sig}
    (hσ : BindMetasIn S σ)
    (off : Nat) (x : TermMetaId) {m : TermMetaId} (hm : m ∈ (σ.toSubstOffset off x).metas) :
    S m ∨ off ≤ m.val := by
  unfold Bindings.toSubstOffset at hm
  cases hl : σ.lookup x with
  | none =>
      rw [hl, Option.getD_none] at hm
      simp only [GTermPattern.metas, List.mem_singleton] at hm
      subst hm
      exact .inr (Nat.le_add_left _ _)
  | some v =>
      rw [hl, Option.getD_some] at hm
      exact .inl (hσ.lookup hl m hm)

/-- The node of an instance names only metavariables of the instance's patterns. -/
theorem mem_metas_ofSubst {lr : GLawfulProtocolRule Sig} {θ : TermMetaId → Sig.GTermPattern}
    {m : TermMetaId} (h : m ∈ (Node.ofSubst lr θ).metas) : ∃ x, m ∈ (θ x).metas := by
  simp only [Node.metas, List.mem_flatMap] at h
  obtain ⟨x, hx, hm⟩ := h
  rw [Node.ofSubst_σ (lr := lr) (θ := θ) hx] at hm
  exact ⟨x, hm⟩

/-- **Below the supply, a constraint whose metavariables are in the context's free ones or from
the supply up brings in no name the context lacks.** -/
theorem freeBelow_of_above {next : Supply} {ctx X : Ctx Sig} {off : Nat} (hoff : next.term ≤ off)
    (h : ∀ c ∈ X, ∀ m ∈ c.freeMetas, CtxFree ctx m ∨ off ≤ m.val) :
    FreeBelow next ctx X :=
  fun c hc m hm hlt => (h c hc m hm).resolve_right (by omega)

/-- **The step of a rule at a unification within the context, renamed above `off`, names only
metavariables the context has free and from `off` up** (`matchedRuleBody`, `Unified.equations`). -/
theorem unifiedRuleBody_metas {ctx : Ctx Sig} {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hu : UnifInv (CtxFree ctx) u) (off : Nat) (p : TimeMetaId) :
    ∀ c ∈ unifiedRuleBody lr u off p, ∀ m ∈ c.freeMetas,
      CtxFree ctx m ∨ off ≤ m.val := by
  intro c hc m hm
  have hθ := mem_metas_toSubstOffset hu.1 off
  simp only [unifiedRuleBody, matchedRuleBody, List.cons_append, List.mem_cons,
    List.mem_append, List.mem_map] at hc
  rcases hc with rfl | (⟨d, -, rfl⟩ | ⟨ap, -, rfl⟩) | hc
  · obtain ⟨x, hx⟩ := mem_metas_ofSubst hm
    exact hθ x hx
  · obtain ⟨x, -, hx⟩ := GTermCondition.mem_metas_subst_of _ d hm
    exact hθ x hx
  · rw [freeMetas_observed] at hm
    obtain ⟨x, -, hx⟩ := GActionPattern.mem_metas_subst_of _ ap hm
    exact hθ x hx
  · unfold Unified.equations at hc
    obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp hc
    dsimp only at hce
    split at hce
    · cases hce
    · cases hce
      rw [freeMetas_eqTerm, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨x, -, hx⟩ := GTermPattern.mem_metas_subst_of _ e.1 hm
        exact hθ x hx
      · exact .inl (hu.2 e (List.mem_reverse.mp he) m hm)

/-- **The rule of a node an exploitation adds has one parameter**, `?0`: `isend` and `fr`. -/
theorem metas_node_single {lr : GLawfulProtocolRule Sig} (hlr : Node.paramCeil lr ≤ 1)
    (t : Sig.GTermPattern) {m : TermMetaId} (h : m ∈ (⟨lr, [t]⟩ : Node Sig).metas) :
    m ∈ t.metas := by
  simp only [Node.metas, List.mem_flatMap] at h
  obtain ⟨x, hx, hm⟩ := h
  have hx0 : x.val = 0 := by have := Node.lt_paramCeil hx; omega
  simp only [Node.σ, List.getD_eq_getElem?_getD, hx0, List.getElem?_cons_zero,
    Option.getD_some] at hm
  exact hm

/-- The body of a node names only the node's metavariables. -/
theorem nodeBody_metas {n : Node Sig} {p : TimeMetaId} :
    ∀ c ∈ nodeBody n p, ∀ m ∈ c.freeMetas, m ∈ n.metas := by
  intro c hc m hm
  simp only [nodeBody, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩
  · exact hm
  · exact Node.mem_metas_of_mem_sides hd hm
  · rw [freeMetas_observed] at hm; exact Node.mem_metas_of_mem_actions hA hm

/-- **What the exploitation of a node's premises adds names only metavariables of the node.** -/
theorem exploitPremises_metas [RegistryEvidence registry] {n : Node Sig} {s : TimeMetaId}
    {base : Nat} :
    ∀ c ∈ exploitPremises registry n s base, ∀ m ∈ c.freeMetas, m ∈ n.metas := by
  intro c hc m hm
  obtain ⟨⟨P, l⟩, hP, hc⟩ := List.mem_flatMap.mp hc
  have hPn : ∀ m ∈ P.metas, m ∈ n.metas := fun m hm =>
    Node.mem_metas_of_mem_premises (List.fst_mem_of_mem_zipIdx hP) hm
  unfold exploitAt at hc
  cases P with
  | KU t =>
      simp only at hc
      split at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [freeMetas_observed] at hm; exact hPn m hm
        · simp at hm
      · cases hc
  | In t =>
      simp only at hc
      split at hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact hPn m (metas_node_single (Nat.le_of_eq rfl) t (nodeBody_metas c hc m hm))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · simp at hm
          · rw [freeMetas_observed] at hm; exact hPn m hm
          · simp at hm
      · cases hc
  | Fr t =>
      simp only at hc
      split at hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact hPn m (metas_node_single (Nat.le_of_eq rfl) t (nodeBody_metas c hc m hm))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; simp at hm
      · cases hc
  | _ => simp at hc

/-- **A body with its node's premises exploited names only what the body names**: the
exploitation reads the node's premises. -/
theorem withExploit_metas [RegistryEvidence registry] {body : Ctx Sig} {base : Nat}
    {P : TermMetaId → Prop} (h : ∀ c ∈ body, ∀ m ∈ c.freeMetas, P m) :
    ∀ c ∈ withExploit registry body base, ∀ m ∈ c.freeMetas, P m := by
  unfold withExploit
  split
  · rename_i s n rest
    intro c hc m hm
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc m hm
    · exact h _ List.mem_cons_self m (exploitPremises_metas c hc m hm)
  · exact h

theorem _root_.Tamalean.Core.GFactPattern.mem_metas_normNode' (T : GTheory Sig)
    {F : GFactPattern Sig} {m : TermMetaId} (h : m ∈ (F.normNode T).metas) : m ∈ F.metas := by
  cases F with
  | In t | Out t | Fr t | KD t | KU t => exact mem_metas_normNodeTerm T h
  | ProtoFact a args =>
      simp only [GFactPattern.normNode, GFactPattern.metas_ProtoFact, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨_, ⟨t, ht, rfl⟩, hm⟩ := h
      exact ⟨t, ht, mem_metas_normNodeTerm T hm⟩

theorem Node.mem_metas_of_conclusion? {n : Node Sig} {k : Nat} {F : GFactPattern Sig}
    (hF : n.conclusion? k = some F) {m : TermMetaId} (hm : m ∈ F.metas) : m ∈ n.metas := by
  obtain ⟨F₀, hF₀, rfl⟩ := Option.map_eq_some_iff.mp hF
  obtain ⟨x, hx, hmx⟩ := GFactPattern.mem_metas_subst_of _ F₀ hm
  exact Node.mem_metas_of_param
    (Node.mem_params_of_conclusion (List.mem_of_getElem? hF₀) x hx) hmx

/-- The equations of the arguments of two actions. -/
theorem actionArgEquations_metas {a A : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations a A = some eqs)
    {P : TermMetaId → Prop} (ha : ∀ m ∈ a.metas, P m) (hA : ∀ m ∈ A.metas, P m) :
    ∀ e ∈ eqs, ∀ m ∈ e.1.metas ++ e.2.metas, P m := by
  intro e he m hm
  rcases List.mem_append.mp hm with hm | hm
  all_goals
    cases a <;> cases A <;> simp only [actionArgEquations] at h <;> (try split at h) <;>
      cases h <;> (try simp only [List.mem_singleton] at he) <;> (try subst he)
  all_goals first
    | exact ha m hm
    | exact hA m hm
    | exact ha m (by
        simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
        exact ⟨e.1, (List.of_mem_zip he).1, hm⟩)
    | exact hA m (by
        simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
        exact ⟨e.2, (List.of_mem_zip he).2, hm⟩)

theorem equations_metas {S : TermMetaId → Prop} {u : Unified Sig} (hu : UnifInv S u)
    (off : Nat) : ∀ c ∈ u.equations off, ∀ m ∈ c.freeMetas, S m ∨ off ≤ m.val := by
  intro c hc m hm
  unfold Unified.equations at hc
  obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp hc
  dsimp only at hce
  split at hce
  · cases hce
  · cases hce
    rw [freeMetas_eqTerm, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨x, -, hx⟩ := GTermPattern.mem_metas_subst_of _ e.1 hm
      exact mem_metas_toSubstOffset hu.1 off x hx
    · exact .inl (hu.2 e (List.mem_reverse.mp he) m hm)

theorem solveAction_from [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    CasesFrom next ctx cases := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hA
    have hAM := actMetasIn_of_observed_expand (List.contains_iff_mem.mp hA)
    split at h
    · rename_i n hn
      cases h
      have hnM := metasIn_of_mem_nodesAt (List.mem_of_mem_head? hn)
      intro c hc
      unfold nodeActionBranches at hc
      obtain ⟨a, ha, hc⟩ := List.mem_filterMap.mp hc
      split at hc
      · cases hc
      · obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hc
        have haM : ∀ m ∈ a.metas, CtxFree ctx m := by
          obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
          intro m hm
          exact hnM m (Node.mem_metas_of_mem_actions ha₀ (GActionPattern.mem_metas_normNode _ hm))
        refine CaseFrom.case _ (FreeBelow.of_forall fun c hc => ?_)
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        intro m hm
        rw [freeMetas_eqTerm] at hm
        exact actionArgEquations_metas heqs haM hAM e (List.mem_filter.mp he).1 m hm
    · cases h
      intro c hc
      unfold actionOriginBranches at hc
      obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨ap, -, hc⟩ := List.mem_filterMap.mp hc
      split at hc
      · cases hc
      · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
        exact CaseFrom.case _ (freeBelow_of_above (Nat.le_max_right _ _)
          (withExploit_metas (unifiedRuleBody_metas (unifyAction_inv hAM hu) _ _)))
  · cases h

theorem solvePremise_from [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    CasesFrom next ctx cases := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    have hnM := metasIn_of_mem_nodesAt (List.mem_of_mem_head? hn)
    split at h
    · rename_i P hP
      have hPM : ∀ m ∈ P.metas, CtxFree ctx m := by
        obtain ⟨P₀, hP₀, rfl⟩ := Option.map_eq_some_iff.mp hP
        intro m hm
        exact hnM m (Node.mem_metas_of_premise? hP₀ (GFactPattern.mem_metas_normNode' _ hm))
      split at h
      · cases h
        unfold kdPremiseBranch
        refine CasesFrom.single (freeBelow_of_above (Nat.le_refl next.term) ?_)
        intro c hc m hm
        simp only [stepRecord, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · obtain ⟨x, hx⟩ := mem_metas_ofSubst hm
          simp only [GTermPattern.metas, List.mem_singleton] at hx
          subst hx; exact .inr (Nat.le_refl _)
        · simp at hm
      · cases h
        intro c hc
        unfold solvePremiseBranches at hc
        obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨⟨fp, k⟩, -, hc⟩ := List.mem_filterMap.mp hc
        dsimp only at hc
        split at hc
        · cases hc
        · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
          refine CaseFrom.case _ (freeBelow_of_above
            (off := max (metaCeil P.metas) next.term) (Nat.le_max_right _ _) ?_)
          intro c hc m hm
          rcases List.mem_cons.mp hc with rfl | hc
          · simp at hm
          · exact withExploit_metas (unifiedRuleBody_metas (unifyFact_inv hPM hu) _ _) c hc m hm
    · cases h
  · cases h

/-- The parts the equation of two patterns comes to are parts of the two. -/
theorem unifyPartsN_metas {argwise : Sig.FunSym → Bool} :
    ∀ (n : Nat) (l r : Sig.GTermPattern), ∀ e ∈ unifyPartsN argwise n l r,
      (∀ m ∈ e.1.metas, m ∈ l.metas) ∧ ∀ m ∈ e.2.metas, m ∈ r.metas
  | 0, l, r, e, he => by
      simp only [unifyPartsN] at he
      split at he
      · cases he
      · rw [List.mem_singleton.mp he]; exact ⟨fun _ h => h, fun _ h => h⟩
  | n + 1, l, r, e, he => by
      simp only [unifyPartsN] at he
      split at he
      · cases he
      · split at he
        · rename_i f as g bs
          split at he
          · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
            obtain ⟨h1, h2⟩ := unifyPartsN_metas n p.1 p.2 e he
            refine ⟨fun m hm => ?_, fun m hm => ?_⟩
            · simp only [GTermPattern.metas_func, List.mem_flatMap]
              exact ⟨p.1, (List.of_mem_zip hp).1, h1 m hm⟩
            · simp only [GTermPattern.metas_func, List.mem_flatMap]
              exact ⟨p.2, (List.of_mem_zip hp).2, h2 m hm⟩
          · rw [List.mem_singleton.mp he]; exact ⟨fun _ h => h, fun _ h => h⟩
        · rw [List.mem_singleton.mp he]; exact ⟨fun _ h => h, fun _ h => h⟩

theorem chainStepAtBranches_from [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {a u : Sig.GTermPattern} (ha : MetasIn (CtxFree ctx) a)
    (hu : MetasIn (CtxFree ctx) u) :
    CasesFrom next ctx (chainStepAtBranches registry next ctx s k t l a u) := by
  have haR := metasIn_resolveN_ctxDefs (T := registry.theory) ha
    ((ctxDefs registry.theory ctx).length + 1)
  have huR := metasIn_resolveN_ctxDefs (T := registry.theory) hu
    ((ctxDefs registry.theory ctx).length + 1)
  unfold chainStepAtBranches
  dsimp only
  refine CasesFrom.append ?_ ?_
  · split
    · rename_i eqs heqs
      unfold unifyParts at heqs
      split at heqs
      · cases heqs
      · cases heqs
        refine CasesFrom.single (FreeBelow.cons (by simp) (FreeBelow.of_forall fun c hc => ?_))
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨h1, h2⟩ := unifyPartsN_metas _ _ _ e he
        intro m hm
        rw [freeMetas_eqTerm, List.mem_append] at hm
        exact hm.elim (fun hm => haR m (h1 m hm)) (fun hm => huR m (h2 m hm))
    · exact CasesFrom.nil
  · intro c hc
    obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
    split at hc
    · obtain ⟨⟨P, kd⟩, -, hc⟩ := List.mem_filterMap.mp hc
      dsimp only at hc
      split at hc
      · split at hc
        · cases hc
        · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc
          have hU := unifyTerm_inv _ _ _ _ haR UnifInv.empty hfound
          refine CaseFrom.case _ (freeBelow_of_above (Nat.le_refl next.term) ?_)
          intro c hc m hm
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at hc
          rcases hc with rfl | (hc | hc) | rfl
          · simp at hm
          · refine withExploit_metas (P := fun m => CtxFree ctx m ∨ next.term ≤ m.val)
              (fun c hc m hm => ?_) c hc m hm
            simp only [stepRecord, List.mem_singleton] at hc
            subst hc
            obtain ⟨x, hx⟩ := mem_metas_ofSubst hm
            exact mem_metas_toSubstOffset hU.1 _ x hx
          · exact equations_metas hU _ c hc m hm
          · simp at hm
      · cases hc
    · cases hc

theorem chainStep_from [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat} (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    CasesFrom next ctx cases := by
  unfold checkChainStepAtReduction at h
  split at h
  · split at h
    · rename_i a u ha hu
      cases h
      have haM : MetasIn (CtxFree ctx) a := by
        obtain ⟨n, hn, ha⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨F, hF, hFa⟩ := Option.map_eq_some_iff.mp ha
        intro m hm
        refine metasIn_of_mem_nodesAt (List.mem_of_mem_head? hn) m
          (Node.mem_metas_of_conclusion? hF (GFactPattern.mem_metas_normNode' registry.theory ?_))
        rw [hFa]; exact hm
      have huM : MetasIn (CtxFree ctx) u := by
        obtain ⟨n, hn, hu⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨F, hF, hFu⟩ := Option.map_eq_some_iff.mp hu
        intro m hm
        refine metasIn_of_mem_nodesAt (List.mem_of_mem_head? hn) m
          (Node.mem_metas_of_premise? hF (GFactPattern.mem_metas_normNode' registry.theory ?_))
        rw [hFu]; exact hm
      exact chainStepAtBranches_from haM huM
    · cases h
  · cases h

/-! ### Splits by variants -/

theorem mem_metas_variantSubst {T : GTheory Sig} {k : Nat} {cargs args : List Sig.GTermPattern}
    {S : TermMetaId → Prop} (hargs : ∀ a ∈ args, MetasIn S a) (x : TermMetaId)
    {m : TermMetaId}
    (hm : m ∈ (variantSubst T k cargs args x).metas) : S m ∨ k ≤ m.val := by
  unfold variantSubst at hm
  split at hm
  · rename_i pa hpa
    exact .inl (hargs pa.2 (List.of_mem_zip (List.mem_of_find?_eq_some hpa)).2 m hm)
  · simp only [GTermPattern.metas, List.mem_singleton] at hm
    subst hm; exact .inr (Nat.le_add_right _ _)

/-- **What every case of a variant adds before its last constraint names only metavariables of
the arguments and from `k` up.** -/
theorem variantParts_metas {T : GTheory Sig} {k : Nat} {args : List Sig.GTermPattern}
    {c : Variant Sig.toGTermSignature} {S : TermMetaId → Prop}
    (hargs : ∀ a ∈ args, MetasIn S a) :
    ∀ d ∈ ((args.zip (c.args.map (·.subst (variantSubst T k c.args args)))).filter
          fun ap => !decide (ap.1 = ap.2)).map (fun ap => Constraint.eqTerm ap.1 ap.2)
        ++ c.eqs.map (fun e => Constraint.eqTerm (e.1.subst (variantSubst T k c.args args))
            (e.2.subst (variantSubst T k c.args args)))
        ++ c.normal.map (fun p => Constraint.irreducible (p.subst (variantSubst T k c.args args))),
      ∀ m ∈ d.freeMetas, S m ∨ k ≤ m.val := by
  have hθ := mem_metas_variantSubst (T := T) (k := k) (cargs := c.args) hargs
  intro d hd m hm
  simp only [List.mem_append, List.mem_map] at hd
  rcases hd with (⟨ap, hap, rfl⟩ | ⟨e, -, rfl⟩) | ⟨p, -, rfl⟩
  · rw [freeMetas_eqTerm, List.mem_append] at hm
    have hz := List.of_mem_zip (List.mem_filter.mp hap).1
    rcases hm with hm | hm
    · exact .inl (hargs ap.1 hz.1 m hm)
    · obtain ⟨q, -, hq⟩ := List.mem_map.mp hz.2
      rw [← hq] at hm
      obtain ⟨x, -, hx⟩ := GTermPattern.mem_metas_subst_of _ q hm
      exact hθ x hx
  · rw [freeMetas_eqTerm, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨x, -, hx⟩ := GTermPattern.mem_metas_subst_of _ e.1 hm
      exact hθ x hx
    · obtain ⟨x, -, hx⟩ := GTermPattern.mem_metas_subst_of _ e.2 hm
      exact hθ x hx
  · rw [freeMetas_irreducible] at hm
    obtain ⟨x, -, hx⟩ := GTermPattern.mem_metas_subst_of _ p hm
    exact hθ x hx

theorem variants_from {l r : Sig.GTermPattern} (hl : MetasIn (CtxFree ctx) l)
    (hr : MetasIn (CtxFree ctx) r) (h : checkVariantsReduction registry next ctx l r = some cases) :
    CasesFrom next ctx cases := by
  unfold checkVariantsReduction at h
  split at h
  · dsimp only at h
    split at h
    · rename_i f args hres
      have hR := metasIn_resolveN_ctxDefs (T := registry.theory) hl
        ((ctxDefs registry.theory ctx).length + 1)
      rw [hres] at hR
      have hargs : ∀ a ∈ args, MetasIn (CtxFree ctx) a := fun a ha => hR.arg ha
      split at h
      · cases h
        intro d hd
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hd
        unfold variantBranch
        refine CaseFrom.case _ (freeBelow_of_above
          (off := max next.term (metaCeil (args.flatMap (·.metas) ++ r.metas)))
          (Nat.le_max_left _ _) ?_)
        intro c hc m hm
        rcases List.mem_append.mp hc with hc | hc
        · exact variantParts_metas hargs c hc m hm
        · split at hc
          · cases hc
          · rw [List.mem_singleton.mp hc, freeMetas_eqTerm, List.mem_append] at hm
            rcases hm with hm | hm
            · obtain ⟨x, -, hx⟩ := GTermPattern.mem_metas_subst_of _ _ hm
              exact mem_metas_variantSubst hargs x hx
            · exact .inl (hr m hm)
      · cases h
    · cases h
  · cases h

theorem CtxFree.of_filter {ctx : Ctx Sig} {keep : Constraint Sig → Bool} {m : TermMetaId}
    (h : CtxFree (ctx.filter keep) m) : CtxFree ctx m := by
  obtain ⟨c, hc, hm⟩ := h
  exact ⟨c, (List.mem_filter.mp hc).1, hm⟩

theorem defVariants_from {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkDefVariantsReduction registry next ctx x t = some cases) :
    CasesFrom next ctx cases := by
  unfold checkDefVariantsReduction at h
  dsimp only at h
  split at h
  · rename_i he
    obtain ⟨e, he, hte⟩ := List.any_eq_true.mp he
    have htx : MetasIn (CtxFree ctx) t ∧
        MetasIn (CtxFree ctx) (GTermPattern.metaVar x : Sig.GTermPattern) := by
      unfold isEquationOf at hte
      rcases Bool.or_eq_true_iff.mp hte with hte | hte
      · rw [beq_iff_eq.mp hte] at he; exact metasIn_of_eq_mem he
      · rw [beq_iff_eq.mp hte] at he; exact (metasIn_of_eq_mem he).symm
    split at h
    · rename_i f args hres
      have hdefs : ∀ d ∈ ctxDefs registry.theory
          (ctx.filter fun c => !isEquationOf t (.metaVar x) c),
          MetasIn (CtxFree ctx) d.2 := fun d hd m hm =>
        CtxFree.of_filter (metasIn_ctxDefs _ _ d hd m hm)
      have hR := MetasIn.resolveN hdefs ((ctxDefs registry.theory
        (ctx.filter fun c => !isEquationOf t (.metaVar x) c)).length + 1) htx.1
      rw [hres] at hR
      have hargs : ∀ a ∈ args, MetasIn (CtxFree ctx) a := fun a ha => hR.arg ha
      split at h
      · cases h
        intro d hd
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hd
        unfold defVariantBranch defVariantAdded
        refine CaseFrom.caseFilter _ _ (freeBelow_of_above
          (off := max next.term (metaCeil (args.flatMap (·.metas) ++
            (GTermPattern.metaVar x : Sig.GTermPattern).metas)))
          (Nat.le_max_left _ _) ?_)
        intro c hc m hm
        rcases List.mem_append.mp hc with hc | hc
        · exact variantParts_metas hargs c hc m hm
        · rw [List.mem_singleton.mp hc, freeMetas_eqTerm, List.mem_append] at hm
          rcases hm with hm | hm
          · obtain ⟨y, -, hy⟩ := GTermPattern.mem_metas_subst_of _ _ hm
            exact mem_metas_variantSubst hargs y hy
          · exact .inl (htx.2 m hm)
      · cases h
    · cases h
  · cases h

theorem sortVariants_from {c : GTermCondition Sig.toGTermSignature}
    (h : checkSortVariantsReduction registry next ctx c = some cases) :
    CasesFrom next ctx cases := by
  unfold checkSortVariantsReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    have hcM : MetasIn (CtxFree ctx) (condPattern c) := fun m hm =>
      ⟨_, List.contains_iff_mem.mp hc, by cases c <;> exact hm⟩
    split at h
    · rename_i f args hres
      have hR := metasIn_resolveN_ctxDefs (T := registry.theory) hcM
        ((ctxDefs registry.theory ctx).length + 1)
      rw [hres] at hR
      have hargs : ∀ a ∈ args, MetasIn (CtxFree ctx) a := fun a ha => hR.arg ha
      split at h
      · cases h
        intro d hd
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hd
        unfold sortVariantBranch sortVariantAdded
        refine CaseFrom.caseFilter _ _ (freeBelow_of_above
          (off := max next.term (metaCeil (args.flatMap (·.metas) ++ (condPattern c).metas)))
          (Nat.le_max_left _ _) ?_)
        intro d hd m hm
        rcases List.mem_append.mp hd with hd | hd
        · exact variantParts_metas hargs d hd m hm
        · rw [List.mem_singleton.mp hd, freeMetas_termCondition] at hm
          have hm' : m ∈ (v.result.subst (variantSubst registry.theory
              (max next.term (metaCeil (args.flatMap (·.metas) ++ (condPattern c).metas)))
              v.args args)).metas := by
            cases c <;> exact hm
          obtain ⟨y, -, hy⟩ := GTermPattern.mem_metas_subst_of _ _ hm'
          exact mem_metas_variantSubst hargs y hy
      · cases h
    · cases h
  · cases h

/-! ### The reductions over the traces the criteria keep -/

/-- A metavariable of a pattern that no definition defines stays in the pattern after the
definitions. -/
theorem mem_metas_resolveN_of_undefined {defs : List (TermMetaId × Sig.GTermPattern)} :
    ∀ (k : Nat) (p : Sig.GTermPattern) {m : TermMetaId}, m ∈ p.metas →
      (∀ d ∈ defs, d.1 ≠ m) →
      m ∈ (resolveN defs k p).metas
  | 0, _, _, h, _ => h
  | k + 1, p, m, h, hd => by
      simp only [resolveN]
      split
      · exact h
      · refine mem_metas_resolveN_of_undefined k _ (mem_metas_subst_of_mem _ p h ?_) hd
        unfold defsSubst
        split
        · rename_i d hfind
          have hb := List.find?_some hfind
          exact absurd (beq_iff_eq.mp hb) (hd d (List.mem_of_find?_eq_some hfind))
        · simp [GTermPattern.metas]

/-- **A term a reading after the definitions takes to a term the context has free has its
metavariables free in the context**: a metavariable the definitions define is a side of an
equation of the context, and one they do not define stays in the reading. -/
theorem metasIn_of_resolveN_eq {T : GTheory Sig} {X : Ctx Sig} {t a : Sig.GTermPattern}
    (ha : MetasIn (CtxFree X) a)
    (h : resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) a =
      resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) :
    MetasIn (CtxFree X) t := by
  intro m hm
  by_cases hd : ∃ d ∈ ctxDefs T X, d.1 = m
  · obtain ⟨⟨y, v⟩, hd, rfl⟩ := hd
    rcases mem_ctxEqPairs_of_mem_ctxDefs hd with hp | hp
    · exact freeMetas_of_mem_ctxEqPairs hp (.inl (by simp [GTermPattern.metas]))
    · exact freeMetas_of_mem_ctxEqPairs hp (.inr (by simp [GTermPattern.metas]))
  · have hm' := mem_metas_resolveN_of_undefined ((ctxDefs T X).length + 1) t hm
      fun d hd' he => hd ⟨d, hd', he⟩
    rw [← h] at hm'
    exact metasIn_resolveN_ctxDefs ha _ m hm'

/-- A `KU` the context's expansion logs, or a term the definitions take to such a `KU`'s, has its
metavariables free in the context. -/
theorem metasIn_of_logsKUAfter {T : GTheory Sig} {ctx : Ctx Sig} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T ctx.expand) ((ctxDefs T ctx.expand).length + 1))
      ctx.expand (resolveN (ctxDefs T ctx.expand) ((ctxDefs T ctx.expand).length + 1) t) j =
      true) :
    MetasIn (CtxFree ctx) t := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  split at hct
  · rename_i a s
    obtain ⟨-, hres⟩ := Bool.and_eq_true_iff.mp hct
    have ha : MetasIn (CtxFree ctx.expand) a := fun m hm =>
      ⟨_, hc, by
        rw [show Constraint.formula (.atom true (.action (.KU a) s)) =
          Constraint.observed (.KU a) s from rfl, freeMetas_observed]
        exact hm⟩
    exact fun m hm => CtxFree.of_expand (metasIn_of_resolveN_eq ha (of_decide_eq_true hres) m hm)
  · cases hct

theorem metasIn_of_logged {ctx : Ctx Sig} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : ctx.expand.contains (Constraint.observed (.KU t) j) = true) :
    MetasIn (CtxFree ctx) t :=
  actMetasIn_of_observed_expand (List.contains_iff_mem.mp h)

theorem kuImplicitAdded_metas {c : Nat} {j : TimeMetaId} {S : TermMetaId → Prop} :
    ∀ (k : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, MetasIn S a) →
      ∀ d ∈ kuImplicitAdded c j k as, ∀ m ∈ d.freeMetas, S m
  | _, [], _, d, hd => by simp [kuImplicitAdded] at hd
  | k, a :: as, has, d, hd => by
      simp only [kuImplicitAdded, List.mem_cons] at hd
      rcases hd with rfl | rfl | hd
      · intro m hm; rw [freeMetas_observed] at hm; exact has a List.mem_cons_self m hm
      · intro m hm; simp at hm
      · exact kuImplicitAdded_metas (k + 1) as (fun a' ha' => has a' (List.mem_cons_of_mem _ ha'))
          d hd

theorem mem_metas_of_mem_unionPatternParts (u : Sig.FunSym) :
    ∀ (w : Sig.GTermPattern) {p : Sig.GTermPattern}, p ∈ unionPatternParts u w →
      ∀ m ∈ p.metas, m ∈ w.metas := by
  intro w
  induction w using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro p hp m hm
      simp only [unionPatternParts, List.mem_singleton] at hp
      subst hp; exact hm
  | func f args ih =>
      intro p hp m hm
      match args, ih with
      | [a, b], ih =>
          simp only [unionPatternParts] at hp
          split at hp
          · simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false]
            rcases List.mem_append.mp hp with hp | hp
            · exact ⟨a, .inl rfl, ih a (by simp) hp m hm⟩
            · exact ⟨b, .inr rfl, ih b (by simp) hp m hm⟩
          · rw [List.mem_singleton.mp hp] at hm; exact hm
      | [], _ | [_], _ | _ :: _ :: _ :: _, _ =>
          simp only [unionPatternParts, List.mem_singleton] at hp
          subst hp; exact hm

theorem kuImplicitR_from {t : Sig.GTermPattern} {j : TimeMetaId} (D : CriteriaData Sig)
    (h : checkReductionFromR registry D next ctx (.kuImplicit t j) = some cases)
    [RegistryEvidence registry] : CasesFrom next ctx cases := by
  have ht : ∀ {f : Sig.FunSym} {as : List Sig.GTermPattern},
      (ctx.expand.contains (Constraint.observed (.KU (.func f as)) j) ||
        logsKUAfter (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
          (resolveN (ctxDefs registry.theory ctx.expand)
            ((ctxDefs registry.theory ctx.expand).length + 1) (.func f as)) j) = true →
      MetasIn (CtxFree ctx) (.func f as) := by
    intro f as h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact metasIn_of_logged h
    · exact metasIn_of_logsKUAfter h
  have htG : (ctx.expand.contains (Constraint.observed (.KU t) j) ||
        logsKUAfter (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
          (resolveN (ctxDefs registry.theory ctx.expand)
            ((ctxDefs registry.theory ctx.expand).length + 1) t) j) = true →
      MetasIn (CtxFree ctx) t := by
    intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact metasIn_of_logged h
    · exact metasIn_of_logsKUAfter h
  simp only [checkReductionFromR] at h
  cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
  | some x =>
      rw [hi] at h
      simp only [Option.orElse_some, Option.some.injEq] at h
      subst h
      unfold checkKuImplicitReduction at hi
      split at hi
      · rename_i f as
        split at hi
        · rename_i hc
          cases hi
          have hfa := ht (Bool.and_eq_true_iff.mp hc).2
          exact CasesFrom.single (FreeBelow.of_forall (kuImplicitAdded_metas 0 as
            fun a ha => hfa.arg ha))
        · cases hi
      · cases hi
  | none =>
      rw [hi] at h
      simp only [Option.orElse_none] at h
      cases hu : checkKuUnionReduction registry D.unions next ctx t j with
      | some y =>
          rw [hu] at h
          simp only [Option.orElse_some, Option.some.injEq] at h
          subst h
          unfold checkKuUnionReduction at hu
          split at hu
          · rename_i u a b
            split at hu
            · rename_i hc
              cases hu
              have hw := ht (Bool.and_eq_true_iff.mp hc).2
              exact CasesFrom.single (FreeBelow.of_forall (kuImplicitAdded_metas 0 _
                fun p hp m hm => hw m (mem_metas_of_mem_unionPatternParts u _
                  (List.mem_filter.mp hp).1 m hm)))
            · cases hu
          · cases hu
      | none =>
          rw [hu] at h
          simp only [Option.orElse_none] at h
          unfold checkKuGroupReduction at h
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i G hG
              split at h
              · rename_i hc
                have hw := htG hc
                generalize hatoms : splitPatternAtoms registry G ctx t = atoms at h
                cases atoms with
                | nil => cases h
                | cons a₀ as₀ =>
                  simp only [Option.some.injEq] at h
                  subst h
                  refine CasesFrom.single (FreeBelow.of_forall (kuImplicitAdded_metas 0 _ ?_))
                  intro a ha m hm
                  rw [← hatoms] at ha
                  unfold splitPatternAtoms at ha
                  dsimp only at ha
                  split at ha
                  · cases ha
                  · split at ha
                    · exact hw m (mem_metas_of_mem_atomsP G t (List.mem_eraseDups.mp
                        (List.mem_filter.mp ha).1) m hm)
                    · cases ha
              · cases h

theorem kuUnique_from {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    CasesFrom next ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact CasesFrom.single (freeBelow_of_nil fun c hc => by
      rw [List.mem_singleton.mp hc]; exact freeMetas_eqIdx _ _)
  · cases h

theorem kdUnique_from {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    CasesFrom next ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact CasesFrom.single (freeBelow_of_nil fun c hc => by
      rw [List.mem_singleton.mp hc]; exact freeMetas_eqIdx _ _)
  · cases h

theorem coerceAtSlot_metas {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId} :
    ∀ c ∈ coerceAtSlot registry heads t j, ∀ m ∈ c.freeMetas, m ∈ t.metas := by
  intro c hc m hm
  unfold coerceAtSlot at hc
  split at hc
  · rw [List.mem_singleton.mp hc] at hm
    obtain ⟨x, hx⟩ := mem_metas_ofSubst hm
    exact hx
  · cases hc

theorem kdBeforeKu_from {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    CasesFrom next ctx cases := by
  have hafter : kdBeforeKuAfter registry heads next ctx t i j = some cases →
      CasesFrom next ctx cases := by
    intro h
    unfold kdBeforeKuAfter at h
    dsimp only at h
    split at h
    · rename_i hl
      have ht := metasIn_of_logsKUAfter hl
      split at h
      · cases h
        exact CasesFrom.single (FreeBelow.cons (by simp)
          (FreeBelow.of_forall fun c hc m hm => ht m (coerceAtSlot_metas c hc m hm)))
      · split at h
        · cases h
          exact CasesFrom.single (FreeBelow.of_forall fun c hc m hm =>
            ht m (coerceAtSlot_metas c hc m hm))
        · cases h
    · cases h
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hl
      have ht := metasIn_of_logged hl
      split at h
      · cases h
        exact CasesFrom.single (FreeBelow.cons (by simp)
          (FreeBelow.of_forall fun c hc m hm => ht m (coerceAtSlot_metas c hc m hm)))
      · split at h
        · cases h
          exact CasesFrom.single (FreeBelow.of_forall fun c hc m hm =>
            ht m (coerceAtSlot_metas c hc m hm))
        · exact hafter h
    · exact hafter h
  · cases h

theorem constructionNormal_from {syms symsAC : List Sig.FunSym} {s : TimeMetaId}
    (h : checkConstructionNormalReduction registry syms symsAC next ctx s = some cases) :
    CasesFrom next ctx cases := by
  unfold checkConstructionNormalReduction at h
  split at h
  · cases h
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    refine CasesFrom.single (FreeBelow.single fun m hm _ => ?_)
    unfold constructionNormalAt? at hd
    obtain ⟨c, hc, hcd⟩ := List.exists_of_findSome?_eq_some hd
    split at hcd
    · rename_i t n
      split at hcd
      · split at hcd
        · rename_i g hg
          split at hcd
          · cases hcd
            have hrule : n.rule.rule = AttackerRules.kuApplyRule Sig g := by
              unfold constructionSymbol? at hg
              split at hg
              · split at hg
                · rename_i hc'
                  cases hg
                  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc').2
                · cases hg
              · cases hg
            have hargs : ∀ m ∈ (GTermPattern.func g (constructionArgPats n g)).metas,
                CtxFree ctx m := by
              intro m hm
              simp only [GTermPattern.metas_func, List.mem_flatMap, constructionArgPats,
                List.mem_map, List.mem_range] at hm
              obtain ⟨_, ⟨k, hk, rfl⟩, hm⟩ := hm
              refine metasIn_of_node_mem hc m (Node.mem_metas_of_param ?_ hm)
              rw [hrule]
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
            unfold constructionCondition at hm
            split at hm <;> exact hargs m hm
          · cases hcd
        · cases hcd
      · cases hcd
    · cases hcd

/-- **The normal-form condition of a node a case inserts names only the node's metavariables**, so
a case with it brings in no name below the supply that a case without it does not
(`withConstructionNormal`). -/
theorem CaseFrom.withConstructionNormal {syms : List Sig.FunSym} {s : TimeMetaId}
    {c : Supply × Ctx Sig} (h : CaseFrom next ctx c) :
    CaseFrom next ctx (Checker.withConstructionNormal registry syms s c) := by
  unfold Checker.withConstructionNormal
  split
  · rename_i d hd
    refine ⟨Nat.le_trans h.1 (Nat.le_max_left _ _), ?_⟩
    intro e he m hm hlt
    change e ∈ _ ++ _ at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      rw [List.mem_singleton.mp he₀] at hm
      have hm' := Constraint.mem_freeMetas_toNormal _ hm
      unfold insertedCondition? at hd
      split at hd
      · rename_i n hn
        split at hd
        · rename_i g hg
          split at hd
          · split at hd
            · cases hd
            · cases hd
              obtain ⟨c', hc', hcn⟩ := List.exists_of_findSome?_eq_some hn
              have hnode : Constraint.node s n ∈ c.2 := by
                split at hcn
                · split at hcn
                  · cases hcn; rename_i t _ hts; rw [← hts]; exact hc'
                  · cases hcn
                · cases hcn
              have hrule : n.rule.rule = AttackerRules.kuApplyRule Sig g := by
                unfold constructionSymbol? at hg
                split at hg
                · split at hg
                  · rename_i hc''
                    cases hg
                    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc'').2
                  · cases hg
                · cases hg
              simp only [freeMetas_irreducible, GTermPattern.metas_func, List.mem_flatMap,
                constructionArgPats, List.mem_map, List.mem_range] at hm'
              obtain ⟨_, ⟨k, hk, rfl⟩, hmk⟩ := hm'
              refine h.2 _ hnode m (Node.mem_metas_of_param ?_ hmk) hlt
              rw [hrule]
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
          · cases hd
        · cases hd
      · cases hd
    · exact h.2 e he m hm hlt
  · exact h

/-- What a union of parts names is what its parts name. -/
theorem mem_metas_unionOfParts (u : Sig.FunSym) :
    ∀ (ps : List Sig.GTermPattern) {m : TermMetaId}, m ∈ (unionOfParts u ps).metas →
      ∃ p ∈ ps, m ∈ p.metas
  | [], _, h => by simp [unionOfParts, GTermPattern.metas_func] at h
  | [p], _, h => ⟨p, List.mem_singleton_self p, h⟩
  | p :: q :: ps, m, h => by
      simp only [unionOfParts, GTermPattern.metas_func, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at h
      obtain ⟨r, hr | hr, hm⟩ := h
      · subst hr; exact ⟨r, List.mem_cons_self, hm⟩
      · subst hr
        obtain ⟨p', hp', hm'⟩ := mem_metas_unionOfParts u (q :: ps) hm
        exact ⟨p', List.mem_cons_of_mem _ hp', hm'⟩

theorem chainLinkCase_from [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {lr : GLawfulProtocolRule Sig} {kd : Nat} {found : Unified Sig}
    (hU : UnifInv (fun m => CtxFree ctx m ∨ next.term ≤ m.val) found) :
    CaseFrom next ctx (chainLinkCase registry next ctx s k t l lr kd found) := by
  unfold chainLinkCase
  refine CaseFrom.case _ (fun c hc m hm hlt => ?_)
  have key : CtxFree ctx m ∨ next.term ≤ m.val := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | (hc | hc) | rfl
    · simp at hm
    · refine withExploit_metas (P := fun m => CtxFree ctx m ∨ next.term ≤ m.val)
        (fun c hc m hm => ?_) c hc m hm
      simp only [stepRecord, List.mem_singleton] at hc
      subst hc
      obtain ⟨x, hx⟩ := mem_metas_ofSubst hm
      exact (mem_metas_toSubstOffset hU.1 _ x hx).elim id .inr
    · exact (equations_metas hU _ c hc m hm).elim id .inr
    · simp at hm
  exact key.resolve_right (by omega)

theorem chainStepR_from [RegistryEvidence registry] {unions : List Sig.FunSym} {s : TimeMetaId}
    {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepR registry unions next ctx s k t l = some cases) :
    CasesFrom next ctx cases := by
  unfold checkChainStepR at h
  split at h
  · split at h
    · rename_i a u ha hu
      cases h
      have haM : MetasIn (CtxFree ctx) a := by
        obtain ⟨n, hn, ha⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨F, hF, hFa⟩ := Option.map_eq_some_iff.mp ha
        intro m hm
        refine metasIn_of_mem_nodesAt (List.mem_of_mem_head? hn) m
          (Node.mem_metas_of_conclusion? hF (GFactPattern.mem_metas_normNode' registry.theory ?_))
        rw [hFa]; exact hm
      have huM : MetasIn (CtxFree ctx) u := by
        obtain ⟨n, hn, hu⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨F, hF, hFu⟩ := Option.map_eq_some_iff.mp hu
        intro m hm
        refine metasIn_of_mem_nodesAt (List.mem_of_mem_head? hn) m
          (Node.mem_metas_of_premise? hF (GFactPattern.mem_metas_normNode' registry.theory ?_))
        rw [hFu]; exact hm
      have haR := metasIn_resolveN_ctxDefs (T := registry.theory) haM
        ((ctxDefs registry.theory ctx).length + 1)
      have huR := metasIn_resolveN_ctxDefs (T := registry.theory) huM
        ((ctxDefs registry.theory ctx).length + 1)
      unfold chainStepAtBranchesR
      dsimp only
      refine CasesFrom.append ?_ ?_
      · split
        · rename_i eqs heqs
          unfold unifyParts at heqs
          split at heqs
          · cases heqs
          · cases heqs
            refine CasesFrom.single (FreeBelow.cons (by simp)
              (FreeBelow.of_forall fun c hc => ?_))
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
            obtain ⟨h1, h2⟩ := unifyPartsN_metas _ _ _ e he
            intro m hm
            rw [freeMetas_eqTerm, List.mem_append] at hm
            exact hm.elim (fun hm => haR m (h1 m hm)) (fun hm => huR m (h2 m hm))
        · exact CasesFrom.nil
      · intro c hc
        obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
        unfold chainLinkCasesR at hc
        have hS : MetasIn (fun m => CtxFree ctx m ∨ next.term ≤ m.val)
            (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a) :=
          fun m hm => .inl (haR m hm)
        split at hc
        · rename_i un _
          split at hc
          · cases hc
          · obtain ⟨found, hfound, rfl⟩ := List.mem_map.mp hc
            refine chainLinkCase_from ?_
            unfold takeOutUnifiers at hfound
            obtain ⟨p, hp, hfound⟩ := List.mem_flatMap.mp hfound
            have hpM : MetasIn (fun m => CtxFree ctx m ∨ next.term ≤ m.val) p := fun m hm =>
              hS m (mem_metas_of_mem_unionPatternParts un _ hp m hm)
            have hrest : ∀ q ∈ (unionPatternParts un (resolveN (ctxDefs registry.theory ctx)
                ((ctxDefs registry.theory ctx).length + 1) a)).erase p,
                MetasIn (fun m => CtxFree ctx m ∨ next.term ≤ m.val) q := fun q hq m hm =>
              hS m (mem_metas_of_mem_unionPatternParts un _ (List.mem_of_mem_erase hq) m hm)
            simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hfound
            rcases hfound with ⟨-, rfl⟩ | hfound
            · refine ⟨fun b hb m hm => ?_, fun e he => ?_⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl
                · exact hpM m hm
                · obtain ⟨q, hq, hmq⟩ := mem_metas_unionOfParts un _ hm
                  exact hrest q hq m hmq
              · rw [List.mem_singleton.mp he]; exact hS
            · split at hfound
              · cases hfound
              · split at hfound
                · rename_i hpw
                  rw [List.mem_singleton.mp hfound]
                  refine ⟨fun b hb m hm => ?_, fun e he => ?_⟩
                  · rw [List.mem_singleton.mp hb] at hm
                    obtain ⟨q, hq, hmq⟩ := mem_metas_unionOfParts un _ hm
                    rcases List.mem_cons.mp hq with rfl | hq
                    · simp only [GTermPattern.metas, List.mem_singleton] at hmq
                      subst hmq; exact .inr (by simp)
                    · exact hrest q hq m hmq
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl
                    · exact hpM
                    · exact hS
                · rw [List.mem_singleton.mp hfound]
                  refine ⟨nofun, fun e he => ?_⟩
                  rw [List.mem_singleton.mp he]; exact hS
        · split at hc
          · obtain ⟨⟨P, kd⟩, -, hc⟩ := List.mem_filterMap.mp hc
            dsimp only at hc
            split at hc
            · split at hc
              · cases hc
              · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc
                exact chainLinkCase_from (unifyTerm_inv _ _ _ _ hS UnifInv.empty hfound)
            · cases hc
          · cases hc
    · cases h
  · cases h

end Checkers

/-! ## Every case of every reduction -/

/-- **Every case of a reduction the checker accepts brings in no name below the supply that the
context lacks**, where the reduction's data mention only metavariables the context has free and an
instance binds every binder (`Reduction.NamesFrom`): every case is constraints in front of the
context with the supply raised, a replacement of some of its constraints, or the context rewritten
by a substitution, and each names what the context and the data name, or names from the supply
up. -/
theorem checkReductionFrom_caseFrom [RegistryEvidence registry] {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hr : r.NamesFrom ctx)
    (h : checkReductionFrom registry next ctx r = some cases) : CasesFrom next ctx cases := by
  cases r with
  | freshUnique n => exact freshUnique_from h
  | splitEq a b => exact splitEq_from hr.1 hr.2 h
  | consumerCollide n chain off => exact consumerCollide_from h
  | splitAtoms l r => exact splitAtoms_from h
  | instantiate φ σ ρ => exact instantiate_from hr.1 hr.2 h
  | openExistsMsg φ => exact openExistsMsg_from h
  | openExistsAction φ => exact openExistsAction_from h
  | decomposeFormula φ => exact decomposeFormula_from h
  | rewriteObserved A src dst => exact rewriteObserved_from h
  | decomposeTermEq l r => exact decomposeTermEq_from h
  | openExistsFormula φ => exact openExistsFormula_from h
  | chainUnique A n chain off => exact chainUnique_from h
  | nodeEq s t => exact nodeEq_from h
  | solvePremise t l => exact solvePremise_from h
  | edgeUnique e₁ e₂ => exact edgeUnique_from h
  | solveAction s A => exact solveAction_from h
  | splitNotBefore i j => exact splitNotBefore_from h
  | injectiveEdge s k t l j => exact injectiveEdge_from h
  | injectiveMono i l j l' p => exact injectiveMono_from h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | chainStep s k t l => exact chainStep_from h
  | variants l r => exact variants_from hr.1 hr.2 h
  | irreducibleEq l r p q => exact irreducibleEq_from h
  | substitute x t pos => exact substitute_from h
  | substituteSlot s t => exact substituteSlot_from h
  | solveFor l r x t => exact solveFor_from hr.1 hr.2 h
  | changeVar x f s => exact changeVar_from hr.1 hr.2 h
  | root l r a b g => exact root_from hr.1 hr.2 h
  | splitGroupAtoms l r u v => exact splitGroupAtoms_from h
  | nameTerm c => exact nameTerm_from h
  | defVariants x t => exact defVariants_from h
  | sortVariants c => exact sortVariants_from h

/-- **Every case of a reduction over the traces the criteria keep brings in no name below the
supply that the context lacks**, with the conditions of `checkReductionFrom_caseFrom`. -/
theorem checkReductionFromR_caseFrom [RegistryEvidence registry] (D : CriteriaData Sig)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hr : r.NamesFrom ctx) (h : checkReductionFromR registry D next ctx r = some cases) :
    CasesFrom next ctx cases := by
  cases r with
  | kuImplicit t j => exact kuImplicitR_from D h
  | kuUnique t i j => exact kuUnique_from h
  | kdUnique t i j => exact kdUnique_from h
  | kdBeforeKu t i j => exact kdBeforeKu_from h
  | constructionNormal s => exact constructionNormal_from h
  | chainStep s k t l => exact chainStepR_from h
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (checkReductionFrom_caseFrom hr hcs c₀ hc₀).withConstructionNormal
  | solvePremise t l =>
      simp only [checkReductionFromR] at h
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (checkReductionFrom_caseFrom hr hcs c₀ hc₀).withConstructionNormal
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_caseFrom hr h

/-- **The data's graph sources bring in no name below the supply that the using context lacks**:
every case of a source at an action or at a premise.  Data without graph sources have it
(`GraphCasesFrom.of_nil`).  A case of a source renames the names of its leaf below the goal's
ceiling to the use's patterns, and leaves a name the use does not bind as it is
(`GraphSource.renameAt`), so it is a condition on the sources. -/
@[expose] def GraphCasesFrom (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) : Prop :=
  (∀ (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (A : GActionPattern Sig)
      (cases : List (Supply × Ctx Sig)),
      graphActionCases? registry D.graphSources next ctx s A = some cases →
      CasesFrom next ctx cases) ∧
    ∀ (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat)
      (cases : List (Supply × Ctx Sig)),
      graphPremiseCases? registry D.graphSources next ctx t l = some cases →
      CasesFrom next ctx cases

/-- Data without graph sources bring in nothing through them. -/
theorem GraphCasesFrom.of_nil [RegistryEvidence registry] {D : CriteriaData Sig}
    (hD : D.graphSources = []) : GraphCasesFrom registry D :=
  ⟨fun _ _ _ _ _ h => by simp [graphActionCases?, hD] at h,
    fun _ _ _ _ _ h => by simp [graphPremiseCases?, hD] at h⟩

/-- **Every case of a plan's reduction brings in no name below the supply that the context
lacks** (`checkReductionFromG`), where the data's graph sources bring in none (`GraphCasesFrom`),
with the conditions of `checkReductionFrom_caseFrom`. -/
theorem checkReductionFromG_caseFrom [RegistryEvidence registry] (D : CriteriaData Sig)
    (hg : GraphCasesFrom registry D) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hr : r.NamesFrom ctx)
    (h : checkReductionFromG registry D next ctx r = some cases) : CasesFrom next ctx cases := by
  cases r with
  | solveAction s A =>
      simp only [checkReductionFromG] at h
      cases hgs : graphActionCases? registry D.graphSources next ctx s A with
      | none =>
          simp only [hgs, Option.orElse_none] at h
          exact checkReductionFromR_caseFrom D hr h
      | some x =>
          simp only [hgs, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact hg.1 _ _ _ _ _ hgs
  | solvePremise t l =>
      simp only [checkReductionFromG] at h
      cases hgs : graphPremiseCases? registry D.graphSources next ctx t l with
      | none =>
          simp only [hgs, Option.orElse_none] at h
          exact checkReductionFromR_caseFrom D hr h
      | some x =>
          simp only [hgs, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact hg.2 _ _ _ _ _ hgs
  | _ =>
      simp only [checkReductionFromG] at h
      exact checkReductionFromR_caseFrom D hr h

end Tamalean.Core.Refutation.Search
