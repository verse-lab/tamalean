import Tamalean.Core.Search.Invariant.Pieces

/-!
# Every case of a reduction, as pieces

One lemma per checker, its **decomposition**: every case it returns is pieces in front of the
context, each fitting (`Decomposed`), or for the two global rewrites a rewrite of the whole
context (`Rewritten`).  Together they give `checkReductionFromR_decomposition`, over a carrier
without a table of variants and without a group, where the four reductions that read one have
no case and the normal-form condition of a construction node is never added.  An invariant that
every piece and both rewrites keep is then kept by every reduction the checker accepts
(`checkReductionFromG_holds`) and holds of every context it reaches from a seed it holds of
(`Reached.holds`).

The decompositions unfold each checker once; no invariant unfolds one.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Lists of pieces -/

section Lists

variable {registry : GRuleRegistry Sig} [RegistryEvidence registry]
  {table : List (SourceEntry Sig)} {next : Supply} {ctx : Ctx Sig}

/-- **The one case that adds `X`**, built of the pieces `ps`. -/
theorem Decomposed.single {X : Ctx Sig} (ps : List (Piece Sig))
    (hX : ps.flatMap (·.denote registry) = X)
    (hps : ∀ p ∈ ps, p.Fits registry table next ctx (X ++ ctx)) :
    ∀ c ∈ [next.case X ctx], Decomposed registry table next ctx c := by
  intro c hc
  rw [List.mem_singleton.mp hc]
  subst hX
  exact ⟨ps, rfl, hps⟩

/-- **The one case that adds `X`**, built of the one piece `p`. -/
theorem Decomposed.one {X : Ctx Sig} (p : Piece Sig) (hX : p.denote registry = X)
    (hp : p.Fits registry table next ctx (X ++ ctx)) :
    ∀ c ∈ [next.case X ctx], Decomposed registry table next ctx c :=
  .single [p] (by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hX]) fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact hp

/-- A body is among what `withExploit` adds with it. -/
theorem subset_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (body : Ctx Sig) (base : Nat) : body ⊆ withExploit registry body base := by
  unfold withExploit
  split
  · exact List.subset_append_left _ _
  · exact List.Subset.refl _

/-- The node of a step's record is among what `withExploit` adds with it. -/
theorem node_mem_withExploit_stepRecord (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId)
    (base : Nat) :
    Constraint.node d (Node.ofSubst lr σ) ∈ withExploit registry (stepRecord lr σ d) base := by
  simp [withExploit, stepRecord]

/-- A conclusion of a step's record is among what `withExploit` adds with it. -/
theorem conclusionAt_mem_withExploit_stepRecord (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] {lr : GLawfulProtocolRule Sig} {σ : TermMetaId → Sig.GTermPattern}
    {d : TimeMetaId} {base : Nat} {F : GFactPattern Sig}
    (hF : F ∈ (Node.ofSubst lr σ).conclusions) :
    Constraint.conclusionAt F d ∈ withExploit registry (stepRecord lr σ d) base := by
  simp only [withExploit, stepRecord]
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hF))

/-- Pieces of one constraint each. -/
theorem flatMap_map_denote {α : Type} (L : List α) (f : α → Piece Sig) (g : α → Constraint Sig)
    (h : ∀ a, (f a).denote registry = [g a]) :
    (L.map f).flatMap (·.denote registry) = L.map g := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [h, ih]

/-- The copies of the constraints of `L` that `f` copies, as pieces. -/
theorem flatMap_copies (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (f : Constraint Sig → Option (Constraint Sig)) :
    ∀ L : Ctx Sig, (L.filterMap fun c₀ => (f c₀).map (Piece.copy c₀)).flatMap
      (·.denote registry) = L.filterMap f
  | [] => rfl
  | c₀ :: L => by
      have ih := flatMap_copies registry f L
      cases h : f c₀ with
      | none => simpa only [List.filterMap_cons, h, Option.map_none] using ih
      | some c =>
          simp only [List.filterMap_cons, h, Option.map_some, List.flatMap_cons]
          rw [ih]
          rfl

theorem fits_copies {L : Ctx Sig} {f : Constraint Sig → Option (Constraint Sig)}
    {C : Ctx Sig} (hL : L = ctx.expand)
    (hf : ∀ c₀ c, f c₀ = some c → (∃ a b, copyWith a b c₀ = some c) ∨
      ∃ A, copyAssigned A c₀ = some c) :
    ∀ p ∈ L.filterMap (fun c₀ => (f c₀).map (Piece.copy c₀)),
      p.Fits registry table next ctx C := by
  intro p hp
  obtain ⟨c₀, hc₀, hp⟩ := List.mem_filterMap.mp hp
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact ⟨hL ▸ hc₀, hf c₀ c hc⟩

/-- The constraints of the eager splitting are the `KU` of each argument logged at its slot, before
`#j`. -/
theorem kuImplicitAdded_eq (registry : GRuleRegistry Sig) [RegistryEvidence registry] (c : Nat)
    (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), kuImplicitAdded c j k as =
      ((as.zipIdx k).map fun ai => Piece.logged ai.1 ⟨c + ai.2⟩ j).flatMap (·.denote registry)
  | _, [] => rfl
  | k, a :: as => by
      simp only [kuImplicitAdded, List.zipIdx_cons, List.map_cons, List.flatMap_cons,
        Piece.denote, kuImplicitAdded_eq registry c j (k + 1) as]
      rfl

theorem fits_logged {c : Nat} {j : TimeMetaId} {as : List Sig.GTermPattern} {w : Sig.GTermPattern}
    {C : Ctx Sig} (hc : next.slot ≤ c) (hw : KULoggedAt registry ctx w j)
    (has : ∀ a ∈ as, (∃ f bs, w = .func f bs ∧ a ∈ bs) ∨ ∃ u, a ∈ unionPatternParts u w) :
    ∀ p ∈ (as.zipIdx 0).map (fun ai => Piece.logged ai.1 ⟨c + ai.2⟩ j),
      p.Fits registry table next ctx C := by
  intro p hp
  obtain ⟨⟨a, i⟩, hai, rfl⟩ := List.mem_map.mp hp
  have ha : a ∈ as := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hai)
  exact ⟨Nat.le_trans hc (Nat.le_add_right _ _), w, hw, has a ha⟩

/-- The `coerce` step `kdBeforeKu` adds, as pieces. -/
def coercePieces (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : List (Piece Sig) :=
  if nonTransparentHead registry heads t then [.coerce t j] else []

theorem flatMap_coercePieces (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern)
    (j : TimeMetaId) :
    (coercePieces registry heads t j).flatMap (·.denote registry) =
      coerceAtSlot registry heads t j := by
  unfold coercePieces coerceAtSlot
  split <;> rfl

theorem fits_coercePieces {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId} {C : Ctx Sig} (h : KULoggedAt registry ctx t j) :
    ∀ p ∈ coercePieces registry heads t j, p.Fits registry table next ctx C := by
  unfold coercePieces
  split
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact h
  · exact fun _ hp => absurd hp List.not_mem_nil

/-- The record of a step of `irecv` that receives `?off`, as the record of the instance of no
binding renamed above `off`: its one premise, an `Out`, is not exploited. -/
theorem denote_recorded_irecv (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (off : Nat) (d : TimeMetaId) (base : Nat) :
    (Piece.recorded (AttackerRules.irecv Sig) ([], []) off d base).denote registry =
      stepRecord (AttackerRules.irecv Sig) (fun _ => .metaVar ⟨off⟩) d := by
  have hn : Node.ofSubst (AttackerRules.irecv Sig) (Bindings.toSubstOffset ([] : Bindings Sig) off) =
      Node.ofSubst (AttackerRules.irecv Sig) fun _ => .metaVar ⟨off⟩ := by
    simp [Node.ofSubst, Node.paramCeil, AttackerRules.irecv, Bindings.toSubstOffset]
    rfl
  show withExploit registry (stepRecord _ (Bindings.toSubstOffset [] off) d) base ++
    Unified.equations ([], []) off = _
  rw [stepRecord, stepRecord, hn]
  rfl

end Lists

/-! ## The decomposition of each reduction -/

section Checkers

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry] {table : List (SourceEntry Sig)}
  {next : Supply} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}

theorem freshUnique_decomposition {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkFreshUniqueReduction at h
  split at h
  · cases h
  · cases h
    refine .single ((freshPairs registry ctx n).map fun p => Piece.same p.1 p.2)
      (flatMap_map_denote _ _ _ fun _ => rfl) fun p hp => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    trivial

theorem splitEq_decomposition {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    have hn : ∀ (b' : Bool) (C : Ctx Sig), Piece.Fits registry table next ctx C
        (.eqs b' [(.metaVar a, .metaVar b)]) := fun _ _ =>
      .names (by simp)
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine Decomposed.single (.eqs true [(.metaVar a, .metaVar b)] ::
        ctx.expand.filterMap fun c₀ => (copyWith a b c₀).map (Piece.copy c₀)) ?_ ?_ _
        List.mem_cons_self
      · simp only [List.flatMap_cons, flatMap_copies]
        rfl
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hn true _, fits_copies rfl fun _ _ h => .inl ⟨_, _, h⟩⟩
    · exact Decomposed.one (.eqs false [(.metaVar a, .metaVar b)]) rfl (hn false _) _
        List.mem_cons_self

theorem consumerCollide_decomposition {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact .one (.same _ _) rfl trivial

theorem splitAtoms_decomposition {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    unfold assignmentBranch
    refine Decomposed.single
      (.eqs true ((A.filter fun p => decide (p.1 ≠ p.2)).map fun p => (.metaVar p.1, .metaVar p.2)) ::
        (ctx.expand.filterMap fun c₀ => (copyAssigned A c₀).map (Piece.copy c₀)) ++
        [.eqs false ((repsOf A).flatMap fun a => ((repsOf A).filter fun b => decide (a.val < b.val)).map
          fun b => (.metaVar a, .metaVar b))]) ?_ ?_ _ List.mem_cons_self
    · rw [List.flatMap_append, List.flatMap_cons, flatMap_copies]
      simp [Piece.denote, Function.comp_def, List.map_flatMap, Constraint.eqTerm]
    · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rintro p (rfl | hp | rfl)
      · refine .names fun e he => ?_
        obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.mp he
        exact ⟨⟨x, rfl⟩, y, rfl⟩
      · exact fits_copies rfl (fun _ _ h => .inr ⟨_, h⟩) p hp
      · refine .names fun e he => ?_
        obtain ⟨x, -, he⟩ := List.mem_flatMap.mp he
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp he
        exact ⟨⟨x, rfl⟩, y, rfl⟩
  · cases h

theorem instantiate_decomposition {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (hr : (Reduction.instantiate φ σ ρ).dataPasses ShapeTest.scope = true)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    dsimp only at h
    split at h
    · cases h
      exact fun _ hc => absurd hc List.not_mem_nil
    · rename_i ψ _ hψ
      cases h
      exact .one (.inst φ σ ρ ψ) rfl ⟨List.contains_iff_mem.mp hφ, hψ, hr⟩
    · cases h
  · cases h

theorem openExistsMsg_decomposition {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    split at h
    · rename_i s x body
      dsimp only at h
      split at h
      · rename_i hcf
        cases h
        exact .one (.openMsg s x body ⟨next.term⟩) rfl ⟨List.contains_iff_mem.mp hφ, rfl, hcf⟩
      · cases h
    · cases h
  · cases h

theorem openExistsAction_decomposition {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkOpenExistsAction at h
  split at h
  · rename_i hφ
    split at h
    · rename_i bound A slot
      split at h
      · rename_i hs
        subst hs
        cases h
        refine .one (.openAtom slot (.atom true (.action A slot)) ⟨next.slot⟩ true
          (.action A slot)) ?_ ⟨List.contains_iff_mem.mp hφ, rfl, List.mem_cons_self⟩
        simp [Piece.denote, FormulaAtom.renameSlot, Constraint.observed]
      · cases h
    · cases h
  · cases h

theorem decomposeFormula_decomposition {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφ' := List.contains_iff_mem.mp hφ
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · rename_i _ a b
      exact .single [.part _ a, .part _ b] rfl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl)
        · exact ⟨hφ', .andL⟩
        · exact ⟨hφ', .andR⟩)
    · rename_i _ a b
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Decomposed.one (.part _ a) rfl ⟨hφ', .orL⟩ _
          List.mem_cons_self
      · exact Decomposed.one (.part _ b) rfl ⟨hφ', .orR⟩ _
          List.mem_cons_self
  · cases h

theorem rewriteObserved_decomposition {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    split at h
    · rename_i heq
      cases h
      obtain ⟨c₀, hc₀, hc₀s⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? hslot)
      have hobs : Constraint.observed A slot ∈ ctx.expand := by
        split at hc₀s
        · split at hc₀s
          · cases hc₀s
            rename_i hA
            subst hA
            exact hc₀
          · cases hc₀s
        · cases hc₀s
      refine .single [.rewritten A src dst slot] rfl ?_
      simp only [List.mem_singleton, forall_eq]
      refine ⟨hobs, ?_⟩
      simpa only [Bool.or_eq_true, List.contains_iff_mem] using heq
    · cases h

theorem decomposeTermEq_decomposition {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i hgate
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hgate
      split at h
      · rename_i hfg
        obtain ⟨rfl, -⟩ := hfg
        cases h
        exact .one (.eqs true (as.zip bs)) rfl (EqsFrom.args hgate.2 (.inl ⟨rfl, rfl⟩))
      · cases h
    · cases h
  · unfold decomposeResolved at h
    split at h
    · rename_i hin₀
      have hin : Constraint.eqTerm l r ∈ ctx ∨ Constraint.eqTerm r l ∈ ctx := by
        simpa only [Bool.or_eq_true, List.contains_iff_mem] using hin₀
      have hres := EqsFrom.resolved (registry := registry) hin
      unfold afterDefs at hres
      dsimp only at h
      generalize hl : resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) l = L at h hres
      generalize hr : resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) r = R at h hres
      split at h
      · rename_i f as g bs
        split at h
        · rename_i hgate
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
          obtain ⟨-, rfl, -⟩ := hgate
          cases h
          exact .one (.eqs true (as.zip bs)) rfl (EqsFrom.args hin (.inr ⟨hl, hr⟩))
        · cases h
      · cases h
        refine .one (.eqs true _) ?_ hres
        rfl
      · cases h
        refine .one (.eqs true _) ?_ hres
        rfl
      · cases h
    · cases h

theorem openExistsFormula_decomposition {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ₀
    have hφ := List.contains_iff_mem.mp hφ₀
    split at h
    · rename_i bound body
      split at h
      · rename_i atoms hatoms
        cases h
        refine .single (atoms.map fun sa => .openAtom bound body ⟨next.slot⟩ sa.1 sa.2)
          (flatMap_map_denote _ _ _ fun _ => rfl) ?_
        intro p hp
        obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp
        exact ⟨hφ, rfl, by simpa [hatoms] using hsa⟩
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · rename_i hcf
          cases h
          exact .one (.openSlot bound body ⟨next.slot⟩) rfl ⟨hφ, rfl, hcf⟩
        · cases h
    · cases h
  · cases h

theorem chainUnique_decomposition {A : GActionPattern Sig} {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact .one (.same _ _) rfl trivial

theorem nodeEq_decomposition {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkNodeEqReduction at h
  split at h
  · split at h
    · cases h
    · cases h
      unfold nodeEqBranches
      split
      · exact .one (.eqs true _) rfl .params
      · exact fun _ hc => absurd hc List.not_mem_nil
  · cases h

theorem edgeUnique_decomposition {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first
    | exact fun _ hc => absurd hc List.not_mem_nil
    | exact .one (.same _ _) rfl trivial

theorem splitNotBefore_decomposition {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Decomposed.one (.same i j) rfl trivial _ List.mem_cons_self
    · exact Decomposed.one (.before j i) rfl trivial _ List.mem_cons_self
  · cases h

theorem irreducibleEq_decomposition {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkIrreducibleEqReduction at h
  split at h
  · rename_i hpq
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hpq
    split at h
    · rename_i f as g bs
      dsimp only at h
      split at h
      · rename_i hfg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfg
        obtain ⟨⟨⟨rfl, -⟩, -⟩, -⟩ := hfg
        cases h
        exact .one (.eqs true (as.zip bs)) rfl (EqsFrom.irreducible hpq.1.2 hpq.2)
      · cases h
    · cases h
  · cases h

/-- **`solveAction` at a slot with a node**: one case per action of the node that can be the
goal's, the equations of their arguments. -/
theorem nodeActionBranches_decomposition {s : TimeMetaId} {A : GActionPattern Sig} {n : Node Sig}
    (hn : (nodesAt ctx s).head? = some n) (hA : Constraint.observed A s ∈ ctx.expand) :
    ∀ c ∈ nodeActionBranches registry next ctx n A, Decomposed registry table next ctx c := by
  intro c hc
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, ha, hac⟩ := hc
  split at hac
  · cases hac
  · obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hac
    exact Decomposed.one (.eqs true (E.filter fun e => e.1 != e.2)) rfl
      (EqsFrom.actions hn ha hA hE) _ List.mem_cons_self

/-- **`solveAction` at a slot without a node**: one case per rule and action of it that can be
the goal's, the step of the rule there for it. -/
theorem actionOriginBranches_decomposition {s : TimeMetaId} {A : GActionPattern Sig}
    (hn : (nodesAt ctx s).head? = none) (hA : Constraint.observed A s ∈ ctx.expand) :
    ∀ c ∈ actionOriginBranches registry next ctx A s, Decomposed registry table next ctx c := by
  intro c hc
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, hap, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact Decomposed.one (.step lr u (max (metaCeil A.metas) next.term) s next.slot) rfl
      ⟨hlr, StepGoal.action hA hn hap hu rfl rfl,
        fun h => absurd (h ▸ hap : ap ∈ ([] : List (GActionPattern Sig))) List.not_mem_nil,
        fun hkd => Bool.eq_false_iff.mpr fun hc => by
          have := (kd_rule_of_kdFromOutputs hkd hlr hc).1
          rw [this] at hap
          cases hap⟩
      _ List.mem_cons_self

theorem solveAction_decomposition {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hA
    have hA := List.contains_iff_mem.mp hA
    split at h
    · rename_i n hn
      cases h
      exact nodeActionBranches_decomposition registry hn hA
    · rename_i hn
      cases h
      exact actionOriginBranches_decomposition registry hn hA
  · cases h

/-- **`solvePremise` by the rules**: one case per rule and conclusion of it that can be the
premise, the step of the rule at a new slot and the edge from that conclusion to the premise. -/
theorem solvePremiseBranches_decomposition {t : TimeMetaId} {l : Nat} {n : Node Sig}
    {P : GFactPattern Sig} (hn : (nodesAt ctx t).head? = some n) (hP : n.premise? l = some P)
    (hkdP : (‹RegistryEvidence registry›.kdFromOutputs &&
      (DeconstructionFirst.kdArg? P).isSome) = false) :
    ∀ c ∈ solvePremiseBranches registry next ctx P t l, Decomposed registry table next ctx c := by
  intro c hc
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, hk₀, hc⟩ := hc
  have hk := List.mk_mem_zipIdx_iff_getElem?.mp hk₀
  dsimp only at hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine Decomposed.single [.edge ⟨next.slot⟩ k t l,
      .step lr u (max (metaCeil P.metas) next.term) ⟨next.slot⟩ (next.slot + 1)]
      (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl) ?_ _
      List.mem_cons_self
    have hbody := subset_withExploit registry
      (unifiedRuleBody lr u (max (metaCeil P.metas) next.term) ⟨next.slot⟩) (next.slot + 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine EdgeFrom.provides (off := max (metaCeil P.metas) next.term) hn hP hk hu ?_ ?_
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (hbody List.mem_cons_self))
      · intro e he
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (hbody (List.mem_append_right _ he)))
    · refine ⟨hlr, .premise hn hP hk hu rfl rfl rfl, fun _ => ⟨k, t, l, List.mem_cons_self⟩,
        fun hkd => Bool.eq_false_iff.mpr fun hc => ?_⟩
      -- the rule concludes one `KD`, so the premise is a `KD`, which the chain solves instead
      obtain ⟨-, ρ, hρ⟩ := kd_rule_of_kdFromOutputs hkd hlr hc
      rw [hρ] at hk
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ fp = .KD ρ := by
        match k, hk with
        | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
        | _ + 1, h => simp at h
      cases P <;> simp [unifyFact] at hu
      simp [hkd, DeconstructionFirst.kdArg?] at hkdP

theorem solvePremise_decomposition {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    split at h
    · rename_i P hP
      split at h
      · rename_i hkd
        cases h
        obtain ⟨w, rfl⟩ : ∃ w, P = .KD w := by
          cases P <;> simp [DeconstructionFirst.kdArg?] at hkd ⊢
        unfold kdPremiseBranch
        refine .single [.recorded (AttackerRules.irecv Sig) ([], []) next.term ⟨next.slot⟩
          (next.slot + 1), .chain ⟨next.slot⟩ t l] ?_ ?_
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            denote_recorded_irecv]
          rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro p (rfl | rfl)
          · exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, t, l, by simp⟩
          · exact ⟨⟨_, _, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self),
              .inl rfl, fun F hF => List.mem_append_left _ (List.mem_append_left _
                (List.mem_cons_of_mem _ (List.mem_map_of_mem hF)))⟩, n, w, hn, hP⟩
      · rename_i hkd
        cases h
        exact solvePremiseBranches_decomposition registry hn hP (Bool.eq_false_iff.mpr hkd)
    · cases h
  · cases h

/-- **`chainStep`**: the chain ends, an edge and the equations between the parts of its two
`KD`s; or it goes into the `KD` premise of a step of a deconstruction rule, the edge into it, the
step recorded and exploited, its unification's equations and the chain on from it. -/
theorem chainStep_decomposition {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkChainStepAtReduction at h
  split at h
  · rename_i hch₀
    have hch := List.contains_iff_mem.mp hch₀
    split at h
    · rename_i a w ha hw
      cases h
      obtain ⟨m, hm, hmw⟩ := Option.bind_eq_some_iff.mp hw
      unfold chainStepAtBranches
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · split at hc
        · rename_i E hE
          refine Decomposed.single [.edge s k t l, .eqs true E]
            (by simp [Piece.denote, Constraint.eqTerm]) ?_ _ hc
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro p (rfl | rfl)
          · refine EdgeFrom.ends hch ha hw hE fun e he => ?_
            exact List.mem_append_left _ (List.mem_cons_of_mem _ he)
          · exact EqsFrom.ends hch ha hw hE
        · cases hc
      · obtain ⟨lr, hlr, hc⟩ := List.mem_flatMap.mp hc
        split at hc
        · rename_i hdec
          obtain ⟨⟨P, kd⟩, hPkd₀, hP⟩ := List.mem_filterMap.mp hc
          have hPkd := List.mk_mem_zipIdx_iff_getElem?.mp hPkd₀
          dsimp only at hP
          split at hP
          · rename_i carrier
            split at hP
            · cases hP
            · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hP
              refine Decomposed.single [.edge s k ⟨next.slot⟩ kd,
                .recorded lr found next.term ⟨next.slot⟩ (next.slot + 1), .chain ⟨next.slot⟩ t l]
                (by simp [Piece.denote]) ?_ _ List.mem_cons_self
              have hnode := node_mem_withExploit_stepRecord registry lr
                (found.1.toSubstOffset next.term) ⟨next.slot⟩ (next.slot + 1)
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro p (rfl | rfl | rfl)
              · refine EdgeFrom.unfolds (off := next.term) hch ha hPkd hfound ?_ ?_
                · exact List.mem_append_left _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (List.mem_append_left _ hnode)))
                · intro e he
                  exact List.mem_append_left _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (List.mem_append_right _ he)))
              · exact ⟨rfl, rfl, rfl, .inr ⟨hlr, hdec, s, k, t, l, a, kd, carrier, hch, ha,
                  hPkd, hfound⟩, t, l, by simp⟩
              · exact ⟨⟨lr, _, List.mem_append_left _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_append_left _ hnode))), .inr hdec,
                  fun F hF => List.mem_append_left _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (List.mem_append_left _
                      (conclusionAt_mem_withExploit_stepRecord registry hF))))⟩,
                  m, w, hm, hmw⟩
          · cases hP
        · cases hc
    · cases h
  · cases h

theorem kuImplicit_decomposition {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkKuImplicitReduction at h
  split at h
  · rename_i f as
    split at h
    · rename_i hlog
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hlog
      exact .single _ (kuImplicitAdded_eq registry next.slot j 0 as).symm
        (fits_logged (Nat.le_refl _) hlog.2 fun a ha => .inl ⟨f, as, rfl, ha⟩)
    · cases h
  · cases h

theorem kuUnion_decomposition {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkKuUnionReduction at h
  split at h
  · rename_i u a b
    split at h
    · rename_i hlog
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hlog
      exact .single _ (kuImplicitAdded_eq registry next.slot j 0 _).symm
        (fits_logged (Nat.le_refl _) hlog.2 fun _ ha => .inr ⟨u, (List.mem_filter.mp ha).1⟩)
    · cases h
  · cases h

theorem kuUnique_decomposition {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact .one (.same i j) rfl trivial
  · cases h

theorem kdUnique_decomposition {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact .one (.same i j) rfl trivial
  · cases h

theorem kdBeforeKu_decomposition {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  have after : kdBeforeKuAfter registry heads next ctx t i j = some cases →
      ∀ c ∈ cases, Decomposed registry table next ctx c := by
    intro h
    unfold kdBeforeKuAfter at h
    dsimp only at h
    split at h
    · rename_i hlog
      have hlog : KULoggedAt registry ctx t j := .inr hlog
      split at h
      · cases h
        exact .single (.before i j :: coercePieces registry heads t j)
          (by rw [List.flatMap_cons, flatMap_coercePieces]; rfl)
          fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · trivial
            · exact fits_coercePieces hlog p hp
      · split at h
        · cases h
          exact .single (coercePieces registry heads t j) (flatMap_coercePieces heads t j)
            (fits_coercePieces hlog)
        · cases h
    · cases h
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hlog
      have hlog : KULoggedAt registry ctx t j := .inl (List.contains_iff_mem.mp hlog)
      split at h
      · cases h
        exact .single (.before i j :: coercePieces registry heads t j)
          (by rw [List.flatMap_cons, flatMap_coercePieces]; rfl)
          fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · trivial
            · exact fits_coercePieces hlog p hp
      · split at h
        · cases h
          exact .single (coercePieces registry heads t j) (flatMap_coercePieces heads t j)
            (fits_coercePieces hlog)
        · exact after h
    · exact after h
  · cases h

/-- **A case of the source table** is the case of an entry at its use (`SourceEntry.caseAt`). -/
theorem tableSolveActionCases?_decomposition {table : List (SourceEntry Sig)} {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    ∀ c ∈ cases, Decomposed registry table next ctx c := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, hu, hcu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hcu
    split at hcu
    · rename_i happ
      cases hcu
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      exact Decomposed.one (.imported e next u leaf) rfl ⟨rfl, he, hleaf, happ, A, s, hu⟩ _
        List.mem_cons_self
    · cases hcu
  · cases h

omit [RegistryEvidence registry] in
/-- **`substitute`**: the context with a definition substituted, with the definition in front
where the context has it only below symbols. -/
theorem substitute_decomposition {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    ∀ c ∈ cases, Rewritten registry ctx c.2 := by
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · rename_i hx
    have hx : x ∉ t.metas := fun hm => hx (List.contains_iff_mem.mpr hm)
    split at h
    · rename_i hin
      cases h
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact .substitute (X := []) ⟨hx, .inl ⟨by
        simpa only [Bool.or_eq_true, List.contains_iff_mem] using hin, rfl⟩⟩
    · split at h
      · rename_i hin
        cases h
        intro c hc
        rw [List.mem_singleton.mp hc]
        refine .substitute ⟨hx, .inr ⟨?_, rfl⟩⟩
        obtain ⟨e, he, hee⟩ := List.any_eq_true.mp hin
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hee
        rcases hee with rfl | rfl
        · exact .inl he
        · exact .inr he
      · cases h

omit [RegistryEvidence registry] in
/-- **`normalize`**: the context with a term rewritten into one of its value. -/
theorem normalize_decomposition {p q : Sig.GTermPattern}
    (hr : (Reduction.normalize p q).dataPasses ShapeTest.scope = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    ∀ c ∈ cases, Rewritten registry ctx c.2 := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hpq
    cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hpq
    exact .normalize ⟨hpq.1, hpq.2, hr⟩
  · cases h

end Checkers

/-! ## Every reduction -/

/-- **Every case of a reduction is pieces in front of the context, or a rewrite of it**, over a
carrier without a table of variants and without a group. -/
theorem checkReductionFrom_decomposition (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    {table : List (SourceEntry Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hr : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFrom registry next ctx r = some cases) :
    ∀ c ∈ cases, ReductionCase registry table next ctx c := by
  have d : (∀ c ∈ cases, Decomposed registry table next ctx c) →
      ∀ c ∈ cases, ReductionCase registry table next ctx c := fun hd c hc => .inl (hd c hc)
  cases r with
  | substitute x t => exact fun c hc => .inr (substitute_decomposition registry h c hc)
  | normalize p q => exact fun c hc => .inr (normalize_decomposition registry hr h c hc)
  | solveFor l r x t =>
      have h' : checkSolveForReduction registry next ctx l r x t = some cases := h
      rw [solveFor_eq_none registry hg] at h'
      cases h'
  | defVariants x t =>
      have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
      rw [defVariants_eq_none registry hv] at h'
      cases h'
  | sortVariants c =>
      have h' : checkSortVariantsReduction registry next ctx c = some cases := h
      rw [sortVariants_eq_none registry hv] at h'
      cases h'
  | variants l r =>
      have h' : checkVariantsReduction registry next ctx l r = some cases := h
      rw [variants_eq_none registry hv] at h'
      cases h'
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact d (freshUnique_decomposition registry h)
  | openExistsAction φ => exact d (openExistsAction_decomposition registry h)
  | decomposeFormula φ => exact d (decomposeFormula_decomposition registry h)
  | rewriteObserved A src dst => exact d (rewriteObserved_decomposition registry h)
  | decomposeTermEq l r => exact d (decomposeTermEq_decomposition registry h)
  | openExistsFormula φ => exact d (openExistsFormula_decomposition registry h)
  | chainUnique A n chain off => exact d (chainUnique_decomposition registry h)
  | splitEq a b => exact d (splitEq_decomposition registry h)
  | consumerCollide n chain off => exact d (consumerCollide_decomposition registry h)
  | splitAtoms l r => exact d (splitAtoms_decomposition registry h)
  | instantiate φ σ ρ => exact d (instantiate_decomposition registry hr h)
  | openExistsMsg φ => exact d (openExistsMsg_decomposition registry h)
  | splitNotBefore i j => exact d (splitNotBefore_decomposition registry h)
  | nodeEq s t => exact d (nodeEq_decomposition registry h)
  | solvePremise t l => exact d (solvePremise_decomposition registry h)
  | edgeUnique e₁ e₂ => exact d (edgeUnique_decomposition registry h)
  | solveAction s A => exact d (solveAction_decomposition registry h)
  | irreducibleEq l r p q => exact d (irreducibleEq_decomposition registry h)
  | chainStep s k t l => exact d (chainStep_decomposition registry h)

/-- **Every case of a reduction over the traces the criteria keep is pieces in front of the
context, or a rewrite of it**, with the conditions of `checkReductionFrom_decomposition`: the
source table's cases are pieces too. -/
theorem checkReductionFromR_decomposition (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hr : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFromR registry D next ctx r = some cases) :
    ∀ c ∈ cases, ReductionCase registry D.table next ctx c := by
  have d : (∀ c ∈ cases, Decomposed registry D.table next ctx c) →
      ∀ c ∈ cases, ReductionCase registry D.table next ctx c := fun hd c hc => .inl (hd c hc)
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact d (kuUnion_decomposition registry h)
      | some x =>
          rw [hi] at h
          cases h
          exact d (kuImplicit_decomposition registry hi)
  | kuUnique t i j => exact d (kuUnique_decomposition registry h)
  | kdUnique t i j => exact d (kdUnique_decomposition registry h)
  | kdBeforeKu t i j => exact d (kdBeforeKu_decomposition registry h)
  | constructionNormal s => exact absurd ⟨hv, hg⟩ (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact d (solveAction_decomposition registry h)
      | some x =>
          rw [hi] at h
          cases h
          exact d (tableSolveActionCases?_decomposition registry hi)
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_decomposition registry hv hg hr h

/-- **Every case of a reduction of a plan is pieces in front of the context, or a rewrite of
it**, where the data's graph sources are a source table's entries (`GraphTable`): the plan
checker is then the checker with the table (`GraphTable.checkReductionFromG_eq`). -/
theorem checkReductionFromG_decomposition (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) {D : CriteriaData Sig} {table : List (SourceEntry Sig)}
    (hD : GraphTable D table) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hr : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFromG registry D next ctx r = some cases) :
    ∀ c ∈ cases, ReductionCase registry table next ctx c := by
  rw [hD.checkReductionFromG_eq] at h
  exact checkReductionFromR_decomposition registry hv hg (D := D.withTable table) hr h

/-- **Every case of a reduction of a plan keeps an invariant that every piece and both rewrites
keep**, with the conditions of `checkReductionFromG_decomposition`. -/
theorem checkReductionFromG_holds (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    {D : CriteriaData Sig} {table : List (SourceEntry Sig)} (hD : GraphTable D table)
    {I : LocalInv Sig} (hk : ∀ p : Piece Sig, p.Keeps registry table I) (hr : I.Rewrites registry)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hd : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFromG registry D next ctx r = some cases) :
    ∀ c ∈ cases, I.Holds ctx → I.Holds c.2 := fun c hc =>
  (checkReductionFromG_decomposition registry hv hg hD hd h c hc).holds hk hr

/-- **An invariant that every piece and both rewrites keep holds of every context the checker
reaches from a seed it holds of**, over a carrier without a table of variants and without a
group, where the data's graph sources are a source table's entries. -/
theorem Reached.holds {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (hD : GraphTable D table) {I : LocalInv Sig}
    (hk : ∀ p : Piece Sig, p.Keeps registry table I) (hr : I.Rewrites registry)
    (hseed : I.Holds ctx₀) (h : Reached registry D ctx₀ ctx) : I.Holds ctx := by
  induction h with
  | seed => exact hseed
  | step _ hd _ hcs hc ih =>
      exact checkReductionFromG_holds registry hv hg hD hk hr hd hcs _ hc ih

end Tamalean.Core.Refutation.Search
