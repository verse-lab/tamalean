import Tamalean.Core.Search.Invariant.ChainStarts

/-!
# Every chain of a context the checker reaches runs between two positions that carry `KD`

A chain from conclusion `k` of `#s` to premise `l` of `#t` (`Constraint.chain s k t l`) is
unfolded by `chainStep`, which the checker accepts where the first node the context records at
`#s` has a `KD` conclusion at `k` and the first node at `#t` a `KD` premise at `l`
(`checkChainStepAtReduction`).  The two reductions that add a chain add it between such
positions: the case of `solvePremise` on a `KD` premise adds the chain from the `KD` conclusion of
a node of `irecv` to that premise of the first node at its slot (`kdPremiseBranch`), and a case of
`chainStep` adds the chain from the `KD` conclusion of a node of a deconstruction rule to the
premise the unfolded chain ends at (`chainStepAtBranches`).  No other reduction and no source case
adds a chain (`ChainStarts.lean`), a substitution and a rewriting keep a chain and a node's rule,
and a renaming renames both slots alike.  So every chain of a context the checker reaches has a
node at its start whose rule concludes a `KD` at the chain's conclusion, and a node at its end
whose rule has a `KD` premise at the chain's premise (`Reached.chainsAtKD`), where the seed has no
chain and the source table's leaves keep it (`TableChainsAtKD`).

The conjunct reads the positions of a node's rule, not of its instance: a substitution does not
change whether a pattern is a `KD`.  At a leaf the leaf test leaves open, the nodes at one slot
are of one rule, so the first nodes at a chain's slots carry `KD` at its positions, and the
checker accepts the chain's next step (`chainAtKD_of_leafCloses`, in `Completeness.lean`).

The proof has the shape of the one for the chains' starts (`ChainStarts.lean`), and it reuses
that file's lemmas on the constraints each reduction adds.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Contexts whose chains run between `KD` positions -/

/-- **The rule of the node `n` concludes a `KD` at position `k`.** -/
def ConcludesKDAt (n : Node Sig) (k : Nat) : Prop :=
  ∃ a, n.rule.rule.conclusions[k]? = some (.KD a)

/-- **The rule of the node `n` has a `KD` premise at position `l`.** -/
def KDPremiseAt (n : Node Sig) (l : Nat) : Prop :=
  ∃ u, n.rule.rule.premises[l]? = some (.KD u)

/-- **Every chain of `X` runs between positions of nodes of `C` that carry `KD`**: a node at its
start whose rule concludes a `KD` at the chain's conclusion, and a node at its end whose rule has
a `KD` premise at the chain's premise. -/
def ChainsAtKDIn (C X : Ctx Sig) : Prop :=
  ∀ s k t l, Constraint.chain s k t l ∈ X →
    (∃ n, Constraint.node s n ∈ C ∧ ConcludesKDAt n k) ∧
      ∃ n, Constraint.node t n ∈ C ∧ KDPremiseAt n l

/-- **Every chain runs between positions that carry `KD`**, at nodes of the context. -/
def ChainsAtKD (ctx : Ctx Sig) : Prop := ChainsAtKDIn ctx ctx

theorem ChainsAtKDIn.mono {C C' X : Ctx Sig} (h : ChainsAtKDIn C X) (hC : C ⊆ C') :
    ChainsAtKDIn C' X := fun s k t l hc => by
  obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := h s k t l hc
  exact ⟨⟨n, hC hn, hk⟩, m, hC hm, hl⟩

theorem NoChain.chainsAtKDIn {C X : Ctx Sig} (h : NoChain X) : ChainsAtKDIn C X :=
  fun s k t l hc => absurd hc (h.not_mem s k t l)

/-- A context without constraints but formulas and sort conditions keeps the invariant. -/
theorem chainsAtKD_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    ChainsAtKD ctx :=
  (noChain_of_formulasAndSortsB h).chainsAtKDIn

/-- A node whose premise at `l` is a `KD` has a rule with a `KD` premise there. -/
theorem kdPremiseAt_of_premise? {n : Node Sig} {l : Nat} {u : Sig.GTermPattern}
    (h : n.premise? l = some (.KD u)) : KDPremiseAt n l := by
  unfold Node.premise? at h
  obtain ⟨P, hP, hPu⟩ := Option.map_eq_some_iff.mp h
  cases P <;> simp only [GFactPattern.subst, reduceCtorEq] at hPu
  exact ⟨_, hP⟩

/-- A deconstruction rule has one conclusion, a `KD`. -/
theorem conclusions_of_isDeconstruction {r : GProtocolRule Sig} (h : r.isDeconstruction = true) :
    ∃ ρ, r.conclusions = [.KD ρ] := by
  unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at h
  split at h
  · split at h
    · rename_i ρ _ heq _
      exact ⟨ρ, heq⟩
    · cases h
  · cases h

/-! ## The chains the cases of a reduction add -/

/-- **Every case puts constraints in front of the context whose chains run between positions
that carry `KD`, at nodes of the case**: the shape of the cases of `solvePremise` and
`chainStep`. -/
def AddsAtKD (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ ChainsAtKDIn (X ++ ctx) X

theorem AddsNoChain.atKD {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoChain ctx cases) : AddsAtKD ctx cases := fun c hc => by
  obtain ⟨X, hX, hn⟩ := h c hc
  exact ⟨X, hX, hn.chainsAtKDIn⟩

theorem AddsAtKD.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsAtKD ctx A) (hB : AddsAtKD ctx B) : AddsAtKD ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every case of a context whose chains run between `KD` positions keeps it.** -/
def AtKDKept (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ChainsAtKD ctx → ChainsAtKD c.2

theorem AtKDKept.of_atKD {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsAtKD ctx cases) : AtKDKept ctx cases := by
  intro c hc hctx
  obtain ⟨X, hX, hs⟩ := h c hc
  rw [hX]
  intro s k t l hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hs s k t l hm
  · exact (hctx.mono fun _ h => List.mem_append_right _ h) s k t l hm

theorem AtKDKept.of_adds {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoChain ctx cases) : AtKDKept ctx cases :=
  .of_atKD h.atKD

/-- **A case that maps every constraint of the context, keeping a chain and a node's slot and
rule**, with constraints without chains in front, keeps the invariant: a substitution and a
rewriting. -/
theorem chainsAtKD_append_map {ctx X : Ctx Sig} {f : Constraint Sig → Constraint Sig}
    (hchain : ∀ c s k t l, f c = .chain s k t l → c = .chain s k t l)
    (hnode : ∀ s n, ∃ n', f (.node s n) = .node s n' ∧ n'.rule = n.rule)
    (hX : NoChain X) (hctx : ChainsAtKD ctx) : ChainsAtKD (X ++ ctx.map f) := by
  have hmap : ∀ s n, Constraint.node s n ∈ ctx →
      ∃ n', Constraint.node s n' ∈ X ++ ctx.map f ∧ n'.rule = n.rule := fun s n hn => by
    obtain ⟨n', hn', hr⟩ := hnode s n
    exact ⟨n', List.mem_append_right _ (List.mem_map.mpr ⟨_, hn, hn'⟩), hr⟩
  intro s k t l hm
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd hm (hX.not_mem s k t l)
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
    rw [hchain c s k t l he] at hc
    obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := hctx s k t l hc
    obtain ⟨n', hn', hr⟩ := hmap s n hn
    obtain ⟨m', hm', hr'⟩ := hmap t m hm
    refine ⟨⟨n', hn', ?_⟩, m', hm', ?_⟩
    · unfold ConcludesKDAt
      rw [hr]
      exact hk
    · unfold KDPremiseAt
      rw [hr']
      exact hl

/-! ## Each reduction keeps the invariant -/

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- **`solvePremise` adds a chain only from the `KD` conclusion of the node of `irecv` it adds,
to a `KD` premise of the first node at the premise's slot** (`kdPremiseBranch`). -/
theorem solvePremise_atKD [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsAtKD ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · rename_i n hn _ P hP hkd
    -- the premise is a `KD`
    obtain ⟨p, rfl⟩ : ∃ p, P = .KD p := by
      cases P <;> simp [DeconstructionFirst.kdArg?] at hkd ⊢
    intro c hc
    rw [List.mem_singleton.mp hc]
    refine ⟨_, rfl, fun s k u l' hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm ((noChain_stepRecord _ _ _).not_mem s k u l')
    · simp only [List.mem_singleton, Constraint.chain.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨⟨_, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self), _, rfl⟩,
        n, List.mem_append_right _ (mem_nodesAt (List.mem_of_mem_head? hn)),
        kdPremiseAt_of_premise? hP⟩
  · exact (solvePremiseBranches_noChain registry _ _ _).atKD

/-- **`chainStep` adds a chain only from the `KD` conclusion of the node of the deconstruction
rule it adds, to the premise the unfolded chain ends at** (`chainStepAtBranches`), which the
checker reads as a `KD` premise of the first node at its slot. -/
theorem chainStep_atKD [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsAtKD ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  rename_i a u _ hu
  -- the chain's end is a `KD` premise of the first node at its slot
  obtain ⟨m, hm, hmu⟩ := Option.bind_eq_some_iff.mp hu
  have hmt := mem_nodesAt (List.mem_of_mem_head? hm)
  have hkd := kdPremiseAt_of_premise? hmu
  unfold chainStepAtBranches
  refine AddsAtKD.append ?_ ?_
  · split
    · exact (AddsNoChain.case (by simp)).atKD
    · exact AddsNoChain.nil.atKD
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · rename_i hdec
      obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, fun s' k' u' l' hm' => ?_⟩
          rcases List.mem_cons.mp hm' with hm' | hm'
          · cases hm'
          rcases List.mem_append.mp hm' with hm' | hm'
          · rcases List.mem_append.mp hm' with hm' | hm'
            · exact absurd hm'
                ((noChain_withExploit _ (noChain_stepRecord _ _ _) _).not_mem _ _ _ _)
            · exact absurd hm' ((noChain_unifiedEquations _ _).not_mem _ _ _ _)
          · simp only [List.mem_singleton, Constraint.chain.injEq] at hm'
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm'
            obtain ⟨ρ, hρ⟩ := conclusions_of_isDeconstruction hdec
            exact ⟨⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_append_left _ (node_mem_withExploit_stepRecord _ _ _ _ _)))), ρ,
              by simp [Node.ofSubst, hρ]⟩, m, List.mem_append_right _ hmt, hkd⟩
      · cases hP
    · cases hlr

theorem substitute_atKDKept {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) : AtKDKept ctx cases := by
  have hm : ∀ {X : Ctx Sig}, NoChain X → ChainsAtKD ctx →
      ChainsAtKD (X ++ ctx.map (Constraint.substitute registry.theory x t)) :=
    chainsAtKD_append_map (fun _ _ _ _ _ he => Constraint.substitute_eq_chain he)
      (fun _ _ => ⟨_, rfl, rfl⟩)
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc hctx
    rw [List.mem_singleton.mp hc]
    exact hm noChain_nil hctx
  · intro c hc hctx
    rw [List.mem_singleton.mp hc]
    exact hm (by simp) hctx

theorem normalize_atKDKept {p q : Sig.GTermPattern}
    (h : checkNormalizeReduction registry next ctx p q = some cases) : AtKDKept ctx cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc hctx
    rw [List.mem_singleton.mp hc]
    exact chainsAtKD_append_map (X := []) (fun _ _ _ _ _ he => Constraint.replaceP_eq_chain he)
      (fun _ _ => ⟨_, rfl, rfl⟩) noChain_nil hctx
  · cases h

/-- **The leaves of a source table keep the invariant**, and the entries' goals have no
constraint but formulas, so that a case leaves out none of a leaf's nodes.  The empty table is
so. -/
def TableChainsAtKD (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ ∀ leaf ∈ e.cases, ChainsAtKD leaf

theorem tableSolveActionCases?_atKDKept [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableChainsAtKD table) {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AtKDKept ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · cases hu
      intro c hc hctx
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hgoal, hleaves⟩ := ht e he
      -- a renamed node is no formula, so no constraint of the renamed goal
      have hkeep : ∀ s₀ (n : Node Sig), Constraint.node s₀ n ∈ leaf →
          e.renameAt next u (.node s₀ n) ∈ (leaf.map (e.renameAt next u)).filter
            fun c => !(e.goal.map (e.renameAt next u)).contains c := fun s₀ n hn => by
        refine List.mem_filter.mpr ⟨List.mem_map_of_mem hn, ?_⟩
        have hno : (e.goal.map (e.renameAt next u)).contains
            (e.renameAt next u (.node s₀ n)) = false := by
          rw [Bool.eq_false_iff]
          intro hc
          obtain ⟨g, hg, hge⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
          have hf := List.all_eq_true.mp hgoal g hg
          cases g with
          | formula φ | termCondition _ => simp [SourceEntry.renameAt, Constraint.rename] at hge
          | _ => simp [Constraint.isFormulaOrSort] at hf
        rw [hno]
        rfl
      simp only [SourceEntry.caseAt, Supply.case]
      intro s' k' t' l' hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
        simp only [SourceEntry.renameAt] at hde
        obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_chain hde
        obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := hleaves leaf hleaf s₀ k' t₀ l' hd
        exact ⟨⟨_, List.mem_append_left _ (hkeep s₀ n hn), hk⟩,
          _, List.mem_append_left _ (hkeep t₀ m hm), hl⟩
      · exact (hctx.mono fun _ h => List.mem_append_right _ h) s' k' t' l' hm
    · cases hu
  · cases h

end Checkers

/-! ## Every reduction keeps the invariant -/

/-- **Every case of a reduction keeps the invariant**, over a carrier without a table of variants
and without a group. -/
theorem checkReductionFrom_atKDKept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFrom registry refs next ctx r = some cases) : AtKDKept ctx cases := by
  cases r with
  | producer F => exact .of_adds (producer_noChain registry refs h)
  | producerAt F slot => exact .of_adds (producerAt_noChain registry refs h)
  | substitute x t => exact substitute_atKDKept registry h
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
  | normalize p q => exact normalize_atKDKept registry h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact .of_adds (freshUnique_noChain registry h)
  | openExistsAction φ => exact .of_adds (openExistsAction_noChain h)
  | decomposeFormula φ => exact .of_adds (decomposeFormula_noChain h)
  | rewriteObserved A src dst => exact .of_adds (rewriteObserved_noChain h)
  | rewriteFact F src dst => exact .of_adds (rewriteFact_noChain h)
  | decomposeTermEq l r => exact .of_adds (decomposeTermEq_noChain registry h)
  | openExistsFormula φ => exact .of_adds (openExistsFormula_noChain h)
  | chainUnique A n chain off => exact .of_adds (chainUnique_noChain registry h)
  | splitEq a b => exact .of_adds (splitEq_noChain h)
  | consumerCollide n chain off => exact .of_adds (consumerCollide_noChain registry h)
  | splitAtoms l r => exact .of_adds (splitAtoms_noChain registry h)
  | instantiate φ σ ρ => exact .of_adds (instantiate_noChain registry h)
  | openExistsMsg φ => exact .of_adds (openExistsMsg_noChain h)
  | kuLog t s => exact .of_adds (kuLog_noChain registry h)
  | kuFact t j => exact .of_adds (kuFact_noChain registry h)
  | splitNotBefore i j => exact .of_adds (splitNotBefore_noChain h)
  | nodeEq s t => exact .of_adds (nodeEq_noChain h)
  | solvePremise t l => exact .of_atKD (solvePremise_atKD registry h)
  | edgeUnique e₁ e₂ => exact .of_adds (edgeUnique_noChain h)
  | solveAction s A => exact .of_adds (solveAction_noChain registry h)
  | irreducibleEq l r p q => exact .of_adds (irreducibleEq_noChain registry h)
  | chainStep s k t l => exact .of_atKD (chainStep_atKD registry h)

/-- **Every case of a reduction over the traces the criteria keep keeps the invariant**, with the
conditions of `checkReductionFrom_atKDKept`, where the source table's leaves keep it. -/
theorem checkReductionFromR_atKDKept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (ht : TableChainsAtKD D.table) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    AtKDKept ctx cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact .of_adds (kuUnion_noChain registry h)
      | some x =>
          rw [hi] at h
          cases h
          exact .of_adds (kuImplicit_noChain registry hi)
  | kuUnique t i j => exact .of_adds (kuUnique_noChain registry h)
  | kdUnique t i j => exact .of_adds (kdUnique_noChain registry h)
  | kdBeforeKu t i j => exact .of_adds (kdBeforeKu_noChain registry h)
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact .of_adds (solveAction_noChain registry h)
      | some x =>
          rw [hi] at h
          cases h
          exact tableSolveActionCases?_atKDKept registry ht hi
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_atKDKept registry hv hg refs h

/-! ## The contexts the checker reaches -/

/-- **Every chain of a context the checker reaches runs between positions that carry `KD`**
(`ChainsAtKD`): a node at its start whose rule concludes a `KD` at the chain's conclusion, and a
node at its end whose rule has a `KD` premise at the chain's premise, over a carrier without a
table of variants and without a group, where the seed's chains do and the source table's leaves
keep it.  Every case of a checked reduction keeps it (`checkReductionFromR_atKDKept`). -/
theorem Reached.chainsAtKD {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (hseed : ChainsAtKD ctx₀) (hD : GraphTable D table)
    (ht : TableChainsAtKD table)
    (h : Reached registry refs D ctx₀ ctx) : ChainsAtKD ctx := by
  induction h with
  | seed => exact hseed
  | step _ _ _ _ _ hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      exact checkReductionFromR_atKDKept registry hv hg refs (D.withTable table) ht hcs _ hc ih

end Tamalean.Core.Refutation.Search
