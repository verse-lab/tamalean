import Tamalean.Core.Search.RealizationSound
import Tamalean.Core.Proof.Checker.NodeEqSound

/-!
# Progress at failures of the solved check

What answers some of the ways an open leaf of the search fails the solved check
(`SolvedForm.Failure`), for the progress statement (`SearchReachable.move_of_unsolved`, in
`Completeness.lean`).  Each is read off the condition that reports it (`firstFailure_eq_some`),
the earlier ones passed.

* **Two instances of one rule at one class of slots**, whose parameters the check does not find
  `equated`, have a move (`acceptedMoves_ne_nil_of_twoInstances`).  The instances of a search
  leaf's certificate are its nodes' (`certificateOf_nodes`), so the two are nodes of the leaf; at a
  parameter where the check does not find them `equated` their patterns differ, so `nodeEqMove?`
  proposes `nodeEq` on their slots, among the eager collision moves (the nodes at the two slots
  have one rule: two rules at one slot are closed by the syntactic closer).  Its case adds the
  equation of the two patterns, which the leaf does not have (the condition on equations, which
  the leaf passed, would find it `equated`), so the search takes it, or an earlier collision move;
  none of these supplies data that `acceptedMoves` filters out.
* **A negated equation whose sides the check finds `equated`** is closed by `openContra`, which
  compares them after the same definitions, where the carrier has the open comparison
  (`leafFailure_ne_disequation`).
* **A constraint at a step that none of its class's instances has** is a constraint of the leaf
  itself, not of a node's record (`mem_of_notOfStep`): a premise, a conclusion or a fact in the
  state that a node records is one of its own instance's, a step of its slot's class.
* **A negated action that its slot's class's step logs**, at a slot with a node of its own, is
  closed by `openContra`, where the carrier has the open comparison
  (`openContra_of_negatedLogged`): the node's instance is the class's, parameter by parameter (the
  condition on classes), so the node logs the action, which is observed at the slot as an action
  of one value with it after the definitions (`actionsObserved_of_actionsUnified`, from the
  invariant), and `openContra` compares the two there.
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The condition a failure comes from -/

theorem firstOf_cons_eq_some_iff {α : Type} {t : Unit → Option α} {ts : List (Unit → Option α)}
    {a : α} : firstOf (t :: ts) = some a ↔ t () = some a ∨ (t () = none ∧ firstOf ts = some a) := by
  simp only [firstOf]
  split <;> simp_all

theorem exists_of_firstOf_eq_some {α : Type} :
    ∀ {ts : List (Unit → Option α)} {a : α}, firstOf ts = some a → ∃ t ∈ ts, t () = some a
  | [], _, h => by simp [firstOf] at h
  | t :: ts, a, h => by
      rcases firstOf_cons_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact ⟨t, List.mem_cons_self, h⟩
      · obtain ⟨t', ht', h'⟩ := exists_of_firstOf_eq_some h
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

theorem orElse_eq_some_cases {α : Type} {o : Option α} {g : Unit → Option α} {a : α}
    (h : o.orElse g = some a) : o = some a ∨ (o = none ∧ g () = some a) := by
  cases o with
  | none => exact .inr ⟨rfl, h⟩
  | some b => exact .inl h

theorem equationFailure_eq_some {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {f : Failure Sig} (h : equationFailure registry v ctx = some f) : ∃ g, f = .equations g := by
  unfold equationFailure at h
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, rfl⟩

theorem classFailure_eq_some {registry : GRuleRegistry Sig} {v : View Sig} {f : Failure Sig}
    (h : classFailure registry v = some f) :
    (∃ R R' s t, f = .graph (.twoRules R R' s t)) ∨ ∃ R s t, f = .graph (.twoInstances R s t) := by
  unfold classFailure at h
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨⟨r₁, R₁, s₁, n₁⟩, ⟨r₂, R₂, s₂, n₂⟩⟩, -, hp⟩ := List.exists_of_findSome?_eq_some hg
  simp only at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp
      exact .inl ⟨_, _, _, _, rfl⟩
    · split at hp
      · cases hp
      · cases hp
        exact .inr ⟨_, _, _, rfl⟩

theorem layoutFailure_eq_some {v : View Sig} {ctx : Ctx Sig} {f : Failure Sig}
    (h : layoutFailure v ctx = some f) : ∃ i j, f = .graph (.notBefore i j) := by
  unfold layoutFailure at h
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split at hc
  · split at hc
    · cases hc
    · cases hc
      exact ⟨_, _, rfl⟩
  · cases hc

theorem instanceFailure_eq_some {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    {f : Failure Sig} (h : instanceFailure v ctx cert = some f) :
    (∃ c, f = .graph (.notOfStep c)) ∨ ∃ c, f = .equations (.sort c) := by
  unfold instanceFailure at h
  rcases orElse_eq_some_cases h with h | ⟨-, h⟩
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hc
    split at hc <;> (repeat' split at hc) <;> first
      | (cases hc; done)
      | (cases hc; exact .inl ⟨_, rfl⟩)
  · obtain ⟨⟨_, R, n⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc
      exact .inr ⟨_, rfl⟩

theorem supplyFailure_eq_some {registry : GRuleRegistry Sig} {v : View Sig} {ctx raw : Ctx Sig}
    {f : Failure Sig} (h : supplyFailure registry v ctx raw = some f) :
    ∃ g, f = .goal (.premise g) := by
  unfold supplyFailure at h
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, rfl⟩

theorem actionFailure_eq_some {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {f : Failure Sig} (h : actionFailure registry v ctx = some f) : ∃ g, f = .goal (.action g) := by
  unfold actionFailure at h
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, rfl⟩

theorem explainedFailure_eq_some {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig} {f : Failure Sig}
    (h : explainedFailure registry D v ctx cert = some f) : ∃ g, f = .goal (.attacker g) := by
  unfold explainedFailure at h
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, rfl⟩

theorem formulaFailure_eq_some {registry : GRuleRegistry Sig} {lemmas : List (NNFFormula Sig)}
    {ctx : Ctx Sig} {next : Supply} {f : Failure Sig}
    (h : formulaFailure registry lemmas ctx next = some f) : ∃ g, f = .goal (.formula g) := by
  unfold formulaFailure at h
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, rfl⟩

theorem pairingFailure_eq_some {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Resolved Sig} {f : Failure Sig}
    (h : pairingFailure registry D ctx r = some f) : ∃ g, f = .normalForm g := by
  unfold pairingFailure at h
  split at h
  · cases h
  · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, rfl⟩

theorem mergeFailure_eq_some {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig} {f : Failure Sig}
    (h : mergeFailure registry D v ctx r = some f) : ∃ g, f = .normalForm g := by
  unfold mergeFailure at h
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl⟩

theorem orderFailure_eq_some {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig} {f : Failure Sig}
    (h : orderFailure registry D v ctx r = some f) : ∃ g, f = .normalForm g := by
  unfold orderFailure at h
  split at h
  · cases h
  · obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨g, rfl⟩

/-- **The condition of the solved check a failure comes from**, read on the context as the check
reads it: the first six conditions in their order, each earlier one passed, and of the others the
kind of failure they report. -/
theorem firstFailure_eq_some {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f) :
    equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
        (readCtx ctx) = some f ∨
    (equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
        (readCtx ctx) = none ∧
      (classFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) = some f ∨
      (classFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) = none ∧
        (layoutFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
          some f ∨
        (layoutFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
          none ∧
          (instanceFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
            (cert.withNodes ctx) = some f ∨
          (instanceFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
            (cert.withNodes ctx) = none ∧
            (supplyFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
              (readCtx ctx) ctx = some f ∨
            (supplyFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
              (readCtx ctx) ctx = none ∧
              (actionFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
                (readCtx ctx) = some f ∨
              (∃ g, f = .goal (.attacker g)) ∨ (∃ g, f = .goal (.formula g)) ∨
                (∃ g, f = .normalForm g) ∨ ∃ w, f = .assembly w)))))))))) := by
  unfold firstFailure at h
  dsimp only at h
  rcases firstOf_cons_eq_some_iff.mp h with h | ⟨h0, h⟩
  · exact .inl h
  refine .inr ⟨h0, ?_⟩
  rcases firstOf_cons_eq_some_iff.mp h with h | ⟨h1, h⟩
  · exact .inl h
  refine .inr ⟨h1, ?_⟩
  rcases firstOf_cons_eq_some_iff.mp h with h | ⟨h2, h⟩
  · exact .inl h
  refine .inr ⟨h2, ?_⟩
  rcases firstOf_cons_eq_some_iff.mp h with h | ⟨h3, h⟩
  · exact .inl h
  refine .inr ⟨h3, ?_⟩
  rcases firstOf_cons_eq_some_iff.mp h with h | ⟨h4, h⟩
  · exact .inl h
  refine .inr ⟨h4, ?_⟩
  rcases firstOf_cons_eq_some_iff.mp h with h | ⟨-, h⟩
  · exact .inl h
  refine .inr ?_
  obtain ⟨t, ht, htf⟩ := exists_of_firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact .inl (explainedFailure_eq_some htf)
  · exact .inr (.inl (formulaFailure_eq_some htf))
  · obtain ⟨u, hu, huf⟩ := exists_of_firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact .inr (.inr (.inl (pairingFailure_eq_some huf)))
    · exact .inr (.inr (.inl (mergeFailure_eq_some huf)))
    · exact .inr (.inr (.inl (orderFailure_eq_some huf)))
  · dsimp only at htf
    split at htf
    · cases htf
    · cases htf
      exact .inr (.inr (.inr ⟨_, rfl⟩))

/-- **The failure of an open leaf is its first condition's**, with the certificate its path
gives. -/
theorem firstFailure_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {f : Failure Sig}
    (h : leafFailure registry refs D lemmas l = .ok (some f)) :
    ∃ cert, certificate registry refs l = .ok cert ∧
      firstFailure registry D lemmas l.ctx cert l.next = some f := by
  unfold leafFailure at h
  cases hc : certificate registry refs l with
  | error e => rw [hc] at h; cases h
  | ok cert =>
      rw [hc] at h
      simp only [Except.map, Except.ok.injEq] at h
      exact ⟨cert, rfl, h⟩

/-! ## The expansion -/

/-- No constraint of an expansion is a node. -/
theorem isNode_of_mem_expand {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx ctx) :
    c.isNode = false := by
  simp only [readCtx, Ctx.expand] at hc
  split at hc
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hc
    cases d with
    | node s n =>
        simp only [Constraint.expandOne, Node.record, List.mem_cons, List.mem_append,
          List.mem_flatMap, List.mem_map] at hd
        rcases hd with rfl | ⟨F, -, hF⟩ | ⟨F, -, rfl⟩
        · rfl
        · cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil,
            or_false] at hF <;> rcases hF with rfl | rfl <;> rfl
        · rfl
    | edge s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | chain s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
    | conclusionAt _ _ | irreducible _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

/-- The expansion of an expansion is itself. -/
theorem readCtx_idem (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_of_mem_expand hc

/-! ## Two instances of one rule at one class of slots -/

theorem TimeMetaId.eq_of_val_eq : ∀ {a b : TimeMetaId}, a.val = b.val → a = b
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- **No two rules at one slot of an open leaf**: the syntactic closer reads them. -/
theorem rule_eq_of_leafCloses {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hopen : leafCloses registry ctx = false) {R R' : GLawfulProtocolRule Sig} {s : TimeMetaId}
    (h : Constraint.ruleAt R s ∈ readCtx ctx) (h' : Constraint.ruleAt R' s ∈ readCtx ctx) :
    R = R' := by
  apply Classical.byContradiction
  intro hne
  have hc : checkCloserF registry.theory.freshSafe (readCtx ctx) .contra
      registry.theory.constructorStructural = true := by
    unfold checkCloserF
    simp only [Bool.or_eq_true]
    left; left; left; left; right
    exact List.any_eq_true.mpr ⟨_, h, List.any_eq_true.mpr ⟨_, h',
      decide_eq_true ⟨rfl, Ne.symm hne⟩⟩⟩
  have : leafCloses registry ctx = true := by
    unfold leafCloses
    simp [hc]
  rw [hopen] at this
  cases this

/-- Two slots, in the order of their numbers, each with a rule in the expansion, of one class of
its slot equations, are a pair of instances of one step. -/
theorem mem_identifiedInstances_of_lt {X : Ctx Sig} {R R' : GLawfulProtocolRule Sig}
    {s t : TimeMetaId} (hs : Constraint.ruleAt R s ∈ readCtx X)
    (ht : Constraint.ruleAt R' t ∈ readCtx X) (hlt : s.val < t.val)
    (hcls : classRep (slotClasses (readCtx X)) s.val =
      classRep (slotClasses (readCtx X)) t.val) :
    (s, t) ∈ identifiedInstances X := by
  have hst : s ≠ t := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  unfold identifiedInstances
  dsimp only
  split
  · rename_i hlen
    have h2 : ∀ {l : List TimeMetaId}, s ∈ l → t ∈ l → 2 ≤ l.length := by
      intro l hsl htl
      match l, hsl, htl with
      | [_], hsl, htl =>
          simp only [List.mem_singleton] at hsl htl
          exact absurd (hsl.trans htl.symm) hst
      | _ :: _ :: _, _, _ => simp
    exact absurd hlen (Nat.not_lt.mpr (h2 (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)
      (List.mem_filterMap.mpr ⟨_, ht, rfl⟩)))
  · generalize slotClasses (readCtx X) = cls at hcls ⊢
    cases cls with
    | nil =>
      simp only [classRep, List.find?_nil, Option.map_none, Option.getD_none] at hcls
      omega
    | cons c cs =>
      dsimp only
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨s,
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hs, rfl⟩),
        List.mem_filterMap.mpr ⟨t, List.mem_eraseDups.mpr
          (List.mem_filterMap.mpr ⟨_, ht, rfl⟩), ?_⟩⟩))
      simp [hlt, hcls]

/-- A slot at which the expansion records a rule twice, once in each of two parts, is a pair of
instances of one step with itself. -/
theorem mem_identifiedInstances_self {X : Ctx Sig} {s : TimeMetaId}
    {R R' : GLawfulProtocolRule Sig} {Y Z : Ctx Sig} (hYZ : readCtx X = Y ++ Z)
    (hY : Constraint.ruleAt R s ∈ Y) (hZ : Constraint.ruleAt R' s ∈ Z) :
    (s, s) ∈ identifiedInstances X := by
  let f : Constraint Sig → Option TimeMetaId := fun c => match c with
    | .ruleAt _ s => some s
    | _ => none
  have hcount : 2 ≤ ((readCtx X).filterMap f).count s := by
    rw [hYZ, List.filterMap_append, List.count_append]
    have h₁ : 0 < (Y.filterMap f).count s :=
      List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨_, hY, rfl⟩)
    have h₂ : 0 < (Z.filterMap f).count s :=
      List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨_, hZ, rfl⟩)
    omega
  have hlen : 2 ≤ ((readCtx X).filterMap f).length :=
    Nat.le_trans hcount (List.count_le_length)
  have hs : s ∈ (readCtx X).filterMap f :=
    List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) hcount)
  have htwice : (s, s) ∈ ((((readCtx X).filterMap f).eraseDups).filter
      fun u => 1 < ((readCtx X).filterMap f).count u).map fun u => (u, u) :=
    List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hs,
      decide_eq_true (Nat.lt_of_lt_of_le (by decide) hcount)⟩, rfl⟩
  unfold identifiedInstances
  dsimp only
  split
  · rename_i h
    exact absurd h (Nat.not_lt.mpr hlen)
  · split
    · exact htwice
    · exact List.mem_append_left _ htwice

/-- Two slots of a pair of instances of one step are one slot, or two of one class. -/
theorem sameClass_of_mem_identifiedInstances {X : Ctx Sig} {s t : TimeMetaId}
    (h : (s, t) ∈ identifiedInstances X) :
    s = t ∨ classRep (slotClasses (readCtx X)) s.val =
      classRep (slotClasses (readCtx X)) t.val := by
  unfold identifiedInstances at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · obtain ⟨u, -, hu⟩ := List.mem_map.mp h
      cases hu
      exact .inl rfl
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨u, -, hu⟩ := List.mem_map.mp h
        cases hu
        exact .inl rfl
      · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp h
        obtain ⟨v, -, hv⟩ := List.mem_filterMap.mp hu
        split at hv
        · rename_i hc
          cases hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          exact .inr hc.2
        · cases hv

/-- Two members of a list, that are two, are one in a part of it and the other in the rest. -/
theorem exists_split_of_ne {α : Type} {x y : α} :
    ∀ {L : List α}, x ∈ L → y ∈ L → x ≠ y →
      ∃ X Y, L = X ++ Y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (y ∈ X ∧ x ∈ Y))
  | [], hx, _, _ => by cases hx
  | z :: L, hx, hy, hne => by
      rcases List.mem_cons.mp hx with hxz | hx'
      · subst hxz
        exact ⟨[x], L, rfl, .inl ⟨List.mem_singleton_self _,
          (List.mem_cons.mp hy).resolve_left fun h => hne h.symm⟩⟩
      rcases List.mem_cons.mp hy with hyz | hy'
      · subst hyz
        exact ⟨[y], L, rfl, .inr ⟨List.mem_singleton_self _, hx'⟩⟩
      obtain ⟨X, Y, rfl, h⟩ := exists_split_of_ne hx' hy' hne
      exact ⟨z :: X, Y, rfl, h.imp (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)
        (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)⟩

/-- A node's record names its rule at its slot. -/
theorem ruleAt_mem_flatMap_expandOne {X : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node s n ∈ X) : Constraint.ruleAt n.rule s ∈ X.flatMap Constraint.expandOne :=
  List.mem_flatMap.mpr ⟨_, h, by simp [Constraint.expandOne, Node.record]⟩

/-- **`nodeEqMove?` proposes `nodeEq`** on two slots whose pairs of nodes have one rule each, where
a pair has patterns at a parameter that the definitions do not equate. -/
theorem nodeEqMove?_eq_some {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {s t : TimeMetaId} {a b : Checker.Node Sig}
    {x : TermMetaId} (hab : (a, b) ∈ nodePairs ctx s t)
    (hrule : ∀ p ∈ nodePairs ctx s t, p.1.rule = p.2.rule) (hx : x ∈ a.rule.rule.params)
    (hne : equated registry defs (defs.length + 1) (a.σ x) (b.σ x) = false) :
    nodeEqMove? registry ctx defs s t = some (.nodeEq s t) := by
  have hdiff : a.σ x ≠ b.σ x := fun h => by
    rw [h] at hne
    simp [equated] at hne
  unfold nodeEqMove?
  cases hps : nodePairs ctx s t with
  | nil => rw [hps] at hab; cases hab
  | cons p ps =>
      rw [hps] at hab hrule
      dsimp only
      rw [ite_eq_left]
      rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨fun q hq => decide_eq_true (hrule q hq), (a, b), hab, ?_⟩
      rw [List.any_eq_true]
      refine ⟨(a.σ x, b.σ x), List.mem_filterMap.mpr ⟨x, hx, by simp [hdiff]⟩, ?_⟩
      simp [hne]

/-- `nodeEq` on a pair of instances of one step that `nodeEqMove?` proposes is an instance
move. -/
theorem nodeEq_mem_nodeEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {s t : TimeMetaId}
    (hpair : (s, t) ∈ identifiedInstances (readCtx ctx))
    (hm : nodeEqMove? registry ctx (ctxDefs registry.theory (readCtx ctx)) s t =
      some (.nodeEq s t)) :
    Reduction.nodeEq s t ∈ nodeEqMoves registry ctx := by
  unfold nodeEqMoves
  dsimp only
  cases hi : identifiedInstances (readCtx ctx) with
  | nil => rw [hi] at hpair; cases hpair
  | cons q qs =>
      dsimp only
      rw [← hi]
      exact List.mem_filterMap.mpr ⟨(s, t), hpair, hm⟩

/-- **The checker's `nodeEq` on a pair of instances of one step**, with nodes of one rule at each
pair: one case, which adds the equations of their parameters; where one of them is not in the
expansion yet, the collision tier takes it, with progress, or its case closes. -/
theorem collisionCases_nodeEq {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {s t : TimeMetaId} {a b : Checker.Node Sig} {x : TermMetaId}
    (hcls : s = t ∨ classRep (slotClasses ctx) s.val = classRep (slotClasses ctx) t.val)
    (hab : (a, b) ∈ nodePairs ctx s t) (hrule : ∀ p ∈ nodePairs ctx s t, p.1.rule = p.2.rule)
    (hx : x ∈ a.rule.rule.params) (hdiff : a.σ x ≠ b.σ x)
    (hnew : Constraint.eqTerm (a.σ x) (b.σ x) ∉ readCtx ctx) :
    ∃ cases, collisionCases registry refs D next ctx (.nodeEq s t) (readCtx ctx) = some cases := by
  obtain ⟨c, hck, E, hE, hk⟩ : ∃ c : Supply × Ctx Sig,
      checkReductionFromR registry refs D next ctx (.nodeEq s t) = some [c] ∧
        ∃ E, c.2 = E ++ ctx ∧ Constraint.eqTerm (a.σ x) (b.σ x) ∈ E := by
    show ∃ c, checkNodeEqReduction next ctx s t = some [c] ∧ _
    unfold checkNodeEqReduction
    rw [ite_eq_left (by rcases hcls with h | h <;> simp [h])]
    cases hps : nodePairs ctx s t with
    | nil => rw [hps] at hab; cases hab
    | cons p ps =>
        rw [hps] at hab hrule
        dsimp only
        unfold nodeEqBranches
        rw [ite_eq_left (List.all_eq_true.mpr fun q hq => decide_eq_true (hrule q hq))]
        refine ⟨_, rfl, _, rfl, List.mem_map.mpr ⟨(a.σ x, b.σ x), List.mem_eraseDups.mpr
          (List.mem_flatMap.mpr ⟨(a, b), hab, List.mem_filterMap.mpr ⟨x, hx, by simp [hdiff]⟩⟩),
          rfl⟩⟩
  have hprog : progresses ctx [c] (readCtx ctx) = true := by
    simp only [progresses, List.any_cons, List.any_nil, Bool.or_false, hE, List.length_append,
      Nat.add_sub_cancel, List.take_left', List.any_eq_true]
    have hnode : (Constraint.eqTerm (a.σ x) (b.σ x) : Constraint Sig).isNode = false := rfl
    exact ⟨_, hk, by simp [hnode, hnew]⟩
  unfold collisionCases prunedCasesR
  simp only [hck, Option.map_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hp : prunedCase registry c.2
  · simp [hp, hprog]
  · simp [hp]

/-- A move a substitution proposes supplies no data. -/
theorem dataConstructorOnly_of_substitutionMove? {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (h : substitutionMove? registry D ctx next = some m) :
    m.1.dataConstructorOnly = true := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · split at hx
    · cases hx
    · cases hx
      rfl
  · cases hx

/-- A rewriting into a normal form the search proposes has data that apply no destructor. -/
theorem dataConstructorOnly_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : normalizationMove? registry ctx memo next = some m) : m.1.dataConstructorOnly = true := by
  unfold normalizationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  · cases hp
  rename_i hcond
  split at hp
  · split at hp
    · cases hp
    · cases hp
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hcond
      simpa using hcond.2
  · cases hp

theorem exists_of_ite_map_eq_some {α β : Type} {c : Prop} [Decidable c] {o : Option α}
    {g : α → β} {y : β} (h : (if c then o.map g else none) = some y) : ∃ z, g z = y := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.mp h
    exact ⟨z, hz⟩
  · simp only [hc, ↓reduceIte, reduceCtorEq] at h

theorem mem_of_mem_dedupFirstAux {α β : Type} [BEq α] {x : α × β} :
    ∀ {seen : List α} {l : List (α × β)}, x ∈ dedupFirstAux seen l → x ∈ l
  | _, [], h => by simp [dedupFirstAux] at h
  | seen, (a, b) :: rest, h => by
      simp only [dedupFirstAux] at h
      split at h
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirstAux h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirstAux h)

/-- **The collision moves supply no data**: none is an instance or a rewriting. -/
theorem dataConstructorOnly_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.dataConstructorOnly = true := by
  simp only [collisionMoves, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨⟨n, members⟩, -, h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at h
      rcases h with ⟨_, -, rfl⟩ | rfl <;> rfl
    · split at h
      · simp only [List.mem_singleton] at h
        subst h
        rfl
      · cases h
  · simp only [chainUniqueMoves, List.mem_filterMap] at h
    obtain ⟨A, -, hA⟩ := h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hA
    rfl
  · unfold consumerCollideMoves at h
    split at h
    · cases h
    · dsimp only at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨F, s⟩, -, hF⟩ := List.mem_filterMap.mp (mem_of_mem_dedupFirstAux hy)
      dsimp only at hF
      obtain ⟨⟨_, _⟩, rfl⟩ := exists_of_ite_map_eq_some hF
      rfl
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨⟨s, t⟩, -, hst⟩ := List.mem_filterMap.mp h
      unfold nodeEqMove? at hst
      split at hst
      · cases hst
      · split at hst
        · cases hst
          rfl
        · cases hst
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · obtain ⟨_, -, he⟩ := List.mem_filterMap.mp h
      split at he
      · split at he
        · cases he
        · cases he
          rfl
      · split at he
        · cases he
          rfl
        · cases he

/-- **A collision move the search takes is a move**: `acceptedMoves` takes the first collision
move it accepts, alone, where no substitution and no rewriting into a normal form comes first, and
none of these supplies data. -/
theorem acceptedMoves_ne_nil_of_collision {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hr : r ∈ collisionMoves registry ctx next D.eagerSubstitution)
    (hc : collisionCases registry refs D next ctx r (readCtx ctx) = some cases) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  unfold acceptedMoves rankedMoves
  split
  · rename_i m hm
    simp [dataConstructorOnly_of_substitutionMove? hm]
  split
  · rename_i m hm
    simp [dataConstructorOnly_of_normalizationMove? hm]
  dsimp only
  split
  · rename_i m hm
    obtain ⟨r', hr', hm'⟩ := List.exists_of_findSome?_eq_some hm
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hm'
    simp [dataConstructorOnly_of_mem_collisionMoves hr']
  · rename_i hm
    exact absurd (List.findSome?_eq_none_iff.mp hm r hr) (by simp [hc])

/-- **Two nodes of a pair of instances of one step, of one rule, whose patterns at a parameter
the leaf's definitions do not equate, give a move**: `nodeEq` on their slots, which the eager
collision tier proposes (the nodes at the two slots have one rule: two rules at one slot are
closed); its case adds the equation of the two patterns, which the leaf does not have, since it
passed the condition on equations. -/
theorem acceptedMoves_ne_nil_of_nodes {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {cert : Certificate Sig} {u w : TimeMetaId} {a b : Checker.Node Sig} {x : TermMetaId}
    (hopen : leafCloses registry l.ctx = false)
    (heq : equationFailure registry (View.of registry (readCtx l.ctx) cert) (readCtx l.ctx) = none)
    (hpair : (u, w) ∈ identifiedInstances (readCtx l.ctx)) (hab : (a, b) ∈ nodePairs l.ctx u w)
    (hR : a.rule = b.rule) (hx : x ∈ a.rule.rule.params)
    (hne : equated registry (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (a.σ x) (b.σ x) = false) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  have hcls := sameClass_of_mem_identifiedInstances hpair
  rw [readCtx_idem, slotClasses_readCtx] at hcls
  -- the nodes of a pair are at its two slots
  have hat : ∀ p ∈ nodePairs l.ctx u w,
      Constraint.node u p.1 ∈ l.ctx ∧ Constraint.node w p.2 ∈ l.ctx := fun p hp => by
    have := instancePairs_mem (fun h => by rw [of_decide_eq_true h]) hp
    exact ⟨mem_nodesAt this.1, mem_nodesAt this.2⟩
  obtain ⟨ha, hb⟩ := hat _ hab
  have hrule : ∀ p ∈ nodePairs l.ctx u w, p.1.rule = p.2.rule := fun p hp => by
    obtain ⟨h₁, h₂⟩ := hat p hp
    rw [rule_eq_of_leafCloses hopen (ruleAt_mem_readCtx h₁) (ruleAt_mem_readCtx ha),
      rule_eq_of_leafCloses hopen (ruleAt_mem_readCtx h₂) (ruleAt_mem_readCtx hb), hR]
  have hdiff : a.σ x ≠ b.σ x := fun h => by
    rw [h] at hne
    simp [equated] at hne
  have hnew : Constraint.eqTerm (a.σ x) (b.σ x) ∉ readCtx l.ctx := fun h => by
    have := equated_of_equationFailure heq h
    rw [show (View.of registry (readCtx l.ctx) cert).defs =
      ctxDefs registry.theory (readCtx l.ctx) from rfl, hne] at this
    cases this
  have hmove := nodeEqMove?_eq_some hab hrule hx hne
  have hmem := nodeEq_mem_nodeEqMoves hpair hmove
  obtain ⟨cases, hc⟩ := collisionCases_nodeEq (refs := refs) (D := D) (next := l.next) hcls hab
    hrule hx hdiff hnew
  exact acceptedMoves_ne_nil_of_collision
    (by simp only [collisionMoves, List.mem_append, hmem, true_or, or_true]) hc

/-- **Two instances the check reads at one class, of one rule**, as it reports them: two steps of
the view in one class, of one rule, at which `sameInstance` fails. -/
theorem classFailure_twoInstances {registry : GRuleRegistry Sig} {v : View Sig}
    {R : GLawfulProtocolRule Sig} {s t : TimeMetaId}
    (h : classFailure registry v = some (.graph (.twoInstances R s t))) :
    ∃ e₁ e₂, (e₁, e₂) ∈ unorderedPairs v.steps ∧ e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧
      sameInstance registry v e₁.2.1 e₁.2.2.2 e₂.2.2.2 = false := by
  unfold classFailure at h
  obtain ⟨g, hg, hgf⟩ := Option.map_eq_some_iff.mp h
  cases hgf
  obtain ⟨⟨⟨r₁, R₁, s₁, n₁⟩, ⟨r₂, R₂, s₂, n₂⟩⟩, hp, hpf⟩ := List.exists_of_findSome?_eq_some hg
  simp only at hpf
  split at hpf
  · cases hpf
  rename_i hr
  split at hpf
  · cases hpf
  rename_i hR
  split at hpf
  · cases hpf
  rename_i hsame
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr
  simp only [ne_eq, Decidable.not_not] at hR
  exact ⟨_, _, hp, hr, hR, by simpa using hsame⟩

/-- Two instances of one rule are reported by the condition on classes and instances, after the
condition on equations. -/
theorem classFailure_of_twoInstances {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {R : GLawfulProtocolRule Sig} {s t : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next = some (.graph (.twoInstances R s t))) :
    equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
        (readCtx ctx) = none ∧
      classFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) =
        some (.graph (.twoInstances R s t)) := by
  rcases firstFailure_eq_some h with h | ⟨h0, h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h | h⟩⟩⟩⟩⟩
  · obtain ⟨_, h⟩ := equationFailure_eq_some h; cases h
  · exact ⟨h0, h⟩
  · obtain ⟨_, _, h⟩ := layoutFailure_eq_some h; cases h
  · rcases instanceFailure_eq_some h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · obtain ⟨_, h⟩ := supplyFailure_eq_some h; cases h
  · obtain ⟨_, h⟩ := actionFailure_eq_some h; cases h
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- **Two instances of one rule at one class of slots, whose parameters the check does not find
`equated`, have a move.**  The instances of a search leaf's certificate are its nodes'
(`certificateOf_nodes`); at the parameter where the check does not find the two `equated`, their
patterns differ, and the two nodes are a pair of instances of one step: at one slot, recorded
twice, or at two of one class, in the order of their numbers.  So `nodeEq` on them is a move
(`acceptedMoves_ne_nil_of_nodes`). -/
theorem acceptedMoves_ne_nil_of_twoInstances {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {R : GLawfulProtocolRule Sig}
    {s t : TimeMetaId} (hopen : leafCloses registry l.ctx = false)
    (hf : leafFailure registry refs D lemmas l = .ok (some (.graph (.twoInstances R s t)))) :
    acceptedMoves registry refs D l.ctx l.memo l.next ≠ [] := by
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
  have hcert : cert.nodes = [] := certificateOf_nodes hc
  obtain ⟨heq, hcl⟩ := classFailure_of_twoInstances hff
  obtain ⟨⟨r₁, R₁, s₁, n₁⟩, ⟨r₂, R₂, s₂, n₂⟩, hp, hr, hR, hsame⟩ := classFailure_twoInstances hcl
  simp only at hr hR hsame
  obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
  obtain ⟨hn₁, hR₁, hs₁, hr₁⟩ := View.mem_nodes_of_mem_steps h₁
  obtain ⟨hn₂, hR₂, hs₂, hr₂⟩ := View.mem_nodes_of_mem_steps h₂
  simp only at hn₁ hR₁ hs₁ hr₁ hn₂ hR₂ hs₂ hr₂
  subst hR₁ hR₂ hs₁ hs₂ hr₁ hr₂
  obtain ⟨Na, hNa, ha⟩ := withNodes_node hcert hn₁
  obtain ⟨Nb, hNb, hb⟩ := withNodes_node hcert hn₂
  -- the parameter at which the check does not find the two `equated`
  simp only [sameInstance, List.all_eq_false] at hsame
  obtain ⟨x, hx, hne⟩ := hsame
  have hRa : n₁.rule = Na.rule := by rw [ha]
  have hRb : n₂.rule = Nb.rule := by rw [hb]
  have hRab : Na.rule = Nb.rule := hRa.symm.trans (hR.trans hRb)
  rw [hRa] at hx
  have hxa : n₁.inst x = Na.σ x := by rw [ha]; exact inst_of_paramPatterns hx
  have hxb : n₂.inst x = Nb.σ x := by rw [hb]; exact inst_of_paramPatterns (hRab ▸ hx)
  rw [hxa, hxb] at hne
  replace hne : equated registry (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (Na.σ x) (Nb.σ x) = false :=
    Bool.eq_false_of_ne_true hne
  have hne' : equated registry (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (Nb.σ x) (Na.σ x) = false := by
    cases h : equated registry (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (Nb.σ x) (Na.σ x)
    · rfl
    · rw [equated_comm h] at hne; cases hne
  have hcls : classRep (slotClasses (readCtx l.ctx)) n₁.slot.val =
      classRep (slotClasses (readCtx l.ctx)) n₂.slot.val := hr
  have hra := ruleAt_mem_readCtx hNa
  have hrb := ruleAt_mem_readCtx hNb
  have hxb' : x ∈ Nb.rule.rule.params := hRab ▸ hx
  by_cases hst : n₁.slot = n₂.slot
  · -- one slot, with two nodes of one rule: the slot is a pair with itself
    rw [← hst] at hNb hrb
    have hNab : Na ≠ Nb := fun h => by
      subst h
      simp [equated] at hne
    have hcne : Constraint.node n₁.slot Na ≠ Constraint.node n₁.slot Nb := fun h => by
      cases h
      exact hNab rfl
    obtain ⟨Y, Z, hYZ, hsplit⟩ := exists_split_of_ne hNa hNb hcne
    have hexp : readCtx (readCtx l.ctx) = Y.flatMap Constraint.expandOne ++
        Z.flatMap Constraint.expandOne := by
      rw [readCtx_idem, readCtx_eq_flatMap hNa, hYZ, List.flatMap_append]
    have hpair : (n₁.slot, n₁.slot) ∈ identifiedInstances (readCtx l.ctx) := by
      rcases hsplit with ⟨hY, hZ⟩ | ⟨hY, hZ⟩
      · exact mem_identifiedInstances_self hexp (ruleAt_mem_flatMap_expandOne hY)
          (ruleAt_mem_flatMap_expandOne hZ)
      · exact mem_identifiedInstances_self hexp (ruleAt_mem_flatMap_expandOne hY)
          (ruleAt_mem_flatMap_expandOne hZ)
    have hmem : ∀ N, Constraint.node n₁.slot N ∈ l.ctx → N ∈ nodesAt l.ctx n₁.slot := fun N hN =>
      List.mem_filterMap.mpr ⟨_, hN, by simp⟩
    rcases mem_unorderedPairs_of_ne (hmem _ hNa) (hmem _ hNb) hNab with hab | hab
    · exact acceptedMoves_ne_nil_of_nodes hopen heq hpair
        (by simpa [nodePairs, instancePairs] using hab) hRab hx hne
    · exact acceptedMoves_ne_nil_of_nodes hopen heq hpair
        (by simpa [nodePairs, instancePairs] using hab) hRab.symm hxb' hne'
  · -- two slots of one class: the pair in the order of their numbers
    have hval : n₁.slot.val ≠ n₂.slot.val := fun h => hst (TimeMetaId.eq_of_val_eq h)
    have hnp : ∀ {u w : TimeMetaId} {A B : Checker.Node Sig}, u ≠ w →
        Constraint.node u A ∈ l.ctx → Constraint.node w B ∈ l.ctx → (A, B) ∈ nodePairs l.ctx u w :=
      fun huw hA hB => by
        simp only [nodePairs, instancePairs, decide_eq_false huw, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_flatMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hA, by simp⟩,
          List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hB, by simp⟩, rfl⟩⟩
    rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
    · have hpair := mem_identifiedInstances_of_lt (X := readCtx l.ctx)
        (by rw [readCtx_idem]; exact hra) (by rw [readCtx_idem]; exact hrb) hlt
        (by rw [readCtx_idem]; exact hcls)
      exact acceptedMoves_ne_nil_of_nodes hopen heq hpair (hnp hst hNa hNb) hRab hx hne
    · have hpair := mem_identifiedInstances_of_lt (X := readCtx l.ctx)
        (by rw [readCtx_idem]; exact hrb) (by rw [readCtx_idem]; exact hra) hlt
        (by rw [readCtx_idem]; exact hcls.symm)
      exact acceptedMoves_ne_nil_of_nodes hopen heq hpair (hnp (Ne.symm hst) hNb hNa) hRab.symm
        hxb' hne'

/-! ## A negated equation whose sides are equated -/

/-- A negated equation is reported by the condition on equations only. -/
theorem equationFailure_of_disequation {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {a b : Sig.GTermPattern}
    (h : firstFailure registry D lemmas ctx cert next = some (.equations (.disequation a b))) :
    equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
      some (.equations (.disequation a b)) := by
  rcases firstFailure_eq_some h with h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h | h⟩⟩⟩⟩⟩
  · exact h
  · rcases classFailure_eq_some h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · obtain ⟨_, _, h⟩ := layoutFailure_eq_some h; cases h
  · rcases instanceFailure_eq_some h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · obtain ⟨_, h⟩ := supplyFailure_eq_some h; cases h
  · obtain ⟨_, h⟩ := actionFailure_eq_some h; cases h
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- The sides of an equation `equated` reads as one are equal open terms after the definitions. -/
theorem openEq_of_equated {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {k : Nat} {a b : Sig.GTermPattern}
    (h : equated registry defs k a b = true) :
    openEq registry.theory (resolveN defs k a) (resolveN defs k b) = true := by
  unfold equated at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · rw [h]
    simp [openEq]
  · exact h

/-- **A negated equation whose sides the check finds `equated` is closed by `openContra`**, which
compares them after the same definitions, where the carrier has the open comparison. -/
theorem openContra_of_disequation {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {a b : Sig.GTermPattern}
    (h : equationFailure registry (View.of registry ctx cert) ctx =
      some (.equations (.disequation a b)))
    (hgate : registry.theory.openSubst = true) : openContra registry ctx = true := by
  unfold equationFailure at h
  obtain ⟨g, hg, hgf⟩ := Option.map_eq_some_iff.mp h
  cases hgf
  obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some hg
  split at hcf
  · split at hcf <;> cases hcf
  · rename_i l r
    split at hcf
    · rename_i heq
      cases hcf
      have hneq : (a, b) ∈ negEqs ctx := List.mem_filterMap.mpr ⟨_, hc, rfl⟩
      unfold openContra
      simp only [openCandidates, hgate, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff]
      refine ⟨.inr (List.ne_nil_of_mem hneq), ?_⟩
      unfold openContraWith
      simp only [Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨(a, b), hneq, openEq_of_equated heq⟩
    · cases hcf
  · split at hcf <;> cases hcf
  · dsimp only at hcf
    split at hcf <;> cases hcf
  · cases hcf

/-- **No open leaf has a negated equation whose sides the check finds `equated`**, where the
carrier has the open comparison: `openContra`, which the leaf test runs on the expansion, closes
it (`openContra_of_disequation`). -/
theorem leafFailure_ne_disequation {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} (hopen : leafCloses registry l.ctx = false)
    (hgate : registry.theory.openSubst = true) (a b : Sig.GTermPattern) :
    leafFailure registry refs D lemmas l ≠ .ok (some (.equations (.disequation a b))) := by
  intro hf
  obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
  have ho := openContra_of_disequation (equationFailure_of_disequation hff) hgate
  have : leafCloses registry l.ctx = true := by
    unfold leafCloses
    simp [ho]
  rw [hopen] at this
  cases this

/-! ## A constraint at a step that none of its class's instances has -/

/-- A constraint at a step that none of its class's instances has is reported by the condition
on the steps' instances. -/
theorem instanceFailure_of_notOfStep {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {c : Constraint Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.graph (.notOfStep c))) :
    instanceFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
      (cert.withNodes ctx) = some (.graph (.notOfStep c)) := by
  rcases firstFailure_eq_some h with h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h | h⟩⟩⟩⟩⟩
  · obtain ⟨_, h⟩ := equationFailure_eq_some h; cases h
  · rcases classFailure_eq_some h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · obtain ⟨_, _, h⟩ := layoutFailure_eq_some h; cases h
  · exact h
  · obtain ⟨_, h⟩ := supplyFailure_eq_some h; cases h
  · obtain ⟨_, h⟩ := actionFailure_eq_some h; cases h
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- **A node's instance is a step of its slot's class**, in the view the check reads. -/
theorem mem_stepsAt_of_node {registry : GRuleRegistry Sig} {X : Ctx Sig} {cert : Certificate Sig}
    {u : TimeMetaId} {N : Checker.Node Sig} (hN : Constraint.node u N ∈ X) :
    (N.rule, (⟨u, N.rule, paramPatterns N.rule N.σ⟩ : Node Sig)) ∈
      (View.of registry (readCtx X) (cert.withNodes X)).stepsAt u := by
  have hs := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hN)
  simp only [View.stepsAt, List.mem_filterMap]
  exact ⟨_, hs, by simp [View.rep, View.of]⟩

/-- **A slot with a node has a step** in the view the check reads. -/
theorem stepAt_isSome_of_node {registry : GRuleRegistry Sig} {X : Ctx Sig}
    {cert : Certificate Sig} {u : TimeMetaId} {N : Checker.Node Sig}
    (hN : Constraint.node u N ∈ X) :
    ((View.of registry (readCtx X) (cert.withNodes X)).stepAt u).isSome = true := by
  have hs := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hN)
  simp only [View.stepAt, Option.isSome_map, List.find?_isSome]
  exact ⟨_, hs, by simp [View.rep, View.of]⟩

/-- A premise of a node's rule, under the node's substitution, is one of the premises of the
node's instance the check reads. -/
theorem premises_contains_of_node {registry : GRuleRegistry Sig} {X : Ctx Sig}
    {cert : Certificate Sig} {u : TimeMetaId} {N : Checker.Node Sig} {P : GFactPattern Sig}
    (hP : P ∈ N.rule.rule.premises) :
    ((View.of registry (readCtx X) (cert.withNodes X)).premises N.rule
      ⟨u, N.rule, paramPatterns N.rule N.σ⟩).contains
        ((View.of registry (readCtx X) (cert.withNodes X)).resFact (P.subst N.σ)) = true := by
  rw [List.contains_iff_mem]
  refine List.mem_map.mpr ⟨P, hP, ?_⟩
  rw [GFactPattern.subst_congr P fun m hm =>
    inst_of_paramPatterns (Node.mem_params_of_premise (n := N) hP m hm)]

/-- A conclusion of a node's rule, under the node's substitution, is one of the conclusions of
the node's instance the check reads. -/
theorem conclusions_contains_of_node {registry : GRuleRegistry Sig} {X : Ctx Sig}
    {cert : Certificate Sig} {u : TimeMetaId} {N : Checker.Node Sig} {P : GFactPattern Sig}
    (hP : P ∈ N.rule.rule.conclusions) :
    ((View.of registry (readCtx X) (cert.withNodes X)).conclusions N.rule
      ⟨u, N.rule, paramPatterns N.rule N.σ⟩).contains
        ((View.of registry (readCtx X) (cert.withNodes X)).resFact (P.subst N.σ)) = true := by
  rw [List.contains_iff_mem]
  refine List.mem_map.mpr ⟨P, hP, ?_⟩
  rw [GFactPattern.subst_congr P fun m hm =>
    inst_of_paramPatterns (Node.mem_params_of_conclusion (n := N) hP m hm)]

/-- **A constraint at a step that none of its class's instances has is one of the leaf itself**,
not of a node's record: a premise, a conclusion or a fact in the state that a node records is
one of its own instance's, which is a step of its slot's class (`mem_stepsAt_of_node`). -/
theorem mem_of_notOfStep {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {c : Constraint Sig}
    (hf : leafFailure registry refs D lemmas l = .ok (some (.graph (.notOfStep c)))) :
    c ∈ l.ctx := by
  obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
  have hi := instanceFailure_of_notOfStep hff
  unfold instanceFailure at hi
  rcases orElse_eq_some_cases hi with h | ⟨-, h⟩
  swap
  · -- the side conditions of a step report a sort
    obtain ⟨⟨_, R, n⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c', -, hc'⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hc'
    split at hc' <;> cases hc'
  obtain ⟨d, hd, hdv⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hdv
  have hdc : c = d := by
    split at hdv <;> (repeat' split at hdv) <;> first
      | (cases hdv; done)
      | (cases hdv; rfl)
  subst hdc
  rcases Ctx.mem_expand hd with hd' | ⟨u, N, hN, hrec⟩ | ⟨s, k, t, i, -, rfl⟩
  · exact hd'
  · exfalso
    have hstep := mem_stepsAt_of_node (registry := registry) (cert := cert) hN
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp
      (stepAt_isSome_of_node (registry := registry) (cert := cert) hN)
    simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map]
      at hrec
    rcases hrec with rfl | ⟨F, hF, hFd⟩ | ⟨F, hF, rfl⟩
    · cases hdv
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hF
      have hpre := premises_contains_of_node (registry := registry) (X := l.ctx) (cert := cert)
        (u := u) hP
      unfold Node.recordPremise at hFd
      split at hFd
      · rename_i t heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hFd
        rcases hFd with rfl | rfl
        · dsimp only at hdv
          rw [hst] at hdv
          dsimp only at hdv
          split at hdv
          · cases hdv
          · rename_i hno
            refine hno (List.any_eq_true.mpr ⟨_, hstep, ?_⟩)
            dsimp only
            rw [← heq]
            exact hpre
        · dsimp only at hdv
          split at hdv
          · cases hdv
          · rename_i hno
            refine hno (List.any_eq_true.mpr ⟨_, hstep, ?_⟩)
            dsimp only
            rw [← heq]
            exact hpre
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hFd
        rcases hFd with rfl | rfl
        · dsimp only at hdv
          rw [hst] at hdv
          dsimp only at hdv
          split at hdv
          · cases hdv
          · rename_i hno
            exact hno (List.any_eq_true.mpr ⟨_, hstep, hpre⟩)
        · dsimp only at hdv
          split at hdv
          · cases hdv
          · rename_i hno
            exact hno (List.any_eq_true.mpr ⟨_, hstep, hpre⟩)
    · have hF' : F ∈ N.conclusions := by
        unfold Node.recordedConclusions at hF
        split at hF
        · cases hF
        · exact hF
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hF'
      have hcon := conclusions_contains_of_node (registry := registry) (X := l.ctx) (cert := cert)
        (u := u) hP
      dsimp only at hdv
      rw [hst] at hdv
      split at hdv
      · cases hdv
      · split at hdv
        · cases hdv
        · rename_i hno
          exact hno (List.any_eq_true.mpr ⟨_, hstep, hcon⟩)
  · cases hdv

/-! ## A negated action at a slot with a node of its own -/

/-- A negated action logged by its slot's step is reported by the condition on observed actions,
after those on equations and on classes. -/
theorem actionFailure_of_negatedLogged {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {A : GActionPattern Sig} {s : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next = some (.goal (.action (.negatedLogged A s)))) :
    equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
        (readCtx ctx) = none ∧
      classFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) = none ∧
      actionFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some (.goal (.action (.negatedLogged A s))) := by
  rcases firstFailure_eq_some h with h | ⟨h0, h | ⟨h1, h | ⟨-, h | ⟨-, h | ⟨-, h | h⟩⟩⟩⟩⟩
  · obtain ⟨_, h⟩ := equationFailure_eq_some h; cases h
  · rcases classFailure_eq_some h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · obtain ⟨_, _, h⟩ := layoutFailure_eq_some h; cases h
  · rcases instanceFailure_eq_some h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · obtain ⟨_, h⟩ := supplyFailure_eq_some h; cases h
  · exact ⟨h0, h1, h⟩
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- **What the condition on observed actions reports of a negated action**: it is a constraint of
the leaf as the check reads it, and its slot's step logs it, or the slot's class has no step. -/
theorem actionFailure_negatedLogged {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {A : GActionPattern Sig} {s : TimeMetaId}
    (h : actionFailure registry v ctx = some (.goal (.action (.negatedLogged A s)))) :
    Constraint.formula (.atom false (.action A s)) ∈ ctx ∧
      ((∃ R n, v.stepAt s = some (R, n) ∧ (v.actions R n).contains (v.resAct A) = true) ∨
        v.stepAt s = none) := by
  unfold actionFailure at h
  obtain ⟨g, hg, hgf⟩ := Option.map_eq_some_iff.mp h
  cases hgf
  obtain ⟨cn, hcn, hcnv⟩ := List.exists_of_findSome?_eq_some hg
  cases cn <;> try (simp at hcnv; done)
  rename_i φ
  cases φ <;> try (simp at hcnv; done)
  rename_i b a
  cases b <;> cases a <;> try (simp at hcnv; done)
  · rename_i A' s'
    dsimp only at hcnv
    cases hst : v.stepAt s' with
    | some p =>
        obtain ⟨R, n⟩ := p
        rw [hst] at hcnv
        dsimp only at hcnv
        split at hcnv
        · rename_i hcont
          cases hcnv
          exact ⟨hcn, .inl ⟨R, n, hst, hcont⟩⟩
        · cases hcnv
    | none =>
        rw [hst] at hcnv
        dsimp only at hcnv
        have : A' = A ∧ s' = s := by
          split at hcnv <;> (try split at hcnv) <;> first
            | (cases hcnv; done)
            | (cases hcnv; exact ⟨rfl, rfl⟩)
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨hcn, .inr hst⟩
  · exfalso
    dsimp only at hcnv
    split at hcnv <;> (try split at hcnv) <;> (try split at hcnv) <;> simp at hcnv

/-- The encoding of a pattern's metavariables as fresh atoms is its value under them. -/
theorem encodeMetas_eq_eval (off : Nat) :
    ∀ p : Sig.GTermPattern, p.encodeMetas off = p.eval fun m => .fresh (off + m.val) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => rfl
  | concrete t => rfl
  | func f args ih =>
      simp only [GTermPattern.encodeMetas_func, GTermPattern.eval_func]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq

/-- **Two patterns of one value under every valuation are equal open terms.** -/
theorem openEq_of_eval_eq {T : GTheory Sig} {p q : Sig.GTermPattern}
    (h : ∀ θ, p.eval θ = q.eval θ) : openEq T p q = true := by
  unfold openEq
  simp only [decide_eq_true_eq]
  rw [encodeMetas_eq_eval, encodeMetas_eq_eval, h]

theorem zip_of_map_eq {α β : Type} {f g : α → β} :
    ∀ {as bs : List α}, as.map f = bs.map g → ∀ e ∈ as.zip bs, f e.1 = g e.2
  | [], _, _, e, he => by simp at he
  | _ :: _, [], _, e, he => by simp at he
  | a :: as, b :: bs, h, e, he => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact h.1
      · exact zip_of_map_eq h.2 e he

/-- **Two actions of one value under every valuation, after the definitions, are one modulo the
theory** as `openContra` compares them (`actOpenEq`), and of one head. -/
theorem actOpenEq_of_eval_eq {T : GTheory Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {k : Nat} {A B : GActionPattern Sig}
    (h : ∀ θ, (resolveAct defs k A).eval θ = (resolveAct defs k B).eval θ) :
    actOpenEq T defs k A B = true ∧ sameHead A B = true := by
  have h0 := h fun _ => .fresh 0
  cases A <;> cases B <;> simp only [resolveAct, GActionPattern.eval, reduceCtorEq] at h0
  case Fresh.Fresh a b =>
    exact ⟨openEq_of_eval_eq fun θ => by
      have := h θ; simp only [resolveAct, GActionPattern.eval, GAction.Fresh.injEq] at this
      exact this, rfl⟩
  case K.K a b =>
    exact ⟨openEq_of_eval_eq fun θ => by
      have := h θ; simp only [resolveAct, GActionPattern.eval, GAction.K.injEq] at this
      exact this, rfl⟩
  case KU.KU a b =>
    exact ⟨openEq_of_eval_eq fun θ => by
      have := h θ; simp only [resolveAct, GActionPattern.eval, GAction.KU.injEq] at this
      exact this, rfl⟩
  case ProtoAction.ProtoAction x as y bs =>
    simp only [GAction.ProtoAction.injEq, List.map_map] at h0
    obtain ⟨rfl, hlen⟩ := h0
    have hlen' : as.length = bs.length := by
      simpa using congrArg List.length hlen
    refine ⟨?_, by simp [sameHead, hlen']⟩
    simp only [actOpenEq, decide_true, Bool.true_and, hlen', beq_self_eq_true, List.all_eq_true]
    intro e he
    refine openEq_of_eval_eq fun θ => ?_
    have := h θ
    simp only [resolveAct, GActionPattern.eval, GAction.ProtoAction.injEq, true_and,
      List.map_map] at this
    exact zip_of_map_eq this e he

/-- Patterns `equated` after the definitions of a context without destructors have one value
after them, under every valuation. -/
theorem eval_res_eq_of_equated {registry : GRuleRegistry Sig} {read : Ctx Sig}
    (hT : registry.theory.constructorStructural = true) (hnd : NoDestructor read)
    {a b : Sig.GTermPattern} (ha : a.constructorOnly = true) (hb : b.constructorOnly = true)
    (h : equated registry (ctxDefs registry.theory read)
      ((ctxDefs registry.theory read).length + 1) a b = true) (θ : Sig.TermValuation) :
    (resolveN (ctxDefs registry.theory read) ((ctxDefs registry.theory read).length + 1) a).eval θ =
      (resolveN (ctxDefs registry.theory read) ((ctxDefs registry.theory read).length + 1)
        b).eval θ := by
  simp only [equated, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · rw [h]
  · exact eval_eq_of_openEq hT (hnd.resolveN registry.theory _ ha)
      (hnd.resolveN registry.theory _ hb) h θ

/-- Evaluating a pattern under the values its metavariables resolve to is evaluating its
resolution. -/
theorem eval_resolveN_metaVar (defs : List (TermMetaId × Sig.GTermPattern)) (k : Nat)
    (q : Sig.GTermPattern) (θ : Sig.TermValuation) :
    q.eval (fun m => (resolveN defs k (.metaVar m)).eval θ) = (resolveN defs k q).eval θ := by
  rw [resolveN_eq_subst defs k q, GTermPattern.eval_subst]

/-- **A negated action that the step of its slot's class logs, at a slot with a node of its own,
is closed by `openContra`**, where the carrier has the open comparison: the node's instance is
the class's, parameter by parameter (the condition on classes), so the node logs the action, and
the node's action is observed at the slot, as an action of one value with it after the
definitions (`actionsObserved_of_actionsUnified`); `openContra` compares the observation with
the negated action at the slot after the same definitions. -/
theorem openContra_of_negatedLogged {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    {N : Checker.Node Sig} (hT : registry.theory.constructorStructural = true)
    (hgate : registry.theory.openSubst = true) (hnd : NoDestructor l.ctx)
    (hau : ActionsUnified l.ctx)
    (hf : leafFailure registry refs D lemmas l = .ok (some (.goal (.action (.negatedLogged A s)))))
    (hN : Constraint.node s N ∈ l.ctx) : openContra registry (readCtx l.ctx) = true := by
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
  have hcert : cert.nodes = [] := certificateOf_nodes hc
  obtain ⟨heq, hcl, hact⟩ := actionFailure_of_negatedLogged hff
  -- the view, and the definitions it reads
  generalize hv : View.of registry (readCtx l.ctx) (cert.withNodes l.ctx) = v at heq hcl hact
  have hdefs : v.defs = ctxDefs registry.theory (readCtx l.ctx) := by rw [← hv]; rfl
  -- the negated action, and the step of its slot's class that logs it
  have hsome : (v.stepAt s).isSome = true := hv ▸ stepAt_isSome_of_node (cert := cert) hN
  obtain ⟨⟨R, n⟩, hRn⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hneg, hcases⟩ := actionFailure_negatedLogged hact
  obtain ⟨P, hP, hPA⟩ : ∃ P ∈ R.rule.actions, v.resAct (P.subst n.inst) = v.resAct A := by
    rcases hcases with ⟨R', n', hst, hcont⟩ | hst
    · rw [hRn] at hst
      cases hst
      rw [List.contains_iff_mem] at hcont
      obtain ⟨P, hP, hPA⟩ := List.mem_map.mp hcont
      exact ⟨P, hP, hPA⟩
    · rw [hRn] at hst
      cases hst
  -- the step is an instance of the class, so of the node's rule, with its parameters
  have hfind := hRn
  simp only [View.stepAt, Option.map_eq_some_iff] at hfind
  obtain ⟨⟨r, R, u, n⟩, he, hee⟩ := hfind
  simp only [Prod.mk.injEq] at hee
  obtain ⟨rfl, rfl⟩ := hee
  have hem := List.mem_of_find?_eq_some he
  have hep := List.find?_some he
  have hsN := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx l.ctx)
    (mem_withNodes_of_node (cert := cert) hN)
  rw [hv] at hsN
  have hnn : n ∈ (cert.withNodes l.ctx).nodes := by
    have := (View.mem_nodes_of_mem_steps (hv ▸ hem :
      (r, R, u, n) ∈ (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).steps)).1
    exact this
  obtain ⟨hR, hsame⟩ := sameInstance_of_classFailure hcl hem hsN (by
    simp only [beq_iff_eq] at hep
    rw [hep, ← hv]
    rfl)
  simp only at hR hsame
  subst hR
  -- the instances of the step and of the node, parameter by parameter, have one value
  have hco : ∀ m, (n.inst m).constructorOnly = true := fun m => by
    obtain ⟨M, hM, hn⟩ := withNodes_node hcert hnn
    rw [hn]
    exact inst_constructorOnly_of_node (hnd _ hM) m
  have hnd' : NoDestructor (readCtx l.ctx) := hnd.expand
  have hparam : ∀ m ∈ N.rule.rule.params, ∀ θ,
      (v.res (n.inst m)).eval θ = (v.res (N.σ m)).eval θ := by
    intro m hm θ
    have hNm : (⟨s, N.rule, paramPatterns N.rule N.σ⟩ : Node Sig).inst m = N.σ m :=
      inst_of_paramPatterns hm
    have hcoσ : (N.σ m).constructorOnly = true := Node.σ_constructorOnly (hnd _ hN) m
    simp only [View.res, hdefs]
    rcases hsame with hs | hs
    · simp only [sameInstance, List.all_eq_true] at hs
      have := hs m hm
      rw [hdefs, hNm] at this
      exact eval_res_eq_of_equated hT hnd' (hco m) hcoσ this θ
    · simp only [sameInstance, List.all_eq_true] at hs
      have := hs m hm
      rw [hdefs, hNm] at this
      exact (eval_res_eq_of_equated hT hnd' hcoσ (hco m) this θ).symm
  -- the node logs the action, and it is observed at the slot
  have hPN : P.subst N.σ ∈ N.actions := List.mem_map.mpr ⟨P, hP, rfl⟩
  obtain ⟨B, hB, hAB⟩ := actionsObserved_of_actionsUnified (cert := cert.withNodes l.ctx) hT hnd
    (hv ▸ heq) hau s N hN _ hPN
  rw [hv] at hAB
  have hres : ∀ (Q : GActionPattern Sig) θ,
      (v.resAct Q).eval θ = Q.eval fun m => (v.res (.metaVar m)).eval θ := fun Q θ => by
    simp only [View.resAct, View.res, resolveAct_eq_subst, GActionPattern.eval_subst]
  have hval : ∀ θ, (resolveAct (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) B).eval θ =
      (resolveAct (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) A).eval θ := by
    intro θ
    have h₁ := hAB θ
    have h₂ : (v.resAct (P.subst n.inst)).eval θ = (v.resAct (P.subst N.σ)).eval θ := by
      rw [hres, hres, GActionPattern.eval_subst, GActionPattern.eval_subst]
      refine GActionPattern.eval_congr P fun m hm => ?_
      have hm' := Node.mem_params_of_action (n := N) hP m hm
      simp only [View.res] at hparam ⊢
      rw [eval_resolveN_metaVar, eval_resolveN_metaVar]
      exact hparam m hm' θ
    rw [hPA] at h₂
    have : (v.resAct B).eval θ = (v.resAct A).eval θ := (h₂.trans h₁).symm
    simpa only [View.resAct, hdefs] using this
  obtain ⟨hopen, hhead⟩ := actOpenEq_of_eval_eq (T := registry.theory) hval
  -- `openContra` reads the observation and the negated action at the slot
  have hobs : (B, s) ∈ obsActions (readCtx l.ctx) :=
    List.mem_filterMap.mpr ⟨_, mem_expand_of_mem_atom hB, rfl⟩
  have hnegs : (A, s) ∈ negActions (readCtx l.ctx) := List.mem_filterMap.mpr ⟨_, hneg, rfl⟩
  have hss : sameSlot (readCtx l.ctx) s s = true := by simp [sameSlot]
  unfold openContra
  simp only [openCandidates, hgate, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true]
  refine ⟨.inl (.inr ⟨(B, s), hobs, (A, s), hnegs, hhead, hss⟩), ?_⟩
  unfold openContraWith
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  exact .inl (.inr ⟨(B, s), hobs, (A, s), hnegs, hss, hopen⟩)

end Tamalean.Core.Refutation.SolvedForm
