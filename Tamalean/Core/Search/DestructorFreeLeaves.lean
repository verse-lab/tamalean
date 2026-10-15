import Tamalean.Core.Search.LooseSteps
import Tamalean.Core.Proof.Sources.DestructorFreeSources

/-!
# The leaves of a search without destructors

A context applies no destructor symbol when no pattern of it does (`Ctx.constructorOnlyB`).  The
completeness statements are for searches that start from such a context, on a model whose rules
apply none (`SolvedCheckFragment`); this file shows that every leaf such a search reaches applies
none either (`SearchReachable.noDestructor`).  Over a structural carrier, a pattern without a
destructor is a normal form whatever its metavariables stand for, so the leaves' equality modulo
the theory is their equality after the definitions.

The proof has the shape of the one for the steps a leaf records loosely (`LooseSteps.lean`): one
syntactic lemma per checker.  A case of a reduction is the context with constraints in front
that are built from the context's patterns, the patterns of the registry's rules and new
metavariables (`AddsNoDestructor`), or the context with a definition substituted, a term
rewritten, or a constraint dropped.  What the plan supplies and the checker does not read off
the context is a pattern of the reduction itself: an instance's bindings, a rewriting's target,
a consumed fact.  The checker asks of those that they apply no destructor where what they stand
for applies none (`checkInstantiateReduction`, `checkNormalizeReduction`,
`checkConsumesReduction`).  The model's sources and its source table add patterns of their own:
the statements take of them that they keep a context without destructors
(`DestructorFreeSources`, `TableNoDestructor`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Contexts without destructors -/

/-- **No constraint of `X` applies a destructor** (`Constraint.constructorOnly`). -/
def NoDestructor (X : Ctx Sig) : Prop := ∀ c ∈ X, c.constructorOnly = true

theorem noDestructor_iff {X : Ctx Sig} : NoDestructor X ↔ X.constructorOnlyB = true := by
  simp only [NoDestructor, Ctx.constructorOnlyB, List.all_eq_true]

@[simp] theorem noDestructor_nil : NoDestructor ([] : Ctx Sig) := nofun

@[simp] theorem noDestructor_cons {c : Constraint Sig} {X : Ctx Sig} :
    NoDestructor (c :: X) ↔ c.constructorOnly = true ∧ NoDestructor X :=
  List.forall_mem_cons

@[simp] theorem noDestructor_append {X Y : Ctx Sig} :
    NoDestructor (X ++ Y) ↔ NoDestructor X ∧ NoDestructor Y :=
  List.forall_mem_append

theorem noDestructor_map {α : Type} {f : α → Constraint Sig} {L : List α}
    (h : ∀ a ∈ L, (f a).constructorOnly = true) : NoDestructor (L.map f) :=
  List.forall_mem_map.mpr h

theorem NoDestructor.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : NoDestructor X) :
    NoDestructor (X.filter p) :=
  fun c hc => h c (List.mem_of_mem_filter hc)

theorem noDestructor_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.constructorOnly = true) :
    NoDestructor (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem noDestructor_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NoDestructor (f a)) : NoDestructor (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

/-- **The expansion of a context without destructors has none**: a node's record applies none
where the node applies none (`Node.record_constructorOnly`). -/
theorem NoDestructor.expand {ctx : Ctx Sig} (h : NoDestructor ctx) : NoDestructor ctx.expand := by
  intro c hc
  rcases Ctx.mem_expand hc with hc | ⟨s, n, hn, hc⟩ | ⟨s, k, t, l, -, rfl⟩
  · exact h c hc
  · exact Node.record_constructorOnly (h _ hn) s c hc
  · rfl

theorem NoDestructor.sourceView {ctx : Ctx Sig} (h : NoDestructor ctx) :
    NoDestructor ctx.sourceView := by
  unfold Ctx.sourceView
  split
  · exact noDestructor_append.mpr ⟨h.expand, h.filter _⟩
  · exact h

theorem NoDestructor.observed {X : Ctx Sig} (h : NoDestructor X) {A : GActionPattern Sig}
    {s : TimeMetaId} (hm : Constraint.observed A s ∈ X) : A.constructorOnly = true :=
  h _ hm

/-! ## The definitions of a context -/

/-- **Every definition defines its metavariable as a pattern without destructors.** -/
def DefsNoDestructor (defs : List (TermMetaId × Sig.GTermPattern)) : Prop :=
  ∀ d ∈ defs, d.2.constructorOnly = true

theorem alignArgwise_noDestructor (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.constructorOnly = true → r.constructorOnly = true →
      ∀ e ∈ alignArgwise argwise n l r, e.1.constructorOnly = true ∧ e.2.constructorOnly = true
  | 0, l, r, hl, hr, e, he => by
      simp only [alignArgwise, List.mem_singleton] at he
      subst he; exact ⟨hl, hr⟩
  | n + 1, l, r, hl, hr, e, he => by
      simp only [alignArgwise, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨hl, hr⟩
      · cases l with
        | func f as =>
            cases r with
            | func g bs =>
                simp only at he
                split at he
                · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
                  have hl' := (GTermPattern.constructorOnly_func f as ▸ hl)
                  have hr' := (GTermPattern.constructorOnly_func g bs ▸ hr)
                  simp only [Bool.and_eq_true, List.all_eq_true] at hl' hr'
                  exact alignArgwise_noDestructor argwise n p.1 p.2
                    (hl'.2 _ (List.of_mem_zip hp).1) (hr'.2 _ (List.of_mem_zip hp).2) e he
                · cases he
            | metaVar _ | concrete _ => cases he
        | metaVar _ | concrete _ => cases he

theorem ctxEqPairs_noDestructor (T : GTheory Sig) {ctx : Ctx Sig} (h : NoDestructor ctx) :
    ∀ e ∈ ctxEqPairs T ctx, e.1.constructorOnly = true ∧ e.2.constructorOnly = true := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  have hco := h c hc
  split at he
  · rename_i a b
    simp only [Constraint.constructorOnly, NNFFormula.constructorOnly, FormulaAtom.toTrace,
      TraceFormula.constructorOnly, Bool.and_eq_true] at hco
    exact alignArgwise_noDestructor T.argwise _ a b hco.1 hco.2 e he
  · cases he

theorem DefsNoDestructor.defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNoDestructor defs) : SubstNoDestructor (defsSubst defs) := by
  intro m
  unfold Checker.defsSubst
  split
  · rename_i d hd
    exact h d (List.mem_of_find?_eq_some hd)
  · rfl

theorem DefsNoDestructor.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNoDestructor defs) :
    ∀ (n : Nat) (p : Sig.GTermPattern), p.constructorOnly = true →
      (resolveN defs n p).constructorOnly = true
  | 0, p, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN]
      split
      · exact hp
      · exact h.resolveN n _ (GTermPattern.constructorOnly_subst h.defsSubst p hp)

/-- **A pattern whose resolution applies no destructor applies none**: resolving only replaces
metavariables. -/
theorem constructorOnly_of_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), (resolveN defs n p).constructorOnly = true →
      p.constructorOnly = true
  | 0, _, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN] at hp
      split at hp
      · exact hp
      · exact (GTermPattern.constructorOnly_of_subst p
          (constructorOnly_of_resolveN defs n _ hp)).1

theorem orientWith_noDestructor {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (hd : orientWith defs e = some d)
    (he : e.1.constructorOnly = true ∧ e.2.constructorOnly = true) :
    d.2.constructorOnly = true := by
  obtain ⟨l, r⟩ := e
  cases l <;> cases r <;>
    simp only [orientWith] at hd
  all_goals first
    | (split_ifs at hd <;> (cases hd; rfl))
    | (cases hd; exact he.2)
    | (cases hd; exact he.1)
    | cases hd

theorem addDef_noDestructor {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNoDestructor defs) {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e.1.constructorOnly = true ∧ e.2.constructorOnly = true) :
    DefsNoDestructor (addDef defs e) := by
  unfold addDef
  split
  · exact h
  · rename_i d hd
    split
    · exact h
    · exact List.forall_mem_cons.mpr ⟨orientWith_noDestructor hd he, h⟩

/-- **The definitions of a context without destructors define patterns without them.** -/
theorem ctxDefs_noDestructor (T : GTheory Sig) {ctx : Ctx Sig} (h : NoDestructor ctx) :
    DefsNoDestructor (ctxDefs T ctx) := by
  unfold ctxDefs
  have hp := ctxEqPairs_noDestructor T h
  generalize ctxEqPairs T ctx = ps at hp
  have : ∀ e ∈ ps.reverse, e.1.constructorOnly = true ∧ e.2.constructorOnly = true :=
    fun e he => hp e (List.mem_reverse.mp he)
  generalize ps.reverse = qs at this
  suffices ∀ (acc : List (TermMetaId × Sig.GTermPattern)), DefsNoDestructor acc →
      DefsNoDestructor (qs.foldl addDef acc) from this [] nofun
  induction qs with
  | nil => exact fun _ h => h
  | cons e es ih =>
      intro acc hacc
      exact ih (fun e' he' => this e' (List.mem_cons_of_mem _ he'))
        _ (addDef_noDestructor hacc (this e (List.mem_cons_self ..)))

/-- The resolution of a pattern without destructors in a context without them has none. -/
theorem NoDestructor.resolveN (T : GTheory Sig) {ctx : Ctx Sig} (h : NoDestructor ctx)
    (n : Nat) {p : Sig.GTermPattern} (hp : p.constructorOnly = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).constructorOnly = true :=
  (ctxDefs_noDestructor T h).resolveN n p hp

/-! ## Unification -/

/-- **What a unification has found applies no destructor**: the patterns it binds, and both sides
of each equation it kept. -/
def UnifiedNoDestructor (u : Unified Sig) : Prop :=
  u.1.NoDestructor ∧ ∀ e ∈ u.2, e.1.constructorOnly = true ∧ e.2.constructorOnly = true

theorem UnifiedNoDestructor.nil : UnifiedNoDestructor (Sig := Sig) ([], []) :=
  ⟨nofun, nofun⟩

theorem UnifiedNoDestructor.keep {u : Unified Sig} (hu : UnifiedNoDestructor u)
    {l r : Sig.GTermPattern} (hl : l.constructorOnly = true) (hr : r.constructorOnly = true) :
    UnifiedNoDestructor (u.1, (l, r) :: u.2) :=
  ⟨hu.1, List.forall_mem_cons.mpr ⟨⟨hl, hr⟩, hu.2⟩⟩

theorem args_constructorOnly {f : Sig.FunSym} {xs : List Sig.GTermPattern}
    (h : (GTermPattern.func f xs).constructorOnly = true) :
    ∀ x ∈ xs, x.constructorOnly = true := by
  simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

mutual

/-- **Unifying two patterns without destructors finds none**: it binds a parameter to a part of
the goal, and keeps an equation of a part of the rule's pattern with a part of the goal. -/
theorem unifyTerm_noDestructor (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted p q u = some u' →
      p.constructorOnly = true → q.constructorOnly = true → UnifiedNoDestructor u →
      UnifiedNoDestructor u'
  | .metaVar x, q, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h
      split at h
      · split at h
        · cases h; exact hu.keep hp hq
        · cases h; exact ⟨List.forall_mem_cons.mpr ⟨hq, hu.1⟩, hu.2⟩
      · split at h
        · cases h; exact hu
        · split at h
          · cases h
          · cases h; exact hu.keep hp hq
  | .concrete s, .concrete t, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h
      split at h
      · cases h; exact hu
      · cases h; exact hu.keep hp hq
  | .concrete s, .metaVar y, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h; cases h; exact hu.keep hp hq
  | .concrete s, .func g ys, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h; cases h; exact hu.keep hp hq
  | .func f xs, .metaVar y, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h; cases h; exact hu.keep hp hq
  | .func f xs, .concrete t, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h; cases h; exact hu.keep hp hq
  | .func f xs, .func g ys, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h
      split at h
      · exact unifyTermList_noDestructor T sorted xs ys u u' h (args_constructorOnly hp)
          (args_constructorOnly hq) hu
      · cases h; exact hu.keep hp hq

/-- `unifyTerm_noDestructor`, argument by argument. -/
theorem unifyTermList_noDestructor (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted xs ys u = some u' →
      (∀ x ∈ xs, x.constructorOnly = true) → (∀ y ∈ ys, y.constructorOnly = true) →
      UnifiedNoDestructor u → UnifiedNoDestructor u'
  | [], [], u, u', h, _, _, hu => by
      simp only [unifyTermList, Option.some.injEq] at h; exact h ▸ hu
  | x :: xs, y :: ys, u, u', h, hx, hy, hu => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact unifyTermList_noDestructor T sorted xs ys u₁ u' h₂
        (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (unifyTerm_noDestructor T sorted x y u u₁ h₁ (hx x (List.mem_cons_self ..))
          (hy y (List.mem_cons_self ..)) hu)
  | [], _ :: _, _, _, h, _, _, _ => by simp [unifyTermList] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [unifyTermList] at h

end

theorem unifyFact_noDestructor (T : GTheory Sig) (sorted : List TermMetaId)
    {F G : GFactPattern Sig} {u : Unified Sig} (h : unifyFact T sorted F G = some u)
    (hF : F.constructorOnly = true) (hG : G.constructorOnly = true) : UnifiedNoDestructor u := by
  cases F <;> cases G <;> simp only [unifyFact] at h <;>
    first
      | exact unifyTerm_noDestructor T sorted _ _ _ _ h hF hG .nil
      | (split at h
         · exact unifyTermList_noDestructor T sorted _ _ _ _ h
             (List.all_eq_true.mp hF) (List.all_eq_true.mp hG) .nil
         · cases h)
      | cases h

theorem unifyAction_noDestructor (T : GTheory Sig) (sorted : List TermMetaId)
    {A B : GActionPattern Sig} {u : Unified Sig} (h : unifyAction T sorted A B = some u)
    (hA : A.constructorOnly = true) (hB : B.constructorOnly = true) :
    UnifiedNoDestructor u := by
  cases A <;> cases B <;> simp only [unifyAction] at h <;>
    first
      | exact unifyTerm_noDestructor T sorted _ _ _ _ h hA hB .nil
      | (split at h
         · exact unifyTermList_noDestructor T sorted _ _ _ _ h
             (List.all_eq_true.mp hA) (List.all_eq_true.mp hB) .nil
         · cases h)
      | cases h

theorem Unified.equations_noDestructor {u : Unified Sig} (hu : UnifiedNoDestructor u) (off : Nat) :
    NoDestructor (u.equations off) := by
  refine noDestructor_filterMap fun e he c hc => ?_
  have he' := hu.2 e (List.mem_reverse.mp he)
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc
    simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true]
    exact ⟨GTermPattern.constructorOnly_subst (hu.1.toSubstOffset off) _ he'.1, he'.2⟩

/-! ## What the reductions that add a step add -/

theorem matchedRuleBody_noDestructor {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    (hlr : ruleConstructorOnly lr = true) (hσ : σ.NoDestructor) (off : Nat) (p : TimeMetaId) :
    NoDestructor (matchedRuleBody lr σ off p) := by
  have hθ := hσ.toSubstOffset off
  have hr := ruleConstructorOnly_iff.mp hlr
  refine noDestructor_cons.mpr ⟨Node.constructorOnly_ofSubst hlr hθ,
    noDestructor_append.mpr ⟨noDestructor_map fun c hc => ?_, noDestructor_map fun A hA => ?_⟩⟩
  · exact GTermCondition.constructorOnly_subst hθ c (hr.2.2.2 c hc)
  · exact GActionPattern.constructorOnly_subst hθ A (hr.2.1 A hA)

theorem unifiedRuleBody_noDestructor {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hlr : ruleConstructorOnly lr = true) (hu : UnifiedNoDestructor u) (off : Nat)
    (p : TimeMetaId) : NoDestructor (unifiedRuleBody lr u off p) :=
  noDestructor_append.mpr ⟨matchedRuleBody_noDestructor hlr hu.1 off p,
    Unified.equations_noDestructor hu off⟩

theorem nodeBody_noDestructor {n : Node Sig} (hn : n.constructorOnly = true) (p : TimeMetaId) :
    NoDestructor (nodeBody n p) :=
  noDestructor_cons.mpr ⟨hn, noDestructor_append.mpr
    ⟨noDestructor_map fun _ hc => Node.side_constructorOnly hn hc,
      noDestructor_map fun _ hA => Node.action_constructorOnly hn hA⟩⟩

theorem exploitPremises_noDestructor (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {n : Node Sig} (hn : n.constructorOnly = true) (s : TimeMetaId) (base : Nat) :
    NoDestructor (exploitPremises registry n s base) := by
  refine noDestructor_flatMap fun ⟨P, l⟩ hP => ?_
  have hPc := Node.premise_constructorOnly hn (List.fst_mem_of_mem_zipIdx hP)
  have hone : ∀ (R : GLawfulProtocolRule Sig) (t : Sig.GTermPattern),
      ruleConstructorOnly R = true → t.constructorOnly = true →
      (Node.mk R [t]).constructorOnly = true := fun R t hR ht =>
    Node.constructorOnly_iff.mpr ⟨hR, by simp [ht]⟩
  cases P with
  | KU t =>
      simp only [exploitAt]
      split
      · exact noDestructor_cons.mpr ⟨hPc, noDestructor_cons.mpr ⟨rfl, noDestructor_nil⟩⟩
      · exact noDestructor_nil
  | In t =>
      simp only [exploitAt]
      split
      · refine noDestructor_append.mpr ⟨nodeBody_noDestructor (hone _ t isend_constructorOnly hPc)
          _, ?_⟩
        simp only [noDestructor_cons, noDestructor_nil, and_true]
        exact ⟨rfl, hPc, rfl⟩
      · exact noDestructor_nil
  | Fr t =>
      simp only [exploitAt]
      split
      · exact noDestructor_append.mpr ⟨nodeBody_noDestructor (hone _ t fr_constructorOnly hPc) _,
          by simp only [noDestructor_cons, noDestructor_nil, and_true]; rfl⟩
      · exact noDestructor_nil
  | _ => simp [exploitAt]

theorem withExploit_noDestructor (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NoDestructor body) (base : Nat) :
    NoDestructor (withExploit registry body base) := by
  unfold withExploit
  split
  · rename_i s n rest
    exact noDestructor_append.mpr ⟨h, exploitPremises_noDestructor registry
      (noDestructor_cons.mp h).1 s base⟩
  · exact h

theorem stepRecord_noDestructor {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} (hlr : ruleConstructorOnly lr = true)
    (hσ : SubstNoDestructor σ) (d : TimeMetaId) : NoDestructor (stepRecord lr σ d) := by
  have hn := Node.constructorOnly_ofSubst hlr hσ
  exact noDestructor_cons.mpr ⟨hn, noDestructor_map fun F hF =>
    Node.conclusion_constructorOnly hn hF⟩

theorem chainNode_noDestructor (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {lr : GLawfulProtocolRule Sig} {σ : TermMetaId → Sig.GTermPattern}
    (hlr : ruleConstructorOnly lr = true) (hσ : SubstNoDestructor σ)
    (prev d stop : TimeMetaId) (base : Nat) :
    NoDestructor (chainNode registry lr σ prev d stop base) :=
  noDestructor_append.mpr ⟨by simp only [noDestructor_cons, noDestructor_nil, and_true]; exact ⟨rfl, rfl⟩,
    withExploit_noDestructor registry (stepRecord_noDestructor hlr hσ d) base⟩

theorem kuImplicitAdded_noDestructor (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.constructorOnly = true) →
      NoDestructor (kuImplicitAdded c j k as)
  | _, [], _ => noDestructor_nil
  | k, a :: as, h => by
      simp only [kuImplicitAdded, noDestructor_cons]
      exact ⟨h a (List.mem_cons_self ..), rfl,
        kuImplicitAdded_noDestructor c j (k + 1) as fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem coerceAtSlot_noDestructor (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) {t : Sig.GTermPattern} (ht : t.constructorOnly = true)
    (j : TimeMetaId) : NoDestructor (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split
  · exact noDestructor_cons.mpr ⟨Node.constructorOnly_ofSubst coerce_constructorOnly
      fun _ => ht, noDestructor_nil⟩
  · exact noDestructor_nil

/-! ## What the reductions read off the context -/

theorem sourceFactEquations_noDestructor {F G : GFactPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : sourceFactEquations F G = some eqs)
    (hF : F.constructorOnly = true) (hG : G.constructorOnly = true) :
    ∀ e ∈ eqs, e.1.constructorOnly = true ∧ e.2.constructorOnly = true := by
  cases F <;> cases G <;> simp only [sourceFactEquations] at h <;>
    first
      | (cases h; intro e he
         simp only [List.mem_singleton] at he
         subst he; exact ⟨hF, hG⟩)
      | (split at h
         · cases h; intro e he
           exact ⟨List.all_eq_true.mp hF _ (List.of_mem_zip he).1,
             List.all_eq_true.mp hG _ (List.of_mem_zip he).2⟩
         · cases h)
      | cases h

theorem actionArgEquations_noDestructor {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    (hA : A.constructorOnly = true) (hB : B.constructorOnly = true) :
    ∀ e ∈ eqs, e.1.constructorOnly = true ∧ e.2.constructorOnly = true := by
  cases A <;> cases B <;> simp only [actionArgEquations] at h <;>
    first
      | (cases h; intro e he
         simp only [List.mem_singleton] at he
         subst he; exact ⟨hA, hB⟩)
      | (split at h
         · cases h; intro e he
           exact ⟨List.all_eq_true.mp hA _ (List.of_mem_zip he).1,
             List.all_eq_true.mp hB _ (List.of_mem_zip he).2⟩
         · cases h)
      | cases h

theorem noDestructor_eqTerms {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : ∀ e ∈ eqs, e.1.constructorOnly = true ∧ e.2.constructorOnly = true) :
    NoDestructor (eqs.map fun e => Constraint.eqTerm e.1 e.2) :=
  noDestructor_map fun e he => by
    simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true]
    exact h e he

theorem factInState_of_consumedSlot? {F : GFactPattern Sig} {ctx : Ctx Sig} {slot : TimeMetaId}
    (h : consumedSlot? F ctx = some slot) : Constraint.factInState F slot ∈ ctx := by
  unfold consumedSlot? at h
  obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  split at hcs
  · rename_i F' s
    split at hcs
    · rename_i hF
      cases hcs; subst hF; exact hc
    · cases hcs
  · cases hcs

theorem premisesAtSlot_noDestructor {ctx : Ctx Sig} (h : NoDestructor ctx) {slot : TimeMetaId}
    {F : GFactPattern Sig} (hF : F ∈ premisesAtSlot ctx slot) : F.constructorOnly = true := by
  obtain ⟨c, hc, hcF⟩ := List.mem_filterMap.mp hF
  have := h c hc
  split at hcF
  · split at hcF
    · cases hcF; exact this
    · cases hcF
  · split at hcF
    · cases hcF; exact this
    · cases hcF
  · cases hcF

theorem conclusionsAtSlot_noDestructor {ctx : Ctx Sig} (h : NoDestructor ctx)
    {slot : TimeMetaId} {F : GFactPattern Sig} (hF : F ∈ conclusionsAtSlot ctx slot) :
    F.constructorOnly = true := by
  obtain ⟨c, hc, hcF⟩ := List.mem_filterMap.mp hF
  have := h c hc
  split at hcF
  · split at hcF
    · cases hcF; exact this
    · cases hcF
  · cases hcF

theorem actionsAtSlot_noDestructor {ctx : Ctx Sig} (h : NoDestructor ctx) {slot : TimeMetaId}
    {A : GActionPattern Sig} (hA : A ∈ actionsAtSlot ctx slot) : A.constructorOnly = true := by
  obtain ⟨c, hc, hcA⟩ := List.mem_filterMap.mp hA
  have := h c hc
  split at hcA
  · split at hcA
    · cases hcA; exact this
    · cases hcA
  · cases hcA

theorem mem_instancePairs {α : Type} {same : Bool} {xs ys : List α} {p : α × α}
    (h : p ∈ instancePairs same xs ys) : p.1 ∈ xs ∧ (p.2 ∈ xs ∨ p.2 ∈ ys) := by
  unfold instancePairs at h
  cases same with
  | true =>
      have := unorderedPairs_mem (by simpa using h)
      exact ⟨this.1, .inl this.2⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨hx, .inr hy⟩

theorem instanceFactEquations_noDestructor (T : GTheory Sig) (pats : List (GFactPattern Sig))
    (same : Bool) {xs ys : List (GFactPattern Sig)}
    (hxs : ∀ F ∈ xs, F.constructorOnly = true) (hys : ∀ F ∈ ys, F.constructorOnly = true) :
    ∀ e ∈ instanceFactEquations T pats same xs ys,
      e.1.constructorOnly = true ∧ e.2.constructorOnly = true := by
  intro e he
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
  obtain ⟨h1, h2⟩ := mem_instancePairs hp
  split at he
  · cases hq : sourceFactEquations p.1 p.2 with
    | none => rw [hq] at he; cases he
    | some eqs =>
        rw [hq] at he
        exact sourceFactEquations_noDestructor hq (hxs _ h1) (h2.elim (hxs _) (hys _)) e he
  · cases he

theorem instanceActionEquations_noDestructor (T : GTheory Sig) (pats : List (GActionPattern Sig))
    (same : Bool) {xs ys : List (GActionPattern Sig)}
    (hxs : ∀ A ∈ xs, A.constructorOnly = true) (hys : ∀ A ∈ ys, A.constructorOnly = true) :
    ∀ e ∈ instanceActionEquations T pats same xs ys,
      e.1.constructorOnly = true ∧ e.2.constructorOnly = true := by
  intro e he
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
  obtain ⟨h1, h2⟩ := mem_instancePairs hp
  split at he
  · cases hq : actionArgEquations p.1 p.2 with
    | none => rw [hq] at he; cases he
    | some eqs =>
        rw [hq] at he
        exact actionArgEquations_noDestructor hq (hxs _ h1) (h2.elim (hxs _) (hys _)) e he
  · cases he

theorem instanceEquations_noDestructor (registry : GRuleRegistry Sig) (R : GLawfulProtocolRule Sig)
    {ctx : Ctx Sig} (h : NoDestructor ctx) (s t : TimeMetaId) :
    ∀ e ∈ instanceEquations registry R ctx s t,
      e.1.constructorOnly = true ∧ e.2.constructorOnly = true := by
  intro e he
  unfold instanceEquations at he
  have he := List.mem_of_mem_filter (List.mem_eraseDups.mp he)
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · exact instanceFactEquations_noDestructor _ _ _ (fun _ hF => premisesAtSlot_noDestructor h hF)
        (fun _ hF => premisesAtSlot_noDestructor h hF) e he
    · exact instanceActionEquations_noDestructor _ _ _ (fun _ hA => actionsAtSlot_noDestructor h hA)
        (fun _ hA => actionsAtSlot_noDestructor h hA) e he
  · exact instanceFactEquations_noDestructor _ _ _ (fun _ hF => conclusionsAtSlot_noDestructor h hF)
      (fun _ hF => conclusionsAtSlot_noDestructor h hF) e he

theorem destruction?_noDestructor {lr : GLawfulProtocolRule Sig}
    (hlr : ruleConstructorOnly lr = true) {c ρ : Sig.GTermPattern} {ks : List Sig.GTermPattern}
    (h : DeconstructionFirst.destruction? lr.rule = some (c, ks, ρ)) :
    c.constructorOnly = true ∧ ρ.constructorOnly = true := by
  have hr := ruleConstructorOnly_iff.mp hlr
  unfold DeconstructionFirst.destruction? at h
  split at h
  · split at h
    · rename_i ρ' c' hcon hprem
      cases h
      refine ⟨?_, hr.2.2.1 (.KD ρ) (by rw [hcon]; exact List.mem_singleton_self _)⟩
      have hc : c ∈ lr.rule.premises.filterMap DeconstructionFirst.kdArg? := by
        rw [hprem]; exact List.mem_singleton_self _
      obtain ⟨P, hP, hPc⟩ := List.mem_filterMap.mp hc
      cases P <;> simp only [DeconstructionFirst.kdArg?, reduceCtorEq, Option.some.injEq] at hPc
      subst hPc
      exact hr.1 _ hP
    · cases h
  · cases h

/-! ## Each reduction keeps a context without destructors -/

/-- **Every case puts constraints without destructors in front of the context.** -/
def AddsNoDestructor (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoDestructor X

/-- **No case of a reduction applies a destructor.** -/
def CasesNoDestructor (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, NoDestructor c.2

theorem AddsNoDestructor.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoDestructor ctx cases) (hctx : NoDestructor ctx) : CasesNoDestructor cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact noDestructor_append.mpr ⟨hnd, hctx⟩

theorem AddsNoDestructor.case {ctx X : Ctx Sig} {next : Supply} (h : NoDestructor X) :
    AddsNoDestructor ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNoDestructor.nil {ctx : Ctx Sig} : AddsNoDestructor ctx [] := nofun

theorem AddsNoDestructor.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNoDestructor ctx A) (hB : AddsNoDestructor ctx B) : AddsNoDestructor ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- A rule of the registry applies no destructor, under the scope's checks. -/
local notation "RegistryNoDestructor" =>
  registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true

theorem actionOriginBranches_noDestructor [RegistryEvidence registry]
    (hreg : RegistryNoDestructor) {A : GActionPattern Sig} (hA : A.constructorOnly = true)
    (slot : TimeMetaId) : AddsNoDestructor ctx (actionOriginBranches registry next ctx A slot) := by
  intro c hc
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, hap, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := ruleConstructorOnly_of_mem hreg hlr
    exact ⟨_, rfl, withExploit_noDestructor registry (unifiedRuleBody_noDestructor hco
      (unifyAction_noDestructor _ _ hu ((ruleConstructorOnly_iff.mp hco).2.1 ap hap) hA) _ _) _⟩

theorem nodeActionBranches_noDestructor {n : Node Sig} (hn : n.constructorOnly = true)
    {A : GActionPattern Sig} (hA : A.constructorOnly = true) :
    AddsNoDestructor ctx (nodeActionBranches registry next ctx n A) := by
  intro c hc
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine ⟨_, rfl, noDestructor_eqTerms fun e he => ?_⟩
    exact actionArgEquations_noDestructor heqs (Node.action_constructorOnly hn ha) hA e
      (List.mem_of_mem_filter he)

theorem consumes_noDestructor (hctx : NoDestructor ctx) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat}
    (h : checkConsumesReduction registry next ctx A L off = some cases) :
    AddsNoDestructor ctx cases := by
  have hA : ∀ slot, (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
      | _ => none).head? = some slot → A.constructorOnly = true :=
    fun _ hs => hctx.expand.observed (observed_slot_mem hs)
  have hstate : checkConsumesStateReduction registry next ctx A L off = some cases →
      AddsNoDestructor ctx cases := by
    intro h
    unfold checkConsumesStateReduction at h
    split at h
    · cases h
    · rename_i slot hslot
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        have hL := hc.2.resolve_left (by rw [hA slot hslot]; decide)
        exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨hL, noDestructor_nil⟩)
      · cases h
  unfold checkConsumesReduction at h
  split at h
  · split at h
    · cases h
    · rename_i nPat slot hslot
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        have hn := hc.2.resolve_left (by rw [hA slot hslot]; decide)
        exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨hn, noDestructor_nil⟩)
      · cases h
  · exact hstate h

theorem freshUnique_noDestructor [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  exact AddsNoDestructor.case (noDestructor_map fun _ _ => Constraint.constructorOnly_eqIdx _ _)

theorem actionOrigin_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (hctx : NoDestructor ctx) {A : GActionPattern Sig}
    (h : checkActionOriginReduction registry next ctx A = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkActionOriginReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    cases h
    exact actionOriginBranches_noDestructor registry hreg
      (hctx.expand.observed (observed_slot_mem hslot)) _

theorem actionOriginAt_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (hctx : NoDestructor ctx) {A : GActionPattern Sig} {slot : TimeMetaId}
    (h : checkActionOriginAtReduction registry next ctx A slot = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkActionOriginAtReduction at h
  split at h
  · rename_i hm
    cases h
    exact actionOriginBranches_noDestructor registry hreg
      (hctx.expand.observed (List.contains_iff_mem.mp hm)) _
  · cases h

theorem copyWith_noDestructor {a b : TermMetaId} {c d : Constraint Sig}
    (hc : c.constructorOnly = true) (h : copyWith a b c = some d) : d.constructorOnly = true := by
  have hθ : SubstNoDestructor (metaSubst1 (Sig := Sig) a b) := fun m => by
    unfold metaSubst1; split <;> rfl
  unfold copyWith at h
  split at h
  · split at h
    · cases h; exact GTermPattern.constructorOnly_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.constructorOnly_subst hθ _ hc
    · cases h
  · cases h

theorem copyAssigned_noDestructor {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (hc : c.constructorOnly = true) (h : copyAssigned A c = some d) : d.constructorOnly = true := by
  have hθ : SubstNoDestructor (assignSubst (Sig := Sig) A) := fun m => by
    unfold assignSubst; rfl
  unfold copyAssigned at h
  split at h
  · split at h
    · cases h; exact GTermPattern.constructorOnly_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.constructorOnly_subst hθ _ hc
    · cases h
  · cases h

theorem splitEq_noDestructor (hctx : NoDestructor ctx) {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNoDestructor ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    refine AddsNoDestructor.append (AddsNoDestructor.case ?_) (AddsNoDestructor.case ?_)
    · exact noDestructor_cons.mpr ⟨rfl, noDestructor_filterMap fun c hc d hd =>
        copyWith_noDestructor (hctx.expand c hc) hd⟩
    · exact noDestructor_cons.mpr ⟨rfl, noDestructor_nil⟩

theorem consumerCollide_noDestructor [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoDestructor.case (by simp)

theorem splitAtoms_noDestructor (hctx : NoDestructor ctx) {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [noDestructor_append]
    refine ⟨⟨noDestructor_map fun _ _ => rfl, noDestructor_filterMap fun c hc d hd =>
      copyAssigned_noDestructor (hctx.expand c hc) hd⟩,
      noDestructor_flatMap fun _ _ => noDestructor_map fun _ _ => rfl⟩
  · cases h

theorem conclusionEq_noDestructor (hctx : NoDestructor ctx) {F G : GFactPattern Sig}
    {s t : TimeMetaId} (h : checkConclusionEqReduction next ctx F G s t = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkConclusionEqReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    split at h
    · rename_i R eqs _ heqs
      split at h
      · cases h
        exact AddsNoDestructor.case (noDestructor_eqTerms (sourceFactEquations_noDestructor heqs
          (hctx.expand _ hc.1.1) (hctx.expand _ hc.1.2)))
      · cases h
    · cases h
  · cases h

theorem instantiate_noDestructor (hctx : NoDestructor ctx) {φ : NNFFormula Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφc : φ.constructorOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    dsimp only at h
    split at h
    · cases h; exact AddsNoDestructor.nil
    · rename_i ψ _ _
      split at h
      · cases h
      · rename_i hψ
        cases h
        simp only [hφc, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
          Bool.not_eq_false] at hψ
        exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨hψ, noDestructor_nil⟩)
    · cases h
  · cases h

theorem openExistsMsg_noDestructor (hctx : NoDestructor ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNoDestructor ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφc : φ.constructorOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i srt x body
      dsimp only at h
      split at h
      · cases h
        have hθ : SubstNoDestructor (openMsgSubst (Sig := Sig) x ⟨next.term⟩) := fun m => by
          unfold openMsgSubst; split <;> rfl
        refine AddsNoDestructor.case (noDestructor_cons.mpr
          ⟨NNFFormula.constructorOnly_subst body id hθ hφc, ?_⟩)
        unfold sortConditions
        split <;> simp only [noDestructor_cons, noDestructor_nil, and_true] <;> rfl
      · cases h
    · cases h
  · cases h

theorem kuLog_noDestructor [RegistryEvidence registry] (hctx : NoDestructor ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNoDestructor ctx cases := by
  unfold checkKuLogReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.constructorOnly = true := hctx.expand _ hc.2
    exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨ht,
      noDestructor_cons.mpr ⟨rfl, noDestructor_nil⟩⟩)
  · cases h

theorem kuFact_noDestructor [RegistryEvidence registry] (hctx : NoDestructor ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsNoDestructor ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.constructorOnly = true := hctx.expand _ hc.2
    exact AddsNoDestructor.case (by
      simp only [noDestructor_cons, noDestructor_nil, and_true]
      exact ⟨ht, rfl, rfl⟩)
  · cases h

theorem inLog_noDestructor [RegistryEvidence registry] (hctx : NoDestructor ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsNoDestructor ctx cases := by
  unfold checkInLogReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.constructorOnly = true := hctx.expand _ hc.2
    exact AddsNoDestructor.case (by
      simp only [noDestructor_cons, noDestructor_nil, and_true]
      exact ⟨ht, ht, rfl⟩)
  · cases h

theorem openExistsAction_noDestructor (hctx : NoDestructor ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNoDestructor ctx cases := by
  unfold checkOpenExistsAction at h
  split at h
  · rename_i hφ
    have hφc : φ.constructorOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · split at h
      · cases h
        exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨hφc, noDestructor_nil⟩)
      · cases h
    · cases h
  · cases h

theorem decomposeFormula_noDestructor (hctx : NoDestructor ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNoDestructor ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.constructorOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i l r
      cases h
      simp only [NNFFormula.constructorOnly, Bool.and_eq_true] at hφc
      exact AddsNoDestructor.case (X := [.formula l, .formula r]) (by
        simp only [noDestructor_cons, noDestructor_nil, and_true]; exact hφc)
    · rename_i l r
      cases h
      simp only [NNFFormula.constructorOnly, Bool.and_eq_true] at hφc
      exact AddsNoDestructor.append
        (AddsNoDestructor.case (X := [.formula l]) (noDestructor_cons.mpr ⟨hφc.1, noDestructor_nil⟩))
        (AddsNoDestructor.case (X := [.formula r]) (noDestructor_cons.mpr ⟨hφc.2, noDestructor_nil⟩))
    · cases h
  · cases h

end Checkers

/-! ## Source cases -/

theorem materializeFrom_noDestructor (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.constructorOnly = true) →
      NoDestructor (FactSourceCase.materializeFrom q k Fs)
  | _, [], _ => noDestructor_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeFrom, noDestructor_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeFrom_noDestructor q (k + 1) Fs fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

theorem materializeConcluded_noDestructor (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.constructorOnly = true) →
      NoDestructor (FactSourceCase.materializeConcluded q k Fs)
  | _, [], _ => noDestructor_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeConcluded, noDestructor_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeConcluded_noDestructor q (k + 1) Fs fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

/-- **The constraints of a case without destructors apply none.** -/
theorem FactSourceCase.NoDestructor.added {c : FactSourceCase Sig} (h : c.NoDestructor)
    (q : TimeMetaId) (k : Nat) : NoDestructor (c.added q k) := by
  obtain ⟨he, hi, hc, hb⟩ := h
  simp only [FactSourceCase.added, noDestructor_append]
  refine ⟨⟨⟨noDestructor_eqTerms he, materializeFrom_noDestructor q k _ hi⟩,
    materializeConcluded_noDestructor q _ _ hc⟩, ?_⟩
  revert hb
  generalize c.built = b
  intro hb
  cases b with
  | none => exact noDestructor_nil
  | some b =>
      obtain ⟨R, t⟩ := b
      obtain ⟨hR, ht⟩ := hb _ rfl
      simp only [FactSourceCase.materializeBuilt, noDestructor_cons, noDestructor_nil, and_true]
      exact ⟨hR, ht, rfl⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- A rule of the registry applies no destructor, under the scope's checks. -/
local notation "RegistryNoDestructor" =>
  registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true

theorem producerBranches_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    {F : GFactPattern Sig} (hF : F.constructorOnly = true) (slot : TimeMetaId) :
    AddsNoDestructor ctx (producerBranches registry refs next ctx F slot) := by
  intro c hc
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := ruleConstructorOnly_of_mem hreg
      ((registry.resolveSources_keepsNoDestructor hsrc.keeps F).1 lr hlr)
    exact ⟨_, rfl, noDestructor_cons.mpr ⟨rfl, withExploit_noDestructor registry
      (unifiedRuleBody_noDestructor hco (unifyFact_noDestructor _ _ hu
        ((ruleConstructorOnly_iff.mp hco).2.2.1 fp hfp) hF) _ _) _⟩⟩

theorem producerCases_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hctx : NoDestructor ctx) {F : GFactPattern Sig} (hF : F.constructorOnly = true)
    (slot : TimeMetaId) : AddsNoDestructor ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      have hk := (registry.resolveSources_keepsNoDestructor hsrc.keeps F).2 refined hrefined
      exact ⟨_, rfl, FactSourceCase.NoDestructor.added (hk hreg.1 hreg.2 hF next ctx.sourceView
        cs (noDestructor_iff.mp hctx.sourceView) hcs sc hsc) _ _⟩
    · exact producerBranches_noDestructor registry hreg refs hsrc hF slot
  · exact producerBranches_noDestructor registry hreg refs hsrc hF slot

theorem producer_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hctx : NoDestructor ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · rename_i slot hslot
    cases h
    exact producerCases_noDestructor registry hreg refs hsrc hctx
      (hctx.expand _ (factInState_of_consumedSlot? hslot)) _
  · cases h

theorem producerAt_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hctx : NoDestructor ctx) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · rename_i hm
    cases h
    exact producerCases_noDestructor registry hreg refs hsrc hctx
      (hctx.expand _ (List.contains_iff_mem.mp hm)) _
  · cases h

end Checkers

theorem conjSignedAtoms_noDestructor :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → φ.constructorOnly = true →
        ∀ sa ∈ atoms, sa.2.toTrace.constructorOnly = true
  | .atom b a, atoms, h, hφ, sa, hsa => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hsa
      subst hsa; exact hφ
  | .and l r, atoms, h, hφ, sa, hsa => by
      simp only [NNFFormula.constructorOnly, Bool.and_eq_true] at hφ
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        cases h
        rcases List.mem_append.mp hsa with hsa | hsa
        · exact conjSignedAtoms_noDestructor hl hφ.1 sa hsa
        · exact conjSignedAtoms_noDestructor hr hφ.2 sa hsa
      · cases h
  | .tt, _, h, _, _, _ | .ff, _, h, _, _, _ | .or _ _, _, h, _, _, _ | .allM _ _ _, _, h, _, _, _
  | .exM _ _ _, _, h, _, _, _ | .allT _ _, _, h, _, _, _ | .exT _ _, _, h, _, _, _ => by
      simp [conjSignedAtoms] at h

theorem FormulaAtom.renameSlot_constructorOnly (src dst : TimeMetaId) (a : FormulaAtom Sig) :
    (a.renameSlot src dst).toTrace.constructorOnly = a.toTrace.constructorOnly := by
  cases a <;> rfl

theorem unifyPartsN_noDestructor (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.constructorOnly = true → r.constructorOnly = true →
      ∀ e ∈ unifyPartsN argwise n l r, e.1.constructorOnly = true ∧ e.2.constructorOnly = true
  | 0, l, r, hl, hr, e, he => by
      simp only [unifyPartsN] at he
      split at he
      · cases he
      · simp only [List.mem_singleton] at he
        subst he; exact ⟨hl, hr⟩
  | n + 1, l, r, hl, hr, e, he => by
      simp only [unifyPartsN] at he
      split at he
      · cases he
      · split at he
        · rename_i f as g bs
          split at he
          · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
            exact unifyPartsN_noDestructor argwise n p.1 p.2
              (args_constructorOnly hl _ (List.of_mem_zip hp).1)
              (args_constructorOnly hr _ (List.of_mem_zip hp).2) e he
          · simp only [List.mem_singleton] at he
            subst he; exact ⟨hl, hr⟩
        · simp only [List.mem_singleton] at he
          subst he; exact ⟨hl, hr⟩

theorem unifyParts_noDestructor (T : GTheory Sig) {l r : Sig.GTermPattern}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : unifyParts T l r = some eqs)
    (hl : l.constructorOnly = true) (hr : r.constructorOnly = true) :
    ∀ e ∈ eqs, e.1.constructorOnly = true ∧ e.2.constructorOnly = true := by
  unfold unifyParts at h
  split at h
  · cases h
  · cases h
    exact unifyPartsN_noDestructor T.argwise _ l r hl hr

/-- A pattern the context logs `KU` of at `#j`, after its definitions, applies no destructor. -/
theorem logsKUAfter_noDestructor (T : GTheory Sig) {X : Ctx Sig} (hX : NoDestructor X)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) j = true) :
    t.constructorOnly = true := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  have hco := hX c hc
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    exact constructorOnly_of_resolveN _ _ t (hct.2 ▸ hX.resolveN T _ hco)
  · cases hct

theorem concludesKDAfter_noDestructor (T : GTheory Sig) {X : Ctx Sig} (hX : NoDestructor X)
    {t : Sig.GTermPattern} {i : TimeMetaId}
    (h : concludesKDAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) i = true) :
    t.constructorOnly = true := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  have hco := hX c hc
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    exact constructorOnly_of_resolveN _ _ t (hct.2 ▸ hX.resolveN T _ hco)
  · cases hct

theorem variantsOf_eq_none {T : GTheory Sig} (hv : T.variants = []) (f : Sig.FunSym) (n : Nat) :
    variantsOf T f n = none := by
  simp [variantsOf, hv]

theorem mem_nodePairs_nodes {ctx : Ctx Sig} {s t : TimeMetaId} {p : Node Sig × Node Sig}
    (hp : p ∈ nodePairs ctx s t) :
    (∃ x, Constraint.node x p.1 ∈ ctx) ∧ ∃ x, Constraint.node x p.2 ∈ ctx := by
  obtain ⟨h1, h2⟩ := mem_instancePairs hp
  exact ⟨⟨_, mem_nodesAt h1⟩, h2.elim (fun h => ⟨_, mem_nodesAt h⟩) fun h => ⟨_, mem_nodesAt h⟩⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- A rule of the registry applies no destructor, under the scope's checks. -/
local notation "RegistryNoDestructor" =>
  registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true

theorem stepActionEq_noDestructor (hctx : NoDestructor ctx) {A₁ A₂ : GActionPattern Sig}
    (h : checkStepActionEqReduction registry next ctx A₁ A₂ = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkStepActionEqReduction at h
  split at h
  · rename_i s t hs ht
    have h1 := hctx.expand.observed (observed_slot_mem hs)
    have h2 := hctx.expand.observed (observed_slot_mem ht)
    repeat' split at h
    all_goals (try cases h)
    exact AddsNoDestructor.case (noDestructor_eqTerms
      (actionArgEquations_noDestructor ‹actionArgEquations A₁ A₂ = some _› h1 h2))
  · cases h

theorem rewriteObserved_noDestructor (hctx : NoDestructor ctx) {A : GActionPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hA := hctx.expand.observed (observed_slot_mem hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.constructorOnly = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsNoDestructor.case (noDestructor_cons.mpr
        ⟨GActionPattern.constructorOnly_replaceP (fun _ => hd) A hA, noDestructor_nil⟩)
    · cases h

theorem rewriteFact_noDestructor (hctx : NoDestructor ctx) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkRewriteFactReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hF : F.constructorOnly = true := hctx.expand _ (factInState_of_consumedSlot? hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.constructorOnly = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsNoDestructor.case (noDestructor_cons.mpr
        ⟨GFactPattern.constructorOnly_replaceP (fun _ => hd) F hF, noDestructor_nil⟩)
    · cases h

theorem decomposeResolved_noDestructor (hctx : NoDestructor ctx) {l r : Sig.GTermPattern}
    (h : decomposeResolved registry next ctx l r = some cases) : AddsNoDestructor ctx cases := by
  unfold decomposeResolved at h
  split at h
  · rename_i heq
    have hlr : l.constructorOnly = true ∧ r.constructorOnly = true := by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
      rcases heq with heq | heq
      · have := hctx _ heq
        simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
        exact this
      · have := hctx _ heq
        simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
        exact ⟨this.2, this.1⟩
    have hl := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.1
    have hr := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.2
    dsimp only at h
    split at h
    · rename_i f as g bs hf hg
      rw [hf] at hl; rw [hg] at hr
      split at h
      · cases h
        exact AddsNoDestructor.case (noDestructor_eqTerms fun e he =>
          ⟨args_constructorOnly hl _ (List.of_mem_zip he).1,
            args_constructorOnly hr _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
      exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨by
        simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true]; exact ⟨rfl, hr⟩,
        noDestructor_nil⟩)
    · cases h
      exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨by
        simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true]; exact ⟨hl, rfl⟩,
        noDestructor_nil⟩)
    · cases h
  · cases h

theorem decomposeTermEq_noDestructor (hctx : NoDestructor ctx) {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have hfg : (GTermPattern.func f as).constructorOnly = true ∧
          (GTermPattern.func g bs).constructorOnly = true := by
        rcases hc.2 with heq | heq
        · have := hctx _ heq
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
          exact this
        · have := hctx _ heq
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
          exact ⟨this.2, this.1⟩
      split at h
      · cases h
        exact AddsNoDestructor.case (noDestructor_eqTerms fun e he =>
          ⟨args_constructorOnly hfg.1 _ (List.of_mem_zip he).1,
            args_constructorOnly hfg.2 _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · exact decomposeResolved_noDestructor registry hctx h

theorem openExistsFormula_noDestructor (hctx : NoDestructor ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNoDestructor ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.constructorOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i bound body
      split at h
      · rename_i atoms hatoms
        cases h
        refine AddsNoDestructor.case (noDestructor_map fun sa hsa => ?_)
        show (sa.2.renameSlot bound _).toTrace.constructorOnly = true
        rw [FormulaAtom.renameSlot_constructorOnly]
        exact conjSignedAtoms_noDestructor hatoms hφc sa hsa
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · cases h
          exact AddsNoDestructor.case (noDestructor_cons.mpr
            ⟨NNFFormula.constructorOnly_subst body _ SubstNoDestructor.metaVar hφc,
              noDestructor_nil⟩)
        · cases h
    · cases h
  · cases h

theorem chainUnique_noDestructor [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoDestructor.case (by simp)

theorem instanceEq_noDestructor (hctx : NoDestructor ctx) {s t : TimeMetaId}
    (h : checkInstanceEqReduction registry next ctx s t = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkInstanceEqReduction at h
  repeat' split at h
  all_goals (try cases h)
  exact AddsNoDestructor.case (noDestructor_eqTerms
    (instanceEquations_noDestructor registry _ hctx.expand s t))

theorem nodeEq_noDestructor (hctx : NoDestructor ctx) {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNoDestructor ctx cases := by
  unfold checkNodeEqReduction at h
  split at h
  · cases hps : nodePairs ctx s t with
    | nil => rw [hps] at h; cases h
    | cons p₀ ps₀ =>
      rw [hps] at h
      simp only [Option.some.injEq] at h
      subst h
      generalize p₀ :: ps₀ = ps at hps
      unfold nodeEqBranches
      split
      · refine AddsNoDestructor.case (noDestructor_eqTerms fun e he => ?_)
        obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
        obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ := mem_nodePairs_nodes (by rw [hps]; exact hp)
        unfold Node.paramEquations at he
        obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp he
        split at hx
        · cases hx
        · cases hx
          exact ⟨Node.σ_constructorOnly (hctx _ h₁) x, Node.σ_constructorOnly (hctx _ h₂) x⟩
      · exact AddsNoDestructor.nil
  · cases h

theorem solvePremiseBranches_noDestructor [RegistryEvidence registry]
    (hreg : RegistryNoDestructor) {P : GFactPattern Sig} (hP : P.constructorOnly = true)
    (t : TimeMetaId) (l : Nat) :
    AddsNoDestructor ctx (solvePremiseBranches registry next ctx P t l) := by
  intro c hc
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := ruleConstructorOnly_of_mem hreg hlr
    exact ⟨_, rfl, noDestructor_cons.mpr ⟨rfl, withExploit_noDestructor registry
      (unifiedRuleBody_noDestructor hco (unifyFact_noDestructor _ _ hu
        ((ruleConstructorOnly_iff.mp hco).2.2.1 fp (List.fst_mem_of_mem_zipIdx hfp)) hP) _ _) _⟩⟩

theorem kdPremiseBranch_noDestructor (t : TimeMetaId) (l : Nat) :
    AddsNoDestructor ctx [kdPremiseBranch next ctx t l] :=
  AddsNoDestructor.case (noDestructor_append.mpr ⟨stepRecord_noDestructor irecv_constructorOnly
    (fun _ => rfl) _, noDestructor_cons.mpr ⟨rfl, noDestructor_nil⟩⟩)

theorem solvePremise_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (hctx : NoDestructor ctx) {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    have hnc : n.constructorOnly = true := hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))
    split at h
    · rename_i P hP
      have hPc := Node.premise?_constructorOnly hnc hP
      split at h
      · cases h; exact kdPremiseBranch_noDestructor t l
      · cases h; exact solvePremiseBranches_noDestructor registry hreg hPc t l
    · cases h
  · cases h

theorem edgeUnique_noDestructor {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsNoDestructor ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNoDestructor.nil | exact AddsNoDestructor.case (by simp)

theorem solveAction_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (hctx : NoDestructor ctx) {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hm
    have hA := hctx.expand.observed (List.contains_iff_mem.mp hm)
    split at h
    · rename_i n hn
      cases h
      exact nodeActionBranches_noDestructor registry
        (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hA
    · cases h
      exact actionOriginBranches_noDestructor registry hreg hA _
  · cases h

theorem splitNotBefore_noDestructor {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNoDestructor ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNoDestructor.append (AddsNoDestructor.case (by simp)) (AddsNoDestructor.case (by simp))
  · cases h

theorem kdSource_noDestructor [RegistryEvidence registry] (hctx : NoDestructor ctx)
    {u : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKdSourceReduction registry next ctx u s = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkKdSourceReduction kdSourceBranch at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    have hu : u.constructorOnly = true := hctx.expand _ hc.2
    cases h
    refine AddsNoDestructor.case (noDestructor_append.mpr ⟨?_, ?_⟩)
    · exact noDestructor_append.mpr ⟨stepRecord_noDestructor irecv_constructorOnly
        (fun _ => rfl) _, noDestructor_cons.mpr ⟨rfl, noDestructor_nil⟩⟩
    · exact noDestructor_cons.mpr ⟨by
        simp only [Constraint.constructorOnly, Bool.and_eq_true]; exact ⟨rfl, hu⟩,
        noDestructor_nil⟩
  · cases h

theorem kdChainStep_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (hctx : NoDestructor ctx) {t : Sig.GTermPattern} {c : TimeMetaId} {u : Sig.GTermPattern}
    {s : TimeMetaId} (h : checkChainStepReduction registry next ctx t c u s = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkChainStepReduction at h
  split at h
  · rename_i hm
    have htu := hctx _ (List.contains_iff_mem.mp hm)
    simp only [Constraint.constructorOnly, Bool.and_eq_true] at htu
    have hres := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) htu.1
    have hresu := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) htu.2
    cases h
    unfold chainStepBranches
    refine AddsNoDestructor.append ?_ ?_
    · split
      · rename_i eqs heqs
        exact AddsNoDestructor.case (noDestructor_eqTerms
          (unifyParts_noDestructor _ heqs hres hresu))
      · exact AddsNoDestructor.nil
    · intro c' hc'
      obtain ⟨lr, hlr, hc'⟩ := List.mem_filterMap.mp hc'
      have hco := ruleConstructorOnly_of_mem hreg hlr
      split at hc'
      · rename_i carrier ks ρ hd
        obtain ⟨hcar, hρ⟩ := destruction?_noDestructor hco hd
        split at hc'
        · cases hc'
        · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc'
          have hf := unifyTerm_noDestructor _ _ _ _ _ _ hfound hcar hres .nil
          refine ⟨_, rfl, noDestructor_append.mpr ⟨noDestructor_append.mpr
            ⟨chainNode_noDestructor registry hco (hf.1.toSubstOffset _) _ _ _ _,
              Unified.equations_noDestructor hf _⟩,
            noDestructor_cons.mpr ⟨?_, noDestructor_nil⟩⟩⟩
          simp only [Constraint.constructorOnly, Bool.and_eq_true]
          exact ⟨GTermPattern.constructorOnly_subst (hf.1.toSubstOffset _) ρ hρ, htu.2⟩
      · cases hc'
  · cases h

theorem chainStep_noDestructor [RegistryEvidence registry] (hreg : RegistryNoDestructor)
    (hctx : NoDestructor ctx) {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkChainStepAtReduction at h
  split at h
  · split at h
    · rename_i a u ha hu
      have hac : a.constructorOnly = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp ha
        exact Node.conclusion?_constructorOnly (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have huc : u.constructorOnly = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp hu
        exact Node.premise?_constructorOnly (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have hres := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hac
      have hresu := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) huc
      cases h
      unfold chainStepAtBranches
      refine AddsNoDestructor.append ?_ ?_
      · split
        · rename_i eqs heqs
          exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨rfl, noDestructor_eqTerms
            (unifyParts_noDestructor _ heqs hres hresu)⟩)
        · exact AddsNoDestructor.nil
      · intro c' hc'
        obtain ⟨lr, hlr, hc'⟩ := List.mem_flatMap.mp hc'
        have hco := ruleConstructorOnly_of_mem hreg hlr
        split at hc'
        · obtain ⟨⟨P, kd⟩, hP, hc'⟩ := List.mem_filterMap.mp hc'
          dsimp only at hc'
          split at hc'
          · rename_i carrier
            have hcar : carrier.constructorOnly = true :=
              (ruleConstructorOnly_iff.mp hco).1 _ (List.fst_mem_of_mem_zipIdx hP)
            split at hc'
            · cases hc'
            · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc'
              have hf := unifyTerm_noDestructor _ _ _ _ _ _ hfound hcar hres .nil
              exact ⟨_, rfl, noDestructor_cons.mpr ⟨rfl, noDestructor_append.mpr
                ⟨noDestructor_append.mpr ⟨withExploit_noDestructor registry
                  (stepRecord_noDestructor hco (hf.1.toSubstOffset _) _) _,
                  Unified.equations_noDestructor hf _⟩,
                  noDestructor_cons.mpr ⟨rfl, noDestructor_nil⟩⟩⟩⟩
          · cases hc'
        · cases hc'
    · cases h
  · cases h

theorem irreducibleEq_noDestructor (hctx : NoDestructor ctx) {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkIrreducibleEqReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    have hp : p.constructorOnly = true := hctx _ hc.1.2
    have hq : q.constructorOnly = true := hctx _ hc.2
    split at h
    · rename_i f as g bs
      dsimp only at h
      split at h
      · cases h
        exact AddsNoDestructor.case (noDestructor_eqTerms fun e he =>
          ⟨args_constructorOnly hp _ (List.of_mem_zip he).1,
            args_constructorOnly hq _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · cases h

theorem kuImplicit_noDestructor (hctx : NoDestructor ctx) {transparent : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkKuImplicitReduction at h
  split at h
  · rename_i f as
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func f as).constructorOnly = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_noDestructor registry.theory hctx.expand hm
      cases h
      exact AddsNoDestructor.case (kuImplicitAdded_noDestructor _ _ _ _ (args_constructorOnly ht))
    · cases h
  · cases h

theorem kuUnique_noDestructor {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNoDestructor.case (by simp)
  · cases h

theorem kdUnique_noDestructor {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNoDestructor.case (by simp)
  · cases h

theorem kdBeforeKuAfter_noDestructor (hctx : NoDestructor ctx) {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : kdBeforeKuAfter registry heads next ctx t i j = some cases) :
    AddsNoDestructor ctx cases := by
  unfold kdBeforeKuAfter at h
  dsimp only at h
  split at h
  · rename_i hlog
    have ht := logsKUAfter_noDestructor registry.theory hctx.expand hlog
    split at h
    · cases h
      exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨rfl,
        coerceAtSlot_noDestructor registry heads ht j⟩)
    · split at h
      · cases h
        exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨ht,
          coerceAtSlot_noDestructor registry heads ht j⟩)
      · cases h
  · cases h

theorem kdBeforeKu_noDestructor (hctx : NoDestructor ctx) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hm
      have ht : t.constructorOnly = true := hctx.expand _ (List.contains_iff_mem.mp hm)
      split at h
      · cases h
        exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨rfl,
          coerceAtSlot_noDestructor registry heads ht j⟩)
      · split at h
        · cases h
          exact AddsNoDestructor.case (noDestructor_cons.mpr ⟨ht,
            coerceAtSlot_noDestructor registry heads ht j⟩)
        · exact kdBeforeKuAfter_noDestructor registry hctx h
    · exact kdBeforeKuAfter_noDestructor registry hctx h
  · cases h

theorem substitute_noDestructor (hctx : NoDestructor ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesNoDestructor cases := by
  have hsub : ∀ t', t'.constructorOnly = true →
      NoDestructor (ctx.map (Constraint.substitute registry.theory x t')) := fun t' ht' =>
    noDestructor_map fun c hc => Constraint.constructorOnly_substitute _ ht' c (hctx c hc)
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i heq
      cases h
      have ht : t.constructorOnly = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true] at this
          exact this.1
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hsub t ht
    · split at h
      · rename_i heq
        cases h
        have ht : t.constructorOnly = true := by
          obtain ⟨e, he, hee⟩ := List.any_eq_true.mp heq
          have := ctxEqPairs_noDestructor registry.theory hctx e he
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hee
          rcases hee with rfl | rfl
          · exact this.2
          · exact this.1
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact noDestructor_append.mpr ⟨noDestructor_cons.mpr ⟨by
          simp only [Constraint.constructorOnly_eqTerm, Bool.and_eq_true]; exact ⟨rfl, ht⟩,
          noDestructor_nil⟩, hsub t ht⟩
      · cases h

theorem solveFor_eq_none (hg : registry.theory.groups = []) {l r : Sig.GTermPattern}
    {x : TermMetaId} {t : Sig.GTermPattern} :
    checkSolveForReduction registry next ctx l r x t = none := by
  simp [checkSolveForReduction, hg]

theorem variants_eq_none (hv : registry.theory.variants = []) {l r : Sig.GTermPattern} :
    checkVariantsReduction registry next ctx l r = none := by
  unfold checkVariantsReduction
  split
  · dsimp only
    split
    · rw [variantsOf_eq_none hv]
    · rfl
  · rfl

theorem defVariants_eq_none (hv : registry.theory.variants = []) {x : TermMetaId}
    {t : Sig.GTermPattern} : checkDefVariantsReduction registry next ctx x t = none := by
  unfold checkDefVariantsReduction
  simp only []
  split
  · split
    · rw [variantsOf_eq_none hv]
    · rfl
  · rfl

theorem sortVariants_eq_none (hv : registry.theory.variants = [])
    {c : GTermCondition Sig.toGTermSignature} :
    checkSortVariantsReduction registry next ctx c = none := by
  unfold checkSortVariantsReduction
  split
  · dsimp only
    split
    · rw [variantsOf_eq_none hv]
    · rfl
  · rfl

theorem normalize_noDestructor (hctx : NoDestructor ctx) {p q : Sig.GTermPattern}
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesNoDestructor cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    have hpq : p.constructorOnly = true → q.constructorOnly = true := fun hp =>
      hc.2.resolve_left (by rw [hp]; decide)
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact noDestructor_map fun d hd => Constraint.constructorOnly_replaceP hpq d (hctx d hd)
  · cases h

/-- **The leaves of a source table apply no destructor.**  An entry's case is one of them,
renamed into the using context.  The empty table has none. -/
def TableNoDestructor (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, NoDestructor leaf

theorem tableSolveActionCases?_noDestructor [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableNoDestructor table) (hctx : NoDestructor ctx)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsNoDestructor ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, hu, hcs⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hcs
    split at hcs
    · rename_i happ
      cases hcs
      have hA : A.constructorOnly = true := by
        unfold SourceEntry.useAt? at hu
        cases hga : e.goalAction? with
        | none => rw [hga] at hu; cases hu
        | some As =>
          obtain ⟨A₀, s₀⟩ := As
          rw [hga] at hu
          obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hu
          have hsound := GActionPattern.matchActionPat_sound hσ
          unfold SourceEntry.goalAction? at hga
          split at hga
          · rename_i A₁ s₁ rest hgoal
            simp only [Option.some.injEq, Prod.mk.injEq] at hga
            obtain ⟨rfl, rfl⟩ := hga
            simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happ
            have hg := List.all_eq_true.mp happ.1.1.1 _ (by rw [hgoal]; exact List.mem_cons_self ..)
            simp only [Bool.and_eq_true] at hg
            have hm := hg.2
            simp only [Constraint.rename, NNFFormula.subst, FormulaAtom.subst, Constraint.foundIn,
              List.contains_iff_mem, EntryUse.termOf] at hm
            rw [hsound] at hm
            exact hctx.expand _ hm
          · cases hga
      have hθ : SubstNoDestructor u.termOf := by
        unfold SourceEntry.useAt? at hu
        split at hu
        · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hu
          exact matchActionPat_noDestructor hσ hA
        · cases hu
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      refine ⟨_, rfl, (noDestructor_map fun d hd => ?_).filter _⟩
      unfold SourceEntry.renameAt
      refine Constraint.constructorOnly_rename (fun m => ?_) _ d (ht e he leaf hleaf d hd)
      unfold useSubst
      split
      · exact hθ m
      · rfl
    · cases hcs
  · cases h

theorem unionPatternParts_noDestructor (u : Sig.FunSym) :
    ∀ (p : Sig.GTermPattern), p.constructorOnly = true →
      ∀ q ∈ unionPatternParts u p, q.constructorOnly = true
  | .func f [a, b], hp, q, hq => by
      have ha := args_constructorOnly hp a (by simp)
      have hb := args_constructorOnly hp b (by simp)
      simp only [unionPatternParts] at hq
      split at hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact unionPatternParts_noDestructor u a ha q hq
        · exact unionPatternParts_noDestructor u b hb q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hp
  | .metaVar _, hp, q, hq | .concrete _, hp, q, hq | .func _ [], hp, q, hq
  | .func _ [_], hp, q, hq | .func _ (_ :: _ :: _ :: _), hp, q, hq => by
      simp only [unionPatternParts, List.mem_singleton] at hq; subst hq; exact hp

theorem kuUnion_noDestructor (hctx : NoDestructor ctx) {unions : List Sig.FunSym}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNoDestructor ctx cases := by
  unfold checkKuUnionReduction at h
  split at h
  · rename_i u a b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func u [a, b]).constructorOnly = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_noDestructor registry.theory hctx.expand hm
      cases h
      exact AddsNoDestructor.case (kuImplicitAdded_noDestructor _ _ _ _ fun q hq =>
        unionPatternParts_noDestructor u _ ht q (List.mem_of_mem_filter hq))
    · cases h
  · cases h

end Checkers

/-! ## Every reduction keeps a context without destructors -/

/-- **Every case of a reduction applies no destructor**, from a context that applies none, on a
registry whose rules apply none and whose carrier has no table of variants and no group, with
sources that keep a context without destructors. -/
theorem checkReductionFrom_noDestructor (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NoDestructor ctx) (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesNoDestructor cases := by
  cases r with
  | producer F => exact (producer_noDestructor registry hreg refs hsrc hctx h).cases hctx
  | producerAt F slot => exact (producerAt_noDestructor registry hreg refs hsrc hctx h).cases hctx
  | substitute x t => exact substitute_noDestructor registry hctx h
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
  | normalize p q => exact normalize_noDestructor registry hctx h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _ => cases h
  | consumes A L off => exact (consumes_noDestructor registry hctx h).cases hctx
  | actionOrigin A => exact (actionOrigin_noDestructor registry hreg hctx h).cases hctx
  | freshUnique n => exact (freshUnique_noDestructor registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_noDestructor hctx h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_noDestructor hctx h).cases hctx
  | stepActionEq A₁ A₂ => exact (stepActionEq_noDestructor registry hctx h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_noDestructor hctx h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_noDestructor hctx h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_noDestructor registry hctx h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_noDestructor hctx h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_noDestructor registry h).cases hctx
  | actionOriginAt A slot => exact (actionOriginAt_noDestructor registry hreg hctx h).cases hctx
  | splitEq a b => exact (splitEq_noDestructor hctx h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_noDestructor registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_noDestructor registry hctx h).cases hctx
  | conclusionEq F G s t => exact (conclusionEq_noDestructor hctx h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_noDestructor registry hctx h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_noDestructor hctx h).cases hctx
  | kuLog t s => exact (kuLog_noDestructor registry hctx h).cases hctx
  | kuFact t j => exact (kuFact_noDestructor registry hctx h).cases hctx
  | inLog t s => exact (inLog_noDestructor registry hctx h).cases hctx
  | instanceEq s t => exact (instanceEq_noDestructor registry hctx h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_noDestructor h).cases hctx
  | kdSource u s => exact (kdSource_noDestructor registry hctx h).cases hctx
  | kdChainStep t c u s => exact (kdChainStep_noDestructor registry hreg hctx h).cases hctx
  | nodeEq s t => exact (nodeEq_noDestructor hctx h).cases hctx
  | solvePremise t l => exact (solvePremise_noDestructor registry hreg hctx h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_noDestructor h).cases hctx
  | solveAction s A => exact (solveAction_noDestructor registry hreg hctx h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_noDestructor registry hctx h).cases hctx
  | chainStep s k t l => exact (chainStep_noDestructor registry hreg hctx h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep applies no destructor**, from a
context that applies none, with the scope's conditions of `checkReductionFrom_noDestructor`, and
a source table whose leaves apply none. -/
theorem checkReductionFromR_noDestructor (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (D : CriteriaData Sig) (ht : TableNoDestructor D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NoDestructor ctx) (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesNoDestructor cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_noDestructor registry hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_noDestructor registry hctx hi).cases hctx
  | kuUnique t i j => exact (kuUnique_noDestructor registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_noDestructor registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_noDestructor registry hctx h).cases hctx
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_noDestructor registry hreg hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_noDestructor registry ht hctx hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_noDestructor registry hreg hv hg refs hsrc hctx h

/-! ## The leaves the search reaches -/

/-- **No leaf of a search from a context without destructors applies one** (`NoDestructor`): no
pattern of its nodes, facts, actions, equations, sort conditions, chains and formulas, and no rule
of a node or of a step recorded loosely.  On a registry whose rules apply none, over a carrier
without a table of variants and without a group, with sources that keep a context without
destructors (`DestructorFreeSources`) and a source table whose leaves apply none
(`TableNoDestructor`).  Every move the search takes is checked (`mem_acceptedMoves_pruned`), and
every case of a checked reduction applies no destructor (`checkReductionFromR_noDestructor`). -/
theorem SearchReachable.noDestructor {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (hsrc : DestructorFreeSources refs) (ht : TableNoDestructor D.table)
    (hseed : ctx₀.constructorOnlyB = true)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) : NoDestructor l.ctx := by
  induction hl with
  | root => exact noDestructor_iff.mpr hseed
  | step _ _ hhead hk ih =>
      have hm := mem_acceptedMoves_pruned (List.mem_of_head? hhead)
      have hc := List.mem_of_getElem? hk
      rcases hm with hm | hm
      · obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
        exact checkReductionFromR_noDestructor registry hreg hv hg refs hsrc D ht ih hcs _
          (List.mem_of_mem_filter hc)
      · obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
        exact checkReductionFrom_noDestructor registry hreg hv hg refs hsrc ih hcs _
          (List.mem_of_mem_filter hc)

end Tamalean.Core.Refutation.Search
