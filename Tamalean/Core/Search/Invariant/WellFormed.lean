import Tamalean.Core.Search.Invariant.NoDestructor
import Tamalean.Core.Proof.Sources.WellFormedSources

/-!
# Every context the checker reaches applies each symbol at its arity

A context is well formed when every application in it is at its symbol's declared arity: in
every pattern, fact and action of its constraints, a node's instance included
(`Constraint.wellFormed`, `Ctx.wellFormedB`).  The completeness statements are for a seed that is
well formed (`Search.SeedScope`); this module shows that every context the checker reaches from
such a seed is too (`Reached.wellFormed`).  So two applications of one symbol in such a context
have one number of arguments, and the decomposition of an equation between them is always
defined.  Tamarin's terms are well formed by construction: its signature fixes each symbol's
arity, and its parser checks every application.

The proof is the one that no context applies a destructor (`NoDestructor.lean`), lemma for
lemma, for the other half of a term's shape: one syntactic lemma per checker.  A case of a
reduction is the context with constraints in front that are built from the context's patterns,
the patterns of the registry's rules and new metavariables (`AddsWellFormed`), or the context
with a definition substituted, a term rewritten, or a constraint dropped.  The rules are well
formed by their validity (`GLawfulProtocolRule.valid`), so this needs no condition on the
registry.  What a plan supplies and the checker does not read off the context is a datum of the
reduction itself: the bindings of an instance and the target of a rewriting.  The checker does
not ask anything of those; `Reached` follows only reductions whose data are well formed
(`Reduction.dataWellFormed`), and the search proposes no other.  The model's sources and its
source table add patterns of their own: the scope takes of them that they keep a context well
formed (`WellFormedSources`, `TableWellFormed`).  The carrier has no table of variants and no
group, so the reductions that read one accept nothing.

**The normal form.**  No reduction in the scope writes a normal form it computes: a rewriting
(`Reduction.normalize`) takes its target from the plan, a datum, and the variant splits and the
group's solution accept nothing.  Outside the scope they do.  An AC carrier flattens a symbol's
nested applications and sorts the factors (`GTheory.acCanon`); the normalizers of the code rebuild
them as a comb of binary applications (`Spine.rebuild`), at the symbol's arity, but the invariant
would need that of every carrier and of every entry of its tables of variants, which no law of a
carrier states.  So it keeps the scope's condition on the carrier (`Search.ModelScope.theory`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Well-formed contexts -/

/-- **Every constraint of `X` is well formed** (`Constraint.wellFormed`). -/
def WellFormed (X : Ctx Sig) : Prop := ∀ c ∈ X, c.wellFormed = true

theorem wellFormed_iff {X : Ctx Sig} : WellFormed X ↔ X.wellFormedB = true := by
  simp only [WellFormed, Ctx.wellFormedB, List.all_eq_true]

@[simp] theorem wellFormed_nil : WellFormed ([] : Ctx Sig) := nofun

@[simp] theorem wellFormed_cons {c : Constraint Sig} {X : Ctx Sig} :
    WellFormed (c :: X) ↔ c.wellFormed = true ∧ WellFormed X :=
  List.forall_mem_cons

@[simp] theorem wellFormed_append {X Y : Ctx Sig} :
    WellFormed (X ++ Y) ↔ WellFormed X ∧ WellFormed Y :=
  List.forall_mem_append

theorem wellFormed_map {α : Type} {f : α → Constraint Sig} {L : List α}
    (h : ∀ a ∈ L, (f a).wellFormed = true) : WellFormed (L.map f) :=
  List.forall_mem_map.mpr h

theorem WellFormed.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : WellFormed X) :
    WellFormed (X.filter p) :=
  fun c hc => h c (List.mem_of_mem_filter hc)

theorem wellFormed_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.wellFormed = true) :
    WellFormed (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem wellFormed_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, WellFormed (f a)) : WellFormed (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

/-- **The expansion of a well-formed context is well formed**: a node's record is
where the node applies none (`Node.record_wellFormed`). -/
theorem WellFormed.expand {ctx : Ctx Sig} (h : WellFormed ctx) : WellFormed ctx.expand := by
  intro c hc
  rcases Ctx.mem_expand hc with hc | ⟨s, n, hn, hc⟩ | ⟨s, k, t, l, -, rfl⟩
  · exact h c hc
  · exact Node.record_wellFormed (h _ hn) s c hc
  · rfl

theorem WellFormed.sourceView {ctx : Ctx Sig} (h : WellFormed ctx) :
    WellFormed ctx.sourceView := by
  unfold Ctx.sourceView
  split
  · exact wellFormed_append.mpr ⟨h.expand, h.filter _⟩
  · exact h

theorem WellFormed.observed {X : Ctx Sig} (h : WellFormed X) {A : GActionPattern Sig}
    {s : TimeMetaId} (hm : Constraint.observed A s ∈ X) : A.wellFormed = true :=
  h _ hm

/-! ## The definitions of a context -/

/-- **Every definition defines its metavariable as a well-formed pattern.** -/
def DefsWellFormed (defs : List (TermMetaId × Sig.GTermPattern)) : Prop :=
  ∀ d ∈ defs, d.2.wellFormed = true

theorem alignArgwise_wellFormed (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.wellFormed = true → r.wellFormed = true →
      ∀ e ∈ alignArgwise argwise n l r, e.1.wellFormed = true ∧ e.2.wellFormed = true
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
                  have hl' := (GTermPattern.wellFormed_func f as ▸ hl)
                  have hr' := (GTermPattern.wellFormed_func g bs ▸ hr)
                  simp only [Bool.and_eq_true, List.all_eq_true] at hl' hr'
                  exact alignArgwise_wellFormed argwise n p.1 p.2
                    (hl'.2 _ (List.of_mem_zip hp).1) (hr'.2 _ (List.of_mem_zip hp).2) e he
                · cases he
            | metaVar _ | fresh _ | const _ => cases he
        | metaVar _ | fresh _ | const _ => cases he

theorem ctxEqPairs_wellFormed (T : GTheory Sig) {ctx : Ctx Sig} (h : WellFormed ctx) :
    ∀ e ∈ ctxEqPairs T ctx, e.1.wellFormed = true ∧ e.2.wellFormed = true := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  have hco := h c hc
  split at he
  · rename_i a b
    simp only [Constraint.wellFormed, NNFFormula.wellFormed, FormulaAtom.toTrace,
      TraceFormula.wellFormed, Bool.and_eq_true] at hco
    exact alignArgwise_wellFormed T.argwise _ a b hco.1 hco.2 e he
  · cases he

theorem DefsWellFormed.defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsWellFormed defs) : SubstWellFormed (defsSubst defs) := by
  intro m
  unfold Checker.defsSubst
  split
  · rename_i d hd
    exact h d (List.mem_of_find?_eq_some hd)
  · rfl

theorem DefsWellFormed.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsWellFormed defs) :
    ∀ (n : Nat) (p : Sig.GTermPattern), p.wellFormed = true →
      (resolveN defs n p).wellFormed = true
  | 0, p, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN]
      split
      · exact hp
      · exact h.resolveN n _ (GTermPattern.wellFormed_subst h.defsSubst p hp)

/-- **A pattern whose resolution is well formed is well formed**: resolving only replaces
metavariables. -/
theorem wellFormed_of_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), (resolveN defs n p).wellFormed = true →
      p.wellFormed = true
  | 0, _, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN] at hp
      split at hp
      · exact hp
      · exact (GTermPattern.wellFormed_of_subst p
          (wellFormed_of_resolveN defs n _ hp)).1

theorem orientWith_wellFormed {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (hd : orientWith defs e = some d)
    (he : e.1.wellFormed = true ∧ e.2.wellFormed = true) :
    d.2.wellFormed = true := by
  obtain ⟨l, r⟩ := e
  cases l <;> cases r <;>
    simp only [orientWith] at hd
  all_goals first
    | (split_ifs at hd <;> (cases hd; rfl))
    | (cases hd; exact he.2)
    | (cases hd; exact he.1)
    | cases hd

theorem addDef_wellFormed {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsWellFormed defs) {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e.1.wellFormed = true ∧ e.2.wellFormed = true) :
    DefsWellFormed (addDef defs e) := by
  unfold addDef
  split
  · exact h
  · rename_i d hd
    split
    · exact h
    · exact List.forall_mem_cons.mpr ⟨orientWith_wellFormed hd he, h⟩

/-- **The definitions of a well-formed context define well-formed patterns.** -/
theorem ctxDefs_wellFormed (T : GTheory Sig) {ctx : Ctx Sig} (h : WellFormed ctx) :
    DefsWellFormed (ctxDefs T ctx) := by
  unfold ctxDefs
  have hp := ctxEqPairs_wellFormed T h
  generalize ctxEqPairs T ctx = ps at hp
  have : ∀ e ∈ ps.reverse, e.1.wellFormed = true ∧ e.2.wellFormed = true :=
    fun e he => hp e (List.mem_reverse.mp he)
  generalize ps.reverse = qs at this
  suffices ∀ (acc : List (TermMetaId × Sig.GTermPattern)), DefsWellFormed acc →
      DefsWellFormed (qs.foldl addDef acc) from this [] nofun
  induction qs with
  | nil => exact fun _ h => h
  | cons e es ih =>
      intro acc hacc
      exact ih (fun e' he' => this e' (List.mem_cons_of_mem _ he'))
        _ (addDef_wellFormed hacc (this e (List.mem_cons_self ..)))

/-- The resolution of a well-formed pattern in a well-formed context is well formed. -/
theorem WellFormed.resolveN (T : GTheory Sig) {ctx : Ctx Sig} (h : WellFormed ctx)
    (n : Nat) {p : Sig.GTermPattern} (hp : p.wellFormed = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).wellFormed = true :=
  (ctxDefs_wellFormed T h).resolveN n p hp

/-! ## Unification -/

/-- **What a unification has found is well formed**: the patterns it binds, and both sides
of each equation it kept. -/
def UnifiedWellFormed (u : Unified Sig) : Prop :=
  u.1.WellFormed ∧ ∀ e ∈ u.2, e.1.wellFormed = true ∧ e.2.wellFormed = true

theorem UnifiedWellFormed.nil : UnifiedWellFormed (Sig := Sig) ([], []) :=
  ⟨nofun, nofun⟩

theorem UnifiedWellFormed.keep {u : Unified Sig} (hu : UnifiedWellFormed u)
    {l r : Sig.GTermPattern} (hl : l.wellFormed = true) (hr : r.wellFormed = true) :
    UnifiedWellFormed (u.1, (l, r) :: u.2) :=
  ⟨hu.1, List.forall_mem_cons.mpr ⟨⟨hl, hr⟩, hu.2⟩⟩

theorem GTermPattern.args_wellFormed {f : Sig.FunSym} {xs : List Sig.GTermPattern}
    (h : (GTermPattern.func f xs).wellFormed = true) :
    ∀ x ∈ xs, x.wellFormed = true := by
  simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

mutual

/-- **Unifying two well-formed patterns finds well-formed ones**: it binds a parameter to a part of
the goal, and keeps an equation of a part of the rule's pattern with a part of the goal. -/
theorem unifyTerm_wellFormed (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted p q u = some u' →
      p.wellFormed = true → q.wellFormed = true → UnifiedWellFormed u →
      UnifiedWellFormed u'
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
  | .fresh _, .fresh _, u, u', h, hp, hq, hu | .const _, .const _, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h
      split at h
      · cases h; exact hu
      · cases h; exact hu.keep hp hq
  | .fresh _, .metaVar _, u, u', h, hp, hq, hu | .fresh _, .const _, u, u', h, hp, hq, hu
  | .fresh _, .func _ _, u, u', h, hp, hq, hu | .const _, .metaVar _, u, u', h, hp, hq, hu
  | .const _, .fresh _, u, u', h, hp, hq, hu | .const _, .func _ _, u, u', h, hp, hq, hu
  | .func _ _, .metaVar _, u, u', h, hp, hq, hu | .func _ _, .fresh _, u, u', h, hp, hq, hu
  | .func _ _, .const _, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h; cases h; exact hu.keep hp hq
  | .func f xs, .func g ys, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h
      split at h
      · exact unifyTermList_wellFormed T sorted xs ys u u' h (GTermPattern.args_wellFormed hp)
          (GTermPattern.args_wellFormed hq) hu
      · cases h; exact hu.keep hp hq

/-- `unifyTerm_wellFormed`, argument by argument. -/
theorem unifyTermList_wellFormed (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted xs ys u = some u' →
      (∀ x ∈ xs, x.wellFormed = true) → (∀ y ∈ ys, y.wellFormed = true) →
      UnifiedWellFormed u → UnifiedWellFormed u'
  | [], [], u, u', h, _, _, hu => by
      simp only [unifyTermList, Option.some.injEq] at h; exact h ▸ hu
  | x :: xs, y :: ys, u, u', h, hx, hy, hu => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact unifyTermList_wellFormed T sorted xs ys u₁ u' h₂
        (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (unifyTerm_wellFormed T sorted x y u u₁ h₁ (hx x (List.mem_cons_self ..))
          (hy y (List.mem_cons_self ..)) hu)
  | [], _ :: _, _, _, h, _, _, _ => by simp [unifyTermList] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [unifyTermList] at h

end

theorem unifyFact_wellFormed (T : GTheory Sig) (sorted : List TermMetaId)
    {F G : GFactPattern Sig} {u : Unified Sig} (h : unifyFact T sorted F G = some u)
    (hF : F.wellFormed = true) (hG : G.wellFormed = true) : UnifiedWellFormed u := by
  cases F <;> cases G <;> simp only [unifyFact] at h <;>
    first
      | exact unifyTerm_wellFormed T sorted _ _ _ _ h hF hG .nil
      | (split at h
         · exact unifyTermList_wellFormed T sorted _ _ _ _ h
             (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hF).2)
             (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hG).2) .nil
         · cases h)
      | cases h

theorem unifyAction_wellFormed (T : GTheory Sig) (sorted : List TermMetaId)
    {A B : GActionPattern Sig} {u : Unified Sig} (h : unifyAction T sorted A B = some u)
    (hA : A.wellFormed = true) (hB : B.wellFormed = true) :
    UnifiedWellFormed u := by
  cases A <;> cases B <;> simp only [unifyAction] at h <;>
    first
      | exact unifyTerm_wellFormed T sorted _ _ _ _ h hA hB .nil
      | (split at h
         · exact unifyTermList_wellFormed T sorted _ _ _ _ h
             (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hA).2)
             (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hB).2) .nil
         · cases h)
      | cases h

theorem Unified.equations_wellFormed {u : Unified Sig} (hu : UnifiedWellFormed u) (off : Nat) :
    WellFormed (u.equations off) := by
  refine wellFormed_filterMap fun e he c hc => ?_
  have he' := hu.2 e (List.mem_reverse.mp he)
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc
    simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true]
    exact ⟨GTermPattern.wellFormed_subst (hu.1.toSubstOffset off) _ he'.1, he'.2⟩

/-! ## What the reductions that add a step add -/

theorem matchedRuleBody_wellFormed {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    (hσ : σ.WellFormed) (off : Nat) (p : TimeMetaId) :
    WellFormed (matchedRuleBody lr σ off p) := by
  have hθ := hσ.toSubstOffset off
  have hr := ruleWellFormed_iff lr
  refine wellFormed_cons.mpr ⟨Node.wellFormed_ofSubst lr hθ,
    wellFormed_append.mpr ⟨wellFormed_map fun c hc => ?_, wellFormed_map fun A hA => ?_⟩⟩
  · exact GTermCondition.wellFormed_subst hθ c (hr.2.2.2 c hc)
  · exact GActionPattern.wellFormed_subst hθ A (hr.2.1 A hA)

theorem unifiedRuleBody_wellFormed {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hu : UnifiedWellFormed u) (off : Nat)
    (p : TimeMetaId) : WellFormed (unifiedRuleBody lr u off p) :=
  wellFormed_append.mpr ⟨matchedRuleBody_wellFormed hu.1 off p,
    Unified.equations_wellFormed hu off⟩

theorem nodeBody_wellFormed {n : Node Sig} (hn : n.wellFormed = true) (p : TimeMetaId) :
    WellFormed (nodeBody n p) :=
  wellFormed_cons.mpr ⟨hn, wellFormed_append.mpr
    ⟨wellFormed_map fun _ hc => Node.side_wellFormed hn hc,
      wellFormed_map fun _ hA => Node.action_wellFormed hn hA⟩⟩

theorem exploitPremises_wellFormed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {n : Node Sig} (hn : n.wellFormed = true) (s : TimeMetaId) (base : Nat) :
    WellFormed (exploitPremises registry n s base) := by
  refine wellFormed_flatMap fun ⟨P, l⟩ hP => ?_
  have hPc := Node.premise_wellFormed hn (List.fst_mem_of_mem_zipIdx hP)
  have hone : ∀ (R : GLawfulProtocolRule Sig) (t : Sig.GTermPattern), t.wellFormed = true →
      (Node.mk R [t]).wellFormed = true := fun R t ht => by
    simp [Node.wellFormed, ht]
  cases P with
  | KU t =>
      simp only [exploitAt]
      split
      · exact wellFormed_cons.mpr ⟨hPc, wellFormed_cons.mpr ⟨rfl, wellFormed_nil⟩⟩
      · exact wellFormed_nil
  | In t =>
      simp only [exploitAt]
      split
      · refine wellFormed_append.mpr ⟨nodeBody_wellFormed (hone _ t hPc)
          _, ?_⟩
        simp only [wellFormed_cons, wellFormed_nil, and_true]
        exact ⟨rfl, hPc, rfl⟩
      · exact wellFormed_nil
  | Fr t =>
      simp only [exploitAt]
      split
      · exact wellFormed_append.mpr ⟨nodeBody_wellFormed (hone _ t hPc) _,
          by simp only [wellFormed_cons, wellFormed_nil, and_true]; rfl⟩
      · exact wellFormed_nil
  | _ => simp [exploitAt]

theorem withExploit_wellFormed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : WellFormed body) (base : Nat) :
    WellFormed (withExploit registry body base) := by
  unfold withExploit
  split
  · rename_i s n rest
    exact wellFormed_append.mpr ⟨h, exploitPremises_wellFormed registry
      (wellFormed_cons.mp h).1 s base⟩
  · exact h

theorem stepRecord_wellFormed {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern}
    (hσ : SubstWellFormed σ) (d : TimeMetaId) : WellFormed (stepRecord lr σ d) := by
  have hn := Node.wellFormed_ofSubst lr hσ
  exact wellFormed_cons.mpr ⟨hn, wellFormed_map fun F hF =>
    Node.conclusion_wellFormed hn hF⟩

theorem kuImplicitAdded_wellFormed (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.wellFormed = true) →
      WellFormed (kuImplicitAdded c j k as)
  | _, [], _ => wellFormed_nil
  | k, a :: as, h => by
      simp only [kuImplicitAdded, wellFormed_cons]
      exact ⟨h a (List.mem_cons_self ..), rfl,
        kuImplicitAdded_wellFormed c j (k + 1) as fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem coerceAtSlot_wellFormed (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) {t : Sig.GTermPattern} (ht : t.wellFormed = true)
    (j : TimeMetaId) : WellFormed (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split
  · exact wellFormed_cons.mpr ⟨Node.wellFormed_ofSubst _ fun _ => ht, wellFormed_nil⟩
  · exact wellFormed_nil

/-! ## What the reductions read off the context -/

theorem actionArgEquations_wellFormed {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    (hA : A.wellFormed = true) (hB : B.wellFormed = true) :
    ∀ e ∈ eqs, e.1.wellFormed = true ∧ e.2.wellFormed = true := by
  cases A <;> cases B <;> simp only [actionArgEquations] at h <;>
    first
      | (cases h; intro e he
         simp only [List.mem_singleton] at he
         subst he; exact ⟨hA, hB⟩)
      | (split at h
         · cases h; intro e he
           exact ⟨List.all_eq_true.mp (Bool.and_eq_true_iff.mp hA).2 _ (List.of_mem_zip he).1,
             List.all_eq_true.mp (Bool.and_eq_true_iff.mp hB).2 _ (List.of_mem_zip he).2⟩
         · cases h)
      | cases h

theorem wellFormed_eqTerms {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : ∀ e ∈ eqs, e.1.wellFormed = true ∧ e.2.wellFormed = true) :
    WellFormed (eqs.map fun e => Constraint.eqTerm e.1 e.2) :=
  wellFormed_map fun e he => by
    simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true]
    exact h e he

/-! ## Instances of a formula -/

theorem wellFormed_peelAllAux (φ : NNFFormula Sig) :
    ∀ (xs : List TermMetaId) (is : List TimeMetaId), φ.wellFormed = true →
      (φ.peelAllAux xs is).2.2.wellFormed = true := by
  induction φ with
  | allM s x b ih =>
      intro xs is h
      cases s with
      | msg => exact ih _ _ h
      | fresh | pub => exact h
  | allT i b ih => intro xs is h; exact ih _ _ h
  | _ => intro xs is h; exact h

theorem wellFormed_of_mem_disjuncts :
    ∀ (φ : NNFFormula Sig), φ.wellFormed = true → ∀ d ∈ φ.disjuncts,
      d.wellFormed = true
  | .or a b, h, d, hd => by
      simp only [NNFFormula.wellFormed, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact wellFormed_of_mem_disjuncts a h.1 d hd
      · exact wellFormed_of_mem_disjuncts b h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

theorem wellFormed_canonTEqAll :
    ∀ (φ : NNFFormula Sig), (canonTEqAll φ).wellFormed = φ.wellFormed
  | .atom b a => by
      cases a <;> simp only [canonTEqAll, canonTEq]
      split <;> rfl
  | .and a b | .or a b => by
      simp only [canonTEqAll, NNFFormula.wellFormed, wellFormed_canonTEqAll a,
        wellFormed_canonTEqAll b]
  | .allM s x b | .exM s x b | .allT x b | .exT x b => by
      simp only [canonTEqAll, NNFFormula.wellFormed, wellFormed_canonTEqAll b]
  | .tt | .ff => rfl

theorem wellFormed_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.wellFormed = true) →
      (orList ds).wellFormed = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, NNFFormula.wellFormed, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        wellFormed_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

/-- Renaming a formula's variables keeps it well formed. -/
theorem wellFormed_mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, φ.wellFormed = true → (φ.mapVars f g).wellFormed = true
  | .tt, _ | .ff, _ => rfl
  | .atom _ a, h => by
      simp only [NNFFormula.mapVars, NNFFormula.wellFormed, FormulaAtom.mapVars_eq_subst]
      exact FormulaAtom.wellFormed_subst (fun _ => rfl) g a h
  | .and l r, h | .or l r, h => by
      simp only [NNFFormula.wellFormed, NNFFormula.mapVars, Bool.and_eq_true] at h ⊢
      exact ⟨wellFormed_mapVars f g l h.1, wellFormed_mapVars f g r h.2⟩
  | .allM _ _ b, h | .exM _ _ b, h | .allT _ b, h | .exT _ b, h =>
      wellFormed_mapVars f g b h

/-- **Substitution with the binders renamed apart is well formed** where the substitution is. -/
theorem NNFFormula.wellFormed_substApart {σ : TermMetaId → Sig.GTermPattern}
    (ρ : TimeMetaId → TimeMetaId) (hσ : SubstWellFormed σ) (φ : NNFFormula Sig)
    (h : φ.wellFormed = true) : (φ.substApart σ ρ).wellFormed = true := by
  obtain ⟨f, g, τ, ρ', -, -, he, -, -, -, hτ, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he]
  refine NNFFormula.wellFormed_subst _ ρ' (fun z => ?_) (wellFormed_mapVars f g φ h)
  rcases hτ z with e | ⟨y, e⟩ <;> rw [e]
  · rfl
  · exact hσ y

/-- **An instance of a well-formed formula at well-formed bindings is well
formed**: the residual is a disjunction of instances of the formula's disjuncts. -/
theorem instantiateE_wellFormed {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig} {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ) (hφ : φ.wellFormed = true)
    (hσ : σb.WellFormed) : ψ.wellFormed = true := by
  have hθ : SubstWellFormed (instSubst φ.peelAll.1 σb) := fun y => by
    unfold instSubst
    split
    · exact hσ.toSubst y
    · rfl
  unfold instantiateE at h
  cases h
  refine wellFormed_orList _ fun d hd => ?_
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp, wellFormed_canonTEqAll]
  exact NNFFormula.wellFormed_substApart _ hθ d₀ (wellFormed_of_mem_disjuncts _
    (wellFormed_peelAllAux φ [] [] hφ) d₀ (List.mem_filter.mp hd₀).1)

/-! ## Each reduction keeps a context well formed -/

/-- **Every case puts well-formed constraints in front of the context.** -/
def AddsWellFormed (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ WellFormed X

/-- **Every case of a reduction is well formed.** -/
def CasesWellFormed (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, WellFormed c.2

theorem AddsWellFormed.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsWellFormed ctx cases) (hctx : WellFormed ctx) : CasesWellFormed cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact wellFormed_append.mpr ⟨hnd, hctx⟩

theorem AddsWellFormed.case {ctx X : Ctx Sig} {next : Supply} (h : WellFormed X) :
    AddsWellFormed ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsWellFormed.nil {ctx : Ctx Sig} : AddsWellFormed ctx [] := nofun

theorem AddsWellFormed.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsWellFormed ctx A) (hB : AddsWellFormed ctx B) : AddsWellFormed ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem actionOriginBranches_wellFormed [RegistryEvidence registry]
    {A : GActionPattern Sig} (hA : A.wellFormed = true)
    (slot : TimeMetaId) : AddsWellFormed ctx (actionOriginBranches registry next ctx A slot) := by
  intro c hc
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, hap, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨_, rfl, withExploit_wellFormed registry (unifiedRuleBody_wellFormed
      (unifyAction_wellFormed _ _ hu ((ruleWellFormed_iff lr).2.1 ap hap) hA) _ _) _⟩

theorem nodeActionBranches_wellFormed {n : Node Sig} (hn : n.wellFormed = true)
    {A : GActionPattern Sig} (hA : A.wellFormed = true) :
    AddsWellFormed ctx (nodeActionBranches registry next ctx n A) := by
  intro c hc
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine ⟨_, rfl, wellFormed_eqTerms fun e he => ?_⟩
    exact actionArgEquations_wellFormed heqs (Node.action_wellFormed hn ha) hA e
      (List.mem_of_mem_filter he)

theorem freshUnique_wellFormed [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  exact AddsWellFormed.case (wellFormed_map fun _ _ => Constraint.wellFormed_eqIdx _ _)

theorem copyWith_wellFormed {a b : TermMetaId} {c d : Constraint Sig}
    (hc : c.wellFormed = true) (h : copyWith a b c = some d) : d.wellFormed = true := by
  have hθ : SubstWellFormed (metaSubst1 (Sig := Sig) a b) := fun m => by
    unfold metaSubst1; split <;> rfl
  unfold copyWith at h
  split at h
  · split at h
    · cases h; exact GTermPattern.wellFormed_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.wellFormed_subst hθ _ hc
    · cases h
  · cases h

theorem copyAssigned_wellFormed {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (hc : c.wellFormed = true) (h : copyAssigned A c = some d) : d.wellFormed = true := by
  have hθ : SubstWellFormed (assignSubst (Sig := Sig) A) := fun m => by
    unfold assignSubst; rfl
  unfold copyAssigned at h
  split at h
  · split at h
    · cases h; exact GTermPattern.wellFormed_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.wellFormed_subst hθ _ hc
    · cases h
  · cases h

theorem splitEq_wellFormed (hctx : WellFormed ctx) {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsWellFormed ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    refine AddsWellFormed.append (AddsWellFormed.case ?_) (AddsWellFormed.case ?_)
    · exact wellFormed_cons.mpr ⟨rfl, wellFormed_filterMap fun c hc d hd =>
        copyWith_wellFormed (hctx.expand c hc) hd⟩
    · exact wellFormed_cons.mpr ⟨rfl, wellFormed_nil⟩

theorem consumerCollide_wellFormed [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsWellFormed.case (by simp)

theorem splitAtoms_wellFormed (hctx : WellFormed ctx) {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [wellFormed_append]
    refine ⟨⟨wellFormed_map fun _ _ => rfl, wellFormed_filterMap fun c hc d hd =>
      copyAssigned_wellFormed (hctx.expand c hc) hd⟩,
      wellFormed_flatMap fun _ _ => wellFormed_map fun _ _ => rfl⟩
  · cases h

theorem instantiate_wellFormed (hctx : WellFormed ctx) {φ : NNFFormula Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hσ : σ.all (fun b => b.2.wellFormed) = true)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφc : φ.wellFormed = true := hctx _ (List.contains_iff_mem.mp hφ)
    dsimp only at h
    split at h
    · cases h; exact AddsWellFormed.nil
    · rename_i ψ _ hψ
      cases h
      exact AddsWellFormed.case (wellFormed_cons.mpr
        ⟨instantiateE_wellFormed hψ hφc fun b hb => List.all_eq_true.mp hσ b hb,
          wellFormed_nil⟩)
    · cases h
  · cases h

theorem openExistsMsg_wellFormed (hctx : WellFormed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsWellFormed ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφc : φ.wellFormed = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i srt x body
      dsimp only at h
      split at h
      · cases h
        have hθ : SubstWellFormed (openMsgSubst (Sig := Sig) x ⟨next.term⟩) := fun m => by
          unfold openMsgSubst; split <;> rfl
        refine AddsWellFormed.case (wellFormed_cons.mpr
          ⟨NNFFormula.wellFormed_subst body id hθ hφc, ?_⟩)
        unfold sortConditions
        split <;> simp only [wellFormed_cons, wellFormed_nil, and_true] <;> rfl
      · cases h
    · cases h
  · cases h

theorem kuLog_wellFormed [RegistryEvidence registry] (hctx : WellFormed ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsWellFormed ctx cases := by
  unfold checkKuLogReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.wellFormed = true := hctx.expand _ hc.2
    exact AddsWellFormed.case (wellFormed_cons.mpr ⟨ht,
      wellFormed_cons.mpr ⟨rfl, wellFormed_nil⟩⟩)
  · cases h

theorem kuFact_wellFormed [RegistryEvidence registry] (hctx : WellFormed ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsWellFormed ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.wellFormed = true := hctx.expand _ hc.2
    exact AddsWellFormed.case (by
      simp only [wellFormed_cons, wellFormed_nil, and_true]
      exact ⟨ht, rfl, rfl⟩)
  · cases h

theorem openExistsAction_wellFormed (hctx : WellFormed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsWellFormed ctx cases := by
  unfold checkOpenExistsAction at h
  split at h
  · rename_i hφ
    have hφc : φ.wellFormed = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · split at h
      · cases h
        exact AddsWellFormed.case (wellFormed_cons.mpr ⟨hφc, wellFormed_nil⟩)
      · cases h
    · cases h
  · cases h

theorem decomposeFormula_wellFormed (hctx : WellFormed ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsWellFormed ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.wellFormed = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i l r
      cases h
      simp only [NNFFormula.wellFormed, Bool.and_eq_true] at hφc
      exact AddsWellFormed.case (X := [.formula l, .formula r]) (by
        simp only [wellFormed_cons, wellFormed_nil, and_true]; exact hφc)
    · rename_i l r
      cases h
      simp only [NNFFormula.wellFormed, Bool.and_eq_true] at hφc
      exact AddsWellFormed.append
        (AddsWellFormed.case (X := [.formula l]) (wellFormed_cons.mpr ⟨hφc.1, wellFormed_nil⟩))
        (AddsWellFormed.case (X := [.formula r]) (wellFormed_cons.mpr ⟨hφc.2, wellFormed_nil⟩))
    · cases h
  · cases h

end Checkers

/-! ## Source cases -/

theorem materializeFrom_wellFormed (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.wellFormed = true) →
      WellFormed (FactSourceCase.materializeFrom q k Fs)
  | _, [], _ => wellFormed_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeFrom, wellFormed_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeFrom_wellFormed q (k + 1) Fs fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

theorem materializeConcluded_wellFormed (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.wellFormed = true) →
      WellFormed (FactSourceCase.materializeConcluded q k Fs)
  | _, [], _ => wellFormed_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeConcluded, wellFormed_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeConcluded_wellFormed q (k + 1) Fs fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

/-- **The constraints of a well-formed case are well formed.** -/
theorem FactSourceCase.WellFormed.added {c : FactSourceCase Sig} (h : c.WellFormed)
    (q : TimeMetaId) (k : Nat) : WellFormed (c.added q k) := by
  obtain ⟨he, hi, hc, hb⟩ := h
  simp only [FactSourceCase.added, wellFormed_append]
  refine ⟨⟨⟨wellFormed_eqTerms he, materializeFrom_wellFormed q k _ hi⟩,
    materializeConcluded_wellFormed q _ _ hc⟩, ?_⟩
  revert hb
  generalize c.built = b
  intro hb
  cases b with
  | none => exact wellFormed_nil
  | some n =>
      exact wellFormed_append.mpr ⟨nodeBody_wellFormed (hb n rfl) _,
        wellFormed_cons.mpr ⟨rfl, wellFormed_nil⟩⟩

/-- **The constraints of a well-formed case are well formed, as the checker adds them**
(`FactSourceCase.checked`): the exploitation of a well-formed node is well formed. -/
theorem FactSourceCase.WellFormed.checked (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] {c : FactSourceCase Sig} (h : c.WellFormed) (q : TimeMetaId)
    (k : Nat) : WellFormed (c.checked registry q k) :=
  FactSourceCase.forall_checked registry (FactSourceCase.WellFormed.added h q k) fun _ _ hn =>
    exploitPremises_wellFormed registry (FactSourceCase.WellFormed.added h q k _ hn) _ _

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem producerBranches_wellFormed [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {F : GFactPattern Sig} (hF : F.wellFormed = true) (slot : TimeMetaId) :
    AddsWellFormed ctx (producerBranches registry refs next ctx F slot) := by
  intro c hc
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨_, rfl, wellFormed_cons.mpr ⟨rfl, withExploit_wellFormed registry
      (unifiedRuleBody_wellFormed (unifyFact_wellFormed _ _ hu
        ((ruleWellFormed_iff lr).2.2.1 fp hfp) hF) _ _) _⟩⟩

theorem producerCases_wellFormed [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hsrc : WellFormedSources refs)
    (hctx : WellFormed ctx) {F : GFactPattern Sig} (hF : F.wellFormed = true)
    (slot : TimeMetaId) : AddsWellFormed ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      have hk := (registry.resolveSources_keepsWellFormed hsrc.keeps F) refined hrefined
      exact ⟨_, rfl, FactSourceCase.WellFormed.checked registry (hk hF next
        ctx.sourceView cs (wellFormed_iff.mp hctx.sourceView) hcs sc hsc) _ _⟩
    · exact producerBranches_wellFormed registry refs hF slot
  · exact producerBranches_wellFormed registry refs hF slot

theorem producer_wellFormed [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hsrc : WellFormedSources refs)
    (hctx : WellFormed ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · rename_i slot hslot
    cases h
    exact producerCases_wellFormed registry refs hsrc hctx
      (hctx.expand _ (factInState_of_consumedSlot? hslot)) _
  · cases h

theorem producerAt_wellFormed [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hsrc : WellFormedSources refs)
    (hctx : WellFormed ctx) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · rename_i hm
    cases h
    exact producerCases_wellFormed registry refs hsrc hctx
      (hctx.expand _ (List.contains_iff_mem.mp hm)) _
  · cases h

end Checkers

theorem conjSignedAtoms_wellFormed :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → φ.wellFormed = true →
        ∀ sa ∈ atoms, sa.2.toTrace.wellFormed = true
  | .atom b a, atoms, h, hφ, sa, hsa => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hsa
      subst hsa; exact hφ
  | .and l r, atoms, h, hφ, sa, hsa => by
      simp only [NNFFormula.wellFormed, Bool.and_eq_true] at hφ
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        cases h
        rcases List.mem_append.mp hsa with hsa | hsa
        · exact conjSignedAtoms_wellFormed hl hφ.1 sa hsa
        · exact conjSignedAtoms_wellFormed hr hφ.2 sa hsa
      · cases h
  | .tt, _, h, _, _, _ | .ff, _, h, _, _, _ | .or _ _, _, h, _, _, _ | .allM _ _ _, _, h, _, _, _
  | .exM _ _ _, _, h, _, _, _ | .allT _ _, _, h, _, _, _ | .exT _ _, _, h, _, _, _ => by
      simp [conjSignedAtoms] at h

theorem FormulaAtom.renameSlot_wellFormed (src dst : TimeMetaId) (a : FormulaAtom Sig) :
    (a.renameSlot src dst).toTrace.wellFormed = a.toTrace.wellFormed := by
  cases a <;> rfl

theorem unifyPartsN_wellFormed (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.wellFormed = true → r.wellFormed = true →
      ∀ e ∈ unifyPartsN argwise n l r, e.1.wellFormed = true ∧ e.2.wellFormed = true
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
            exact unifyPartsN_wellFormed argwise n p.1 p.2
              (GTermPattern.args_wellFormed hl _ (List.of_mem_zip hp).1)
              (GTermPattern.args_wellFormed hr _ (List.of_mem_zip hp).2) e he
          · simp only [List.mem_singleton] at he
            subst he; exact ⟨hl, hr⟩
        · simp only [List.mem_singleton] at he
          subst he; exact ⟨hl, hr⟩

theorem unifyParts_wellFormed (T : GTheory Sig) {l r : Sig.GTermPattern}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : unifyParts T l r = some eqs)
    (hl : l.wellFormed = true) (hr : r.wellFormed = true) :
    ∀ e ∈ eqs, e.1.wellFormed = true ∧ e.2.wellFormed = true := by
  unfold unifyParts at h
  split at h
  · cases h
  · cases h
    exact unifyPartsN_wellFormed T.argwise _ l r hl hr

/-- A pattern the context logs `KU` of at `#j`, after its definitions, is well formed. -/
theorem logsKUAfter_wellFormed (T : GTheory Sig) {X : Ctx Sig} (hX : WellFormed X)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) j = true) :
    t.wellFormed = true := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  have hco := hX c hc
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    exact wellFormed_of_resolveN _ _ t (hct.2 ▸ hX.resolveN T _ hco)
  · cases hct

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem rewriteObserved_wellFormed (hctx : WellFormed ctx) {A : GActionPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hA := hctx.expand.observed (observed_slot_mem hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.wellFormed = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsWellFormed.case (wellFormed_cons.mpr
        ⟨GActionPattern.wellFormed_replaceP (fun _ => hd) A hA, wellFormed_nil⟩)
    · cases h

theorem rewriteFact_wellFormed (hctx : WellFormed ctx) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkRewriteFactReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hF : F.wellFormed = true := hctx.expand _ (factInState_of_consumedSlot? hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.wellFormed = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsWellFormed.case (wellFormed_cons.mpr
        ⟨GFactPattern.wellFormed_replaceP (fun _ => hd) F hF, wellFormed_nil⟩)
    · cases h

theorem decomposeResolved_wellFormed (hctx : WellFormed ctx) {l r : Sig.GTermPattern}
    (h : decomposeResolved registry next ctx l r = some cases) : AddsWellFormed ctx cases := by
  unfold decomposeResolved at h
  split at h
  · rename_i heq
    have hlr : l.wellFormed = true ∧ r.wellFormed = true := by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
      rcases heq with heq | heq
      · have := hctx _ heq
        simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
        exact this
      · have := hctx _ heq
        simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
        exact ⟨this.2, this.1⟩
    have hl := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.1
    have hr := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.2
    dsimp only at h
    split at h
    · rename_i f as g bs hf hg
      rw [hf] at hl; rw [hg] at hr
      split at h
      · cases h
        exact AddsWellFormed.case (wellFormed_eqTerms fun e he =>
          ⟨GTermPattern.args_wellFormed hl _ (List.of_mem_zip he).1,
            GTermPattern.args_wellFormed hr _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
      exact AddsWellFormed.case (wellFormed_cons.mpr ⟨by
        simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true]; exact ⟨rfl, hr⟩,
        wellFormed_nil⟩)
    · cases h
      exact AddsWellFormed.case (wellFormed_cons.mpr ⟨by
        simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true]; exact ⟨hl, rfl⟩,
        wellFormed_nil⟩)
    · cases h
  · cases h

theorem decomposeTermEq_wellFormed (hctx : WellFormed ctx) {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have hfg : (GTermPattern.func f as).wellFormed = true ∧
          (GTermPattern.func g bs).wellFormed = true := by
        rcases hc.2 with heq | heq
        · have := hctx _ heq
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
          exact this
        · have := hctx _ heq
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
          exact ⟨this.2, this.1⟩
      split at h
      · cases h
        exact AddsWellFormed.case (wellFormed_eqTerms fun e he =>
          ⟨GTermPattern.args_wellFormed hfg.1 _ (List.of_mem_zip he).1,
            GTermPattern.args_wellFormed hfg.2 _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · exact decomposeResolved_wellFormed registry hctx h

theorem openExistsFormula_wellFormed (hctx : WellFormed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsWellFormed ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.wellFormed = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i bound body
      split at h
      · rename_i atoms hatoms
        cases h
        refine AddsWellFormed.case (wellFormed_map fun sa hsa => ?_)
        show (sa.2.renameSlot bound _).toTrace.wellFormed = true
        rw [FormulaAtom.renameSlot_wellFormed]
        exact conjSignedAtoms_wellFormed hatoms hφc sa hsa
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · cases h
          exact AddsWellFormed.case (wellFormed_cons.mpr
            ⟨NNFFormula.wellFormed_subst body _ SubstWellFormed.metaVar hφc,
              wellFormed_nil⟩)
        · cases h
    · cases h
  · cases h

theorem chainUnique_wellFormed [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsWellFormed.case (by simp)

theorem nodeEq_wellFormed (hctx : WellFormed ctx) {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsWellFormed ctx cases := by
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
      · refine AddsWellFormed.case (wellFormed_eqTerms fun e he => ?_)
        obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
        obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ := mem_nodePairs_nodes (by rw [hps]; exact hp)
        unfold Node.paramEquations at he
        obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp he
        split at hx
        · cases hx
        · cases hx
          exact ⟨Node.σ_wellFormed (hctx _ h₁) x, Node.σ_wellFormed (hctx _ h₂) x⟩
      · exact AddsWellFormed.nil
  · cases h

theorem solvePremiseBranches_wellFormed [RegistryEvidence registry]
    {P : GFactPattern Sig} (hP : P.wellFormed = true)
    (t : TimeMetaId) (l : Nat) :
    AddsWellFormed ctx (solvePremiseBranches registry next ctx P t l) := by
  intro c hc
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨_, rfl, wellFormed_cons.mpr ⟨rfl, withExploit_wellFormed registry
      (unifiedRuleBody_wellFormed (unifyFact_wellFormed _ _ hu
        ((ruleWellFormed_iff lr).2.2.1 fp (List.fst_mem_of_mem_zipIdx hfp)) hP) _ _) _⟩⟩

theorem kdPremiseBranch_wellFormed (t : TimeMetaId) (l : Nat) :
    AddsWellFormed ctx [kdPremiseBranch next ctx t l] :=
  AddsWellFormed.case (wellFormed_append.mpr ⟨stepRecord_wellFormed
    (fun _ => rfl) _, wellFormed_cons.mpr ⟨rfl, wellFormed_nil⟩⟩)

theorem solvePremise_wellFormed [RegistryEvidence registry]
    (hctx : WellFormed ctx) {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    have hnc : n.wellFormed = true := hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))
    split at h
    · rename_i P hP
      have hPc := Node.premise?_wellFormed hnc hP
      split at h
      · cases h; exact kdPremiseBranch_wellFormed t l
      · cases h; exact solvePremiseBranches_wellFormed registry hPc t l
    · cases h
  · cases h

theorem edgeUnique_wellFormed {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsWellFormed ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsWellFormed.nil | exact AddsWellFormed.case (by simp)

theorem solveAction_wellFormed [RegistryEvidence registry]
    (hctx : WellFormed ctx) {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hm
    have hA := hctx.expand.observed (List.contains_iff_mem.mp hm)
    split at h
    · rename_i n hn
      cases h
      exact nodeActionBranches_wellFormed registry
        (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hA
    · cases h
      exact actionOriginBranches_wellFormed registry hA _
  · cases h

theorem splitNotBefore_wellFormed {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsWellFormed ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsWellFormed.append (AddsWellFormed.case (by simp)) (AddsWellFormed.case (by simp))
  · cases h

theorem chainStep_wellFormed [RegistryEvidence registry]
    (hctx : WellFormed ctx) {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkChainStepAtReduction at h
  split at h
  · split at h
    · rename_i a u ha hu
      have hac : a.wellFormed = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp ha
        exact Node.conclusion?_wellFormed (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have huc : u.wellFormed = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp hu
        exact Node.premise?_wellFormed (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have hres := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hac
      have hresu := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) huc
      cases h
      unfold chainStepAtBranches
      refine AddsWellFormed.append ?_ ?_
      · split
        · rename_i eqs heqs
          exact AddsWellFormed.case (wellFormed_cons.mpr ⟨rfl, wellFormed_eqTerms
            (unifyParts_wellFormed _ heqs hres hresu)⟩)
        · exact AddsWellFormed.nil
      · intro c' hc'
        obtain ⟨lr, hlr, hc'⟩ := List.mem_flatMap.mp hc'
        split at hc'
        · obtain ⟨⟨P, kd⟩, hP, hc'⟩ := List.mem_filterMap.mp hc'
          dsimp only at hc'
          split at hc'
          · rename_i carrier
            have hcar : carrier.wellFormed = true :=
              (ruleWellFormed_iff lr).1 _ (List.fst_mem_of_mem_zipIdx hP)
            split at hc'
            · cases hc'
            · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc'
              have hf := unifyTerm_wellFormed _ _ _ _ _ _ hfound hcar hres .nil
              exact ⟨_, rfl, wellFormed_cons.mpr ⟨rfl, wellFormed_append.mpr
                ⟨wellFormed_append.mpr ⟨withExploit_wellFormed registry
                  (stepRecord_wellFormed (hf.1.toSubstOffset _) _) _,
                  Unified.equations_wellFormed hf _⟩,
                  wellFormed_cons.mpr ⟨rfl, wellFormed_nil⟩⟩⟩⟩
          · cases hc'
        · cases hc'
    · cases h
  · cases h

theorem irreducibleEq_wellFormed (hctx : WellFormed ctx) {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkIrreducibleEqReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    have hp : p.wellFormed = true := hctx _ hc.1.2
    have hq : q.wellFormed = true := hctx _ hc.2
    split at h
    · rename_i f as g bs
      dsimp only at h
      split at h
      · cases h
        exact AddsWellFormed.case (wellFormed_eqTerms fun e he =>
          ⟨GTermPattern.args_wellFormed hp _ (List.of_mem_zip he).1,
            GTermPattern.args_wellFormed hq _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · cases h

theorem kuImplicit_wellFormed (hctx : WellFormed ctx) {transparent : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkKuImplicitReduction at h
  split at h
  · rename_i f as
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func f as).wellFormed = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_wellFormed registry.theory hctx.expand hm
      cases h
      exact AddsWellFormed.case (kuImplicitAdded_wellFormed _ _ _ _ (GTermPattern.args_wellFormed ht))
    · cases h
  · cases h

theorem kuUnique_wellFormed {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsWellFormed.case (by simp)
  · cases h

theorem kdUnique_wellFormed {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsWellFormed.case (by simp)
  · cases h

theorem kdBeforeKuAfter_wellFormed (hctx : WellFormed ctx) {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : kdBeforeKuAfter registry heads next ctx t i j = some cases) :
    AddsWellFormed ctx cases := by
  unfold kdBeforeKuAfter at h
  dsimp only at h
  split at h
  · rename_i hlog
    have ht := logsKUAfter_wellFormed registry.theory hctx.expand hlog
    split at h
    · cases h
      exact AddsWellFormed.case (wellFormed_cons.mpr ⟨rfl,
        coerceAtSlot_wellFormed registry heads ht j⟩)
    · split at h
      · cases h
        exact AddsWellFormed.case (wellFormed_cons.mpr ⟨ht,
          coerceAtSlot_wellFormed registry heads ht j⟩)
      · cases h
  · cases h

theorem kdBeforeKu_wellFormed (hctx : WellFormed ctx) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hm
      have ht : t.wellFormed = true := hctx.expand _ (List.contains_iff_mem.mp hm)
      split at h
      · cases h
        exact AddsWellFormed.case (wellFormed_cons.mpr ⟨rfl,
          coerceAtSlot_wellFormed registry heads ht j⟩)
      · split at h
        · cases h
          exact AddsWellFormed.case (wellFormed_cons.mpr ⟨ht,
            coerceAtSlot_wellFormed registry heads ht j⟩)
        · exact kdBeforeKuAfter_wellFormed registry hctx h
    · exact kdBeforeKuAfter_wellFormed registry hctx h
  · cases h

theorem substitute_wellFormed (hctx : WellFormed ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesWellFormed cases := by
  have hsub : ∀ t', t'.wellFormed = true →
      WellFormed (ctx.map (Constraint.substitute registry.theory x t')) := fun t' ht' =>
    wellFormed_map fun c hc => Constraint.wellFormed_substitute _ ht' c (hctx c hc)
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i heq
      cases h
      have ht : t.wellFormed = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true] at this
          exact this.1
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hsub t ht
    · split at h
      · rename_i heq
        cases h
        have ht : t.wellFormed = true := by
          obtain ⟨e, he, hee⟩ := List.any_eq_true.mp heq
          have := ctxEqPairs_wellFormed registry.theory hctx e he
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hee
          rcases hee with rfl | rfl
          · exact this.2
          · exact this.1
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact wellFormed_append.mpr ⟨wellFormed_cons.mpr ⟨by
          simp only [Constraint.wellFormed_eqTerm, Bool.and_eq_true]; exact ⟨rfl, ht⟩,
          wellFormed_nil⟩, hsub t ht⟩
      · cases h

theorem normalize_wellFormed (hctx : WellFormed ctx) {p q : Sig.GTermPattern}
    (hpq : (!p.wellFormed || q.wellFormed) = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesWellFormed cases := by
  have hpq' : p.wellFormed = true → q.wellFormed = true := fun hp => by
    simpa [hp] using hpq
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact wellFormed_map fun d hd => Constraint.wellFormed_replaceP hpq' d (hctx d hd)
  · cases h

/-- **The leaves of a source table are well formed.**  An entry's case is one of them,
renamed into the using context.  The empty table has none. -/
def TableWellFormed (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, WellFormed leaf

theorem tableSolveActionCases?_wellFormed [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableWellFormed table) (hctx : WellFormed ctx)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsWellFormed ctx cases := by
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
      have hA : A.wellFormed = true := by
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
      have hθ : SubstWellFormed u.termOf := by
        unfold SourceEntry.useAt? at hu
        split at hu
        · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hu
          exact matchActionPat_wellFormed hσ hA
        · cases hu
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      refine ⟨_, rfl, (wellFormed_map fun d hd => ?_).filter _⟩
      unfold SourceEntry.renameAt
      refine Constraint.wellFormed_rename (fun m => ?_) _ d (ht e he leaf hleaf d hd)
      unfold useSubst
      split
      · exact hθ m
      · rfl
    · cases hcs
  · cases h

theorem unionPatternParts_wellFormed (u : Sig.FunSym) :
    ∀ (p : Sig.GTermPattern), p.wellFormed = true →
      ∀ q ∈ unionPatternParts u p, q.wellFormed = true
  | .func f [a, b], hp, q, hq => by
      have ha := GTermPattern.args_wellFormed hp a (by simp)
      have hb := GTermPattern.args_wellFormed hp b (by simp)
      simp only [unionPatternParts] at hq
      split at hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact unionPatternParts_wellFormed u a ha q hq
        · exact unionPatternParts_wellFormed u b hb q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hp
  | .metaVar _, hp, q, hq | .fresh _, hp, q, hq | .const _, hp, q, hq | .func _ [], hp, q, hq
  | .func _ [_], hp, q, hq | .func _ (_ :: _ :: _ :: _), hp, q, hq => by
      simp only [unionPatternParts, List.mem_singleton] at hq; subst hq; exact hp

theorem kuUnion_wellFormed (hctx : WellFormed ctx) {unions : List Sig.FunSym}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsWellFormed ctx cases := by
  unfold checkKuUnionReduction at h
  split at h
  · rename_i u a b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func u [a, b]).wellFormed = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_wellFormed registry.theory hctx.expand hm
      cases h
      exact AddsWellFormed.case (kuImplicitAdded_wellFormed _ _ _ _ fun q hq =>
        unionPatternParts_wellFormed u _ ht q (List.mem_of_mem_filter hq))
    · cases h
  · cases h

end Checkers


/-! ## Every reduction keeps a context well formed -/

/-- **Every case of a reduction whose data are well formed is well formed**, from a context that
applies none, on a registry whose rules apply none and whose carrier has no table of variants and
no group, with sources that keep a context well formed. -/
theorem checkReductionFrom_wellFormed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : WellFormedSources refs)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : WellFormed ctx) (hr : r.dataWellFormed = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesWellFormed cases := by
  cases r with
  | producer F => exact (producer_wellFormed registry refs hsrc hctx h).cases hctx
  | producerAt F slot => exact (producerAt_wellFormed registry refs hsrc hctx h).cases hctx
  | substitute x t => exact substitute_wellFormed registry hctx h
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
  | normalize p q => exact normalize_wellFormed registry hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_wellFormed registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_wellFormed hctx h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_wellFormed hctx h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_wellFormed hctx h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_wellFormed hctx h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_wellFormed registry hctx h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_wellFormed hctx h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_wellFormed registry h).cases hctx
  | splitEq a b => exact (splitEq_wellFormed hctx h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_wellFormed registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_wellFormed registry hctx h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_wellFormed registry hctx hr h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_wellFormed hctx h).cases hctx
  | kuLog t s => exact (kuLog_wellFormed registry hctx h).cases hctx
  | kuFact t j => exact (kuFact_wellFormed registry hctx h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_wellFormed h).cases hctx
  | nodeEq s t => exact (nodeEq_wellFormed hctx h).cases hctx
  | solvePremise t l => exact (solvePremise_wellFormed registry hctx h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_wellFormed h).cases hctx
  | solveAction s A => exact (solveAction_wellFormed registry hctx h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_wellFormed registry hctx h).cases hctx
  | chainStep s k t l => exact (chainStep_wellFormed registry hctx h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep, whose data are well formed,
is well formed**, from a well-formed context, with the scope's conditions of
`checkReductionFrom_wellFormed`, and a source table whose leaves are well formed. -/
theorem checkReductionFromR_wellFormed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : WellFormedSources refs)
    (D : CriteriaData Sig) (ht : TableWellFormed D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : WellFormed ctx) (hr : r.dataWellFormed = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesWellFormed cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_wellFormed registry hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_wellFormed registry hctx hi).cases hctx
  | kuUnique t i j => exact (kuUnique_wellFormed registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_wellFormed registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_wellFormed registry hctx h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_wellFormed registry hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_wellFormed registry ht hctx hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_wellFormed registry hv hg refs hsrc hctx hr h

/-! ## The contexts the checker reaches -/

/-- **Every context the checker reaches from a well-formed seed is well formed** (`WellFormed`):
every pattern of its nodes' instances, facts, actions, equations, sort conditions and formulas
applies each symbol at its arity.  Over a carrier without a table of variants and without a group,
with sources that keep a context well formed (`WellFormedSources`) and a source table whose leaves
are well formed (`TableWellFormed`), on any registry: its rules are well formed by their validity.
Every reduction `Reached` follows has well-formed data, and each of its cases is well formed
(`checkReductionFromR_wellFormed`). -/
theorem Reached.wellFormed {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (hsrc : WellFormedSources refs) (hD : GraphTable D table)
    (ht : TableWellFormed table)
    (hseed : ctx₀.wellFormedB = true) (h : Reached registry refs D ctx₀ ctx) :
    WellFormed ctx := by
  induction h with
  | seed => exact wellFormed_iff.mpr hseed
  | step _ _ _ hr _ hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      exact checkReductionFromR_wellFormed registry hv hg refs hsrc
        (D.withTable table) ht ih hr hcs _ hc

end Tamalean.Core.Refutation.Search
