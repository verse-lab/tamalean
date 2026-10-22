import Tamalean.Core.Search.Invariant.NoDestructor
import Tamalean.Core.Search.Invariant.SidesRecorded
import Tamalean.Core.Proof.Sources.AllConcreteSources

/-!
# Every context the checker reaches keeps a test on its concrete terms

A context passes a test on ground terms (`test`) when every concrete term of its patterns does,
and so does every rule of its steps (`AllConcrete`).  This module shows that every context the
checker reaches from a seed that passes the test passes it too (`Reached.allConcrete`), on a
model whose rules pass it, with sources and a source table that keep it.  No proof here looks
inside a concrete term, a name of the pattern, so that it holds for every test.  The completeness
statements use one (`Search.Scope`): that no public name has a prime (`GTerm.unprimed`,
`Reached.namesUnprimed` in `NamesUnprimed.lean`), so that the names the construction gives the
public variables a solved leaf leaves open are faithful.

The proof is one syntactic lemma per checker.  A case of a reduction is the context with
constraints in front that are built from the context's patterns, the patterns of the registry's
rules and new metavariables (`AddsAllConcrete`), or the context with a definition substituted, a
term rewritten, or a constraint dropped.  A checker writes no concrete term of its own: a new
name is a metavariable.  So the test needs no condition.  What a plan supplies and the checker
does not read off the context is a datum of the reduction itself: the bindings of an instance and
the target of a rewriting.  The checker does not ask anything of those; `Reached` follows only
reductions whose data pass the test in use (`Reduction.dataUnprimed`), and the invariant asks
that those pass the test (`Reduction.dataAllConcrete`, the hypothesis `hdata` of
`Reached.allConcrete`).  The search's
moves do where the context does (`Search.SearchNames.dac_of_mem_acceptedMoves`).  The model's
sources and its source table add patterns of their own: the scope takes of them that they keep
the test (`AllConcreteSources`, `TableAllConcrete`).  The carrier has no table of variants and no
group, so the reductions that read one accept nothing.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature} {test : Sig.GTerm → Bool}

theorem _root_.Tamalean.Core.Refutation.Checker.AllConcrete.observed {X : Ctx Sig}
    (h : AllConcrete test X) {A : GActionPattern Sig}
    {s : TimeMetaId} (hm : Constraint.observed A s ∈ X) : A.allConcrete test = true :=
  h _ hm

/-! ## The definitions of a context -/

/-- **Every definition defines its metavariable as a pattern that passes the test.** -/
def DefsAllConcrete (test : Sig.GTerm → Bool) (defs : List (TermMetaId × Sig.GTermPattern)) : Prop
    :=
  ∀ d ∈ defs, d.2.allConcrete test = true

theorem alignArgwise_allConcrete (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.allConcrete test = true → r.allConcrete test = true →
      ∀ e ∈ alignArgwise argwise n l r, e.1.allConcrete test = true ∧ e.2.allConcrete test = true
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
                  exact alignArgwise_allConcrete argwise n p.1 p.2
                    (GTermPattern.args_allConcrete hl _ (List.of_mem_zip hp).1)
                    (GTermPattern.args_allConcrete hr _ (List.of_mem_zip hp).2) e he
                · cases he
            | metaVar _ | fresh _ | const _ => cases he
        | metaVar _ | fresh _ | const _ => cases he

theorem ctxEqPairs_allConcrete (T : GTheory Sig) {ctx : Ctx Sig} (h : AllConcrete test ctx) :
    ∀ e ∈ ctxEqPairs T ctx, e.1.allConcrete test = true ∧ e.2.allConcrete test = true := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  have hco := h c hc
  split at he
  · rename_i a b
    simp only [Constraint.allConcrete, NNFFormula.allConcrete, FormulaAtom.toTrace,
      TraceFormula.allConcrete, Bool.and_eq_true] at hco
    exact alignArgwise_allConcrete T.argwise _ a b hco.1 hco.2 e he
  · cases he

theorem DefsAllConcrete.defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsAllConcrete test defs) : SubstAllConcrete test (defsSubst defs) := by
  intro m
  unfold Checker.defsSubst
  split
  · rename_i d hd
    exact h d (List.mem_of_find?_eq_some hd)
  · rfl

theorem DefsAllConcrete.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsAllConcrete test defs) :
    ∀ (n : Nat) (p : Sig.GTermPattern), p.allConcrete test = true →
      (resolveN defs n p).allConcrete test = true
  | 0, p, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN]
      split
      · exact hp
      · exact h.resolveN n _ (GTermPattern.allConcrete_subst h.defsSubst p hp)

/-- **A pattern whose resolution passes the test passes it**: resolving only replaces metavariables.
-/
theorem allConcrete_of_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), (resolveN defs n p).allConcrete test = true →
      p.allConcrete test = true
  | 0, _, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN] at hp
      split at hp
      · exact hp
      · exact (GTermPattern.allConcrete_of_subst p
          (allConcrete_of_resolveN defs n _ hp)).1

theorem orientWith_allConcrete {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (hd : orientWith defs e = some d)
    (he : e.1.allConcrete test = true ∧ e.2.allConcrete test = true) :
    d.2.allConcrete test = true := by
  obtain ⟨l, r⟩ := e
  cases l <;> cases r <;>
    simp only [orientWith] at hd
  all_goals first
    | (split_ifs at hd <;> (cases hd; rfl))
    | (cases hd; exact he.2)
    | (cases hd; exact he.1)
    | cases hd

theorem addDef_allConcrete {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsAllConcrete test defs) {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e.1.allConcrete test = true ∧ e.2.allConcrete test = true) :
    DefsAllConcrete test (addDef defs e) := by
  unfold addDef
  split
  · exact h
  · rename_i d hd
    split
    · exact h
    · exact List.forall_mem_cons.mpr ⟨orientWith_allConcrete hd he, h⟩

/-- **The definitions of a context that passes the test define patterns that pass the test.** -/
theorem ctxDefs_allConcrete (T : GTheory Sig) {ctx : Ctx Sig} (h : AllConcrete test ctx) :
    DefsAllConcrete test (ctxDefs T ctx) := by
  unfold ctxDefs
  have hp := ctxEqPairs_allConcrete T h
  generalize ctxEqPairs T ctx = ps at hp
  have : ∀ e ∈ ps.reverse, e.1.allConcrete test = true ∧ e.2.allConcrete test = true :=
    fun e he => hp e (List.mem_reverse.mp he)
  generalize ps.reverse = qs at this
  suffices ∀ (acc : List (TermMetaId × Sig.GTermPattern)), DefsAllConcrete test acc →
      DefsAllConcrete test (qs.foldl addDef acc) from this [] nofun
  induction qs with
  | nil => exact fun _ h => h
  | cons e es ih =>
      intro acc hacc
      exact ih (fun e' he' => this e' (List.mem_cons_of_mem _ he'))
        _ (addDef_allConcrete hacc (this e (List.mem_cons_self ..)))

/-- The resolution of a pattern that passes the test, in a context that passes the test, passes the
test. -/
theorem _root_.Tamalean.Core.Refutation.Checker.AllConcrete.resolveN (T : GTheory Sig)
    {ctx : Ctx Sig} (h : AllConcrete test ctx)
    (n : Nat) {p : Sig.GTermPattern} (hp : p.allConcrete test = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).allConcrete test = true :=
  (ctxDefs_allConcrete T h).resolveN n p hp

/-! ## Unification -/

/-- **What a unification has found passes the test**: the patterns it binds, and both sides of each
equation it kept. -/
def UnifiedAllConcrete (test : Sig.GTerm → Bool) (u : Unified Sig) : Prop :=
  u.1.AllConcrete test ∧ ∀ e ∈ u.2, e.1.allConcrete test = true ∧ e.2.allConcrete test = true

theorem UnifiedAllConcrete.nil : UnifiedAllConcrete test (Sig := Sig) ([], []) :=
  ⟨nofun, nofun⟩

theorem UnifiedAllConcrete.keep {u : Unified Sig} (hu : UnifiedAllConcrete test u)
    {l r : Sig.GTermPattern} (hl : l.allConcrete test = true) (hr : r.allConcrete test = true) :
    UnifiedAllConcrete test (u.1, (l, r) :: u.2) :=
  ⟨hu.1, List.forall_mem_cons.mpr ⟨⟨hl, hr⟩, hu.2⟩⟩

mutual

/-- **Unifying two patterns that pass the test finds patterns that pass the test**: it binds a
parameter to a part of the goal, and keeps an equation of a part of the rule's pattern with a part
of the goal. -/
theorem unifyTerm_allConcrete (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted p q u = some u' →
      p.allConcrete test = true → q.allConcrete test = true → UnifiedAllConcrete test u →
      UnifiedAllConcrete test u'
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
      · exact unifyTermList_allConcrete T sorted xs ys u u' h (GTermPattern.args_allConcrete hp)
          (GTermPattern.args_allConcrete hq) hu
      · cases h; exact hu.keep hp hq

/-- `unifyTerm_allConcrete`, argument by argument. -/
theorem unifyTermList_allConcrete (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted xs ys u = some u' →
      (∀ x ∈ xs, x.allConcrete test = true) → (∀ y ∈ ys, y.allConcrete test = true) →
      UnifiedAllConcrete test u → UnifiedAllConcrete test u'
  | [], [], u, u', h, _, _, hu => by
      simp only [unifyTermList, Option.some.injEq] at h; exact h ▸ hu
  | x :: xs, y :: ys, u, u', h, hx, hy, hu => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact unifyTermList_allConcrete T sorted xs ys u₁ u' h₂
        (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (unifyTerm_allConcrete T sorted x y u u₁ h₁ (hx x (List.mem_cons_self ..))
          (hy y (List.mem_cons_self ..)) hu)
  | [], _ :: _, _, _, h, _, _, _ => by simp [unifyTermList] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [unifyTermList] at h

end

theorem unifyFact_allConcrete (T : GTheory Sig) (sorted : List TermMetaId)
    {F G : GFactPattern Sig} {u : Unified Sig} (h : unifyFact T sorted F G = some u)
    (hF : F.allConcrete test = true) (hG : G.allConcrete test = true) :
    UnifiedAllConcrete test u := by
  cases F <;> cases G <;> simp only [unifyFact] at h <;>
    first
      | exact unifyTerm_allConcrete T sorted _ _ _ _ h hF hG .nil
      | (split at h
         · exact unifyTermList_allConcrete T sorted _ _ _ _ h
             (List.all_eq_true.mp hF) (List.all_eq_true.mp hG) .nil
         · cases h)
      | cases h

theorem unifyAction_allConcrete (T : GTheory Sig) (sorted : List TermMetaId)
    {A B : GActionPattern Sig} {u : Unified Sig} (h : unifyAction T sorted A B = some u)
    (hA : A.allConcrete test = true) (hB : B.allConcrete test = true) :
    UnifiedAllConcrete test u := by
  cases A <;> cases B <;> simp only [unifyAction] at h <;>
    first
      | exact unifyTerm_allConcrete T sorted _ _ _ _ h hA hB .nil
      | (split at h
         · exact unifyTermList_allConcrete T sorted _ _ _ _ h
             (List.all_eq_true.mp hA) (List.all_eq_true.mp hB) .nil
         · cases h)
      | cases h

theorem Unified.equations_allConcrete {u : Unified Sig} (hu : UnifiedAllConcrete test u)
    (off : Nat) :
    AllConcrete test (u.equations off) := by
  refine allConcrete_filterMap fun e he c hc => ?_
  have he' := hu.2 e (List.mem_reverse.mp he)
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc
    simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true]
    exact ⟨GTermPattern.allConcrete_subst (hu.1.toSubstOffset off) _ he'.1, he'.2⟩

/-! ## What the reductions that add a step add -/

theorem matchedRuleBody_allConcrete {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    (hlr : ruleAllConcrete test lr = true) (hσ : σ.AllConcrete test) (off : Nat) (p : TimeMetaId) :
    AllConcrete test (matchedRuleBody lr σ off p) := by
  have hθ := hσ.toSubstOffset off
  have hr := ruleAllConcrete_iff.mp hlr
  refine allConcrete_cons.mpr ⟨Node.allConcrete_ofSubst hlr hθ,
    allConcrete_append.mpr
      ⟨allConcrete_map fun c hc => ?_, allConcrete_map fun A hA => ?_⟩⟩
  · exact GTermCondition.allConcrete_subst hθ c (hr.2.2.2 c hc)
  · exact GActionPattern.allConcrete_subst hθ A (hr.2.1 A hA)

theorem unifiedRuleBody_allConcrete {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hlr : ruleAllConcrete test lr = true) (hu : UnifiedAllConcrete test u) (off : Nat)
    (p : TimeMetaId) : AllConcrete test (unifiedRuleBody lr u off p) :=
  allConcrete_append.mpr ⟨matchedRuleBody_allConcrete hlr hu.1 off p,
    Unified.equations_allConcrete hu off⟩

theorem nodeBody_allConcrete {n : Node Sig} (hn : n.allConcrete test = true) (p : TimeMetaId) :
    AllConcrete test (nodeBody n p) :=
  allConcrete_cons.mpr ⟨hn, allConcrete_append.mpr
    ⟨allConcrete_map fun _ hc => Node.side_allConcrete hn hc,
      allConcrete_map fun _ hA => Node.action_allConcrete hn hA⟩⟩

theorem exploitPremises_allConcrete (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {n : Node Sig} (hn : n.allConcrete test = true) (s : TimeMetaId) (base : Nat) :
    AllConcrete test (exploitPremises registry n s base) := by
  refine allConcrete_flatMap fun ⟨P, l⟩ hP => ?_
  have hPc := Node.premise_allConcrete hn (List.fst_mem_of_mem_zipIdx hP)
  have hone : ∀ (R : GLawfulProtocolRule Sig) (t : Sig.GTermPattern),
      ruleAllConcrete test R = true → t.allConcrete test = true →
      (Node.mk R [t]).allConcrete test = true := fun R t hR ht =>
    Node.allConcrete_iff.mpr ⟨hR, by simp [ht]⟩
  cases P with
  | KU t =>
      simp only [exploitAt]
      split
      · exact allConcrete_cons.mpr ⟨hPc, allConcrete_cons.mpr ⟨rfl, allConcrete_nil⟩⟩
      · exact allConcrete_nil
  | In t =>
      simp only [exploitAt]
      split
      · refine allConcrete_append.mpr ⟨nodeBody_allConcrete (hone _ t isend_allConcrete hPc)
          _, ?_⟩
        simp only [allConcrete_cons, allConcrete_nil, and_true]
        exact ⟨rfl, hPc, rfl⟩
      · exact allConcrete_nil
  | Fr t =>
      simp only [exploitAt]
      split
      · exact allConcrete_append.mpr ⟨nodeBody_allConcrete (hone _ t fr_allConcrete hPc) _,
          by simp only [allConcrete_cons, allConcrete_nil, and_true]; rfl⟩
      · exact allConcrete_nil
  | _ => simp [exploitAt]

theorem withExploit_allConcrete (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : AllConcrete test body) (base : Nat) :
    AllConcrete test (withExploit registry body base) := by
  unfold withExploit
  split
  · rename_i s n rest
    exact allConcrete_append.mpr ⟨h, exploitPremises_allConcrete registry
      (allConcrete_cons.mp h).1 s base⟩
  · exact h

theorem stepRecord_allConcrete {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} (hlr : ruleAllConcrete test lr = true)
    (hσ : SubstAllConcrete test σ) (d : TimeMetaId) : AllConcrete test (stepRecord lr σ d) := by
  have hn := Node.allConcrete_ofSubst hlr hσ
  exact allConcrete_cons.mpr ⟨hn, allConcrete_map fun F hF =>
    Node.conclusion_allConcrete hn hF⟩

theorem kuImplicitAdded_allConcrete (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.allConcrete test = true) →
      AllConcrete test (kuImplicitAdded c j k as)
  | _, [], _ => allConcrete_nil
  | k, a :: as, h => by
      simp only [kuImplicitAdded, allConcrete_cons]
      exact ⟨h a (List.mem_cons_self ..), rfl,
        kuImplicitAdded_allConcrete c j (k + 1) as fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem coerceAtSlot_allConcrete (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) {t : Sig.GTermPattern} (ht : t.allConcrete test = true)
    (j : TimeMetaId) : AllConcrete test (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split
  · exact allConcrete_cons.mpr ⟨Node.allConcrete_ofSubst coerce_allConcrete
      fun _ => ht, allConcrete_nil⟩
  · exact allConcrete_nil

/-! ## What the reductions read off the context -/

theorem actionArgEquations_allConcrete {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    (hA : A.allConcrete test = true) (hB : B.allConcrete test = true) :
    ∀ e ∈ eqs, e.1.allConcrete test = true ∧ e.2.allConcrete test = true := by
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

theorem allConcrete_eqTerms {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : ∀ e ∈ eqs, e.1.allConcrete test = true ∧ e.2.allConcrete test = true) :
    AllConcrete test (eqs.map fun e => Constraint.eqTerm e.1 e.2) :=
  allConcrete_map fun e he => by
    simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true]
    exact h e he

/-! ## Instances of a formula -/

theorem allConcrete_peelAllAux (φ : NNFFormula Sig) :
    ∀ (xs : List TermMetaId) (is : List TimeMetaId), φ.allConcrete test = true →
      (φ.peelAllAux xs is).2.2.allConcrete test = true := by
  induction φ with
  | allM s x b ih =>
      intro xs is h
      cases s with
      | msg => exact ih _ _ h
      | fresh | pub => exact h
  | allT i b ih => intro xs is h; exact ih _ _ h
  | _ => intro xs is h; exact h

theorem allConcrete_of_mem_disjuncts :
    ∀ (φ : NNFFormula Sig), φ.allConcrete test = true → ∀ d ∈ φ.disjuncts,
      d.allConcrete test = true
  | .or a b, h, d, hd => by
      simp only [NNFFormula.allConcrete, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact allConcrete_of_mem_disjuncts a h.1 d hd
      · exact allConcrete_of_mem_disjuncts b h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

theorem allConcrete_canonTEqAll :
    ∀ (φ : NNFFormula Sig), (canonTEqAll φ).allConcrete test = φ.allConcrete test
  | .atom b a => by
      cases a <;> simp only [canonTEqAll, canonTEq]
      split <;> rfl
  | .and a b | .or a b => by
      simp only [canonTEqAll, NNFFormula.allConcrete, allConcrete_canonTEqAll a,
        allConcrete_canonTEqAll b]
  | .allM s x b | .exM s x b | .allT x b | .exT x b => by
      simp only [canonTEqAll, NNFFormula.allConcrete, allConcrete_canonTEqAll b]
  | .tt | .ff => rfl

theorem allConcrete_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.allConcrete test = true) →
      (orList ds).allConcrete test = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, NNFFormula.allConcrete, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        allConcrete_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem allConcrete_mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, φ.allConcrete test = true → (φ.mapVars f g).allConcrete test = true
  | .tt, _ | .ff, _ => rfl
  | .atom _ a, h => by
      simp only [NNFFormula.mapVars, NNFFormula.allConcrete, FormulaAtom.mapVars_eq_subst]
      exact FormulaAtom.allConcrete_subst (fun _ => rfl) g a h
  | .and l r, h | .or l r, h => by
      simp only [NNFFormula.allConcrete, NNFFormula.mapVars, Bool.and_eq_true] at h ⊢
      exact ⟨allConcrete_mapVars f g l h.1, allConcrete_mapVars f g r h.2⟩
  | .allM _ _ b, h | .exM _ _ b, h | .allT _ b, h | .exT _ b, h =>
      allConcrete_mapVars f g b h

/-- **Substitution with the binders renamed apart passes the test** where the substitution
does. -/
theorem NNFFormula.allConcrete_substApart {σ : TermMetaId → Sig.GTermPattern}
    (ρ : TimeMetaId → TimeMetaId) (hσ : SubstAllConcrete test σ) (φ : NNFFormula Sig)
    (h : φ.allConcrete test = true) : (φ.substApart σ ρ).allConcrete test = true := by
  obtain ⟨f, g, τ, ρ', -, -, he, -, -, -, hτ, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he]
  refine NNFFormula.allConcrete_subst _ ρ' (fun z => ?_) (allConcrete_mapVars f g φ h)
  rcases hτ z with e | ⟨y, e⟩ <;> rw [e]
  · rfl
  · exact hσ y

/-- **An instance of a formula that passes the test, at bindings that pass the test, passes the
test**: the residual is a disjunction of instances of the formula's disjuncts. -/
theorem instantiateE_allConcrete {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ) (hφ : φ.allConcrete test = true)
    (hσ : σb.AllConcrete test) : ψ.allConcrete test = true := by
  have hθ : SubstAllConcrete test (instSubst φ.peelAll.1 σb) := fun y => by
    unfold instSubst
    split
    · exact hσ.toSubst y
    · rfl
  unfold instantiateE at h
  cases h
  refine allConcrete_orList _ fun d hd => ?_
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp, allConcrete_canonTEqAll]
  exact NNFFormula.allConcrete_substApart _ hθ d₀ (allConcrete_of_mem_disjuncts _
    (allConcrete_peelAllAux φ [] [] hφ) d₀ (List.mem_filter.mp hd₀).1)

/-! ## Each reduction keeps a context passing the test -/

/-- **Every case puts constraints that pass the test in front of the context.** -/
def AddsAllConcrete (test : Sig.GTerm → Bool) (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) :
    Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ AllConcrete test X

/-- **Every case of a reduction passes the test.** -/
def CasesAllConcrete (test : Sig.GTerm → Bool) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, AllConcrete test c.2

theorem AddsAllConcrete.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsAllConcrete test ctx cases) (hctx : AllConcrete test ctx) : CasesAllConcrete test cases
    :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact allConcrete_append.mpr ⟨hnd, hctx⟩

theorem AddsAllConcrete.case {ctx X : Ctx Sig} {next : Supply} (h : AllConcrete test X) :
    AddsAllConcrete test ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsAllConcrete.nil {ctx : Ctx Sig} : AddsAllConcrete test ctx [] := nofun

theorem AddsAllConcrete.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsAllConcrete test ctx A) (hB : AddsAllConcrete test ctx B) :
    AddsAllConcrete test ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry passes the test, under the scope's checks. -/
local notation "RegistryAllConcrete" =>
  RulesAllConcrete test registry

theorem actionOriginBranches_allConcrete [RegistryEvidence registry]
    (hreg : RegistryAllConcrete) {A : GActionPattern Sig} (hA : A.allConcrete test = true)
    (slot : TimeMetaId) :
    AddsAllConcrete test ctx (actionOriginBranches registry next ctx A slot) := by
  intro c hc
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, hap, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ hlr
    exact ⟨_, rfl, withExploit_allConcrete registry (unifiedRuleBody_allConcrete hco
      (unifyAction_allConcrete _ _ hu ((ruleAllConcrete_iff.mp hco).2.1 ap hap) hA) _ _) _⟩

theorem nodeActionBranches_allConcrete {n : Node Sig} (hn : n.allConcrete test = true)
    {A : GActionPattern Sig} (hA : A.allConcrete test = true) :
    AddsAllConcrete test ctx (nodeActionBranches registry next ctx n A) := by
  intro c hc
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine ⟨_, rfl, allConcrete_eqTerms fun e he => ?_⟩
    exact actionArgEquations_allConcrete heqs (Node.action_allConcrete hn ha) hA e
      (List.mem_of_mem_filter he)

theorem freshUnique_allConcrete [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  exact AddsAllConcrete.case (allConcrete_map fun _ _ => Constraint.allConcrete_eqIdx _ _)

theorem copyWith_allConcrete {a b : TermMetaId} {c d : Constraint Sig}
    (hc : c.allConcrete test = true) (h : copyWith a b c = some d) : d.allConcrete test = true := by
  have hθ : SubstAllConcrete test (metaSubst1 (Sig := Sig) a b) := fun m => by
    unfold metaSubst1; split <;> rfl
  unfold copyWith at h
  split at h
  · split at h
    · cases h; exact GTermPattern.allConcrete_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.allConcrete_subst hθ _ hc
    · cases h
  · cases h

theorem copyAssigned_allConcrete {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (hc : c.allConcrete test = true) (h : copyAssigned A c = some d) :
    d.allConcrete test = true := by
  have hθ : SubstAllConcrete test (assignSubst (Sig := Sig) A) := fun m => by
    unfold assignSubst; rfl
  unfold copyAssigned at h
  split at h
  · split at h
    · cases h; exact GTermPattern.allConcrete_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.allConcrete_subst hθ _ hc
    · cases h
  · cases h

theorem splitEq_allConcrete (hctx : AllConcrete test ctx) {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsAllConcrete test ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    refine AddsAllConcrete.append (AddsAllConcrete.case ?_) (AddsAllConcrete.case ?_)
    · exact allConcrete_cons.mpr ⟨rfl, allConcrete_filterMap fun c hc d hd =>
        copyWith_allConcrete (hctx.expand c hc) hd⟩
    · exact allConcrete_cons.mpr ⟨rfl, allConcrete_nil⟩

theorem consumerCollide_allConcrete [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsAllConcrete.case (by simp)

theorem splitAtoms_allConcrete (hctx : AllConcrete test ctx) {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [allConcrete_append]
    refine ⟨⟨allConcrete_map fun _ _ => rfl, allConcrete_filterMap fun c hc d hd =>
      copyAssigned_allConcrete (hctx.expand c hc) hd⟩,
      allConcrete_flatMap fun _ _ => allConcrete_map fun _ _ => rfl⟩
  · cases h

theorem instantiate_allConcrete (hctx : AllConcrete test ctx) {φ : NNFFormula Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hσ : σ.all (fun b => b.2.allConcrete test) = true)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφc : φ.allConcrete test = true := hctx _ (List.contains_iff_mem.mp hφ)
    dsimp only at h
    split at h
    · cases h; exact AddsAllConcrete.nil
    · rename_i ψ _ hψ
      cases h
      exact AddsAllConcrete.case (allConcrete_cons.mpr
        ⟨instantiateE_allConcrete hψ hφc fun b hb => List.all_eq_true.mp hσ b hb,
          allConcrete_nil⟩)
    · cases h
  · cases h

theorem openExistsMsg_allConcrete (hctx : AllConcrete test ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsAllConcrete test ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφc : φ.allConcrete test = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i srt x body
      dsimp only at h
      split at h
      · cases h
        have hθ : SubstAllConcrete test (openMsgSubst (Sig := Sig) x ⟨next.term⟩) := fun m => by
          unfold openMsgSubst; split <;> rfl
        refine AddsAllConcrete.case (allConcrete_cons.mpr
          ⟨NNFFormula.allConcrete_subst body id hθ hφc, ?_⟩)
        unfold sortConditions
        split <;> simp only [allConcrete_cons, allConcrete_nil, and_true] <;> rfl
      · cases h
    · cases h
  · cases h

theorem kuLog_allConcrete [RegistryEvidence registry] (hctx : AllConcrete test ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkKuLogReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.allConcrete test = true := hctx.expand _ hc.2
    exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨ht,
      allConcrete_cons.mpr ⟨rfl, allConcrete_nil⟩⟩)
  · cases h

theorem kuFact_allConcrete [RegistryEvidence registry] (hctx : AllConcrete test ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.allConcrete test = true := hctx.expand _ hc.2
    exact AddsAllConcrete.case (by
      simp only [allConcrete_cons, allConcrete_nil, and_true]
      exact ⟨ht, rfl, rfl⟩)
  · cases h

theorem openExistsAction_allConcrete (hctx : AllConcrete test ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsAllConcrete test ctx cases := by
  unfold checkOpenExistsAction at h
  split at h
  · rename_i hφ
    have hφc : φ.allConcrete test = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · split at h
      · cases h
        exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨hφc, allConcrete_nil⟩)
      · cases h
    · cases h
  · cases h

theorem decomposeFormula_allConcrete (hctx : AllConcrete test ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsAllConcrete test ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.allConcrete test = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i l r
      cases h
      simp only [NNFFormula.allConcrete, Bool.and_eq_true] at hφc
      exact AddsAllConcrete.case (X := [.formula l, .formula r]) (by
        simp only [allConcrete_cons, allConcrete_nil, and_true]; exact hφc)
    · rename_i l r
      cases h
      simp only [NNFFormula.allConcrete, Bool.and_eq_true] at hφc
      exact AddsAllConcrete.append
        (AddsAllConcrete.case (X := [.formula l])
          (allConcrete_cons.mpr ⟨hφc.1, allConcrete_nil⟩))
        (AddsAllConcrete.case (X := [.formula r])
          (allConcrete_cons.mpr ⟨hφc.2, allConcrete_nil⟩))
    · cases h
  · cases h

end Checkers

/-! ## Source cases -/

theorem materializeFrom_allConcrete (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.allConcrete test = true) →
      AllConcrete test (FactSourceCase.materializeFrom q k Fs)
  | _, [], _ => allConcrete_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeFrom, allConcrete_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeFrom_allConcrete q (k + 1) Fs fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

theorem materializeConcluded_allConcrete (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.allConcrete test = true) →
      AllConcrete test (FactSourceCase.materializeConcluded q k Fs)
  | _, [], _ => allConcrete_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeConcluded, allConcrete_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeConcluded_allConcrete q (k + 1) Fs
          fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

/-- **The constraints of a case that passes the test pass it.** -/
theorem FactSourceCase.AllConcrete.added {c : FactSourceCase Sig} (h : c.AllConcrete test)
    (q : TimeMetaId) (k : Nat) : AllConcrete test (c.added q k) := by
  obtain ⟨he, hi, hc, hb⟩ := h
  simp only [FactSourceCase.added, allConcrete_append]
  refine ⟨⟨⟨allConcrete_eqTerms he, materializeFrom_allConcrete q k _ hi⟩,
    materializeConcluded_allConcrete q _ _ hc⟩, ?_⟩
  revert hb
  generalize c.built = b
  intro hb
  cases b with
  | none => exact allConcrete_nil
  | some n =>
      exact allConcrete_append.mpr ⟨nodeBody_allConcrete (hb n rfl) _,
        allConcrete_cons.mpr ⟨rfl, allConcrete_nil⟩⟩

/-- **The constraints of a case that passes the test pass it, as the checker adds them**
(`FactSourceCase.checked`): the exploitation of a node that passes it passes it. -/
theorem FactSourceCase.AllConcrete.checked (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] {c : FactSourceCase Sig} (h : c.AllConcrete test) (q : TimeMetaId)
    (k : Nat) : AllConcrete test (c.checked registry q k) :=
  FactSourceCase.forall_checked registry (FactSourceCase.AllConcrete.added h q k) fun _ _ hn =>
    exploitPremises_allConcrete registry (FactSourceCase.AllConcrete.added h q k _ hn) _ _

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry passes the test, under the scope's checks. -/
local notation "RegistryAllConcrete" =>
  RulesAllConcrete test registry

theorem producerBranches_allConcrete [RegistryEvidence registry] (hreg : RegistryAllConcrete)
    (refs : List (SourceRefinement registry)) (hsrc : AllConcreteSources test refs)
    {F : GFactPattern Sig} (hF : F.allConcrete test = true) (slot : TimeMetaId) :
    AddsAllConcrete test ctx (producerBranches registry refs next ctx F slot) := by
  intro c hc
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ ((registry.resolveSources_keepsAllConcrete hsrc.keeps F).1 lr hlr)
    exact ⟨_, rfl, allConcrete_cons.mpr ⟨rfl, withExploit_allConcrete registry
      (unifiedRuleBody_allConcrete hco (unifyFact_allConcrete _ _ hu
        ((ruleAllConcrete_iff.mp hco).2.2.1 fp hfp) hF) _ _) _⟩⟩

theorem producerCases_allConcrete [RegistryEvidence registry] (hreg : RegistryAllConcrete)
    (refs : List (SourceRefinement registry)) (hsrc : AllConcreteSources test refs)
    (hctx : AllConcrete test ctx) {F : GFactPattern Sig} (hF : F.allConcrete test = true)
    (slot : TimeMetaId) :
    AddsAllConcrete test ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      have hk := (registry.resolveSources_keepsAllConcrete hsrc.keeps F).2 refined hrefined
      exact ⟨_, rfl, FactSourceCase.AllConcrete.checked registry (hk hreg hF next
        ctx.sourceView cs hctx.sourceView hcs sc hsc) _ _⟩
    · exact producerBranches_allConcrete registry hreg refs hsrc hF slot
  · exact producerBranches_allConcrete registry hreg refs hsrc hF slot

theorem producer_allConcrete [RegistryEvidence registry] (hreg : RegistryAllConcrete)
    (refs : List (SourceRefinement registry)) (hsrc : AllConcreteSources test refs)
    (hctx : AllConcrete test ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · rename_i slot hslot
    cases h
    exact producerCases_allConcrete registry hreg refs hsrc hctx
      (hctx.expand _ (factInState_of_consumedSlot? hslot)) _
  · cases h

theorem producerAt_allConcrete [RegistryEvidence registry] (hreg : RegistryAllConcrete)
    (refs : List (SourceRefinement registry)) (hsrc : AllConcreteSources test refs)
    (hctx : AllConcrete test ctx) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · rename_i hm
    cases h
    exact producerCases_allConcrete registry hreg refs hsrc hctx
      (hctx.expand _ (List.contains_iff_mem.mp hm)) _
  · cases h

end Checkers

theorem conjSignedAtoms_allConcrete :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → φ.allConcrete test = true →
        ∀ sa ∈ atoms, sa.2.toTrace.allConcrete test = true
  | .atom b a, atoms, h, hφ, sa, hsa => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hsa
      subst hsa; exact hφ
  | .and l r, atoms, h, hφ, sa, hsa => by
      simp only [NNFFormula.allConcrete, Bool.and_eq_true] at hφ
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        cases h
        rcases List.mem_append.mp hsa with hsa | hsa
        · exact conjSignedAtoms_allConcrete hl hφ.1 sa hsa
        · exact conjSignedAtoms_allConcrete hr hφ.2 sa hsa
      · cases h
  | .tt, _, h, _, _, _ | .ff, _, h, _, _, _ | .or _ _, _, h, _, _, _ | .allM _ _ _, _, h, _, _, _
  | .exM _ _ _, _, h, _, _, _ | .allT _ _, _, h, _, _, _ | .exT _ _, _, h, _, _, _ => by
      simp [conjSignedAtoms] at h

theorem FormulaAtom.renameSlot_allConcrete (src dst : TimeMetaId) (a : FormulaAtom Sig) :
    (a.renameSlot src dst).toTrace.allConcrete test = a.toTrace.allConcrete test := by
  cases a <;> rfl

theorem unifyPartsN_allConcrete (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.allConcrete test = true → r.allConcrete test = true →
      ∀ e ∈ unifyPartsN argwise n l r, e.1.allConcrete test = true ∧ e.2.allConcrete test = true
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
            exact unifyPartsN_allConcrete argwise n p.1 p.2
              (GTermPattern.args_allConcrete hl _ (List.of_mem_zip hp).1)
              (GTermPattern.args_allConcrete hr _ (List.of_mem_zip hp).2) e he
          · simp only [List.mem_singleton] at he
            subst he; exact ⟨hl, hr⟩
        · simp only [List.mem_singleton] at he
          subst he; exact ⟨hl, hr⟩

theorem unifyParts_allConcrete (T : GTheory Sig) {l r : Sig.GTermPattern}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : unifyParts T l r = some eqs)
    (hl : l.allConcrete test = true) (hr : r.allConcrete test = true) :
    ∀ e ∈ eqs, e.1.allConcrete test = true ∧ e.2.allConcrete test = true := by
  unfold unifyParts at h
  split at h
  · cases h
  · cases h
    exact unifyPartsN_allConcrete T.argwise _ l r hl hr

/-- A pattern the context logs `KU` of at `#j`, after its definitions, passes the test. -/
theorem logsKUAfter_allConcrete (T : GTheory Sig) {X : Ctx Sig} (hX : AllConcrete test X)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) j = true) :
    t.allConcrete test = true := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  have hco := hX c hc
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    exact allConcrete_of_resolveN _ _ t (hct.2 ▸ hX.resolveN T _ hco)
  · cases hct

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry passes the test, under the scope's checks. -/
local notation "RegistryAllConcrete" =>
  RulesAllConcrete test registry

theorem rewriteObserved_allConcrete (hctx : AllConcrete test ctx) {A : GActionPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hA := hctx.expand.observed (observed_slot_mem hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.allConcrete test = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsAllConcrete.case (allConcrete_cons.mpr
        ⟨GActionPattern.allConcrete_replaceP (fun _ => hd) A hA, allConcrete_nil⟩)
    · cases h

theorem rewriteFact_allConcrete (hctx : AllConcrete test ctx) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkRewriteFactReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hF : F.allConcrete test = true := hctx.expand _ (factInState_of_consumedSlot? hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.allConcrete test = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsAllConcrete.case (allConcrete_cons.mpr
        ⟨GFactPattern.allConcrete_replaceP (fun _ => hd) F hF, allConcrete_nil⟩)
    · cases h

theorem decomposeResolved_allConcrete (hctx : AllConcrete test ctx) {l r : Sig.GTermPattern}
    (h : decomposeResolved registry next ctx l r = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold decomposeResolved at h
  split at h
  · rename_i heq
    have hlr : l.allConcrete test = true ∧ r.allConcrete test = true := by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
      rcases heq with heq | heq
      · have := hctx _ heq
        simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
        exact this
      · have := hctx _ heq
        simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
        exact ⟨this.2, this.1⟩
    have hl := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.1
    have hr := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.2
    dsimp only at h
    split at h
    · rename_i f as g bs hf hg
      rw [hf] at hl; rw [hg] at hr
      split at h
      · cases h
        exact AddsAllConcrete.case (allConcrete_eqTerms fun e he =>
          ⟨GTermPattern.args_allConcrete hl _ (List.of_mem_zip he).1,
            GTermPattern.args_allConcrete hr _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
      exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨by
        simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true]; exact ⟨rfl, hr⟩,
        allConcrete_nil⟩)
    · cases h
      exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨by
        simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true]; exact ⟨hl, rfl⟩,
        allConcrete_nil⟩)
    · cases h
  · cases h

theorem decomposeTermEq_allConcrete (hctx : AllConcrete test ctx) {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have hfg : (GTermPattern.func f as).allConcrete test = true ∧
          (GTermPattern.func g bs).allConcrete test = true := by
        rcases hc.2 with heq | heq
        · have := hctx _ heq
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
          exact this
        · have := hctx _ heq
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
          exact ⟨this.2, this.1⟩
      split at h
      · cases h
        exact AddsAllConcrete.case (allConcrete_eqTerms fun e he =>
          ⟨GTermPattern.args_allConcrete hfg.1 _ (List.of_mem_zip he).1,
            GTermPattern.args_allConcrete hfg.2 _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · exact decomposeResolved_allConcrete registry hctx h

theorem openExistsFormula_allConcrete (hctx : AllConcrete test ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsAllConcrete test ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.allConcrete test = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i bound body
      split at h
      · rename_i atoms hatoms
        cases h
        refine AddsAllConcrete.case (allConcrete_map fun sa hsa => ?_)
        show (sa.2.renameSlot bound _).toTrace.allConcrete test = true
        rw [FormulaAtom.renameSlot_allConcrete]
        exact conjSignedAtoms_allConcrete hatoms hφc sa hsa
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · cases h
          exact AddsAllConcrete.case (allConcrete_cons.mpr
            ⟨NNFFormula.allConcrete_subst body _ SubstAllConcrete.metaVar hφc,
              allConcrete_nil⟩)
        · cases h
    · cases h
  · cases h

theorem chainUnique_allConcrete [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsAllConcrete.case (by simp)

theorem nodeEq_allConcrete (hctx : AllConcrete test ctx) {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsAllConcrete test ctx cases := by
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
      · refine AddsAllConcrete.case (allConcrete_eqTerms fun e he => ?_)
        obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
        obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ :=
          mem_nodePairs_nodes (by rw [hps]; exact hp)
        unfold Node.paramEquations at he
        obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp he
        split at hx
        · cases hx
        · cases hx
          exact ⟨Node.σ_allConcrete (hctx _ h₁) x, Node.σ_allConcrete (hctx _ h₂) x⟩
      · exact AddsAllConcrete.nil
  · cases h

theorem solvePremiseBranches_allConcrete [RegistryEvidence registry]
    (hreg : RegistryAllConcrete) {P : GFactPattern Sig} (hP : P.allConcrete test = true)
    (t : TimeMetaId) (l : Nat) :
    AddsAllConcrete test ctx (solvePremiseBranches registry next ctx P t l) := by
  intro c hc
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ hlr
    exact ⟨_, rfl, allConcrete_cons.mpr ⟨rfl, withExploit_allConcrete registry
      (unifiedRuleBody_allConcrete hco (unifyFact_allConcrete _ _ hu
        ((ruleAllConcrete_iff.mp hco).2.2.1 fp (List.fst_mem_of_mem_zipIdx hfp)) hP) _ _) _⟩⟩

theorem kdPremiseBranch_allConcrete (t : TimeMetaId) (l : Nat) :
    AddsAllConcrete test ctx [kdPremiseBranch next ctx t l] :=
  AddsAllConcrete.case (allConcrete_append.mpr ⟨stepRecord_allConcrete irecv_allConcrete
    (fun _ => rfl) _, allConcrete_cons.mpr ⟨rfl, allConcrete_nil⟩⟩)

theorem solvePremise_allConcrete [RegistryEvidence registry] (hreg : RegistryAllConcrete)
    (hctx : AllConcrete test ctx) {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    have hnc : n.allConcrete test = true := hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))
    split at h
    · rename_i P hP
      have hPc := Node.premise?_allConcrete hnc hP
      split at h
      · cases h; exact kdPremiseBranch_allConcrete t l
      · cases h; exact solvePremiseBranches_allConcrete registry hreg hPc t l
    · cases h
  · cases h

theorem edgeUnique_allConcrete {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsAllConcrete.nil | exact AddsAllConcrete.case (by simp)

theorem solveAction_allConcrete [RegistryEvidence registry] (hreg : RegistryAllConcrete)
    (hctx : AllConcrete test ctx) {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hm
    have hA := hctx.expand.observed (List.contains_iff_mem.mp hm)
    split at h
    · rename_i n hn
      cases h
      exact nodeActionBranches_allConcrete registry
        (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hA
    · cases h
      exact actionOriginBranches_allConcrete registry hreg hA _
  · cases h

theorem splitNotBefore_allConcrete {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsAllConcrete.append (AddsAllConcrete.case (by simp))
      (AddsAllConcrete.case (by simp))
  · cases h

theorem chainStep_allConcrete [RegistryEvidence registry] (hreg : RegistryAllConcrete)
    (hctx : AllConcrete test ctx) {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkChainStepAtReduction at h
  split at h
  · split at h
    · rename_i a u ha hu
      have hac : a.allConcrete test = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp ha
        exact Node.conclusion?_allConcrete (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have huc : u.allConcrete test = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp hu
        exact Node.premise?_allConcrete (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have hres := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hac
      have hresu := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) huc
      cases h
      unfold chainStepAtBranches
      refine AddsAllConcrete.append ?_ ?_
      · split
        · rename_i eqs heqs
          exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨rfl, allConcrete_eqTerms
            (unifyParts_allConcrete _ heqs hres hresu)⟩)
        · exact AddsAllConcrete.nil
      · intro c' hc'
        obtain ⟨lr, hlr, hc'⟩ := List.mem_flatMap.mp hc'
        have hco := hreg _ hlr
        split at hc'
        · obtain ⟨⟨P, kd⟩, hP, hc'⟩ := List.mem_filterMap.mp hc'
          dsimp only at hc'
          split at hc'
          · rename_i carrier
            have hcar : carrier.allConcrete test = true :=
              (ruleAllConcrete_iff.mp hco).1 _ (List.fst_mem_of_mem_zipIdx hP)
            split at hc'
            · cases hc'
            · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc'
              have hf := unifyTerm_allConcrete _ _ _ _ _ _ hfound hcar hres .nil
              exact ⟨_, rfl, allConcrete_cons.mpr ⟨rfl, allConcrete_append.mpr
                ⟨allConcrete_append.mpr ⟨withExploit_allConcrete registry
                  (stepRecord_allConcrete hco (hf.1.toSubstOffset _) _) _,
                  Unified.equations_allConcrete hf _⟩,
                  allConcrete_cons.mpr ⟨rfl, allConcrete_nil⟩⟩⟩⟩
          · cases hc'
        · cases hc'
    · cases h
  · cases h

theorem irreducibleEq_allConcrete (hctx : AllConcrete test ctx) {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkIrreducibleEqReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    have hp : p.allConcrete test = true := hctx _ hc.1.2
    have hq : q.allConcrete test = true := hctx _ hc.2
    split at h
    · rename_i f as g bs
      dsimp only at h
      split at h
      · cases h
        exact AddsAllConcrete.case (allConcrete_eqTerms fun e he =>
          ⟨GTermPattern.args_allConcrete hp _ (List.of_mem_zip he).1,
            GTermPattern.args_allConcrete hq _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · cases h

theorem kuImplicit_allConcrete (hctx : AllConcrete test ctx) {transparent : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkKuImplicitReduction at h
  split at h
  · rename_i f as
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func f as).allConcrete test = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_allConcrete registry.theory hctx.expand hm
      cases h
      exact AddsAllConcrete.case
        (kuImplicitAdded_allConcrete _ _ _ _ (GTermPattern.args_allConcrete ht))
    · cases h
  · cases h

theorem kuUnique_allConcrete {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsAllConcrete.case (by simp)
  · cases h

theorem kdUnique_allConcrete {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsAllConcrete.case (by simp)
  · cases h

theorem kdBeforeKuAfter_allConcrete (hctx : AllConcrete test ctx) {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : kdBeforeKuAfter registry heads next ctx t i j = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold kdBeforeKuAfter at h
  dsimp only at h
  split at h
  · rename_i hlog
    have ht := logsKUAfter_allConcrete registry.theory hctx.expand hlog
    split at h
    · cases h
      exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨rfl,
        coerceAtSlot_allConcrete registry heads ht j⟩)
    · split at h
      · cases h
        exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨ht,
          coerceAtSlot_allConcrete registry heads ht j⟩)
      · cases h
  · cases h

theorem kdBeforeKu_allConcrete (hctx : AllConcrete test ctx) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hm
      have ht : t.allConcrete test = true := hctx.expand _ (List.contains_iff_mem.mp hm)
      split at h
      · cases h
        exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨rfl,
          coerceAtSlot_allConcrete registry heads ht j⟩)
      · split at h
        · cases h
          exact AddsAllConcrete.case (allConcrete_cons.mpr ⟨ht,
            coerceAtSlot_allConcrete registry heads ht j⟩)
        · exact kdBeforeKuAfter_allConcrete registry hctx h
    · exact kdBeforeKuAfter_allConcrete registry hctx h
  · cases h

theorem substitute_allConcrete (hctx : AllConcrete test ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesAllConcrete test cases := by
  have hsub : ∀ t', t'.allConcrete test = true →
      AllConcrete test (ctx.map (Constraint.substitute registry.theory x t')) := fun t' ht' =>
    allConcrete_map fun c hc => Constraint.allConcrete_substitute _ ht' c (hctx c hc)
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i heq
      cases h
      have ht : t.allConcrete test = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true] at this
          exact this.1
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hsub t ht
    · split at h
      · rename_i heq
        cases h
        have ht : t.allConcrete test = true := by
          obtain ⟨e, he, hee⟩ := List.any_eq_true.mp heq
          have := ctxEqPairs_allConcrete registry.theory hctx e he
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hee
          rcases hee with rfl | rfl
          · exact this.2
          · exact this.1
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact allConcrete_append.mpr ⟨allConcrete_cons.mpr ⟨by
          simp only [Constraint.allConcrete_eqTerm, Bool.and_eq_true]; exact ⟨rfl, ht⟩,
          allConcrete_nil⟩, hsub t ht⟩
      · cases h

theorem normalize_allConcrete (hctx : AllConcrete test ctx) {p q : Sig.GTermPattern}
    (hpq : (!p.allConcrete test || q.allConcrete test) = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesAllConcrete test cases := by
  have hpq' : p.allConcrete test = true → q.allConcrete test = true := fun hp => by
    simpa [hp] using hpq
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact allConcrete_map fun d hd => Constraint.allConcrete_replaceP hpq' d (hctx d hd)
  · cases h

/-- **Every leaf of a source table passes the test.**  An entry's case is one of them, renamed into
the using context.  The empty table has no leaf. -/
def TableAllConcrete (test : Sig.GTerm → Bool) (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, AllConcrete test leaf

theorem tableSolveActionCases?_allConcrete [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableAllConcrete test table)
    (hctx : AllConcrete test ctx)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsAllConcrete test ctx cases := by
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
      have hA : A.allConcrete test = true := by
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
      have hθ : SubstAllConcrete test u.termOf := by
        unfold SourceEntry.useAt? at hu
        split at hu
        · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hu
          exact matchActionPat_allConcrete hσ hA
        · cases hu
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      refine ⟨_, rfl, (allConcrete_map fun d hd => ?_).filter _⟩
      unfold SourceEntry.renameAt
      refine Constraint.allConcrete_rename (fun m => ?_) _ d (ht e he leaf hleaf d hd)
      unfold useSubst
      split
      · exact hθ m
      · rfl
    · cases hcs
  · cases h

theorem unionPatternParts_allConcrete (u : Sig.FunSym) :
    ∀ (p : Sig.GTermPattern), p.allConcrete test = true →
      ∀ q ∈ unionPatternParts u p, q.allConcrete test = true
  | .func f [a, b], hp, q, hq => by
      have ha := GTermPattern.args_allConcrete hp a (by simp)
      have hb := GTermPattern.args_allConcrete hp b (by simp)
      simp only [unionPatternParts] at hq
      split at hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact unionPatternParts_allConcrete u a ha q hq
        · exact unionPatternParts_allConcrete u b hb q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hp
  | .metaVar _, hp, q, hq | .fresh _, hp, q, hq | .const _, hp, q, hq | .func _ [], hp, q, hq
  | .func _ [_], hp, q, hq | .func _ (_ :: _ :: _ :: _), hp, q, hq => by
      simp only [unionPatternParts, List.mem_singleton] at hq; subst hq; exact hp

theorem kuUnion_allConcrete (hctx : AllConcrete test ctx) {unions : List Sig.FunSym}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsAllConcrete test ctx cases := by
  unfold checkKuUnionReduction at h
  split at h
  · rename_i u a b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func u [a, b]).allConcrete test = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_allConcrete registry.theory hctx.expand hm
      cases h
      exact AddsAllConcrete.case (kuImplicitAdded_allConcrete _ _ _ _ fun q hq =>
        unionPatternParts_allConcrete u _ ht q (List.mem_of_mem_filter hq))
    · cases h
  · cases h

end Checkers


/-! ## Every reduction keeps a context passing the test -/

/-- **Every case of a reduction whose data pass the test passes it**, from a context that passes the
test, on a registry whose rules pass the test and whose carrier has no table of variants and no
group, with sources that keep a context passing the test. -/
theorem checkReductionFrom_allConcrete (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesAllConcrete test registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : AllConcreteSources test refs)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : AllConcrete test ctx) (hr : r.dataAllConcrete test = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesAllConcrete test cases := by
  cases r with
  | producer F => exact (producer_allConcrete registry hreg refs hsrc hctx h).cases hctx
  | producerAt F slot => exact (producerAt_allConcrete registry hreg refs hsrc hctx h).cases hctx
  | substitute x t => exact substitute_allConcrete registry hctx h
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
  | normalize p q => exact normalize_allConcrete registry hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_allConcrete registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_allConcrete hctx h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_allConcrete hctx h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_allConcrete hctx h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_allConcrete hctx h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_allConcrete registry hctx h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_allConcrete hctx h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_allConcrete registry h).cases hctx
  | splitEq a b => exact (splitEq_allConcrete hctx h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_allConcrete registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_allConcrete registry hctx h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_allConcrete registry hctx hr h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_allConcrete hctx h).cases hctx
  | kuLog t s => exact (kuLog_allConcrete registry hctx h).cases hctx
  | kuFact t j => exact (kuFact_allConcrete registry hctx h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_allConcrete h).cases hctx
  | nodeEq s t => exact (nodeEq_allConcrete hctx h).cases hctx
  | solvePremise t l => exact (solvePremise_allConcrete registry hreg hctx h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_allConcrete h).cases hctx
  | solveAction s A => exact (solveAction_allConcrete registry hreg hctx h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_allConcrete registry hctx h).cases hctx
  | chainStep s k t l => exact (chainStep_allConcrete registry hreg hctx h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep, whose data pass the test, passes
the test**, from a context that passes the test, with the scope's conditions of
`checkReductionFrom_allConcrete`, and a source table whose leaves pass the test. -/
theorem checkReductionFromR_allConcrete (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesAllConcrete test registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : AllConcreteSources test refs)
    (D : CriteriaData Sig) (ht : TableAllConcrete test D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : AllConcrete test ctx) (hr : r.dataAllConcrete test = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesAllConcrete test cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_allConcrete registry hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_allConcrete registry hctx hi).cases hctx
  | kuUnique t i j => exact (kuUnique_allConcrete registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_allConcrete registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_allConcrete registry hctx h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_allConcrete registry hreg hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_allConcrete registry ht hctx hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_allConcrete registry hreg hv hg refs hsrc hctx hr h

/-! ## The scope's checks -/

/-- **A formula passes the test exactly where its term patterns do** (`SolvedForm.formulaArgs`), the
patterns the scope's check reads (`Ctx.allConcreteB`). -/
theorem NNFFormula.allConcrete_eq_formulaArgs :
    ∀ φ : NNFFormula Sig, φ.allConcrete test = (SolvedForm.formulaArgs φ).all
    (GTermPattern.allConcrete test)
  | .tt | .ff => rfl
  | .atom _ (.action A _) => by
      cases A <;> simp [NNFFormula.allConcrete, FormulaAtom.toTrace, TraceFormula.allConcrete,
        SolvedForm.formulaArgs, SolvedForm.actionArgs]
  | .atom _ (.mEq a b) => by
      simp [NNFFormula.allConcrete, FormulaAtom.toTrace, TraceFormula.allConcrete,
        SolvedForm.formulaArgs]
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) => rfl
  | .and a b | .or a b => by
      simp only [NNFFormula.allConcrete, SolvedForm.formulaArgs, List.all_append,
        NNFFormula.allConcrete_eq_formulaArgs a, NNFFormula.allConcrete_eq_formulaArgs b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.allConcrete, SolvedForm.formulaArgs,
        NNFFormula.allConcrete_eq_formulaArgs b]

theorem factArgs_allConcrete {F : GFactPattern Sig} :
    (SolvedForm.factArgs F).all (GTermPattern.allConcrete test) = F.allConcrete test := by
  cases F <;> simp [SolvedForm.factArgs]

theorem actionArgs_allConcrete {A : GActionPattern Sig} :
    (SolvedForm.actionArgs A).all (GTermPattern.allConcrete test) = A.allConcrete test := by
  cases A <;> simp [SolvedForm.actionArgs]

/-- **The patterns of a constraint the scope's check reads pass the test** where the constraint does
(`SolvedForm.constraintArgs`): a node's are the patterns of its parameters. -/
theorem constraintArgs_allConcrete {c : Constraint Sig} (h : c.allConcrete test = true) :
    ∀ p ∈ SolvedForm.constraintArgs c, p.allConcrete test = true := by
  intro p hp
  cases c with
  | formula φ =>
      have h' : (SolvedForm.formulaArgs φ).all (GTermPattern.allConcrete test) = true := by
        rw [← NNFFormula.allConcrete_eq_formulaArgs]; exact h
      exact List.all_eq_true.mp h' p hp
  | frPremise n _ =>
      simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp
      subst hp; exact h
  | factInState F _ | premiseAt F _ | conclusionAt F _ =>
      have h' : (SolvedForm.factArgs F).all (GTermPattern.allConcrete test) = true := by
        rw [factArgs_allConcrete]; exact h
      exact List.all_eq_true.mp h' p hp
  | termCondition cond =>
      cases cond <;>
        (simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp; subst hp; exact h)
  | node _ n =>
      simp only [SolvedForm.constraintArgs, List.mem_map] at hp
      obtain ⟨m, -, rfl⟩ := hp
      exact Node.σ_allConcrete h m
  | irreducible q | irreducibleAC q =>
      simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp
      subst hp; exact h
  | ruleAt _ _ | edge _ _ _ _ | chain _ _ _ _ => simp [SolvedForm.constraintArgs] at hp

/-- **A context that passes the test passes the scope's check** (`Ctx.allConcreteB`). -/
theorem _root_.Tamalean.Core.Refutation.Checker.AllConcrete.allConcreteB {X : Ctx Sig}
    (h : AllConcrete test X) : X.allConcreteB test = true := by
  unfold Ctx.allConcreteB
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  exact constraintArgs_allConcrete (h c hc) p hp

/-- **A context of formulas and sort conditions only that passes the scope's check passes the
test**, as the scope asks of a seed and of a table's goal (`Ctx.formulasAndSortsB`,
`Ctx.allConcreteB`). -/
theorem allConcrete_of_allConcreteB {X : Ctx Sig} (hf : X.formulasAndSortsB = true)
    (hn : X.allConcreteB test = true) : AllConcrete test X := by
  intro c hc
  have hcf := List.all_eq_true.mp hf c hc
  unfold Ctx.allConcreteB at hn
  cases c with
  | formula φ =>
      show φ.allConcrete test = true
      rw [NNFFormula.allConcrete_eq_formulaArgs]
      exact List.all_eq_true.mpr fun p hp =>
        List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨_, hc, hp⟩)
  | termCondition d =>
      have hp := fun p hp => List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨_, hc, hp⟩)
      cases d <;> simpa [Constraint.allConcrete, GTermCondition.allConcrete,
        SolvedForm.constraintArgs] using hp
  | _ => simp [Constraint.isFormulaOrSort] at hcf

/-- **Every rule of the registry passes the test** (`RulesAllConcrete`), where the scope's check
finds its facts and actions passing the test (`GRuleRegistry.allConcreteB`) and its side conditions
are sort conditions on variables (`GRuleRegistry.sidesOnVariablesB`). -/
theorem rulesAllConcrete_of_allConcreteB {registry : GRuleRegistry Sig}
    (hn : registry.allConcreteB test = true) (hs : registry.sidesOnVariablesB = true) :
    RulesAllConcrete test registry := by
  intro lr hlr
  unfold GRuleRegistry.allConcreteB at hn
  have hargs : ∀ p ∈ SolvedForm.ruleArgs lr, p.allConcrete test = true := fun p hp =>
    List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨lr, hlr, hp⟩)
  simp only [SolvedForm.ruleArgs, List.mem_append, List.mem_flatMap] at hargs
  refine ruleAllConcrete_iff.mpr ⟨fun F hF => ?_, fun A hA => ?_, fun F hF => ?_, fun c hc => ?_⟩
  · rw [← factArgs_allConcrete]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inl (.inl ⟨F, hF, hp⟩))
  · rw [← actionArgs_allConcrete]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inl (.inr ⟨A, hA, hp⟩))
  · rw [← factArgs_allConcrete]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inr ⟨F, hF, hp⟩)
  · have := onVariable_of_mem hs hlr c hc
    cases c with
    | isFresh t | isConst t =>
        cases t with
        | metaVar _ => rfl
        | fresh _ | const _ | func _ _ => simp [GTermCondition.onVariable] at this

/-! ## The contexts the checker reaches -/

/-- **Every context the checker reaches from a seed that passes the test passes it**
(`AllConcrete`): every concrete term of its nodes' instances, facts, actions, equations, sort
conditions and formulas, and of the rules of its nodes, passes the test.  On a registry whose rules
pass the test (`RulesAllConcrete`), over a carrier without a table of variants and without a group,
with sources that keep a context passing the test (`AllConcreteSources`) and a source table whose
leaves pass the test (`TableAllConcrete`), where the data of every reduction `Reached` follows pass
the test (`hdata`: `Reached` follows those whose data pass the test in use,
`Reduction.dataUnprimed`): each case of such a reduction passes the test
(`checkReductionFromR_allConcrete`).  The test needs no other condition. -/
theorem Reached.allConcrete {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hreg : RulesAllConcrete test registry) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hsrc : AllConcreteSources test refs)
    (hD : GraphTable D table)
    (ht : TableAllConcrete test table) (hseed : AllConcrete test ctx₀)
    (hdata : ∀ r : Reduction Sig, r.dataUnprimed = true → r.dataAllConcrete test = true)
    (h : Reached registry refs D ctx₀ ctx) : AllConcrete test ctx := by
  induction h with
  | seed => exact hseed
  | step _ _ hu _ _ hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      exact checkReductionFromR_allConcrete registry hreg hv hg refs hsrc
        (D.withTable table) ht ih (hdata _ hu)
        hcs _ hc

end Tamalean.Core.Refutation.Search
