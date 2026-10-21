import Tamalean.Core.Search.Invariant.NoDestructor
import Tamalean.Core.Search.Invariant.SidesRecorded
import Tamalean.Core.Proof.Sources.NamesOnlySources

/-!
# Every context the checker reaches writes names only as concrete terms

A context writes names only when every concrete term of its patterns is a name, and so does
every rule of its steps (`NamesOnly`): it writes no compound ground term as one concrete term,
such as `.concrete (h('a'))` for `h(.concrete 'a')`.  The completeness statements are for a seed
that writes names only, on a model whose rules write names only (`Search.Scope`), as the frontend
writes them; this module shows that every context the checker reaches from such a seed writes
names only too (`Reached.namesOnly`).  The checker compares a concrete term as a whole, so that
at such a context no equation has a side that is a compound concrete term, which the checker
neither splits nor closes, and two facts with one value under every valuation are one pattern
(`GTermPattern.eq_of_eval_eq`).

The proof has the shape of the one for names with a prime (`NamesUnprimed.lean`): one syntactic
lemma per checker.  A case of a reduction is the context with constraints in front that are built
from the context's patterns, the patterns of the registry's rules and new metavariables
(`AddsNamesOnly`), or the context with a definition substituted, a term rewritten, or a
constraint dropped.  What a plan supplies and the checker does not read off the context is a
datum of the reduction itself: the bindings of an instance and the target of a rewriting.  The
checker does not ask anything of those; `Reached` follows only reductions whose data write names
only (`Reduction.dataNamesOnly`), and the search's moves do where the context does
(`Search.SearchNamesOnly`).  The model's sources and its source table add patterns of their own:
the scope takes of them that they keep a context writing names only (`NamesOnlySources`,
`TableNamesOnly`).  The carrier has no table of variants and no group, so the reductions that
read one accept nothing.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem _root_.Tamalean.Core.Refutation.Checker.NamesOnly.observed {X : Ctx Sig}
    (h : NamesOnly X) {A : GActionPattern Sig}
    {s : TimeMetaId} (hm : Constraint.observed A s ∈ X) : A.namesOnly = true :=
  h _ hm

/-! ## The definitions of a context -/

/-- **Every definition defines its metavariable as a pattern that writes names only.** -/
def DefsNamesOnly (defs : List (TermMetaId × Sig.GTermPattern)) : Prop :=
  ∀ d ∈ defs, d.2.namesOnly = true

theorem alignArgwise_namesOnly (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.namesOnly = true → r.namesOnly = true →
      ∀ e ∈ alignArgwise argwise n l r, e.1.namesOnly = true ∧ e.2.namesOnly = true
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
                  exact alignArgwise_namesOnly argwise n p.1 p.2
                    (GTermPattern.args_namesOnly hl _ (List.of_mem_zip hp).1)
                    (GTermPattern.args_namesOnly hr _ (List.of_mem_zip hp).2) e he
                · cases he
            | metaVar _ | concrete _ => cases he
        | metaVar _ | concrete _ => cases he

theorem ctxEqPairs_namesOnly (T : GTheory Sig) {ctx : Ctx Sig} (h : NamesOnly ctx) :
    ∀ e ∈ ctxEqPairs T ctx, e.1.namesOnly = true ∧ e.2.namesOnly = true := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  have hco := h c hc
  split at he
  · rename_i a b
    simp only [Constraint.namesOnly, NNFFormula.namesOnly, FormulaAtom.toTrace,
      TraceFormula.namesOnly, Bool.and_eq_true] at hco
    exact alignArgwise_namesOnly T.argwise _ a b hco.1 hco.2 e he
  · cases he

theorem DefsNamesOnly.defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesOnly defs) : SubstNamesOnly (defsSubst defs) := by
  intro m
  unfold Checker.defsSubst
  split
  · rename_i d hd
    exact h d (List.mem_of_find?_eq_some hd)
  · rfl

theorem DefsNamesOnly.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesOnly defs) :
    ∀ (n : Nat) (p : Sig.GTermPattern), p.namesOnly = true →
      (resolveN defs n p).namesOnly = true
  | 0, p, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN]
      split
      · exact hp
      · exact h.resolveN n _ (GTermPattern.namesOnly_subst h.defsSubst p hp)

/-- **A pattern whose resolution writes names only writes names only**: resolving only replaces
metavariables. -/
theorem namesOnly_of_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), (resolveN defs n p).namesOnly = true →
      p.namesOnly = true
  | 0, _, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN] at hp
      split at hp
      · exact hp
      · exact (GTermPattern.namesOnly_of_subst p
          (namesOnly_of_resolveN defs n _ hp)).1

theorem orientWith_namesOnly {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (hd : orientWith defs e = some d)
    (he : e.1.namesOnly = true ∧ e.2.namesOnly = true) :
    d.2.namesOnly = true := by
  obtain ⟨l, r⟩ := e
  cases l <;> cases r <;>
    simp only [orientWith] at hd
  all_goals first
    | (split_ifs at hd <;> (cases hd; rfl))
    | (cases hd; exact he.2)
    | (cases hd; exact he.1)
    | cases hd

theorem addDef_namesOnly {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesOnly defs) {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e.1.namesOnly = true ∧ e.2.namesOnly = true) :
    DefsNamesOnly (addDef defs e) := by
  unfold addDef
  split
  · exact h
  · rename_i d hd
    split
    · exact h
    · exact List.forall_mem_cons.mpr ⟨orientWith_namesOnly hd he, h⟩

/-- **The definitions of a context that writes names only define patterns that write names
only.** -/
theorem ctxDefs_namesOnly (T : GTheory Sig) {ctx : Ctx Sig} (h : NamesOnly ctx) :
    DefsNamesOnly (ctxDefs T ctx) := by
  unfold ctxDefs
  have hp := ctxEqPairs_namesOnly T h
  generalize ctxEqPairs T ctx = ps at hp
  have : ∀ e ∈ ps.reverse, e.1.namesOnly = true ∧ e.2.namesOnly = true :=
    fun e he => hp e (List.mem_reverse.mp he)
  generalize ps.reverse = qs at this
  suffices ∀ (acc : List (TermMetaId × Sig.GTermPattern)), DefsNamesOnly acc →
      DefsNamesOnly (qs.foldl addDef acc) from this [] nofun
  induction qs with
  | nil => exact fun _ h => h
  | cons e es ih =>
      intro acc hacc
      exact ih (fun e' he' => this e' (List.mem_cons_of_mem _ he'))
        _ (addDef_namesOnly hacc (this e (List.mem_cons_self ..)))

/-- The resolution of a pattern that writes names only, in a context that writes names only,
writes names only. -/
theorem _root_.Tamalean.Core.Refutation.Checker.NamesOnly.resolveN (T : GTheory Sig)
    {ctx : Ctx Sig} (h : NamesOnly ctx)
    (n : Nat) {p : Sig.GTermPattern} (hp : p.namesOnly = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).namesOnly = true :=
  (ctxDefs_namesOnly T h).resolveN n p hp

/-! ## Unification -/

/-- **What a unification has found writes names only**: the patterns it binds, and both sides of
each equation it kept. -/
def UnifiedNamesOnly (u : Unified Sig) : Prop :=
  u.1.NamesOnly ∧ ∀ e ∈ u.2, e.1.namesOnly = true ∧ e.2.namesOnly = true

theorem UnifiedNamesOnly.nil : UnifiedNamesOnly (Sig := Sig) ([], []) :=
  ⟨nofun, nofun⟩

theorem UnifiedNamesOnly.keep {u : Unified Sig} (hu : UnifiedNamesOnly u)
    {l r : Sig.GTermPattern} (hl : l.namesOnly = true) (hr : r.namesOnly = true) :
    UnifiedNamesOnly (u.1, (l, r) :: u.2) :=
  ⟨hu.1, List.forall_mem_cons.mpr ⟨⟨hl, hr⟩, hu.2⟩⟩

mutual

/-- **Unifying two patterns that write names only finds patterns that write names only**: it
binds a parameter to a part of the goal, and keeps an equation of a part of the rule's pattern
with a part of the goal. -/
theorem unifyTerm_namesOnly (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted p q u = some u' →
      p.namesOnly = true → q.namesOnly = true → UnifiedNamesOnly u →
      UnifiedNamesOnly u'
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
      · exact unifyTermList_namesOnly T sorted xs ys u u' h (GTermPattern.args_namesOnly hp)
          (GTermPattern.args_namesOnly hq) hu
      · cases h; exact hu.keep hp hq

/-- `unifyTerm_namesOnly`, argument by argument. -/
theorem unifyTermList_namesOnly (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted xs ys u = some u' →
      (∀ x ∈ xs, x.namesOnly = true) → (∀ y ∈ ys, y.namesOnly = true) →
      UnifiedNamesOnly u → UnifiedNamesOnly u'
  | [], [], u, u', h, _, _, hu => by
      simp only [unifyTermList, Option.some.injEq] at h; exact h ▸ hu
  | x :: xs, y :: ys, u, u', h, hx, hy, hu => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact unifyTermList_namesOnly T sorted xs ys u₁ u' h₂
        (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (unifyTerm_namesOnly T sorted x y u u₁ h₁ (hx x (List.mem_cons_self ..))
          (hy y (List.mem_cons_self ..)) hu)
  | [], _ :: _, _, _, h, _, _, _ => by simp [unifyTermList] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [unifyTermList] at h

end

theorem unifyFact_namesOnly (T : GTheory Sig) (sorted : List TermMetaId)
    {F G : GFactPattern Sig} {u : Unified Sig} (h : unifyFact T sorted F G = some u)
    (hF : F.namesOnly = true) (hG : G.namesOnly = true) : UnifiedNamesOnly u := by
  cases F <;> cases G <;> simp only [unifyFact] at h <;>
    first
      | exact unifyTerm_namesOnly T sorted _ _ _ _ h hF hG .nil
      | (split at h
         · exact unifyTermList_namesOnly T sorted _ _ _ _ h
             (List.all_eq_true.mp hF) (List.all_eq_true.mp hG) .nil
         · cases h)
      | cases h

theorem unifyAction_namesOnly (T : GTheory Sig) (sorted : List TermMetaId)
    {A B : GActionPattern Sig} {u : Unified Sig} (h : unifyAction T sorted A B = some u)
    (hA : A.namesOnly = true) (hB : B.namesOnly = true) :
    UnifiedNamesOnly u := by
  cases A <;> cases B <;> simp only [unifyAction] at h <;>
    first
      | exact unifyTerm_namesOnly T sorted _ _ _ _ h hA hB .nil
      | (split at h
         · exact unifyTermList_namesOnly T sorted _ _ _ _ h
             (List.all_eq_true.mp hA) (List.all_eq_true.mp hB) .nil
         · cases h)
      | cases h

theorem Unified.equations_namesOnly {u : Unified Sig} (hu : UnifiedNamesOnly u)
    (off : Nat) :
    NamesOnly (u.equations off) := by
  refine namesOnly_filterMap fun e he c hc => ?_
  have he' := hu.2 e (List.mem_reverse.mp he)
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc
    simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true]
    exact ⟨GTermPattern.namesOnly_subst (hu.1.toSubstOffset off) _ he'.1, he'.2⟩

/-! ## What the reductions that add a step add -/

theorem matchedRuleBody_namesOnly {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    (hlr : ruleNamesOnly lr = true) (hσ : σ.NamesOnly) (off : Nat) (p : TimeMetaId) :
    NamesOnly (matchedRuleBody lr σ off p) := by
  have hθ := hσ.toSubstOffset off
  have hr := ruleNamesOnly_iff.mp hlr
  refine namesOnly_cons.mpr ⟨Node.namesOnly_ofSubst hlr hθ,
    namesOnly_append.mpr
      ⟨namesOnly_map fun c hc => ?_, namesOnly_map fun A hA => ?_⟩⟩
  · exact GTermCondition.namesOnly_subst hθ c (hr.2.2.2 c hc)
  · exact GActionPattern.namesOnly_subst hθ A (hr.2.1 A hA)

theorem unifiedRuleBody_namesOnly {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hlr : ruleNamesOnly lr = true) (hu : UnifiedNamesOnly u) (off : Nat)
    (p : TimeMetaId) : NamesOnly (unifiedRuleBody lr u off p) :=
  namesOnly_append.mpr ⟨matchedRuleBody_namesOnly hlr hu.1 off p,
    Unified.equations_namesOnly hu off⟩

theorem nodeBody_namesOnly {n : Node Sig} (hn : n.namesOnly = true) (p : TimeMetaId) :
    NamesOnly (nodeBody n p) :=
  namesOnly_cons.mpr ⟨hn, namesOnly_append.mpr
    ⟨namesOnly_map fun _ hc => Node.side_namesOnly hn hc,
      namesOnly_map fun _ hA => Node.action_namesOnly hn hA⟩⟩

theorem exploitPremises_namesOnly (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {n : Node Sig} (hn : n.namesOnly = true) (s : TimeMetaId) (base : Nat) :
    NamesOnly (exploitPremises registry n s base) := by
  refine namesOnly_flatMap fun ⟨P, l⟩ hP => ?_
  have hPc := Node.premise_namesOnly hn (List.fst_mem_of_mem_zipIdx hP)
  have hone : ∀ (R : GLawfulProtocolRule Sig) (t : Sig.GTermPattern),
      ruleNamesOnly R = true → t.namesOnly = true →
      (Node.mk R [t]).namesOnly = true := fun R t hR ht =>
    Node.namesOnly_iff.mpr ⟨hR, by simp [ht]⟩
  cases P with
  | KU t =>
      simp only [exploitAt]
      split
      · exact namesOnly_cons.mpr ⟨hPc, namesOnly_cons.mpr ⟨rfl, namesOnly_nil⟩⟩
      · exact namesOnly_nil
  | In t =>
      simp only [exploitAt]
      split
      · refine namesOnly_append.mpr ⟨nodeBody_namesOnly (hone _ t isend_namesOnly hPc)
          _, ?_⟩
        simp only [namesOnly_cons, namesOnly_nil, and_true]
        exact ⟨rfl, hPc, rfl⟩
      · exact namesOnly_nil
  | Fr t =>
      simp only [exploitAt]
      split
      · exact namesOnly_append.mpr ⟨nodeBody_namesOnly (hone _ t fr_namesOnly hPc) _,
          by simp only [namesOnly_cons, namesOnly_nil, and_true]; rfl⟩
      · exact namesOnly_nil
  | _ => simp [exploitAt]

theorem withExploit_namesOnly (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NamesOnly body) (base : Nat) :
    NamesOnly (withExploit registry body base) := by
  unfold withExploit
  split
  · rename_i s n rest
    exact namesOnly_append.mpr ⟨h, exploitPremises_namesOnly registry
      (namesOnly_cons.mp h).1 s base⟩
  · exact h

theorem stepRecord_namesOnly {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} (hlr : ruleNamesOnly lr = true)
    (hσ : SubstNamesOnly σ) (d : TimeMetaId) : NamesOnly (stepRecord lr σ d) := by
  have hn := Node.namesOnly_ofSubst hlr hσ
  exact namesOnly_cons.mpr ⟨hn, namesOnly_map fun F hF =>
    Node.conclusion_namesOnly hn hF⟩

theorem kuImplicitAdded_namesOnly (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.namesOnly = true) →
      NamesOnly (kuImplicitAdded c j k as)
  | _, [], _ => namesOnly_nil
  | k, a :: as, h => by
      simp only [kuImplicitAdded, namesOnly_cons]
      exact ⟨h a (List.mem_cons_self ..), rfl,
        kuImplicitAdded_namesOnly c j (k + 1) as fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem coerceAtSlot_namesOnly (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) {t : Sig.GTermPattern} (ht : t.namesOnly = true)
    (j : TimeMetaId) : NamesOnly (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split
  · exact namesOnly_cons.mpr ⟨Node.namesOnly_ofSubst coerce_namesOnly
      fun _ => ht, namesOnly_nil⟩
  · exact namesOnly_nil

/-! ## What the reductions read off the context -/

theorem actionArgEquations_namesOnly {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    (hA : A.namesOnly = true) (hB : B.namesOnly = true) :
    ∀ e ∈ eqs, e.1.namesOnly = true ∧ e.2.namesOnly = true := by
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

theorem namesOnly_eqTerms {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : ∀ e ∈ eqs, e.1.namesOnly = true ∧ e.2.namesOnly = true) :
    NamesOnly (eqs.map fun e => Constraint.eqTerm e.1 e.2) :=
  namesOnly_map fun e he => by
    simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true]
    exact h e he

/-! ## Instances of a formula -/

theorem namesOnly_peelAllAux (φ : NNFFormula Sig) :
    ∀ (xs : List TermMetaId) (is : List TimeMetaId), φ.namesOnly = true →
      (φ.peelAllAux xs is).2.2.namesOnly = true := by
  induction φ with
  | allM s x b ih =>
      intro xs is h
      cases s with
      | msg => exact ih _ _ h
      | fresh | pub => exact h
  | allT i b ih => intro xs is h; exact ih _ _ h
  | _ => intro xs is h; exact h

theorem namesOnly_of_mem_disjuncts :
    ∀ (φ : NNFFormula Sig), φ.namesOnly = true → ∀ d ∈ φ.disjuncts,
      d.namesOnly = true
  | .or a b, h, d, hd => by
      simp only [NNFFormula.namesOnly, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact namesOnly_of_mem_disjuncts a h.1 d hd
      · exact namesOnly_of_mem_disjuncts b h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

theorem namesOnly_canonTEqAll :
    ∀ (φ : NNFFormula Sig), (canonTEqAll φ).namesOnly = φ.namesOnly
  | .atom b a => by
      cases a <;> simp only [canonTEqAll, canonTEq]
      split <;> rfl
  | .and a b | .or a b => by
      simp only [canonTEqAll, NNFFormula.namesOnly, namesOnly_canonTEqAll a,
        namesOnly_canonTEqAll b]
  | .allM s x b | .exM s x b | .allT x b | .exT x b => by
      simp only [canonTEqAll, NNFFormula.namesOnly, namesOnly_canonTEqAll b]
  | .tt | .ff => rfl

theorem namesOnly_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.namesOnly = true) →
      (orList ds).namesOnly = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, NNFFormula.namesOnly, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        namesOnly_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

/-- **An instance of a formula that writes names only, at bindings that write names only, writes
names only**: the residual is a disjunction of instances of the formula's disjuncts. -/
theorem instantiateE_namesOnly {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ) (hφ : φ.namesOnly = true)
    (hσ : σb.NamesOnly) : ψ.namesOnly = true := by
  have hθ : SubstNamesOnly (instSubst φ.peelAll.1 σb) := fun y => by
    unfold instSubst
    split
    · exact hσ.toSubst y
    · rfl
  unfold instantiateE at h
  dsimp only at h
  split at h
  · cases h
    refine namesOnly_orList _ fun d hd => ?_
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    simp only [Function.comp, namesOnly_canonTEqAll]
    exact NNFFormula.namesOnly_subst d₀ _ hθ (namesOnly_of_mem_disjuncts _
      (namesOnly_peelAllAux φ [] [] hφ) d₀ (List.mem_filter.mp hd₀).1)
  · cases h

/-! ## Each reduction keeps a context writing names only -/

/-- **Every case puts constraints that write names only in front of the context.** -/
def AddsNamesOnly (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NamesOnly X

/-- **Every case of a reduction writes names only.** -/
def CasesNamesOnly (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, NamesOnly c.2

theorem AddsNamesOnly.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNamesOnly ctx cases) (hctx : NamesOnly ctx) : CasesNamesOnly cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact namesOnly_append.mpr ⟨hnd, hctx⟩

theorem AddsNamesOnly.case {ctx X : Ctx Sig} {next : Supply} (h : NamesOnly X) :
    AddsNamesOnly ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNamesOnly.nil {ctx : Ctx Sig} : AddsNamesOnly ctx [] := nofun

theorem AddsNamesOnly.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNamesOnly ctx A) (hB : AddsNamesOnly ctx B) :
    AddsNamesOnly ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry writes names only, under the scope's checks. -/
local notation "RegistryNamesOnly" =>
  RulesNamesOnly registry

theorem actionOriginBranches_namesOnly [RegistryEvidence registry]
    (hreg : RegistryNamesOnly) {A : GActionPattern Sig} (hA : A.namesOnly = true)
    (slot : TimeMetaId) :
    AddsNamesOnly ctx (actionOriginBranches registry next ctx A slot) := by
  intro c hc
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, hap, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ hlr
    exact ⟨_, rfl, withExploit_namesOnly registry (unifiedRuleBody_namesOnly hco
      (unifyAction_namesOnly _ _ hu ((ruleNamesOnly_iff.mp hco).2.1 ap hap) hA) _ _) _⟩

theorem nodeActionBranches_namesOnly {n : Node Sig} (hn : n.namesOnly = true)
    {A : GActionPattern Sig} (hA : A.namesOnly = true) :
    AddsNamesOnly ctx (nodeActionBranches registry next ctx n A) := by
  intro c hc
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine ⟨_, rfl, namesOnly_eqTerms fun e he => ?_⟩
    exact actionArgEquations_namesOnly heqs (Node.action_namesOnly hn ha) hA e
      (List.mem_of_mem_filter he)

theorem freshUnique_namesOnly [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  exact AddsNamesOnly.case (namesOnly_map fun _ _ => Constraint.namesOnly_eqIdx _ _)

theorem copyWith_namesOnly {a b : TermMetaId} {c d : Constraint Sig}
    (hc : c.namesOnly = true) (h : copyWith a b c = some d) : d.namesOnly = true := by
  have hθ : SubstNamesOnly (metaSubst1 (Sig := Sig) a b) := fun m => by
    unfold metaSubst1; split <;> rfl
  unfold copyWith at h
  split at h
  · split at h
    · cases h; exact GTermPattern.namesOnly_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.namesOnly_subst hθ _ hc
    · cases h
  · cases h

theorem copyAssigned_namesOnly {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (hc : c.namesOnly = true) (h : copyAssigned A c = some d) : d.namesOnly = true := by
  have hθ : SubstNamesOnly (assignSubst (Sig := Sig) A) := fun m => by
    unfold assignSubst; rfl
  unfold copyAssigned at h
  split at h
  · split at h
    · cases h; exact GTermPattern.namesOnly_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.namesOnly_subst hθ _ hc
    · cases h
  · cases h

theorem splitEq_namesOnly (hctx : NamesOnly ctx) {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNamesOnly ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    refine AddsNamesOnly.append (AddsNamesOnly.case ?_) (AddsNamesOnly.case ?_)
    · exact namesOnly_cons.mpr ⟨rfl, namesOnly_filterMap fun c hc d hd =>
        copyWith_namesOnly (hctx.expand c hc) hd⟩
    · exact namesOnly_cons.mpr ⟨rfl, namesOnly_nil⟩

theorem consumerCollide_namesOnly [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNamesOnly.case (by simp)

theorem splitAtoms_namesOnly (hctx : NamesOnly ctx) {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [namesOnly_append]
    refine ⟨⟨namesOnly_map fun _ _ => rfl, namesOnly_filterMap fun c hc d hd =>
      copyAssigned_namesOnly (hctx.expand c hc) hd⟩,
      namesOnly_flatMap fun _ _ => namesOnly_map fun _ _ => rfl⟩
  · cases h

theorem instantiate_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hσ : σ.all (fun b => b.2.namesOnly) = true)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφc : φ.namesOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    dsimp only at h
    split at h
    · cases h; exact AddsNamesOnly.nil
    · rename_i ψ _ hψ
      cases h
      exact AddsNamesOnly.case (namesOnly_cons.mpr
        ⟨instantiateE_namesOnly hψ hφc fun b hb => List.all_eq_true.mp hσ b hb,
          namesOnly_nil⟩)
    · cases h
  · cases h

theorem openExistsMsg_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNamesOnly ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφc : φ.namesOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i srt x body
      dsimp only at h
      split at h
      · cases h
        have hθ : SubstNamesOnly (openMsgSubst (Sig := Sig) x ⟨next.term⟩) := fun m => by
          unfold openMsgSubst; split <;> rfl
        refine AddsNamesOnly.case (namesOnly_cons.mpr
          ⟨NNFFormula.namesOnly_subst body id hθ hφc, ?_⟩)
        unfold sortConditions
        split <;> simp only [namesOnly_cons, namesOnly_nil, and_true] <;> rfl
      · cases h
    · cases h
  · cases h

theorem kuLog_namesOnly [RegistryEvidence registry] (hctx : NamesOnly ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNamesOnly ctx cases := by
  unfold checkKuLogReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.namesOnly = true := hctx.expand _ hc.2
    exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨ht,
      namesOnly_cons.mpr ⟨rfl, namesOnly_nil⟩⟩)
  · cases h

theorem kuFact_namesOnly [RegistryEvidence registry] (hctx : NamesOnly ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.namesOnly = true := hctx.expand _ hc.2
    exact AddsNamesOnly.case (by
      simp only [namesOnly_cons, namesOnly_nil, and_true]
      exact ⟨ht, rfl, rfl⟩)
  · cases h

theorem inLog_namesOnly [RegistryEvidence registry] (hctx : NamesOnly ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsNamesOnly ctx cases := by
  unfold checkInLogReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.namesOnly = true := hctx.expand _ hc.2
    exact AddsNamesOnly.case (by
      simp only [namesOnly_cons, namesOnly_nil, and_true]
      exact ⟨ht, ht, rfl⟩)
  · cases h

theorem openExistsAction_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNamesOnly ctx cases := by
  unfold checkOpenExistsAction at h
  split at h
  · rename_i hφ
    have hφc : φ.namesOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · split at h
      · cases h
        exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨hφc, namesOnly_nil⟩)
      · cases h
    · cases h
  · cases h

theorem decomposeFormula_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNamesOnly ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.namesOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i l r
      cases h
      simp only [NNFFormula.namesOnly, Bool.and_eq_true] at hφc
      exact AddsNamesOnly.case (X := [.formula l, .formula r]) (by
        simp only [namesOnly_cons, namesOnly_nil, and_true]; exact hφc)
    · rename_i l r
      cases h
      simp only [NNFFormula.namesOnly, Bool.and_eq_true] at hφc
      exact AddsNamesOnly.append
        (AddsNamesOnly.case (X := [.formula l])
          (namesOnly_cons.mpr ⟨hφc.1, namesOnly_nil⟩))
        (AddsNamesOnly.case (X := [.formula r])
          (namesOnly_cons.mpr ⟨hφc.2, namesOnly_nil⟩))
    · cases h
  · cases h

end Checkers

/-! ## Source cases -/

theorem materializeFrom_namesOnly (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.namesOnly = true) →
      NamesOnly (FactSourceCase.materializeFrom q k Fs)
  | _, [], _ => namesOnly_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeFrom, namesOnly_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeFrom_namesOnly q (k + 1) Fs fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

theorem materializeConcluded_namesOnly (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.namesOnly = true) →
      NamesOnly (FactSourceCase.materializeConcluded q k Fs)
  | _, [], _ => namesOnly_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeConcluded, namesOnly_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeConcluded_namesOnly q (k + 1) Fs
          fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

/-- **The constraints of a case that writes names only write names only.** -/
theorem FactSourceCase.NamesOnly.added {c : FactSourceCase Sig} (h : c.NamesOnly)
    (q : TimeMetaId) (k : Nat) : NamesOnly (c.added q k) := by
  obtain ⟨he, hi, hc, hb⟩ := h
  simp only [FactSourceCase.added, namesOnly_append]
  refine ⟨⟨⟨namesOnly_eqTerms he, materializeFrom_namesOnly q k _ hi⟩,
    materializeConcluded_namesOnly q _ _ hc⟩, ?_⟩
  revert hb
  generalize c.built = b
  intro hb
  cases b with
  | none => exact namesOnly_nil
  | some n =>
      exact namesOnly_append.mpr ⟨nodeBody_namesOnly (hb n rfl) _,
        namesOnly_cons.mpr ⟨rfl, namesOnly_nil⟩⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry writes names only, under the scope's checks. -/
local notation "RegistryNamesOnly" =>
  RulesNamesOnly registry

theorem producerBranches_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    {F : GFactPattern Sig} (hF : F.namesOnly = true) (slot : TimeMetaId) :
    AddsNamesOnly ctx (producerBranches registry refs next ctx F slot) := by
  intro c hc
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ ((registry.resolveSources_keepsNamesOnly hsrc.keeps F).1 lr hlr)
    exact ⟨_, rfl, namesOnly_cons.mpr ⟨rfl, withExploit_namesOnly registry
      (unifiedRuleBody_namesOnly hco (unifyFact_namesOnly _ _ hu
        ((ruleNamesOnly_iff.mp hco).2.2.1 fp hfp) hF) _ _) _⟩⟩

theorem producerCases_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    (hctx : NamesOnly ctx) {F : GFactPattern Sig} (hF : F.namesOnly = true)
    (slot : TimeMetaId) : AddsNamesOnly ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      have hk := (registry.resolveSources_keepsNamesOnly hsrc.keeps F).2 refined hrefined
      exact ⟨_, rfl, FactSourceCase.NamesOnly.added (hk hreg hF next ctx.sourceView
        cs hctx.sourceView hcs sc hsc) _ _⟩
    · exact producerBranches_namesOnly registry hreg refs hsrc hF slot
  · exact producerBranches_namesOnly registry hreg refs hsrc hF slot

theorem producer_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    (hctx : NamesOnly ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · rename_i slot hslot
    cases h
    exact producerCases_namesOnly registry hreg refs hsrc hctx
      (hctx.expand _ (factInState_of_consumedSlot? hslot)) _
  · cases h

theorem producerAt_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    (hctx : NamesOnly ctx) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · rename_i hm
    cases h
    exact producerCases_namesOnly registry hreg refs hsrc hctx
      (hctx.expand _ (List.contains_iff_mem.mp hm)) _
  · cases h

end Checkers

theorem conjSignedAtoms_namesOnly :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → φ.namesOnly = true →
        ∀ sa ∈ atoms, sa.2.toTrace.namesOnly = true
  | .atom b a, atoms, h, hφ, sa, hsa => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hsa
      subst hsa; exact hφ
  | .and l r, atoms, h, hφ, sa, hsa => by
      simp only [NNFFormula.namesOnly, Bool.and_eq_true] at hφ
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        cases h
        rcases List.mem_append.mp hsa with hsa | hsa
        · exact conjSignedAtoms_namesOnly hl hφ.1 sa hsa
        · exact conjSignedAtoms_namesOnly hr hφ.2 sa hsa
      · cases h
  | .tt, _, h, _, _, _ | .ff, _, h, _, _, _ | .or _ _, _, h, _, _, _ | .allM _ _ _, _, h, _, _, _
  | .exM _ _ _, _, h, _, _, _ | .allT _ _, _, h, _, _, _ | .exT _ _, _, h, _, _, _ => by
      simp [conjSignedAtoms] at h

theorem FormulaAtom.renameSlot_namesOnly (src dst : TimeMetaId) (a : FormulaAtom Sig) :
    (a.renameSlot src dst).toTrace.namesOnly = a.toTrace.namesOnly := by
  cases a <;> rfl

theorem unifyPartsN_namesOnly (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.namesOnly = true → r.namesOnly = true →
      ∀ e ∈ unifyPartsN argwise n l r, e.1.namesOnly = true ∧ e.2.namesOnly = true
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
            exact unifyPartsN_namesOnly argwise n p.1 p.2
              (GTermPattern.args_namesOnly hl _ (List.of_mem_zip hp).1)
              (GTermPattern.args_namesOnly hr _ (List.of_mem_zip hp).2) e he
          · simp only [List.mem_singleton] at he
            subst he; exact ⟨hl, hr⟩
        · simp only [List.mem_singleton] at he
          subst he; exact ⟨hl, hr⟩

theorem unifyParts_namesOnly (T : GTheory Sig) {l r : Sig.GTermPattern}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : unifyParts T l r = some eqs)
    (hl : l.namesOnly = true) (hr : r.namesOnly = true) :
    ∀ e ∈ eqs, e.1.namesOnly = true ∧ e.2.namesOnly = true := by
  unfold unifyParts at h
  split at h
  · cases h
  · cases h
    exact unifyPartsN_namesOnly T.argwise _ l r hl hr

/-- A pattern the context logs `KU` of at `#j`, after its definitions, writes names only. -/
theorem logsKUAfter_namesOnly (T : GTheory Sig) {X : Ctx Sig} (hX : NamesOnly X)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) j = true) :
    t.namesOnly = true := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  have hco := hX c hc
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    exact namesOnly_of_resolveN _ _ t (hct.2 ▸ hX.resolveN T _ hco)
  · cases hct

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry writes names only, under the scope's checks. -/
local notation "RegistryNamesOnly" =>
  RulesNamesOnly registry

theorem rewriteObserved_namesOnly (hctx : NamesOnly ctx) {A : GActionPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hA := hctx.expand.observed (observed_slot_mem hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.namesOnly = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsNamesOnly.case (namesOnly_cons.mpr
        ⟨GActionPattern.namesOnly_replaceP (fun _ => hd) A hA, namesOnly_nil⟩)
    · cases h

theorem rewriteFact_namesOnly (hctx : NamesOnly ctx) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkRewriteFactReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hF : F.namesOnly = true := hctx.expand _ (factInState_of_consumedSlot? hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.namesOnly = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsNamesOnly.case (namesOnly_cons.mpr
        ⟨GFactPattern.namesOnly_replaceP (fun _ => hd) F hF, namesOnly_nil⟩)
    · cases h

theorem decomposeResolved_namesOnly (hctx : NamesOnly ctx) {l r : Sig.GTermPattern}
    (h : decomposeResolved registry next ctx l r = some cases) : AddsNamesOnly ctx cases := by
  unfold decomposeResolved at h
  split at h
  · rename_i heq
    have hlr : l.namesOnly = true ∧ r.namesOnly = true := by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
      rcases heq with heq | heq
      · have := hctx _ heq
        simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
        exact this
      · have := hctx _ heq
        simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
        exact ⟨this.2, this.1⟩
    have hl := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.1
    have hr := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.2
    dsimp only at h
    split at h
    · rename_i f as g bs hf hg
      rw [hf] at hl; rw [hg] at hr
      split at h
      · cases h
        exact AddsNamesOnly.case (namesOnly_eqTerms fun e he =>
          ⟨GTermPattern.args_namesOnly hl _ (List.of_mem_zip he).1,
            GTermPattern.args_namesOnly hr _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
      exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨by
        simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true]; exact ⟨rfl, hr⟩,
        namesOnly_nil⟩)
    · cases h
      exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨by
        simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true]; exact ⟨hl, rfl⟩,
        namesOnly_nil⟩)
    · cases h
  · cases h

theorem decomposeTermEq_namesOnly (hctx : NamesOnly ctx) {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have hfg : (GTermPattern.func f as).namesOnly = true ∧
          (GTermPattern.func g bs).namesOnly = true := by
        rcases hc.2 with heq | heq
        · have := hctx _ heq
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
          exact this
        · have := hctx _ heq
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
          exact ⟨this.2, this.1⟩
      split at h
      · cases h
        exact AddsNamesOnly.case (namesOnly_eqTerms fun e he =>
          ⟨GTermPattern.args_namesOnly hfg.1 _ (List.of_mem_zip he).1,
            GTermPattern.args_namesOnly hfg.2 _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · exact decomposeResolved_namesOnly registry hctx h

theorem openExistsFormula_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNamesOnly ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.namesOnly = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i bound body
      split at h
      · rename_i atoms hatoms
        cases h
        refine AddsNamesOnly.case (namesOnly_map fun sa hsa => ?_)
        show (sa.2.renameSlot bound _).toTrace.namesOnly = true
        rw [FormulaAtom.renameSlot_namesOnly]
        exact conjSignedAtoms_namesOnly hatoms hφc sa hsa
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · cases h
          exact AddsNamesOnly.case (namesOnly_cons.mpr
            ⟨NNFFormula.namesOnly_subst body _ SubstNamesOnly.metaVar hφc,
              namesOnly_nil⟩)
        · cases h
    · cases h
  · cases h

theorem chainUnique_namesOnly [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNamesOnly.case (by simp)

theorem nodeEq_namesOnly (hctx : NamesOnly ctx) {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNamesOnly ctx cases := by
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
      · refine AddsNamesOnly.case (namesOnly_eqTerms fun e he => ?_)
        obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
        obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ :=
          mem_nodePairs_nodes (by rw [hps]; exact hp)
        unfold Node.paramEquations at he
        obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp he
        split at hx
        · cases hx
        · cases hx
          exact ⟨Node.σ_namesOnly (hctx _ h₁) x, Node.σ_namesOnly (hctx _ h₂) x⟩
      · exact AddsNamesOnly.nil
  · cases h

theorem solvePremiseBranches_namesOnly [RegistryEvidence registry]
    (hreg : RegistryNamesOnly) {P : GFactPattern Sig} (hP : P.namesOnly = true)
    (t : TimeMetaId) (l : Nat) :
    AddsNamesOnly ctx (solvePremiseBranches registry next ctx P t l) := by
  intro c hc
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ hlr
    exact ⟨_, rfl, namesOnly_cons.mpr ⟨rfl, withExploit_namesOnly registry
      (unifiedRuleBody_namesOnly hco (unifyFact_namesOnly _ _ hu
        ((ruleNamesOnly_iff.mp hco).2.2.1 fp (List.fst_mem_of_mem_zipIdx hfp)) hP) _ _) _⟩⟩

theorem kdPremiseBranch_namesOnly (t : TimeMetaId) (l : Nat) :
    AddsNamesOnly ctx [kdPremiseBranch next ctx t l] :=
  AddsNamesOnly.case (namesOnly_append.mpr ⟨stepRecord_namesOnly irecv_namesOnly
    (fun _ => rfl) _, namesOnly_cons.mpr ⟨rfl, namesOnly_nil⟩⟩)

theorem solvePremise_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (hctx : NamesOnly ctx) {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    have hnc : n.namesOnly = true := hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))
    split at h
    · rename_i P hP
      have hPc := Node.premise?_namesOnly hnc hP
      split at h
      · cases h; exact kdPremiseBranch_namesOnly t l
      · cases h; exact solvePremiseBranches_namesOnly registry hreg hPc t l
    · cases h
  · cases h

theorem edgeUnique_namesOnly {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNamesOnly.nil | exact AddsNamesOnly.case (by simp)

theorem solveAction_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (hctx : NamesOnly ctx) {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hm
    have hA := hctx.expand.observed (List.contains_iff_mem.mp hm)
    split at h
    · rename_i n hn
      cases h
      exact nodeActionBranches_namesOnly registry
        (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hA
    · cases h
      exact actionOriginBranches_namesOnly registry hreg hA _
  · cases h

theorem splitNotBefore_namesOnly {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNamesOnly ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNamesOnly.append (AddsNamesOnly.case (by simp))
      (AddsNamesOnly.case (by simp))
  · cases h

theorem chainStep_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (hctx : NamesOnly ctx) {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkChainStepAtReduction at h
  split at h
  · split at h
    · rename_i a u ha hu
      have hac : a.namesOnly = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp ha
        exact Node.conclusion?_namesOnly (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have huc : u.namesOnly = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp hu
        exact Node.premise?_namesOnly (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have hres := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hac
      have hresu := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) huc
      cases h
      unfold chainStepAtBranches
      refine AddsNamesOnly.append ?_ ?_
      · split
        · rename_i eqs heqs
          exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨rfl, namesOnly_eqTerms
            (unifyParts_namesOnly _ heqs hres hresu)⟩)
        · exact AddsNamesOnly.nil
      · intro c' hc'
        obtain ⟨lr, hlr, hc'⟩ := List.mem_flatMap.mp hc'
        have hco := hreg _ hlr
        split at hc'
        · obtain ⟨⟨P, kd⟩, hP, hc'⟩ := List.mem_filterMap.mp hc'
          dsimp only at hc'
          split at hc'
          · rename_i carrier
            have hcar : carrier.namesOnly = true :=
              (ruleNamesOnly_iff.mp hco).1 _ (List.fst_mem_of_mem_zipIdx hP)
            split at hc'
            · cases hc'
            · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc'
              have hf := unifyTerm_namesOnly _ _ _ _ _ _ hfound hcar hres .nil
              exact ⟨_, rfl, namesOnly_cons.mpr ⟨rfl, namesOnly_append.mpr
                ⟨namesOnly_append.mpr ⟨withExploit_namesOnly registry
                  (stepRecord_namesOnly hco (hf.1.toSubstOffset _) _) _,
                  Unified.equations_namesOnly hf _⟩,
                  namesOnly_cons.mpr ⟨rfl, namesOnly_nil⟩⟩⟩⟩
          · cases hc'
        · cases hc'
    · cases h
  · cases h

theorem irreducibleEq_namesOnly (hctx : NamesOnly ctx) {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkIrreducibleEqReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    have hp : p.namesOnly = true := hctx _ hc.1.2
    have hq : q.namesOnly = true := hctx _ hc.2
    split at h
    · rename_i f as g bs
      dsimp only at h
      split at h
      · cases h
        exact AddsNamesOnly.case (namesOnly_eqTerms fun e he =>
          ⟨GTermPattern.args_namesOnly hp _ (List.of_mem_zip he).1,
            GTermPattern.args_namesOnly hq _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · cases h

theorem kuImplicit_namesOnly (hctx : NamesOnly ctx) {transparent : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkKuImplicitReduction at h
  split at h
  · rename_i f as
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func f as).namesOnly = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_namesOnly registry.theory hctx.expand hm
      cases h
      exact AddsNamesOnly.case
        (kuImplicitAdded_namesOnly _ _ _ _ (GTermPattern.args_namesOnly ht))
    · cases h
  · cases h

theorem kuUnique_namesOnly {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNamesOnly.case (by simp)
  · cases h

theorem kdUnique_namesOnly {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNamesOnly.case (by simp)
  · cases h

theorem kdBeforeKuAfter_namesOnly (hctx : NamesOnly ctx) {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : kdBeforeKuAfter registry heads next ctx t i j = some cases) :
    AddsNamesOnly ctx cases := by
  unfold kdBeforeKuAfter at h
  dsimp only at h
  split at h
  · rename_i hlog
    have ht := logsKUAfter_namesOnly registry.theory hctx.expand hlog
    split at h
    · cases h
      exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨rfl,
        coerceAtSlot_namesOnly registry heads ht j⟩)
    · split at h
      · cases h
        exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨ht,
          coerceAtSlot_namesOnly registry heads ht j⟩)
      · cases h
  · cases h

theorem kdBeforeKu_namesOnly (hctx : NamesOnly ctx) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hm
      have ht : t.namesOnly = true := hctx.expand _ (List.contains_iff_mem.mp hm)
      split at h
      · cases h
        exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨rfl,
          coerceAtSlot_namesOnly registry heads ht j⟩)
      · split at h
        · cases h
          exact AddsNamesOnly.case (namesOnly_cons.mpr ⟨ht,
            coerceAtSlot_namesOnly registry heads ht j⟩)
        · exact kdBeforeKuAfter_namesOnly registry hctx h
    · exact kdBeforeKuAfter_namesOnly registry hctx h
  · cases h

theorem substitute_namesOnly (hctx : NamesOnly ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesNamesOnly cases := by
  have hsub : ∀ t', t'.namesOnly = true →
      NamesOnly (ctx.map (Constraint.substitute registry.theory x t')) := fun t' ht' =>
    namesOnly_map fun c hc => Constraint.namesOnly_substitute _ ht' c (hctx c hc)
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i heq
      cases h
      have ht : t.namesOnly = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true] at this
          exact this.1
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hsub t ht
    · split at h
      · rename_i heq
        cases h
        have ht : t.namesOnly = true := by
          obtain ⟨e, he, hee⟩ := List.any_eq_true.mp heq
          have := ctxEqPairs_namesOnly registry.theory hctx e he
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hee
          rcases hee with rfl | rfl
          · exact this.2
          · exact this.1
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact namesOnly_append.mpr ⟨namesOnly_cons.mpr ⟨by
          simp only [Constraint.namesOnly_eqTerm, Bool.and_eq_true]; exact ⟨rfl, ht⟩,
          namesOnly_nil⟩, hsub t ht⟩
      · cases h

theorem normalize_namesOnly (hctx : NamesOnly ctx) {p q : Sig.GTermPattern}
    (hpq : (!p.namesOnly || q.namesOnly) = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesNamesOnly cases := by
  have hpq' : p.namesOnly = true → q.namesOnly = true := fun hp => by
    simpa [hp] using hpq
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact namesOnly_map fun d hd => Constraint.namesOnly_replaceP hpq' d (hctx d hd)
  · cases h

/-- **Every leaf of a source table writes names only.**  An entry's case is one of them, renamed
into the using context.  The empty table has no leaf. -/
def TableNamesOnly (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, NamesOnly leaf

theorem tableSolveActionCases?_namesOnly [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableNamesOnly table) (hctx : NamesOnly ctx)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsNamesOnly ctx cases := by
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
      have hA : A.namesOnly = true := by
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
      have hθ : SubstNamesOnly u.termOf := by
        unfold SourceEntry.useAt? at hu
        split at hu
        · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hu
          exact matchActionPat_namesOnly hσ hA
        · cases hu
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      refine ⟨_, rfl, (namesOnly_map fun d hd => ?_).filter _⟩
      unfold SourceEntry.renameAt
      refine Constraint.namesOnly_rename (fun m => ?_) _ d (ht e he leaf hleaf d hd)
      unfold useSubst
      split
      · exact hθ m
      · rfl
    · cases hcs
  · cases h

theorem unionPatternParts_namesOnly (u : Sig.FunSym) :
    ∀ (p : Sig.GTermPattern), p.namesOnly = true →
      ∀ q ∈ unionPatternParts u p, q.namesOnly = true
  | .func f [a, b], hp, q, hq => by
      have ha := GTermPattern.args_namesOnly hp a (by simp)
      have hb := GTermPattern.args_namesOnly hp b (by simp)
      simp only [unionPatternParts] at hq
      split at hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact unionPatternParts_namesOnly u a ha q hq
        · exact unionPatternParts_namesOnly u b hb q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hp
  | .metaVar _, hp, q, hq | .concrete _, hp, q, hq | .func _ [], hp, q, hq
  | .func _ [_], hp, q, hq | .func _ (_ :: _ :: _ :: _), hp, q, hq => by
      simp only [unionPatternParts, List.mem_singleton] at hq; subst hq; exact hp

theorem kuUnion_namesOnly (hctx : NamesOnly ctx) {unions : List Sig.FunSym}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNamesOnly ctx cases := by
  unfold checkKuUnionReduction at h
  split at h
  · rename_i u a b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func u [a, b]).namesOnly = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_namesOnly registry.theory hctx.expand hm
      cases h
      exact AddsNamesOnly.case (kuImplicitAdded_namesOnly _ _ _ _ fun q hq =>
        unionPatternParts_namesOnly u _ ht q (List.mem_of_mem_filter hq))
    · cases h
  · cases h

end Checkers


/-! ## Every reduction keeps a context writing names only -/

/-- **Every case of a reduction whose data write names only writes names only**, from a context
that writes names only, on a registry whose rules write names only and whose carrier has no table
of variants and no group, with sources that keep a context writing names only. -/
theorem checkReductionFrom_namesOnly (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesNamesOnly registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NamesOnly ctx) (hr : r.dataNamesOnly = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesNamesOnly cases := by
  cases r with
  | producer F => exact (producer_namesOnly registry hreg refs hsrc hctx h).cases hctx
  | producerAt F slot => exact (producerAt_namesOnly registry hreg refs hsrc hctx h).cases hctx
  | substitute x t => exact substitute_namesOnly registry hctx h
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
  | normalize p q => exact normalize_namesOnly registry hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_namesOnly registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_namesOnly hctx h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_namesOnly hctx h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_namesOnly hctx h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_namesOnly hctx h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_namesOnly registry hctx h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_namesOnly hctx h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_namesOnly registry h).cases hctx
  | splitEq a b => exact (splitEq_namesOnly hctx h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_namesOnly registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_namesOnly registry hctx h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_namesOnly registry hctx hr h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_namesOnly hctx h).cases hctx
  | kuLog t s => exact (kuLog_namesOnly registry hctx h).cases hctx
  | kuFact t j => exact (kuFact_namesOnly registry hctx h).cases hctx
  | inLog t s => exact (inLog_namesOnly registry hctx h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_namesOnly h).cases hctx
  | nodeEq s t => exact (nodeEq_namesOnly hctx h).cases hctx
  | solvePremise t l => exact (solvePremise_namesOnly registry hreg hctx h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_namesOnly h).cases hctx
  | solveAction s A => exact (solveAction_namesOnly registry hreg hctx h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_namesOnly registry hctx h).cases hctx
  | chainStep s k t l => exact (chainStep_namesOnly registry hreg hctx h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep, whose data write names only,
writes names only**, from a context that writes names only, with the scope's conditions of
`checkReductionFrom_namesOnly`, and a source table whose leaves write names only. -/
theorem checkReductionFromR_namesOnly (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesNamesOnly registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    (D : CriteriaData Sig) (ht : TableNamesOnly D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NamesOnly ctx) (hr : r.dataNamesOnly = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesNamesOnly cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_namesOnly registry hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_namesOnly registry hctx hi).cases hctx
  | kuUnique t i j => exact (kuUnique_namesOnly registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_namesOnly registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_namesOnly registry hctx h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_namesOnly registry hreg hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_namesOnly registry ht hctx hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_namesOnly registry hreg hv hg refs hsrc hctx hr h

/-! ## The scope's checks -/

/-- **A formula writes names only exactly where its term patterns do**
(`SolvedForm.formulaArgs`), the patterns the scope's check reads (`Ctx.namesOnlyB`). -/
theorem NNFFormula.namesOnly_eq_formulaArgs :
    ∀ φ : NNFFormula Sig, φ.namesOnly = (SolvedForm.formulaArgs φ).all GTermPattern.namesOnly
  | .tt | .ff => rfl
  | .atom _ (.action A _) => by
      cases A <;> simp [NNFFormula.namesOnly, FormulaAtom.toTrace, TraceFormula.namesOnly,
        SolvedForm.formulaArgs, SolvedForm.actionArgs]
  | .atom _ (.mEq a b) => by
      simp [NNFFormula.namesOnly, FormulaAtom.toTrace, TraceFormula.namesOnly,
        SolvedForm.formulaArgs]
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) => rfl
  | .and a b | .or a b => by
      simp only [NNFFormula.namesOnly, SolvedForm.formulaArgs, List.all_append,
        NNFFormula.namesOnly_eq_formulaArgs a, NNFFormula.namesOnly_eq_formulaArgs b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.namesOnly, SolvedForm.formulaArgs,
        NNFFormula.namesOnly_eq_formulaArgs b]

theorem factArgs_namesOnly {F : GFactPattern Sig} :
    (SolvedForm.factArgs F).all GTermPattern.namesOnly = F.namesOnly := by
  cases F <;> simp [SolvedForm.factArgs]

theorem actionArgs_namesOnly {A : GActionPattern Sig} :
    (SolvedForm.actionArgs A).all GTermPattern.namesOnly = A.namesOnly := by
  cases A <;> simp [SolvedForm.actionArgs]

/-- **The patterns of a constraint the scope's check reads write names only** where the
constraint does (`SolvedForm.constraintArgs`): a node's are the patterns of its parameters. -/
theorem constraintArgs_namesOnly {c : Constraint Sig} (h : c.namesOnly = true) :
    ∀ p ∈ SolvedForm.constraintArgs c, p.namesOnly = true := by
  intro p hp
  cases c with
  | formula φ =>
      have h' : (SolvedForm.formulaArgs φ).all GTermPattern.namesOnly = true := by
        rw [← NNFFormula.namesOnly_eq_formulaArgs]; exact h
      exact List.all_eq_true.mp h' p hp
  | frPremise n _ =>
      simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp
      subst hp; exact h
  | factInState F _ | premiseAt F _ | conclusionAt F _ =>
      have h' : (SolvedForm.factArgs F).all GTermPattern.namesOnly = true := by
        rw [factArgs_namesOnly]; exact h
      exact List.all_eq_true.mp h' p hp
  | termCondition cond =>
      cases cond <;>
        (simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp; subst hp; exact h)
  | node _ n =>
      simp only [SolvedForm.constraintArgs, List.mem_map] at hp
      obtain ⟨m, -, rfl⟩ := hp
      exact Node.σ_namesOnly h m
  | irreducible q | irreducibleAC q =>
      simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp
      subst hp; exact h
  | ruleAt _ _ | edge _ _ _ _ | chain _ _ _ _ => simp [SolvedForm.constraintArgs] at hp

/-- **A context that writes names only passes the scope's check** (`Ctx.namesOnlyB`). -/
theorem _root_.Tamalean.Core.Refutation.Checker.NamesOnly.namesOnlyB {X : Ctx Sig}
    (h : NamesOnly X) : X.namesOnlyB = true := by
  unfold Ctx.namesOnlyB
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  exact constraintArgs_namesOnly (h c hc) p hp

/-- **A context of formulas only that passes the scope's check writes names only**, as the scope
asks of a seed (`Ctx.formulasOnlyB`, `Ctx.namesOnlyB`). -/
theorem namesOnly_of_namesOnlyB {X : Ctx Sig} (hf : X.formulasOnlyB = true)
    (hn : X.namesOnlyB = true) : NamesOnly X := by
  intro c hc
  have hcf := List.all_eq_true.mp hf c hc
  unfold Ctx.namesOnlyB at hn
  cases c with
  | formula φ =>
      show φ.namesOnly = true
      rw [NNFFormula.namesOnly_eq_formulaArgs]
      exact List.all_eq_true.mpr fun p hp =>
        List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨_, hc, hp⟩)
  | _ => simp [Constraint.isFormula] at hcf

/-- **Every rule of the registry writes names only** (`RulesNamesOnly`), where the scope's check
finds its facts and actions writing names only (`GRuleRegistry.namesOnlyB`) and its side
conditions are sort conditions on variables (`GRuleRegistry.sidesOnVariablesB`). -/
theorem rulesNamesOnly_of_namesOnlyB {registry : GRuleRegistry Sig}
    (hn : registry.namesOnlyB = true) (hs : registry.sidesOnVariablesB = true) :
    RulesNamesOnly registry := by
  intro lr hlr
  unfold GRuleRegistry.namesOnlyB at hn
  have hargs : ∀ p ∈ SolvedForm.ruleArgs lr, p.namesOnly = true := fun p hp =>
    List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨lr, hlr, hp⟩)
  simp only [SolvedForm.ruleArgs, List.mem_append, List.mem_flatMap] at hargs
  refine ruleNamesOnly_iff.mpr ⟨fun F hF => ?_, fun A hA => ?_, fun F hF => ?_, fun c hc => ?_⟩
  · rw [← factArgs_namesOnly]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inl (.inl ⟨F, hF, hp⟩))
  · rw [← actionArgs_namesOnly]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inl (.inr ⟨A, hA, hp⟩))
  · rw [← factArgs_namesOnly]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inr ⟨F, hF, hp⟩)
  · have := onVariable_of_mem hs hlr c hc
    cases c with
    | isFresh t | isConst t =>
        cases t with
        | metaVar _ => rfl
        | concrete _ | func _ _ => simp [GTermCondition.onVariable] at this

/-! ## The contexts the checker reaches -/

/-- **Every context the checker reaches from a seed that writes names only writes names only**
(`NamesOnly`): every concrete term of its nodes' instances, facts, actions, equations, sort
conditions and formulas, and of the rules of its nodes, is a name.  On a registry whose rules
write names only (`RulesNamesOnly`), over a carrier without a table of variants and without a
group, with sources that keep a context writing names only (`NamesOnlySources`) and a source
table whose leaves write names only (`TableNamesOnly`).  Every reduction `Reached` follows has
data that write names only (`Reduction.dataNamesOnly`), and each of its cases writes names only
(`checkReductionFromR_namesOnly`). -/
theorem Reached.namesOnly {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hreg : RulesNamesOnly registry) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hsrc : NamesOnlySources refs)
    (ht : TableNamesOnly D.table) (hseed : NamesOnly ctx₀)
    (h : Reached registry refs D ctx₀ ctx) : NamesOnly ctx := by
  induction h with
  | seed => exact hseed
  | step _ _ _ hn _ hcs hc ih =>
      exact checkReductionFromR_namesOnly registry hreg hv hg refs hsrc D ht ih hn hcs _ hc

end Tamalean.Core.Refutation.Search
