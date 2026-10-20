import Tamalean.Core.Search.Invariant.NoDestructor
import Tamalean.Core.Search.Invariant.SidesRecorded
import Tamalean.Core.Proof.Sources.PrimeFreeSources

/-!
# No context the checker reaches has a name with a prime

A context's names have no prime when no public name of its patterns has one, nor one of the rules
of its steps (`NamesUnprimed`).  The completeness statements are for a seed whose names have none,
on a model whose rules have none (`Search.Scope`); this module shows that no context the checker
reaches from such a seed has one either (`Reached.namesUnprimed`).  The construction of a trace
from a solved leaf names the public variables the leaf leaves open `A'`, `B'`, …
(`SolvedForm.publicName`), so that, at a leaf the checker reaches, these names are none the leaf
or the rules mention, and the construction's names are faithful
(`SolvedForm.openNamesFaithful_of_unprimedNamesB`).

The proof has the shape of the one for destructors (`NoDestructor.lean`): one syntactic lemma per
checker.  A case of a reduction is the context with constraints in front that are built from the
context's patterns, the patterns of the registry's rules and new metavariables
(`AddsNamesUnprimed`), or the context with a definition substituted, a term rewritten, or a
constraint dropped.  What a plan supplies and the checker does not read off the context is a
datum of the reduction itself: the bindings of an instance and the target of a rewriting.  The
checker does not ask anything of those; `Reached` follows only reductions whose data have no
name with a prime (`Reduction.dataUnprimed`), and the search's moves have none where the context
has none (`Search.SearchNamesUnprimed`).  The model's sources and its source table add patterns
of their own: the scope takes of them that they keep a context's names without a prime
(`PrimeFreeSources`, `TableNamesUnprimed`).  The carrier has no table of variants and no group,
so the reductions that read one accept nothing.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem _root_.Tamalean.Core.Refutation.Checker.NamesUnprimed.observed {X : Ctx Sig}
    (h : NamesUnprimed X) {A : GActionPattern Sig}
    {s : TimeMetaId} (hm : Constraint.observed A s ∈ X) : A.unprimed = true :=
  h _ hm

/-! ## The definitions of a context -/

/-- **Every definition defines its metavariable as a pattern whose names have no prime.** -/
def DefsNamesUnprimed (defs : List (TermMetaId × Sig.GTermPattern)) : Prop :=
  ∀ d ∈ defs, d.2.unprimed = true

theorem alignArgwise_namesUnprimed (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.unprimed = true → r.unprimed = true →
      ∀ e ∈ alignArgwise argwise n l r, e.1.unprimed = true ∧ e.2.unprimed = true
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
                  exact alignArgwise_namesUnprimed argwise n p.1 p.2
                    (GTermPattern.args_unprimed hl _ (List.of_mem_zip hp).1)
                    (GTermPattern.args_unprimed hr _ (List.of_mem_zip hp).2) e he
                · cases he
            | metaVar _ | concrete _ => cases he
        | metaVar _ | concrete _ => cases he

theorem ctxEqPairs_namesUnprimed (T : GTheory Sig) {ctx : Ctx Sig} (h : NamesUnprimed ctx) :
    ∀ e ∈ ctxEqPairs T ctx, e.1.unprimed = true ∧ e.2.unprimed = true := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  have hco := h c hc
  split at he
  · rename_i a b
    simp only [Constraint.unprimed, NNFFormula.unprimed, FormulaAtom.toTrace,
      TraceFormula.unprimed, Bool.and_eq_true] at hco
    exact alignArgwise_namesUnprimed T.argwise _ a b hco.1 hco.2 e he
  · cases he

theorem DefsNamesUnprimed.defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesUnprimed defs) : SubstUnprimed (defsSubst defs) := by
  intro m
  unfold Checker.defsSubst
  split
  · rename_i d hd
    exact h d (List.mem_of_find?_eq_some hd)
  · rfl

theorem DefsNamesUnprimed.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesUnprimed defs) :
    ∀ (n : Nat) (p : Sig.GTermPattern), p.unprimed = true →
      (resolveN defs n p).unprimed = true
  | 0, p, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN]
      split
      · exact hp
      · exact h.resolveN n _ (GTermPattern.unprimed_subst h.defsSubst p hp)

/-- **A pattern whose resolution has no name with a prime has none**: resolving only replaces
metavariables. -/
theorem unprimed_of_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), (resolveN defs n p).unprimed = true →
      p.unprimed = true
  | 0, _, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN] at hp
      split at hp
      · exact hp
      · exact (GTermPattern.unprimed_of_subst p
          (unprimed_of_resolveN defs n _ hp)).1

theorem orientWith_namesUnprimed {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (hd : orientWith defs e = some d)
    (he : e.1.unprimed = true ∧ e.2.unprimed = true) :
    d.2.unprimed = true := by
  obtain ⟨l, r⟩ := e
  cases l <;> cases r <;>
    simp only [orientWith] at hd
  all_goals first
    | (split_ifs at hd <;> (cases hd; rfl))
    | (cases hd; exact he.2)
    | (cases hd; exact he.1)
    | cases hd

theorem addDef_namesUnprimed {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesUnprimed defs) {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e.1.unprimed = true ∧ e.2.unprimed = true) :
    DefsNamesUnprimed (addDef defs e) := by
  unfold addDef
  split
  · exact h
  · rename_i d hd
    split
    · exact h
    · exact List.forall_mem_cons.mpr ⟨orientWith_namesUnprimed hd he, h⟩

/-- **The definitions of a context whose names have no prime define patterns that have none.** -/
theorem ctxDefs_namesUnprimed (T : GTheory Sig) {ctx : Ctx Sig} (h : NamesUnprimed ctx) :
    DefsNamesUnprimed (ctxDefs T ctx) := by
  unfold ctxDefs
  have hp := ctxEqPairs_namesUnprimed T h
  generalize ctxEqPairs T ctx = ps at hp
  have : ∀ e ∈ ps.reverse, e.1.unprimed = true ∧ e.2.unprimed = true :=
    fun e he => hp e (List.mem_reverse.mp he)
  generalize ps.reverse = qs at this
  suffices ∀ (acc : List (TermMetaId × Sig.GTermPattern)), DefsNamesUnprimed acc →
      DefsNamesUnprimed (qs.foldl addDef acc) from this [] nofun
  induction qs with
  | nil => exact fun _ h => h
  | cons e es ih =>
      intro acc hacc
      exact ih (fun e' he' => this e' (List.mem_cons_of_mem _ he'))
        _ (addDef_namesUnprimed hacc (this e (List.mem_cons_self ..)))

/-- The resolution of a pattern whose names have no prime, in a context whose names have none,
has none. -/
theorem _root_.Tamalean.Core.Refutation.Checker.NamesUnprimed.resolveN (T : GTheory Sig)
    {ctx : Ctx Sig} (h : NamesUnprimed ctx)
    (n : Nat) {p : Sig.GTermPattern} (hp : p.unprimed = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).unprimed = true :=
  (ctxDefs_namesUnprimed T h).resolveN n p hp

/-! ## Unification -/

/-- **What a unification has found has no name with a prime**: the patterns it binds, and both sides
of each equation it kept. -/
def UnifiedNamesUnprimed (u : Unified Sig) : Prop :=
  u.1.Unprimed ∧ ∀ e ∈ u.2, e.1.unprimed = true ∧ e.2.unprimed = true

theorem UnifiedNamesUnprimed.nil : UnifiedNamesUnprimed (Sig := Sig) ([], []) :=
  ⟨nofun, nofun⟩

theorem UnifiedNamesUnprimed.keep {u : Unified Sig} (hu : UnifiedNamesUnprimed u)
    {l r : Sig.GTermPattern} (hl : l.unprimed = true) (hr : r.unprimed = true) :
    UnifiedNamesUnprimed (u.1, (l, r) :: u.2) :=
  ⟨hu.1, List.forall_mem_cons.mpr ⟨⟨hl, hr⟩, hu.2⟩⟩

mutual

/-- **Unifying two patterns whose names have no prime finds none**: it binds a parameter to a part
of the goal, and keeps an equation of a part of the rule's pattern with a part of the goal. -/
theorem unifyTerm_namesUnprimed (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted p q u = some u' →
      p.unprimed = true → q.unprimed = true → UnifiedNamesUnprimed u →
      UnifiedNamesUnprimed u'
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
      · exact unifyTermList_namesUnprimed T sorted xs ys u u' h (GTermPattern.args_unprimed hp)
          (GTermPattern.args_unprimed hq) hu
      · cases h; exact hu.keep hp hq

/-- `unifyTerm_namesUnprimed`, argument by argument. -/
theorem unifyTermList_namesUnprimed (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted xs ys u = some u' →
      (∀ x ∈ xs, x.unprimed = true) → (∀ y ∈ ys, y.unprimed = true) →
      UnifiedNamesUnprimed u → UnifiedNamesUnprimed u'
  | [], [], u, u', h, _, _, hu => by
      simp only [unifyTermList, Option.some.injEq] at h; exact h ▸ hu
  | x :: xs, y :: ys, u, u', h, hx, hy, hu => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact unifyTermList_namesUnprimed T sorted xs ys u₁ u' h₂
        (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (unifyTerm_namesUnprimed T sorted x y u u₁ h₁ (hx x (List.mem_cons_self ..))
          (hy y (List.mem_cons_self ..)) hu)
  | [], _ :: _, _, _, h, _, _, _ => by simp [unifyTermList] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [unifyTermList] at h

end

theorem unifyFact_namesUnprimed (T : GTheory Sig) (sorted : List TermMetaId)
    {F G : GFactPattern Sig} {u : Unified Sig} (h : unifyFact T sorted F G = some u)
    (hF : F.unprimed = true) (hG : G.unprimed = true) : UnifiedNamesUnprimed u := by
  cases F <;> cases G <;> simp only [unifyFact] at h <;>
    first
      | exact unifyTerm_namesUnprimed T sorted _ _ _ _ h hF hG .nil
      | (split at h
         · exact unifyTermList_namesUnprimed T sorted _ _ _ _ h
             (List.all_eq_true.mp hF) (List.all_eq_true.mp hG) .nil
         · cases h)
      | cases h

theorem unifyAction_namesUnprimed (T : GTheory Sig) (sorted : List TermMetaId)
    {A B : GActionPattern Sig} {u : Unified Sig} (h : unifyAction T sorted A B = some u)
    (hA : A.unprimed = true) (hB : B.unprimed = true) :
    UnifiedNamesUnprimed u := by
  cases A <;> cases B <;> simp only [unifyAction] at h <;>
    first
      | exact unifyTerm_namesUnprimed T sorted _ _ _ _ h hA hB .nil
      | (split at h
         · exact unifyTermList_namesUnprimed T sorted _ _ _ _ h
             (List.all_eq_true.mp hA) (List.all_eq_true.mp hB) .nil
         · cases h)
      | cases h

theorem Unified.equations_namesUnprimed {u : Unified Sig} (hu : UnifiedNamesUnprimed u)
    (off : Nat) :
    NamesUnprimed (u.equations off) := by
  refine namesUnprimed_filterMap fun e he c hc => ?_
  have he' := hu.2 e (List.mem_reverse.mp he)
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc
    simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true]
    exact ⟨GTermPattern.unprimed_subst (hu.1.toSubstOffset off) _ he'.1, he'.2⟩

/-! ## What the reductions that add a step add -/

theorem matchedRuleBody_namesUnprimed {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    (hlr : ruleUnprimed lr = true) (hσ : σ.Unprimed) (off : Nat) (p : TimeMetaId) :
    NamesUnprimed (matchedRuleBody lr σ off p) := by
  have hθ := hσ.toSubstOffset off
  have hr := ruleUnprimed_iff.mp hlr
  refine namesUnprimed_cons.mpr ⟨Node.unprimed_ofSubst hlr hθ,
    namesUnprimed_append.mpr
      ⟨namesUnprimed_map fun c hc => ?_, namesUnprimed_map fun A hA => ?_⟩⟩
  · exact GTermCondition.unprimed_subst hθ c (hr.2.2.2 c hc)
  · exact GActionPattern.unprimed_subst hθ A (hr.2.1 A hA)

theorem unifiedRuleBody_namesUnprimed {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hlr : ruleUnprimed lr = true) (hu : UnifiedNamesUnprimed u) (off : Nat)
    (p : TimeMetaId) : NamesUnprimed (unifiedRuleBody lr u off p) :=
  namesUnprimed_append.mpr ⟨matchedRuleBody_namesUnprimed hlr hu.1 off p,
    Unified.equations_namesUnprimed hu off⟩

theorem nodeBody_namesUnprimed {n : Node Sig} (hn : n.unprimed = true) (p : TimeMetaId) :
    NamesUnprimed (nodeBody n p) :=
  namesUnprimed_cons.mpr ⟨hn, namesUnprimed_append.mpr
    ⟨namesUnprimed_map fun _ hc => Node.side_unprimed hn hc,
      namesUnprimed_map fun _ hA => Node.action_unprimed hn hA⟩⟩

theorem exploitPremises_namesUnprimed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {n : Node Sig} (hn : n.unprimed = true) (s : TimeMetaId) (base : Nat) :
    NamesUnprimed (exploitPremises registry n s base) := by
  refine namesUnprimed_flatMap fun ⟨P, l⟩ hP => ?_
  have hPc := Node.premise_unprimed hn (List.fst_mem_of_mem_zipIdx hP)
  have hone : ∀ (R : GLawfulProtocolRule Sig) (t : Sig.GTermPattern),
      ruleUnprimed R = true → t.unprimed = true →
      (Node.mk R [t]).unprimed = true := fun R t hR ht =>
    Node.unprimed_iff.mpr ⟨hR, by simp [ht]⟩
  cases P with
  | KU t =>
      simp only [exploitAt]
      split
      · exact namesUnprimed_cons.mpr ⟨hPc, namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_nil⟩⟩
      · exact namesUnprimed_nil
  | In t =>
      simp only [exploitAt]
      split
      · refine namesUnprimed_append.mpr ⟨nodeBody_namesUnprimed (hone _ t isend_unprimed hPc)
          _, ?_⟩
        simp only [namesUnprimed_cons, namesUnprimed_nil, and_true]
        exact ⟨rfl, hPc, rfl⟩
      · exact namesUnprimed_nil
  | Fr t =>
      simp only [exploitAt]
      split
      · exact namesUnprimed_append.mpr ⟨nodeBody_namesUnprimed (hone _ t fr_unprimed hPc) _,
          by simp only [namesUnprimed_cons, namesUnprimed_nil, and_true]; rfl⟩
      · exact namesUnprimed_nil
  | _ => simp [exploitAt]

theorem withExploit_namesUnprimed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NamesUnprimed body) (base : Nat) :
    NamesUnprimed (withExploit registry body base) := by
  unfold withExploit
  split
  · rename_i s n rest
    exact namesUnprimed_append.mpr ⟨h, exploitPremises_namesUnprimed registry
      (namesUnprimed_cons.mp h).1 s base⟩
  · exact h

theorem stepRecord_namesUnprimed {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} (hlr : ruleUnprimed lr = true)
    (hσ : SubstUnprimed σ) (d : TimeMetaId) : NamesUnprimed (stepRecord lr σ d) := by
  have hn := Node.unprimed_ofSubst hlr hσ
  exact namesUnprimed_cons.mpr ⟨hn, namesUnprimed_map fun F hF =>
    Node.conclusion_unprimed hn hF⟩

theorem kuImplicitAdded_namesUnprimed (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.unprimed = true) →
      NamesUnprimed (kuImplicitAdded c j k as)
  | _, [], _ => namesUnprimed_nil
  | k, a :: as, h => by
      simp only [kuImplicitAdded, namesUnprimed_cons]
      exact ⟨h a (List.mem_cons_self ..), rfl,
        kuImplicitAdded_namesUnprimed c j (k + 1) as fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem coerceAtSlot_namesUnprimed (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) {t : Sig.GTermPattern} (ht : t.unprimed = true)
    (j : TimeMetaId) : NamesUnprimed (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split
  · exact namesUnprimed_cons.mpr ⟨Node.unprimed_ofSubst coerce_unprimed
      fun _ => ht, namesUnprimed_nil⟩
  · exact namesUnprimed_nil

/-! ## What the reductions read off the context -/

theorem actionArgEquations_namesUnprimed {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    (hA : A.unprimed = true) (hB : B.unprimed = true) :
    ∀ e ∈ eqs, e.1.unprimed = true ∧ e.2.unprimed = true := by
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

theorem namesUnprimed_eqTerms {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : ∀ e ∈ eqs, e.1.unprimed = true ∧ e.2.unprimed = true) :
    NamesUnprimed (eqs.map fun e => Constraint.eqTerm e.1 e.2) :=
  namesUnprimed_map fun e he => by
    simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true]
    exact h e he

/-! ## Instances of a formula -/

theorem unprimed_peelAllAux (φ : NNFFormula Sig) :
    ∀ (xs : List TermMetaId) (is : List TimeMetaId), φ.unprimed = true →
      (φ.peelAllAux xs is).2.2.unprimed = true := by
  induction φ with
  | allM s x b ih =>
      intro xs is h
      cases s with
      | msg => exact ih _ _ h
      | fresh | pub => exact h
  | allT i b ih => intro xs is h; exact ih _ _ h
  | _ => intro xs is h; exact h

theorem unprimed_of_mem_disjuncts :
    ∀ (φ : NNFFormula Sig), φ.unprimed = true → ∀ d ∈ φ.disjuncts,
      d.unprimed = true
  | .or a b, h, d, hd => by
      simp only [NNFFormula.unprimed, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact unprimed_of_mem_disjuncts a h.1 d hd
      · exact unprimed_of_mem_disjuncts b h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

theorem unprimed_canonTEqAll :
    ∀ (φ : NNFFormula Sig), (canonTEqAll φ).unprimed = φ.unprimed
  | .atom b a => by
      cases a <;> simp only [canonTEqAll, canonTEq]
      split <;> rfl
  | .and a b | .or a b => by
      simp only [canonTEqAll, NNFFormula.unprimed, unprimed_canonTEqAll a,
        unprimed_canonTEqAll b]
  | .allM s x b | .exM s x b | .allT x b | .exT x b => by
      simp only [canonTEqAll, NNFFormula.unprimed, unprimed_canonTEqAll b]
  | .tt | .ff => rfl

theorem unprimed_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.unprimed = true) →
      (orList ds).unprimed = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, NNFFormula.unprimed, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        unprimed_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

/-- **An instance of a formula whose names have no prime, at bindings that have none, has
none**: the residual is a disjunction of instances of the formula's disjuncts. -/
theorem instantiateE_unprimed {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ) (hφ : φ.unprimed = true)
    (hσ : σb.Unprimed) : ψ.unprimed = true := by
  have hθ : SubstUnprimed (instSubst φ.peelAll.1 σb) := fun y => by
    unfold instSubst
    split
    · exact hσ.toSubst y
    · rfl
  unfold instantiateE at h
  dsimp only at h
  split at h
  · cases h
    refine unprimed_orList _ fun d hd => ?_
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    simp only [Function.comp, unprimed_canonTEqAll]
    exact NNFFormula.unprimed_subst d₀ _ hθ (unprimed_of_mem_disjuncts _
      (unprimed_peelAllAux φ [] [] hφ) d₀ (List.mem_filter.mp hd₀).1)
  · cases h

/-! ## Each reduction keeps a context's names without a prime -/

/-- **Every case puts constraints whose names have no prime in front of the context.** -/
def AddsNamesUnprimed (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NamesUnprimed X

/-- **No case of a reduction has a name with a prime.** -/
def CasesNamesUnprimed (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, NamesUnprimed c.2

theorem AddsNamesUnprimed.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNamesUnprimed ctx cases) (hctx : NamesUnprimed ctx) : CasesNamesUnprimed cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact namesUnprimed_append.mpr ⟨hnd, hctx⟩

theorem AddsNamesUnprimed.case {ctx X : Ctx Sig} {next : Supply} (h : NamesUnprimed X) :
    AddsNamesUnprimed ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNamesUnprimed.nil {ctx : Ctx Sig} : AddsNamesUnprimed ctx [] := nofun

theorem AddsNamesUnprimed.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNamesUnprimed ctx A) (hB : AddsNamesUnprimed ctx B) :
    AddsNamesUnprimed ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- No name of a rule of the registry has a prime, under the scope's checks. -/
local notation "RegistryUnprimed" =>
  RulesUnprimed registry

theorem actionOriginBranches_namesUnprimed [RegistryEvidence registry]
    (hreg : RegistryUnprimed) {A : GActionPattern Sig} (hA : A.unprimed = true)
    (slot : TimeMetaId) :
    AddsNamesUnprimed ctx (actionOriginBranches registry next ctx A slot) := by
  intro c hc
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, hap, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ hlr
    exact ⟨_, rfl, withExploit_namesUnprimed registry (unifiedRuleBody_namesUnprimed hco
      (unifyAction_namesUnprimed _ _ hu ((ruleUnprimed_iff.mp hco).2.1 ap hap) hA) _ _) _⟩

theorem nodeActionBranches_namesUnprimed {n : Node Sig} (hn : n.unprimed = true)
    {A : GActionPattern Sig} (hA : A.unprimed = true) :
    AddsNamesUnprimed ctx (nodeActionBranches registry next ctx n A) := by
  intro c hc
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine ⟨_, rfl, namesUnprimed_eqTerms fun e he => ?_⟩
    exact actionArgEquations_namesUnprimed heqs (Node.action_unprimed hn ha) hA e
      (List.mem_of_mem_filter he)

theorem freshUnique_namesUnprimed [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  exact AddsNamesUnprimed.case (namesUnprimed_map fun _ _ => Constraint.unprimed_eqIdx _ _)

theorem copyWith_namesUnprimed {a b : TermMetaId} {c d : Constraint Sig}
    (hc : c.unprimed = true) (h : copyWith a b c = some d) : d.unprimed = true := by
  have hθ : SubstUnprimed (metaSubst1 (Sig := Sig) a b) := fun m => by
    unfold metaSubst1; split <;> rfl
  unfold copyWith at h
  split at h
  · split at h
    · cases h; exact GTermPattern.unprimed_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.unprimed_subst hθ _ hc
    · cases h
  · cases h

theorem copyAssigned_namesUnprimed {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (hc : c.unprimed = true) (h : copyAssigned A c = some d) : d.unprimed = true := by
  have hθ : SubstUnprimed (assignSubst (Sig := Sig) A) := fun m => by
    unfold assignSubst; rfl
  unfold copyAssigned at h
  split at h
  · split at h
    · cases h; exact GTermPattern.unprimed_subst hθ _ hc
    · cases h
  · split at h
    · cases h; exact GFactPattern.unprimed_subst hθ _ hc
    · cases h
  · cases h

theorem splitEq_namesUnprimed (hctx : NamesUnprimed ctx) {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNamesUnprimed ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    refine AddsNamesUnprimed.append (AddsNamesUnprimed.case ?_) (AddsNamesUnprimed.case ?_)
    · exact namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_filterMap fun c hc d hd =>
        copyWith_namesUnprimed (hctx.expand c hc) hd⟩
    · exact namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_nil⟩

theorem consumerCollide_namesUnprimed [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNamesUnprimed.case (by simp)

theorem splitAtoms_namesUnprimed (hctx : NamesUnprimed ctx) {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [namesUnprimed_append]
    refine ⟨⟨namesUnprimed_map fun _ _ => rfl, namesUnprimed_filterMap fun c hc d hd =>
      copyAssigned_namesUnprimed (hctx.expand c hc) hd⟩,
      namesUnprimed_flatMap fun _ _ => namesUnprimed_map fun _ _ => rfl⟩
  · cases h

theorem instantiate_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hσ : σ.all (fun b => b.2.unprimed) = true)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφc : φ.unprimed = true := hctx _ (List.contains_iff_mem.mp hφ)
    dsimp only at h
    split at h
    · cases h; exact AddsNamesUnprimed.nil
    · rename_i ψ _ hψ
      cases h
      exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr
        ⟨instantiateE_unprimed hψ hφc fun b hb => List.all_eq_true.mp hσ b hb,
          namesUnprimed_nil⟩)
    · cases h
  · cases h

theorem openExistsMsg_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNamesUnprimed ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφc : φ.unprimed = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i srt x body
      dsimp only at h
      split at h
      · cases h
        have hθ : SubstUnprimed (openMsgSubst (Sig := Sig) x ⟨next.term⟩) := fun m => by
          unfold openMsgSubst; split <;> rfl
        refine AddsNamesUnprimed.case (namesUnprimed_cons.mpr
          ⟨NNFFormula.unprimed_subst body id hθ hφc, ?_⟩)
        unfold sortConditions
        split <;> simp only [namesUnprimed_cons, namesUnprimed_nil, and_true] <;> rfl
      · cases h
    · cases h
  · cases h

theorem kuLog_namesUnprimed [RegistryEvidence registry] (hctx : NamesUnprimed ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNamesUnprimed ctx cases := by
  unfold checkKuLogReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.unprimed = true := hctx.expand _ hc.2
    exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨ht,
      namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_nil⟩⟩)
  · cases h

theorem kuFact_namesUnprimed [RegistryEvidence registry] (hctx : NamesUnprimed ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.unprimed = true := hctx.expand _ hc.2
    exact AddsNamesUnprimed.case (by
      simp only [namesUnprimed_cons, namesUnprimed_nil, and_true]
      exact ⟨ht, rfl, rfl⟩)
  · cases h

theorem inLog_namesUnprimed [RegistryEvidence registry] (hctx : NamesUnprimed ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsNamesUnprimed ctx cases := by
  unfold checkInLogReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have ht : t.unprimed = true := hctx.expand _ hc.2
    exact AddsNamesUnprimed.case (by
      simp only [namesUnprimed_cons, namesUnprimed_nil, and_true]
      exact ⟨ht, ht, rfl⟩)
  · cases h

theorem openExistsAction_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNamesUnprimed ctx cases := by
  unfold checkOpenExistsAction at h
  split at h
  · rename_i hφ
    have hφc : φ.unprimed = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · split at h
      · cases h
        exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨hφc, namesUnprimed_nil⟩)
      · cases h
    · cases h
  · cases h

theorem decomposeFormula_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNamesUnprimed ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.unprimed = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i l r
      cases h
      simp only [NNFFormula.unprimed, Bool.and_eq_true] at hφc
      exact AddsNamesUnprimed.case (X := [.formula l, .formula r]) (by
        simp only [namesUnprimed_cons, namesUnprimed_nil, and_true]; exact hφc)
    · rename_i l r
      cases h
      simp only [NNFFormula.unprimed, Bool.and_eq_true] at hφc
      exact AddsNamesUnprimed.append
        (AddsNamesUnprimed.case (X := [.formula l])
          (namesUnprimed_cons.mpr ⟨hφc.1, namesUnprimed_nil⟩))
        (AddsNamesUnprimed.case (X := [.formula r])
          (namesUnprimed_cons.mpr ⟨hφc.2, namesUnprimed_nil⟩))
    · cases h
  · cases h

end Checkers

/-! ## Source cases -/

theorem materializeFrom_namesUnprimed (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.unprimed = true) →
      NamesUnprimed (FactSourceCase.materializeFrom q k Fs)
  | _, [], _ => namesUnprimed_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeFrom, namesUnprimed_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeFrom_namesUnprimed q (k + 1) Fs fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

theorem materializeConcluded_namesUnprimed (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.unprimed = true) →
      NamesUnprimed (FactSourceCase.materializeConcluded q k Fs)
  | _, [], _ => namesUnprimed_nil
  | k, F :: Fs, h => by
      simp only [FactSourceCase.materializeConcluded, namesUnprimed_cons]
      exact ⟨h F (List.mem_cons_self ..), rfl,
        materializeConcluded_namesUnprimed q (k + 1) Fs
          fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

/-- **The constraints of a case whose names have no prime have none.** -/
theorem FactSourceCase.Unprimed.added {c : FactSourceCase Sig} (h : c.Unprimed)
    (q : TimeMetaId) (k : Nat) : NamesUnprimed (c.added q k) := by
  obtain ⟨he, hi, hc, hb⟩ := h
  simp only [FactSourceCase.added, namesUnprimed_append]
  refine ⟨⟨⟨namesUnprimed_eqTerms he, materializeFrom_namesUnprimed q k _ hi⟩,
    materializeConcluded_namesUnprimed q _ _ hc⟩, ?_⟩
  revert hb
  generalize c.built = b
  intro hb
  cases b with
  | none => exact namesUnprimed_nil
  | some n =>
      exact namesUnprimed_append.mpr ⟨nodeBody_namesUnprimed (hb n rfl) _,
        namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_nil⟩⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- No name of a rule of the registry has a prime, under the scope's checks. -/
local notation "RegistryUnprimed" =>
  RulesUnprimed registry

theorem producerBranches_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    {F : GFactPattern Sig} (hF : F.unprimed = true) (slot : TimeMetaId) :
    AddsNamesUnprimed ctx (producerBranches registry refs next ctx F slot) := by
  intro c hc
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ ((registry.resolveSources_keepsUnprimed hsrc.keeps F).1 lr hlr)
    exact ⟨_, rfl, namesUnprimed_cons.mpr ⟨rfl, withExploit_namesUnprimed registry
      (unifiedRuleBody_namesUnprimed hco (unifyFact_namesUnprimed _ _ hu
        ((ruleUnprimed_iff.mp hco).2.2.1 fp hfp) hF) _ _) _⟩⟩

theorem producerCases_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    (hctx : NamesUnprimed ctx) {F : GFactPattern Sig} (hF : F.unprimed = true)
    (slot : TimeMetaId) : AddsNamesUnprimed ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      have hk := (registry.resolveSources_keepsUnprimed hsrc.keeps F).2 refined hrefined
      exact ⟨_, rfl, FactSourceCase.Unprimed.added (hk hreg hF next ctx.sourceView
        cs hctx.sourceView hcs sc hsc) _ _⟩
    · exact producerBranches_namesUnprimed registry hreg refs hsrc hF slot
  · exact producerBranches_namesUnprimed registry hreg refs hsrc hF slot

theorem producer_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    (hctx : NamesUnprimed ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · rename_i slot hslot
    cases h
    exact producerCases_namesUnprimed registry hreg refs hsrc hctx
      (hctx.expand _ (factInState_of_consumedSlot? hslot)) _
  · cases h

theorem producerAt_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    (hctx : NamesUnprimed ctx) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · rename_i hm
    cases h
    exact producerCases_namesUnprimed registry hreg refs hsrc hctx
      (hctx.expand _ (List.contains_iff_mem.mp hm)) _
  · cases h

end Checkers

theorem conjSignedAtoms_namesUnprimed :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → φ.unprimed = true →
        ∀ sa ∈ atoms, sa.2.toTrace.unprimed = true
  | .atom b a, atoms, h, hφ, sa, hsa => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hsa
      subst hsa; exact hφ
  | .and l r, atoms, h, hφ, sa, hsa => by
      simp only [NNFFormula.unprimed, Bool.and_eq_true] at hφ
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        cases h
        rcases List.mem_append.mp hsa with hsa | hsa
        · exact conjSignedAtoms_namesUnprimed hl hφ.1 sa hsa
        · exact conjSignedAtoms_namesUnprimed hr hφ.2 sa hsa
      · cases h
  | .tt, _, h, _, _, _ | .ff, _, h, _, _, _ | .or _ _, _, h, _, _, _ | .allM _ _ _, _, h, _, _, _
  | .exM _ _ _, _, h, _, _, _ | .allT _ _, _, h, _, _, _ | .exT _ _, _, h, _, _, _ => by
      simp [conjSignedAtoms] at h

theorem FormulaAtom.renameSlot_unprimed (src dst : TimeMetaId) (a : FormulaAtom Sig) :
    (a.renameSlot src dst).toTrace.unprimed = a.toTrace.unprimed := by
  cases a <;> rfl

theorem unifyPartsN_namesUnprimed (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.unprimed = true → r.unprimed = true →
      ∀ e ∈ unifyPartsN argwise n l r, e.1.unprimed = true ∧ e.2.unprimed = true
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
            exact unifyPartsN_namesUnprimed argwise n p.1 p.2
              (GTermPattern.args_unprimed hl _ (List.of_mem_zip hp).1)
              (GTermPattern.args_unprimed hr _ (List.of_mem_zip hp).2) e he
          · simp only [List.mem_singleton] at he
            subst he; exact ⟨hl, hr⟩
        · simp only [List.mem_singleton] at he
          subst he; exact ⟨hl, hr⟩

theorem unifyParts_namesUnprimed (T : GTheory Sig) {l r : Sig.GTermPattern}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : unifyParts T l r = some eqs)
    (hl : l.unprimed = true) (hr : r.unprimed = true) :
    ∀ e ∈ eqs, e.1.unprimed = true ∧ e.2.unprimed = true := by
  unfold unifyParts at h
  split at h
  · cases h
  · cases h
    exact unifyPartsN_namesUnprimed T.argwise _ l r hl hr

/-- A pattern the context logs `KU` of at `#j`, after its definitions, has no name with a prime. -/
theorem logsKUAfter_namesUnprimed (T : GTheory Sig) {X : Ctx Sig} (hX : NamesUnprimed X)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) j = true) :
    t.unprimed = true := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  have hco := hX c hc
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    exact unprimed_of_resolveN _ _ t (hct.2 ▸ hX.resolveN T _ hco)
  · cases hct

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- No name of a rule of the registry has a prime, under the scope's checks. -/
local notation "RegistryUnprimed" =>
  RulesUnprimed registry

theorem rewriteObserved_namesUnprimed (hctx : NamesUnprimed ctx) {A : GActionPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hA := hctx.expand.observed (observed_slot_mem hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.unprimed = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr
        ⟨GActionPattern.unprimed_replaceP (fun _ => hd) A hA, namesUnprimed_nil⟩)
    · cases h

theorem rewriteFact_namesUnprimed (hctx : NamesUnprimed ctx) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkRewriteFactReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    have hF : F.unprimed = true := hctx.expand _ (factInState_of_consumedSlot? hslot)
    split at h
    · rename_i heq
      cases h
      have hd : dst.unprimed = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
          exact this.1
      exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr
        ⟨GFactPattern.unprimed_replaceP (fun _ => hd) F hF, namesUnprimed_nil⟩)
    · cases h

theorem decomposeResolved_namesUnprimed (hctx : NamesUnprimed ctx) {l r : Sig.GTermPattern}
    (h : decomposeResolved registry next ctx l r = some cases) : AddsNamesUnprimed ctx cases := by
  unfold decomposeResolved at h
  split at h
  · rename_i heq
    have hlr : l.unprimed = true ∧ r.unprimed = true := by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
      rcases heq with heq | heq
      · have := hctx _ heq
        simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
        exact this
      · have := hctx _ heq
        simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
        exact ⟨this.2, this.1⟩
    have hl := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.1
    have hr := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hlr.2
    dsimp only at h
    split at h
    · rename_i f as g bs hf hg
      rw [hf] at hl; rw [hg] at hr
      split at h
      · cases h
        exact AddsNamesUnprimed.case (namesUnprimed_eqTerms fun e he =>
          ⟨GTermPattern.args_unprimed hl _ (List.of_mem_zip he).1,
            GTermPattern.args_unprimed hr _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
      exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨by
        simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true]; exact ⟨rfl, hr⟩,
        namesUnprimed_nil⟩)
    · cases h
      exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨by
        simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true]; exact ⟨hl, rfl⟩,
        namesUnprimed_nil⟩)
    · cases h
  · cases h

theorem decomposeTermEq_namesUnprimed (hctx : NamesUnprimed ctx) {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have hfg : (GTermPattern.func f as).unprimed = true ∧
          (GTermPattern.func g bs).unprimed = true := by
        rcases hc.2 with heq | heq
        · have := hctx _ heq
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
          exact this
        · have := hctx _ heq
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
          exact ⟨this.2, this.1⟩
      split at h
      · cases h
        exact AddsNamesUnprimed.case (namesUnprimed_eqTerms fun e he =>
          ⟨GTermPattern.args_unprimed hfg.1 _ (List.of_mem_zip he).1,
            GTermPattern.args_unprimed hfg.2 _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · exact decomposeResolved_namesUnprimed registry hctx h

theorem openExistsFormula_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNamesUnprimed ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.unprimed = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i bound body
      split at h
      · rename_i atoms hatoms
        cases h
        refine AddsNamesUnprimed.case (namesUnprimed_map fun sa hsa => ?_)
        show (sa.2.renameSlot bound _).toTrace.unprimed = true
        rw [FormulaAtom.renameSlot_unprimed]
        exact conjSignedAtoms_namesUnprimed hatoms hφc sa hsa
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · cases h
          exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr
            ⟨NNFFormula.unprimed_subst body _ SubstUnprimed.metaVar hφc,
              namesUnprimed_nil⟩)
        · cases h
    · cases h
  · cases h

theorem chainUnique_namesUnprimed [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNamesUnprimed.case (by simp)

theorem nodeEq_namesUnprimed (hctx : NamesUnprimed ctx) {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNamesUnprimed ctx cases := by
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
      · refine AddsNamesUnprimed.case (namesUnprimed_eqTerms fun e he => ?_)
        obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
        obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ :=
          mem_nodePairs_nodes (by rw [hps]; exact hp)
        unfold Node.paramEquations at he
        obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp he
        split at hx
        · cases hx
        · cases hx
          exact ⟨Node.σ_unprimed (hctx _ h₁) x, Node.σ_unprimed (hctx _ h₂) x⟩
      · exact AddsNamesUnprimed.nil
  · cases h

theorem solvePremiseBranches_namesUnprimed [RegistryEvidence registry]
    (hreg : RegistryUnprimed) {P : GFactPattern Sig} (hP : P.unprimed = true)
    (t : TimeMetaId) (l : Nat) :
    AddsNamesUnprimed ctx (solvePremiseBranches registry next ctx P t l) := by
  intro c hc
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hco := hreg _ hlr
    exact ⟨_, rfl, namesUnprimed_cons.mpr ⟨rfl, withExploit_namesUnprimed registry
      (unifiedRuleBody_namesUnprimed hco (unifyFact_namesUnprimed _ _ hu
        ((ruleUnprimed_iff.mp hco).2.2.1 fp (List.fst_mem_of_mem_zipIdx hfp)) hP) _ _) _⟩⟩

theorem kdPremiseBranch_namesUnprimed (t : TimeMetaId) (l : Nat) :
    AddsNamesUnprimed ctx [kdPremiseBranch next ctx t l] :=
  AddsNamesUnprimed.case (namesUnprimed_append.mpr ⟨stepRecord_namesUnprimed irecv_unprimed
    (fun _ => rfl) _, namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_nil⟩⟩)

theorem solvePremise_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (hctx : NamesUnprimed ctx) {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    have hnc : n.unprimed = true := hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))
    split at h
    · rename_i P hP
      have hPc := Node.premise?_unprimed hnc hP
      split at h
      · cases h; exact kdPremiseBranch_namesUnprimed t l
      · cases h; exact solvePremiseBranches_namesUnprimed registry hreg hPc t l
    · cases h
  · cases h

theorem edgeUnique_namesUnprimed {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNamesUnprimed.nil | exact AddsNamesUnprimed.case (by simp)

theorem solveAction_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (hctx : NamesUnprimed ctx) {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hm
    have hA := hctx.expand.observed (List.contains_iff_mem.mp hm)
    split at h
    · rename_i n hn
      cases h
      exact nodeActionBranches_namesUnprimed registry
        (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hA
    · cases h
      exact actionOriginBranches_namesUnprimed registry hreg hA _
  · cases h

theorem splitNotBefore_namesUnprimed {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNamesUnprimed ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNamesUnprimed.append (AddsNamesUnprimed.case (by simp))
      (AddsNamesUnprimed.case (by simp))
  · cases h

theorem chainStep_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (hctx : NamesUnprimed ctx) {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkChainStepAtReduction at h
  split at h
  · split at h
    · rename_i a u ha hu
      have hac : a.unprimed = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp ha
        exact Node.conclusion?_unprimed (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have huc : u.unprimed = true := by
        obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp hu
        exact Node.premise?_unprimed (hctx _ (mem_nodesAt (List.mem_of_mem_head? hn))) hk
      have hres := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hac
      have hresu := hctx.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) huc
      cases h
      unfold chainStepAtBranches
      refine AddsNamesUnprimed.append ?_ ?_
      · split
        · rename_i eqs heqs
          exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_eqTerms
            (unifyParts_namesUnprimed _ heqs hres hresu)⟩)
        · exact AddsNamesUnprimed.nil
      · intro c' hc'
        obtain ⟨lr, hlr, hc'⟩ := List.mem_flatMap.mp hc'
        have hco := hreg _ hlr
        split at hc'
        · obtain ⟨⟨P, kd⟩, hP, hc'⟩ := List.mem_filterMap.mp hc'
          dsimp only at hc'
          split at hc'
          · rename_i carrier
            have hcar : carrier.unprimed = true :=
              (ruleUnprimed_iff.mp hco).1 _ (List.fst_mem_of_mem_zipIdx hP)
            split at hc'
            · cases hc'
            · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc'
              have hf := unifyTerm_namesUnprimed _ _ _ _ _ _ hfound hcar hres .nil
              exact ⟨_, rfl, namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_append.mpr
                ⟨namesUnprimed_append.mpr ⟨withExploit_namesUnprimed registry
                  (stepRecord_namesUnprimed hco (hf.1.toSubstOffset _) _) _,
                  Unified.equations_namesUnprimed hf _⟩,
                  namesUnprimed_cons.mpr ⟨rfl, namesUnprimed_nil⟩⟩⟩⟩
          · cases hc'
        · cases hc'
    · cases h
  · cases h

theorem irreducibleEq_namesUnprimed (hctx : NamesUnprimed ctx) {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkIrreducibleEqReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    have hp : p.unprimed = true := hctx _ hc.1.2
    have hq : q.unprimed = true := hctx _ hc.2
    split at h
    · rename_i f as g bs
      dsimp only at h
      split at h
      · cases h
        exact AddsNamesUnprimed.case (namesUnprimed_eqTerms fun e he =>
          ⟨GTermPattern.args_unprimed hp _ (List.of_mem_zip he).1,
            GTermPattern.args_unprimed hq _ (List.of_mem_zip he).2⟩)
      · cases h
    · cases h
  · cases h

theorem kuImplicit_namesUnprimed (hctx : NamesUnprimed ctx) {transparent : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkKuImplicitReduction at h
  split at h
  · rename_i f as
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func f as).unprimed = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_namesUnprimed registry.theory hctx.expand hm
      cases h
      exact AddsNamesUnprimed.case
        (kuImplicitAdded_namesUnprimed _ _ _ _ (GTermPattern.args_unprimed ht))
    · cases h
  · cases h

theorem kuUnique_namesUnprimed {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNamesUnprimed.case (by simp)
  · cases h

theorem kdUnique_namesUnprimed {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNamesUnprimed.case (by simp)
  · cases h

theorem kdBeforeKuAfter_namesUnprimed (hctx : NamesUnprimed ctx) {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : kdBeforeKuAfter registry heads next ctx t i j = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold kdBeforeKuAfter at h
  dsimp only at h
  split at h
  · rename_i hlog
    have ht := logsKUAfter_namesUnprimed registry.theory hctx.expand hlog
    split at h
    · cases h
      exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨rfl,
        coerceAtSlot_namesUnprimed registry heads ht j⟩)
    · split at h
      · cases h
        exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨ht,
          coerceAtSlot_namesUnprimed registry heads ht j⟩)
      · cases h
  · cases h

theorem kdBeforeKu_namesUnprimed (hctx : NamesUnprimed ctx) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hm
      have ht : t.unprimed = true := hctx.expand _ (List.contains_iff_mem.mp hm)
      split at h
      · cases h
        exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨rfl,
          coerceAtSlot_namesUnprimed registry heads ht j⟩)
      · split at h
        · cases h
          exact AddsNamesUnprimed.case (namesUnprimed_cons.mpr ⟨ht,
            coerceAtSlot_namesUnprimed registry heads ht j⟩)
        · exact kdBeforeKuAfter_namesUnprimed registry hctx h
    · exact kdBeforeKuAfter_namesUnprimed registry hctx h
  · cases h

theorem substitute_namesUnprimed (hctx : NamesUnprimed ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesNamesUnprimed cases := by
  have hsub : ∀ t', t'.unprimed = true →
      NamesUnprimed (ctx.map (Constraint.substitute registry.theory x t')) := fun t' ht' =>
    namesUnprimed_map fun c hc => Constraint.unprimed_substitute _ ht' c (hctx c hc)
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i heq
      cases h
      have ht : t.unprimed = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem] at heq
        rcases heq with heq | heq
        · have := hctx _ heq
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
          exact this.2
        · have := hctx _ heq
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true] at this
          exact this.1
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hsub t ht
    · split at h
      · rename_i heq
        cases h
        have ht : t.unprimed = true := by
          obtain ⟨e, he, hee⟩ := List.any_eq_true.mp heq
          have := ctxEqPairs_namesUnprimed registry.theory hctx e he
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hee
          rcases hee with rfl | rfl
          · exact this.2
          · exact this.1
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact namesUnprimed_append.mpr ⟨namesUnprimed_cons.mpr ⟨by
          simp only [Constraint.unprimed_eqTerm, Bool.and_eq_true]; exact ⟨rfl, ht⟩,
          namesUnprimed_nil⟩, hsub t ht⟩
      · cases h

theorem normalize_namesUnprimed (hctx : NamesUnprimed ctx) {p q : Sig.GTermPattern}
    (hpq : (!p.unprimed || q.unprimed) = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesNamesUnprimed cases := by
  have hpq' : p.unprimed = true → q.unprimed = true := fun hp => by
    simpa [hp] using hpq
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact namesUnprimed_map fun d hd => Constraint.unprimed_replaceP hpq' d (hctx d hd)
  · cases h

/-- **No name of a leaf of a source table has a prime.**  An entry's case is one of them,
renamed into the using context.  The empty table has none. -/
def TableNamesUnprimed (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, NamesUnprimed leaf

theorem tableSolveActionCases?_namesUnprimed [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableNamesUnprimed table) (hctx : NamesUnprimed ctx)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsNamesUnprimed ctx cases := by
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
      have hA : A.unprimed = true := by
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
      have hθ : SubstUnprimed u.termOf := by
        unfold SourceEntry.useAt? at hu
        split at hu
        · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hu
          exact matchActionPat_unprimed hσ hA
        · cases hu
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      refine ⟨_, rfl, (namesUnprimed_map fun d hd => ?_).filter _⟩
      unfold SourceEntry.renameAt
      refine Constraint.unprimed_rename (fun m => ?_) _ d (ht e he leaf hleaf d hd)
      unfold useSubst
      split
      · exact hθ m
      · rfl
    · cases hcs
  · cases h

theorem unionPatternParts_namesUnprimed (u : Sig.FunSym) :
    ∀ (p : Sig.GTermPattern), p.unprimed = true →
      ∀ q ∈ unionPatternParts u p, q.unprimed = true
  | .func f [a, b], hp, q, hq => by
      have ha := GTermPattern.args_unprimed hp a (by simp)
      have hb := GTermPattern.args_unprimed hp b (by simp)
      simp only [unionPatternParts] at hq
      split at hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact unionPatternParts_namesUnprimed u a ha q hq
        · exact unionPatternParts_namesUnprimed u b hb q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hp
  | .metaVar _, hp, q, hq | .concrete _, hp, q, hq | .func _ [], hp, q, hq
  | .func _ [_], hp, q, hq | .func _ (_ :: _ :: _ :: _), hp, q, hq => by
      simp only [unionPatternParts, List.mem_singleton] at hq; subst hq; exact hp

theorem kuUnion_namesUnprimed (hctx : NamesUnprimed ctx) {unions : List Sig.FunSym}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNamesUnprimed ctx cases := by
  unfold checkKuUnionReduction at h
  split at h
  · rename_i u a b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hc
      have ht : (GTermPattern.func u [a, b]).unprimed = true := by
        rcases hc.2 with hm | hm
        · exact hctx.expand _ hm
        · exact logsKUAfter_namesUnprimed registry.theory hctx.expand hm
      cases h
      exact AddsNamesUnprimed.case (kuImplicitAdded_namesUnprimed _ _ _ _ fun q hq =>
        unionPatternParts_namesUnprimed u _ ht q (List.mem_of_mem_filter hq))
    · cases h
  · cases h

end Checkers


/-! ## Every reduction keeps a context's names without a prime -/

/-- **No case of a reduction whose data have no name with a prime has one**, from a context that
has none, on a registry whose rules have none and whose carrier has no table of variants and no
group, with sources that keep a context's names without a prime. -/
theorem checkReductionFrom_namesUnprimed (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesUnprimed registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NamesUnprimed ctx) (hr : r.dataUnprimed = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesNamesUnprimed cases := by
  cases r with
  | producer F => exact (producer_namesUnprimed registry hreg refs hsrc hctx h).cases hctx
  | producerAt F slot => exact (producerAt_namesUnprimed registry hreg refs hsrc hctx h).cases hctx
  | substitute x t => exact substitute_namesUnprimed registry hctx h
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
  | normalize p q => exact normalize_namesUnprimed registry hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_namesUnprimed registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_namesUnprimed hctx h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_namesUnprimed hctx h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_namesUnprimed hctx h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_namesUnprimed hctx h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_namesUnprimed registry hctx h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_namesUnprimed hctx h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_namesUnprimed registry h).cases hctx
  | splitEq a b => exact (splitEq_namesUnprimed hctx h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_namesUnprimed registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_namesUnprimed registry hctx h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_namesUnprimed registry hctx hr h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_namesUnprimed hctx h).cases hctx
  | kuLog t s => exact (kuLog_namesUnprimed registry hctx h).cases hctx
  | kuFact t j => exact (kuFact_namesUnprimed registry hctx h).cases hctx
  | inLog t s => exact (inLog_namesUnprimed registry hctx h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_namesUnprimed h).cases hctx
  | nodeEq s t => exact (nodeEq_namesUnprimed hctx h).cases hctx
  | solvePremise t l => exact (solvePremise_namesUnprimed registry hreg hctx h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_namesUnprimed h).cases hctx
  | solveAction s A => exact (solveAction_namesUnprimed registry hreg hctx h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_namesUnprimed registry hctx h).cases hctx
  | chainStep s k t l => exact (chainStep_namesUnprimed registry hreg hctx h).cases hctx

/-- **No case of a reduction over the traces the criteria keep, whose data have no name with a
prime, has one**, from a context that has none, with the scope's conditions of
`checkReductionFrom_namesUnprimed`, and a source table whose leaves have none. -/
theorem checkReductionFromR_namesUnprimed (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesUnprimed registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    (D : CriteriaData Sig) (ht : TableNamesUnprimed D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NamesUnprimed ctx) (hr : r.dataUnprimed = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesNamesUnprimed cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_namesUnprimed registry hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_namesUnprimed registry hctx hi).cases hctx
  | kuUnique t i j => exact (kuUnique_namesUnprimed registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_namesUnprimed registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_namesUnprimed registry hctx h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_namesUnprimed registry hreg hctx h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_namesUnprimed registry ht hctx hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_namesUnprimed registry hreg hv hg refs hsrc hctx hr h

/-! ## The scope's checks -/

/-- **A formula's names have no prime exactly where its term patterns' have none**
(`SolvedForm.formulaArgs`), the patterns the scope's check reads (`Ctx.unprimedNamesB`). -/
theorem NNFFormula.unprimed_eq_formulaArgs :
    ∀ φ : NNFFormula Sig, φ.unprimed = (SolvedForm.formulaArgs φ).all GTermPattern.unprimed
  | .tt | .ff => rfl
  | .atom _ (.action A _) => by
      cases A <;> simp [NNFFormula.unprimed, FormulaAtom.toTrace, TraceFormula.unprimed,
        SolvedForm.formulaArgs, SolvedForm.actionArgs]
  | .atom _ (.mEq a b) => by
      simp [NNFFormula.unprimed, FormulaAtom.toTrace, TraceFormula.unprimed,
        SolvedForm.formulaArgs]
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) => rfl
  | .and a b | .or a b => by
      simp only [NNFFormula.unprimed, SolvedForm.formulaArgs, List.all_append,
        NNFFormula.unprimed_eq_formulaArgs a, NNFFormula.unprimed_eq_formulaArgs b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.unprimed, SolvedForm.formulaArgs, NNFFormula.unprimed_eq_formulaArgs b]

theorem factArgs_unprimed {F : GFactPattern Sig} :
    (SolvedForm.factArgs F).all GTermPattern.unprimed = F.unprimed := by
  cases F <;> simp [SolvedForm.factArgs]

theorem actionArgs_unprimed {A : GActionPattern Sig} :
    (SolvedForm.actionArgs A).all GTermPattern.unprimed = A.unprimed := by
  cases A <;> simp [SolvedForm.actionArgs]

/-- **The patterns of a constraint the scope's check reads have no name with a prime** where the
constraint has none (`SolvedForm.constraintArgs`): a node's are the patterns of its parameters. -/
theorem constraintArgs_unprimed {c : Constraint Sig} (h : c.unprimed = true) :
    ∀ p ∈ SolvedForm.constraintArgs c, p.unprimed = true := by
  intro p hp
  cases c with
  | formula φ =>
      have h' : (SolvedForm.formulaArgs φ).all GTermPattern.unprimed = true := by
        rw [← NNFFormula.unprimed_eq_formulaArgs]; exact h
      exact List.all_eq_true.mp h' p hp
  | frPremise n _ =>
      simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp
      subst hp; exact h
  | factInState F _ | premiseAt F _ | conclusionAt F _ =>
      have h' : (SolvedForm.factArgs F).all GTermPattern.unprimed = true := by
        rw [factArgs_unprimed]; exact h
      exact List.all_eq_true.mp h' p hp
  | termCondition cond =>
      cases cond <;>
        (simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp; subst hp; exact h)
  | node _ n =>
      simp only [SolvedForm.constraintArgs, List.mem_map] at hp
      obtain ⟨m, -, rfl⟩ := hp
      exact Node.σ_unprimed h m
  | irreducible q | irreducibleAC q =>
      simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp
      subst hp; exact h
  | ruleAt _ _ | edge _ _ _ _ | chain _ _ _ _ => simp [SolvedForm.constraintArgs] at hp

/-- **A context whose names have no prime passes the scope's check** (`Ctx.unprimedNamesB`). -/
theorem _root_.Tamalean.Core.Refutation.Checker.NamesUnprimed.unprimedNamesB {X : Ctx Sig}
    (h : NamesUnprimed X) : X.unprimedNamesB = true := by
  unfold Ctx.unprimedNamesB
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  exact constraintArgs_unprimed (h c hc) p hp

/-- **A context of formulas only that passes the scope's check has no name with a prime**, as
the scope asks of a seed (`Ctx.formulasOnlyB`, `Ctx.unprimedNamesB`). -/
theorem namesUnprimed_of_unprimedNamesB {X : Ctx Sig} (hf : X.formulasOnlyB = true)
    (hn : X.unprimedNamesB = true) : NamesUnprimed X := by
  intro c hc
  have hcf := List.all_eq_true.mp hf c hc
  unfold Ctx.unprimedNamesB at hn
  cases c with
  | formula φ =>
      show φ.unprimed = true
      rw [NNFFormula.unprimed_eq_formulaArgs]
      exact List.all_eq_true.mpr fun p hp =>
        List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨_, hc, hp⟩)
  | _ => simp [Constraint.isFormula] at hcf

/-- **No public name of a rule of the registry has a prime** (`RulesUnprimed`), where the scope's
check finds none in its facts and actions (`GRuleRegistry.unprimedNamesB`) and its side
conditions are sort conditions on variables (`GRuleRegistry.sidesOnVariablesB`). -/
theorem rulesUnprimed_of_unprimedNamesB {registry : GRuleRegistry Sig}
    (hn : registry.unprimedNamesB = true) (hs : registry.sidesOnVariablesB = true) :
    RulesUnprimed registry := by
  intro lr hlr
  unfold GRuleRegistry.unprimedNamesB at hn
  have hargs : ∀ p ∈ SolvedForm.ruleArgs lr, p.unprimed = true := fun p hp =>
    List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨lr, hlr, hp⟩)
  simp only [SolvedForm.ruleArgs, List.mem_append, List.mem_flatMap] at hargs
  refine ruleUnprimed_iff.mpr ⟨fun F hF => ?_, fun A hA => ?_, fun F hF => ?_, fun c hc => ?_⟩
  · rw [← factArgs_unprimed]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inl (.inl ⟨F, hF, hp⟩))
  · rw [← actionArgs_unprimed]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inl (.inr ⟨A, hA, hp⟩))
  · rw [← factArgs_unprimed]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inr ⟨F, hF, hp⟩)
  · have := onVariable_of_mem hs hlr c hc
    cases c with
    | isFresh t | isConst t =>
        cases t with
        | metaVar _ => rfl
        | concrete _ | func _ _ => simp [GTermCondition.onVariable] at this

/-! ## The contexts the checker reaches -/

/-- **No context the checker reaches from a seed whose names have no prime has one**
(`NamesUnprimed`): no public name of its nodes' instances, facts, actions, equations, sort
conditions and formulas, and none of the rules of its nodes.  On a registry whose rules have none
(`RulesUnprimed`), over a carrier without a table of variants and without a group, with sources
that keep a context's names without a prime (`PrimeFreeSources`) and a source table whose leaves
have none (`TableNamesUnprimed`).  Every reduction `Reached` follows has data without such a name
(`Reduction.dataUnprimed`), and each of its cases has none
(`checkReductionFromR_namesUnprimed`). -/
theorem Reached.namesUnprimed {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hreg : RulesUnprimed registry) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hsrc : PrimeFreeSources refs)
    (ht : TableNamesUnprimed D.table) (hseed : NamesUnprimed ctx₀)
    (h : Reached registry refs D ctx₀ ctx) : NamesUnprimed ctx := by
  induction h with
  | seed => exact hseed
  | step _ _ hn _ _ hcs hc ih =>
      exact checkReductionFromR_namesUnprimed registry hreg hv hg refs hsrc D ht ih hn hcs _ hc

end Tamalean.Core.Refutation.Search
