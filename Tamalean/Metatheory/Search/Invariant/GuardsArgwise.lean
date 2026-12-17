module

public import Tamalean.Metatheory.Search.Invariant.Respelled
import Tamalean.Metatheory.Search.Invariant.RenameSim
import Tamalean.Metatheory.Search.Invariant.InstanceSim
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Proof.Checker.InstantiateSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound

/-!
# Every universal of a context the checker reaches binds its binders at argument-wise positions

The scope asks of a seed that every guarded universal of its formulas bind each binder, in the
guard that binds it in the order the saturation reads the guards, below no symbol at which the
carrier is not argument-wise (`Guarded.argwiseB`, `guardsArgwiseIn`, `Ctx.guardsArgwiseB`).  That
test reads, of a universal, what the check reads to find its guards (`guardedOf`), and of each
guard where each binder sits in it: below which symbols, and which binders each side of an
equation guard mentions.  Two formulas of one skeleton whose atoms agree on all of that at the
bound variables (`ASim`) are tested alike (`ASim.guardsArgwiseIn_eq`).

The invariant is one of the framework's, an invariant of formulas (`guardsArgwiseInv`,
`LocalInv.ofFormulas`), run together with the check's reading of universals (`universalsDecided`),
on which the residual of an instance rests.  The pieces that add formulas add parts of the
context's formulas, their bodies with a bound variable renamed through a substitution the checker
asks to be capture-free, which fixes the bound variables and brings none in (`asim_subst`); the
residuals of instances of their universals, disjuncts of the body with their binders renamed
apart where one would capture (`guardsArgwiseIn_substApart`, `guardsArgwiseIn_mapVars`) and time
equalities turned round (`asim_canonTEqAll`); and the cases of graph sources renamed,
capture-free.  A substitution of a definition is capture-checked too (`Checker.substFormula`).  A
formula in normal form keeps every subterm that mentions a bound variable with its head, and
writes one that mentions none as a normal form that mentions none either (`asim_toNormal`).

The seed's part is the scope's (`SeedScope.guardsArgwise`), and a source table's goals have it too
(`TableScope.guardsArgwise`).  So every guarded universal of a context the checker reaches binds
its binders at argument-wise positions (`argwiseB_of_guardsArgwiseIn`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem all_congr_of_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem forall₂_map_self {α : Type} {R : α → α → Prop} {f : α → α} :
    ∀ {l : List α}, (∀ a ∈ l, R a (f a)) → List.Forall₂ R l (l.map f)
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self)
      (forall₂_map_self fun b hb => h b (List.mem_cons_of_mem _ hb))

/-! ## Binders below argument-wise symbols -/

section Patterns

variable (arg : Sig.FunSym → Bool)

theorem varsArgwiseList_all (V : List TermMetaId) :
    ∀ ps : List Sig.GTermPattern, varsArgwiseList arg V ps = ps.all (varsArgwise arg V)
  | [] => rfl
  | p :: ps => by
      rw [varsArgwiseList, varsArgwiseList_all V ps, List.all_cons]

theorem varsArgwise_func_eq (V : List TermMetaId) (f : Sig.FunSym) (ps : List Sig.GTermPattern) :
    varsArgwise arg V (.func f ps) = if arg f then ps.all (varsArgwise arg V)
      else (GTermPattern.func f ps).metas.all fun v => !V.contains v := by
  rw [varsArgwise, varsArgwiseList_all]

theorem varsArgwise_metaVar (V : List TermMetaId) (m : TermMetaId) :
    varsArgwise arg V (.metaVar m : Sig.GTermPattern) = true := by
  rw [varsArgwise]

/-- **A pattern that mentions no variable of `V` has none below any symbol.** -/
theorem varsArgwise_of_disjoint {V : List TermMetaId} :
    ∀ p : Sig.GTermPattern, (∀ v ∈ p.metas, v ∉ V) → varsArgwise arg V p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact varsArgwise_metaVar arg V m
  | fresh _ | const _ => intro _; rw [varsArgwise]
  | func f args ih =>
      intro h
      rw [varsArgwise_func_eq]
      split
      · refine List.all_eq_true.mpr fun a ha => ih a ha fun v hv => h v ?_
        rw [GTermPattern.metas_func]
        exact List.mem_flatMap.mpr ⟨a, ha, hv⟩
      · refine List.all_eq_true.mpr fun v hv => ?_
        have := h v hv
        cases hc : V.contains v
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) this

/-- Lists that agree on `E` mention a variable of `V ⊆ E` alike. -/
theorem all_not_contains_eq {E V L L' : List TermMetaId} (h : ListAgree E L L')
    (hV : ∀ v ∈ V, v ∈ E) : (L.all fun v => !V.contains v) = L'.all fun v => !V.contains v := by
  have key : ∀ A B : List TermMetaId, (∀ v ∈ V, v ∈ A → v ∈ B) →
      (B.all fun v => !V.contains v) = true → (A.all fun v => !V.contains v) = true := by
    intro A B hAB hB
    refine List.all_eq_true.mpr fun v hv => ?_
    cases hc : V.contains v
    · rfl
    · have := List.all_eq_true.mp hB v (hAB v (List.contains_iff_mem.mp hc) hv)
      simp only [hc, Bool.not_true, Bool.false_eq_true] at this
  apply Bool.eq_iff_iff.mpr
  exact ⟨key _ _ fun v hv hm => (h v (hV v hv)).mpr hm,
    key _ _ fun v hv hm => (h v (hV v hv)).mp hm⟩

/-- **Two patterns that the test reads alike at the bound variables `E`**: they mention the same
variables of `E`, and the variables of every `V` within `E` sit in both below symbols at which
`arg` holds, or in neither. -/
def PatAgree (E : List TermMetaId) (p p' : Sig.GTermPattern) : Prop :=
  ListAgree E p.metas p'.metas ∧
    ∀ V : List TermMetaId, (∀ v ∈ V, v ∈ E) → varsArgwise arg V p = varsArgwise arg V p'

theorem PatAgree.refl (E : List TermMetaId) (p : Sig.GTermPattern) : PatAgree arg E p p :=
  ⟨ListAgree.refl _ _, fun _ _ => rfl⟩

theorem varsArgwise_subst {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern}
    (hE : ∀ x ∈ E, σ x = .metaVar x) {V : List TermMetaId} (hV : ∀ v ∈ V, v ∈ E) :
    ∀ P : Sig.GTermPattern, (∀ y ∈ P.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) →
      varsArgwise arg V (P.subst σ) = varsArgwise arg V P := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      rw [GTermPattern.subst_metaVar, varsArgwise_metaVar]
      by_cases hy : y ∈ E
      · rw [hE y hy, varsArgwise_metaVar]
      · exact varsArgwise_of_disjoint arg _ fun v hv hvV =>
          h y (by simp) hy v (hV v hvV) hv
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTermPattern.subst_func, varsArgwise_func_eq, varsArgwise_func_eq]
      split
      · rw [List.all_map]
        refine all_congr_of_mem fun a ha => ?_
        exact ih a ha fun y hy => h y (by
          rw [GTermPattern.metas_func]; exact List.mem_flatMap.mpr ⟨a, ha, hy⟩)
      · have hl := listAgree_subst hE (.func f args) (fun _ h => h) h
        rw [GTermPattern.subst_func] at hl
        exact (all_not_contains_eq hl hV).symm

/-- **A substitution that fixes the variables of `E` and brings none of them in gives a pattern
the test reads alike.** -/
theorem patAgree_subst {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern}
    (hE : ∀ x ∈ E, σ x = .metaVar x) (P : Sig.GTermPattern)
    (hfree : ∀ y ∈ P.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) :
    PatAgree arg E P (P.subst σ) :=
  ⟨listAgree_subst hE P (fun _ h => h) hfree,
    fun _ hV => (varsArgwise_subst arg hE hV P hfree).symm⟩

theorem varsArgwise_normFree (T : GTheory Sig) (bound : List TermMetaId) {V : List TermMetaId}
    (hV : ∀ v ∈ V, v ∈ bound) :
    ∀ p : Sig.GTermPattern, varsArgwise arg V (p.normFree T bound) = varsArgwise arg V p := by
  intro p
  by_cases h : p.metas.any bound.contains = true
  · induction p using GTermPattern.inductionOn with
    | metaVar m => rw [GTermPattern.normFree_metaVar_of_bound T h]
    | fresh _ | const _ => simp at h
    | func f args ih =>
        have hl : ListAgree bound (GTermPattern.func f args).metas
            (GTermPattern.func f (args.map (·.normFree T bound))).metas := by
          rw [← GTermPattern.normFree_func_of_bound T h]
          exact fun u hu => (mem_metas_normFree_iff_of_bound T hu).symm
        rw [GTermPattern.normFree_func_of_bound T h, varsArgwise_func_eq, varsArgwise_func_eq]
        split
        · rw [List.all_map]
          refine all_congr_of_mem fun a ha => ?_
          by_cases ha' : a.metas.any bound.contains = true
          · exact ih a ha ha'
          · have hd : ∀ v ∈ a.metas, v ∉ V := fun v hv hvV =>
              ha' (List.any_eq_true.mpr ⟨v, hv, List.contains_iff_mem.mpr (hV v hvV)⟩)
            rw [Function.comp_apply, varsArgwise_of_disjoint arg _ hd,
              varsArgwise_of_disjoint arg _ fun v hv => hd v (mem_metas_normFree T bound hv)]
        · exact (all_not_contains_eq hl hV).symm
  · have hd : ∀ v ∈ p.metas, v ∉ V := fun v hv hvV =>
      h (List.any_eq_true.mpr ⟨v, hv, List.contains_iff_mem.mpr (hV v hvV)⟩)
    rw [varsArgwise_of_disjoint arg _ hd,
      varsArgwise_of_disjoint arg _ fun v hv => hd v (mem_metas_normFree T bound hv)]

/-- **A pattern so read is read by the test as the pattern is**: a subterm that mentions a bound
variable keeps its head, and one that mentions none mentions none in normal form. -/
theorem patAgree_normFree (T : GTheory Sig) (bound : List TermMetaId) (p : Sig.GTermPattern) :
    PatAgree arg bound p (p.normFree T bound) :=
  ⟨fun _ hu => (mem_metas_normFree_iff_of_bound T hu).symm,
    fun _ hV => (varsArgwise_normFree arg T bound hV p).symm⟩

theorem all_varsArgwise_eq {E V : List TermMetaId} (hV : ∀ v ∈ V, v ∈ E) :
    ∀ {ps ps' : List Sig.GTermPattern}, List.Forall₂ (PatAgree arg E) ps ps' →
      ps.all (varsArgwise arg V) = ps'.all (varsArgwise arg V)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
      rw [List.all_cons, List.all_cons, h.2 V hV, all_varsArgwise_eq hV hs]

theorem listAgree_flatMap_metas {E : List TermMetaId} :
    ∀ {ps ps' : List Sig.GTermPattern}, List.Forall₂ (PatAgree arg E) ps ps' →
      ListAgree E (ps.flatMap GTerm.metas) (ps'.flatMap GTerm.metas)
  | [], [], .nil => ListAgree.refl _ _
  | _ :: _, _ :: _, .cons h hs => by
      intro u hu
      simp only [List.flatMap_cons, List.mem_append]
      exact or_congr (h.1 u hu) (listAgree_flatMap_metas hs u hu)

end Patterns

/-! ## Formulas of one skeleton that the test reads alike -/

section Sim

variable (arg : Sig.FunSym → Bool)

/-- **Two actions of one kind whose arguments the test reads alike** (`PatAgree`). -/
def ActAgree (E : List TermMetaId) : GActionPattern Sig → GActionPattern Sig → Prop
  | .Fresh t, .Fresh t' => PatAgree arg E t t'
  | .K t, .K t' => PatAgree arg E t t'
  | .KU t, .KU t' => PatAgree arg E t t'
  | .ProtoAction _ ps, .ProtoAction _ ps' => List.Forall₂ (PatAgree arg E) ps ps'
  | _, _ => False

variable {arg}

theorem ActAgree.termArgs {E : List TermMetaId} {G G' : GActionPattern Sig}
    (h : ActAgree arg E G G') : List.Forall₂ (PatAgree arg E) G.termArgs G'.termArgs := by
  cases G <;> cases G' <;> simp only [ActAgree] at h <;>
    first | exact .cons h .nil | exact h

theorem ActAgree.guardKind {E : List TermMetaId} {G G' : GActionPattern Sig}
    (h : ActAgree arg E G G') : guardKind G = guardKind G' := by
  cases G <;> cases G' <;> simp only [ActAgree] at h <;> rfl

theorem metas_eq_termArgs (G : GActionPattern Sig) :
    G.metas = G.termArgs.flatMap GTerm.metas := by
  cases G <;> simp [GAction.metas, GActionPattern.termArgs]

theorem ActAgree.metas {E : List TermMetaId} {G G' : GActionPattern Sig}
    (h : ActAgree arg E G G') : ListAgree E G.metas G'.metas := by
  rw [metas_eq_termArgs, metas_eq_termArgs]
  exact listAgree_flatMap_metas arg h.termArgs

theorem ActAgree.refl (E : List TermMetaId) : ∀ G : GActionPattern Sig, ActAgree arg E G G
  | .Fresh t | .K t | .KU t => PatAgree.refl arg E t
  | .ProtoAction _ ps => by
      have := forall₂_map_self (R := PatAgree arg E) (f := id) (l := ps)
        fun a _ => PatAgree.refl arg E a
      rwa [List.map_id] at this

/-- **Two atoms the test reads alike at the bound variables `E` and slots `T`**: of one
constructor, actions whose arguments it reads alike at slots that agree on `T`, equations whose
sides it reads alike, time atoms at slots that agree on `T`, a time equality possibly turned
round. -/
def AAgree (arg : Sig.FunSym → Bool) (E : List TermMetaId) (T : List TimeMetaId) :
    FormulaAtom Sig → FormulaAtom Sig → Prop
  | .action G i, .action G' i' => ActAgree arg E G G' ∧ TAgree T i i'
  | .mEq s t, .mEq s' t' => PatAgree arg E s s' ∧ PatAgree arg E t t'
  | .tEq i j, .tEq i' j' =>
      (TAgree T i i' ∧ TAgree T j j') ∨ (TAgree T i j' ∧ TAgree T j i')
  | .tLt i j, .tLt i' j' => TAgree T i i' ∧ TAgree T j j'
  | _, _ => False

theorem AAgree.atomAgree {E : List TermMetaId} {T : List TimeMetaId} {a a' : FormulaAtom Sig}
    (h : AAgree arg E T a a') : AtomAgree E T a a' := by
  cases a <;> cases a' <;> simp only [AAgree] at h <;> simp only [AtomAgree] <;>
    first
      | exact ⟨h.1.guardKind, h.1.metas, h.2⟩
      | exact ⟨h.1.1, h.2.1⟩
      | exact h

theorem AAgree.refl (arg : Sig.FunSym → Bool) (E : List TermMetaId) (T : List TimeMetaId) :
    ∀ a : FormulaAtom Sig, AAgree arg E T a a
  | .action G _ => ⟨ActAgree.refl E G, TAgree.refl _ _⟩
  | .mEq s t => ⟨PatAgree.refl arg E s, PatAgree.refl arg E t⟩
  | .tEq _ _ => .inl ⟨TAgree.refl _ _, TAgree.refl _ _⟩
  | .tLt _ _ => ⟨TAgree.refl _ _, TAgree.refl _ _⟩

/-- **Two formulas of one skeleton whose atoms the test reads alike**, at the variables and slots
of `E` and `T` and those bound on the way to the atom. -/
inductive ASim (arg : Sig.FunSym → Bool) :
    List TermMetaId → List TimeMetaId → NNFFormula Sig → NNFFormula Sig → Prop
  | tt (E T) : ASim arg E T .tt .tt
  | ff (E T) : ASim arg E T .ff .ff
  | atom {E T} (b : Bool) {a a' : FormulaAtom Sig} : AAgree arg E T a a' →
      ASim arg E T (.atom b a) (.atom b a')
  | and {E T} {l l' r r' : NNFFormula Sig} : ASim arg E T l l' → ASim arg E T r r' →
      ASim arg E T (.and l r) (.and l' r')
  | or {E T} {l l' r r' : NNFFormula Sig} : ASim arg E T l l' → ASim arg E T r r' →
      ASim arg E T (.or l r) (.or l' r')
  | allM {E T} (s : VarSort) (x : TermMetaId) {b b' : NNFFormula Sig} :
      ASim arg (x :: E) T b b' → ASim arg E T (.allM s x b) (.allM s x b')
  | exM {E T} (s : VarSort) (x : TermMetaId) {b b' : NNFFormula Sig} :
      ASim arg (x :: E) T b b' → ASim arg E T (.exM s x b) (.exM s x b')
  | allT {E T} (i : TimeMetaId) {b b' : NNFFormula Sig} : ASim arg E (i :: T) b b' →
      ASim arg E T (.allT i b) (.allT i b')
  | exT {E T} (i : TimeMetaId) {b b' : NNFFormula Sig} : ASim arg E (i :: T) b b' →
      ASim arg E T (.exT i b) (.exT i b')

/-- Formulas the test reads alike are formulas the check reads alike. -/
theorem ASim.sim {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : ASim arg E T φ ψ) : Sim E T φ ψ := by
  induction h with
  | tt => exact .tt _ _
  | ff => exact .ff _ _
  | atom b ha => exact .atom b ha.atomAgree
  | and _ _ ihl ihr => exact .and ihl ihr
  | or _ _ ihl ihr => exact .or ihl ihr
  | allM s x _ ih => exact .allM s x ih
  | exM s x _ ih => exact .exM s x ih
  | allT i _ ih => exact .allT i ih
  | exT i _ ih => exact .exT i ih

theorem ASim.peelAllAux : ∀ (φ : NNFFormula Sig) {ψ : NNFFormula Sig} (X0 : List TermMetaId)
    (I0 : List TimeMetaId) {E : List TermMetaId} {T : List TimeMetaId},
    ASim arg (X0 ++ E) (I0 ++ T) φ ψ →
      (ψ.peelAllAux X0 I0).1 = (φ.peelAllAux X0 I0).1 ∧
      (ψ.peelAllAux X0 I0).2.1 = (φ.peelAllAux X0 I0).2.1 ∧
      ASim arg ((φ.peelAllAux X0 I0).1 ++ E) ((φ.peelAllAux X0 I0).2.1 ++ T)
        (φ.peelAllAux X0 I0).2.2 (ψ.peelAllAux X0 I0).2.2
  | .allM s x b, _, X0, I0, E, T, h => by
      cases h with
      | allM _ _ hb =>
          cases s with
          | msg => exact ASim.peelAllAux b (x :: X0) I0 hb
          | fresh => exact ⟨rfl, rfl, .allM _ _ hb⟩
          | pub => exact ⟨rfl, rfl, .allM _ _ hb⟩
  | .allT i b, _, X0, I0, E, T, h => by
      cases h with
      | allT _ hb => exact ASim.peelAllAux b X0 (i :: I0) hb
  | .tt, _, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, .tt _ _⟩
  | .ff, _, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, .ff _ _⟩
  | .atom b a, _, _, _, _, _, h => by cases h with | atom _ ha => exact ⟨rfl, rfl, .atom b ha⟩
  | .and l r, _, _, _, _, _, h => by cases h with | and hl hr => exact ⟨rfl, rfl, .and hl hr⟩
  | .or l r, _, _, _, _, _, h => by cases h with | or hl hr => exact ⟨rfl, rfl, .or hl hr⟩
  | .exM s x b, _, _, _, _, _, h => by
      cases h with | exM _ _ hb => exact ⟨rfl, rfl, .exM _ _ hb⟩
  | .exT i b, _, _, _, _, _, h => by cases h with | exT _ hb => exact ⟨rfl, rfl, .exT _ hb⟩

theorem ASim.disjuncts {E : List TermMetaId} {T : List TimeMetaId} {B B' : NNFFormula Sig}
    (h : ASim arg E T B B') : List.Forall₂ (ASim arg E T) B.disjuncts B'.disjuncts := by
  induction h with
  | or _ _ ihl ihr => exact List.rel_append ihl ihr
  | tt => exact .cons (.tt _ _) .nil
  | ff => exact .cons (.ff _ _) .nil
  | atom b ha => exact .cons (.atom b ha) .nil
  | and hl hr => exact .cons (.and hl hr) .nil
  | allM s x hb => exact .cons (.allM s x hb) .nil
  | exM s x hb => exact .cons (.exM s x hb) .nil
  | allT i hb => exact .cons (.allT i hb) .nil
  | exT i hb => exact .cons (.exT i hb) .nil

theorem ASim.gSplit {E : List TermMetaId} {T : List TimeMetaId} {B B' : NNFFormula Sig}
    (h : ASim arg E T B B') :
    List.Forall₂ (ASim arg E T) (Search.gSplit B).1 (Search.gSplit B').1 ∧
      List.Forall₂ (ASim arg E T) (Search.gSplit B).2 (Search.gSplit B').2 := by
  cases h with
  | or hl hr => exact ⟨hl.disjuncts, hr.disjuncts⟩
  | tt => exact ⟨.cons (.tt _ _) .nil, .nil⟩
  | ff => exact ⟨.cons (.ff _ _) .nil, .nil⟩
  | atom b ha => exact ⟨.cons (.atom b ha) .nil, .nil⟩
  | and hl hr => exact ⟨.cons (.and hl hr) .nil, .nil⟩
  | allM s x hb => exact ⟨.cons (.allM s x hb) .nil, .nil⟩
  | exM s x hb => exact ⟨.cons (.exM s x hb) .nil, .nil⟩
  | allT i hb => exact ⟨.cons (.allT i hb) .nil, .nil⟩
  | exT i hb => exact ⟨.cons (.exT i hb) .nil, .nil⟩

/-! ## The guards the check reads, alike -/

/-- Two action guards whose actions the test reads alike, at one slot. -/
def GRel (arg : Sig.FunSym → Bool) (E : List TermMetaId)
    (g g' : GActionPattern Sig × TimeMetaId) : Prop :=
  ActAgree arg E g.1 g'.1 ∧ g.2 = g'.2

theorem gGuard_rel {E : List TermMetaId} {T I : List TimeMetaId} (hI : ∀ u ∈ I, u ∈ T)
    {d d' : NNFFormula Sig} (h : ASim arg E T d d') :
    (gGuard I d = none ∧ gGuard I d' = none) ∨
      ∃ g g', gGuard I d = some g ∧ gGuard I d' = some g' ∧ GRel arg E g g' := by
  cases h with
  | atom b ha =>
      rename_i a a'
      cases b with
      | true => exact .inl ⟨rfl, rfl⟩
      | false =>
          cases a <;> cases a' <;> simp only [AAgree] at ha <;> first
            | exact .inl ⟨rfl, rfl⟩
            | (rename_i G i G' i'
               have hmem := ha.2.mem_iff hI
               by_cases hi : i ∈ I
               · have hii : i' = i := ha.2.eq_of_mem (hI i hi)
                 exact .inr ⟨(G, i), (G', i'), by simp [gGuard, hi], by simp [gGuard, hii, hi],
                   ha.1, hii.symm⟩
               · have hi' : i' ∉ I := fun h => hi (hmem.mpr h)
                 exact .inl ⟨by simp [gGuard, hi], by simp [gGuard, hi']⟩)
  | _ => exact .inl ⟨rfl, rfl⟩

theorem gGuards_rel {E : List TermMetaId} {T I : List TimeMetaId} (hI : ∀ u ∈ I, u ∈ T)
    {ds ds' : List (NNFFormula Sig)} (h : List.Forall₂ (ASim arg E T) ds ds') :
    List.Forall₂ (GRel arg E) (gGuards I ds) (gGuards I ds') := by
  induction h with
  | nil => exact .nil
  | @cons d d' ds ds' hd _ ih =>
      simp only [gGuards, List.filterMap_cons] at ih ⊢
      rcases gGuard_rel hI hd with ⟨h1, h2⟩ | ⟨g, g', h1, h2, hg⟩
      · rw [h1, h2]; exact ih
      · rw [h1, h2]; exact .cons hg ih

theorem negEqAtom?_rel {E : List TermMetaId} {T : List TimeMetaId} :
    ∀ {ds ds' : List (NNFFormula Sig)}, List.Forall₂ (ASim arg E T) ds ds' →
      List.Forall₂ (AAgree arg E T) (ds.filterMap negEqAtom?) (ds'.filterMap negEqAtom?)
  | [], [], .nil => .nil
  | d :: ds, d' :: ds', .cons h hs => by
      have ih := negEqAtom?_rel hs
      simp only [List.filterMap_cons]
      cases h with
      | atom b ha =>
          rename_i a a'
          cases b <;> cases a <;> cases a' <;> simp only [AAgree] at ha <;>
            first | exact ih | exact .cons ha ih
      | _ => exact ih

theorem bindingEqs_rel {E : List TermMetaId} {T : List TimeMetaId} :
    ∀ {ugM : List TermMetaId} {ugT : List TimeMetaId} {eqs eqs' : List (FormulaAtom Sig)},
      (∀ u ∈ ugM, u ∈ E) → (∀ u ∈ ugT, u ∈ T) → List.Forall₂ (AAgree arg E T) eqs eqs' →
      (bindingEqs ugM ugT eqs).2 = (bindingEqs ugM ugT eqs').2 ∧
        List.Forall₂ (AAgree arg E T) (bindingEqs ugM ugT eqs).1 (bindingEqs ugM ugT eqs').1
  | _, _, [], [], _, _, .nil => ⟨rfl, .nil⟩
  | ugM, ugT, e :: es, e' :: es', hM, hT, .cons h hs => by
      have hU := unguardedAfterEqs_agree (eqs := [e]) (eqs' := [e']) hM hT
        (.cons h.atomAgree .nil)
      have hsub := unguardedAfterEqs_sub ugM ugT [e]
      simp only [bindingEqs, ← hU]
      split
      · have ih := bindingEqs_rel (fun u hu => hM u (hsub.1 u hu))
          (fun u hu => hT u (hsub.2 u hu)) hs
        exact ⟨ih.1, .cons h ih.2⟩
      · exact bindingEqs_rel hM hT hs

/-- **Two guarded universals the test reads alike**: of the same binders and slots, with guards
whose actions it reads alike, at the same slots, and equation guards it reads alike. -/
structure GuardedRel (arg : Sig.FunSym → Bool) (E : List TermMetaId) (T : List TimeMetaId)
    (g g' : Guarded Sig) : Prop where
  xs : g'.xs = g.xs
  is : g'.is = g.is
  guards : List.Forall₂ (GRel arg E) g.guards g'.guards
  eqs : List.Forall₂ (AAgree arg E T) g.eqs g'.eqs

theorem gAssemble_rel {E : List TermMetaId} {T : List TimeMetaId} {X : List TermMetaId}
    {I : List TimeMetaId} (hX : ∀ x ∈ X, x ∈ E) (hI : ∀ u ∈ I, u ∈ T)
    {gs gs' : List (GActionPattern Sig × TimeMetaId)} (hg : List.Forall₂ (GRel arg E) gs gs')
    (hgA : List.Forall₂ (GuardAgree E T) gs gs')
    {sp sp' : List (NNFFormula Sig) × List (NNFFormula Sig)}
    (h1 : List.Forall₂ (ASim arg E T) sp.1 sp'.1) (h2 : List.Forall₂ (ASim arg E T) sp.2 sp'.2) :
    Option.Rel (fun g g' => GuardedRel arg E T g g' ∧ g.xs = X ∧ g.is = I)
      (gAssemble X I gs sp) (gAssemble X I gs' sp') := by
  obtain ⟨ante, rest⟩ := sp
  obtain ⟨ante', rest'⟩ := sp'
  have hA := negEqAtom?_rel h1
  have hR := negEqAtom?_rel h2
  simp only [gAssemble]
  rw [ugM_eq hX hgA, ugT_eq hI hgA]
  generalize hM : X.filter (fun x => !gs'.any fun (G, _) => G.metas.contains x) = ugM
  generalize hT : I.filter (fun i => !gs'.any fun (_, j) => j == i) = ugT
  have hMs : ∀ u ∈ ugM, u ∈ E := fun u hu => by
    rw [← hM] at hu; exact hX u (List.mem_filter.mp hu).1
  have hTs : ∀ u ∈ ugT, u ∈ T := fun u hu => by
    rw [← hT] at hu; exact hI u (List.mem_filter.mp hu).1
  rw [unguardedAfterEqs_agree hMs hTs (hA.imp fun _ _ h => h.atomAgree)]
  have hsub := unguardedAfterEqs_sub ugM ugT (ante'.filterMap negEqAtom?)
  generalize hU : unguardedAfterEqs ugM ugT (ante'.filterMap negEqAtom?) = U at hsub
  obtain ⟨uM, uT⟩ := U
  have hB := bindingEqs_rel (fun u hu => hMs u (hsub.1 u hu)) (fun u hu => hTs u (hsub.2 u hu))
    hR
  generalize hb : bindingEqs uM uT (rest.filterMap negEqAtom?) = b at hB
  generalize hb' : bindingEqs uM uT (rest'.filterMap negEqAtom?) = b' at hB
  obtain ⟨gsR, vM, vT⟩ := b
  obtain ⟨gsR', vM', vT'⟩ := b'
  obtain ⟨hv, hrel⟩ := hB
  simp only [Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  have hgl : gs.isEmpty = gs'.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    exact ⟨fun h => by subst h; cases hg; rfl, fun h => by subst h; cases hg; rfl⟩
  have hel : (ante.filterMap negEqAtom? ++ gsR).isEmpty =
      (ante'.filterMap negEqAtom? ++ gsR').isEmpty :=
    isEmpty_eq_of_length_eq (by simp only [List.length_append, hA.length_eq, hrel.length_eq])
  dsimp only
  rw [hgl, hel]
  split
  · exact .none
  · split
    · exact .some ⟨⟨rfl, rfl, hg, List.rel_append hA hrel⟩, rfl, rfl⟩
    · exact .none

end Sim

/-! ## The test on guarded universals read alike -/

section Test

variable {arg : Sig.FunSym → Bool}

/-- The lists have the same elements. -/
def BEqv (B B' : List TermMetaId) : Prop := ∀ x, x ∈ B ↔ x ∈ B'

theorem BEqv.contains_eq {B B' : List TermMetaId} (h : BEqv B B') (x : TermMetaId) :
    B.contains x = B'.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  exact h x

theorem BEqv.filter_eq {B B' : List TermMetaId} (h : BEqv B B') (xs : List TermMetaId) :
    xs.filter (fun x => !B.contains x) = xs.filter (fun x => !B'.contains x) :=
  List.filter_congr fun x _ => by rw [h.contains_eq x]

theorem BEqv.append_filter {E B B' xs L L' : List TermMetaId} (hB : BEqv B B')
    (hxs : ∀ x ∈ xs, x ∈ E) (hL : ListAgree E L L') :
    BEqv (B ++ L.filter xs.contains) (B' ++ L'.filter xs.contains) := by
  intro x
  simp only [List.mem_append, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl ((hB x).mp h)
    · exact .inr ⟨(hL x (hxs x h2)).mp h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl ((hB x).mpr h)
    · exact .inr ⟨(hL x (hxs x h2)).mpr h1, h2⟩

theorem mem_of_mem_filter_sub {E xs : List TermMetaId} (hxs : ∀ x ∈ xs, x ∈ E)
    (p : TermMetaId → Bool) : ∀ v ∈ xs.filter p, v ∈ E :=
  fun v hv => hxs v (List.mem_filter.mp hv).1

theorem actsArgwise_rel {E xs : List TermMetaId} (hxs : ∀ x ∈ xs, x ∈ E) :
    ∀ {gs gs' : List (GActionPattern Sig × TimeMetaId)} {B B' : List TermMetaId},
      List.Forall₂ (GRel arg E) gs gs' → BEqv B B' →
      (actsArgwise arg xs gs B).1 = (actsArgwise arg xs gs' B').1 ∧
        BEqv (actsArgwise arg xs gs B).2 (actsArgwise arg xs gs' B').2
  | [], [], _, _, .nil, hB => ⟨rfl, hB⟩
  | g :: gs, g' :: gs', B, B', .cons hg hs, hB => by
      have ih := actsArgwise_rel hxs hs (hB.append_filter hxs hg.1.metas)
      simp only [actsArgwise]
      refine ⟨?_, ih.2⟩
      rw [ih.1, hB.filter_eq,
        all_varsArgwise_eq arg (mem_of_mem_filter_sub hxs _) hg.1.termArgs]

/-- Whether a side of an equation guard has a binder of `xs` outside `B`, as `eqArgwise?` reads
it. -/
def unfixedB (xs B : List TermMetaId) (p : Sig.GTermPattern) : Bool :=
  p.metas.any fun y => xs.contains y && !B.contains y

theorem eqArgwise?_mEq (xs : List TermMetaId) (is : List TimeMetaId) (B : List TermMetaId)
    (S : List TimeMetaId) (s t : Sig.GTermPattern) :
    eqArgwise? arg xs is B S (.mEq s t) =
      if !unfixedB xs B s && !unfixedB xs B t then some (true, B, S)
      else if unfixedB xs B s && unfixedB xs B t then none
      else some (varsArgwise arg (xs.filter fun x => !B.contains x)
          (if unfixedB xs B s then s else t),
        B ++ (if unfixedB xs B s then s else t).metas.filter xs.contains, S) := rfl

theorem unfixedB_eq {E xs B B' : List TermMetaId} (hxs : ∀ x ∈ xs, x ∈ E) (hB : BEqv B B')
    {p p' : Sig.GTermPattern} (hL : ListAgree E p.metas p'.metas) :
    unfixedB xs B p = unfixedB xs B' p' := by
  apply Bool.eq_iff_iff.mpr
  simp only [unfixedB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨y, hy, hx, hb⟩
    exact ⟨y, (hL y (hxs y hx)).mp hy, hx, by rw [← hB.contains_eq]; exact hb⟩
  · rintro ⟨y, hy, hx, hb⟩
    exact ⟨y, (hL y (hxs y hx)).mpr hy, hx, by rw [hB.contains_eq]; exact hb⟩

/-- Whether a slot is fixed once the slot binders `S` are bound, as `eqArgwise?` reads it. -/
def slotFixedB (is S : List TimeMetaId) (k : TimeMetaId) : Bool := !is.contains k || S.contains k

theorem eqArgwise?_tEq (xs : List TermMetaId) (is : List TimeMetaId) (B : List TermMetaId)
    (S : List TimeMetaId) (i j : TimeMetaId) :
    eqArgwise? (Sig := Sig) arg xs is B S (.tEq i j) =
      if slotFixedB is S i && slotFixedB is S j then some (true, B, S)
      else if slotFixedB is S i then some (true, B, j :: S)
      else if slotFixedB is S j then some (true, B, i :: S)
      else none := rfl

theorem fixed_eq {T is S : List TimeMetaId} (his : ∀ i ∈ is, i ∈ T) {k k' : TimeMetaId}
    (h : TAgree T k k') : slotFixedB is S k = slotFixedB is S k' := by
  unfold slotFixedB
  by_cases hk : k ∈ T
  · rw [h.eq_of_mem hk]
  · have hk' : k' ∉ T := fun hk' => hk (h.eq_of_mem' hk' ▸ hk')
    have e1 : is.contains k = false := by
      cases hc : is.contains k
      · rfl
      · exact absurd (his k (List.contains_iff_mem.mp hc)) hk
    have e2 : is.contains k' = false := by
      cases hc : is.contains k'
      · rfl
      · exact absurd (his k' (List.contains_iff_mem.mp hc)) hk'
    rw [e1, e2]
    rfl

theorem eq_of_not_fixed {T is S : List TimeMetaId} (his : ∀ i ∈ is, i ∈ T) {k k' : TimeMetaId}
    (h : TAgree T k k') (hf : slotFixedB is S k = false) : k' = k := by
  simp only [slotFixedB, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hf
  exact h.eq_of_mem (his k (List.contains_iff_mem.mp hf.1))

theorem eqArgwise?_rel {E : List TermMetaId} {T : List TimeMetaId} {xs : List TermMetaId}
    {is : List TimeMetaId} (hxs : ∀ x ∈ xs, x ∈ E) (his : ∀ i ∈ is, i ∈ T)
    {B B' : List TermMetaId} {S : List TimeMetaId} (hB : BEqv B B') {e e' : FormulaAtom Sig}
    (he : AAgree arg E T e e') :
    Option.Rel (fun r r' => r.1 = r'.1 ∧ BEqv r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2)
      (eqArgwise? arg xs is B S e) (eqArgwise? arg xs is B' S e') := by
  cases e <;> cases e' <;> simp only [AAgree] at he
  case mEq.mEq s t s' t' =>
    rw [eqArgwise?_mEq, eqArgwise?_mEq, unfixedB_eq hxs hB he.1.1, unfixedB_eq hxs hB he.2.1]
    have hV := mem_of_mem_filter_sub hxs (fun x => !B.contains x)
    cases hs : unfixedB xs B' s' <;> cases ht : unfixedB xs B' t' <;>
      simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.and_true,
        ↓reduceIte, Bool.false_eq_true]
    · exact .some ⟨rfl, hB, rfl⟩
    · refine .some ⟨?_, hB.append_filter hxs he.2.1, rfl⟩
      rw [hB.filter_eq]
      exact he.2.2 _ (hB.filter_eq xs ▸ hV)
    · refine .some ⟨?_, hB.append_filter hxs he.1.1, rfl⟩
      rw [hB.filter_eq]
      exact he.1.2 _ (hB.filter_eq xs ▸ hV)
    · exact .none
  case tEq.tEq i j i' j' =>
    rw [eqArgwise?_tEq, eqArgwise?_tEq]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← fixed_eq his h1, ← fixed_eq his h2]
      cases hfi : slotFixedB is S i <;> cases hfj : slotFixedB is S j <;>
        simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · exact .none
      · exact .some ⟨rfl, hB, by rw [eq_of_not_fixed his h1 hfi]⟩
      · exact .some ⟨rfl, hB, by rw [eq_of_not_fixed his h2 hfj]⟩
      · exact .some ⟨rfl, hB, rfl⟩
    · rw [← fixed_eq his h1, ← fixed_eq his h2]
      cases hfi : slotFixedB is S i <;> cases hfj : slotFixedB is S j <;>
        simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · exact .none
      · exact .some ⟨rfl, hB, by rw [eq_of_not_fixed his h1 hfi]⟩
      · exact .some ⟨rfl, hB, by rw [eq_of_not_fixed his h2 hfj]⟩
      · exact .some ⟨rfl, hB, rfl⟩
  all_goals exact .some ⟨rfl, hB, rfl⟩

theorem eqsArgwisePass_rel {E : List TermMetaId} {T : List TimeMetaId} {xs : List TermMetaId}
    {is : List TimeMetaId} (hxs : ∀ x ∈ xs, x ∈ E) (his : ∀ i ∈ is, i ∈ T) :
    ∀ {es es' : List (FormulaAtom Sig)} {B B' : List TermMetaId} {S : List TimeMetaId},
      List.Forall₂ (AAgree arg E T) es es' → BEqv B B' →
      (eqsArgwisePass arg xs is es B S).1 = (eqsArgwisePass arg xs is es' B' S).1 ∧
      List.Forall₂ (AAgree arg E T) (eqsArgwisePass arg xs is es B S).2.1
        (eqsArgwisePass arg xs is es' B' S).2.1 ∧
      BEqv (eqsArgwisePass arg xs is es B S).2.2.1 (eqsArgwisePass arg xs is es' B' S).2.2.1 ∧
      (eqsArgwisePass arg xs is es B S).2.2.2 = (eqsArgwisePass arg xs is es' B' S).2.2.2
  | [], [], _, _, _, .nil, hB => ⟨rfl, .nil, hB, rfl⟩
  | e :: es, e' :: es', B, B', S, .cons he hs, hB => by
      have hr := eqArgwise?_rel (S := S) hxs his hB he
      simp only [eqsArgwisePass]
      revert hr
      generalize eqArgwise? arg xs is B S e = o
      generalize eqArgwise? arg xs is B' S e' = o'
      intro hr
      cases hr with
      | none =>
          have ih := eqsArgwisePass_rel hxs his (S := S) hs hB
          exact ⟨ih.1, .cons he ih.2.1, ih.2.2⟩
      | some hr =>
          rename_i r r'
          obtain ⟨ok, B₁, S₁⟩ := r
          obtain ⟨ok', B₁', S₁'⟩ := r'
          obtain ⟨rfl, hB₁, rfl⟩ := hr
          have ih := eqsArgwisePass_rel hxs his (S := S₁) hs hB₁
          dsimp only
          exact ⟨by rw [ih.1], ih.2⟩

theorem eqsArgwise_eq {E : List TermMetaId} {T : List TimeMetaId} {xs : List TermMetaId}
    {is : List TimeMetaId} (hxs : ∀ x ∈ xs, x ∈ E) (his : ∀ i ∈ is, i ∈ T) :
    ∀ (fuel : Nat) {es es' : List (FormulaAtom Sig)} {B B' : List TermMetaId}
      {S : List TimeMetaId}, List.Forall₂ (AAgree arg E T) es es' → BEqv B B' →
      eqsArgwise arg xs is fuel es B S = eqsArgwise arg xs is fuel es' B' S
  | 0, _, _, _, _, _, _, _ => rfl
  | fuel + 1, es, es', B, B', S, hes, hB => by
      obtain ⟨h1, h2, h3, h4⟩ := eqsArgwisePass_rel hxs his (S := S) hes hB
      simp only [eqsArgwise]
      rw [h1, h4, isEmpty_eq_of_length_eq h2.length_eq, h2.length_eq, hes.length_eq,
        eqsArgwise_eq hxs his fuel h2 h3]

theorem map_snd_eq_of_rel {E : List TermMetaId} :
    ∀ {gs gs' : List (GActionPattern Sig × TimeMetaId)}, List.Forall₂ (GRel arg E) gs gs' →
      gs.map (·.2) = gs'.map (·.2)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by rw [List.map_cons, List.map_cons, h.2, map_snd_eq_of_rel hs]

/-- **Guarded universals read alike are tested alike.** -/
theorem GuardedRel.argwiseB_eq {E : List TermMetaId} {T : List TimeMetaId} {g g' : Guarded Sig}
    (h : GuardedRel arg E T g g') (hxs : ∀ x ∈ g.xs, x ∈ E) (his : ∀ i ∈ g.is, i ∈ T) :
    g.argwiseB arg = g'.argwiseB arg := by
  have hacts := actsArgwise_rel hxs h.guards (B := []) (B' := []) fun _ => Iff.rfl
  simp only [Guarded.argwiseB]
  rw [h.xs, h.is, hacts.1, ← map_snd_eq_of_rel h.guards, h.eqs.length_eq,
    eqsArgwise_eq hxs his _ h.eqs hacts.2]

end Test

/-! ## Capture-free substitution, orientation and normal form -/

section Producers

variable {arg : Sig.FunSym → Bool}

theorem actAgree_subst {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern}
    (hE : ∀ x ∈ E, σ x = .metaVar x) (A : GActionPattern Sig)
    (hfree : ∀ y ∈ A.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) :
    ActAgree arg E A (A.subst σ) := by
  cases A with
  | Fresh p | K p | KU p => exact patAgree_subst arg hE p hfree
  | ProtoAction a args =>
      exact forall₂_map_self fun p hp => patAgree_subst arg hE p fun y hy => hfree y (by
        simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]; exact ⟨p, hp, hy⟩)

/-- **A capture-free substitution gives a formula the test reads alike**, where it fixes the bound
variables of `E` and `T` and brings none of them in. -/
theorem asim_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {E : List TermMetaId} {T : List TimeMetaId},
    (∀ x ∈ E, σ x = .metaVar x) → (∀ u ∈ T, ρ u = u) →
    (∀ y ∈ φ.freeTermMetas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) →
    (∀ j ∈ φ.freeTimeMetas, j ∉ T → ρ j ∉ T) → φ.captureFree σ ρ = true →
    ASim arg E T φ (φ.subst σ ρ)
  | .tt, _, _, _, _, _, _, _, _, _ => .tt _ _
  | .ff, _, _, _, _, _, _, _, _, _ => .ff _ _
  | .atom b a, σ, ρ, E, T, hE, hT, hM, hI, _ => by
      refine .atom b ?_
      cases a with
      | action A i =>
          exact ⟨actAgree_subst hE A fun y hy => hM y hy,
            tAgree_rename hT fun h => hI i (by simp [NNFFormula.freeTimeMetas,
              FormulaAtom.toTrace, TraceFormula.timeMetas]) h⟩
      | mEq s t =>
          have hM' : ∀ y ∈ s.metas ++ t.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas := hM
          exact ⟨patAgree_subst arg hE s fun y hy => hM' y (List.mem_append_left _ hy),
            patAgree_subst arg hE t fun y hy => hM' y (List.mem_append_right _ hy)⟩
      | tEq i j =>
          refine .inl
            ⟨tAgree_rename hT fun h => hI i ?_ h, tAgree_rename hT fun h => hI j ?_ h⟩ <;>
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
      | tLt i j =>
          refine ⟨tAgree_rename hT fun h => hI i ?_ h, tAgree_rename hT fun h => hI j ?_ h⟩ <;>
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | .and l r, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .and
        (asim_subst l hE hT (fun y hy => hM y (List.mem_append_left _ hy))
          (fun j hj => hI j (List.mem_append_left _ hj)) hc.1)
        (asim_subst r hE hT (fun y hy => hM y (List.mem_append_right _ hy))
          (fun j hj => hI j (List.mem_append_right _ hj)) hc.2)
  | .or l r, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .or
        (asim_subst l hE hT (fun y hy => hM y (List.mem_append_left _ hy))
          (fun j hj => hI j (List.mem_append_left _ hj)) hc.1)
        (asim_subst r hE hT (fun y hy => hM y (List.mem_append_right _ hy))
          (fun j hj => hI j (List.mem_append_right _ hj)) hc.2)
  | .allM s x b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine .allM s x (asim_subst b (shadowT_fix hE x) hT (fun y hy hyE x' hx' => ?_)
        (fun j hj => hI j hj) hc.2)
      have hyx : y ≠ x := fun h => hyE (h ▸ List.mem_cons_self)
      have hyE' : y ∉ E := fun h => hyE (List.mem_cons_of_mem _ h)
      unfold shadowT
      simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp hx' with rfl | hx'
      · have := (hc.1 y hy).resolve_left hyx
        simpa using this
      · exact hM y (by simp [NNFFormula.freeTermMetas, hy, hyx]) hyE' x' hx'
  | .exM s x b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine .exM s x (asim_subst b (shadowT_fix hE x) hT (fun y hy hyE x' hx' => ?_)
        (fun j hj => hI j hj) hc.2)
      have hyx : y ≠ x := fun h => hyE (h ▸ List.mem_cons_self)
      have hyE' : y ∉ E := fun h => hyE (List.mem_cons_of_mem _ h)
      unfold shadowT
      simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp hx' with rfl | hx'
      · have := (hc.1 y hy).resolve_left hyx
        simpa using this
      · exact hM y (by simp [NNFFormula.freeTermMetas, hy, hyx]) hyE' x' hx'
  | .allT i b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      refine .allT i (asim_subst b hE (shadowI_fix hT i) (fun y hy => hM y hy)
        (fun j hj hjT => ?_) hc.2)
      have hji : j ≠ i := fun h => hjT (h ▸ List.mem_cons_self)
      have hjT' : j ∉ T := fun h => hjT (List.mem_cons_of_mem _ h)
      unfold shadowI
      simp only [hji, ↓reduceIte]
      have h1 := hI j (by simp [NNFFormula.freeTimeMetas, hj, hji]) hjT'
      have h2 := (hc.1 j hj).resolve_left hji
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact h2 h
      · exact h1 h
  | .exT i b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      refine .exT i (asim_subst b hE (shadowI_fix hT i) (fun y hy => hM y hy)
        (fun j hj hjT => ?_) hc.2)
      have hji : j ≠ i := fun h => hjT (h ▸ List.mem_cons_self)
      have hjT' : j ∉ T := fun h => hjT (List.mem_cons_of_mem _ h)
      unfold shadowI
      simp only [hji, ↓reduceIte]
      have h1 := hI j (by simp [NNFFormula.freeTimeMetas, hj, hji]) hjT'
      have h2 := (hc.1 j hj).resolve_left hji
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact h2 h
      · exact h1 h

theorem asim_canonTEqAll (arg : Sig.FunSym → Bool) (E : List TermMetaId) (T : List TimeMetaId) :
    ∀ φ : NNFFormula Sig, ASim arg E T φ (canonTEqAll φ)
  | .tt => .tt _ _
  | .ff => .ff _ _
  | .atom b a => by
      cases a with
      | tEq i j =>
          simp only [canonTEqAll, canonTEq]
          split
          · exact .atom b (.inr ⟨TAgree.refl _ _, TAgree.refl _ _⟩)
          · exact .atom b (AAgree.refl _ _ _ _)
      | _ => exact .atom b (AAgree.refl _ _ _ _)
  | .and l r => .and (asim_canonTEqAll arg E T l) (asim_canonTEqAll arg E T r)
  | .or l r => .or (asim_canonTEqAll arg E T l) (asim_canonTEqAll arg E T r)
  | .allM s x b => .allM s x (asim_canonTEqAll arg (x :: E) T b)
  | .exM s x b => .exM s x (asim_canonTEqAll arg (x :: E) T b)
  | .allT i b => .allT i (asim_canonTEqAll arg E (i :: T) b)
  | .exT i b => .exT i (asim_canonTEqAll arg E (i :: T) b)

theorem actAgree_normFree (arg : Sig.FunSym → Bool) (T : GTheory Sig) (bound : List TermMetaId) :
    ∀ A : GActionPattern Sig, ActAgree arg bound A (A.normFree T bound)
  | .Fresh t | .K t | .KU t => patAgree_normFree arg T bound t
  | .ProtoAction _ _ => forall₂_map_self fun t _ => patAgree_normFree arg T bound t

/-- **An atom in normal form is read by the test as the atom is.** -/
theorem aAgree_toNormal (arg : Sig.FunSym → Bool) (T : GTheory Sig) (bound : List TermMetaId)
    (Tm : List TimeMetaId) : ∀ a : FormulaAtom Sig, AAgree arg bound Tm a (a.toNormal T bound)
  | .action G _ => ⟨actAgree_normFree arg T bound G, TAgree.refl _ _⟩
  | .mEq l r => ⟨patAgree_normFree arg T bound l, patAgree_normFree arg T bound r⟩
  | .tEq _ _ => .inl ⟨TAgree.refl _ _, TAgree.refl _ _⟩
  | .tLt _ _ => ⟨TAgree.refl _ _, TAgree.refl _ _⟩

/-- **A formula in normal form is read by the test as the formula is**: the normal form keeps a
bound variable where it stands. -/
theorem asim_toNormal (arg : Sig.FunSym → Bool) (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (Tm : List TimeMetaId),
      ASim arg bound Tm φ (φ.toNormal T bound)
  | .tt, _, _ => .tt _ _
  | .ff, _, _ => .ff _ _
  | .atom b a, bound, Tm => .atom b (aAgree_toNormal arg T bound Tm a)
  | .and l r, bound, Tm => .and (asim_toNormal arg T l bound Tm) (asim_toNormal arg T r bound Tm)
  | .or l r, bound, Tm => .or (asim_toNormal arg T l bound Tm) (asim_toNormal arg T r bound Tm)
  | .allM s x f, bound, Tm => .allM s x (asim_toNormal arg T f (x :: bound) Tm)
  | .exM s x f, bound, Tm => .exM s x (asim_toNormal arg T f (x :: bound) Tm)
  | .allT i f, bound, Tm => .allT i (asim_toNormal arg T f bound (i :: Tm))
  | .exT i f, bound, Tm => .exT i (asim_toNormal arg T f bound (i :: Tm))

/-! ## Formulas read alike are tested alike -/

theorem ASim.guardedOf_all_eq {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : ASim arg E T φ ψ) :
    (guardedOf φ).all (·.argwiseB arg) = (guardedOf ψ).all (·.argwiseB arg) := by
  have hp := ASim.peelAllAux φ [] [] (E := E) (T := T) h
  generalize hP : φ.peelAll = P at hp
  obtain ⟨X, I, B⟩ := P
  generalize hQ : ψ.peelAll = Q at hp
  obtain ⟨X', I', B'⟩ := Q
  simp only [NNFFormula.peelAll] at hP hQ
  rw [hP, hQ] at hp
  obtain ⟨hX', hI', hB⟩ := hp
  dsimp only at hX' hI' hB
  subst X' I'
  rw [guardedOf_eq φ hP, guardedOf_eq ψ hQ]
  split
  · rfl
  · have hX : ∀ x ∈ X, x ∈ X ++ E := fun x hx => List.mem_append_left _ hx
    have hI : ∀ u ∈ I, u ∈ I ++ T := fun u hu => List.mem_append_left _ hu
    have hr := gAssemble_rel hX hI (gGuards_rel hI hB.disjuncts)
      (gGuards_agree hI hB.sim.disjuncts) hB.gSplit.1 hB.gSplit.2
    revert hr
    generalize gAssemble X I (gGuards I B.disjuncts) (Search.gSplit B) = o
    generalize gAssemble X I (gGuards I B'.disjuncts) (Search.gSplit B') = o'
    intro hr
    cases hr with
    | none => rfl
    | some hr =>
        obtain ⟨hr, hxs, his⟩ := hr
        simp only [Option.all_some]
        exact hr.argwiseB_eq (by rw [hxs]; exact hX) (by rw [his]; exact hI)

/-- **Two formulas the test reads alike are tested alike**, in every part. -/
theorem ASim.guardsArgwiseIn_eq {E : List TermMetaId} {T : List TimeMetaId}
    {φ ψ : NNFFormula Sig} (h : ASim arg E T φ ψ) :
    ∀ f, guardsArgwiseIn arg f φ = guardsArgwiseIn arg f ψ := by
  induction h with
  | tt => intro f; rfl
  | ff => intro f; rfl
  | atom => intro f; rfl
  | and _ _ ihl ihr => intro f; simp only [guardsArgwiseIn, ihl, ihr]
  | or _ _ ihl ihr => intro f; simp only [guardsArgwiseIn, ihl, ihr]
  | exM _ _ _ ih => intro f; simp only [guardsArgwiseIn, ih]
  | exT _ _ ih => intro f; simp only [guardsArgwiseIn, ih]
  | allM s x hb ih =>
      intro f
      simp only [guardsArgwiseIn, ih, (ASim.allM s x hb).guardedOf_all_eq]
  | allT i hb ih =>
      intro f
      simp only [guardsArgwiseIn, ih, (ASim.allT i hb).guardedOf_all_eq]

/-- **A capture-free substitution keeps the test.** -/
theorem guardsArgwiseIn_subst {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} (hc : φ.captureFree σ ρ = true) (f : Bool) :
    guardsArgwiseIn arg f (φ.subst σ ρ) = guardsArgwiseIn arg f φ :=
  ((asim_subst φ (E := []) (T := []) nofun nofun (fun _ _ _ _ h => nomatch h)
    (fun _ _ _ h => nomatch h) hc).guardsArgwiseIn_eq f).symm

end Producers

/-! ## A renaming of the variables -/

section Rename

variable {arg : Sig.FunSym → Bool} {f : TermMetaId → TermMetaId} {g : TimeMetaId → TimeMetaId}

theorem varsArgwise_rename (hf : Function.Injective f) (V : List TermMetaId) :
    ∀ p : Sig.GTermPattern,
      varsArgwise arg (V.map f) (p.subst fun m => .metaVar (f m)) = varsArgwise arg V p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => rw [GTermPattern.subst_metaVar, varsArgwise_metaVar, varsArgwise_metaVar]
  | fresh _ | const _ => rfl
  | func fn args ih =>
      have hm := GTermPattern.metas_rename f (.func fn args : Sig.GTermPattern)
      rw [GTermPattern.subst_func] at hm
      rw [GTermPattern.subst_func, varsArgwise_func_eq, varsArgwise_func_eq, hm]
      split
      · rw [List.all_map]
        exact all_congr_of_mem fun a ha => ih a ha
      · rw [List.all_map]
        exact all_congr_of_mem fun v _ => by simp only [Function.comp_apply, contains_map hf]

theorem termArgs_rename (A : GActionPattern Sig) :
    (A.subst fun m => .metaVar (f m)).termArgs =
      A.termArgs.map (·.subst fun m => .metaVar (f m)) := by
  cases A <;> rfl

theorem filter_contains_rename (hf : Function.Injective f) (xs L : List TermMetaId) :
    (L.map f).filter (xs.map f).contains = (L.filter xs.contains).map f := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun x _ => by simp only [Function.comp_apply, contains_map hf]

theorem actsArgwise_rename (hf : Function.Injective f) (xs : List TermMetaId) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (B : List TermMetaId),
      actsArgwise arg (xs.map f) (gs.map (renameGuard f g)) (B.map f) =
        ((actsArgwise arg xs gs B).1, (actsArgwise arg xs gs B).2.map f)
  | [], _ => rfl
  | (G, i) :: gs, B => by
      have hB : B.map f ++ (G.subst fun m => .metaVar (f m)).metas.filter (xs.map f).contains =
          (B ++ G.metas.filter xs.contains).map f := by
        rw [GActionPattern.metas_rename, filter_contains_rename hf, List.map_append]
      simp only [List.map_cons, actsArgwise, renameGuard]
      rw [hB, actsArgwise_rename hf xs gs, filter_contains_map hf]
      simp only [termArgs_rename, List.all_map, Function.comp_def, varsArgwise_rename hf]

theorem unfixedB_rename (hf : Function.Injective f) (xs B : List TermMetaId)
    (p : Sig.GTermPattern) :
    unfixedB (xs.map f) (B.map f) (p.subst fun m => .metaVar (f m)) = unfixedB xs B p := by
  simp only [unfixedB, GTermPattern.metas_rename, List.any_map, Function.comp_def, contains_map hf]

theorem eqArgwise?_rename (hf : Function.Injective f) (hg : Function.Injective g)
    (xs : List TermMetaId) (is : List TimeMetaId) (B : List TermMetaId) (S : List TimeMetaId) :
    ∀ e : FormulaAtom Sig,
      eqArgwise? arg (xs.map f) (is.map g) (B.map f) (S.map g) (e.mapVars f g) =
        (eqArgwise? arg xs is B S e).map fun r => (r.1, r.2.1.map f, r.2.2.map g)
  | .mEq s t => by
      simp only [FormulaAtom.mapVars]
      rw [eqArgwise?_mEq, eqArgwise?_mEq, unfixedB_rename hf, unfixedB_rename hf]
      cases hs : unfixedB xs B s <;> cases ht : unfixedB xs B t <;>
        simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.and_true,
          ↓reduceIte, Bool.false_eq_true, Option.map_some, Option.map_none,
          filter_contains_map hf, varsArgwise_rename hf, GTermPattern.metas_rename,
          filter_contains_rename hf, List.map_append]
  | .tEq i j => by
      have hfx : ∀ k, slotFixedB (is.map g) (S.map g) (g k) = slotFixedB is S k := fun k => by
        simp only [slotFixedB, contains_map hg]
      simp only [FormulaAtom.mapVars]
      rw [eqArgwise?_tEq, eqArgwise?_tEq, hfx, hfx]
      cases hfi : slotFixedB is S i <;> cases hfj : slotFixedB is S j <;>
        simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Option.map_some, Option.map_none, List.map_cons]
  | .action _ _ => rfl
  | .tLt _ _ => rfl

theorem eqsArgwisePass_rename (hf : Function.Injective f) (hg : Function.Injective g)
    (xs : List TermMetaId) (is : List TimeMetaId) :
    ∀ (es : List (FormulaAtom Sig)) (B : List TermMetaId) (S : List TimeMetaId),
      eqsArgwisePass arg (xs.map f) (is.map g) (es.map (·.mapVars f g)) (B.map f) (S.map g) =
        ((eqsArgwisePass arg xs is es B S).1,
          (eqsArgwisePass arg xs is es B S).2.1.map (·.mapVars f g),
          (eqsArgwisePass arg xs is es B S).2.2.1.map f,
          (eqsArgwisePass arg xs is es B S).2.2.2.map g)
  | [], _, _ => rfl
  | e :: es, B, S => by
      simp only [List.map_cons, eqsArgwisePass, eqArgwise?_rename hf hg]
      cases eqArgwise? arg xs is B S e with
      | none => simp only [Option.map_none, eqsArgwisePass_rename hf hg xs is es B S, List.map_cons]
      | some r =>
          obtain ⟨ok, B', S'⟩ := r
          simp only [Option.map_some, eqsArgwisePass_rename hf hg xs is es B' S']

theorem eqsArgwise_rename (hf : Function.Injective f) (hg : Function.Injective g)
    (xs : List TermMetaId) (is : List TimeMetaId) :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (B : List TermMetaId) (S : List TimeMetaId),
      eqsArgwise arg (xs.map f) (is.map g) fuel (es.map (·.mapVars f g)) (B.map f) (S.map g) =
        eqsArgwise arg xs is fuel es B S
  | 0, _, _, _ => rfl
  | fuel + 1, es, B, S => by
      simp only [eqsArgwise, eqsArgwisePass_rename hf hg, List.isEmpty_map, List.length_map,
        eqsArgwise_rename hf hg xs is fuel]

/-- **A renaming by injective maps keeps the test of a guarded universal.** -/
theorem argwiseB_rename (hf : Function.Injective f) (hg : Function.Injective g) (G : Guarded Sig) :
    (G.mapVars f g).argwiseB arg = G.argwiseB arg := by
  have h0 := actsArgwise_rename (arg := arg) (g := g) hf G.xs G.guards []
  simp only [List.map_nil] at h0
  have hS : (G.guards.map (renameGuard f g)).map (·.2) = (G.guards.map (·.2)).map g := by
    simp only [List.map_map]
    rfl
  simp only [Guarded.argwiseB, Guarded.mapVars]
  rw [h0, hS, List.length_map, eqsArgwise_rename hf hg]

theorem guardedOf_all_mapVars (hf : Function.Injective f) (hg : Function.Injective g)
    (φ : NNFFormula Sig) :
    (guardedOf (φ.mapVars f g)).all (·.argwiseB arg) = (guardedOf φ).all (·.argwiseB arg) := by
  rw [guardedOf_mapVars hf hg]
  cases guardedOf φ with
  | none => rfl
  | some G => simp only [Option.map_some, Option.all_some, argwiseB_rename hf hg]

/-- **A renaming by injective maps keeps the test, in every part.** -/
theorem guardsArgwiseIn_mapVars (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ (b : Bool) (φ : NNFFormula Sig),
      guardsArgwiseIn arg b (φ.mapVars f g) = guardsArgwiseIn arg b φ
  | _, .tt | _, .ff | _, .atom _ _ => rfl
  | _, .and l r | _, .or l r => by
      simp only [NNFFormula.mapVars, guardsArgwiseIn, guardsArgwiseIn_mapVars hf hg _ l,
        guardsArgwiseIn_mapVars hf hg _ r]
  | _, .exM _ _ b | _, .exT _ b => by
      simp only [NNFFormula.mapVars, guardsArgwiseIn, guardsArgwiseIn_mapVars hf hg _ b]
  | p, .allM s x b => by
      have := guardedOf_all_mapVars (arg := arg) hf hg (.allM s x b)
      simp only [NNFFormula.mapVars] at this
      simp only [NNFFormula.mapVars, guardsArgwiseIn, guardsArgwiseIn_mapVars hf hg _ b, this]
  | p, .allT i b => by
      have := guardedOf_all_mapVars (arg := arg) hf hg (.allT i b)
      simp only [NNFFormula.mapVars] at this
      simp only [NNFFormula.mapVars, guardsArgwiseIn, guardsArgwiseIn_mapVars hf hg _ b, this]

end Rename

/-- **Substitution with the binders renamed apart keeps the test.** -/
theorem guardsArgwiseIn_substApart {arg : Sig.FunSym → Bool} (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig) (b : Bool) :
    guardsArgwiseIn arg b (φ.substApart σ ρ) = guardsArgwiseIn arg b φ := by
  obtain ⟨f, g, τ, ρ', hf, hg, he, hc, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he, guardsArgwiseIn_subst hc, guardsArgwiseIn_mapVars hf hg]

/-! ## The residual of an instance -/

section Residual

variable {arg : Sig.FunSym → Bool}

theorem guardsArgwiseIn_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, guardsArgwiseIn arg false d = true) →
      guardsArgwiseIn arg false (orList ds) = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, guardsArgwiseIn, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        guardsArgwiseIn_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem guardsArgwiseIn_of_mem_disjuncts :
    ∀ (B : NNFFormula Sig), guardsArgwiseIn arg false B = true → ∀ d ∈ B.disjuncts,
      guardsArgwiseIn arg false d = true
  | .or l r, h, d, hd => by
      simp only [guardsArgwiseIn, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact guardsArgwiseIn_of_mem_disjuncts l h.1 d hd
      · exact guardsArgwiseIn_of_mem_disjuncts r h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

/-- The flag of `guardsArgwiseIn` matters at universals only. -/
theorem guardsArgwiseIn_true_eq {B : NNFFormula Sig}
    (hM : ∀ s x b, B ≠ .allM s x b) (hT : ∀ i b, B ≠ .allT i b) :
    guardsArgwiseIn arg true B = guardsArgwiseIn arg false B := by
  cases B with
  | allM s x b => exact absurd rfl (hM s x b)
  | allT i b => exact absurd rfl (hT i b)
  | _ => rfl

theorem peelAllAux_guardsArgwiseIn : ∀ (φ : NNFFormula Sig) (X0 : List TermMetaId)
    (I0 : List TimeMetaId) (f : Bool), guardsArgwiseIn arg f φ = true →
    guardsArgwiseIn arg true (φ.peelAllAux X0 I0).2.2 = true ∨ (φ.peelAllAux X0 I0).2.2 = φ
  | .allM s x b, X0, I0, f, h => by
      cases s with
      | msg =>
          simp only [guardsArgwiseIn, Bool.and_eq_true] at h
          rcases peelAllAux_guardsArgwiseIn b (x :: X0) I0 true h.2 with h' | h'
          · exact .inl h'
          · left; show guardsArgwiseIn arg true (b.peelAllAux (x :: X0) I0).2.2 = true
            rw [h']; exact h.2
      | fresh | pub => exact .inr rfl
  | .allT i b, X0, I0, f, h => by
      simp only [guardsArgwiseIn, Bool.and_eq_true] at h
      rcases peelAllAux_guardsArgwiseIn b X0 (i :: I0) true h.2 with h' | h'
      · exact .inl h'
      · left; show guardsArgwiseIn arg true (b.peelAllAux X0 (i :: I0)).2.2 = true
        rw [h']; exact h.2
  | .tt, _, _, _, _ | .ff, _, _, _, _ | .atom _ _, _, _, _, _ | .and _ _, _, _, _, _
  | .or _ _, _, _, _, _ | .exM _ _ _, _, _, _, _ | .exT _ _, _, _, _, _ => .inr rfl

/-- **Every disjunct of the body of a formula whose universals are decided and tested has its
universals tested**: the body the check peels is no universal, so the flag of its prefix does not
matter; a prefix that ends at a universal of another sort is no guarded universal, which the check
does not decide. -/
theorem guardsArgwiseIn_of_mem_peel_disjuncts {φ : NNFFormula Sig}
    (h : guardsArgwiseIn arg false φ = true) (hu : universalsDecided false φ = true) :
    ∀ d ∈ φ.peelAll.2.2.disjuncts, guardsArgwiseIn arg false d = true := by
  have hnot := peelAllAux_body_not_msg φ [] []
  rcases peelAllAux_guardsArgwiseIn φ [] [] false h with hB | hB
  · apply guardsArgwiseIn_of_mem_disjuncts
    generalize hP : φ.peelAll = P at hnot hB
    obtain ⟨X, I, B⟩ := P
    simp only [NNFFormula.peelAll] at hP
    rw [hP] at hnot hB
    simp only at hnot hB ⊢
    cases B with
    | allM s x b =>
        cases s with
        | msg => exact absurd rfl (hnot.1 x b)
        | fresh | pub =>
            exfalso
            cases φ with
            | allM s' x' b' =>
                simp only [universalsDecided, Bool.false_or, Bool.and_eq_true] at hu
                rw [universalDecided_of_body_allM hP] at hu
                exact absurd hu.1 (by simp)
            | allT i' b' =>
                simp only [universalsDecided, Bool.false_or, Bool.and_eq_true] at hu
                rw [universalDecided_of_body_allM hP] at hu
                exact absurd hu.1 (by simp)
            | _ => simp [NNFFormula.peelAllAux] at hP
    | allT i b => exact absurd rfl (hnot.2 i b)
    | _ =>
        rw [← guardsArgwiseIn_true_eq (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)]
        exact hB
  · rw [show φ.peelAll.2.2 = φ from hB]
    exact guardsArgwiseIn_of_mem_disjuncts φ h

/-- **The residual of an instance of a formula whose universals are decided and tested has them
decided and tested**: a disjunction of instances of disjuncts of its body, with their binders
renamed apart where one would capture. -/
theorem instantiateE_guardsArgwiseIn {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig} {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (hφ : guardsArgwiseIn arg false φ = true) (hu : universalsDecided false φ = true) :
    guardsArgwiseIn arg false ψ = true := by
  unfold instantiateE at h
  cases h
  refine guardsArgwiseIn_orList _ fun d hd => ?_
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp]
  rw [← (asim_canonTEqAll arg [] [] _).guardsArgwiseIn_eq, guardsArgwiseIn_substApart]
  exact guardsArgwiseIn_of_mem_peel_disjuncts hφ hu d₀ (List.mem_filter.mp hd₀).1

end Residual

/-! ## The invariant -/

/-- **The test the invariant asks of a formula**: every universal binds its binders at
argument-wise positions of its guards (`guardsArgwiseIn`), and the check decides every universal
(`universalsDecided`), which the residual of an instance rests on. -/
def argwiseOK (arg : Sig.FunSym → Bool) (φ : NNFFormula Sig) : Bool :=
  guardsArgwiseIn arg false φ && universalsDecided false φ

/-- **Every universal of `X` binds its binders at argument-wise positions of its guards**, the
argument-wise symbols being the carrier's (`argwiseGate`), in every formula and every part of
it. -/
def GuardsArgwiseIn (T : GTheory Sig) (X : Ctx Sig) : Prop :=
  ∀ φ, Constraint.formula φ ∈ X → guardsArgwiseIn (argwiseGate T) false φ = true

/-- **A seed that passes the scope's check binds its binders at argument-wise positions.** -/
theorem guardsArgwiseIn_of_seed {T : GTheory Sig} {ctx : Ctx Sig}
    (h : ctx.guardsArgwiseB T = true) : GuardsArgwiseIn T ctx :=
  fun _ hφ => List.all_eq_true.mp h _ hφ

/-- **The invariant**: a formula is good where it passes `argwiseOK` at the carrier's
argument-wise symbols.  It constrains formulas. -/
def guardsArgwiseInv (T : GTheory Sig) : LocalInv Sig :=
  .ofFormulas (argwiseOK (argwiseGate T)) fun _ _ => rfl

theorem holds_guardsArgwiseInv {T : GTheory Sig} {ctx : Ctx Sig} :
    (guardsArgwiseInv T).Holds ctx ↔ GuardsArgwiseIn T ctx ∧ GuardedIn ctx := by
  constructor
  · intro h
    refine ⟨fun φ hφ => ?_, fun c hc => ?_⟩
    · have := h _ hφ φ rfl
      simp only [argwiseOK, Bool.and_eq_true] at this
      exact this.1
    · cases c with
      | formula φ =>
          have := h _ hc φ rfl
          simp only [argwiseOK, Bool.and_eq_true] at this
          exact this.2
      | _ => rfl
  · rintro ⟨h1, h2⟩ _ hc φ rfl
    exact Bool.and_eq_true_iff.mpr ⟨h1 φ hc, h2 _ hc⟩

theorem argwiseOK_subst {arg : Sig.FunSym → Bool} {φ : NNFFormula Sig}
    {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    (hcf : φ.captureFree σ ρ = true) (h : argwiseOK arg φ = true) :
    argwiseOK arg (φ.subst σ ρ) = true := by
  simp only [argwiseOK, Bool.and_eq_true] at h ⊢
  exact ⟨(guardsArgwiseIn_subst hcf false).trans h.1, (universalsDecided_subst hcf false).trans h.2⟩

/-- **Every piece keeps the invariant**: a conjunct or a disjunct of a formula that passes the
test passes it, and so does the body of an existential, through a capture-free substitution, and
the residual of an instance; a case of a graph source renames a leaf that keeps it. -/
theorem guardsArgwise_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (ht : (guardsArgwiseInv registry.theory).OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources (guardsArgwiseInv registry.theory) :=
  LocalInv.ofFormulas_keeps registry
    (fun hp h => by
      cases hp <;> simp only [argwiseOK, guardsArgwiseIn, universalsDecided, Bool.and_eq_true]
        at h ⊢ <;> first | exact ⟨h.1.1, h.2.1⟩ | exact ⟨h.1.2, h.2.2⟩)
    (fun h => by simpa only [argwiseOK, guardsArgwiseIn, universalsDecided] using h)
    (fun h => by simpa only [argwiseOK, guardsArgwiseIn, universalsDecided] using h)
    argwiseOK_subst
    (fun hψ h => by
      simp only [argwiseOK, Bool.and_eq_true] at h ⊢
      exact ⟨instantiateE_guardsArgwiseIn hψ h.1 h.2, instantiateE_universalsDecided hψ h.2⟩)
    ht

/-- **The substitution of a definition keeps the invariant**, for every carrier: it substitutes
into a formula only where that is capture-free (`argwiseOK_subst`). -/
theorem guardsArgwise_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (guardsArgwiseInv registry.theory).RewritesWhere registry (shapeInv ShapeTest.scope) :=
  LocalInv.ofFormulas_rewritesWhere registry argwiseOK_subst

/-- **The invariant is kept respelled**: a formula in normal form is read by the test as the
formula is (`asim_toNormal`), and by the check (`sim_toNormal`). -/
theorem guardsArgwise_respells (T : GTheory Sig) : (guardsArgwiseInv T).Respells T :=
  LocalInv.ofFormulas_respells fun φ h => by
    simp only [argwiseOK, Bool.and_eq_true] at h ⊢
    rw [← (asim_toNormal (argwiseGate T) T φ [] []).guardsArgwiseIn_eq,
      ← (sim_toNormal T φ [] []).universalsDecided_eq]
    exact h

/-- **A guarded universal of a context that keeps the invariant binds its binders at
argument-wise positions of its guards**, the context read with its expansion (`readCtx`), which
adds orderings only. -/
theorem argwiseB_of_guardsArgwiseIn {T : GTheory Sig} {X : Ctx Sig} (h : GuardsArgwiseIn T X)
    {ψ : NNFFormula Sig} (hψ : Constraint.formula ψ ∈ readCtx X) {g : Guarded Sig}
    (hg : guardedOf ψ = some g) : g.argwiseB (argwiseGate T) = true := by
  have hX : Constraint.formula ψ ∈ X := by
    rcases Ctx.mem_expand hψ with hX | ⟨s, k, t, l, -, he⟩
    · exact hX
    · simp only [Constraint.ltIdx, Constraint.formula.injEq] at he
      subst he
      simp [guardedOf, NNFFormula.peelAll, NNFFormula.peelAllAux] at hg
  have hd := h ψ hX
  cases ψ with
  | allM s x b =>
      simp only [guardsArgwiseIn, Bool.false_or, Bool.and_eq_true, hg, Option.all_some] at hd
      exact hd.1
  | allT i b =>
      simp only [guardsArgwiseIn, Bool.false_or, Bool.and_eq_true, hg, Option.all_some] at hd
      exact hd.1
  | _ => simp [guardedOf, NNFFormula.peelAll, NNFFormula.peelAllAux] at hg

end Tamalean.Metatheory.Refutation.Search
