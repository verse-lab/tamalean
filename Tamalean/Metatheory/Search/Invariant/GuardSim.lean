module

public import Tamalean.Engine.Search.Reachable
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
public import Mathlib.Data.Finset.Basic

/-!
# What the check reads of a universal survives a capture-free substitution

Whether a universal is one the check decides (`universalDecided`) reads, of its body: which of
its own binders each action guard and each equation mentions, which bound slot each guard is
at, and of which kind each guard's action is (`guardedOf`); or, for an adjacency statement, its
shape (`SolvedForm.isAdjacency`).  Two formulas of one skeleton whose atoms agree on all of that
(`Sim`) are decided alike (`Sim.universalsDecided_eq`).  A capture-free substitution
(`NNFFormula.captureFree`) and the canonical orientation of time equalities (`canonTEqAll`) give
such formulas (`InstanceSim.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The pieces of `guardedOf` -/

/-- The guard a disjunct is, at the bound slots `is`. -/
@[expose] def gGuard (is : List TimeMetaId) : NNFFormula Sig → Option (GActionPattern Sig × TimeMetaId)
  | .atom false (.action G i) => if is.contains i then some (G, i) else none
  | _ => none

/-- The guards among the disjuncts `ds`, at the bound slots `is`. -/
@[expose] def gGuards (is : List TimeMetaId) (ds : List (NNFFormula Sig)) :
    List (GActionPattern Sig × TimeMetaId) :=
  ds.filterMap (gGuard is)

/-- The antecedent and the rest of a body. -/
@[expose] def gSplit : NNFFormula Sig → List (NNFFormula Sig) × List (NNFFormula Sig)
  | .or l r => (l.disjuncts, r.disjuncts)
  | d => ([d], [])

/-- The rest of `guardedOf`, from its binders, guards and the split of its body. -/
@[expose] def gAssemble (xs : List TermMetaId) (is : List TimeMetaId)
    (guards : List (GActionPattern Sig × TimeMetaId))
    (sp : List (NNFFormula Sig) × List (NNFFormula Sig)) : Option (Guarded Sig) :=
  let (ante, rest) := sp
  let ugM := xs.filter fun x => !guards.any fun (G, _) => G.metas.contains x
  let ugT := is.filter fun i => !guards.any fun (_, j) => j == i
  let anteEqs := ante.filterMap negEqAtom?
  let (ugM, ugT) := unguardedAfterEqs ugM ugT anteEqs
  let (restEqs, ugM, ugT) := bindingEqs ugM ugT (rest.filterMap negEqAtom?)
  let eqs := anteEqs ++ restEqs
  if guards.isEmpty && eqs.isEmpty then none
  else if ugM.isEmpty && ugT.isEmpty then some ⟨xs, is, guards, eqs⟩ else none

theorem guardedOf_eq (φ : NNFFormula Sig) {xs : List TermMetaId} {is : List TimeMetaId}
    {body : NNFFormula Sig} (hp : φ.peelAll = (xs, is, body)) :
    guardedOf φ = if xs.isEmpty && is.isEmpty then none
      else gAssemble xs is (gGuards is body.disjuncts) (gSplit body) := by
  unfold guardedOf
  rw [hp]
  rfl

/-! ## Formulas of one skeleton whose atoms agree on the bound variables -/

/-- The lists agree on the elements of `E`: each is in both or in neither. -/
@[expose] def ListAgree {α : Type} (E L L' : List α) : Prop := ∀ u ∈ E, u ∈ L ↔ u ∈ L'

/-- The slots agree on the bound slots `T`: one of them is a bound slot exactly when the other
is, and then they are equal. -/
@[expose] def TAgree (T : List TimeMetaId) (i i' : TimeMetaId) : Prop := ∀ u ∈ T, u = i ↔ u = i'

/-- The kind of an action that a guard's universal is decided by: no built-in `Fresh`. -/
@[expose] def guardKind : GActionPattern Sig → Bool
  | .Fresh _ => false
  | _ => true

/-- **Two atoms agree on the bound variables `E` and the bound slots `T`**: of one constructor,
the actions of one kind, their patterns mentioning the same bound variables, their slots the
same bound slots; a time equality possibly turned round. -/
@[expose] def AtomAgree (E : List TermMetaId) (T : List TimeMetaId) : FormulaAtom Sig → FormulaAtom Sig → Prop
  | .action G i, .action G' i' =>
      guardKind G = guardKind G' ∧ ListAgree E G.metas G'.metas ∧ TAgree T i i'
  | .mEq s t, .mEq s' t' => ListAgree E s.metas s'.metas ∧ ListAgree E t.metas t'.metas
  | .tEq i j, .tEq i' j' =>
      (TAgree T i i' ∧ TAgree T j j') ∨ (TAgree T i j' ∧ TAgree T j i')
  | .tLt i j, .tLt i' j' => TAgree T i i' ∧ TAgree T j j'
  | _, _ => False

/-- **Two formulas of one skeleton whose atoms agree on the bound variables**, those of `E` and
`T` and those bound on the way to the atom. -/
inductive Sim : List TermMetaId → List TimeMetaId → NNFFormula Sig → NNFFormula Sig → Prop
  | tt (E T) : Sim E T .tt .tt
  | ff (E T) : Sim E T .ff .ff
  | atom {E T} (b : Bool) {a a' : FormulaAtom Sig} : AtomAgree E T a a' →
      Sim E T (.atom b a) (.atom b a')
  | and {E T} {l l' r r' : NNFFormula Sig} : Sim E T l l' → Sim E T r r' →
      Sim E T (.and l r) (.and l' r')
  | or {E T} {l l' r r' : NNFFormula Sig} : Sim E T l l' → Sim E T r r' →
      Sim E T (.or l r) (.or l' r')
  | allM {E T} (s : VarSort) (x : TermMetaId) {b b' : NNFFormula Sig} : Sim (x :: E) T b b' →
      Sim E T (.allM s x b) (.allM s x b')
  | exM {E T} (s : VarSort) (x : TermMetaId) {b b' : NNFFormula Sig} : Sim (x :: E) T b b' →
      Sim E T (.exM s x b) (.exM s x b')
  | allT {E T} (i : TimeMetaId) {b b' : NNFFormula Sig} : Sim E (i :: T) b b' →
      Sim E T (.allT i b) (.allT i b')
  | exT {E T} (i : TimeMetaId) {b b' : NNFFormula Sig} : Sim E (i :: T) b b' →
      Sim E T (.exT i b) (.exT i b')

theorem TAgree.eq_of_mem {T : List TimeMetaId} {i i' : TimeMetaId} (h : TAgree T i i')
    (hi : i ∈ T) : i' = i :=
  ((h i hi).mp rfl).symm

theorem TAgree.eq_of_mem' {T : List TimeMetaId} {i i' : TimeMetaId} (h : TAgree T i i')
    (hi : i' ∈ T) : i = i' :=
  ((h i' hi).mpr rfl).symm

theorem TAgree.mem_iff {T I : List TimeMetaId} {i i' : TimeMetaId} (h : TAgree T i i')
    (hI : ∀ u ∈ I, u ∈ T) : i ∈ I ↔ i' ∈ I := by
  constructor
  · intro hi; rwa [h.eq_of_mem (hI i hi)]
  · intro hi; rwa [h.eq_of_mem' (hI i' hi)]

theorem Sim.disjuncts {E : List TermMetaId} {T : List TimeMetaId} {B B' : NNFFormula Sig}
    (h : Sim E T B B') : List.Forall₂ (Sim E T) B.disjuncts B'.disjuncts := by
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

theorem Sim.gSplit {E : List TermMetaId} {T : List TimeMetaId} {B B' : NNFFormula Sig}
    (h : Sim E T B B') :
    List.Forall₂ (Sim E T) (Search.gSplit B).1 (Search.gSplit B').1 ∧
      List.Forall₂ (Sim E T) (Search.gSplit B).2 (Search.gSplit B').2 := by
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

/-- Two guards that agree: of one kind, mentioning the same bound variables, at the same bound
slot. -/
def GuardAgree (E : List TermMetaId) (T : List TimeMetaId)
    (g g' : GActionPattern Sig × TimeMetaId) : Prop :=
  guardKind g.1 = guardKind g'.1 ∧ ListAgree E g.1.metas g'.1.metas ∧ TAgree T g.2 g'.2

theorem gGuard_agree {E : List TermMetaId} {T I : List TimeMetaId} (hI : ∀ u ∈ I, u ∈ T)
    {d d' : NNFFormula Sig} (h : Sim E T d d') :
    (gGuard I d = none ∧ gGuard I d' = none) ∨
      ∃ g g', gGuard I d = some g ∧ gGuard I d' = some g' ∧ GuardAgree E T g g' := by
  cases h with
  | atom b ha =>
      rename_i a a'
      cases b with
      | true => exact .inl ⟨rfl, rfl⟩
      | false =>
          cases a <;> cases a' <;> simp only [AtomAgree] at ha <;> first
            | exact .inl ⟨rfl, rfl⟩
            | (rename_i G i G' i'
               have hmem := ha.2.2.mem_iff hI
               by_cases hi : i ∈ I
               · exact .inr
                   ⟨(G, i), (G', i'), by simp [gGuard, hi], by simp [gGuard, hmem.mp hi], ha⟩
               · have hi' : i' ∉ I := fun h => hi (hmem.mpr h)
                 exact .inl ⟨by simp [gGuard, hi], by simp [gGuard, hi']⟩)
  | _ => exact .inl ⟨rfl, rfl⟩

theorem gGuards_agree {E : List TermMetaId} {T I : List TimeMetaId} (hI : ∀ u ∈ I, u ∈ T)
    {ds ds' : List (NNFFormula Sig)} (h : List.Forall₂ (Sim E T) ds ds') :
    List.Forall₂ (GuardAgree E T) (gGuards I ds) (gGuards I ds') := by
  induction h with
  | nil => exact .nil
  | @cons d d' ds ds' hd _ ih =>
      simp only [gGuards, List.filterMap_cons] at ih ⊢
      rcases gGuard_agree hI hd with ⟨h1, h2⟩ | ⟨g, g', h1, h2, hg⟩
      · rw [h1, h2]; exact ih
      · rw [h1, h2]; exact .cons hg ih

/-! ## Binders left unguarded -/

/-- Two pairs of lists agree on `E`, possibly turned round. -/
def PairAgree {α : Type} (E : List α) (p p' : List α × List α) : Prop :=
  (ListAgree E p.1 p'.1 ∧ ListAgree E p.2 p'.2) ∨ (ListAgree E p.1 p'.2 ∧ ListAgree E p.2 p'.1)

theorem any_contains_eq {α : Type} [DecidableEq α] {E ug L L' : List α}
    (hug : ∀ u ∈ ug, u ∈ E) (h : ListAgree E L L') :
    L.any ug.contains = L'.any ug.contains := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨v, hv, hvu⟩; exact ⟨v, (h v (hug v hvu)).mp hv, hvu⟩
  · rintro ⟨v, hv, hvu⟩; exact ⟨v, (h v (hug v hvu)).mpr hv, hvu⟩

theorem filter_contains_eq {α : Type} [DecidableEq α] {E ug L L' : List α}
    (hug : ∀ u ∈ ug, u ∈ E) (h : ListAgree E L L') :
    ug.filter (!L.contains ·) = ug.filter (!L'.contains ·) := by
  apply List.filter_congr
  intro u hu
  have := h u (hug u hu)
  by_cases h1 : u ∈ L
  · simp [h1, this.mp h1]
  · have h2 : u ∉ L' := fun h2 => h1 (this.mpr h2)
    simp [h1, h2]

/-- One step of `remainingUnguarded`. -/
@[expose] def ruStep {α : Type} [BEq α] (ug : List α) (st : List α × List α) : List α :=
  let covered := fun (vs : List α) => !vs.any ug.contains
  if covered st.1 then ug.filter (!st.2.contains ·)
  else if covered st.2 then ug.filter (!st.1.contains ·)
  else ug

theorem remainingUnguarded_cons {α : Type} [BEq α] (ug : List α) (st : List α × List α)
    (ps : List (List α × List α)) :
    remainingUnguarded ug (st :: ps) = remainingUnguarded (ruStep ug st) ps := rfl

theorem filter_contains_of_disjoint {α : Type} [DecidableEq α] {ug L : List α}
    (h : (!L.any ug.contains) = true) : ug.filter (!L.contains ·) = ug := by
  apply List.filter_eq_self.mpr
  intro u hu
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false,
    List.contains_iff_mem] at h
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
  cases hc : L.contains u
  · rfl
  · exact absurd (by simpa using hu) (h u (by simpa using hc))

/-- A step of `remainingUnguarded` reads its pair either way round. -/
theorem ruStep_swap {α : Type} [DecidableEq α] (ug : List α) (s t : List α) :
    ruStep ug (s, t) = ruStep ug (t, s) := by
  simp only [ruStep]
  by_cases hs : (!s.any ug.contains) = true <;> by_cases ht : (!t.any ug.contains) = true <;>
    simp only [hs, ht, ↓reduceIte, Bool.false_eq_true]
  rw [filter_contains_of_disjoint hs, filter_contains_of_disjoint ht]

theorem ruStep_eq {α : Type} [DecidableEq α] {E ug : List α} (hug : ∀ u ∈ ug, u ∈ E)
    {p p' : List α × List α} (h : PairAgree E p p') : ruStep ug p = ruStep ug p' := by
  have key : ∀ (s t s' t' : List α), ListAgree E s s' → ListAgree E t t' →
      ruStep ug (s, t) = ruStep ug (s', t') := by
    intro s t s' t' hs ht
    simp only [ruStep, any_contains_eq hug hs, any_contains_eq hug ht,
      filter_contains_eq hug hs, filter_contains_eq hug ht]
  obtain ⟨s, t⟩ := p
  obtain ⟨s', t'⟩ := p'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key _ _ _ _ h1 h2
  · rw [key _ _ _ _ h1 h2]; exact ruStep_swap _ _ _

theorem ruStep_sub {α : Type} [BEq α] (ug : List α) (st : List α × List α) :
    ∀ u ∈ ruStep ug st, u ∈ ug := by
  intro u hu
  simp only [ruStep] at hu
  split at hu
  · exact (List.mem_filter.mp hu).1
  · split at hu
    · exact (List.mem_filter.mp hu).1
    · exact hu

theorem remainingUnguarded_sub {α : Type} [BEq α] :
    ∀ (ug : List α) (ps : List (List α × List α)), ∀ u ∈ remainingUnguarded ug ps, u ∈ ug
  | _, [] => fun _ h => h
  | ug, st :: ps => fun u hu =>
      ruStep_sub ug st u (remainingUnguarded_sub (ruStep ug st) ps u hu)

theorem remainingUnguarded_eq {α : Type} [DecidableEq α] {E : List α} :
    ∀ {ug : List α} {ps ps' : List (List α × List α)}, (∀ u ∈ ug, u ∈ E) →
      List.Forall₂ (PairAgree E) ps ps' → remainingUnguarded ug ps = remainingUnguarded ug ps'
  | _, [], [], _, .nil => rfl
  | ug, _ :: _, _ :: _, hug, .cons h hs => by
      rw [remainingUnguarded_cons, remainingUnguarded_cons, ruStep_eq hug h]
      exact remainingUnguarded_eq (fun u hu => hug u (ruStep_sub _ _ u hu)) hs

/-- The term pairs of equation atoms, as `unguardedAfterEqs` reads them. -/
@[expose] def mPairs (eqs : List (FormulaAtom Sig)) : List (List TermMetaId × List TermMetaId) :=
  eqs.filterMap fun e => match e with
    | .mEq s t => some (s.metas, t.metas)
    | _ => none

/-- The slot pairs of equation atoms, as `unguardedAfterEqs` reads them. -/
@[expose] def tPairs (eqs : List (FormulaAtom Sig)) : List (List TimeMetaId × List TimeMetaId) :=
  eqs.filterMap fun e => match e with
    | .tEq i j => some ([i], [j])
    | _ => none

theorem unguardedAfterEqs_eq' (ugM : List TermMetaId) (ugT : List TimeMetaId)
    (eqs : List (FormulaAtom Sig)) :
    unguardedAfterEqs ugM ugT eqs = (remainingUnguarded ugM (mPairs eqs),
      remainingUnguarded ugT (tPairs eqs)) := rfl

theorem listAgree_singleton {T : List TimeMetaId} {i i' : TimeMetaId} (h : TAgree T i i') :
    ListAgree T [i] [i'] := fun u hu => by simpa using h u hu

theorem mPairs_agree {E : List TermMetaId} {T : List TimeMetaId} :
    ∀ {eqs eqs' : List (FormulaAtom Sig)}, List.Forall₂ (AtomAgree E T) eqs eqs' →
      List.Forall₂ (PairAgree E) (mPairs eqs) (mPairs eqs')
  | [], [], .nil => .nil
  | a :: as, a' :: as', .cons h hs => by
      have ih := mPairs_agree hs
      simp only [mPairs, List.filterMap_cons] at ih ⊢
      cases a <;> cases a' <;> simp only [AtomAgree] at h <;> first
        | exact ih
        | exact .cons (.inl h) ih

theorem tPairs_agree {E : List TermMetaId} {T : List TimeMetaId} :
    ∀ {eqs eqs' : List (FormulaAtom Sig)}, List.Forall₂ (AtomAgree E T) eqs eqs' →
      List.Forall₂ (PairAgree T) (tPairs eqs) (tPairs eqs')
  | [], [], .nil => .nil
  | a :: as, a' :: as', .cons h hs => by
      have ih := tPairs_agree hs
      simp only [tPairs, List.filterMap_cons] at ih ⊢
      cases a <;> cases a' <;> simp only [AtomAgree] at h <;> first
        | exact ih
        | (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
           · exact .cons (.inl ⟨listAgree_singleton h1, listAgree_singleton h2⟩) ih
           · exact .cons (.inr ⟨listAgree_singleton h1, listAgree_singleton h2⟩) ih)

theorem unguardedAfterEqs_agree {E : List TermMetaId} {T : List TimeMetaId}
    {ugM : List TermMetaId} {ugT : List TimeMetaId} (hM : ∀ u ∈ ugM, u ∈ E)
    (hT : ∀ u ∈ ugT, u ∈ T) {eqs eqs' : List (FormulaAtom Sig)}
    (h : List.Forall₂ (AtomAgree E T) eqs eqs') :
    unguardedAfterEqs ugM ugT eqs = unguardedAfterEqs ugM ugT eqs' := by
  rw [unguardedAfterEqs_eq', unguardedAfterEqs_eq',
    remainingUnguarded_eq hM (mPairs_agree h), remainingUnguarded_eq hT (tPairs_agree h)]

theorem unguardedAfterEqs_sub (ugM : List TermMetaId) (ugT : List TimeMetaId)
    (eqs : List (FormulaAtom Sig)) :
    (∀ u ∈ (unguardedAfterEqs ugM ugT eqs).1, u ∈ ugM) ∧
      ∀ u ∈ (unguardedAfterEqs ugM ugT eqs).2, u ∈ ugT := by
  rw [unguardedAfterEqs_eq']
  exact ⟨remainingUnguarded_sub _ _, remainingUnguarded_sub _ _⟩

theorem bindingEqs_agree {E : List TermMetaId} {T : List TimeMetaId} :
    ∀ {ugM : List TermMetaId} {ugT : List TimeMetaId} {eqs eqs' : List (FormulaAtom Sig)},
      (∀ u ∈ ugM, u ∈ E) → (∀ u ∈ ugT, u ∈ T) → List.Forall₂ (AtomAgree E T) eqs eqs' →
      (bindingEqs ugM ugT eqs).2 = (bindingEqs ugM ugT eqs').2 ∧
        (bindingEqs ugM ugT eqs).1.length = (bindingEqs ugM ugT eqs').1.length
  | _, _, [], [], _, _, .nil => ⟨rfl, rfl⟩
  | ugM, ugT, e :: es, e' :: es', hM, hT, .cons h hs => by
      have hU := unguardedAfterEqs_agree (eqs := [e]) (eqs' := [e']) hM hT (.cons h .nil)
      have hsub := unguardedAfterEqs_sub ugM ugT [e]
      simp only [bindingEqs, ← hU]
      split
      · exact ⟨(bindingEqs_agree (fun u hu => hM u (hsub.1 u hu))
            (fun u hu => hT u (hsub.2 u hu)) hs).1,
          by simp only [List.length_cons, (bindingEqs_agree (fun u hu => hM u (hsub.1 u hu))
            (fun u hu => hT u (hsub.2 u hu)) hs).2]⟩
      · exact bindingEqs_agree hM hT hs

/-! ## `guardedOf` on two formulas of one skeleton -/

theorem ugM_eq {E : List TermMetaId} {T : List TimeMetaId} {X : List TermMetaId}
    (hX : ∀ x ∈ X, x ∈ E) {gs gs' : List (GActionPattern Sig × TimeMetaId)}
    (h : List.Forall₂ (GuardAgree E T) gs gs') :
    X.filter (fun x => !gs.any fun (G, _) => G.metas.contains x) =
      X.filter (fun x => !gs'.any fun (G, _) => G.metas.contains x) := by
  apply List.filter_congr
  intro x hx
  congr 1
  induction h with
  | nil => rfl
  | @cons g g' gs gs' hg _ ih =>
      simp only [List.any_cons, ih]
      congr 1
      have := hg.2.1 x (hX x hx)
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      exact this

theorem ugT_eq {E : List TermMetaId} {T : List TimeMetaId} {I : List TimeMetaId}
    (hI : ∀ u ∈ I, u ∈ T) {gs gs' : List (GActionPattern Sig × TimeMetaId)}
    (h : List.Forall₂ (GuardAgree E T) gs gs') :
    I.filter (fun i => !gs.any fun (_, j) => j == i) =
      I.filter (fun i => !gs'.any fun (_, j) => j == i) := by
  apply List.filter_congr
  intro i hi
  congr 1
  induction h with
  | nil => rfl
  | @cons g g' gs gs' hg _ ih =>
      simp only [List.any_cons, ih]
      congr 1
      have := hg.2.2 i (hI i hi)
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact ⟨fun h => (this.mp h.symm).symm, fun h => (this.mpr h.symm).symm⟩

theorem negEqAtom?_agree {E : List TermMetaId} {T : List TimeMetaId} :
    ∀ {ds ds' : List (NNFFormula Sig)}, List.Forall₂ (Sim E T) ds ds' →
      List.Forall₂ (AtomAgree E T) (ds.filterMap negEqAtom?) (ds'.filterMap negEqAtom?)
  | [], [], .nil => .nil
  | d :: ds, d' :: ds', .cons h hs => by
      have ih := negEqAtom?_agree hs
      simp only [List.filterMap_cons]
      cases h with
      | atom b ha =>
          rename_i a a'
          cases b <;> cases a <;> cases a' <;> simp only [AtomAgree] at ha <;>
            first | exact ih | exact .cons ha ih
      | _ => exact ih

/-- What the check reads of a guarded universal's guards: no built-in `Fresh`. -/
@[expose] def guardsOK (g : Guarded Sig) : Bool := g.guards.all fun (G, _) => guardKind G

theorem isEmpty_eq_of_length_eq {α : Type} {l l' : List α} (h : l.length = l'.length) :
    l.isEmpty = l'.isEmpty := by
  cases l <;> cases l' <;> simp_all

theorem all_guardKind_eq {E : List TermMetaId} {T : List TimeMetaId}
    {gs gs' : List (GActionPattern Sig × TimeMetaId)} (hg : List.Forall₂ (GuardAgree E T) gs gs') :
    (gs.all fun x => guardKind x.1) = gs'.all fun x => guardKind x.1 := by
  induction hg with
  | nil => rfl
  | cons hga _ ih => simp only [List.all_cons, ih, hga.1]

theorem gAssemble_agree {E : List TermMetaId} {T : List TimeMetaId} {X : List TermMetaId}
    {I : List TimeMetaId} (hX : ∀ x ∈ X, x ∈ E) (hI : ∀ u ∈ I, u ∈ T)
    {gs gs' : List (GActionPattern Sig × TimeMetaId)} (hg : List.Forall₂ (GuardAgree E T) gs gs')
    {sp sp' : List (NNFFormula Sig) × List (NNFFormula Sig)}
    (h1 : List.Forall₂ (Sim E T) sp.1 sp'.1) (h2 : List.Forall₂ (Sim E T) sp.2 sp'.2) :
    (gAssemble X I gs sp).map guardsOK = (gAssemble X I gs' sp').map guardsOK := by
  obtain ⟨ante, rest⟩ := sp
  obtain ⟨ante', rest'⟩ := sp'
  have hA := negEqAtom?_agree h1
  have hR := negEqAtom?_agree h2
  simp only [gAssemble]
  rw [ugM_eq hX hg, ugT_eq hI hg]
  generalize hM : X.filter (fun x => !gs'.any fun (G, _) => G.metas.contains x) = ugM
  generalize hT : I.filter (fun i => !gs'.any fun (_, j) => j == i) = ugT
  have hMs : ∀ u ∈ ugM, u ∈ E := fun u hu => by
    rw [← hM] at hu; exact hX u (List.mem_filter.mp hu).1
  have hTs : ∀ u ∈ ugT, u ∈ T := fun u hu => by
    rw [← hT] at hu; exact hI u (List.mem_filter.mp hu).1
  rw [unguardedAfterEqs_agree hMs hTs hA]
  have hsub := unguardedAfterEqs_sub ugM ugT (ante'.filterMap negEqAtom?)
  generalize hU : unguardedAfterEqs ugM ugT (ante'.filterMap negEqAtom?) = U at hsub
  obtain ⟨uM, uT⟩ := U
  have hB := bindingEqs_agree (fun u hu => hMs u (hsub.1 u hu)) (fun u hu => hTs u (hsub.2 u hu))
    hR
  generalize hb : bindingEqs uM uT (rest.filterMap negEqAtom?) = b at hB
  generalize hb' : bindingEqs uM uT (rest'.filterMap negEqAtom?) = b' at hB
  obtain ⟨gsR, vM, vT⟩ := b
  obtain ⟨gsR', vM', vT'⟩ := b'
  simp only [Prod.mk.injEq] at hB
  obtain ⟨⟨rfl, rfl⟩, hlen⟩ := hB
  have hgl : gs.isEmpty = gs'.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    exact ⟨fun h => by subst h; cases hg; rfl, fun h => by subst h; cases hg; rfl⟩
  have hel : (ante.filterMap negEqAtom? ++ gsR).isEmpty =
      (ante'.filterMap negEqAtom? ++ gsR').isEmpty :=
    isEmpty_eq_of_length_eq (by simp only [List.length_append, hA.length_eq, hlen])
  dsimp only
  rw [hgl, hel]
  split
  · rfl
  · split
    · simp only [Option.map_some, Option.some.injEq, guardsOK]
      exact all_guardKind_eq hg
    · rfl

/-! ## The universals the check decides -/

theorem Sim.peelAllAux : ∀ (φ : NNFFormula Sig) {ψ : NNFFormula Sig} (X0 : List TermMetaId)
    (I0 : List TimeMetaId) {E : List TermMetaId} {T : List TimeMetaId},
    Sim (X0 ++ E) (I0 ++ T) φ ψ →
      (ψ.peelAllAux X0 I0).1 = (φ.peelAllAux X0 I0).1 ∧
      (ψ.peelAllAux X0 I0).2.1 = (φ.peelAllAux X0 I0).2.1 ∧
      Sim ((φ.peelAllAux X0 I0).1 ++ E) ((φ.peelAllAux X0 I0).2.1 ++ T)
        (φ.peelAllAux X0 I0).2.2 (ψ.peelAllAux X0 I0).2.2
  | .allM s x b, _, X0, I0, E, T, h => by
      cases h with
      | allM _ _ hb =>
          cases s with
          | msg => exact Sim.peelAllAux b (x :: X0) I0 hb
          | fresh => exact ⟨rfl, rfl, .allM _ _ hb⟩
          | pub => exact ⟨rfl, rfl, .allM _ _ hb⟩
  | .allT i b, _, X0, I0, E, T, h => by
      cases h with
      | allT _ hb => exact Sim.peelAllAux b X0 (i :: I0) hb
  | .tt, _, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, .tt _ _⟩
  | .ff, _, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, .ff _ _⟩
  | .atom b a, _, _, _, _, _, h => by cases h with | atom _ ha => exact ⟨rfl, rfl, .atom b ha⟩
  | .and l r, _, _, _, _, _, h => by cases h with | and hl hr => exact ⟨rfl, rfl, .and hl hr⟩
  | .or l r, _, _, _, _, _, h => by cases h with | or hl hr => exact ⟨rfl, rfl, .or hl hr⟩
  | .exM s x b, _, _, _, _, _, h => by cases h with | exM _ _ hb => exact ⟨rfl, rfl, .exM _ _ hb⟩
  | .exT i b, _, _, _, _, _, h => by cases h with | exT _ hb => exact ⟨rfl, rfl, .exT _ hb⟩

/-- The shape of an adjacency statement. -/
@[expose] def AdjShape (φ : NNFFormula Sig) : Prop :=
  ∃ k a k' k'' b, φ = .allT k (.or (.atom false (.tLt a k')) (.atom false (.tLt k'' b)))

theorem adjShape_of_isAdjacency {φ : NNFFormula Sig} (h : SolvedForm.isAdjacency φ = true) :
    AdjShape φ := by
  unfold SolvedForm.isAdjacency adjEdges at h
  simp only [List.filterMap_cons, List.filterMap_nil] at h
  split at h <;> simp at h
  rename_i heq
  split at heq <;> simp at heq
  rename_i k a k' k'' b hφ
  exact ⟨k, a, k', k'', b, Constraint.formula.inj hφ⟩

theorem isAdjacency_eq_false {φ : NNFFormula Sig} (h : ¬AdjShape φ) :
    SolvedForm.isAdjacency φ = false := by
  cases hb : SolvedForm.isAdjacency φ
  · rfl
  · exact absurd (adjShape_of_isAdjacency hb) h

theorem isAdjacency_shape (k a k' k'' b : TimeMetaId) :
    SolvedForm.isAdjacency
        (.allT k (.or (.atom false (.tLt a k')) (.atom false (.tLt k'' b))) : NNFFormula Sig) =
      decide (k' = k ∧ k'' = k ∧ a ≠ k ∧ b ≠ k) := by
  unfold SolvedForm.isAdjacency adjEdges
  by_cases c : k' = k ∧ k'' = k ∧ a ≠ k ∧ b ≠ k <;> simp [c]

theorem Sim.adjShape_of_right {E : List TermMetaId} {T : List TimeMetaId}
    {φ ψ : NNFFormula Sig} (h : Sim E T φ ψ) (hψ : AdjShape ψ) : AdjShape φ := by
  obtain ⟨k, a, k', k'', b, rfl⟩ := hψ
  cases h with
  | allT _ hb =>
      cases hb with
      | or hl hr =>
          cases hl with
          | atom _ ha1 =>
              cases hr with
              | atom _ ha2 =>
                  rename_i a1 a2
                  cases a1 <;> simp only [AtomAgree] at ha1
                  cases a2 <;> simp only [AtomAgree] at ha2
                  exact ⟨_, _, _, _, _, rfl⟩

theorem Sim.isAdjacency_eq {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : Sim E T φ ψ) : SolvedForm.isAdjacency φ = SolvedForm.isAdjacency ψ := by
  by_cases hφ : AdjShape φ
  · obtain ⟨k, a, k', k'', b, rfl⟩ := hφ
    cases h with
    | allT _ hb =>
        cases hb with
        | or hl hr =>
            cases hl with
            | atom _ ha1 =>
                cases hr with
                | atom _ ha2 =>
                    rename_i a1 a2
                    cases a1 <;> simp only [AtomAgree] at ha1
                    cases a2 <;> simp only [AtomAgree] at ha2
                    rename_i a' k2 k3 b'
                    rw [isAdjacency_shape, isAdjacency_shape]
                    have hk := List.mem_cons_self (a := k) (l := T)
                    have e1 : k' = k ↔ k2 = k := ⟨fun e => ((ha1.2 k hk).mp e.symm).symm,
                      fun e => ((ha1.2 k hk).mpr e.symm).symm⟩
                    have e2 : k'' = k ↔ k3 = k := ⟨fun e => ((ha2.1 k hk).mp e.symm).symm,
                      fun e => ((ha2.1 k hk).mpr e.symm).symm⟩
                    have e3 : a = k ↔ a' = k := ⟨fun e => ((ha1.1 k hk).mp e.symm).symm,
                      fun e => ((ha1.1 k hk).mpr e.symm).symm⟩
                    have e4 : b = k ↔ b' = k := ⟨fun e => ((ha2.2 k hk).mp e.symm).symm,
                      fun e => ((ha2.2 k hk).mpr e.symm).symm⟩
                    simp only [ne_eq, e1, e2, e3, e4]
  · rw [isAdjacency_eq_false hφ, isAdjacency_eq_false fun hψ => hφ (h.adjShape_of_right hψ)]

theorem universalDecided_eq_match (φ : NNFFormula Sig) :
    universalDecided φ = match guardedOf φ with
      | some g => guardsOK g
      | none => SolvedForm.isAdjacency φ := by
  unfold universalDecided guardsOK guardKind
  rfl

theorem Sim.universalDecided_eq {E : List TermMetaId} {T : List TimeMetaId}
    {φ ψ : NNFFormula Sig} (h : Sim E T φ ψ) : universalDecided φ = universalDecided ψ := by
  have hp := Sim.peelAllAux φ [] [] (E := E) (T := T) h
  rw [universalDecided_eq_match, universalDecided_eq_match]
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
  have hadj := h.isAdjacency_eq
  have key : (if X.isEmpty && I.isEmpty then none
      else gAssemble X I (gGuards I B.disjuncts) (Search.gSplit B)).map guardsOK =
      (if X.isEmpty && I.isEmpty then none
      else gAssemble X I (gGuards I B'.disjuncts) (Search.gSplit B')).map guardsOK := by
    split
    · rfl
    · have hX : ∀ x ∈ X, x ∈ X ++ E := fun x hx => List.mem_append_left _ hx
      have hI : ∀ u ∈ I, u ∈ I ++ T := fun u hu => List.mem_append_left _ hu
      exact gAssemble_agree hX hI (gGuards_agree hI hB.disjuncts) hB.gSplit.1 hB.gSplit.2
  generalize (if X.isEmpty && I.isEmpty then none
      else gAssemble X I (gGuards I B.disjuncts) (Search.gSplit B)) = o at key
  generalize (if X.isEmpty && I.isEmpty then none
      else gAssemble X I (gGuards I B'.disjuncts) (Search.gSplit B')) = o' at key
  cases o <;> cases o' <;> simp_all

/-- **Two formulas of one skeleton whose atoms agree on the bound variables are decided
alike**, in every part. -/
theorem Sim.universalsDecided_eq {E : List TermMetaId} {T : List TimeMetaId}
    {φ ψ : NNFFormula Sig} (h : Sim E T φ ψ) :
    ∀ f, universalsDecided f φ = universalsDecided f ψ := by
  induction h with
  | tt => intro f; rfl
  | ff => intro f; rfl
  | atom => intro f; rfl
  | and _ _ ihl ihr => intro f; simp only [universalsDecided, ihl, ihr]
  | or _ _ ihl ihr => intro f; simp only [universalsDecided, ihl, ihr]
  | exM _ _ _ ih => intro f; simp only [universalsDecided, ih]
  | exT _ _ ih => intro f; simp only [universalsDecided, ih]
  | allM s x hb ih =>
      intro f
      simp only [universalsDecided, ih, (Sim.allM s x hb).universalDecided_eq]
  | allT i hb ih =>
      intro f
      simp only [universalsDecided, ih, (Sim.allT i hb).universalDecided_eq]

end Tamalean.Metatheory.Refutation.Search

/-! ## Every binder of a guarded universal is in a guard -/

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

variable {Sig : GProtocolSignature}

/-- The variables of the sides of an equation guard between messages. -/
@[expose] def eqTermMetas : FormulaAtom Sig → List TermMetaId
  | .mEq s t => s.metas ++ t.metas
  | _ => []

/-- The slots of an equation guard between time points. -/
@[expose] def eqSlots : FormulaAtom Sig → List TimeMetaId
  | .tEq i j => [i, j]
  | _ => []

/-- A variable `remainingUnguarded` drops is in one of the pairs it reads. -/
theorem mem_pairs_of_remainingUnguarded {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (ug : List α) (ps : List (List α × List α)) {x : α}, x ∈ ug →
      x ∉ remainingUnguarded ug ps → ∃ st ∈ ps, x ∈ st.1 ∨ x ∈ st.2
  | _, [], _, hx, hn => absurd hx hn
  | ug, st :: ps, x, hx, hn => by
      rw [remainingUnguarded_cons] at hn
      by_cases hs : x ∈ ruStep ug st
      · obtain ⟨st', hst', h⟩ := mem_pairs_of_remainingUnguarded _ ps hs hn
        exact ⟨st', List.mem_cons_of_mem _ hst', h⟩
      · refine ⟨st, List.mem_cons_self, ?_⟩
        simp only [ruStep] at hs
        split at hs
        · have h := fun h' => hs (List.mem_filter.mpr ⟨hx, h'⟩)
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
          exact .inr (by simpa using h)
        · split at hs
          · have h := fun h' => hs (List.mem_filter.mpr ⟨hx, h'⟩)
            simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
            exact .inl (by simpa using h)
          · exact absurd hx hs

/-- A binder one pass over equation guards drops is in one of them. -/
theorem mem_eqs_of_unguardedAfterEqs {ugM : List TermMetaId} {ugT : List TimeMetaId}
    {es : List (FormulaAtom Sig)} :
    (∀ x ∈ ugM, x ∉ (unguardedAfterEqs ugM ugT es).1 → x ∈ es.flatMap eqTermMetas) ∧
      ∀ i ∈ ugT, i ∉ (unguardedAfterEqs ugM ugT es).2 → i ∈ es.flatMap eqSlots := by
  rw [unguardedAfterEqs_eq']
  refine ⟨fun x hx hn => ?_, fun i hi hn => ?_⟩
  · obtain ⟨st, hst, hxst⟩ := mem_pairs_of_remainingUnguarded ugM _ hx hn
    obtain ⟨e, he, hest⟩ := List.mem_filterMap.mp hst
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    cases e with
    | mEq s t =>
        simp only [Option.some.injEq] at hest
        subst hest
        simp only [eqTermMetas, List.mem_append]
        exact hxst
    | _ => cases hest
  · obtain ⟨st, hst, hist⟩ := mem_pairs_of_remainingUnguarded ugT _ hi hn
    obtain ⟨e, he, hest⟩ := List.mem_filterMap.mp hst
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    cases e with
    | tEq a b =>
        simp only [Option.some.injEq] at hest
        subst hest
        simp only [List.mem_singleton] at hist
        rcases hist with rfl | rfl <;> simp [eqSlots]
    | _ => cases hest

/-- **A binder the pass of `bindingEqs` drops is in an equation guard it keeps.** -/
theorem mem_bindingEqs_of_dropped :
    ∀ (es : List (FormulaAtom Sig)) (ugM : List TermMetaId) (ugT : List TimeMetaId),
      (∀ x ∈ ugM, x ∉ (bindingEqs ugM ugT es).2.1 →
        x ∈ (bindingEqs ugM ugT es).1.flatMap eqTermMetas) ∧
      ∀ i ∈ ugT, i ∉ (bindingEqs ugM ugT es).2.2 →
        i ∈ (bindingEqs ugM ugT es).1.flatMap eqSlots
  | [], _, _ => ⟨fun _ hx hn => absurd hx hn, fun _ hi hn => absurd hi hn⟩
  | e :: es, ugM, ugT => by
      obtain ⟨hdM, hdT⟩ := mem_eqs_of_unguardedAfterEqs (ugM := ugM) (ugT := ugT) (es := [e])
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hdM hdT
      simp only [bindingEqs]
      split
      · obtain ⟨ihM, ihT⟩ := mem_bindingEqs_of_dropped es (unguardedAfterEqs ugM ugT [e]).1
          (unguardedAfterEqs ugM ugT [e]).2
        refine ⟨fun x hx hn => ?_, fun i hi hn => ?_⟩
        · simp only [List.flatMap_cons, List.mem_append]
          by_cases hx' : x ∈ (unguardedAfterEqs ugM ugT [e]).1
          · exact .inr (ihM x hx' hn)
          · exact .inl (hdM x hx hx')
        · simp only [List.flatMap_cons, List.mem_append]
          by_cases hi' : i ∈ (unguardedAfterEqs ugM ugT [e]).2
          · exact .inr (ihT i hi' hn)
          · exact .inl (hdT i hi hi')
      · exact mem_bindingEqs_of_dropped es ugM ugT

/-- **A binder the two passes of `guardedOf` drop is in an equation guard they keep**: in an
equation of the antecedent, or in one the pass over the rest keeps (`bindingEqs`). -/
theorem mem_eqs_of_passes {ugM : List TermMetaId} {ugT : List TimeMetaId}
    {ante rest : List (FormulaAtom Sig)} :
    (∀ x ∈ ugM, (bindingEqs (unguardedAfterEqs ugM ugT ante).1 (unguardedAfterEqs ugM ugT ante).2
        rest).2.1 = [] → x ∈ (ante ++ (bindingEqs (unguardedAfterEqs ugM ugT ante).1
          (unguardedAfterEqs ugM ugT ante).2 rest).1).flatMap eqTermMetas) ∧
      ∀ i ∈ ugT, (bindingEqs (unguardedAfterEqs ugM ugT ante).1
        (unguardedAfterEqs ugM ugT ante).2 rest).2.2 = [] →
        i ∈ (ante ++ (bindingEqs (unguardedAfterEqs ugM ugT ante).1
          (unguardedAfterEqs ugM ugT ante).2 rest).1).flatMap eqSlots := by
  obtain ⟨hdM, hdT⟩ := mem_eqs_of_unguardedAfterEqs (ugM := ugM) (ugT := ugT) (es := ante)
  obtain ⟨hbM, hbT⟩ := mem_bindingEqs_of_dropped rest (unguardedAfterEqs ugM ugT ante).1
    (unguardedAfterEqs ugM ugT ante).2
  refine ⟨fun x hx hM => ?_, fun i hi hT => ?_⟩
  · rw [List.flatMap_append, List.mem_append]
    by_cases hx' : x ∈ (unguardedAfterEqs ugM ugT ante).1
    · exact .inr (hbM x hx' (by rw [hM]; exact List.not_mem_nil))
    · exact .inl (hdM x hx hx')
  · rw [List.flatMap_append, List.mem_append]
    by_cases hi' : i ∈ (unguardedAfterEqs ugM ugT ante).2
    · exact .inr (hbT i hi' (by rw [hT]; exact List.not_mem_nil))
    · exact .inl (hdT i hi hi')

/-- **Every binder of a guarded universal is in one of its guards**, and every action guard is at a
bound slot: `guardedOf` reads a universal as guarded only where each binder is in an action guard,
or the passes over its equations drop it, in an equation guard they keep. -/
theorem binders_of_guardedOf {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    (∀ x ∈ g.xs, x ∈ g.guards.flatMap (·.1.metas) ∨ x ∈ g.eqs.flatMap eqTermMetas) ∧
    (∀ i ∈ g.is, i ∈ g.guards.map (·.2) ∨ i ∈ g.eqs.flatMap eqSlots) ∧
    ∀ p ∈ g.guards, p.2 ∈ g.is := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, hemp, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
  obtain ⟨hM, hT⟩ := hemp
  refine ⟨fun x hx => ?_, fun i hi => ?_, fun p hp => ?_⟩
  · by_cases hxg : x ∈ (List.filterMap (fun d => match d with
        | .atom false (.action G i) => if is.contains i then some (G, i) else none
        | _ => none) body.disjuncts).flatMap (·.1.metas)
    · exact .inl hxg
    · right
      refine mem_eqs_of_passes.1 x (List.mem_filter.mpr ⟨hx, ?_⟩) hM
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      refine List.any_eq_false.mpr fun ⟨G, j⟩ hp hpx => hxg (List.mem_flatMap.mpr ⟨(G, j), hp, ?_⟩)
      simpa using hpx
  · by_cases hig : i ∈ (List.filterMap (fun d => match d with
        | .atom false (.action G i) => if is.contains i then some (G, i) else none
        | _ => none) body.disjuncts).map (·.2)
    · exact .inl hig
    · right
      refine mem_eqs_of_passes.2 i (List.mem_filter.mpr ⟨hi, ?_⟩) hT
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      refine List.any_eq_false.mpr fun ⟨G, j⟩ hp hpj => hig (List.mem_map.mpr ⟨(G, j), hp, ?_⟩)
      simpa using hpj
  · obtain ⟨d, -, hdp⟩ := List.mem_filterMap.mp hp
    split at hdp
    · split at hdp
      · cases hdp
        simpa using ‹is.contains _ = true›
      · cases hdp
    · cases hdp

end Tamalean.Metatheory.Refutation.SolvedForm
