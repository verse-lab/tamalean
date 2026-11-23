module

public import Tamalean.Engine.Normalized.NodeNormal
public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Core.Normalized.DestructorFreeSound
import Tamalean.Core.Theory.FreshSubstSound

/-!
# A node's facts in normal form: the proofs

The open normal form of a pattern evaluates like the pattern, up to the carrier's normalizer, at
every valuation (`normTerm_eval_normPat`): its encoding normalizes as the pattern's does, since
reading a normalized encoding back and encoding it again gives it back
(`encodeMetas_decodeMetas`), and by the carrier's open-comparison law the two normal forms stay
equal with the valuation put in for the encoding atoms.  So a fact read in normal form
(`GFactPattern.normNode`) has the normalized evaluation of the fact itself
(`GFactPattern.evalT_normNode`), and a node's facts so read are its step's
(`Node.premiseN?_eq`).  The code they are about is in `NodeNormal.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **Encoding a read-back encoding gives it back**, at one offset. -/
theorem encodeMetas_decodeMetas (off : Nat) :
    ∀ u : Sig.GTerm, (GTermPattern.decodeMetas off u).encodeMetas off = u := by
  intro u
  induction u using GTerm.inductionOn with
  | fresh k =>
      by_cases h : off ≤ k
      · simp only [GTermPattern.decodeMetas, h, ↓reduceIte, GTermPattern.encodeMetas]
        congr 1
        omega
      · simp [GTermPattern.decodeMetas, h, GTermPattern.encodeMetas]
  | const c => rfl
  | func f args ih =>
      have key : ∀ xs : List Sig.GTerm, (∀ x ∈ xs, x ∈ args) →
          (GTermPattern.decodeMetasList off xs).map (GTermPattern.encodeMetas off) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs ihx =>
            intro hxs
            simp only [GTermPattern.decodeMetasList, List.map_cons]
            rw [ih x (hxs x List.mem_cons_self),
              ihx fun y hy => hxs y (List.mem_cons_of_mem _ hy)]
      simp only [GTermPattern.decodeMetas, GTermPattern.encodeMetas_func]
      rw [key args fun _ h => h]

/-- **A read-back encoding has its fresh names below the offset.** -/
theorem freshCeil_decodeMetas (off : Nat) :
    ∀ u : Sig.GTerm, (GTermPattern.decodeMetas off u).freshCeil ≤ off := by
  intro u
  induction u using GTerm.inductionOn with
  | fresh k =>
      by_cases h : off ≤ k
      · simp [GTermPattern.decodeMetas, h, GTermPattern.freshCeil]
      · simp only [GTermPattern.decodeMetas, h, ↓reduceIte, GTermPattern.freshCeil]
        omega
  | const c => simp [GTermPattern.decodeMetas, GTermPattern.freshCeil]
  | func f args ih =>
      have key : ∀ xs : List Sig.GTerm, (∀ x ∈ xs, x ∈ args) →
          GTermPattern.freshCeilList (GTermPattern.decodeMetasList off xs) ≤ off := by
        intro xs
        induction xs with
        | nil => intro _; exact Nat.zero_le _
        | cons x xs ihx =>
            intro hxs
            simp only [GTermPattern.decodeMetasList, GTermPattern.freshCeilList]
            exact Nat.max_le.mpr ⟨ih x (hxs x List.mem_cons_self),
              ihx fun y hy => hxs y (List.mem_cons_of_mem _ hy)⟩
      exact key args fun _ h => h

/-- **The open normal form of a pattern evaluates like the pattern**, up to the carrier's
normalizer, at every valuation. -/
theorem normTerm_eval_normPat (T : GTheory Sig) (t : Sig.GTermPattern) (tv : Sig.TermValuation) :
    T.normTerm ((Search.normPat T t).eval tv) = T.normTerm (t.eval tv) := by
  have henc : T.normTerm ((Search.normPat T t).encodeMetas t.freshCeil) =
      T.normTerm (t.encodeMetas t.freshCeil) := by
    simp only [Search.normPat, Search.normPatAt, encodeMetas_decodeMetas, T.normTerm_idempotent]
  have := T.freshSubstStable
    (fun n => if t.freshCeil ≤ n then tv ⟨n - t.freshCeil⟩ else .fresh n) _ _ henc
  have hfb : (Search.normPat T t).freshBelow t.freshCeil = true :=
    GTermPattern.freshBelow_of_freshCeil_le _
      (freshCeil_decodeMetas t.freshCeil (T.normTerm (t.encodeMetas t.freshCeil)))
  rwa [GTermPattern.encodeMetas_substFresh _ tv (Search.normPat T t) hfb,
    GTermPattern.encodeMetas_substFresh _ tv t
      (GTermPattern.freshBelow_of_freshCeil_le _ (Nat.le_refl _))] at this

/-- **A term of a node's fact as the engine reads it evaluates like the term.** -/
theorem normTerm_eval_normNodeTerm (T : GTheory Sig) (t : Sig.GTermPattern)
    (tv : Sig.TermValuation) : T.normTerm ((normNodeTerm T t).eval tv) = T.normTerm (t.eval tv) := by
  unfold normNodeTerm
  split
  · rfl
  dsimp only
  split
  · exact normTerm_eval_normPat T t tv
  · rfl

/-- A pattern without destructors at fresh atoms is a normal form, over a carrier that normalizes
an application of a constructor argument by argument. -/
theorem normTerm_eval_fresh_of_constructorOnly {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) (off : Nat) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true →
      T.normTerm (p.eval fun m => .fresh (off + m.val)) = p.eval fun m => .fresh (off + m.val) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact T.atomsFixed.1 _
  | fresh n => intro _; exact T.atomsFixed.1 n
  | const c => intro _; exact T.atomsFixed.2 c
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.eval_func, hT f (by simpa using h.1), List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha (h.2 a ha)

/-- **A term without destructors is read as it stands**, over a carrier that normalizes an
application of a constructor argument by argument: it is its own open normal form. -/
theorem normNodeTerm_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors)
    {t : Sig.GTermPattern} (ht : t.constructorOnly = true) : normNodeTerm T t = t := by
  have hq : Search.normPat T t = t := by
    unfold Search.normPat Search.normPatAt
    rw [GTermPattern.encodeMetas_eq_eval, normTerm_eval_fresh_of_constructorOnly hT _ t ht,
      ← GTermPattern.encodeMetas_eq_eval]
    exact GTermPattern.decodeMetas_encodeMetas _ t
      (GTermPattern.freshBelow_of_freshCeil_le t (Nat.le_refl _))
  unfold normNodeTerm
  split
  · rfl
  · simp only [hq, ite_self]

/-- A fact without destructors is read as it stands (`normNodeTerm_of_constructorOnly`). -/
theorem _root_.Tamalean.Core.GFactPattern.normNode_of_constructorOnly {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) {F : GFactPattern Sig} (hF : F.constructorOnly = true) :
    F.normNode T = F := by
  rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hF
  cases F <;> simp only [GFactPattern.termArgs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq] at hF <;> simp only [GFactPattern.normNode]
  all_goals first
    | rw [normNodeTerm_of_constructorOnly hT hF]
    | congr 1
      exact (List.map_congr_left fun a ha => normNodeTerm_of_constructorOnly hT (hF a ha)).trans
        (List.map_id _)

/-- An action without destructors is read as it stands (`normNodeTerm_of_constructorOnly`). -/
theorem _root_.Tamalean.Core.GActionPattern.normNode_of_constructorOnly {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) {A : GActionPattern Sig} (hA : A.constructorOnly = true) :
    A.normNode T = A := by
  rw [GActionPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hA
  cases A <;> simp only [GActionPattern.termArgs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq] at hA <;> simp only [GActionPattern.normNode]
  all_goals first
    | rw [normNodeTerm_of_constructorOnly hT hA]
    | congr 1
      exact (List.map_congr_left fun a ha => normNodeTerm_of_constructorOnly hT (hA a ha)).trans
        (List.map_id _)

/-- A term without destructors after the definitions is read as the definitions leave it. -/
theorem resolveNorm_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors)
    {defs : List (TermMetaId × Sig.GTermPattern)} {p : Sig.GTermPattern}
    (hp : (resolveN defs (defs.length + 1) p).constructorOnly = true) :
    resolveNorm T defs p = resolveN defs (defs.length + 1) p :=
  normNodeTerm_of_constructorOnly hT hp

/-- **A term after the definitions in normal form keeps the value the definitions keep.** -/
theorem normTerm_eval_resolveNorm (T : GTheory Sig) {defs : List (TermMetaId × Sig.GTermPattern)}
    {tv : Sig.TermValuation}
    (h : ∀ p, T.normTerm ((resolveN defs (defs.length + 1) p).eval tv) = T.normTerm (p.eval tv))
    (p : Sig.GTermPattern) : T.normTerm ((resolveNorm T defs p).eval tv) = T.normTerm (p.eval tv) :=
  (normTerm_eval_normNodeTerm T _ tv).trans (h p)

/-- **A fact read as the engine reads a node's has the fact's normalized evaluation.** -/
theorem _root_.Tamalean.Core.GFactPattern.evalT_normNode (T : GTheory Sig)
    (F : GFactPattern Sig) (tv : Sig.TermValuation) :
    (F.normNode T).evalT T tv = F.evalT T tv := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq, T.normFact_eq]
  cases F <;> simp [GFactPattern.normNode, GFactPattern.eval, GFact.mapTerms, List.map_map,
    Function.comp_def, normTerm_eval_normNodeTerm]

/-- **An action read as the engine reads a node's has the action's normalized evaluation.** -/
theorem _root_.Tamalean.Core.GActionPattern.evalT_normNode (T : GTheory Sig)
    (A : GActionPattern Sig) (tv : Sig.TermValuation) :
    (A.normNode T).evalT T tv = A.evalT T tv := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A <;> simp [GActionPattern.normNode, GActionPattern.eval, GAction.mapTerms, List.map_map,
    Function.comp_def, normTerm_eval_normNodeTerm]

/-- **A term of a node's fact as the engine reads it mentions only metavariables of the term.** -/
theorem mem_metas_normNodeTerm (T : GTheory Sig) {t : Sig.GTermPattern} {m : TermMetaId}
    (h : m ∈ (normNodeTerm T t).metas) : m ∈ t.metas := by
  unfold normNodeTerm at h
  split at h
  · exact h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
    exact hc.1.1.2 m h
  · exact h

/-- **The open normal form read again at the same offset is itself**: where the normal form keeps
the term's fresh ceiling, its own encoding is the normalized encoding, a normal form. -/
theorem normPat_normPat_of_freshCeil (T : GTheory Sig) {t : Sig.GTermPattern}
    (h : (Search.normPat T t).freshCeil = t.freshCeil) :
    Search.normPat T (Search.normPat T t) = Search.normPat T t := by
  show Search.normPatAt T (Search.normPat T t).freshCeil (Search.normPat T t) = _
  rw [h]
  show GTermPattern.decodeMetas t.freshCeil (T.normTerm ((GTermPattern.decodeMetas t.freshCeil
      (T.normTerm (t.encodeMetas t.freshCeil))).encodeMetas t.freshCeil)) =
    GTermPattern.decodeMetas t.freshCeil (T.normTerm (t.encodeMetas t.freshCeil))
  rw [encodeMetas_decodeMetas, T.normTerm_idempotent]

/-- **A term as the engine reads it is read as itself**: the reading is idempotent. -/
theorem normNodeTerm_idem (T : GTheory Sig) (t : Sig.GTermPattern) :
    normNodeTerm T (normNodeTerm T t) = normNodeTerm T t := by
  by_cases hs : T.constructorStructural = true
  · simp only [normNodeTerm, hs, ↓reduceIte]
  have hs' : T.constructorStructural = false := by simpa using hs
  by_cases hc : ((Search.normPat T t).passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) &&
      (Search.normPat T t).metas.all t.metas.contains &&
      (Search.normPat T t).leaves.all t.leaves.contains &&
      ((Search.normPat T t).freshCeil == t.freshCeil ||
        Search.normPat T (Search.normPat T t) == Search.normPat T t)) = true
  · have ht : normNodeTerm T t = Search.normPat T t := by
      simp only [normNodeTerm, hs', Bool.false_eq_true, ↓reduceIte, hc]
    rw [ht]
    have hc' := hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc'
    have hq : Search.normPat T (Search.normPat T t) = Search.normPat T t :=
      hc'.2.elim (normPat_normPat_of_freshCeil T) id
    unfold normNodeTerm
    simp only [hs', Bool.false_eq_true, ↓reduceIte, hq, ite_self]
  · have ht : normNodeTerm T t = t := by
      simp only [normNodeTerm, hs', Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.not_eq_true] at hc
      simp [hc]
    rw [ht, ht]

/-! ### The cheap reading of the context's own terms (`resolveOwn`) -/

/-- **On a term that is its own reading, the cheap reading is `resolveNorm`'s**: so on a context
the checker writes, whose terms are their own readings (`Reached.normal`), the search reads what
the checker reads. -/
theorem resolveOwn_eq_resolveNorm (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    {p : Sig.GTermPattern} (hp : normNodeTerm T p = p) :
    resolveOwn T defs p = resolveNorm T defs p := by
  unfold resolveOwn resolveNorm
  dsimp only
  split
  · rename_i h
    rw [h, hp]
  · rfl

/-- **The normal form of the cheap reading is `resolveNorm`'s**, whatever the term. -/
theorem normNodeTerm_resolveOwn (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (p : Sig.GTermPattern) : normNodeTerm T (resolveOwn T defs p) = resolveNorm T defs p := by
  unfold resolveOwn resolveNorm
  dsimp only
  split
  · rename_i h
    rw [h]
  · exact normNodeTerm_idem T _

/-- A term without destructors after the definitions is read as the definitions leave it. -/
theorem resolveOwn_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors)
    {defs : List (TermMetaId × Sig.GTermPattern)} {p : Sig.GTermPattern}
    (hp : (resolveN defs (defs.length + 1) p).constructorOnly = true) :
    resolveOwn T defs p = resolveN defs (defs.length + 1) p := by
  unfold resolveOwn
  dsimp only
  split
  · rename_i h
    exact h.symm
  · exact normNodeTerm_of_constructorOnly hT hp

/-- A fact read in normal form keeps its kind: a `KD` stays a `KD`. -/
theorem _root_.Tamalean.Core.GFactPattern.normNode_eq_KD {T : GTheory Sig}
    {F : GFactPattern Sig} {a : Sig.GTermPattern} (h : F.normNode T = .KD a) :
    ∃ a₀, F = .KD a₀ ∧ a = normNodeTerm T a₀ := by
  cases F <;> simp [GFactPattern.normNode] at h
  exact ⟨_, rfl, h.symm⟩

namespace Node

/-- A node's premise in normal form is the normal form of its premise. -/
theorem premiseN?_eq {T : GTheory Sig} {n : Node Sig} {l : Nat} {P : GFactPattern Sig}
    (h : n.premiseN? T l = some P) : ∃ P₀, n.premise? l = some P₀ ∧ P = P₀.normNode T := by
  obtain ⟨P₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨P₀, h₀, rfl⟩

/-- A node's conclusion in normal form is the normal form of its conclusion. -/
theorem conclusionN?_eq {T : GTheory Sig} {n : Node Sig} {k : Nat} {C : GFactPattern Sig}
    (h : n.conclusionN? T k = some C) : ∃ C₀, n.conclusion? k = some C₀ ∧ C = C₀.normNode T := by
  obtain ⟨C₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨C₀, h₀, rfl⟩

/-- An action of a node in normal form is the normal form of one of its actions. -/
theorem mem_actionsN {T : GTheory Sig} {n : Node Sig} {A : GActionPattern Sig}
    (h : A ∈ n.actionsN T) : ∃ A₀ ∈ n.actions, A = A₀.normNode T := by
  obtain ⟨A₀, h₀, rfl⟩ := List.mem_map.mp h
  exact ⟨A₀, h₀, rfl⟩

/-- A node's premise read in normal form, from its premise. -/
theorem premiseN?_of {T : GTheory Sig} {n : Node Sig} {l : Nat} {P : GFactPattern Sig}
    (h : n.premise? l = some P) : n.premiseN? T l = some (P.normNode T) := by
  simp [premiseN?, h]

/-- A node's conclusion read in normal form, from its conclusion. -/
theorem conclusionN?_of {T : GTheory Sig} {n : Node Sig} {k : Nat} {C : GFactPattern Sig}
    (h : n.conclusion? k = some C) : n.conclusionN? T k = some (C.normNode T) := by
  simp [conclusionN?, h]

/-- A node has a premise at a position in normal form where it has one. -/
theorem premiseN?_isSome {T : GTheory Sig} {n : Node Sig} {l : Nat} :
    (n.premiseN? T l).isSome = (n.premise? l).isSome := by
  simp [premiseN?]

end Node

/-- The first node's conclusion read in normal form, from its conclusion. -/
theorem bind_conclusionN?_of {T : GTheory Sig} {o : Option (Node Sig)} {k : Nat}
    {C : GFactPattern Sig} (h : o.bind (·.conclusion? k) = some C) :
    o.bind (·.conclusionN? T k) = some (C.normNode T) := by
  obtain ⟨n, rfl, hn⟩ := Option.bind_eq_some_iff.mp h
  exact Node.conclusionN?_of hn

/-- The first node's premise read in normal form, from its premise. -/
theorem bind_premiseN?_of {T : GTheory Sig} {o : Option (Node Sig)} {l : Nat}
    {P : GFactPattern Sig} (h : o.bind (·.premise? l) = some P) :
    o.bind (·.premiseN? T l) = some (P.normNode T) := by
  obtain ⟨n, rfl, hn⟩ := Option.bind_eq_some_iff.mp h
  exact Node.premiseN?_of hn

end Tamalean.Core.Refutation.Checker
