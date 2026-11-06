module

public import Tamalean.Engine.Normalized.NodeNormal
public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Core.Normalized.DestructorFreeSound
import Tamalean.Core.Theory.FreshSubstSound

/-!
# A node's facts in normal form: the proofs

The open normal form of a pattern evaluates like the pattern, up to the carrier's normalizer, at
every valuation (`normTerm_eval_normPat`): its encoding normalizes as the pattern's does, since
encoding a normal form read back gives it back (`GTermPattern.encode_decode`), and by the
carrier's open-comparison law the two normal forms stay equal with the values of the atoms put in
for the normalizer's atoms.  So a fact read in normal form
(`GFactPattern.normNode`) has the normalized evaluation of the fact itself
(`GFactPattern.evalT_normNode`), and a node's facts so read are its step's
(`Node.premiseN?_eq`).  The code they are about is in `NodeNormal.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- The names of an application are those of its arguments. -/
theorem _root_.Tamalean.Core.GTermPattern.leaves_func (f : Sig.FunSym)
    (args : List Sig.GTermPattern) : (GTermPattern.func f args).leaves = args.flatMap (·.leaves) := by
  show GTermPattern.leavesList args = _
  induction args with
  | nil => rfl
  | cons a as ih => simp [GTermPattern.leavesList, ih]

/-- **The open normal form of a pattern evaluates like the pattern**, up to the carrier's
normalizer, at every valuation: its encoding normalizes as the pattern's does (encoding a term
read back gives the term), and by the open-comparison law the two normal forms stay equal with
the values of the atoms put in for the normalizer's atoms. -/
theorem normTerm_eval_normPat (T : GTheory Sig) (t : Sig.GTermPattern) (tv : Sig.TermValuation) :
    T.normTerm ((Search.normPat T t).eval tv) = T.normTerm (t.eval tv) := by
  have henc : T.normTerm (Search.normPat T t).encode = T.normTerm t.encode := by
    simp only [Search.normPat, GTermPattern.encode_decode, T.normTerm_idempotent]
  have := T.freshSubstStable (fun a => (Atom.ofNat a).value tv) _ _ henc
  rwa [GTermPattern.encode_substFresh, GTermPattern.encode_substFresh] at this

/-- **The open normal form is its own open normal form.** -/
theorem normPat_idem (T : GTheory Sig) (t : Sig.GTermPattern) :
    Search.normPat T (Search.normPat T t) = Search.normPat T t := by
  simp only [Search.normPat, GTermPattern.encode_decode, T.normTerm_idempotent]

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

/-- The encoding of a pattern without destructors is a normal form, over a carrier that
normalizes an application of a constructor argument by argument. -/
theorem normTerm_encode_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → T.normTerm p.encode = p.encode := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact T.atomsFixed.1 _
  | fresh n => intro _; exact T.atomsFixed.1 _
  | const c => intro _; exact T.atomsFixed.2 c
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.encode_func, hT f (by simpa using h.1), List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha (h.2 a ha)

/-- **A term without destructors is read as it stands**, over a carrier that normalizes an
application of a constructor argument by argument: it is its own open normal form. -/
theorem normNodeTerm_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors)
    {t : Sig.GTermPattern} (ht : t.constructorOnly = true) : normNodeTerm T t = t := by
  have hq : Search.normPat T t = t := by
    unfold Search.normPat
    rw [normTerm_encode_of_constructorOnly hT t ht, GTermPattern.decode_encode]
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
    exact hc.1.2 m h
  · exact h

/-- **A term as the engine reads it is read as itself**: the reading is idempotent. -/
theorem normNodeTerm_idem (T : GTheory Sig) (t : Sig.GTermPattern) :
    normNodeTerm T (normNodeTerm T t) = normNodeTerm T t := by
  by_cases hs : T.constructorStructural = true
  · simp only [normNodeTerm, hs, ↓reduceIte]
  have hs' : T.constructorStructural = false := by simpa using hs
  by_cases hc : ((Search.normPat T t).passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) &&
      (Search.normPat T t).metas.all t.metas.contains &&
      (Search.normPat T t).leaves.all t.leaves.contains) = true
  · have ht : normNodeTerm T t = Search.normPat T t := by
      simp only [normNodeTerm, hs', Bool.false_eq_true, ↓reduceIte, hc]
    rw [ht]
    unfold normNodeTerm
    simp only [hs', Bool.false_eq_true, ↓reduceIte, normPat_idem, ite_self]
  · have ht : normNodeTerm T t = t := by
      simp only [normNodeTerm, hs', Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.not_eq_true] at hc
      simp [hc]
    rw [ht, ht]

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
