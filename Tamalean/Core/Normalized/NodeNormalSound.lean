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

/-- **The open normal form of a pattern evaluates like the pattern**, up to the carrier's
normalizer, at every valuation: its encoding normalizes as the pattern's does (encoding a term
read back gives the term), and by the open-comparison law the two normal forms stay equal with
the values of the atoms put in for the normalizer's atoms. -/
theorem normTerm_eval_normPat (T : GTheory Sig) (t : Sig.GTermPattern) (tv : Sig.TermValuation) :
    T.normTerm ((Search.normPat T t).eval tv) = T.normTerm (t.eval tv) := by
  have henc : T.normTerm (Search.normPat T t).encode = T.normTerm t.encode := by
    simp only [Search.normPat, GTermPattern.encode_decode, T.normTerm_idempotent]
  have := T.freshSubstStable (fun a => (OpenAtom.ofNat a).value tv) _ _ henc
  rwa [GTermPattern.encode_substFresh, GTermPattern.encode_substFresh] at this

/-- **The open normal form is its own open normal form.** -/
theorem normPat_idem (T : GTheory Sig) (t : Sig.GTermPattern) :
    Search.normPat T (Search.normPat T t) = Search.normPat T t := by
  simp only [Search.normPat, GTermPattern.encode_decode, T.normTerm_idempotent]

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

/-! ## The reading of a term, below a head whose normal form it does not take -/

/-- The names of an application are those of its arguments. -/
theorem _root_.Tamalean.Core.GTermPattern.leaves_func (f : Sig.FunSym)
    (args : List Sig.GTermPattern) : (GTermPattern.func f args).leaves = args.flatMap (·.leaves) := by
  show GTermPattern.leavesList args = _
  induction args with
  | nil => rfl
  | cons a as ih => simp [GTermPattern.leavesList, ih]

theorem normBelowList_eq_map (T : GTheory Sig) :
    ∀ ps : List Sig.GTermPattern, normBelowList T ps = ps.map (normBelow T)
  | [] => rfl
  | p :: ps => by rw [normBelowList, normBelowList_eq_map T ps, List.map_cons]

/-- **The normal form is taken exactly when it passes the three tests**: no destructor and every
symbol at its arity, no metavariable and no name the term lacks.  `normAccepts` compares the
normal form with the term first, and a normal form that is the term passes the last two. -/
theorem normAccepts_eq (q t : Sig.GTermPattern) :
    normAccepts q t = (q.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) &&
      q.metas.all t.metas.contains && q.leaves.all t.leaves.contains) := by
  unfold normAccepts
  by_cases h : q = t
  · subst h
    have hm : q.metas.all q.metas.contains = true :=
      List.all_eq_true.mpr fun m hm => List.contains_iff_mem.mpr hm
    have hl : q.leaves.all q.leaves.contains = true :=
      List.all_eq_true.mpr fun a ha => List.contains_iff_mem.mpr ha
    simp only [decide_true, Bool.true_or, Bool.and_true, hm, hl]
  · simp only [h, decide_false, Bool.false_or, Bool.and_assoc]

/-- What the reading puts where it does not take the normal form: an application's head over its
arguments read, an atom as it stands. -/
@[expose] def belowArgs (T : GTheory Sig) : Sig.GTermPattern → Sig.GTermPattern
  | .func f args => .func f (args.map (normBelow T))
  | t => t

/-- **The reading of a term**: its open normal form where that is taken, else `belowArgs`. -/
theorem normBelow_eq (T : GTheory Sig) (t : Sig.GTermPattern) :
    normBelow T t = if normAccepts (Search.normPat T t) t then Search.normPat T t
      else belowArgs T t := by
  cases t with
  | func f args => rw [normBelow, normBelowList_eq_map]; rfl
  | _ => rfl

theorem normBelow_of_accepts {T : GTheory Sig} {t : Sig.GTermPattern}
    (h : normAccepts (Search.normPat T t) t = true) : normBelow T t = Search.normPat T t := by
  rw [normBelow_eq, ite_eq_left h]

theorem normBelow_of_not_accepts {T : GTheory Sig} {t : Sig.GTermPattern}
    (h : normAccepts (Search.normPat T t) t = false) : normBelow T t = belowArgs T t := by
  rw [normBelow_eq, h]; rfl

/-- **The reading of a term evaluates like the term**: the open normal form does
(`normTerm_eval_normPat`), and the normalizer is a congruence (`GTheory.normFunc_congr`). -/
theorem normTerm_eval_normBelow (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ t : Sig.GTermPattern, T.normTerm ((normBelow T t).eval tv) = T.normTerm (t.eval tv) := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      cases h : normAccepts (Search.normPat T (.func f args)) (.func f args)
      · rw [normBelow_of_not_accepts h, belowArgs, GTermPattern.eval_func, GTermPattern.eval_func]
        apply T.normFunc_congr
        simp only [List.map_map]
        exact List.map_congr_left fun q hq => ih q hq
      · rw [normBelow_of_accepts h, normTerm_eval_normPat]
  | metaVar _ | fresh _ | const _ =>
      rw [normBelow_eq]
      split
      · exact normTerm_eval_normPat T _ tv
      · rfl

/-- **The reading of a term mentions only metavariables of the term.** -/
theorem mem_metas_normBelow (T : GTheory Sig) {m : TermMetaId} :
    ∀ {t : Sig.GTermPattern}, m ∈ (normBelow T t).metas → m ∈ t.metas := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      intro hm
      cases h : normAccepts (Search.normPat T (.func f args)) (.func f args)
      · rw [normBelow_of_not_accepts h, belowArgs] at hm
        simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map] at hm ⊢
        obtain ⟨_, ⟨q, hq, rfl⟩, hm⟩ := hm
        exact ⟨q, hq, ih q hq hm⟩
      · rw [normBelow_of_accepts h] at hm
        simp only [normAccepts_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
        exact h.1.2 m hm
  | metaVar _ | fresh _ | const _ =>
      intro hm
      rw [normBelow_eq] at hm
      split at hm
      · rename_i h
        simp only [normAccepts_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
        exact h.1.2 m hm
      · exact hm

/-- **The reading of a term names only names of the term.** -/
theorem mem_leaves_normBelow (T : GTheory Sig) {x : Sig.GTerm} :
    ∀ {t : Sig.GTermPattern}, x ∈ (normBelow T t).leaves → x ∈ t.leaves := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      intro hx
      cases h : normAccepts (Search.normPat T (.func f args)) (.func f args)
      · rw [normBelow_of_not_accepts h, belowArgs] at hx
        simp only [GTermPattern.leaves_func, List.mem_flatMap, List.mem_map] at hx ⊢
        obtain ⟨_, ⟨q, hq, rfl⟩, hx⟩ := hx
        exact ⟨q, hq, ih q hq hx⟩
      · rw [normBelow_of_accepts h] at hx
        simp only [normAccepts_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
        exact h.2 x hx
  | metaVar _ | fresh _ | const _ =>
      intro hx
      rw [normBelow_eq] at hx
      split at hx
      · rename_i h
        simp only [normAccepts_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
        exact h.2 x hx
      · exact hx

/-- **The reading of a term has the term's normalized encoding.** -/
theorem normTerm_encode_normBelow (T : GTheory Sig) :
    ∀ t : Sig.GTermPattern, T.normTerm (normBelow T t).encode = T.normTerm t.encode := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      cases h : normAccepts (Search.normPat T (.func f args)) (.func f args)
      · rw [normBelow_of_not_accepts h, belowArgs, GTermPattern.encode_func,
          GTermPattern.encode_func]
        apply T.normFunc_congr
        simp only [List.map_map]
        exact List.map_congr_left fun q hq => ih q hq
      · rw [normBelow_of_accepts h, Search.normPat, GTermPattern.encode_decode,
          T.normTerm_idempotent]
  | metaVar _ | fresh _ | const _ =>
      rw [normBelow_eq]
      split
      · rw [Search.normPat, GTermPattern.encode_decode, T.normTerm_idempotent]
      · rfl

/-- **A reading has the term's open normal form.** -/
theorem normPat_normBelow (T : GTheory Sig) (t : Sig.GTermPattern) :
    Search.normPat T (normBelow T t) = Search.normPat T t := by
  unfold Search.normPat
  rw [normTerm_encode_normBelow]

/-- The open normal form is taken for itself where it is taken for a term. -/
theorem normAccepts_self {T : GTheory Sig} {t : Sig.GTermPattern}
    (h : normAccepts (Search.normPat T t) t = true) :
    normAccepts (Search.normPat T (Search.normPat T t)) (Search.normPat T t) = true := by
  rw [normPat_idem]
  simp only [normAccepts_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h ⊢
  exact ⟨⟨h.1.1, fun _ hm => hm⟩, fun _ hx => hx⟩

/-- **Where the normal form is not taken for a term, it is not taken for its reading either**:
the reading has the term's normal form (`normPat_normBelow`) and names less. -/
theorem not_accepts_normBelow {T : GTheory Sig} {t : Sig.GTermPattern}
    (h : normAccepts (Search.normPat T t) t = false) :
    normAccepts (Search.normPat T (normBelow T t)) (normBelow T t) = false := by
  rw [Bool.eq_false_iff]
  intro hc
  rw [normPat_normBelow] at hc
  have hmono : normAccepts (Search.normPat T t) t = true := by
    simp only [normAccepts_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc ⊢
    exact ⟨⟨hc.1.1, fun m hm => mem_metas_normBelow T (hc.1.2 m hm)⟩,
      fun x hx => mem_leaves_normBelow T (hc.2 x hx)⟩
  rw [h] at hmono
  cases hmono

/-- The reading of an atom is its own reading. -/
theorem normBelow_idem_atom (T : GTheory Sig) (t : Sig.GTermPattern) (ht : belowArgs T t = t) :
    normBelow T (normBelow T t) = normBelow T t := by
  cases h : normAccepts (Search.normPat T t) t
  · rw [normBelow_of_not_accepts h, ht]
    exact (normBelow_of_not_accepts h).trans ht
  · rw [normBelow_of_accepts h, normBelow_of_accepts (normAccepts_self h), normPat_idem]

/-- **The reading of a term is its own reading**: the open normal form is its own and is taken
for itself; a head whose normal form is not taken keeps it so over its arguments read, since the
reading names nothing the term does not. -/
theorem normBelow_idem (T : GTheory Sig) :
    ∀ t : Sig.GTermPattern, normBelow T (normBelow T t) = normBelow T t := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      cases h : normAccepts (Search.normPat T (.func f args)) (.func f args)
      · rw [normBelow_of_not_accepts (not_accepts_normBelow h), normBelow_of_not_accepts h]
        simp only [belowArgs, List.map_map]
        congr 1
        exact List.map_congr_left fun q hq => ih q hq
      · rw [normBelow_of_accepts h, normBelow_of_accepts (normAccepts_self h), normPat_idem]
  | metaVar m => exact normBelow_idem_atom T _ rfl
  | fresh n => exact normBelow_idem_atom T _ rfl
  | const c => exact normBelow_idem_atom T _ rfl

/-- A term without destructors is its own open normal form, over a carrier that normalizes an
application of a constructor argument by argument. -/
theorem normPat_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors)
    {t : Sig.GTermPattern} (ht : t.constructorOnly = true) : Search.normPat T t = t := by
  unfold Search.normPat
  rw [normTerm_encode_of_constructorOnly hT _ ht, GTermPattern.decode_encode]

/-- **A term without destructors is read as it stands**, over a carrier that normalizes an
application of a constructor argument by argument: it is its own open normal form. -/
theorem normBelow_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors) :
    ∀ {t : Sig.GTermPattern}, t.constructorOnly = true → normBelow T t = t := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      intro ht
      rw [normBelow_eq, normPat_of_constructorOnly hT ht]
      split
      · rfl
      · rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at ht
        show GTermPattern.func f (args.map (normBelow T)) = _
        congr 1
        exact (List.map_congr_left fun q hq => ih q hq (ht.2 q hq)).trans (List.map_id _)
  | metaVar _ | fresh _ | const _ =>
      intro ht
      rw [normBelow_eq, normPat_of_constructorOnly hT ht]
      split <;> rfl

/-- **A term of a node's fact as the engine reads it evaluates like the term.** -/
theorem normTerm_eval_normNodeTerm (T : GTheory Sig) (t : Sig.GTermPattern)
    (tv : Sig.TermValuation) : T.normTerm ((normNodeTerm T t).eval tv) = T.normTerm (t.eval tv) := by
  unfold normNodeTerm
  split
  · rfl
  · exact normTerm_eval_normBelow T tv t

/-- **A term without destructors is read as it stands**, over a carrier that normalizes an
application of a constructor argument by argument. -/
theorem normNodeTerm_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors)
    {t : Sig.GTermPattern} (ht : t.constructorOnly = true) : normNodeTerm T t = t := by
  unfold normNodeTerm
  split
  · rfl
  · exact normBelow_of_constructorOnly hT ht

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
  · exact mem_metas_normBelow T h

/-- **A term as the engine reads it is read as itself**: the reading is idempotent. -/
theorem normNodeTerm_idem (T : GTheory Sig) (t : Sig.GTermPattern) :
    normNodeTerm T (normNodeTerm T t) = normNodeTerm T t := by
  unfold normNodeTerm
  split
  · rfl
  · exact normBelow_idem T t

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
