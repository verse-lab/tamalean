module

public import Tamalean.Metatheory.Theories.PerSymbol.NonCancelling
public import Tamalean.Metatheory.Theories.PerSymbol.Match
public import Tamalean.Metatheory.Theories.Extracting

/-!
# A theory described per symbol whose rule at one symbol extracts an argument

The built-in criteria over a theory whose rule at one symbol `d` extracts
(`Theories.Extracting`) need the theory's laws for the model's carrier (`Extracting.Laws`) and the
construction laws.  Both follow from the theory's table, which the kernel checks
(`extractingB`):

* **`d`'s entry is one rule `d(C(ps), qs) ⇒ x`**, with `x` one of `ps` and `C` kept.  The rule
  fires only on an application of `C`, and extracts one of its arguments (`fires_spec`); so never
  on one of another kept symbol (`Laws.stuck`).
* **every other entry cancels at most to an argument** (`entryOkB`), and the unit of an
  associative and commutative symbol is not `C`;
* **a linear merge into `C`** at position `i` has at `i` of `ps` a variable that occurs nowhere
  else in the rule's left side, so the rule fires on the merge of two atoms where it fires on
  each.

What the rule extracts from a term made by a normal application at another symbol is then made
(`tableRoute`, `route_ok`) from one of the application's arguments, from what the rule extracts
from one, or, for a merge into `C` at the position the rule extracts, by the merge's sum of what
it extracts from the two atoms.  For the homomorphic tally, `henc(m, k)` gives `m`, and `hadd` of
`henc(m₁, k)` and `henc(m₂, k)` gives `padd(m₁, m₂)`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.PerSymbol

open Tamalean.Engine Tamalean.Metatheory
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)

variable {TSig : GTermSignature}

/-! ## The check -/

/-- The parts of a rule `d(C(ps), qs) ⇒ x` at `d`: `C`, `ps`, `qs` and `x`. -/
def extractParts (d : TSig.FunSym) :
    GTermPattern TSig × GTermPattern TSig →
      Option (TSig.FunSym × List (GTermPattern TSig) × List (GTermPattern TSig) × TermMetaId)
  | (.func d' (.func C ps :: qs), .metaVar x) => if d' = d then some (C, ps, qs, x) else none
  | _ => none

/-- The rule at `d`, where `d`'s entry is one rule `d(C(ps), qs) ⇒ x`. -/
def extractRule (P : PerSymbol TSig) (d : TSig.FunSym) :
    Option (TSig.FunSym × List (GTermPattern TSig) × List (GTermPattern TSig) × TermMetaId) :=
  match P.lookup d with
  | some (.root (.rules [e])) => extractParts d e
  | _ => none

/-- At position `i` of `ps`, a variable that occurs nowhere else in `ps` and `qs`. -/
def linearAt (ps qs : List (GTermPattern TSig)) (i : Nat) : Bool :=
  match ps[i]? with
  | some (.metaVar y) =>
      (ps.eraseIdx i).all (fun p => !p.metas.contains y) && qs.all (fun q => !q.metas.contains y)
  | _ => false

/-- **An entry next to the rule `d(C(ps), qs) ⇒ x`**: one that cancels at most to an argument
(`entryOkB`), whose unit, at an associative and commutative symbol, is not `C`, and whose linear
merge into `C` is linear in the rule too (`linearAt`). -/
def sideOkB (P : PerSymbol TSig) (C : TSig.FunSym) (ps qs : List (GTermPattern TSig))
    (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .ac u m => entryOkB P f (.ac u m) && !decide (u = C) &&
      match m with
      | some (.linear g _ i _ _) => !decide (g = C) || linearAt ps qs i
      | _ => true
  | k => entryOkB P f k

/-- **The kernel's check of a table whose rule at `d` extracts**: `d`'s entry is one rule
`d(C(ps), qs) ⇒ x`, with `x` one of `ps`, `C` kept and other than `d`, and every other entry is
one next to the rule (`sideOkB`). -/
def extractingB (P : PerSymbol TSig) (d : TSig.FunSym) : Bool :=
  match extractRule P d with
  | some (C, ps, qs, x) =>
      !decide (C = d) && keptAt P C && decide (qs.length + 1 = TSig.funArity d) &&
        decide (GTerm.metaVar x ∈ ps) &&
        P.entries.all fun e => decide (e.1 = d) || sideOkB P C ps qs e.1 e.2
  | none => false

/-- **What the check says of the table**, with the rule `d(C(ps), qs) ⇒ x`. -/
structure Extractor (P : PerSymbol TSig) (d C : TSig.FunSym) (ps qs : List (GTermPattern TSig))
    (x : TermMetaId) : Prop where
  lookup : P.lookup d = some (.root (.rules [(.func d (.func C ps :: qs), .metaVar x)]))
  ne : C ≠ d
  kept : P.lookup C = some .kept
  arity : qs.length + 1 = TSig.funArity d
  mem : GTerm.metaVar x ∈ ps
  side : ∀ f k, P.lookup f = some k → f ≠ d → sideOkB P C ps qs f k = true

theorem extractParts_some {d : TSig.FunSym} {e : GTermPattern TSig × GTermPattern TSig}
    {C : TSig.FunSym} {ps qs : List (GTermPattern TSig)} {x : TermMetaId}
    (h : extractParts d e = some (C, ps, qs, x)) :
    e = (.func d (.func C ps :: qs), .metaVar x) := by
  unfold extractParts at h
  split at h
  · split at h
    · rename_i hd
      cases h
      subst hd
      rfl
    · cases h
  · cases h

theorem extractor_of_check {P : PerSymbol TSig} {d : TSig.FunSym} {C : TSig.FunSym}
    {ps qs : List (GTermPattern TSig)} {x : TermMetaId}
    (hr : extractRule P d = some (C, ps, qs, x)) (hc : extractingB P d = true) :
    Extractor P d C ps qs x := by
  unfold extractingB at hc
  rw [hr] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨hne, hkept⟩, har⟩, hmem⟩, hall⟩ := hc
  have hl : P.lookup d = some (.root (.rules [(.func d (.func C ps :: qs), .metaVar x)])) := by
    unfold extractRule at hr
    split at hr
    · next e he => rw [he, extractParts_some hr]
    · cases hr
  refine ⟨hl, hne, lookup_of_keptAt hkept, har, hmem, fun f k hk hfd => ?_⟩
  rcases hall (f, k) (mem_of_lookup hk) with h | h
  · exact absurd h hfd
  · exact h

theorem entryOkB_of_sideOkB {P : PerSymbol TSig} {C f : TSig.FunSym}
    {ps qs : List (GTermPattern TSig)} {k : SymbolNorm TSig} (h : sideOkB P C ps qs f k = true) :
    entryOkB P f k = true := by
  cases k <;> simp_all [sideOkB]

/-! ## Positions in a list -/

theorem getElem?_argPut_self {α : Type} (v : α) :
    ∀ {i : Nat} {k : List α}, i ≤ k.length → (argPut i v k)[i]? = some v
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (by simp)
  | i + 1, _ :: k, h => getElem?_argPut_self v (i := i) (k := k) (by simpa using h)

theorem argPut_set {α : Type} (v w : α) :
    ∀ {i : Nat} {k : List α}, i ≤ k.length → (argPut i v k).set i w = argPut i w k
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (by simp)
  | i + 1, a :: k, h => by
      change (a :: argPut i v k).set (i + 1) w = a :: argPut i w k
      rw [List.set_cons_succ, argPut_set v w (i := i) (k := k) (by simpa using h)]

/-! ## A sum that is one atom -/

section SumCases

variable {M : Merge TSig} {E : Equations TSig} {op u : TSig.FunSym} {inT : TSig.FunSym → Bool}
  {Q : GTerm TSig → Prop} {nm : NormConstructor TSig}

/-- Inserting an atom does not shorten a list, where merges never cancel. -/
theorem length_le_ins (hnc : ∀ g g', Q g → Q g' → Mergeable M g g' → (M.combine g g').isSome)
    {f : GTerm TSig} (hf : Q f) {R : List (GTerm TSig)} (hR : ∀ v ∈ R, Q v) :
    R.length ≤ (M.ins f R).length := by
  rcases ins_cases f R with ⟨l₁, g, l₂, rfl, -, hm, hi⟩ | ⟨-, hi⟩
  · rw [hi]
    obtain ⟨h, hc⟩ := Option.isSome_iff_exists.mp (hnc g f (hR g (by simp)) hf hm)
    simp [hc]
  · rw [hi]; simp

theorem length_le_foldr_ins (hM : MergeLaws M E op u inT Q)
    (hnc : ∀ g g', Q g → Q g' → Mergeable M g g' → (M.combine g g').isSome)
    {R : List (GTerm TSig)} (hR : ∀ v ∈ R, Q v) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, Q v) → R.length ≤ (L.foldr M.ins R).length
  | [], _ => le_refl _
  | b :: L, hL => by
      rw [List.foldr_cons]
      exact (length_le_foldr_ins hM hnc hR fun w hw => hL w (by simp [hw])).trans
        (length_le_ins hnc (hL b (by simp))
          (forall_foldr_ins_Q hM hR fun w hw => hL w (by simp [hw])))

variable (hop' : ∀ a b, nm op [a, b] = M.sum op u a b)
  (hM : MergeLaws M E op u inT (CanonAtom nm op u))
  (hnc : ∀ g g', CanonAtom nm op u g → CanonAtom nm op u g' → Mergeable M g g' →
    (M.combine g g').isSome)
include hop' hM hnc

/-- `t` is an application of `op` or of `u`. -/
abbrev headOpUnit (op u : TSig.FunSym) : GTerm TSig → Bool := headIn fun f => decide (f = op) || decide (f = u)

omit hop' hM hnc in
/-- A sum that is no application of `op` or `u` is the one atom of its summands' atoms
inserted. -/
theorem foldr_ins_single {a b : GTerm TSig} (h : headOpUnit op u (M.sum op u a b) = false) :
    (xflat op u a ++ xflat op u b).foldr M.ins [] = [M.sum op u a b] := by
  obtain ⟨x, hx⟩ := headIn_encode (inT := fun f => decide (f = op) || decide (f = u)) (by simp)
    (by simp) (insertAll ((xflat op u a ++ xflat op u b).foldr M.ins []) []) h
  have hperm := perm_insertAll_nil ((xflat op u a ++ xflat op u b).foldr M.ins [])
  rw [hx] at hperm
  have hsum : M.sum op u a b = x := by
    change encode op u (insertAll _ []) = x
    rw [hx]; rfl
  rw [hsum]
  exact List.perm_singleton.mp hperm.symm

/-- The second summand of such a sum has at most one atom. -/
theorem length_xflat_le {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b)
    (h : headOpUnit op u (M.sum op u a b) = false) : (xflat op u b).length ≤ 1 := by
  have hQ := canon_xflat_pair hop' hM ha hb
  have h1 := length_le_foldr_ins hM hnc (R := (xflat op u b).foldr M.ins [])
    (forall_foldr_ins_Q hM (by simp) fun v hv => hQ v (List.mem_append_right _ hv))
    (L := xflat op u a) fun v hv => hQ v (List.mem_append_left _ hv)
  rw [← List.foldr_append, foldr_ins_single h] at h1
  rw [← (foldr_ins_perm (canon_xflat hop' hM b hb).2.2).length_eq]
  simpa using h1

/-- **A sum that is no application of `op` or `u`** is one of its summands, or the merge of the
two, each one atom. -/
theorem sum_cases {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b)
    (h : headOpUnit op u (M.sum op u a b) = false) :
    M.sum op u a b = a ∨ M.sum op u a b = b ∨
      (Mergeable M a b ∧ M.combine a b = some (M.sum op u a b)) := by
  have hQ := canon_xflat_pair hop' hM ha hb
  have hQa : ∀ v ∈ xflat op u a, CanonAtom nm op u v := fun v hv =>
    hQ v (List.mem_append_left _ hv)
  have hQb : ∀ v ∈ xflat op u b, CanonAtom nm op u v := fun v hv =>
    hQ v (List.mem_append_right _ hv)
  have hcomm : M.sum op u a b = M.sum op u b a := sum_comm hM hQa hQb
  have hb1 := length_xflat_le hop' hM hnc ha hb h
  have ha1 := length_xflat_le hop' hM hnc hb ha (hcomm ▸ h)
  have hL := foldr_ins_single h
  have hea := encode_xflat hop' hM a ha
  have heb := encode_xflat hop' hM b hb
  rcases hA : xflat op u a with _ | ⟨ya, _ | ⟨_, _⟩⟩
  · -- `a` is the unit: the sum is `b`
    rw [hA, List.nil_append] at hL
    rcases hB : xflat op u b with _ | ⟨yb, _ | ⟨_, _⟩⟩
    · rw [hB] at hL; cases hL
    · rw [hB] at hL heb
      have hy : yb = M.sum op u a b := by simpa [Merge.ins] using hL
      have hyb : yb = b := heb
      exact .inr (.inl (hy.symm.trans hyb))
    · rw [hB] at hb1; simp at hb1
  · rcases hB : xflat op u b with _ | ⟨yb, _ | ⟨_, _⟩⟩
    · -- `b` is the unit: the sum is `a`
      rw [hA, hB] at hL
      rw [hA] at hea
      have hy : ya = M.sum op u a b := by simpa [Merge.ins] using hL
      have hya : ya = a := hea
      exact .inl (hy.symm.trans hya)
    · -- each is one atom, and they merge
      rw [hA, hB] at hL
      rw [hA] at hea
      rw [hB] at heb
      have hya : ya = a := hea
      have hyb : yb = b := heb
      subst hya hyb
      have h0 : M.ins yb [] = [yb] := rfl
      simp only [List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil] at hL
      rw [h0] at hL
      rcases ins_cases (M := M) ya [yb] with ⟨l₁, g, l₂, hR, -, hm, hi⟩ | ⟨-, hi⟩
      · obtain ⟨h1, h2, h3⟩ : l₁ = [] ∧ g = yb ∧ l₂ = [] := by
          rcases l₁ with _ | ⟨_, _ | _⟩ <;> simp_all
        rw [h1, h2, h3, List.nil_append, List.append_nil] at hi
        rw [h2] at hm
        rw [hi] at hL
        have hc : M.combine yb ya = some (M.sum op u ya yb) := by
          cases hcb : M.combine yb ya with
          | none => rw [hcb] at hL; cases hL
          | some w => rw [hcb] at hL; simp at hL; rw [hL]
        refine .inr (.inr ⟨mergeable_comm.mp hm, ?_⟩)
        rw [hM.comm ya yb (hQa ya (by rw [hA]; simp)) (hQb yb (by rw [hB]; simp))
          (mergeable_comm.mp hm), hc]
      · rw [hi] at hL
        simp at hL
    · rw [hB] at hb1; simp at hb1
  · rw [hA] at ha1; simp at ha1

end SumCases

/-! ## The carrier of a model -/

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : PerSymbol Sig.toGTermSignature} {E rules : Equations Sig.toGTermSignature}
  (h : Laws P E rules) {T : GTheory Sig} (hT : TableCarrier T P)
  {d C : Sig.FunSym} {ps qs : List (GTermPattern Sig.toGTermSignature)} {x : TermMetaId}

/-- **How what the rule at `d` extracts from `nf(g(gargs))` is made**: from the argument it is,
if it is one; at `C`, the argument the rule extracts; at a symbol with a linear merge, at the
position the rule extracts, the merge's sum of what it extracts from the two summands, and
elsewhere what it extracts from the first. -/
def tableRoute (nf : Sig.GTerm → Sig.GTerm) (P : PerSymbol Sig.toGTermSignature) (d g : Sig.FunSym)
    (gargs _keys : List Sig.GTerm) : Extracting.Route Sig :=
  if nf (.func g gargs) ∈ gargs then .part (.ext (gargs.idxOf (nf (.func g gargs))))
  else
    match extractRule P d with
    | some (C, ps, _, x) =>
        if g = C then .part (.arg (ps.idxOf (.metaVar x)))
        else
          match P.lookup g with
          | some (.ac _ (some (.linear _ _ i hs _))) =>
              if i = ps.idxOf (.metaVar x) then .app hs [.ext 0, .ext 1] else .part (.ext 0)
          | _ => .part (.arg 0)
    | none => .part (.arg 0)

omit [Destructors Sig.toGTermSignature] in
theorem layer_iff {f : Sig.FunSym} : layer P f = true ↔ P.isOpaque f = false := by
  simp [layer]

include hT in
/-- **Where the rule fires** on normal arguments, they are an instance of its left side, and it
extracts the value of `x`. -/
theorem fires_spec (X : Extractor P d C ps qs x) {c : Sig.GTerm} {keys : List Sig.GTerm}
    (hcn : T.normTerm c = c)
    (hkn : ∀ k ∈ keys, T.normTerm k = k)
    (hf : extractingFires T d (c :: keys) = true) :
    ∃ σ : TermValuation Sig.toGTermSignature, GTerm.func C (ps.map (·.eval σ)) = c ∧
      qs.map (·.eval σ) = keys ∧ Extracting.extract T d c keys = σ x := by
  have hn : ∀ a ∈ c :: keys, T.normTerm a = a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hcn
    · exact hkn a ha
  have he : T.normTerm (.func d (c :: keys)) =
      (rewriteBy (.func d (c :: keys)) [(.func d (.func C ps :: qs), .metaVar x)]).getD
        (.func d (c :: keys)) := by
    rw [hT.normTerm_layer (isOpaque_of_lookup X.lookup) hn, top_root X.lookup]
    rfl
  unfold extractingFires at hf
  rw [he] at hf
  cases hrw : rewriteBy (.func d (c :: keys)) [(.func d (.func C ps :: qs), .metaVar x)] with
  | none => rw [hrw] at hf; simp at hf
  | some t =>
      obtain ⟨e, he', b, hb, rfl⟩ := rewriteBy_some hrw
      rw [List.mem_singleton] at he'
      subst he'
      have hev := (matchPat_sound _ _ [] b hb).2.2
      simp only [GTermPattern.eval_func, List.map_cons, GTerm.func.injEq, List.cons.injEq] at hev
      refine ⟨b.val, hev.2.1, hev.2.2, ?_⟩
      change T.normTerm (.func d (c :: keys)) = _
      rw [he, hrw]
      rfl

include hT in
/-- **The rule fires on an instance of its left side** at normal values, and extracts the value
of `x`. -/
theorem fires_of_eval (X : Extractor P d C ps qs x) (σ : TermValuation Sig.toGTermSignature)
    {c : Sig.GTerm} {keys : List Sig.GTerm} (hcσ : GTerm.func C (ps.map (·.eval σ)) = c)
    (hkσ : qs.map (·.eval σ) = keys) (hcn : T.normTerm c = c)
    (hkn : ∀ k ∈ keys, T.normTerm k = k) :
    extractingFires T d (c :: keys) = true ∧
      Extracting.extract T d c keys = σ x := by
  have hn : ∀ a ∈ c :: keys, T.normTerm a = a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hcn
    · exact hkn a ha
  have hl : (GTerm.func d (GTerm.func C ps :: qs)).eval σ = .func d (c :: keys) := by
    simp [← hcσ, ← hkσ]
  have hrw := rewriteBy_eval σ (l := .func d (.func C ps :: qs)) (r := .metaVar x)
    (fun z hz => by
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hz
      subst hz
      simp only [GTermPattern.metas_func, List.flatMap_cons, List.mem_append, List.mem_flatMap]
      exact .inl ⟨_, X.mem, by simp⟩)
    (List.pairwise_singleton _ _) (List.mem_singleton_self _)
  rw [hl] at hrw
  have heq : T.normTerm (.func d (c :: keys)) = σ x := by
    rw [hT.normTerm_layer (isOpaque_of_lookup X.lookup) hn, top_root X.lookup]
    change (rewriteBy _ _).getD _ = _
    rw [hrw]
    rfl
  refine ⟨?_, heq⟩
  unfold extractingFires
  rw [heq]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro hx
  have h1 : sizeOf (σ x) < sizeOf (ps.map (·.eval σ)) :=
    List.sizeOf_lt_of_mem (List.mem_map.mpr ⟨_, X.mem, rfl⟩)
  have h2 : sizeOf c < sizeOf (c :: keys) := List.sizeOf_lt_of_mem (List.mem_cons_self ..)
  have h3 := congrArg sizeOf hx
  have h4 : sizeOf c = 1 + sizeOf C + sizeOf (ps.map (·.eval σ)) := by
    rw [← hcσ, GTerm.func.sizeOf_spec]
  simp only [GTerm.func.sizeOf_spec] at h3
  omega

include h hT in
/-- **What the rule extracts from a term a normal application at another symbol made is made as
`tableRoute` says.** -/
theorem route_ok (X : Extractor P d C ps qs x) (hr : extractRule P d = some (C, ps, qs, x))
    {g : Sig.FunSym} (hg : layer P g = true) (hgd : g ≠ d)
    {gargs : List Sig.GTerm} (hargs : ∀ a ∈ gargs, T.normTerm a = a)
    {keys : List Sig.GTerm} (hkeys : ∀ k ∈ keys, T.normTerm k = k)
    (hfire : extractingFires T d
      (T.normTerm (.func g gargs) :: keys) = true) :
    (tableRoute T.normTerm P d g gargs keys).Ok T
      (layer P) d gargs keys
      (Extracting.extract T d
        (T.normTerm (.func g gargs)) keys) := by
  have hgo : P.isOpaque g = false := layer_iff.mp hg
  have hnf : T.normTerm (.func g gargs) = P.top g gargs :=
    hT.normTerm_layer hgo hargs
  unfold tableRoute
  by_cases hin : T.normTerm (.func g gargs) ∈ gargs
  · -- the argument it is
    rw [ite_eq_left hin]
    have hlt := List.idxOf_lt_length_of_mem hin
    have hget : gargs.getD (gargs.idxOf (T.normTerm (.func g gargs))) (.const "")
        = T.normTerm (.func g gargs) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_idxOf hlt]
    exact ⟨⟨hlt, by rw [hget]; exact hfire⟩, by simp only [Extracting.Part.value, hget]⟩
  rw [ite_eq_right hin, hr]
  dsimp only
  obtain ⟨σ, hcσ, hkσ, hxσ⟩ :=
    fires_spec hT X (T.normTerm_idempotent _) hkeys hfire
  rw [hnf] at hcσ
  obtain ⟨k, hk⟩ := lookup_of_layer (P := P) (by simpa [layer] using hgo)
  have hside := X.side g k hk hgd
  have hj := List.idxOf_lt_length_of_mem X.mem
  have hpj : ps[ps.idxOf (GTerm.metaVar x)] = .metaVar x := List.getElem_idxOf hj
  by_cases hgC : g = C
  · -- at `C`, the argument the rule extracts
    subst hgC
    rw [ite_eq_left rfl]
    rw [top_kept X.kept] at hcσ
    have hgs : ps.map (·.eval σ) = gargs := (GTerm.func.inj hcσ).2
    have hj' : ps.idxOf (GTerm.metaVar x) < gargs.length := by
      rw [← hgs, List.length_map]; exact hj
    refine ⟨hj', ?_⟩
    simp only [Extracting.Part.value]
    rw [hxσ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    simp only [← hgs, List.getElem_map, hpj, GTermPattern.eval_metaVar]
  rw [ite_eq_right hgC, hk]
  have hhead : ∀ {args'}, P.top g gargs = .func g args' → False := fun he => by
    rw [he] at hcσ
    exact hgC (GTerm.func.inj hcσ).1.symm
  cases k with
  | kept => exact (hhead (top_kept hk gargs)).elim
  | acOnly =>
      exfalso
      rw [top_acOnly hk] at hcσ
      rcases gargs with _ | ⟨a, _ | ⟨b, _ | ⟨c', rest⟩⟩⟩
      · exact hhead (by rw [top_acOnly hk, AC.acTop_len _ _ _ (by simp)])
      · exact hhead (by rw [top_acOnly hk, AC.acTop_len _ _ _ (by simp)])
      · obtain ⟨c0, y, cs, -, he⟩ :=
          AC.acTop_ac (f := g) (d := ⟨g⟩) (AC.acSpec₁ g) (acSpec₁_declFor g) a b
        have hr' : Spine.rebuild g c0 (y :: cs) = Spine.rebuild g (.func g [c0, y]) cs := rfl
        rw [he, hr'] at hcσ
        have := headIn_rebuild (inT := fun f => decide (f = g)) (op := g) (by simp) cs (.func g [c0, y])
          (by simp [headIn])
        rw [← hcσ] at this
        simp [headIn, Ne.symm hgC] at this
      · exact hhead (by rw [top_acOnly hk, AC.acTop_len _ _ _ (by simp)])
  | ac u m =>
      have hside' := hside
      simp only [sideOkB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hside'
      obtain ⟨⟨he, huC⟩, hmerge⟩ := hside'
      rcases gargs with _ | ⟨a, _ | ⟨b, _ | ⟨c', rest⟩⟩⟩
      · exact (hhead (top_ac_of_length hk (by simp))).elim
      · exact (hhead (top_ac_of_length hk (by simp))).elim
      swap
      · exact (hhead (top_ac_of_length hk (by simp))).elim
      -- two summands: one of them, or the merge of two atoms
      rw [top_ac hk] at hcσ
      have hsym := symbolNonCancelling_of_entryOkB he
      have hna : T.normTerm a = a := hargs a (by simp)
      have hnb : T.normTerm b = b := hargs b (by simp)
      have hh : headOpUnit g u ((acMerge P u m).sum g u a b) = false := by
        rw [← hcσ]
        simp [headIn, Ne.symm hgC, Ne.symm huC]
      rcases sum_cases (ac_top h hk) (ac_merge h hk)
          (fun g₁ g₂ h₁ h₂ hm => by obtain ⟨w, hw, -⟩ := hsym g₁ g₂ h₁ h₂ hm; simp [hw])
          (hT.canon hna) (hT.canon hnb) hh with
        hs | hs | ⟨hm, hcomb⟩
      · exact absurd (by rw [hnf, top_ac hk, hs]; simp) hin
      · exact absurd (by rw [hnf, top_ac hk, hs]; simp) hin
      rcases m with _ | mf
      · exact absurd hm (not_mergeable_noKeys a b)
      rcases mf with ⟨g', n, i, hs', _ | o⟩ | _ | R | Mf <;>
        try (simp [entryOkB] at he; done)
      simp only [entryOkB, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨⟨⟨⟨-, -⟩, hg'⟩, hgn⟩, hin'⟩, hhs⟩ := he
      split at hhs
      swap
      · cases hhs
      rename_i u' hhl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhs
      change Mergeable (Merge.linear P.baseTop u g' n i hs' none) a b at hm
      change (Merge.linear P.baseTop u g' n i hs' none).combine a b = some _ at hcomb
      obtain ⟨ka, va, vb, hsa, hsb⟩ := linear_mergeable.mp hm
      rw [linear_combine hsa hsb] at hcomb
      obtain ⟨hsum, -⟩ := linBuild_some.mp hcomb
      rw [baseTop_of_lookup (lookup_of_keptAt hg')] at hsum
      change _ = GTerm.func g' _ at hsum
      rw [hsum] at hcσ
      obtain ⟨hCg, hpsσ⟩ := GTerm.func.inj hcσ
      subst hCg
      have hlin : linearAt ps qs i = true := by simpa using hmerge
      unfold linearAt at hlin
      split at hlin
      swap
      · cases hlin
      rename_i y hy
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hlin
      have hlp : ∀ p ∈ ps.eraseIdx i, y ∉ p.metas := fun p hp => by simpa using hlin.1 p hp
      have hlq : ∀ q ∈ qs, y ∉ q.metas := fun q hq => by simpa using hlin.2 q hq
      obtain ⟨hilt, hyi⟩ := List.getElem?_eq_some_iff.mp hy
      -- each summand is an instance of the rule's left side
      have hsplit : ∀ {t v}, linSplit C n i none t = some (ka, v) → t = .func C (argPut i v ka) :=
        fun hst => by
          rcases linSplit_cases hst with ⟨he', -⟩ | ⟨-, -, o, ho, -⟩
          · exact he'
          · cases ho
      have hka : ka.length + 1 = n := by
        rcases linSplit_cases hsa with ⟨-, hl⟩ | ⟨-, -, o, ho, -⟩
        · exact hl
        · cases ho
      have hile : i ≤ ka.length := by omega
      have hinst : ∀ v, ∃ σv : TermValuation Sig.toGTermSignature,
          ps.map (·.eval σv) = argPut i v ka ∧ qs.map (·.eval σv) = keys ∧ σv y = v ∧
            ∀ z, z ≠ y → σv z = σ z := by
        intro v
        refine ⟨fun z => if z = y then v else σ z, ?_, ?_, by simp, fun z hz => by simp [hz]⟩
        · calc ps.map (·.eval (fun z => if z = y then v else σ z))
                = (ps.map (·.eval σ)).set i v := by
                  apply List.ext_getElem (by simp)
                  intro k h1 h2
                  simp only [List.getElem_map, List.getElem_set]
                  split
                  · rename_i hki
                    subst hki
                    rw [hyi]
                    simp
                  · rename_i hki
                    apply GTermPattern.eval_congr
                    intro z hz
                    have hk' : k < ps.length := by simpa using h1
                    have hzy : z ≠ y := fun hzy => hlp ps[k]
                      (List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk', fun e => hki e.symm, rfl⟩)
                      (hzy ▸ hz)
                    simp [hzy]
            _ = argPut i v ka := by rw [hpsσ, argPut_set _ _ hile]
        · rw [← hkσ]
          refine List.map_congr_left fun q hq => GTermPattern.eval_congr q fun z hz => ?_
          have : z ≠ y := fun hzy => hlq q hq (hzy ▸ hz)
          simp [this]
      obtain ⟨σa, hpa, hqa, hya, hza⟩ := hinst va
      obtain ⟨σb, hpb, hqb, hyb, hzb⟩ := hinst vb
      have hfa := fires_of_eval hT X σa (c := a) (by rw [hpa, ← hsplit hsa]) hqa hna hkeys
      have hfb := fires_of_eval hT X σb (c := b) (by rw [hpb, ← hsplit hsb]) hqb hnb hkeys
      dsimp only
      by_cases hij : i = ps.idxOf (GTerm.metaVar x)
      · -- at the position the rule extracts: the merge's sum of what it extracts from each
        rw [ite_eq_left hij]
        have hxy : x = y := by
          have h1 : ps[ps.idxOf (GTerm.metaVar x)]? = some (.metaVar x) := by
            rw [List.getElem?_eq_getElem hj, hpj]
          rw [← hij, hy] at h1
          injection h1 with h2
          injection h2 with h3
          exact h3.symm
        subst hxy
        have hva : T.normTerm va = va :=
          T.subtermNormal a va hna
            (by rw [hsplit hsa]; exact .func (mem_argPut.mpr (.inl rfl)) (.refl _))
        have hvb : T.normTerm vb = vb :=
          T.subtermNormal b vb hnb
            (by rw [hsplit hsb]; exact .func (mem_argPut.mpr (.inl rfl)) (.refl _))
        refine ⟨layer_iff.mpr (isOpaque_of_lookup hhl), fun e => ?_, by simp [hhs.1],
          ?_, ?_⟩
        · rw [e, X.lookup] at hhl
          cases hhl
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨by simp, by simpa using hfa.1⟩
          · exact ⟨by simp, by simpa using hfb.1⟩
        · have e0 : [a, b].getD 0 (.const "") = a := rfl
          have e1 : [a, b].getD 1 (.const "") = b := rfl
          simp only [List.map_cons, List.map_nil, Extracting.Part.value]
          rw [e0, e1, hfa.2, hfb.2, hya, hyb, hxσ]
          rw [hT.normTerm_layer (isOpaque_of_lookup hhl) (by
            intro w hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact hva
            · exact hvb), top_mulN hhl]
          have hσy : σ x = P.baseTop hs' [va, vb] := by
            have h1 : (ps.map (·.eval σ))[i]? = some (σ x) := by
              rw [List.getElem?_map, hy]
              rfl
            rw [hpsσ, getElem?_argPut_self _ hile] at h1
            exact (Option.some.inj h1).symm
          rw [hσy, baseTop_of_lookup hhl]
          rfl
      · -- elsewhere: what it extracts from the first
        rw [ite_eq_right hij]
        have hxy : x ≠ y := fun hxy => hlp _
          (List.mem_eraseIdx_iff_getElem.mpr ⟨_, hj, fun e => hij e.symm, hpj⟩) (by simp [hxy])
        refine ⟨⟨by simp, by simpa using hfa.1⟩, ?_⟩
        have e0 : [a, b].getD 0 (.const "") = a := rfl
        simp only [Extracting.Part.value]
        rw [e0, hfa.2, hza x hxy, hxσ]
  | group _ _ _ | inverse _ _ | ring _ _ _ _ | root _ => simp [sideOkB, entryOkB] at hside

include h hT in
/-- **The theory's laws for a carrier that normalizes the table's symbols by it**, from the
kernel's check of the table. -/
def TableCarrier.extractingLaws (hx : extractingB P d = true) :
    Extracting.Laws T (layer P) d :=
  match hr : extractRule P d with
  | none => absurd hx (by unfold extractingB; rw [hr]; simp)
  | some (C, ps, qs, x) =>
    have X := extractor_of_check hr hx
    { route := tableRoute T.normTerm P d
      stuck := fun g => !decide (g = C) && keptAt P g
      inT_d := layer_iff.mpr (isOpaque_of_lookup X.lookup)
      arity_d := by have := X.arity; omega
      offLayer := fun g hg hgd args hargs hoff =>
        hT.offLayer_at h
          (fun k hk => symbolNonCancelling_of_entryOkB (entryOkB_of_sideOkB (X.side g k hk hgd))) hg args
          hargs hoff
      fires_onLayer := fun c keys hcn hkn hf => by
        obtain ⟨σ, hcσ, -, -⟩ := fires_spec hT X hcn hkn hf
        rw [← hcσ]
        exact layer_iff.mpr (isOpaque_of_lookup X.kept)
      fires_not_d := fun args keys _ hkn hf => by
        have hn : T.normTerm (.func d args) = .func d args := by
          simpa [extractingFires] using hf
        cases hf' : extractingFires T d (.func d args :: keys) with
        | false => rfl
        | true =>
            obtain ⟨σ, hcσ, -, -⟩ := fires_spec hT X hn hkn hf'
            exact absurd (GTerm.func.inj hcσ).1 X.ne
      stuck_spec := fun g hs args keys hkn => by
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not] at hs
        have hk := lookup_of_keptAt hs.2
        have hn : T.normTerm (.func g args) =
            .func g (args.map T.normTerm) := by
          rw [T.normFunc_congr g args (args.map T.normTerm)
            (by simp [Function.comp_def, T.normTerm_idempotent]),
            hT.normTerm_layer (isOpaque_of_lookup hk) (fun a ha => by
              obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
              exact T.normTerm_idempotent a'), top_kept hk]
        cases hf : extractingFires T d
            (T.normTerm (.func g args) :: keys) with
        | false => rfl
        | true =>
            obtain ⟨σ, hcσ, -, -⟩ :=
              fires_spec hT X (T.normTerm_idempotent _) hkn hf
            rw [hn] at hcσ
            exact absurd (GTerm.func.inj hcσ).1 (Ne.symm hs.1)
      route_ok := fun g hg hgd gargs _ hargs _ keys hkeys _ hfire =>
        route_ok h hT X hr hg hgd hargs hkeys hfire
      ext := fun g => if g = C then some (ps.idxOf (.metaVar x)) else none
      extracts := fun g k hk gargs keys hargs hkn hf => by
        by_cases hgC : g = C
        · subst hgC
          simp only [↓reduceIte, Option.some.injEq] at hk
          subst hk
          have hn : T.normTerm (.func g gargs) = .func g gargs := by
            rw [hT.normTerm_layer (isOpaque_of_lookup X.kept) hargs, top_kept X.kept]
          rw [hn] at hf ⊢
          obtain ⟨σ, hcσ, -, he⟩ := fires_spec hT X (hn ▸ T.normTerm_idempotent _) hkn hf
          rw [he, ← (GTerm.func.inj hcσ).2, List.getElem?_map,
            List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem X.mem),
            List.getElem_idxOf (List.idxOf_lt_length_of_mem X.mem)]
          rfl
        · simp [hgC] at hk }

omit [Destructors Sig.toGTermSignature] in
/-- **The rule at `d` keeps every closed property**: what it extracts is a subterm of its first
argument. -/
theorem extractor_keeps (X : Extractor P d C ps qs x) :
    SymbolKeeps P d (.root (.rules [(.func d (.func C ps :: qs), .metaVar x)])) :=
  symbolKeeps_of_projectsB (by
    simp only [projectsB, List.all_cons, List.all_nil, Bool.and_true, List.any_cons,
      GTermPattern.metas_func, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem,
      List.mem_flatMap]
    exact .inl ⟨_, X.mem, by simp⟩)

end Model

/-! ## The carrier of a model over the table -/

section Table

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : PerSymbol Sig.toGTermSignature} {E rules : Equations Sig.toGTermSignature}
  (h : Laws P E rules) (D : DestructorRules Sig.toGTermSignature)
  (hc : (rtheory P E rules h).Composable) (hd : D.DisjointFrom (rtheory P E rules h))
  {d : Sig.FunSym}

/-- The carrier of a model over the theory, with a layer of equations on it. -/
abbrev carrier : GTheory Sig :=
  GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)

/-- **The theory's laws for the model's carrier**, from the kernel's check of its table. -/
def extractingLaws (hx : extractingB P d = true) :
    Extracting.Laws (carrier h D hc hd) (RTheory.theorySymbol (rtheory P E rules h)) d :=
  (TableCarrier.withDestructors h D hc hd).extractingLaws h hx

/-- **The carrier of a model over the theory has the construction laws**, with any layer of
equations whose right-hand sides at constructors' heads are public constants or nullary
constructors, when the theory's symbols are constructors. -/
theorem extractingConstructionLaws (hx : extractingB P d = true)
    (hconsT : ∀ g, P.isOpaque g = false → Sig.isDestructor g = false)
    (hrhs : D.rhsConstructorB = true) : (carrier h D hc hd).ConstructionLaws := by
  cases hr : extractRule P d with
  | none => exact absurd hx (by unfold extractingB; rw [hr]; simp)
  | some r =>
      obtain ⟨C, ps, qs, x⟩ := r
      have X := extractor_of_check hr hx
      refine constructionLaws_withDestructors_of_keeps h D hc hd (fun f k hk => ?_) hconsT hrhs
      by_cases hfd : f = d
      · subst hfd
        rw [X.lookup] at hk
        cases hk
        exact extractor_keeps X
      · exact symbolKeeps_of_entryOkB h (entryOkB_of_sideOkB (X.side f k hk hfd))

end Table

end Tamalean.Metatheory.Theories.PerSymbol

namespace Tamalean.Metatheory.Theories

open Tamalean.Engine Tamalean.Metatheory

/-- **A theory whose rule at one symbol extracts an argument** (`Theories.Extracting`), with what
the built-in criteria need of the carrier of a model over it, with any layer of the model's
equations: the symbol (`extractor`), the theory's laws (`laws`), and the construction laws
(`constructionLaws`) when the theory's symbols are constructors and the layer's right-hand sides
at constructors' heads are public constants or nullary constructors, which the kernel decides per
model.  A theory described per symbol has it from the kernel's check of its table
(`ofCheck`). -/
class ExtractingTheory (Symbols : GTermSignature → Type)
    [T : NormalizedEquationalTheory Symbols] where
  extractor {TSig : GTermSignature} : Symbols TSig → TSig.FunSym
  laws {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (T.rtheory S)) :
    Extracting.Laws
      (GTheory.ofRTheory (RTheory.withDestructors (T.rtheory S) D (T.composable S) hd))
      (RTheory.theorySymbol (T.rtheory S)) (extractor S)
  constructionLaws {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (T.rtheory S)) :
    Sig.funSymbols.all (fun f => (T.rtheory S).isOpaque f || !Sig.isDestructor f) = true →
    D.rhsConstructorB = true →
    (GTheory.ofRTheory (RTheory.withDestructors (T.rtheory S) D (T.composable S) hd)).ConstructionLaws

/-- **A theory described per symbol whose table the kernel's check accepts**
(`PerSymbol.extractingB`): one rule at `d` that extracts an argument of a kept symbol, next to
entries that cancel at most to an argument. -/
@[instance_reducible]
def ExtractingTheory.ofCheck {Symbols : GTermSignature → Type} [EquationalTheory Symbols]
    (P : ∀ {TSig : GTermSignature}, Symbols TSig → PerSymbol TSig)
    (rules : ∀ {TSig : GTermSignature}, Symbols TSig → Equations TSig)
    (h : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      PerSymbol.Laws (P S) (EquationalTheory.equations S) (rules S))
    (d : ∀ {TSig : GTermSignature}, Symbols TSig → TSig.FunSym)
    (hc : ∀ {TSig : GTermSignature} (S : Symbols TSig), PerSymbol.extractingB (P S) (d S) = true) :
    @ExtractingTheory Symbols (NormalizedEquationalTheory.ofPerSymbol P rules h) :=
  @ExtractingTheory.mk Symbols (NormalizedEquationalTheory.ofPerSymbol P rules h) d
    (fun S D hd => PerSymbol.extractingLaws (h S) D _ hd (hc S))
    (fun {Sig} _ S D hd hb hrhs =>
      PerSymbol.extractingConstructionLaws (h S) D _ hd (hc S) (fun g hg => by
        have := List.all_eq_true.mp hb g (GTermSignature.funSymbols_complete _ g)
        change ((P S).isOpaque g || _) = true at this
        simpa [hg] using this) hrhs)

end Tamalean.Metatheory.Theories
