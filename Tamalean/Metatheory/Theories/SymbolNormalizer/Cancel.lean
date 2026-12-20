module

public import Tamalean.Metatheory.Theories.Xor.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.NonCancelling
public import Tamalean.Metatheory.Theories.Xor.Bag
public import Tamalean.Metatheory.Theories.Xor.Deduction
public import Tamalean.Metatheory.Theories.Xor.Composable

/-!
# A table's cancelling entry: xor's laws at its two symbols

An entry `op ↦ .ac u (some .cancel)` of a table, with `u ↦ .kept`, normalizes as xor at `op` and
`u`, whatever else the table holds: its step reads no other entry (`top_cancel`, the engine's
`xorTop`).  So the carrier of a model over the table, with any layer of the model's equations on
it, has what xor's closures read at `op` and `u` (`cancelCarrier_withDestructors`): its normal
forms are canonical for xor (`canon_withDestructors`), summand multiplicities add modulo 2, and a
normal form is determined by its summands.  These are xor's own facts (`Xor.Bag`), with the
table's normalizer in place of xor's.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Engine.Theories.Xor Tamalean.Metatheory.Theories.Xor

variable {TSig : GTermSignature} {P : SymbolNormalizer TSig} {op u : TSig.FunSym}

/-- **A cancelling entry normalizes as xor**, whatever else the table holds. -/
theorem top_cancel (hop : (op, .ac u (some .cancel)) ∈ P.entries) (args : List (GTerm TSig)) :
    P.top op args = xorTop op u op args := by
  rw [Xor.top_eq, top_of_lookup (lookup_of_mem hop), top_of_lookup (Xor.lookup_xr op u)]
  rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl

theorem xorTop_of_ne {f : TSig.FunSym} (hf : f ≠ op) (args : List (GTerm TSig)) :
    xorTop op u f args = .func f args := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [_, _] => simp [xorTop, hf]
  | _ :: _ :: _ :: _ => rfl

/-- **A term canonical for the table is canonical for xor** at the cancelling entry. -/
theorem canon_xorTop (hop : (op, .ac u (some .cancel)) ∈ P.entries) :
    ∀ {t : GTerm TSig}, Normalization.Canon P.top t → Normalization.Canon (xorTop op u) t
  | .fresh _, _ => trivial
  | .const _, _ => trivial
  | .func g bs, h => by
      obtain ⟨hbs, hfix⟩ := canon_func.mp h
      refine canon_func.mpr ⟨fun b hb => canon_xorTop hop (hbs b hb), ?_⟩
      by_cases hg : g = op
      · subst hg
        rw [← top_cancel hop]
        exact hfix
      · exact xorTop_of_ne hg bs

/-! ## Entries that keep every closed property -/

/-- A cancelling entry, binary with a constant unit. -/
def cancelOkB (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .ac u (some .cancel) => decide (TSig.funArity f = 2) && decide (TSig.funArity u = 0)
  | _ => false

/-- A group without a merge, binary with a unary inverse and a constant unit in the table, and
its inverse, unary and named by its group. -/
def groupOkB (P : SymbolNormalizer TSig) (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .group i u none => decide (TSig.funArity f = 2) && decide (TSig.funArity i = 1) &&
      decide (TSig.funArity u = 0) && !P.isOpaque i && !P.isOpaque u
  | .inverse m u => decide (TSig.funArity f = 1) && decide (TSig.funArity m = 2) &&
      decide (TSig.funArity u = 0) && !P.isOpaque u &&
      match P.lookup m with
      | some (.group f' u' none) => decide (f' = f) && decide (u' = u)
      | _ => false
  | _ => false

/-- **The entries that keep every closed property**, decided per entry: those that cancel at most
to an argument (`entryOkB`), a cancelling entry, whose merge combines nothing, a group without a
merge and its inverse, whose normal forms are built from atoms of the arguments, and a rule that
yields an argument's subterm (`projectsB`). -/
def keepsB (P : SymbolNormalizer TSig) : Bool :=
  P.entries.all fun e =>
    entryOkB P e.1 e.2 || cancelOkB e.1 e.2 || groupOkB P e.1 e.2 || projectsB e.1 e.2

theorem keeps_of_check {E rules : Equations TSig} (h : LawfulSymbolNormalizer P E rules)
    (hc : keepsB P = true) :
    ∀ f k, P.lookup f = some k → SymbolKeeps P f k := by
  intro f k hk
  have e := List.all_eq_true.mp hc (f, k) (mem_of_lookup hk)
  rcases Bool.or_eq_true_iff.mp e with e | e
  swap
  · exact symbolKeeps_of_projectsB e
  rcases Bool.or_eq_true_iff.mp e with e | e
  · rcases Bool.or_eq_true_iff.mp e with e | e
    · exact symbolKeeps_of_entryOkB h e
    · match k, e with
      | .ac u (some .cancel), e =>
          simp only [cancelOkB, Bool.and_eq_true, decide_eq_true_eq] at e
          exact ⟨e.1, e.2, fun _ _ _ _ _ _ _ _ hc => by
            simp [acMerge, MergeForm.toMerge, Merge.cancel] at hc⟩
  · match k, e with
    | .group i u none, e =>
        simp only [groupOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
        exact ⟨e.1.1.1.1, e.1.1.1.2, e.1.1.2, e.1.2, e.2⟩
    | .inverse m u, e =>
        simp only [groupOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
        obtain ⟨⟨⟨⟨hf, hm⟩, hu⟩, huo⟩, hl⟩ := e
        refine ⟨hf, hm, hu, ?_, huo⟩
        split at hl
        · next f' u' hml =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
            rw [hml, hl.1, hl.2]
        · cases hl

/-- **An entry that cancels equal summands at `op`, with `u` kept.** -/
def cancelAtB (P : SymbolNormalizer TSig) (op u : TSig.FunSym) : Bool :=
  (match P.lookup op with
    | some (.ac u' (some .cancel)) => decide (u' = u)
    | _ => false) && keptAt P u

theorem cancelAt_of_check (h : cancelAtB P op u = true) :
    (op, .ac u (some .cancel)) ∈ P.entries ∧ (u, .kept) ∈ P.entries := by
  unfold cancelAtB at h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, mem_of_lookup (lookup_of_keptAt h.2)⟩
  have h1 := h.1
  split at h1
  · next u' hl =>
      obtain rfl : u' = u := by simpa using h1
      exact mem_of_lookup hl
  · cases h1

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : SymbolNormalizer Sig.toGTermSignature} {E rules : Equations Sig.toGTermSignature}
  (h : LawfulSymbolNormalizer P E rules) (D : DestructorRules Sig.toGTermSignature)
  (hc : (rtheory P E rules h).Composable) (hd : D.DisjointFrom (rtheory P E rules h))
  {op u : Sig.FunSym} (hop : (op, .ac u (some .cancel)) ∈ P.entries)
  (hu : (u, .kept) ∈ P.entries)
include hd hop

/-- The model's normalizer. -/
local notation "N" => norm (destrTop (rtheory P E rules h) D)

include hc in
/-- **The carrier's normal forms are canonical for xor** at the cancelling entry. -/
theorem canon_withDestructors (t : Sig.GTerm) : Xor.Canon op u (N t) :=
  (Xor.canon_iff op u _).mpr (canon_xorTop hop
    (canon_c_to_r (rtheory P E rules h) D hd (canon_norm (destrTop_topCanon _ D hc hd) t)))

/-- At the cancelling entry the model's normalizer is `xorTop` on the normalized arguments. -/
theorem norm_cancel (a b : Sig.GTerm) : N (.func op [a, b]) = xorTop op u op [N a, N b] := by
  rw [norm_func, destrTop_of_none _ D (ruleFor_of_inTheory _ D hd (isOpaque_of_mem hop))]
  exact top_cancel hop _

include hc

theorem count_withDestructors (a b x : Sig.GTerm) :
    (xflat op u (N (.func op [a, b]))).count x =
      ((xflat op u (N a)).count x + (xflat op u (N b)).count x) % 2 := by
  rw [norm_cancel h D hd hop]
  exact count_xflat_xorTop (canon_withDestructors h D hc hd hop a)
    (canon_withDestructors h D hc hd hop b) x

theorem count_le_one_withDestructors (t x : Sig.GTerm) : (xflat op u (N t)).count x ≤ 1 :=
  List.nodup_iff_count.mp (Xor.canon_xflat _ (canon_withDestructors h D hc hd hop t)).2.1 x

theorem eq_of_count_withDestructors {s t : Sig.GTerm}
    (hst : ∀ x, (xflat op u (N s)).count x = (xflat op u (N t)).count x) : N s = N t := by
  have hs := Xor.canon_xflat _ (canon_withDestructors h D hc hd hop s)
  have ht := Xor.canon_xflat _ (canon_withDestructors h D hc hd hop t)
  rw [← Xor.encode_xflat _ (canon_withDestructors h D hc hd hop s),
    ← Xor.encode_xflat _ (canon_withDestructors h D hc hd hop t)]
  congr 1
  refine Tamalean.Metatheory.Sorted.sorted_eq_of_perm hs.1 ht.1
    ((List.perm_ext_iff_of_nodup hs.2.1 ht.2.1).mpr fun x => ?_)
  rw [← List.count_pos_iff, ← List.count_pos_iff, hst x]

/-- AC at the cancelling entry is among the carrier's equations. -/
theorem ac_mem_withDestructors : (AC.acSpec₁ op).equations ⊆
    (RTheory.withDestructors (rtheory P E rules h) D hc hd).equations := by
  intro e he
  rw [withDestructors_equations]
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp only [AC.acSpec₁, AC.ACSpec.equations, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at he
  show e ∈ P.acSpec.equations
  simp only [AC.ACSpec.equations, SymbolNormalizer.acSpec, SymbolNormalizer.acDecls,
    List.mem_flatMap, List.mem_filterMap]
  exact ⟨⟨op⟩, ⟨(op, .ac u (some .cancel)), hop, by simp [SymbolNorm.isAC]⟩, he⟩

include hu in
/-- **The carrier of a model over a table with a cancelling entry is a carrier with xor** at
its two symbols, with any layer of the model's equations on it. -/
theorem cancelCarrier_withDestructors :
    CancelCarrier (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd))
      op u where
  xor :=
    { ac := Refutation.Leaf.ACAt.of_sound (ac_mem_withDestructors h D hc hd hop)
        (fun s t hst => (RTheory.rNorm_isNormalizingFor _ s t).mp hst)
      count := count_withDestructors h D hc hd hop
      le_one := count_le_one_withDestructors h D hc hd hop
      ext := fun _ _ hst => eq_of_count_withDestructors h D hc hd hop hst
      zero := by
        show norm (destrTop (rtheory P E rules h) D) (.func u []) = _
        rw [norm_func, destrTop_of_none _ D (ruleFor_of_inTheory _ D hd (isOpaque_of_mem hu))]
        exact top_kept (lookup_of_mem hu) []
      fresh := fun _ => rfl
      const := fun _ => rfl }
  canon := canon_withDestructors h D hc hd hop

end Model

end Tamalean.Metatheory.Theories.SymbolNormalizer
