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

/-! ## Entries that keep every closed property -/

/-- A cancelling entry, binary with a constant unit. -/
def cancelOkB (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .ac u (some .cancel) => decide (TSig.funArity f = 2) && decide (TSig.funArity u = 0)
  | _ => false

/-- A group's merge that keeps every closed property: none, or a merge linear over a group
without a merge, with the unit rule at the merge's target (`MergeKeeps`). -/
def mergeOkB (P : SymbolNormalizer TSig) (u : TSig.FunSym) : Option (MergeForm TSig) → Bool
  | none => true
  | some (.linear g n j s none) =>
      match P.lookup s, P.lookup g with
      | some (.group si e none), some (.root (.rules [r])) =>
          (match P.lookup si with
            | some (.inverse s' e') => decide (s' = s) && decide (e' = e)
            | _ => false) &&
          keptAt P e && decide (r = unitRule g n j e u) && decide (TSig.funArity g = n) &&
          decide (j < n) && decide (TSig.funArity s = 2) && decide (TSig.funArity si = 1) &&
          decide (TSig.funArity e = 0)
      | _, _ => false
  | some _ => false

/-- A group, binary with a unary inverse and a constant unit in the table, with a merge that keeps
every closed property; and its inverse, unary and named by its group. -/
def groupOkB (P : SymbolNormalizer TSig) (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .group i u m => decide (TSig.funArity f = 2) && decide (TSig.funArity i = 1) &&
      decide (TSig.funArity u = 0) && !P.isOpaque i && !P.isOpaque u && mergeOkB P u m
  | .inverse m u => decide (TSig.funArity f = 1) && decide (TSig.funArity m = 2) &&
      decide (TSig.funArity u = 0) && !P.isOpaque u &&
      match P.lookup m with
      | some (.group f' u' mg) => decide (f' = f) && decide (u' = u) && mergeOkB P u mg
      | _ => false
  | _ => false

/-- Rules at the root each of whose right sides is a constant of the table or, as in `projectsB`, a
variable of an argument of its left side, which it extracts: decryption's two rules mix them. -/
def rootConstOkB (P : SymbolNormalizer TSig) : SymbolNorm TSig → Bool
  | .root (.rules rs) => rs.all fun e =>
      match e.2, e.1 with
      | .func c [], _ => !P.isOpaque c && decide (TSig.funArity c = 0)
      | .metaVar y, .func _ ps => ps.any fun p => p.metas.contains y
      | _, _ => false
  | _ => false

/-- Each symbol is in the table, at its arity. -/
def symsAtB (P : SymbolNormalizer TSig) (l : List (TSig.FunSym × Nat)) : Bool :=
  l.all fun p => !P.isOpaque p.1 && decide (TSig.funArity p.1 = p.2)

/-- The symbols of an action's exponents, with their arities. -/
def expsSyms : Exponents TSig → List (TSig.FunSym × Nat)
  | .group m i o => [(m, 2), (i, 1), (o, 0)]
  | .ring a n z m o => [(a, 2), (n, 1), (z, 0), (m, 2), (o, 0)]

/-- An action, binary, with its base, its exponents' symbols and the symbol it distributes over
in the table at their arities. -/
def actionOkB (P : SymbolNormalizer TSig) (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .root (.action X n over) =>
      symsAtB P ((f, 2) :: (n, 0) :: expsSyms X ++ over.toList.map (·, 2))
  | _ => false

/-- A ring's product: the table's laws put its symbols in it, at their arities. -/
def ringOkB : SymbolNorm TSig → Bool
  | .ring _ _ _ _ => true
  | _ => false

/-- Rules or an action at the root that keep every closed property. -/
def rootKeepsB (P : SymbolNormalizer TSig) (f : TSig.FunSym) (k : SymbolNorm TSig) : Bool :=
  projectsB f k || rootConstOkB P k || actionOkB P f k

/-- A linear merge `f(g(…x…), g(…y…)) ⇒ g(…h(x, y)…)`, `f` binary with a constant unit: `g`'s unit
in the table, if `g` is binary; `h` binary, kept, associative and commutative with a constant
unit, or a group with a unary inverse and a constant unit; `g` of arity `n`, kept or with rules
or an action at the root that keep every closed property. -/
def linearOkB (P : SymbolNormalizer TSig) (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .ac u (some (.linear g n _ h one)) =>
      decide (TSig.funArity f = 2) && decide (TSig.funArity u = 0) &&
        (n != 2 || symsAtB P (one.toList.map (·, 0))) && decide (TSig.funArity h = 2) &&
        (match P.lookup h with
          | some .kept => true
          | some (.ac u' _) => decide (TSig.funArity u' = 0)
          | some (.group hi hu _) =>
              decide (TSig.funArity hi = 1) && decide (TSig.funArity hu = 0)
          | _ => false) &&
        decide (TSig.funArity g = n) && (keptAt P g || (P.lookup g).any (rootKeepsB P g))
  | _ => false

theorem mergeKeeps_of_check {u : TSig.FunSym} :
    ∀ {m : Option (MergeForm TSig)}, mergeOkB P u m = true → MergeKeeps P u m
  | none, _ => trivial
  | some (.linear g n j s none), hm => by
      simp only [mergeOkB] at hm
      split at hm
      · next si e r hs hg =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          obtain ⟨⟨⟨⟨⟨⟨⟨hsi, he⟩, hr⟩, hgn⟩, hj⟩, hs2⟩, hsi1⟩, he0⟩ := hm
          refine ⟨si, e, hs, ?_, lookup_of_keptAt he, by rw [hg, hr], hgn, hj, hs2, hsi1, he0⟩
          split at hsi
          · next s' e' hsi' =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hsi
              rw [hsi', hsi.1, hsi.2]
          · cases hsi
      · cases hm
  | some (.linear _ _ _ _ (some _)), hm => by simp [mergeOkB] at hm
  | some .cancel, hm => by simp [mergeOkB] at hm
  | some (.rule _), hm => by simp [mergeOkB] at hm
  | some (.fn _), hm => by simp [mergeOkB] at hm

/-- **The entries that keep every closed property**, decided per entry: those that cancel at most
to an argument (`entryOkB`), a cancelling entry, whose merge combines nothing, a group and its
inverse, whose normal forms are built from atoms of the arguments and, with a linear merge, from
the merge's target at a key and a value of the group it is linear over, a rule that yields an
argument's subterm (`projectsB`), rules at the root each of which yields a constant of the
table or an argument's subterm (`rootConstOkB`), a ring's product, an action (`actionOkB`), and
a linear merge into a symbol whose entry keeps them (`linearOkB`), with its unit or without. -/
def keepsB (P : SymbolNormalizer TSig) : Bool :=
  P.entries.all fun e =>
    entryOkB P e.1 e.2 || cancelOkB e.1 e.2 || groupOkB P e.1 e.2 || projectsB e.1 e.2 ||
      rootConstOkB P e.2 || ringOkB e.2 || actionOkB P e.1 e.2 || linearOkB P e.1 e.2

theorem symsAt_of_check {l : List (TSig.FunSym × Nat)} (hl : symsAtB P l = true)
    {s : TSig.FunSym} {k : Nat} (hs : (s, k) ∈ l) :
    P.isOpaque s = false ∧ TSig.funArity s = k := by
  simpa using List.all_eq_true.mp hl _ hs

/-- A closed property holds of an application, at its arity, of a symbol in the table. -/
theorem Closed.app_of_symsAt {Q : GTerm TSig → Prop} (hQ : Closed P Q)
    {l : List (TSig.FunSym × Nat)} (hl : symsAtB P l = true) {s : TSig.FunSym} {k : Nat}
    (hs : (s, k) ∈ l) (args : List (GTerm TSig)) (hk : args.length = k) (ha : ∀ a ∈ args, Q a) :
    Q (.func s args) :=
  hQ.app s (symsAt_of_check hl hs).1 args (by rw [hk, (symsAt_of_check hl hs).2]) ha

theorem symbolKeeps_of_rootConstOkB {f : TSig.FunSym} {k : SymbolNorm TSig}
    (e : rootConstOkB P k = true) : SymbolKeeps P f k := by
  match k, e with
  | .root (.rules rs), e =>
      intro Q hQ args t hargs ht
      obtain ⟨⟨l, rr⟩, hr, b, hb, rfl⟩ := rewriteBy_some ht
      have hr' := List.all_eq_true.mp e (l, rr) hr
      simp only at hr' hb ⊢
      match rr, l, hr', hb with
      | .func c [], _, hr', _ =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hr'
          exact hQ.app c hr'.1 [] (by simp [hr'.2]) (by simp)
      | .metaVar y, .func f' ps, hr', hb =>
          obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hr'
          have hev := (matchPat_sound _ _ [] b hb).2.2
          simp only [GTermPattern.eval_func, GTerm.func.injEq] at hev
          exact hQ.sub (eval_subterm_of_mem_metas _ (by simpa using hpy))
            (hargs _ (hev.2 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
      | .metaVar _, .metaVar _, hr', _ => cases hr'
      | .metaVar _, .fresh _, hr', _ => cases hr'
      | .metaVar _, .const _, hr', _ => cases hr'
      | .func _ (_ :: _), _, hr', _ => cases hr'
      | .fresh _, _, hr', _ => cases hr'
      | .const _, _, hr', _ => cases hr'

/-- **An action the check accepts keeps every closed property.** -/
theorem symbolKeeps_of_actionOkB {f : TSig.FunSym} {k : SymbolNorm TSig}
    (e : actionOkB P f k = true) : SymbolKeeps P f k := by
  match k, e with
  | .root (.action X n over), e =>
      intro Q hQ args t hargs hr
      have app := fun {s k} (hs : (s, k) ∈ _) => hQ.app_of_symsAt e hs
      have app₂ := fun {s} (hs : (s, 2) ∈ _) x y (hx : Q x) (hy : Q y) =>
        app hs [x, y] rfl (by simp [hx, hy])
      have app₁ := fun {s} (hs : (s, 1) ∈ _) x (hx : Q x) => app hs [x] rfl (by simp [hx])
      have app₀ := fun {s} (hs : (s, 0) ∈ _) => app hs [] rfl (by simp)
      match args, hr with
      | [b, x], hr =>
          simp only [RootForm.rewrite, Option.some.injEq] at hr
          subst hr
          refine actionTop_closed hQ (app₀ (by simp)) (app₂ (by simp)) ?_
            (fun g hg => app₂ (by simp [hg])) (hargs b (by simp)) (hargs x (by simp))
          cases X with
          | group m i o =>
              exact fun _ _ hx hy => gmul_closed hQ.sub (app₀ (by simp [expsSyms]))
                (app₂ (by simp [expsSyms])) (app₁ (by simp [expsSyms])) hx hy
          | ring a n' z m o =>
              exact fun _ _ hx hy => ringMul_closed hQ.sub (app₀ (by simp [expsSyms]))
                (app₀ (by simp [expsSyms])) (app₂ (by simp [expsSyms]))
                (app₁ (by simp [expsSyms])) (app₂ (by simp [expsSyms])) hx hy

theorem symbolKeeps_of_rootKeepsB {f : TSig.FunSym} {k : SymbolNorm TSig}
    (e : rootKeepsB P f k = true) : SymbolKeeps P f k := by
  simp only [rootKeepsB, Bool.or_eq_true] at e
  rcases e with (e | e) | e
  · exact symbolKeeps_of_projectsB e
  · exact symbolKeeps_of_rootConstOkB e
  · exact symbolKeeps_of_actionOkB e

/-- **A linear merge the check accepts keeps every closed property.** -/
theorem symbolKeeps_of_linearOkB {E rules : Equations TSig} (h : LawfulSymbolNormalizer P E rules)
    {f : TSig.FunSym} {k : SymbolNorm TSig} (e : linearOkB P f k = true) : SymbolKeeps P f k := by
  match k, e with
  | .ac u (some (.linear g n i sm one)), e =>
      simp only [linearOkB, Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨⟨⟨⟨⟨⟨hf2, hu0⟩, hone⟩, hsm2⟩, hsm⟩, hgn⟩, hg⟩ := e
      refine ⟨hf2, hu0, fun Q hQ => linear_combine_closed hQ (fun o ho hn => ?_) ?_ ?_⟩
      · subst ho hn
        exact hQ.app_of_symsAt (by simpa using hone) (by simp) [] rfl (by simp)
      · intro x y hx hy
        split at hsm
        · next hl =>
            rw [baseTop_of_lookup hl]
            exact hQ.app₂ (isOpaque_of_lookup hl) hsm2 x y hx hy
        · next u' m hl =>
            rw [baseTop_of_lookup hl]
            have huo : P.isOpaque u' = false := by simpa [layer] using (h.symbols sm _ hl).1.2
            exact mulN_closed' hQ.sub (hQ.app u' huo [] (by simp [of_decide_eq_true hsm])
              (by simp)) (hQ.app₂ (isOpaque_of_lookup hl) hsm2) hx hy
        · next hi hu m hl =>
            rw [baseTop_of_lookup hl]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
            obtain ⟨hil, hul, -⟩ := h.symbols sm _ hl
            exact gmul_closed hQ.sub
              (hQ.app hu (isOpaque_of_lookup hul) [] (by simp [hsm.2]) (by simp))
              (hQ.app₂ (isOpaque_of_lookup hl) hsm2)
              (fun a ha => hQ.app hi (isOpaque_of_lookup hil) [a] (by simp [hsm.1]) (by simp [ha]))
              hx hy
        · cases hsm
      · intro ks s hks hs hl
        have hargs : ∀ w ∈ argPut i s ks, Q w := fun w hw => by
          rcases mem_argPut.mp hw with rfl | hw
          · exact hs
          · exact hks w hw
        have happ := fun {kg} (hl' : P.lookup g = some kg) =>
          hQ.app g (isOpaque_of_lookup hl') _ (by rw [length_argPut, hl, hgn]) hargs
        rcases Bool.or_eq_true_iff.mp hg with hg | hg
        · have hl' := lookup_of_keptAt hg
          rw [baseTop_of_lookup hl']; exact happ hl'
        · obtain ⟨kg, hl'⟩ : ∃ kg, P.lookup g = some kg := by
            cases hl' : P.lookup g <;> simp_all
          simp only [hl', Option.any_some] at hg
          have hkeep := symbolKeeps_of_rootKeepsB (f := g) hg
          rw [baseTop_of_lookup hl']
          match kg, hkeep with
          | .root r, hkeep =>
              show Q ((r.rewrite g _).getD _)
              cases hr : r.rewrite g (argPut i s ks) with
              | none => exact happ hl'
              | some t => exact hkeep Q hQ _ t hargs hr
          | .kept, _ | .ac _ _, _ | .acOnly, _ | .group _ _ _, _ | .inverse _ _, _
          | .ring _ _ _ _, _ => simp [rootKeepsB, projectsB, rootConstOkB, actionOkB] at hg

theorem keeps_of_check {E rules : Equations TSig} (h : LawfulSymbolNormalizer P E rules)
    (hc : keepsB P = true) :
    ∀ f k, P.lookup f = some k → SymbolKeeps P f k := by
  intro f k hk
  have e := List.all_eq_true.mp hc (f, k) (mem_of_lookup hk)
  rcases Bool.or_eq_true_iff.mp e with e | e
  swap
  · exact symbolKeeps_of_linearOkB h e
  rcases Bool.or_eq_true_iff.mp e with e | e
  swap
  · exact symbolKeeps_of_actionOkB e
  rcases Bool.or_eq_true_iff.mp e with e | e
  swap
  · match k, e with
    | .ring _ _ _ _, _ => trivial
  rcases Bool.or_eq_true_iff.mp e with e | e
  swap
  · exact symbolKeeps_of_rootConstOkB e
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
    | .group i u m, e =>
        simp only [groupOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
        exact ⟨e.1.1.1.1.1, e.1.1.1.1.2, e.1.1.1.2, e.1.1.2, e.1.2, mergeKeeps_of_check e.2⟩
    | .inverse m u, e =>
        simp only [groupOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
        obtain ⟨⟨⟨⟨hf, hm⟩, hu⟩, huo⟩, hl⟩ := e
        refine ⟨hf, hm, hu, huo, ?_⟩
        split at hl
        · next f' u' mg hml =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
            obtain ⟨⟨rfl, rfl⟩, hmg⟩ := hl
            exact ⟨mg, hml, mergeKeeps_of_check hmg⟩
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
  (Xor.canon_iff op u _).mpr (canon_xorTop (lookup_of_mem hop)
    (canon_c_to_r (rtheory P E rules h) D hd (canon_norm (destrTop_topCanon _ D hc hd) t)))

/-- At the cancelling entry the model's normalizer is `xorTop` on the normalized arguments. -/
theorem norm_cancel (a b : Sig.GTerm) : N (.func op [a, b]) = xorTop op u op [N a, N b] := by
  rw [norm_func, destrTop_of_none _ D (ruleFor_of_inTheory _ D hd (isOpaque_of_mem hop))]
  exact top_cancel (lookup_of_mem hop) _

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
  acAt := ⟨P.acSpec, fun _ => rfl, AC.declFor_of_mem P.acSpec (d := ⟨op⟩)
    (List.mem_filterMap.mpr ⟨(op, .ac u (some .cancel)), hop, by simp [SymbolNorm.isAC]⟩)⟩

end Model

end Tamalean.Metatheory.Theories.SymbolNormalizer
