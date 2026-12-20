module

public import Tamalean.Metatheory.Theories.PerSymbol.Shapes
public import Tamalean.Metatheory.Theories.PerSymbol.Linear
public import Tamalean.Metatheory.Theories.NonCancelling
public import Tamalean.Metatheory.Normalized.Constructible
public import Tamalean.Metatheory.Theory.FreshSubtermSound
import Tamalean.Metatheory.Theory.ACComposable
import Tamalean.Metatheory.Theory.ACNormalizeSpec

/-!
# A theory described per symbol that cancels at most to an argument

The built-in criteria over a theory whose normal forms leave its layer only as one of the
arguments (`Theories.NonCancelling`) need two facts of the model's carrier: that law
(`GTheory.OffLayerArgument`) and the construction laws (`GTheory.ConstructionLaws`).  Both follow
from the theory's table, entry by entry (`NonCancelling`):

* **a kept symbol**: its application is its own normal form;
* **an associative and commutative symbol**: a sum is an application of the symbol, its unit, an
  atom it merged, or the one atom of a summand whose other summand is the unit, which is that
  summand (`sum_offLayer`), when the merge never cancels and merges onto the layer.  Without a
  unit, the sum is an application of the symbol;
* **a rule at the root**: its result is an application of a symbol of the theory or one of the
  arguments.  So `hdec(henc(m, pk(s)), s) ⇒ m` is no such rule: decryption extracts.

For the construction laws, the merges and rules keep every property closed under subterms and
the theory's applications (`SymbolKeeps`), and so do a group and its inverse, whose normal forms
rebuild atoms of the arguments (`gNF_closed`), with a merge linear over another group: what it
merges and negates is the merge's target at a key and a value of that group (`gpre_linear_closed`).
That alone gives them, for a table that cancels too (`constructionLaws_withDestructors_of_keeps`).
The builder's primitives that cancel at most to an argument are decided per entry by the kernel
(`nonCancellingB`, `nonCancelling_of_check`): kept symbols, and associative and commutative ones
without a merge, with a linear merge `f(g(…x…), g(…y…)) ⇒ g(…h(x, y)…)` into a kept `g` whose
`h` does not cancel, or without a unit.  A group, its inverse and a ring's
product cancel.  The check reads each entry and the entries it names, so a union of two such
tables is decided the same way, with no proof of its own.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A carrier has the construction laws** when it never invents a fresh name and normalizes an
application of a constructor, at its arity, to normal constructible terms to a constructible
term. -/
theorem GTheory.ConstructionLaws.of_constructors {T : GTheory Sig}
    (hfresh : NormFreshSubterm T.normTerm)
    (hcons : ∀ f, Sig.isDestructor f = false → ∀ args : List Sig.GTerm,
      args.length = Sig.funArity f → (∀ a ∈ args, T.normTerm a = a ∧ a.Constructible) →
        (T.normTerm (.func f args)).Constructible) :
    T.ConstructionLaws where
  constructible t := by
    induction t using GTerm.inductionOn with
    | fresh n => intro hco hwf; rw [T.atomsFixed.1]; exact ⟨hco, hwf⟩
    | const c => intro hco hwf; rw [T.atomsFixed.2]; exact ⟨hco, hwf⟩
    | func f args ih =>
        intro hco hwf
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        have hcongr : T.normTerm (.func f args) = T.normTerm (.func f (args.map T.normTerm)) :=
          T.normFunc_congr f _ _ (by
            rw [List.map_map]
            exact List.map_congr_left fun a _ => (T.normTerm_idempotent a).symm)
        rw [hcongr]
        refine hcons f hf _ (by simpa using hwf.1) fun b hb => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact ⟨T.normTerm_idempotent a, ih a ha (hco.2 a ha) (hwf.2 a ha)⟩
  freshFree _ _ hff := GTheory.freshFree_normTerm hfresh hff

end Tamalean.Engine

namespace Tamalean.Metatheory.Theories.PerSymbol

open Tamalean.Engine Tamalean.Metatheory
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)

variable {TSig : GTermSignature}

/-- `t` is an application of a symbol of `inT`. -/
def headIn (inT : TSig.FunSym → Bool) : GTerm TSig → Bool
  | .func f _ => inT f
  | _ => false

/-! ## What an entry satisfies -/

section Entries

variable (P : PerSymbol TSig)

/-- **An entry cancels at most to an argument**: a merge never cancels and merges into an
application of a symbol of the theory; a rule at the root yields one, or one of the arguments. -/
def SymbolNonCancelling (f : TSig.FunSym) : SymbolNorm TSig → Prop
  | .kept => True
  | .ac u m => ∀ g g', CanonAtom P.top f u g → CanonAtom P.top f u g' →
      Mergeable (acMerge P u m) g g' →
      ∃ h, (acMerge P u m).combine g g' = some h ∧ headIn (layer P) h = true
  | .acOnly => True
  | .root r => ∀ args t, (∀ a ∈ args, Canon P.top a) → r.rewrite f args = some t →
      headIn (layer P) t = true ∨ t ∈ args
  | .group _ _ _ | .inverse _ _ | .ring _ _ _ _ => False

/-- **A property closed under subterms and under the applications of the theory's symbols at
their arities.** -/
structure Closed (Q : GTerm TSig → Prop) : Prop where
  sub : ∀ {u t : GTerm TSig}, u.IsSubterm t → Q t → Q u
  app : ∀ f, P.isOpaque f = false → ∀ args : List (GTerm TSig), args.length = TSig.funArity f →
    (∀ a ∈ args, Q a) → Q (.func f args)

variable {P} in
/-- A closed property holds of a binary symbol's application to two terms with it. -/
theorem Closed.app₂ {Q : GTerm TSig → Prop} (hQ : Closed P Q) {f : TSig.FunSym}
    (hf : P.isOpaque f = false) (h2 : TSig.funArity f = 2) (x y : GTerm TSig) (hx : Q x)
    (hy : Q y) : Q (.func f [x, y]) :=
  hQ.app f hf [x, y] (by simp [h2]) fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy

/-- **A group's merge keeps every closed property**: none, or a merge linear in the `j`-th of
`g`'s `n` arguments over a group `s` without a merge, with `g`'s rule at `s`'s unit. -/
def MergeKeeps (u : TSig.FunSym) : Option (MergeForm TSig) → Prop
  | none => True
  | some (.linear g n j s none) => ∃ si e, P.lookup s = some (.group si e none) ∧
      P.lookup si = some (.inverse s e) ∧ P.lookup e = some .kept ∧
      P.lookup g = some (.root (.rules [unitRule g n j e u])) ∧ TSig.funArity g = n ∧ j < n ∧
      TSig.funArity s = 2 ∧ TSig.funArity si = 1 ∧ TSig.funArity e = 0
  | some _ => False

/-- **An entry keeps every closed property**: an associative and commutative symbol is binary,
with a constant for its unit, and what a merge or a rule yields from terms with the property has
it; a group and its inverse have their three symbols in the table, at their arities, and a merge
that keeps them (`MergeKeeps`). -/
def SymbolKeeps (f : TSig.FunSym) : SymbolNorm TSig → Prop
  | .kept => True
  | .ac u m => TSig.funArity f = 2 ∧ TSig.funArity u = 0 ∧
      ∀ Q, Closed P Q → ∀ g g' h, Q g → Q g' → Mergeable (acMerge P u m) g g' →
        (acMerge P u m).combine g g' = some h → Q h
  | .acOnly => TSig.funArity f = 2
  | .root r => ∀ Q, Closed P Q → ∀ args t, (∀ a ∈ args, Q a) → r.rewrite f args = some t → Q t
  | .group i u m => TSig.funArity f = 2 ∧ TSig.funArity i = 1 ∧ TSig.funArity u = 0 ∧
      P.isOpaque i = false ∧ P.isOpaque u = false ∧ MergeKeeps P u m
  | .inverse m u => TSig.funArity f = 1 ∧ TSig.funArity m = 2 ∧ TSig.funArity u = 0 ∧
      P.isOpaque u = false ∧ ∃ mg, P.lookup m = some (.group f u mg) ∧ MergeKeeps P u mg
  | .ring _ _ _ _ => False

/-- **What a table that cancels at most to an argument satisfies**, entry by entry. -/
structure NonCancelling : Prop where
  symbols : ∀ f k, P.lookup f = some k → SymbolNonCancelling P f k
  keeps : ∀ f k, P.lookup f = some k → SymbolKeeps P f k

/-- `g` is a kept symbol of the table. -/
def keptAt (g : TSig.FunSym) : Bool :=
  match P.lookup g with
  | some .kept => true
  | _ => false

variable {P} in
theorem lookup_of_keptAt {g : TSig.FunSym} (h : keptAt P g = true) : P.lookup g = some .kept := by
  unfold keptAt at h
  split at h
  · assumption
  · cases h

/-- **The primitives that cancel at most to an argument**, decided per entry: a kept symbol; an
associative and commutative symbol, binary with a constant unit, without a merge or with a linear
merge `f(g(…x…), g(…y…)) ⇒ g(…h(x, y)…)` whose `g` is kept (so no rule of `g` reaches the unit)
and has no `g(t, one) = t`, and whose `h` is associative and commutative without a merge (so it
does not cancel); an associative and commutative symbol without a unit.  A group, its inverse
and a ring's product cancel, and a rule at the root is decided by its own proof. -/
def entryOkB (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .kept => true
  | .ac u none => decide (TSig.funArity f = 2) && decide (TSig.funArity u = 0)
  | .ac u (some (.linear g n i h none)) =>
      decide (TSig.funArity f = 2) && decide (TSig.funArity u = 0) &&
        keptAt P g && decide (TSig.funArity g = n) && decide (i < n) &&
        match P.lookup h with
        | some (.ac u' none) => decide (TSig.funArity h = 2) && decide (TSig.funArity u' = 0)
        | _ => false
  | .acOnly => decide (TSig.funArity f = 2)
  | _ => false

/-- Every entry is such a primitive: decided by the kernel per theory. -/
def nonCancellingB : Bool := P.entries.all fun e => entryOkB P e.1 e.2

/-- **A rule at the root that projects**: each right side is a variable of an argument of its
left side, so what it yields is a subterm of an argument. -/
def projectsB (_f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .root (.rules rs) => rs.all fun
      | (.func _ ps, .metaVar x) => ps.any fun p => p.metas.contains x
      | _ => false
  | _ => false

/-! ## The check composes -/

variable {P} in
/-- **The check reads an entry and the entries it names**: an entry it accepts in a table it
accepts in every table with more entries. -/
theorem entryOkB_mono {Q : PerSymbol TSig} (hsub : ∀ e ∈ P.entries, e ∈ Q.entries)
    {f : TSig.FunSym} {k : SymbolNorm TSig} (h : entryOkB P f k = true) : entryOkB Q f k = true := by
  have hl : ∀ {g k'}, P.lookup g = some k' → Q.lookup g = some k' := fun hg =>
    lookup_of_mem (hsub _ (mem_of_lookup hg))
  cases k with
  | kept => rfl
  | acOnly => simpa [entryOkB] using h
  | root r => simp [entryOkB] at h
  | ac u m =>
      rcases m with _ | (⟨g, n, i, hh, _ | o⟩ | _ | R | M)
      · simpa [entryOkB] using h
      · simp only [entryOkB, Bool.and_eq_true] at h ⊢
        obtain ⟨⟨⟨⟨hfu, hg⟩, hgn⟩, hin⟩, hm⟩ := h
        refine ⟨⟨⟨⟨hfu, ?_⟩, hgn⟩, hin⟩, ?_⟩
        · unfold keptAt
          rw [hl (lookup_of_keptAt hg)]
        · split at hm
          · next u' hhl => rw [hl hhl]; exact hm
          · cases hm
      · simp [entryOkB] at h
      · simp [entryOkB] at h
      · simp [entryOkB] at h
      · simp [entryOkB] at h
  | group _ _ _ | inverse _ _ | ring _ _ _ _ => simp [entryOkB] at h

/-- **Two tables the check accepts make one it accepts**: a table whose entries are theirs, as
the union of two theories with disjoint symbols has. -/
theorem nonCancellingB_append {P₁ P₂ Q : PerSymbol TSig}
    (hQ : Q.entries = P₁.entries ++ P₂.entries) (h₁ : nonCancellingB P₁ = true)
    (h₂ : nonCancellingB P₂ = true) : nonCancellingB Q = true := by
  refine List.all_eq_true.mpr fun e he => ?_
  rw [hQ] at he
  rcases List.mem_append.mp he with he | he
  · exact entryOkB_mono (fun e' he' => hQ ▸ List.mem_append_left _ he')
      (List.all_eq_true.mp h₁ e he)
  · exact entryOkB_mono (fun e' he' => hQ ▸ List.mem_append_right _ he')
      (List.all_eq_true.mp h₂ e he)

end Entries

/-! ## A sum leaves the layer only as a summand -/

section Sum

variable {M : Merge TSig} {E : Equations TSig} {op u : TSig.FunSym} {inT : TSig.FunSym → Bool}

/-- An encoding with two atoms or more is an application of the symbol. -/
theorem headIn_encode (hop : inT op = true) (hu : inT u = true) :
    ∀ l : List (GTerm TSig), headIn inT (encode op u l) = false → ∃ x, l = [x] := by
  intro l h
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp [encode, Tamalean.Engine.Theories.Xor.zeroT, headIn, hu] at h
  · exact ⟨x, rfl⟩
  · exfalso
    have : ∀ (zs : List (GTerm TSig)) (b : GTerm TSig), headIn inT b = true →
        headIn inT (Spine.rebuild op b zs) = true := by
      intro zs
      induction zs with
      | nil => intro b hb; exact hb
      | cons z zs ih =>
          intro b _
          exact ih _ (by simp [headIn, hop])
    have h' := this ys (.func op [x, y]) (by simp [headIn, hop])
    have he : encode op u (x :: y :: ys) = Spine.rebuild op (.func op [x, y]) ys := rfl
    rw [he, h'] at h
    cases h

/-- **Inserting atoms whose merges never cancel and stay on the layer**: when every atom of the
result is off the layer, nothing merged, and the result has an atom for each one inserted. -/
theorem length_foldr_ins {P : GTerm TSig → Prop} (hnc : ∀ g g', P g → P g' → Mergeable M g g' →
      ∃ h, M.combine g g' = some h ∧ headIn inT h = true)
    (hP : ∀ g g' h, P g → P g' → Mergeable M g g' → M.combine g g' = some h → P h)
    {R : List (GTerm TSig)} (hR : ∀ v ∈ R, P v) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, P v) →
      (∀ v ∈ L.foldr M.ins R, headIn inT v = false) →
        (L.foldr M.ins R).length = R.length + L.length
  | [], _, _ => rfl
  | b :: L, hL, hoff => by
      rw [List.foldr_cons] at hoff ⊢
      have hR' := forall_foldr_ins (P := P) hP hR (L := L) fun w hw => hL w (by simp [hw])
      rcases ins_cases (M := M) b (L.foldr M.ins R) with ⟨l₁, g, l₂, hRe, -, hm, hi⟩ | ⟨-, hi⟩
      · exfalso
        obtain ⟨h, hc, hh⟩ := hnc g b (hR' g (by rw [hRe]; simp)) (hL b (by simp)) hm
        have := hoff h (by rw [hi, hc]; simp)
        rw [hh] at this
        cases this
      · rw [hi] at hoff ⊢
        have ih := length_foldr_ins hnc hP hR (L := L) (fun w hw => hL w (by simp [hw]))
          (fun v hv => hoff v (List.mem_append_left _ hv))
        simp [ih, Nat.add_assoc]

variable {nm : NormConstructor TSig}

/-- **A sum off the layer is a summand**, for a merge that never cancels and merges into the
layer, and a unit on the layer. -/
theorem sum_offLayer (hop' : ∀ a b, nm op [a, b] = M.sum op u a b)
    (hM : MergeLaws M E op u inT (CanonAtom nm op u))
    (hnc : ∀ g g', CanonAtom nm op u g → CanonAtom nm op u g' → Mergeable M g g' →
      ∃ h, M.combine g g' = some h ∧ headIn inT h = true)
    (hop : inT op = true) (hu : inT u = true)
    {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b)
    (h : headIn inT (M.sum op u a b) = false) : M.sum op u a b = a ∨ M.sum op u a b = b := by
  obtain ⟨x, hx⟩ := headIn_encode hop hu
    (insertAll ((xflat op u a ++ xflat op u b).foldr M.ins []) []) h
  have hperm := perm_insertAll_nil ((xflat op u a ++ xflat op u b).foldr M.ins [])
  rw [hx] at hperm
  have hL : (xflat op u a ++ xflat op u b).foldr M.ins [] = [x] :=
    List.perm_singleton.mp hperm.symm
  have hsum : M.sum op u a b = x := by
    change encode op u (insertAll _ []) = x
    rw [hx]; rfl
  have hxoff : headIn inT x = false := by rw [← hsum]; exact h
  have hall := canon_xflat_pair hop' hM ha hb
  have hlen := length_foldr_ins (P := CanonAtom nm op u) (inT := inT) hnc
    (fun g f _ hg hf hm hc => hM.closed g f _ hg hf hm hc) (R := []) (by simp) hall
    (by rw [hL]; simpa using hxoff)
  rw [hL] at hlen
  have hl : (xflat op u a).length + (xflat op u b).length = 1 := by
    simp only [List.length_singleton, List.length_nil, List.length_append, Nat.zero_add] at hlen
    omega
  cases hea : xflat op u a with
  | nil =>
      rw [hea] at hl hL
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp (by simpa using hl)
      rw [hy] at hL
      have hyx : y = x := by simpa [Merge.ins] using hL
      right
      rw [hsum, ← encode_xflat hop' hM b hb, hy, hyx]
      rfl
  | cons y ys =>
      rw [hea] at hl hL
      have hys : ys = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl; omega)
      have hb0 : xflat op u b = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl; omega)
      rw [hys, hb0] at hL
      have hyx : y = x := by simpa [Merge.ins] using hL
      left
      rw [hsum, ← encode_xflat hop' hM a ha, hea, hys, hyx]
      rfl

end Sum

/-! ## Closed properties -/

section ClosedProperties

variable {Q : GTerm TSig → Prop}

/-- A comb of terms with a closed property has it. -/
theorem rebuild_closed {op : TSig.FunSym} (hop : ∀ a b, Q a → Q b → Q (.func op [a, b])) :
    ∀ (zs : List (GTerm TSig)) (b : GTerm TSig), Q b → (∀ z ∈ zs, Q z) →
      Q (Spine.rebuild op b zs)
  | [], _, hb, _ => hb
  | z :: zs, b, hb, hz =>
      rebuild_closed hop zs (.func op [b, z]) (hop b z hb (hz z (by simp)))
        fun w hw => hz w (by simp [hw])

theorem encode_closed {op u : TSig.FunSym}
    (hu : Q (.func u [])) (hop : ∀ a b, Q a → Q b → Q (.func op [a, b])) :
    ∀ L : List (GTerm TSig), (∀ c ∈ L, Q c) → Q (encode op u L)
  | [], _ => hu
  | c :: cs, hL =>
      rebuild_closed hop cs c (hL c (by simp)) fun w hw => hL w (by simp [hw])

/-- **A group's normal form keeps a closed property**: it is built from its atoms by the three
symbols. -/
theorem genc_closed {mult inv one : TSig.FunSym} (hu : Q (.func one []))
    (hop : ∀ a b, Q a → Q b → Q (.func mult [a, b])) (hinv : ∀ a, Q a → Q (.func inv [a])) :
    ∀ A B : List (GTerm TSig), (∀ v ∈ A, Q v) → (∀ v ∈ B, Q v) →
      Q (Theories.DHGroup.genc mult inv one A B)
  | A, [], hA, _ => encode_closed hu hop A hA
  | A, q :: qs, hA, hB => by
      rw [Theories.DHGroup.genc_def, Theories.DHGroup.gList_cons]
      refine encode_closed hu hop _ fun c hc => ?_
      rcases sortedInsert_mem hc with rfl | hc
      · exact hinv _ (encode_closed hu hop _ hB)
      · exact hA c hc

/-- **A group's product and inverse keep a closed property**: the atoms of the normal form are
atoms of the arguments, so subterms of them. -/
theorem gNF_closed {mult inv one : TSig.FunSym}
    (hsub : ∀ {v t : GTerm TSig}, v.IsSubterm t → Q t → Q v) (hu : Q (.func one []))
    (hop : ∀ a b, Q a → Q b → Q (.func mult [a, b])) (hinv : ∀ a, Q a → Q (.func inv [a]))
    {X : Theories.DHGroup.SBag TSig} {args : List (GTerm TSig)} (hargs : ∀ a ∈ args, Q a)
    (hX : ∀ v, Theories.DHGroup.InBag v X →
      ∃ a ∈ args, Theories.DHGroup.InBag v (Theories.DHGroup.gflat mult inv one a)) :
    Q (Theories.DHGroup.gNF mult inv one X) := by
  have hv : ∀ v, Theories.DHGroup.InBag v (Theories.DHGroup.nfPair X) → Q v := fun v hv => by
    obtain ⟨a, ha, hva⟩ := hX v (Theories.DHGroup.mem_nfPair hv)
    exact hsub (Theories.DHGroup.gflat_atoms a v hva).2 (hargs a ha)
  exact genc_closed hu hop hinv _ _ (fun v h => hv v (.inl h)) (fun v h => hv v (.inr h))

/-- **A group's normal form of a bag of atoms with a closed property has it.** -/
theorem gNF_closed' {mult inv one : TSig.FunSym} (hu : Q (.func one []))
    (hop : ∀ a b, Q a → Q b → Q (.func mult [a, b])) (hinv : ∀ a, Q a → Q (.func inv [a]))
    {X : Theories.DHGroup.SBag TSig} (hX : ∀ v, Theories.DHGroup.InBag v X → Q v) :
    Q (Theories.DHGroup.gNF mult inv one X) :=
  genc_closed hu hop hinv _ _ (fun v h => hX v (Theories.DHGroup.mem_nfPair (.inl h)))
    (fun v h => hX v (Theories.DHGroup.mem_nfPair (.inr h)))

/-- **A sum keeps a closed property** that its merges keep. -/
theorem sum_closed {M : Merge TSig} {op u : TSig.FunSym}
    (hsub : ∀ {v t : GTerm TSig}, v.IsSubterm t → Q t → Q v)
    (hu : Q (.func u [])) (hop : ∀ a b, Q a → Q b → Q (.func op [a, b]))
    (hmerge : ∀ g g' h, Q g → Q g' → Mergeable M g g' → M.combine g g' = some h → Q h)
    {a b : GTerm TSig} (ha : Q a) (hb : Q b) : Q (M.sum op u a b) := by
  show Q (encode op u (insertAll ((xflat op u a ++ xflat op u b).foldr M.ins []) []))
  refine encode_closed hu hop _ fun v hv => ?_
  rcases mem_insertAll.mp hv with hv | hv
  · exact forall_foldr_ins (P := Q) hmerge (R := []) (by simp)
      (L := xflat op u a ++ xflat op u b) (fun w hw => (List.mem_append.mp hw).elim
        (fun hw => hsub (ACU.isSubterm_of_mem_xflat hw) ha)
        (fun hw => hsub (ACU.isSubterm_of_mem_xflat hw) hb)) v hv
  · simp at hv

theorem headIn_rebuild {inT : TSig.FunSym → Bool} {op : TSig.FunSym} (hop : inT op = true) :
    ∀ (zs : List (GTerm TSig)) (b : GTerm TSig), headIn inT b = true →
      headIn inT (Spine.rebuild op b zs) = true
  | [], _, hb => hb
  | z :: zs, b, _ => headIn_rebuild hop zs (.func op [b, z]) (by simp [headIn, hop])

end ClosedProperties

/-! ## The primitives that cancel at most to an argument -/

section Check

variable {P : PerSymbol TSig} {E rules : Equations TSig} (h : Laws P E rules)
include h

/-- A sum without a merge keeps a closed property. -/
theorem mulN_closed {Q : GTerm TSig → Prop} (hQ : Closed P Q) {op u : TSig.FunSym}
    (hop : P.lookup op = some (.ac u none)) (h2 : TSig.funArity op = 2)
    (h0 : TSig.funArity u = 0) {a b : GTerm TSig} (ha : Q a) (hb : Q b) :
    Q (Tamalean.Engine.Theories.DHMonoid.mulN op u a b) := by
  rw [mulN_eq_sum]
  have huo : P.isOpaque u = false := by
    simpa [layer] using (h.symbols op _ hop).1.2
  exact sum_closed hQ.sub (hQ.app u huo [] (by simp [h0]) (by simp))
    (hQ.app₂ (isOpaque_of_lookup hop) h2)
    (fun g g' _ _ _ hm => absurd hm (not_mergeable_noKeys g g')) ha hb

/-- **An entry the kernel's check accepts keeps every closed property.** -/
theorem symbolKeeps_of_entryOkB {f : TSig.FunSym} {k : SymbolNorm TSig}
    (e : entryOkB P f k = true) : SymbolKeeps P f k := by
  cases k with
  | kept => trivial
  | acOnly => show TSig.funArity f = 2; simpa [entryOkB] using e
  | root r => simp [entryOkB] at e
  | ac u m =>
      rcases m with _ | (⟨g, n, i, hh, _ | o⟩ | _ | R | M)
      · simp only [entryOkB, Bool.and_eq_true, decide_eq_true_eq] at e
        exact ⟨e.1, e.2, fun _ _ g g' _ _ _ hm => absurd hm (not_mergeable_noKeys g g')⟩
      · simp only [entryOkB, Bool.and_eq_true, decide_eq_true_eq] at e
        obtain ⟨⟨⟨⟨⟨hf2, hu0⟩, hg⟩, hgn⟩, hin⟩, hm⟩ := e
        replace hg := lookup_of_keptAt hg
        split at hm
        · next u' hhl =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            refine ⟨hf2, hu0, fun Q hQ a b r ha hb hab hc => ?_⟩
            change Mergeable (Merge.linear P.baseTop u g n i hh none) a b at hab
            obtain ⟨k, va, vb, hsa, hsb⟩ := linear_mergeable.mp hab
            change (Merge.linear P.baseTop u g n i hh none).combine a b = some r at hc
            rw [linear_combine hsa hsb] at hc
            obtain ⟨rfl, -⟩ := linBuild_some.mp hc
            rcases linSplit_cases hsa with ⟨rfl, hka⟩ | ⟨-, -, o, ho, -⟩
            · rcases linSplit_cases hsb with ⟨rfl, -⟩ | ⟨-, -, o, ho, -⟩
              · have hsubA : ∀ w ∈ argPut i va k, Q w := fun w hw =>
                  hQ.sub (.func hw (.refl _)) ha
                have hsubB : ∀ w ∈ argPut i vb k, Q w := fun w hw =>
                  hQ.sub (.func hw (.refl _)) hb
                rw [baseTop_of_lookup hg, baseTop_of_lookup hhl]
                refine hQ.app g (isOpaque_of_lookup hg) _ ?_ fun w hw => ?_
                · rw [hgn, ← hka]
                  exact (argPut_of_argSplit (argSplit_argPut _ (by omega))).2.symm
                · rcases mem_argPut.mp hw with rfl | hw
                  · exact mulN_closed h hQ hhl hm.1 hm.2
                      (hsubA _ (mem_argPut.mpr (.inl rfl))) (hsubB _ (mem_argPut.mpr (.inl rfl)))
                  · exact hsubA _ (mem_argPut.mpr (.inr hw))
              · cases ho
            · cases ho
        · cases hm
      · simp [entryOkB] at e
      · simp [entryOkB] at e
      · simp [entryOkB] at e
      · simp [entryOkB] at e
  | group _ _ _ | inverse _ _ | ring _ _ _ _ => simp [entryOkB] at e

omit h in
/-- **A rule at the root that yields an argument's subterm keeps every closed property.** -/
theorem symbolKeeps_of_projectsB {f : TSig.FunSym} {k : SymbolNorm TSig}
    (e : projectsB f k = true) : SymbolKeeps P f k := by
  match k, e with
  | .root (.rules rs), e =>
      intro Q hQ args t hargs hrw
      obtain ⟨⟨l, r⟩, he, b, hb, rfl⟩ := rewriteBy_some (t := .func f args) hrw
      have hev := (matchPat_sound _ _ [] b hb).2.2
      have hp := List.all_eq_true.mp e _ he
      match l, r, hp, hev with
      | .func g ps, .metaVar x, hp, hev =>
          obtain ⟨p, hp, hx⟩ := List.any_eq_true.mp hp
          simp only [GTermPattern.eval_func, GTerm.func.injEq] at hev
          exact hQ.sub (isSubterm_eval b.val p x (by simpa using hx))
            (hargs _ (hev.2 ▸ List.mem_map_of_mem hp))

omit h in
/-- **An entry the kernel's check accepts cancels at most to an argument.** -/
theorem symbolNonCancelling_of_entryOkB {f : TSig.FunSym} {k : SymbolNorm TSig}
    (e : entryOkB P f k = true) : SymbolNonCancelling P f k := by
  cases k with
  | kept => trivial
  | acOnly => trivial
  | root r => simp [entryOkB] at e
  | ac u m =>
      rcases m with _ | (⟨g, n, i, hh, _ | o⟩ | _ | R | M)
      · exact fun a b _ _ hm => absurd hm (not_mergeable_noKeys a b)
      · simp only [entryOkB, Bool.and_eq_true, decide_eq_true_eq] at e
        obtain ⟨⟨⟨⟨-, hg⟩, -⟩, -⟩, hm⟩ := e
        replace hg := lookup_of_keptAt hg
        split at hm
        · next u' hhl =>
            intro a b _ _ hab
            change Mergeable (Merge.linear P.baseTop u g n i hh none) a b at hab
            obtain ⟨k, va, vb, ha, hb⟩ := linear_mergeable.mp hab
            refine ⟨_, (linear_combine ha hb).trans (linBuild_some.mpr ⟨rfl, ?_⟩), ?_⟩
            · rw [baseTop_of_lookup hg]
              intro he
              injection he with _ hargs
              exact argPut_ne_nil hargs
            · rw [baseTop_of_lookup hg]
              simp [SymbolNorm.withoutMerge, SymbolNorm.apply, headIn, layer_of_lookup hg]
        · cases hm
      · simp [entryOkB] at e
      · simp [entryOkB] at e
      · simp [entryOkB] at e
      · simp [entryOkB] at e
  | group _ _ _ | inverse _ _ | ring _ _ _ _ => simp [entryOkB] at e

/-- **The primitives the kernel's check accepts cancel at most to an argument.** -/
theorem nonCancelling_of_check (hc : nonCancellingB P = true) : NonCancelling P := by
  have hok : ∀ f k, P.lookup f = some k → entryOkB P f k = true := fun f k hk =>
    List.all_eq_true.mp hc (f, k) (mem_of_lookup hk)
  exact ⟨fun f k hk => symbolNonCancelling_of_entryOkB (hok f k hk),
    fun f k hk => symbolKeeps_of_entryOkB h (hok f k hk)⟩

end Check

theorem acSpec₁_declFor (f : TSig.FunSym) : (AC.acSpec₁ f).declFor f = some ⟨f⟩ := by
  rw [AC.declFor_acSpec₁]; simp

section Keeps

variable {P : PerSymbol TSig} {E rules : Equations TSig} (h : Laws P E rules)
  (hkp : ∀ f k, P.lookup f = some k → SymbolKeeps P f k)
include h hkp

omit h hkp in
/-- **A merge linear over a group keeps every closed property**: what it merges and negates is `g`
at a key and a value of the group, both built from the atoms'. -/
theorem gpre_linear_closed {Q : GTerm TSig → Prop} (hQ : Closed P Q) {u g s si e : TSig.FunSym}
    {n j : Nat} (hs : P.lookup s = some (.group si e none))
    (hsi : P.lookup si = some (.inverse s e))
    (he : P.lookup e = some .kept) (hg : P.lookup g = some (.root (.rules [unitRule g n j e u])))
    (hgn : TSig.funArity g = n) (hj : j < n) (hs2 : TSig.funArity s = 2)
    (hsi1 : TSig.funArity si = 1) (he0 : TSig.funArity e = 0)
    {X : Theories.DHGroup.SBag TSig} (hX : ∀ v, Theories.DHGroup.InBag v X → Q v) :
    ∀ v, Theories.DHGroup.InBag v ((Merge.linear P.baseTop u g n j s none).gpre
      (groupNeg P u (some (.linear g n j s none))) X) → Q v := by
  have heQ : Q (.func e []) := hQ.app e (isOpaque_of_lookup he) [] (by simp [he0]) (by simp)
  have hsQ := hQ.app₂ (isOpaque_of_lookup hs) hs2
  have hsiQ : ∀ a, Q a → Q (.func si [a]) := fun a ha =>
    hQ.app si (isOpaque_of_lookup hsi) [a] (by simp [hsi1]) (by simp [ha])
  -- the group's sum and inverse of values with the property have it
  have hsum : ∀ a b, Q a → Q b → Q (P.baseTop s [a, b]) := fun a b ha hb => by
    rw [baseTop_of_lookup hs]
    change Q (Theories.DHGroup.gmul s si e a b)
    exact gNF_closed hQ.sub heQ hsQ hsiQ (args := [a, b]) (by simp [ha, hb]) fun v hv => by
      rcases hv with hv | hv <;> rcases List.mem_append.mp hv with hv | hv
      · exact ⟨a, by simp, .inl hv⟩
      · exact ⟨b, by simp, .inl hv⟩
      · exact ⟨a, by simp, .inr hv⟩
      · exact ⟨b, by simp, .inr hv⟩
  have hneg1 : ∀ a, Q a → Q (P.baseTop si [a]) := fun a ha => by
    rw [baseTop_of_lookup hsi]
    simp only [SymbolNorm.withoutMerge, SymbolNorm.apply]
    exact gNF_closed hQ.sub heQ hsQ hsiQ (args := [a]) (by simp [ha]) fun v hv =>
      ⟨a, by simp, hv.symm⟩
  -- `g` at a key and a value with the property, other than the unit
  have hbuild : ∀ (k : List (GTerm TSig)) (t r : GTerm TSig), (∀ w ∈ k, Q w) → Q t →
      k.length + 1 = n → linBuild P.baseTop u g j k t = some r → Q r := fun k t r hk ht hl hr => by
    obtain ⟨rfl, hne⟩ := linBuild_some.mp hr
    rw [baseTop_unitRule hg hj hl] at hne ⊢
    split_ifs at hne ⊢ with hte
    · exact absurd rfl hne
    · refine hQ.app g (isOpaque_of_lookup hg) _ ?_ fun w hw => ?_
      · rw [hgn, ← hl]
        exact (argPut_of_argSplit (argSplit_argPut (k := k) t (by omega))).2.symm
      · rcases mem_argPut.mp hw with rfl | hw
        · exact ht
        · exact hk w hw
  have hsplit : ∀ {w : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}, Q w →
      linSplit g n j none w = some (k, v) → (∀ x ∈ k, Q x) ∧ Q v ∧ k.length + 1 = n :=
    fun {w k v} hw hsp => by
      rcases linSplit_cases hsp with ⟨rfl, hl⟩ | ⟨-, -, o, ho, -⟩
      · exact ⟨fun x hx => hQ.sub (.func (mem_argPut.mpr (Or.inr hx)) (.refl _)) hw,
          hQ.sub (.func (mem_argPut.mpr (Or.inl rfl)) (.refl _)) hw, hl⟩
      · cases ho
  intro v hv
  rcases hv with hv | hv
  · refine forall_foldr_ins (P := Q) (fun g' f' r hg' hf' hm hr => ?_) (R := []) (by simp)
      (fun w hw => ?_) v hv
    · obtain ⟨k, va, vb, ha, hb⟩ := linear_mergeable.mp hm
      rw [linear_combine ha hb] at hr
      obtain ⟨hk, hva, hl⟩ := hsplit hg' ha
      exact hbuild k _ r hk (hsum va vb hva (hsplit hf' hb).2.1) hl hr
    · rcases List.mem_append.mp hw with hw | hw
      · exact hX w (.inl hw)
      · obtain ⟨w', hw', hn⟩ := List.mem_filterMap.mp hw
        have hw'Q := hX w' (.inr (List.mem_filter.mp hw').1)
        have hinvOf : SymbolNorm.invOf P.lookup s = some si := by simp [SymbolNorm.invOf, hs]
        cases hsp : linSplit g n j none w' with
        | none => simp [groupNeg, MergeForm.neg, hsp] at hn
        | some p =>
            obtain ⟨k, va⟩ := p
            simp only [groupNeg, Option.map_some, Option.getD_some, MergeForm.neg, hsp,
              hinvOf] at hn
            obtain ⟨hk, hva, hl⟩ := hsplit hw'Q hsp
            exact hbuild k _ w hk (hneg1 va hva) hl hn
  · exact hX v (.inr (List.mem_filter.mp hv).1)

/-- **The table's normalizing constructor keeps every closed property**, from an application with
it, where every entry keeps them. -/
theorem top_closed_of_keeps {Q : GTerm TSig → Prop} (hQ : Closed P Q) (f : TSig.FunSym)
    (args : List (GTerm TSig)) (hargs : ∀ a ∈ args, Q a) (hdef : Q (.func f args)) :
    Q (P.top f args) := by
  cases hk : P.lookup f with
  | none => rw [top_of_isOpaque (isOpaque_iff.mpr hk)]; exact hdef
  | some k =>
      have hkeep := hkp f k hk
      have hfo : P.isOpaque f = false := isOpaque_of_lookup hk
      cases k with
      | kept => rw [top_kept hk]; exact hdef
      | ring _ _ _ _ => exact hkeep.elim
      | group i u m =>
          obtain ⟨hf2, hi1, hu0, hio, huo, hmk⟩ := hkeep
          have huQ : Q (.func u []) := hQ.app u huo [] (by simp [hu0]) (by simp)
          have hiQ : ∀ x, Q x → Q (.func i [x]) := fun x hx =>
            hQ.app i hio [x] (by simp [hi1]) (by simp [hx])
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
          · rw [top_group_of_length hk (by simp)]; exact hdef
          · rw [top_group_of_length hk (by simp)]; exact hdef
          · have hab : ∀ v, Theories.DHGroup.InBag v
                (Theories.DHGroup.gadd (Theories.DHGroup.gflat f i u a)
                  (Theories.DHGroup.gflat f i u b)) → Q v := fun v hv => by
              rcases hv with hv | hv <;> rcases List.mem_append.mp hv with hv | hv
              · exact hQ.sub (Theories.DHGroup.gflat_atoms a v (.inl hv)).2 (hargs a (by simp))
              · exact hQ.sub (Theories.DHGroup.gflat_atoms b v (.inl hv)).2 (hargs b (by simp))
              · exact hQ.sub (Theories.DHGroup.gflat_atoms a v (.inr hv)).2 (hargs a (by simp))
              · exact hQ.sub (Theories.DHGroup.gflat_atoms b v (.inr hv)).2 (hargs b (by simp))
            cases m with
            | none =>
                rw [top_group hk]
                exact gNF_closed' huQ (hQ.app₂ hfo hf2) hiQ hab
            | some mf =>
                rw [top_groupM hk]
                match mf, hmk with
                | .linear g n j s none, ⟨si, e, hs, hsi, he, hg, hgn, hj, hs2, hsi1, he0⟩ =>
                    exact gNF_closed' huQ (hQ.app₂ hfo hf2) hiQ
                      (gpre_linear_closed hQ hs hsi he hg hgn hj hs2 hsi1 he0 hab)
          · rw [top_group_of_length hk (by simp)]; exact hdef
      | inverse m u =>
          obtain ⟨hf1, hm2, hu0, huo, mg, hm, hmk⟩ := hkeep
          have huQ : Q (.func u []) := hQ.app u huo [] (by simp [hu0]) (by simp)
          have hmQ := hQ.app₂ (isOpaque_of_lookup hm) hm2
          have hfQ : ∀ x, Q x → Q (.func f [x]) := fun x hx =>
            hQ.app f hfo [x] (by simp [hf1]) (by simp [hx])
          rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · rw [top_inverse_of_length hk (by simp)]; exact hdef
          · have ha : ∀ v, Theories.DHGroup.InBag v (Theories.DHGroup.gflat m f u a).swap → Q v :=
              fun v hv => hQ.sub (Theories.DHGroup.gflat_atoms a v hv.symm).2 (hargs a (by simp))
            cases mg with
            | none =>
                rw [top_inverse hk hm]
                exact gNF_closed' huQ hmQ hfQ ha
            | some mf =>
                rw [top_inverseM hk hm]
                match mf, hmk with
                | .linear g n j s none, ⟨si, e, hs, hsi, he, hg, hgn, hj, hs2, hsi1, he0⟩ =>
                    exact gNF_closed' huQ hmQ hfQ
                      (gpre_linear_closed hQ hs hsi he hg hgn hj hs2 hsi1 he0 ha)
          · rw [top_inverse_of_length hk (by simp)]; exact hdef
      | root r =>
          rw [top_root hk]
          cases hr : r.rewrite f args with
          | none => exact hdef
          | some t => exact hkeep Q hQ args t hargs hr
      | ac u m =>
          obtain ⟨hf2, hu0, hmerge⟩ := hkeep
          have happ := hQ.app₂ hfo hf2
          have huo : P.isOpaque u = false := by simpa [layer] using (h.symbols f _ hk).1.2
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
          · rw [top_ac_of_length hk (by simp)]; exact hdef
          · rw [top_ac_of_length hk (by simp)]; exact hdef
          · rw [top_ac hk]
            exact sum_closed hQ.sub (hQ.app u huo [] (by simp [hu0]) (by simp)) happ
              (hmerge Q hQ) (hargs a (by simp)) (hargs b (by simp))
          · rw [top_ac_of_length hk (by simp)]; exact hdef
      | acOnly =>
          have happ := hQ.app₂ hfo hkeep
          rw [top_acOnly hk]
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
          · rw [AC.acTop_len _ _ _ (by simp)]; exact hdef
          · rw [AC.acTop_len _ _ _ (by simp)]; exact hdef
          · obtain ⟨c, x, cs, hm, he⟩ :=
              AC.acTop_ac (f := f) (d := ⟨f⟩) (AC.acSpec₁ f) (acSpec₁_declFor f) a b
            have hel : ∀ e ∈ c :: x :: cs, Q e := by
              intro e he'
              rw [← hm] at he'
              rcases mem_insertAll.mp he' with he' | he'
              · rcases List.mem_append.mp he' with he' | he'
                · exact hQ.sub (AC.bag_subterm f a e he') (hargs a (by simp))
                · exact hQ.sub (AC.bag_subterm f b e he') (hargs b (by simp))
              · simp at he'
            rw [he]
            exact rebuild_closed happ (x :: cs) c (hel c (by simp))
              fun w hw => hel w (by simp [hw])
          · rw [AC.acTop_len _ _ _ (by simp)]; exact hdef

end Keeps

/-! ## The table's normalizing constructor -/

section Top

variable {P : PerSymbol TSig} {E rules : Equations TSig} (h : Laws P E rules)
  (hn : NonCancelling P)
include h hn

omit hn in
/-- **The table's normalizing constructor leaves the layer only as an argument**, at a symbol
whose entry cancels at most to an argument. -/
theorem top_offLayer_at {f : TSig.FunSym} (hsym : ∀ k, P.lookup f = some k → SymbolNonCancelling P f k)
    (hf : layer P f = true) {args : List (GTerm TSig)}
    (hargs : ∀ a ∈ args, Canon P.top a) (hoff : headIn (layer P) (P.top f args) = false) :
    P.top f args ∈ args := by
  obtain ⟨k, hk⟩ := lookup_of_layer hf
  have hsym := hsym k hk
  cases k with
  | kept => rw [top_kept hk] at hoff; simp [headIn, hf] at hoff
  | root r =>
      rw [top_root hk] at hoff ⊢
      cases hr : r.rewrite f args with
      | none => rw [hr] at hoff; simp [headIn, hf] at hoff
      | some t =>
          rw [hr] at hoff
          simp only [Option.getD_some] at hoff ⊢
          rcases hsym args t hargs hr with ht | ht
          · rw [ht] at hoff; cases hoff
          · exact ht
  | ac u m =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · rw [top_ac_of_length hk (by simp)] at hoff; simp [headIn, hf] at hoff
      · rw [top_ac_of_length hk (by simp)] at hoff; simp [headIn, hf] at hoff
      · rw [top_ac hk] at hoff ⊢
        rcases sum_offLayer (ac_top h hk) (ac_merge h hk) hsym hf
            (h.symbols f _ hk).1.2 (hargs a (by simp)) (hargs b (by simp)) hoff with he | he
        · rw [he]; simp
        · rw [he]; simp
      · rw [top_ac_of_length hk (by simp)] at hoff; simp [headIn, hf] at hoff
  | group _ _ _ | inverse _ _ | ring _ _ _ _ => exact hsym.elim
  | acOnly =>
      exfalso
      rw [top_acOnly hk] at hoff
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · rw [AC.acTop_len _ _ _ (by simp)] at hoff; simp [headIn, hf] at hoff
      · rw [AC.acTop_len _ _ _ (by simp)] at hoff; simp [headIn, hf] at hoff
      · obtain ⟨c, x, cs, -, he⟩ :=
          AC.acTop_ac (f := f) (d := ⟨f⟩) (AC.acSpec₁ f) (acSpec₁_declFor f) a b
        have hr : Spine.rebuild f c (x :: cs) = Spine.rebuild f (.func f [c, x]) cs := rfl
        rw [he, hr, headIn_rebuild hf cs _ (by simp [headIn, hf])] at hoff
        cases hoff
      · rw [AC.acTop_len _ _ _ (by simp)] at hoff; simp [headIn, hf] at hoff

/-- **The table's normalizing constructor leaves the layer only as an argument.** -/
theorem top_offLayer {f : TSig.FunSym} (hf : layer P f = true) {args : List (GTerm TSig)}
    (hargs : ∀ a ∈ args, Canon P.top a) (hoff : headIn (layer P) (P.top f args) = false) :
    P.top f args ∈ args :=
  top_offLayer_at h (hn.symbols f) hf hargs hoff

/-- **The table's normalizing constructor keeps every closed property**, from an application with
it. -/
theorem top_closed {Q : GTerm TSig → Prop} (hQ : Closed P Q) (f : TSig.FunSym)
    (args : List (GTerm TSig)) (hargs : ∀ a ∈ args, Q a) (hdef : Q (.func f args)) :
    Q (P.top f args) :=
  top_closed_of_keeps h hn.keeps hQ f args hargs hdef

end Top

/-! ## The carrier of a model -/

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : PerSymbol Sig.toGTermSignature} {E rules : Equations Sig.toGTermSignature}
  (h : Laws P E rules) (D : DestructorRules Sig.toGTermSignature)
  (hc : (rtheory P E rules h).Composable) (hd : D.DisjointFrom (rtheory P E rules h))

include hd in
/-- At a symbol of the theory the layer of a model's equations is the table's normalizing
constructor. -/
theorem destrTop_layer {f : Sig.FunSym} (hf : P.isOpaque f = false) (args : List Sig.GTerm) :
    destrTop (rtheory P E rules h) D f args = P.top f args := by
  have hnone : D.ruleFor f = none := by
    cases hr : D.ruleFor f with
    | none => rfl
    | some r =>
        obtain ⟨hrm, rfl⟩ := D.ruleFor_some hr
        have := hd.head_opaque r hrm
        change P.isOpaque r.head = true at this
        rw [hf] at this
        cases this
  exact destrTop_of_none _ D hnone args

/-- An argument normal in the model's carrier is canonical for the table. -/
theorem canon_of_normal {a : Sig.GTerm}
    (ha : (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).normTerm a
      = a) : Canon P.top a := by
  have hcan := canon_norm (destrTop_topCanon (rtheory P E rules h) D hc hd) a
  have : norm (destrTop (rtheory P E rules h) D) a = a := ha
  rw [this] at hcan
  exact canon_c_to_r (rtheory P E rules h) D hd hcan

/-- At a symbol of the theory, the model's carrier normalizes an application to normal arguments
by the table's normalizing constructor. -/
theorem normTerm_layer {f : Sig.FunSym} (hf : P.isOpaque f = false) {args : List Sig.GTerm}
    (hargs : ∀ a ∈ args,
      (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).normTerm a = a) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).normTerm
      (.func f args) = P.top f args := by
  have hmap : args.map (norm (destrTop (rtheory P E rules h) D)) = args :=
    (List.map_congr_left hargs).trans (List.map_id _)
  change norm (destrTop (rtheory P E rules h) D) (.func f args) = _
  rw [norm_func, hmap, destrTop_layer h D hd hf args]

omit [Destructors Sig.toGTermSignature] in
theorem onLayer_eq_headIn (t : Sig.GTerm) :
    onLayer (RTheory.theorySymbol (rtheory P E rules h)) t = headIn (layer P) t := by
  cases t <;> rfl

/-- **A carrier that normalizes a table's symbols by the table**: at a symbol of `P`, an
application to normal arguments is normalized by `P.top`, and a normal form is canonical for
`P.top`.  The carrier of a model over `P` is one (`TableCarrier.withDestructors`), and so is that
of a model over a table `P` is a part of (`TableCarrier.part`). -/
structure TableCarrier (T : GTheory Sig) (P : PerSymbol Sig.toGTermSignature) : Prop where
  normTerm_layer : ∀ {f : Sig.FunSym}, P.isOpaque f = false → ∀ {args : List Sig.GTerm},
    (∀ a ∈ args, T.normTerm a = a) → T.normTerm (.func f args) = P.top f args
  canon : ∀ {a : Sig.GTerm}, T.normTerm a = a → Canon P.top a

/-- The carrier of a model over the table, with any layer of equations on it. -/
theorem TableCarrier.withDestructors :
    TableCarrier (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)) P :=
  ⟨fun hf _ hargs => PerSymbol.normTerm_layer h D hc hd hf hargs,
    fun ha => canon_of_normal h D hc hd ha⟩

variable {T : GTheory Sig}

omit [Destructors Sig.toGTermSignature] in
theorem onLayer_layer (t : Sig.GTerm) : onLayer (layer P) t = headIn (layer P) t := by
  cases t <;> rfl

/-- **The carrier leaves the table's layer only as an argument** at a symbol whose entry cancels
at most to an argument. -/
theorem TableCarrier.offLayer_at (C : TableCarrier T P) (h : Laws P E rules) {f : Sig.FunSym}
    (hsym : ∀ k, P.lookup f = some k → SymbolNonCancelling P f k) (hf : layer P f = true)
    (args : List Sig.GTerm) (hargs : ∀ a ∈ args, T.normTerm a = a)
    (hoff : onLayer (layer P) (T.normTerm (.func f args)) = false) :
    T.normTerm (.func f args) ∈ args := by
  have hf' : P.isOpaque f = false := by simpa [layer] using hf
  rw [C.normTerm_layer hf' hargs] at hoff ⊢
  exact top_offLayer_at h hsym hf (fun a ha => C.canon (hargs a ha))
    (by rw [← onLayer_layer]; exact hoff)

/-- **The carrier leaves the table's layer only as an argument.** -/
theorem TableCarrier.offLayerArgument (C : TableCarrier T P) (h : Laws P E rules)
    (hn : NonCancelling P) : T.OffLayerArgument (layer P) :=
  fun f hf args hargs hoff => C.offLayer_at h (hn.symbols f) hf args hargs hoff

/-- **The table's layer-atom law, for the carrier.** -/
theorem TableCarrier.layerAtomsLaw (C : TableCarrier T P) (h : Laws P E rules) :
    T.LayerAtomsLaw (layer P) := by
  intro g hg vs w hw
  have hn : ∀ a ∈ vs.map T.normTerm, T.normTerm a = a := fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact T.normTerm_idempotent v
  rw [T.normFunc_congr g vs (vs.map T.normTerm) (by simp [Function.comp_def, T.normTerm_idempotent]),
    C.normTerm_layer (by simpa [layer] using hg) hn] at hw
  obtain ⟨a, ha, hwa⟩ := layerAtomsClosed h g hg _ w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  exact ⟨v, hv, hwa⟩

/-- **The carrier of a model over the theory leaves the layer only as an argument** at a symbol
whose entry cancels at most to an argument, with any layer of equations on it. -/
theorem offLayer_withDestructors_at {f : Sig.FunSym}
    (hsym : ∀ k, P.lookup f = some k → SymbolNonCancelling P f k)
    (hf : RTheory.theorySymbol (rtheory P E rules h) f = true) (args : List Sig.GTerm)
    (hargs : ∀ a ∈ args,
      (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).normTerm a = a)
    (hoff : onLayer (RTheory.theorySymbol (rtheory P E rules h))
      ((GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).normTerm
        (.func f args)) = false) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).normTerm
      (.func f args) ∈ args :=
  (TableCarrier.withDestructors h D hc hd).offLayer_at h hsym hf args hargs hoff

/-- **The carrier of a model over the theory leaves the layer only as an argument**, with any
layer of equations on it. -/
theorem offLayerArgument_withDestructors (hn : NonCancelling P) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).OffLayerArgument
      (RTheory.theorySymbol (rtheory P E rules h)) :=
  (TableCarrier.withDestructors h D hc hd).offLayerArgument h hn

/-- **The carrier of a model over the theory has the construction laws**, where every entry keeps
every closed property,, with any layer of
equations whose right-hand sides at constructors' heads are public constants or nullary
constructors, when the theory's symbols are constructors. -/
theorem constructionLaws_withDestructors_of_keeps
    (hkp : ∀ f k, P.lookup f = some k → SymbolKeeps P f k)
    (hconsT : ∀ g, P.isOpaque g = false → Sig.isDestructor g = false)
    (hrhs : D.rhsConstructorB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).ConstructionLaws := by
  refine .of_constructors (withDestructors_theory_normFreshSubterm _ D hc hd)
    fun f hf args hlen hargs => ?_
  have hmap : args.map (norm (destrTop (rtheory P E rules h) D)) = args :=
    (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
  change (norm (destrTop (rtheory P E rules h) D) (.func f args)).Constructible
  rw [norm_func, hmap]
  have hdef : (GTerm.func f args).Constructible :=
    GTerm.constructible_func hf hlen fun a ha => (hargs a ha).2
  cases hop : P.isOpaque f with
  | false =>
      rw [destrTop_layer h D hd hop args]
      exact top_closed_of_keeps h hkp ⟨fun hs ht => ht.of_subterm hs,
        fun g hg bs hbs hb => GTerm.constructible_func (hconsT g hg) hbs hb⟩ f args
        (fun a ha => (hargs a ha).2) hdef
  | true =>
      have hcanon : ∀ c ∈ args, Canon (rtheory P E rules h).top c := fun c hcm =>
        canon_of_normal h D hc hd (hargs c hcm).1
      rcases destrTop_opaque_cases (rtheory P E rules h) D hop hcanon with
        he | ⟨r, hr, rfl, τ, he⟩
      · rw [he]; exact hdef
      · rw [he]
        obtain ⟨h1, h2, -⟩ := DestructorRules.rhsConstructorB_spec hrhs hr hf τ
        exact ⟨h1, h2⟩

/-- **The carrier of a model over the theory has the construction laws**, with any layer of
equations whose right-hand sides at constructors' heads are public constants or nullary
constructors, when the theory's symbols are constructors. -/
theorem constructionLaws_withDestructors (hn : NonCancelling P)
    (hconsT : ∀ g, P.isOpaque g = false → Sig.isDestructor g = false)
    (hrhs : D.rhsConstructorB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)).ConstructionLaws :=
  constructionLaws_withDestructors_of_keeps h D hc hd hn.keeps hconsT hrhs

end Model

end Tamalean.Metatheory.Theories.PerSymbol

namespace Tamalean.Metatheory.Theories

open Tamalean.Engine Tamalean.Metatheory

/-- **A theory whose normal forms leave its layer only as one of the arguments**, with what the
built-in criteria need of the carrier of a model over it, with any layer of the model's equations:
that law (`offLayer`), and the construction laws (`constructionLaws`) when the theory's symbols
are constructors and the layer's right-hand sides at constructors' heads are public constants or
nullary constructors, which the kernel decides per model.  A theory described per symbol has it
from its table (`ofPerSymbol`, `ofCheck`, `ofTable`). -/
class NonCancellingTheory (Symbols : GTermSignature → Type)
    [T : NormalizedEquationalTheory Symbols] : Prop where
  offLayer {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (T.rtheory S)) :
    (GTheory.ofRTheory (RTheory.withDestructors (T.rtheory S) D (T.composable S) hd)).OffLayerArgument
      (RTheory.theorySymbol (T.rtheory S))
  constructionLaws {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (T.rtheory S)) :
    Sig.funSymbols.all (fun f => (T.rtheory S).isOpaque f || !Sig.isDestructor f) = true →
    D.rhsConstructorB = true →
    (GTheory.ofRTheory (RTheory.withDestructors (T.rtheory S) D (T.composable S) hd)).ConstructionLaws

/-- **A theory whose rewrite theory is a table's, and the table cancels at most to an
argument**, for any `NormalizedEquationalTheory` instance whose rewrite theory is the table's
(`hr`), such as one that also names a union for the leaf tactics. -/
theorem NonCancellingTheory.ofTable {Symbols : GTermSignature → Type}
    [T : NormalizedEquationalTheory Symbols]
    (P : ∀ {TSig : GTermSignature}, Symbols TSig → PerSymbol TSig)
    (rules : ∀ {TSig : GTermSignature}, Symbols TSig → Equations TSig)
    (h : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      PerSymbol.Laws (P S) (T.equations S) (rules S))
    (hn : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      PerSymbol.NonCancelling (P S))
    (hr : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      T.rtheory S = PerSymbol.rtheory (P S) _ (rules S) (h S)) :
    NonCancellingTheory Symbols where
  offLayer {Sig} _ S D hd := by
    have key : ∀ (R : RTheory Sig.toGTermSignature),
        R = PerSymbol.rtheory (P S) _ (rules S) (h S) → ∀ (hc : R.Composable)
        (hd : D.DisjointFrom R),
        (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).OffLayerArgument
          (RTheory.theorySymbol R) := by
      intro R hR hc hd
      subst hR
      exact PerSymbol.offLayerArgument_withDestructors (h S) D hc hd (hn S)
    exact key _ (hr S) _ hd
  constructionLaws {Sig} _ S D hd hb hrhs := by
    have key : ∀ (R : RTheory Sig.toGTermSignature),
        R = PerSymbol.rtheory (P S) _ (rules S) (h S) → ∀ (hc : R.Composable)
        (hd : D.DisjointFrom R),
        Sig.funSymbols.all (fun f => R.isOpaque f || !Sig.isDestructor f) = true →
        (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).ConstructionLaws := by
      intro R hR hc hd hb
      subst hR
      refine PerSymbol.constructionLaws_withDestructors (h S) D hc hd (hn S) (fun g hg => ?_) hrhs
      have := List.all_eq_true.mp hb g (GTermSignature.funSymbols_complete _ g)
      change ((P S).isOpaque g || _) = true at this
      simpa [hg] using this
    exact key _ (hr S) _ hd hb

/-- **A theory described per symbol whose table cancels at most to an argument.** -/
theorem NonCancellingTheory.ofPerSymbol {Symbols : GTermSignature → Type}
    [EquationalTheory Symbols]
    (P : ∀ {TSig : GTermSignature}, Symbols TSig → PerSymbol TSig)
    (rules : ∀ {TSig : GTermSignature}, Symbols TSig → Equations TSig)
    (h : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      PerSymbol.Laws (P S) (EquationalTheory.equations S) (rules S))
    (hn : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      PerSymbol.NonCancelling (P S)) :
    @NonCancellingTheory Symbols (NormalizedEquationalTheory.ofPerSymbol P rules h) :=
  @NonCancellingTheory.ofTable Symbols (NormalizedEquationalTheory.ofPerSymbol P rules h) P rules
    h hn fun _ => rfl

/-- **A theory described per symbol whose entries the kernel's check accepts**
(`PerSymbol.nonCancellingB`): kept symbols, and associative and commutative ones without a merge,
with a linear merge into a kept symbol, or without a unit. -/
theorem NonCancellingTheory.ofCheck {Symbols : GTermSignature → Type}
    [EquationalTheory Symbols]
    (P : ∀ {TSig : GTermSignature}, Symbols TSig → PerSymbol TSig)
    (rules : ∀ {TSig : GTermSignature}, Symbols TSig → Equations TSig)
    (h : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      PerSymbol.Laws (P S) (EquationalTheory.equations S) (rules S))
    (hc : ∀ {TSig : GTermSignature} (S : Symbols TSig), PerSymbol.nonCancellingB (P S) = true) :
    @NonCancellingTheory Symbols (NormalizedEquationalTheory.ofPerSymbol P rules h) :=
  .ofPerSymbol P rules h fun S => PerSymbol.nonCancelling_of_check (h S) (hc S)

end Tamalean.Metatheory.Theories
