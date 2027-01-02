module

public import Tamalean.Metatheory.Theories.NormalForm.FirstKnown
public import Tamalean.Metatheory.Theories.NormalForm.Group

/-!
# The closures at `add` and `neg`

Both closures are instances of the closure of a **signed list** of known normal forms, whose
target is the normal form of the sum of their signed bags (`sval`, `sumCloses`): `p + q` is the sum
of `[(+, p), (+, q)]` (`addCloses`), `-a` that of `[(-, a)]` (`negClosesAt`).  It holds under any
mode (`Mode`), by induction on a lexicographic measure.  An element weighs
`3^(when the run first knew it)`, an atom of the sum nothing (`weight`, `kidx`).  First comes the
weight of the elements of sign `-` whose negation is no normal form (`NegD`); then twice the weight
of all, one more with an element of sign `-` that is no atom (`rmeasure`).

* An element is replaced by its parts (`parts`), the arguments of the first step that knew it
  (`partsAt`) when that step is a construction at `add`, `neg` or `zero`, or a deconstruction
  at `add` or `neg`; the run knew them earlier.  Parts of an element with sign `+` that the run has
  as `KD` from no `d_neg_0` have sign `+` or a normal negation, so are no `NegD`.
* An element with sign `+` that the run has as `KD` from a step that is no deconstruction at
  `add` is read last: the sum of the rest, then the construction at `add`, or the deconstruction
  that reads the element (`Mode.closes_of_readable`).
* A readable `NegD` element is replaced by its negation with sign `+`, closed the same way.  The
  `NegD` weight drops, and parts of an element with sign `+` are no `NegD`, so the cycle through the
  negation's parts ends.
* What is left is a list of atoms and elements with sign `-` and no negative atoms, built as
  its Lankford normal form (`lankfordCloses`): the comb of its negative part (the sum of the
  list with every sign flipped and its positive atoms added), its negation, and the comb of
  that with the positive atoms, which are elements. A list of atoms is built so too
  (`atomsCloses`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF ginv gadd nfPair gList)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom gcoef coef)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Signed lists and their sums -/

section Sums

variable (S : GroupSyms Sig.toGTermSignature)

/-- The signed bag of a signed term. -/
def sflat (e : Bool × Sig.GTerm) : SBag Sig.toGTermSignature :=
  if e.1 then gflat S.add S.neg S.zero e.2 else (gflat S.add S.neg S.zero e.2).swap

/-- The signed bag of a signed list. -/
def sbag : List (Bool × Sig.GTerm) → SBag Sig.toGTermSignature
  | [] => ([], [])
  | e :: L => gadd (sflat S e) (sbag L)

/-- **The sum of a signed list**: the normal form of its signed bag. -/
def sval (L : List (Bool × Sig.GTerm)) : Sig.GTerm := gNF S.add S.neg S.zero (sbag S L)

/-- A term whose normal form is the sum. -/
def sexpr : List (Bool × Sig.GTerm) → Sig.GTerm
  | [] => .func S.zero []
  | e :: L => .func S.add [if e.1 then e.2 else .func S.neg [e.2], sexpr L]

/-- The coefficient of an atom in a signed term. -/
def scoef (x : Sig.GTerm) (e : Bool × Sig.GTerm) : Int :=
  if e.1 then coef S.add S.neg S.zero x e.2 else - coef S.add S.neg S.zero x e.2

variable {S}

theorem gcoef_sflat (x : Sig.GTerm) (e : Bool × Sig.GTerm) :
    gcoef x (sflat S e) = scoef S x e := by
  unfold sflat scoef coef
  split <;> simp

theorem gcoef_sbag (x : Sig.GTerm) :
    ∀ L : List (Bool × Sig.GTerm), gcoef x (sbag S L) = (L.map (scoef S x)).sum
  | [] => by simp [sbag]
  | e :: L => by simp [sbag, gcoef_sflat, gcoef_sbag x L]

theorem sbag_atoms : ∀ (L : List (Bool × Sig.GTerm)) (v : Sig.GTerm), DHGroup.InBag v (sbag S L) →
    IsGAtom S.add S.neg S.zero v
  | [], v, h => by simp [sbag, DHGroup.InBag] at h
  | e :: L, v, h => by
      rcases DHGroup.inBag_gadd h with h | h
      · unfold sflat at h
        split at h
        · exact DHGroup.isGAtom_of_inBag h
        · exact DHGroup.atoms_swap_gflat _ v h
      · exact sbag_atoms L v h

/-- The coefficients of the sum are the list's. -/
theorem coef_sval (L : List (Bool × Sig.GTerm)) (x : Sig.GTerm) :
    coef S.add S.neg S.zero x (sval S L) = (L.map (scoef S x)).sum := by
  rw [sval, DHGroup.coef_gNF (sbag_atoms L), gcoef_sbag]

/-- Two lists with the same coefficients have the same sum. -/
theorem sval_congr {L L' : List (Bool × Sig.GTerm)}
    (h : ∀ x, (L.map (scoef S x)).sum = (L'.map (scoef S x)).sum) : sval S L = sval S L' :=
  DHGroup.gNF_congr fun x => by rw [gcoef_sbag, gcoef_sbag, h]

/-- Sums of integers along permuted lists agree. -/
theorem perm_sum_int {α : Type} {f : α → Int} {L L' : List α} (h : L.Perm L') :
    (L.map f).sum = (L'.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sval_perm {L L' : List (Bool × Sig.GTerm)} (h : L.Perm L') : sval S L = sval S L' :=
  sval_congr fun _ => perm_sum_int h

variable {T : GTheory Sig} (hmod : GroupNormal T S)
include hmod

/-- **The sum is the normal form of the list's expression**, for normal elements. -/
theorem normTerm_sexpr :
    ∀ L : List (Bool × Sig.GTerm), (∀ e ∈ L, T.normTerm e.2 = e.2) →
      T.normTerm (sexpr S L) = sval S L
  | [], _ => by
      rw [sexpr, hmod.normTerm_zero]
      rfl
  | e :: L, hL => by
      have he := hL e (by simp)
      rw [sexpr, hmod.normTerm_add, normTerm_sexpr L (fun e' h => hL e' (by simp [h]))]
      refine DHGroup.gNF_congr fun x => ?_
      have h1 := coef_sval (S := S) L x
      simp only [coef] at h1
      rw [DHGroup.gcoef_gadd, h1, gcoef_sbag, List.map_cons, List.sum_cons]
      congr 1
      unfold scoef
      split
      · rw [he]; rfl
      · rw [hmod.normTerm_neg, he]
        exact DHGroup.coef_ginv x e.2

/-- The sum of a list of normal forms is a normal form. -/
theorem sval_normal {L : List (Bool × Sig.GTerm)} (hL : ∀ e ∈ L, T.normTerm e.2 = e.2) :
    T.normTerm (sval S L) = sval S L := by
  rw [← normTerm_sexpr hmod L hL, T.normTerm_idempotent]

/-- **A sum of two normal forms** is the sum of their list. -/
theorem normTerm_add_eq_sval {p q : Sig.GTerm} (hp : T.normTerm p = p) (hq : T.normTerm q = q) :
    T.normTerm (.func S.add [p, q]) = sval S [(true, p), (true, q)] := by
  rw [hmod.normTerm_add, hp, hq]
  refine DHGroup.gNF_congr fun x => ?_
  rw [DHGroup.gcoef_gadd, gcoef_sbag]
  simp [scoef, coef]

/-- **The negation of a normal form** is the sum of its one-element list with sign `-`. -/
theorem normTerm_neg_eq_sval {a : Sig.GTerm} (ha : T.normTerm a = a) :
    T.normTerm (.func S.neg [a]) = sval S [(false, a)] := by
  rw [hmod.normTerm_neg, ha, ginv]
  refine DHGroup.gNF_congr fun x => ?_
  rw [DHGroup.gcoef_swap, gcoef_sbag]
  simp [scoef, coef]

/-- **A normal form added to a sum** is the sum of the longer list. -/
theorem normTerm_add_sval {c : Sig.GTerm} (hc : T.normTerm c = c) {L : List (Bool × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.2 = e.2) :
    T.normTerm (.func S.add [c, sval S L]) = sval S ((true, c) :: L) := by
  rw [hmod.normTerm_add, hc, sval_normal hmod hL]
  refine DHGroup.gNF_congr fun x => ?_
  have h1 := coef_sval (S := S) L x
  simp only [coef] at h1
  rw [DHGroup.gcoef_gadd, h1, gcoef_sbag, List.map_cons, List.sum_cons]
  simp [scoef, coef]

/-- The coefficients of a sum of two normal forms. -/
theorem coef_add {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (x : Sig.GTerm) :
    coef S.add S.neg S.zero x (T.normTerm (.func S.add [a, b])) =
      coef S.add S.neg S.zero x a + coef S.add S.neg S.zero x b := by
  rw [hmod.normTerm_add, ha, hb, DHGroup.coef_gmul]

/-- The coefficients of the negation of a normal form. -/
theorem coef_neg {a : Sig.GTerm} (ha : T.normTerm a = a) (x : Sig.GTerm) :
    coef S.add S.neg S.zero x (T.normTerm (.func S.neg [a])) = - coef S.add S.neg S.zero x a := by
  rw [hmod.normTerm_neg, ha, DHGroup.coef_ginv]

omit hmod in
/-- A comb of two terms or more is a sum. -/
theorem encode_ne_neg {L : List Sig.GTerm} (hL : 2 ≤ L.length) (bs : List Sig.GTerm) :
    Tamalean.Engine.Theories.Xor.encode S.add S.zero L ≠ .func S.neg bs := by
  obtain ⟨L', z, rfl⟩ : ∃ L' z, L = L' ++ [z] :=
    ⟨L.dropLast, L.getLast (List.ne_nil_of_length_pos (by omega)),
      (List.dropLast_append_getLast _).symm⟩
  have hL' : L' ≠ [] := by
    rintro rfl
    simp at hL
  rw [DHGroup.encode_append_one hL']
  intro h
  exact S.symbols_ne.1 (GTerm.func.inj h).1

/-- **A term whose negation is its own normal form has no negative atom**: a normal form headed
by `neg` is the negation of the comb of its negative atoms. -/
theorem pure_of_negNormal {a : Sig.GTerm} (ha : T.normTerm a = a)
    (hn : T.normTerm (.func S.neg [a]) = .func S.neg [a]) :
    (gflat S.add S.neg S.zero a).2 = [] := by
  have hat : ∀ v, DHGroup.InBag v (gflat S.add S.neg S.zero a) →
      IsGAtom S.add S.neg S.zero v := fun v hv => DHGroup.isGAtom_of_inBag hv
  -- the bag of a normal form is its canonical pair
  have hred : nfPair (gflat S.add S.neg S.zero a) = gflat S.add S.neg S.zero a := by
    have h1 := DHGroup.gflat_gNF hat
    rw [hmod.gNF_gflat ha] at h1
    exact h1.symm
  rw [hmod.normTerm_neg, ha, ginv, DHGroup.gNF_def, DHGroup.genc_def] at hn
  -- the comb is a single negation, so the negation has no positive atom
  have hP : (nfPair (gflat S.add S.neg S.zero a).swap).1 = [] := by
    generalize hPQ : nfPair (gflat S.add S.neg S.zero a).swap = X at hn
    obtain ⟨P, Q⟩ := X
    have hPat : ∀ v ∈ P, IsGAtom S.add S.neg S.zero v := fun v hv => by
      have h := DHGroup.mem_nfPair (X := (gflat S.add S.neg S.zero a).swap) (v := v)
        (by rw [hPQ]; exact Or.inl hv)
      exact hat v (Or.symm h)
    dsimp only at hn ⊢
    cases Q with
    | nil =>
        rw [DHGroup.gList_nil] at hn
        match P, hPat, hn with
        | [], _, hn =>
            exact absurd (GTerm.func.inj hn).1 S.symbols_ne.2.2.symm
        | [x], hPat, hn => exact absurd hn ((hPat x (by simp)).2.1 a)
        | _ :: _ :: _, _, hn => exact absurd hn (encode_ne_neg (by simp) _)
    | cons q qs =>
        rw [DHGroup.gList_cons] at hn
        cases P with
        | nil => rfl
        | cons x P =>
            refine absurd hn (encode_ne_neg ?_ _)
            rw [(Tamalean.Metatheory.Sorted.perm_sortedInsert _ _).length_eq]
            simp
  -- a negative atom would be a positive one of the negation
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  have h1 := (DHGroup.count_nfPair x (gflat S.add S.neg S.zero a).swap).1
  rw [hP] at h1
  have hd := (DHGroup.reduced_nfPair (gflat S.add S.neg S.zero a)).disjoint x
  rw [hred] at hd
  have := List.count_pos_iff.mpr hx
  simp only [List.count_nil, Prod.fst_swap, Prod.snd_swap] at h1
  omega

end Sums

/-! ## The parts of a known term -/

section Parts

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : GroupSyms Sig.toGTermSignature}

omit [Destructors Sig.toGTermSignature] in
/-- A term that is no application of a symbol of the group is an atom of the sum. -/
theorem isGAtom_of_ne {u : Sig.GTerm} (h : ∀ g args, GroupSym S g → u ≠ .func g args) :
    IsGAtom S.add S.neg S.zero u :=
  ⟨fun ⟨_, _, e⟩ => h _ _ (.inl rfl) e, fun _ => h _ _ (.inr (.inl rfl)), h _ _ (.inr (.inr rfl))⟩

omit [Destructors Sig.toGTermSignature] in
/-- A term that is no atom of the sum is on the layer. -/
theorem onLayer_of_not_atom {inT : Sig.FunSym → Bool}
    (hsyms : inT S.add = true ∧ inT S.neg = true ∧ inT S.zero = true) {u : Sig.GTerm}
    (h : ¬ IsGAtom S.add S.neg S.zero u) : onLayer inT u = true := by
  by_contra hl
  refine h (isGAtom_of_ne ?_)
  rintro g args (rfl | rfl | rfl) rfl <;> simp [onLayer, hsyms] at hl

variable {nf : List (Sig.FunSym × Sig.FunSym)} (C : Local registry nf)
  (hmod : GroupNormal registry.theory S)
  (hsyms : C.inT S.add = true ∧ C.inT S.neg = true ∧ C.inT S.zero = true)
  {D D₀ : TheoryDeduction Sig} {G : Sig.FunSym → Prop} (hD : C.AdmitsAt G D₀)

include hmod hsyms hD in
/-- **The parts of a known term**: an atom of the sum, a term readable at the group's symbols, or at
most two signed terms the run knew earlier, with its coefficients: the arguments of the first step
that knew it (`partsAt`).  A part with sign `-` is the argument of a normal construction at `neg`,
or the term is readable at `add`. -/
theorem parts {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry D D₀} (hnd : M.Inv acc)
    {u : Sig.GTerm} (hk : Known t u) :
    IsGAtom S.add S.neg S.zero u ∨ ReadableAt (GroupSym S) acc u ∨
      ∃ P : List (Bool × Sig.GTerm), P.length ≤ 2 ∧
        (∀ p ∈ P, registry.theory.normTerm p.2 = p.2 ∧ Known t p.2 ∧
          kidx acc p.2 < kidx acc u) ∧
        (∀ x, (P.map (scoef S x)).sum = coef S.add S.neg S.zero x u) ∧
        ((∀ p ∈ P, p.1 = true ∨
            registry.theory.normTerm (.func S.neg [p.2]) = .func S.neg [p.2]) ∨
          ReadableAt (· = S.add) acc u) := by
  refine (partsAt C.split C.payload hD.normal (G := GroupSym S)
    (fun g hg => hD.inT g (by rcases hg with rfl | rfl | rfl <;> simp [hsyms])) hacc hnd hk).imp
    isGAtom_of_ne (Or.imp_right fun ⟨g, args, hg, hl, hu, hpk, hsrc⟩ => ?_)
  rcases hg with rfl | rfl | rfl
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hl.trans S.arity.1)
    have ha := hpk a (by simp)
    have hb := hpk b (by simp)
    refine ⟨[(true, a), (true, b)], by simp, by simpa using ⟨ha, hb⟩, fun x => ?_, .inl (by simp)⟩
    rw [hu, coef_add hmod ha.1 hb.1]
    simp [scoef]
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hl.trans S.arity.2.1)
    have ha := hpk a (by simp)
    refine ⟨[(false, a)], by simp, by simpa using ha, fun x => ?_, ?_⟩
    · rw [hu, coef_neg hmod ha.1]
      simp [scoef]
    · exact hsrc.imp (fun hN => by simpa using hN.trans (hmod.acCanon_neg _ ha.1))
        fun h => h.mono (by rintro _ rfl; exact S.symbols_ne.1)
  · obtain rfl := List.length_eq_zero_iff.mp (hl.trans S.arity.2.2)
    refine ⟨[], by simp, by simp, fun x => ?_, .inl (by simp)⟩
    rw [hu, hmod.normTerm_zero, DHGroup.coef_one]
    rfl

end Parts

/-! ## The closures at `add` and `neg` -/

section Closure

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **A block extends the run under the mode `M` to one that knows the list's sum.** -/
def SumClosesM {D D₀ : TheoryDeduction Sig} (M : Mode registry D D₀)
    (S : GroupSyms Sig.toGTermSignature)
    (acc : GDetailedTrace Sig) (t : GState Sig) (L : List (Bool × Sig.GTerm)) : Prop :=
  ∃ blk t', M.Ext acc t blk t' ∧ Known t' (sval S L)

variable {S : GroupSyms Sig.toGTermSignature}

variable (S) in
/-- A list with an element of sign `-` that is no atom of the sum. -/
def NegComposite (L : List (Bool × Sig.GTerm)) : Prop :=
  ∃ e ∈ L, e.1 = false ∧ ¬ IsGAtom S.add S.neg S.zero e.2

variable (registry S) in
/-- **An element of sign `-` whose negation is no normal form**, and no atom. -/
def NegD (e : Bool × Sig.GTerm) : Prop :=
  e.1 = false ∧ ¬ IsGAtom S.add S.neg S.zero e.2 ∧
    registry.theory.normTerm (.func S.neg [e.2]) ≠ .func S.neg [e.2]

theorem not_negD_true {u : Sig.GTerm} : ¬ NegD registry S (true, u) := fun h => by
  simp [NegD] at h

open Classical in
variable (S) in
/-- **The second component of the measure**: twice the weight of the elements that are no atom, one
more with one of sign `-`. -/
noncomputable def rmeasure (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) : Nat :=
  2 * weight (fun e => ¬ IsGAtom S.add S.neg S.zero e.2) Prod.snd acc L +
    if NegComposite S L then 1 else 0

/-- Parts signed as the term they replace. -/
theorem sum_scoef_sign (s : Bool) (x : Sig.GTerm) :
    ∀ P : List (Bool × Sig.GTerm),
      ((P.map fun p => (s == p.1, p.2)).map (scoef S x)).sum =
        if s then (P.map (scoef S x)).sum else - (P.map (scoef S x)).sum
  | [] => by cases s <;> simp
  | ⟨b, v⟩ :: P => by
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        sum_scoef_sign s x P]
      cases s <;> cases b <;> simp [scoef] <;> omega

/-- The list with every sign flipped. -/
def sflip (L : List (Bool × Sig.GTerm)) : List (Bool × Sig.GTerm) := L.map fun e => (!e.1, e.2)

theorem sum_scoef_sflip (x : Sig.GTerm) (L : List (Bool × Sig.GTerm)) :
    ((sflip L).map (scoef S x)).sum = - (L.map (scoef S x)).sum := by
  simpa [sflip] using sum_scoef_sign false x L

/-- Known atoms with sign `+` sum to their counts. -/
theorem sum_scoef_atoms (x : Sig.GTerm) :
    ∀ {P : List Sig.GTerm}, (∀ v ∈ P, IsGAtom S.add S.neg S.zero v) →
      (((P.map fun v => (true, v)).map (scoef S x)).sum = (List.count x P : Int))
  | [], _ => by simp
  | v :: P, h => by
      have ih := sum_scoef_atoms x (P := P) (fun w hw => h w (by simp [hw]))
      have hv : scoef S x (true, v) = (List.count x [v] : Int) := by
        show coef S.add S.neg S.zero x v = _
        rw [coef, DHGroup.gflat_atom (h v (by simp))]
        simp [DHGroup.gcoef]
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, hv,
        show v :: P = [v] ++ P from rfl, List.count_append]
      push_cast
      omega

/-- An element of sign `-` without negative atoms adds no positive coefficient. -/
theorem scoef_false_nonpos {u : Sig.GTerm} (h : (gflat S.add S.neg S.zero u).2 = [])
    (x : Sig.GTerm) : scoef S x (false, u) ≤ 0 := by
  show - coef S.add S.neg S.zero x u ≤ 0
  unfold coef DHGroup.gcoef
  rw [h, List.count_nil]
  omega

theorem exists_pos_of_sum_pos {α : Type} {f : α → Int} :
    ∀ {L : List α}, 0 < (L.map f).sum → ∃ a ∈ L, 0 < f a
  | [], h => by simp at h
  | a :: L, h => by
      rw [List.map_cons, List.sum_cons] at h
      by_cases ha : 0 < f a
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨b, hb, hb'⟩ := exists_pos_of_sum_pos (f := f) (L := L) (by omega)
        exact ⟨b, by simp [hb], hb'⟩

end Closure

/-! ## The base without composites: combs of known terms -/

section Combs

open Tamalean.Engine.Theories.Xor (encode)

variable {S : GroupSyms Sig.toGTermSignature}

/-- An atom of a list's signed bag is an atom of one of its elements. -/
theorem inBag_sbag : ∀ {L : List (Bool × Sig.GTerm)} {v : Sig.GTerm},
    DHGroup.InBag v (sbag S L) → ∃ e ∈ L, DHGroup.InBag v (gflat S.add S.neg S.zero e.2)
  | [], v, h => by simp [sbag, DHGroup.InBag] at h
  | e :: L, v, h => by
      rcases DHGroup.inBag_gadd h with h | h
      · refine ⟨e, by simp, ?_⟩
        unfold sflat at h
        split at h
        · exact h
        · exact Or.symm h
      · obtain ⟨e', he', h'⟩ := inBag_sbag h
        exact ⟨e', by simp [he'], h'⟩

/-- An element of a comb is a subterm of it. -/
theorem isSubterm_encode {x : Sig.GTerm} :
    ∀ {xs : List Sig.GTerm}, x ∈ xs → x.IsSubterm (encode S.add S.zero xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton ys a ih =>
      intro h
      by_cases hys : ys = []
      · subst hys
        obtain rfl : x = a := by simpa using h
        exact .refl _
      rw [DHGroup.encode_append_one hys]
      rcases List.mem_append.mp h with h | h
      · exact .func (by simp) (ih h)
      · obtain rfl : x = a := by simpa using h
        exact .func (by simp) (.refl _)

end Combs

namespace Local

open Tamalean.Engine.Theories.Xor (encode)

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : GroupSyms Sig.toGTermSignature} {nf : List (Sig.FunSym × Sig.FunSym)}
  (C : Local registry nf) {D D₀ : TheoryDeduction Sig}
  (hmod : GroupNormal registry.theory S)
  (hsyms : C.inT S.add = true ∧ C.inT S.neg = true ∧ C.inT S.zero = true)

/-- **A normal constant of the theory closes**, by its construction. -/
theorem constCloses {u : Sig.FunSym} (hu : C.inT u = true) (har : Sig.funArity u = 0)
    (hD : C.SameConstructions D₀) {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry D D₀} (hnd : M.Inv acc)
    (hT : registry.theory.normTerm (.func u []) = .func u []) :
    ∃ blk t', M.Ext acc t blk t' ∧ Known t' (.func u []) := by
  obtain ⟨blk, t', he, hk⟩ := Mode.closes_of_normal (M := M) (args := []) hacc hnd (hD.inT u hu)
    (by simp [har]) (by simp) (hD.normalApp_of_normal hu hT)
  exact ⟨blk, t', he, by rwa [hT] at hk⟩

/-- **A normal comb of known terms closes**, at a binary symbol of the theory: one normal
construction per element, or that of the unit, a constant of the theory if the comb is empty. -/
theorem combClosesAt {g u : Sig.FunSym} (hg : C.inT g = true) (har : Sig.funArity g = 2)
    (hD : C.SameConstructions D₀) {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry D D₀} (hnd : M.Inv acc) :
    ∀ xs : List Sig.GTerm, (xs = [] → C.inT u = true ∧ Sig.funArity u = 0) →
      registry.theory.normTerm (encode g u xs) = encode g u xs → (∀ x ∈ xs, Known t x) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (encode g u xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => exact fun hu hT _ => C.constCloses (hu rfl).1 (hu rfl).2 hD hacc hnd hT
  | append_singleton ys a ih =>
      intro _ hT hk
      by_cases hys : ys = []
      · subst hys
        exact ⟨[], t, M.refl hnd t, by simpa [encode] using hk a (by simp)⟩
      rw [DHGroup.encode_append_one hys] at hT ⊢
      have hsub : ∀ v, v.IsSubterm (.func g [encode g u ys, a]) →
          registry.theory.normTerm v = v :=
        fun v hv => registry.theory.subtermNormal _ _ hT hv
      have hys' := hsub (encode g u ys) (.func (by simp) (.refl _))
      have ha := hsub a (.func (by simp) (.refl _))
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ :=
        ih (absurd · hys) hys' (fun x hx => hk x (List.mem_append_left _ hx))
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_normal (M := M)
        (args := [encode g u ys, a]) (he₁.steps hacc) he₁.criterion
        (hD.inT g hg) (by simp [har])
        (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h <;> rw [h]
          · exact ⟨hys', hk₁⟩
          · exact ⟨ha, (hk a (by simp)).mono he₁.le.2⟩)
        (hD.normalApp_of_normal hg hT)
      exact ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, by rwa [hT] at hk₂⟩

include hmod hsyms in
/-- **A sum closes Lankford-wise** when the atoms of its positive part are known and the comb of
its negative part closes: the negation of that comb, then the comb of it with the positive atoms,
each a normal construction. -/
theorem lankfordCloses (hD : C.SameConstructions D₀) {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry D D₀} (hnd : M.Inv acc)
    (L : List (Bool × Sig.GTerm)) (hT : registry.theory.normTerm (sval S L) = sval S L)
    (hP : ∀ v ∈ (nfPair (sbag S L)).1, Known t v)
    (hN : (nfPair (sbag S L)).2 ≠ [] →
      registry.theory.normTerm (encode S.add S.zero (nfPair (sbag S L)).2) =
        encode S.add S.zero (nfPair (sbag S L)).2 →
      ∃ blk t₁, M.Ext acc t blk t₁ ∧
        Known t₁ (encode S.add S.zero (nfPair (sbag S L)).2)) :
    SumClosesM M S acc t L := by
  obtain ⟨-, hneg, hzer⟩ := S.arity
  have hzero : ∀ {xs : List Sig.GTerm}, xs = [] → C.inT S.zero = true ∧ Sig.funArity S.zero = 0 :=
    fun _ => ⟨hsyms.2.2, hzer⟩
  have hsv : sval S L = encode S.add S.zero
      (gList S.add S.neg S.zero (nfPair (sbag S L)).1 (nfPair (sbag S L)).2) := rfl
  unfold SumClosesM
  rw [hsv] at hT ⊢
  revert hN
  revert hP
  revert hT
  generalize nfPair (sbag S L) = X
  obtain ⟨P, N⟩ := X
  intro hT hP hN
  dsimp only at hT hP hN ⊢
  cases N with
  | nil =>
      rw [DHGroup.gList_nil] at hT ⊢
      exact C.combClosesAt hsyms.1 S.arity.1 hD hacc hnd P hzero hT hP
  | cons q qs =>
      rw [DHGroup.gList_cons] at hT ⊢
      set x : Sig.GTerm := .func S.neg [encode S.add S.zero (q :: qs)]
      have hxm : x ∈ Tamalean.Engine.Sorted.sortedInsert x P :=
        (Tamalean.Metatheory.Sorted.perm_sortedInsert x P).mem_iff.mpr (by simp)
      have hxn : registry.theory.normTerm x = x :=
        registry.theory.subtermNormal _ _ hT (isSubterm_encode hxm)
      have hNn : registry.theory.normTerm (encode S.add S.zero (q :: qs)) =
          encode S.add S.zero (q :: qs) :=
        registry.theory.subtermNormal _ _ hxn (.func (by simp) (.refl _))
      -- the comb of the negative part
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := hN (by simp) hNn
      -- its negation
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_normal (M := M)
        (args := [encode S.add S.zero (q :: qs)]) (he₁.steps hacc) he₁.criterion
        (hD.inT _ hsyms.2.1) (by simp [hneg]) (by simpa using ⟨hNn, hk₁⟩)
        (hD.normalApp_of_normal hsyms.2.1 hxn)
      rw [hxn] at hk₂
      -- the comb of it with the positive atoms
      obtain ⟨blk₃, t₃, he₃, hk₃⟩ := C.combClosesAt hsyms.1 S.arity.1 hD
        (he₂.steps (he₁.steps hacc)) he₂.criterion _ hzero hT
        (fun v hv => by
          rcases List.mem_cons.mp
              ((Tamalean.Metatheory.Sorted.perm_sortedInsert x P).mem_iff.mp hv) with rfl | hv
          · exact hk₂
          · exact ((hP v hv).mono he₁.le.2).mono he₂.le.2)
      exact ⟨blk₁ ++ (blk₂ ++ blk₃), t₃, he₁.trans (he₂.trans he₃), hk₃⟩

include hmod hsyms in
/-- **The sum of known atoms closes**: Lankford-wise, the comb of the negative atoms built from
them (`combClosesAt`). -/
theorem atomsCloses (hD : C.SameConstructions D₀) {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry D D₀} (hnd : M.Inv acc)
    (L : List (Bool × Sig.GTerm))
    (hL : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2 ∧
      IsGAtom S.add S.neg S.zero e.2) :
    SumClosesM M S acc t L := by
  -- the atoms of the normal form are the list's
  have hknown : ∀ v, DHGroup.InBag v (nfPair (sbag S L)) → Known t v := by
    intro v hv
    obtain ⟨e, he, hv'⟩ := inBag_sbag (DHGroup.mem_nfPair hv)
    rw [DHGroup.gflat_atom (hL e he).2.2] at hv'
    rcases hv' with h | h
    · rw [List.mem_singleton.mp h]
      exact (hL e he).2.1
    · simp at h
  exact C.lankfordCloses hmod hsyms hD hacc hnd L (sval_normal hmod fun e he => (hL e he).1)
    (fun v hv => hknown v (.inl hv))
    (fun hne hNn => C.combClosesAt hsyms.1 S.arity.1 hD hacc hnd _ (absurd · hne) hNn fun v hv =>
      hknown v (.inr hv))

variable (hD : C.AdmitsAt (fun g => g = S.add ∨ g = S.neg) D₀)
  (hns : ∀ p ∈ D₀.notFollows, (p.2 = S.add → p.1 = S.add) ∧
    (p.2 = S.neg → p.1 = S.add ∨ p.1 = S.neg))

include hmod hsyms hD hns in
/-- **An element that is no atom, with the rest of the list**: with sign `+` and readable at `add`,
read last (`Mode.closes_of_readable`); otherwise replaced by its parts (`parts`), which, for sign
`+`, have sign `+` or a normal negation. -/
theorem pieceCloses {M : Mode registry D D₀} {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc) (honce : DerivedOnce acc)
    {L : List (Bool × Sig.GTerm)}
    (hL : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2)
    {s : Bool} {c : Sig.GTerm} (he : (s, c) ∈ L) (hat : ¬ IsGAtom S.add S.neg S.zero c)
    (hrd : s = false → ¬ ReadableAt (GroupSym S) acc c)
    (hlast : s = true → SumClosesM M S acc t (L.erase (s, c)))
    (hparts : ∀ P : List (Bool × Sig.GTerm), P.length ≤ 2 →
      (∀ p ∈ P, kidx acc p.2 < kidx acc c) →
      (s = true → ∀ p ∈ P, p.1 = true ∨
        registry.theory.normTerm (.func S.neg [p.2]) = .func S.neg [p.2]) →
      (∀ e ∈ (P.map fun p => (s == p.1, p.2)) ++ L.erase (s, c),
        registry.theory.normTerm e.2 = e.2 ∧ Known t e.2) →
      SumClosesM M S acc t ((P.map fun p => (s == p.1, p.2)) ++ L.erase (s, c))) :
    SumClosesM M S acc t L := by
  have har := S.arity.1
  have hrest : ∀ x ∈ L.erase (s, c), registry.theory.normTerm x.2 = x.2 ∧ Known t x.2 :=
    fun x hx => hL x (List.mem_of_mem_erase hx)
  have hrestn : ∀ x ∈ L.erase (s, c), registry.theory.normTerm x.2 = x.2 :=
    fun x hx => (hrest x hx).1
  have hsv : sval S L = sval S ((s, c) :: L.erase (s, c)) := sval_perm (List.perm_cons_erase he)
  obtain ⟨hcn, hck⟩ : registry.theory.normTerm c = c ∧ Known t c := hL _ he
  by_cases hR : s = true ∧ ReadableAt (· = S.add) acc c
  · obtain ⟨rfl, hR⟩ := hR
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := hlast rfl
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_readable (M := M) (c := c)
      (r := [sval S (L.erase (true, c))]) C.split (hD.inT _ hsyms.1) (he₁'.steps hacc)
      he₁'.criterion honce₁ (by simp [har])
      (by simpa using ⟨⟨hcn, hck.mono he₁'.le.2⟩, sval_normal hmod hrestn, hk₁.mono hle₁.2⟩)
      (hD.admits (.inl rfl) (onLayer_of_not_atom hsyms hat)) (hR.append _) fun p hp => (hns p hp).1
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    rw [hsv, ← normTerm_add_sval hmod hcn hrestn]
    exact hk₂
  rcases parts C hmod hsyms hD hacc hnd hck with h | h | ⟨P, hPl, hP, hPc, hPs⟩
  · exact absurd h hat
  · cases s
    · exact absurd h (hrd rfl)
    · exact absurd ⟨rfl, h.mono fun _ => .inl⟩ hR
  obtain ⟨blk, t', he', hk'⟩ := hparts P hPl (fun p hp => (hP p hp).2.2)
    (fun hs => hPs.resolve_right fun h => hR ⟨hs, h⟩)
    (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact ⟨(hP p hp).1, (hP p hp).2.1⟩
      · exact hrest x hx)
  refine ⟨blk, t', he', ?_⟩
  rw [hsv, sval_congr (L' := (P.map fun p => (s == p.1, p.2)) ++ L.erase (s, c))]
  · exact hk'
  intro x
  rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, sum_scoef_sign, hPc]
  cases s <;> simp [scoef]

include hmod hsyms hD hns in
/-- **The sum of a list of known normal forms closes**: by induction on the list's measure, over
runs that go on.  The measure is lexicographic: the weight of the elements with sign `-` whose
negation is no normal form (`NegD`), then twice the weight of all, one more with an element of
sign `-` that is no atom (`rmeasure`).

* An element that is no atom, with sign `+`, or `NegD` and not readable, is taken apart
  (`pieceCloses`).  With sign `+`, its parts are no `NegD`.
* A readable `NegD` element is replaced by its negation with sign `+` (`Mode.closes_of_readable`).
* What is left is a list of atoms and elements with sign `-` and a normal negation, so without
  negative atoms (`pure_of_negNormal`), built Lankford-wise (`lankfordCloses`), or of atoms only
  (`atomsCloses`).  Its positive atoms are elements, and the comb of its negative part is the
  sum of the list with every sign flipped and its positive atoms, which has no element of sign
  `-` that is no atom, so a smaller measure. -/
theorem sumCloses {M : Mode registry D D₀} :
    ∀ (a m : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} (L : List (Bool × Sig.GTerm)),
      weight (NegD registry S) Prod.snd acc L = a → rmeasure S acc L = m →
      GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
      (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2) →
      SumClosesM M S acc t L := by
  obtain ⟨-, hneg, -⟩ := S.arity
  have hidem := registry.theory.normTerm_idempotent
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro acc t L ha hm hacc hnd honce hL
  subst ha hm
  have ih : ∀ {acc' : GDetailedTrace Sig} {t' : GState Sig} (L' : List (Bool × Sig.GTerm)),
      (weight (NegD registry S) Prod.snd acc' L' < weight (NegD registry S) Prod.snd acc L ∨
        weight (NegD registry S) Prod.snd acc' L' = weight (NegD registry S) Prod.snd acc L ∧
          rmeasure S acc' L' < rmeasure S acc L) →
      GSteps registry initialState acc' t' → M.Inv acc' → DerivedOnce acc' →
      (∀ e ∈ L', registry.theory.normTerm e.2 = e.2 ∧ Known t' e.2) →
      SumClosesM M S acc' t' L' := by
    rintro acc' t' L' (h | ⟨h, h'⟩)
    · exact iha _ h _ L' rfl rfl
    · exact ihm _ h' L' h rfl
  have hLn : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 := fun e he => (hL e he).1
  have hrest : ∀ e ∈ L, ∀ x ∈ L.erase e, registry.theory.normTerm x.2 = x.2 ∧ Known t x.2 :=
    fun _ _ x hx => hL x (List.mem_of_mem_erase hx)
  have hrestK : ∀ e ∈ L, ∀ x ∈ L.erase e, knownIn acc x.2 = true :=
    fun _ _ x hx => (known_iff hacc).mp (hL x (List.mem_of_mem_erase hx)).2
  by_cases hB : ∀ e ∈ L, IsGAtom S.add S.neg S.zero e.2 ∨ e.1 = false ∧
      (ReadableAt (GroupSym S) acc e.2 ∨
        registry.theory.normTerm (.func S.neg [e.2]) = .func S.neg [e.2])
  · -- the base
    by_cases hA : ∃ e ∈ L, ¬ IsGAtom S.add S.neg S.zero e.2
    swap
    · push Not at hA
      exact C.atomsCloses hmod hsyms hD.toSameConstructions hacc hnd L
        fun e he => ⟨(hL e he).1, (hL e he).2, hA e he⟩
    have hNC : NegComposite S L := by
      obtain ⟨⟨s, c⟩, he, hat⟩ := hA
      rcases hB _ he with h | ⟨h, -⟩
      · exact absurd h hat
      · exact ⟨_, he, h, hat⟩
    have hRd : ∀ {c : Sig.GTerm}, NegD registry S (false, c) → (false, c) ∈ L →
        ReadableAt (GroupSym S) acc c := fun {c} hd he => by
      rcases hB _ he with h | ⟨-, h | h⟩
      · exact absurd h hd.2.1
      · exact h
      · exact absurd h hd.2.2
    -- `c` replaced by its negation, with sign `+`
    have hsvn : ∀ {c : Sig.GTerm}, (false, c) ∈ L → registry.theory.normTerm c = c →
        sval S L = sval S ((true, registry.theory.normTerm (.func S.neg [c])) ::
          L.erase (false, c)) := fun {c} he hcn => by
      rw [sval_perm (List.perm_cons_erase he)]
      refine sval_congr fun x => ?_
      simp only [List.map_cons, List.sum_cons]
      congr 1
      simp [scoef, coef_neg hmod hcn]
    by_cases hE : ∃ c, NegD registry S (false, c) ∧ (false, c) ∈ L
    · -- a `NegD` element `c`: its negation replaces it with sign `+`
      obtain ⟨c, hd, he⟩ := hE
      obtain ⟨hcn, hck⟩ : registry.theory.normTerm c = c ∧ Known t c := hL _ he
      obtain ⟨blk₀, t₀, he₀, hk₀⟩ := Mode.closes_of_readable (M := M) (r := []) C.split
        (hD.inT _ hsyms.2.1) hacc hnd honce (by simp [hneg]) (by simpa using ⟨hcn, hck⟩)
        (hD.admits (.inr rfl) (onLayer_of_not_atom hsyms hd.2.1)) (hRd hd he)
        fun p hp hpg => ((hns p hp).2 hpg).imp_right .inl
      obtain ⟨blk₀', t₀', he₀', hle₀, honce₀⟩ := M.filter hacc honce he₀
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ :=
        ih ((true, registry.theory.normTerm (.func S.neg [c])) :: L.erase (false, c))
          (.inl (by
            rw [weight_cons_of_not not_negD_true, weight_run_append (hrestK _ he),
              weight_erase_of he hd]
            exact Nat.lt_add_of_pos_left (Nat.pow_pos (by decide))))
          (he₀'.steps hacc) he₀'.criterion honce₀
          (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hidem _, hk₀.mono hle₀.2⟩
            · exact ⟨(hrest _ he x hx).1, (hrest _ he x hx).2.mono he₀'.le.2⟩)
      exact ⟨blk₀' ++ blk₁, t₁, he₀'.trans he₁, by rw [hsvn he hcn]; exact hk₁⟩
    -- Lankford-wise: the elements that are no atom have sign `-` and a normal negation, so no
    -- negative atom
    have hpos : ∀ c, (false, c) ∈ L → ¬ IsGAtom S.add S.neg S.zero c →
        (gflat S.add S.neg S.zero c).2 = [] := fun c he hat =>
      pure_of_negNormal hmod (hL _ he).1
        (Classical.byContradiction fun hn => hE ⟨c, ⟨rfl, hat, hn⟩, he⟩)
    have hT := sval_normal hmod hLn
    -- every positive atom of the normal form is an element with sign `+`
    have hPmem : ∀ v ∈ (nfPair (sbag S L)).1, (true, v) ∈ L := by
      intro v hv
      have hc : 0 < gcoef v (sbag S L) := by
        have h1 := ((DHGroup.reduced_nfPair (sbag S L)).count_eq v).1
        rw [DHGroup.gcoef_nfPair] at h1
        have h2 : 0 < List.count v (nfPair (sbag S L)).1 := List.count_pos_iff.mpr hv
        omega
      rw [gcoef_sbag] at hc
      obtain ⟨⟨b, u⟩, heu, hpos'⟩ := exists_pos_of_sum_pos hc
      cases b with
      | false =>
          exfalso
          have h2 : (gflat S.add S.neg S.zero u).2 = [] := by
            by_cases hu : IsGAtom S.add S.neg S.zero u
            · rw [DHGroup.gflat_atom hu]
            · exact hpos u heu hu
          have := scoef_false_nonpos (S := S) h2 v
          omega
      | true =>
          have hu : IsGAtom S.add S.neg S.zero u := by
            rcases hB _ heu with h | ⟨h, -⟩
            · exact h
            · exact absurd h (by simp)
          have h3 : scoef S v (true, u) = (List.count v [u] : Int) := by
            show coef S.add S.neg S.zero v u = _
            rw [coef, DHGroup.gflat_atom hu]
            simp [DHGroup.gcoef]
          rw [h3] at hpos'
          have : v ∈ [u] := List.count_pos_iff.mp (by omega)
          rw [List.mem_singleton.mp this]
          exact heu
    have hPat : ∀ v ∈ (nfPair (sbag S L)).1, IsGAtom S.add S.neg S.zero v := fun v hv =>
      sbag_atoms L v (DHGroup.mem_nfPair (.inl hv))
    -- the comb of the negative part: the flipped list with the positive atoms
    have hvalN : sval S (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v)) =
        encode S.add S.zero (nfPair (sbag S L)).2 := by
      have hred := DHGroup.reduced_nfPair (sbag S L)
      have h1 : sval S (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v)) =
          gNF S.add S.neg S.zero ((nfPair (sbag S L)).2, []) := by
        refine DHGroup.gNF_congr fun x => ?_
        rw [gcoef_sbag, List.map_append, List.sum_append, sum_scoef_sflip,
          sum_scoef_atoms x hPat, ← gcoef_sbag]
        have hc := hred.count_eq x
        rw [DHGroup.gcoef_nfPair] at hc
        show _ = (List.count x (nfPair (sbag S L)).2 : Int) - (List.count x [] : Int)
        rw [List.count_nil]
        omega
      rw [h1, DHGroup.gNF_of_reduced (DHGroup.reduced_of_sorted_nil hred.sorted₂)]
      rfl
    have hLNn : ¬ NegComposite S (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v)) := by
      rintro ⟨⟨b, u⟩, he, hb, hu⟩
      dsimp only at hb hu
      rcases List.mem_append.mp he with he | he
      · unfold sflip at he
        obtain ⟨⟨b', u'⟩, he', heq⟩ := List.mem_map.mp he
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hb', rfl⟩ := heq
        rcases hB _ he' with h | ⟨h, -⟩
        · exact hu h
        · dsimp only at h
          subst h
          rw [← hb'] at hb
          exact absurd hb (by decide)
      · obtain ⟨v, -, heq⟩ := List.mem_map.mp he
        simp only [Prod.mk.injEq] at heq
        rw [← heq.1] at hb
        cases hb
    obtain ⟨blkN, tN, heN, hkN⟩ :=
      ih (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v))
        (by
          refine .inr ⟨?_, ?_⟩
          · rw [weight_eq_zero fun e he hd => hLNn ⟨e, he, hd.1, hd.2.1⟩,
              weight_eq_zero fun ⟨b, c⟩ he hd => hE ⟨c, hd.1 ▸ ⟨hd, he⟩⟩]
          · have h0 : weight (fun e => ¬ IsGAtom S.add S.neg S.zero e.2) Prod.snd acc
                ((nfPair (sbag S L)).1.map fun v => (true, v)) = 0 := by
              rw [weight_map]
              exact weight_eq_zero fun v hv h => h (hPat v hv)
            unfold rmeasure
            rw [ite_eq_right hLNn, ite_eq_left hNC, weight_append, h0, sflip, weight_map]
            exact Nat.lt_succ_self _)
        hacc hnd honce
        (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · unfold sflip at hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact hL y hy
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
            exact hL _ (hPmem v hv))
    rw [hvalN] at hkN
    exact C.lankfordCloses hmod hsyms hD.toSameConstructions hacc hnd L hT
      (fun v hv => (hL _ (hPmem v hv)).2)
      (fun _ _ => ⟨blkN, tN, heN, hkN⟩)
  -- an element that is no atom, with sign `+` or `NegD` and not readable
  obtain ⟨⟨s, c⟩, he, hat, hrd⟩ : ∃ e ∈ L, ¬ IsGAtom S.add S.neg S.zero e.2 ∧ (e.1 = false →
      ¬ ReadableAt (GroupSym S) acc e.2 ∧
        registry.theory.normTerm (.func S.neg [e.2]) ≠ .func S.neg [e.2]) := by
    by_contra hno
    refine hB fun e he => ?_
    by_cases ha : IsGAtom S.add S.neg S.zero e.2
    · exact .inl ha
    by_cases hs : e.1 = false
    · refine .inr ⟨hs, ?_⟩
      by_contra hrn
      push Not at hrn
      exact hno ⟨e, he, ha, fun _ => hrn⟩
    · exact absurd ⟨e, he, ha, fun h => absurd h hs⟩ hno
  dsimp only at hat hrd
  have h3 : 0 < 3 ^ kidx acc c := Nat.pow_pos (by decide)
  have hw : weight (fun e => ¬ IsGAtom S.add S.neg S.zero e.2) Prod.snd acc L = 3 ^ kidx acc c +
      weight (fun e => ¬ IsGAtom S.add S.neg S.zero e.2) Prod.snd acc (L.erase (s, c)) :=
    weight_erase_of he hat
  refine C.pieceCloses hmod hsyms hD hns hacc hnd honce hL he hat (fun hs => (hrd hs).1)
    (fun hs => ?_) fun P hPl hP hPs hPL => ?_
  · -- read last, with sign `+`
    subst hs
    refine ih _ (.inr ⟨(weight_erase_of_not he not_negD_true).symm, ?_⟩) hacc hnd honce
      (hrest _ he)
    unfold rmeasure
    rw [hw]
    split_ifs <;> omega
  have hwP : ∀ R : Bool × Sig.GTerm → Prop,
      weight R Prod.snd acc (P.map fun p => (s == p.1, p.2)) < 3 ^ kidx acc c := fun R => by
    rw [weight_map]
    exact weight_parts hPl hP
  cases s
  · -- `c` is `NegD`
    refine ih _ (.inl ?_) hacc hnd honce hPL
    rw [weight_append, weight_erase_of (L := L) he ⟨rfl, hat, (hrd rfl).2⟩]
    exact Nat.add_lt_add_right (hwP _) _
  · -- the parts are no `NegD`
    have hPd : ∀ e ∈ P.map fun p => (true == p.1, p.2), ¬ NegD registry S e := by
      intro e he'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
      rintro ⟨h1, -, h2⟩
      rcases hPs rfl p hp with h | h
      · simp [h] at h1
      · exact h2 h
    refine ih _ (.inr ⟨?_, ?_⟩) hacc hnd honce hPL
    · rw [weight_append, weight_eq_zero hPd, weight_erase_of_not he not_negD_true, Nat.zero_add]
    · have := hwP fun e => ¬ IsGAtom S.add S.neg S.zero e.2
      unfold rmeasure
      rw [weight_append, hw]
      split_ifs <;> omega

include hmod hsyms hD hns in
/-- **The closure at `add`**: the sum of the two arguments with sign `+`. -/
theorem addCloses {M : Mode registry D D₀} : M.ClosesAt S.add := by
  intro acc t args hacc hnd honce hlen hargs
  obtain ⟨har, -, -⟩ := S.arity
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
  have hp := hargs p (by simp)
  have hq := hargs q (by simp)
  obtain ⟨blk, t', he, hk⟩ := C.sumCloses hmod hsyms hD hns _ _ [(true, p), (true, q)] rfl rfl
    hacc hnd honce
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [hp, hq])
  exact ⟨blk, t', he, by rwa [normTerm_add_eq_sval hmod hp.1 hq.1]⟩

include hmod hsyms hD hns in
/-- **The closure at `neg`**: the sum of the argument's one-element list with sign `-`. -/
theorem negClosesAt {M : Mode registry D D₀} : M.ClosesAt S.neg := by
  intro acc t args hacc hnd honce hlen hargs
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans S.arity.2.1)
  have ha := hargs a (by simp)
  obtain ⟨blk, t', he, hk⟩ := C.sumCloses hmod hsyms hD hns _ _ [(false, a)] rfl rfl hacc hnd
    honce (by simpa using ha)
  exact ⟨blk, t', he, by rwa [normTerm_neg_eq_sval hmod ha.1]⟩

end Local

end Tamalean.Metatheory.Theories.NormalForm
