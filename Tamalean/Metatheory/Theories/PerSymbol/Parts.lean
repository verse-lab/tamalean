module

public import Tamalean.Metatheory.Theories.PerSymbol.Extracting
public import Tamalean.Metatheory.Theories.PerSymbol.Cancel
public import Tamalean.Metatheory.Theories.PerSymbol.GroupEntry

/-!
# The theories of a table

A union of tables is a table, and each of its theories is a part of it: its entries at some
symbols `sel`.  A part whose entries are primitives of the part (`Recognized`), naming only its own
symbols, is decided per entry by the kernel (`partOkB`).  Such a part is a table with its laws
(`partLaws`), whose normalizer is the whole table's at its symbols (`top_restrict`).  So a carrier
that normalizes the table's symbols by the table normalizes the part's by the part
(`TableCarrier.part`), and the part's own checks give it its laws there: the layer-atom law,
normal forms off its layer only as an argument where it cancels at most to an argument, and the
extracting laws where its rule at one symbol extracts.  Nothing is proved per pair of parts.

A theory whose normalizer is a table's (`PerSymbolTheory`) has these laws in the carrier of a
model over it, with xor's facts at a cancelling entry and the group's at a group entry.  The
frontend reads its table at the model, groups the table's symbols by the entries that name each
other (`entryNames`), and decides each group's checks.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## A part of a table -/

/-- **The part of a table at the symbols `sel`.** -/
def restrict (P : PerSymbol TSig) (sel : TSig.FunSym → Bool) : PerSymbol TSig where
  entries := P.entries.filter fun e => sel e.1
  nodup := P.nodup.sublist (List.filter_sublist.map _)

variable {P : PerSymbol TSig} {sel : TSig.FunSym → Bool}

theorem mem_restrict {e : TSig.FunSym × SymbolNorm TSig} :
    e ∈ (restrict P sel).entries ↔ e ∈ P.entries ∧ sel e.1 = true := by
  simp [restrict]

theorem lookup_restrict {f : TSig.FunSym} (hf : sel f = true) :
    (restrict P sel).lookup f = P.lookup f := by
  cases hl : P.lookup f with
  | some k => exact lookup_of_mem (mem_restrict.mpr ⟨mem_of_lookup hl, hf⟩)
  | none =>
      cases hl' : (restrict P sel).lookup f with
      | none => rfl
      | some k =>
          cases (lookup_of_mem (mem_restrict.mp (mem_of_lookup hl')).1).symm.trans hl

theorem restrict_isOpaque {f : TSig.FunSym} (hf : (restrict P sel).isOpaque f = false) :
    sel f = true ∧ P.isOpaque f = false := by
  obtain ⟨k, hk⟩ := lookup_of_layer (P := restrict P sel) (by simpa [layer] using hf)
  obtain ⟨hm, hs⟩ := mem_restrict.mp (mem_of_lookup hk)
  exact ⟨hs, isOpaque_of_mem hm⟩

theorem layer_restrict {g : TSig.FunSym} (h : layer (restrict P sel) g = true) :
    layer P g = true := by
  simpa [layer] using (restrict_isOpaque (by simpa [layer] using h)).2

/-! ## Primitives, decided -/

/-- `KeptPat`, decided: variables under kept symbols. -/
abbrev keptPatB (P : PerSymbol TSig) : GTermPattern TSig → Bool :=
  patInTheory fun g => !keptAt P g

theorem keptPat_of_check : ∀ p : GTermPattern TSig, keptPatB P p = true → KeptPat P p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; trivial
  | fresh _ => intro h; simp [patInTheory] at h
  | const _ => intro h; simp [patInTheory] at h
  | func g ps ih =>
      intro h
      simp only [keptPatB, patInTheory, Bool.not_not, Bool.and_eq_true] at h
      exact ⟨mem_of_lookup (lookup_of_keptAt h.1), keptPats_iff.mpr fun q hq =>
        ih q hq (patInTheoryList_iff.mp h.2 q hq)⟩

/-- `SimpleRule`, decided. -/
def simpleRuleB (P : PerSymbol TSig) (f : TSig.FunSym)
    (e : GTermPattern TSig × GTermPattern TSig) : Bool :=
  (match e.1 with
    | .func g ps => decide (g = f) && patInTheoryList (fun g => !keptAt P g) ps
    | _ => false) && keptPatB P e.2 && e.2.metas.all fun x => decide (x ∈ e.1.metas)

theorem simpleRule_of_check {f : TSig.FunSym} {e : GTermPattern TSig × GTermPattern TSig}
    (h : simpleRuleB P f e = true) : SimpleRule P f e := by
  obtain ⟨l, r⟩ := e
  simp only [simpleRuleB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hr⟩, hm⟩ := h
  refine ⟨?_, keptPat_of_check r hr, hm⟩
  match l, hl with
  | .func g ps, hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨rfl, hps⟩ := hl
      exact ⟨ps, rfl, keptPats_iff.mpr fun q hq =>
        keptPat_of_check q (patInTheoryList_iff.mp hps q hq)⟩

/-- `RootRule`, decided. -/
def rootRuleB (P : PerSymbol TSig) (f : TSig.FunSym)
    (e : GTermPattern TSig × GTermPattern TSig) : Bool :=
  (match e.1 with
    | .func g ps => decide (g = f) && patInTheoryList P.isOpaque ps
    | _ => false) && keptPatB P e.2 && e.2.metas.all fun x => decide (x ∈ e.1.metas)

theorem rootRule_of_check {f : TSig.FunSym} {e : GTermPattern TSig × GTermPattern TSig}
    (h : rootRuleB P f e = true) : RootRule P f e := by
  obtain ⟨l, r⟩ := e
  simp only [rootRuleB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hr⟩, hm⟩ := h
  refine ⟨?_, keptPat_of_check r hr, hm⟩
  match l, hl with
  | .func g ps, hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨rfl, hps⟩ := hl
      exact ⟨ps, rfl, patInTheoryList_iff.mp hps⟩

/-- `UnitInstance` at the entry `k` of a group, decided. -/
def unitInstanceAtB (P : PerSymbol TSig) (f : TSig.FunSym)
    (e c : GTermPattern TSig × GTermPattern TSig) : SymbolNorm TSig → Bool
  | .group _ u (some (.linear g n i h none)) =>
      match P.lookup h, e.1 with
      | some (.group _ eu none), .func f' (.func g' qs :: rest) =>
          match qs[i]? with
          | some (.metaVar v) =>
              decide (f' = f) && decide (g' = g) && decide (qs.length = n) &&
                (qs.eraseIdx i).all (keptPatB P) && rest.all (keptPatB P) &&
                rest.all (fun q => decide (v ∉ q.metas)) &&
                decide (c = (.func f (.func u [] :: rest), replaceVar v (.func eu []) e.2))
          | _ => false
      | _, _ => false
  | _ => false

/-- `UnitInstance`, decided: the table's groups are searched for the merge it is at. -/
def unitInstanceB (P : PerSymbol TSig) (f : TSig.FunSym)
    (e c : GTermPattern TSig × GTermPattern TSig) : Bool :=
  P.entries.any fun ent => unitInstanceAtB P f e c ent.2

theorem unitInstance_of_check {f : TSig.FunSym} {e c : GTermPattern TSig × GTermPattern TSig}
    (h : unitInstanceB P f e c = true) : UnitInstance P f e c := by
  obtain ⟨⟨op, k⟩, hmem, hk⟩ := List.any_eq_true.mp h
  match k, hk with
  | .group iv u (some (.linear g n i hh none)), hk =>
      simp only [unitInstanceAtB] at hk
      split at hk
      · next ih eu f' g' qs rest hl he =>
          split at hk
          · next v hq =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
              obtain ⟨⟨⟨⟨⟨⟨hf, hg⟩, hn⟩, hks⟩, hkr⟩, hv⟩, hc⟩ := hk
              exact ⟨op, iv, u, g, n, i, hh, ih, eu, qs, rest, v, hmem, mem_of_lookup hl,
                by rw [he, hf, hg], hn, hq,
                keptPats_iff.mpr fun q hq => keptPat_of_check q (hks q hq),
                keptPats_iff.mpr fun q hq => keptPat_of_check q (hkr q hq), hv, hc⟩
          · cases hk
      · cases hk

/-- `ExpsEntry`, decided. -/
def expsEntryB (P : PerSymbol TSig) : Exponents TSig → Bool
  | .group m i o =>
      match P.lookup m with
      | some (.group i' o' none) => decide (i' = i) && decide (o' = o)
      | _ => false
  | .ring a ng z m o =>
      match P.lookup m with
      | some (.ring a' ng' z' o') => decide (a' = a) && decide (ng' = ng) && decide (z' = z) &&
          decide (o' = o)
      | _ => false

theorem expsEntry_of_check {X : Exponents TSig} (h : expsEntryB P X = true) : ExpsEntry P X := by
  match X, h with
  | .group m i o, h =>
      simp only [expsEntryB] at h
      split at h
      · next i' o' hl =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact mem_of_lookup hl
      · cases h
  | .ring a ng z m o, h =>
      simp only [expsEntryB] at h
      split at h
      · next a' ng' z' o' hl =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
          exact mem_of_lookup hl
      · cases h

/-- Whether `i` is the inverse of the group at `f` with the unit `u`. -/
def inverseAtB (P : PerSymbol TSig) (i f u : TSig.FunSym) : Bool :=
  match P.lookup i with
  | some (.inverse m u') => decide (m = f) && decide (u' = u)
  | _ => false

theorem inverse_of_check {i f u : TSig.FunSym} (h : inverseAtB P i f u = true) :
    (i, .inverse f u) ∈ P.entries := by
  unfold inverseAtB at h
  split at h
  · next m u' hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact mem_of_lookup hl
  · cases h

/-- `Recognized`, decided: what a primitive needs of the table, as lookups. -/
def recognizedB (P : PerSymbol TSig) (f : TSig.FunSym) : SymbolNorm TSig → Bool
  | .kept => true
  | .ac u none => keptAt P u
  | .ac u (some (.linear g n i h one)) =>
      keptAt P u &&
        ((keptAt P g && decide (i < n) && one.isNone &&
          match P.lookup h with
          | some (.ac _ none) | some (.group _ _ none) => true
          | _ => false) ||
        match P.lookup g, one with
        | some (.root (.action (.ring h' _ _ _ o) u' (some f'))), some o' =>
            decide (h' = h) && decide (u' = u) && decide (f' = f) && decide (n = 2) &&
              decide (i = 1) && decide (o' = o)
        | _, _ => false)
  | .ac u (some .cancel) => keptAt P u || decide (u = f)
  | .ac _ (some (.rule _)) | .ac _ (some (.fn _)) => false
  | .acOnly => true
  | .group i u none => inverseAtB P i f u && keptAt P u
  | .group iv u (some (.linear g n i h one)) =>
      inverseAtB P iv f u && keptAt P u && decide (i < n) && one.isNone &&
        match P.lookup h, P.lookup g with
        | some (.group _ e none), some (.root (.rules [r])) => decide (r = unitRule g n i e u)
        | _, _ => false
  | .group _ _ (some _) => false
  | .inverse m u =>
      match P.lookup m with
      | some (.group i u' _) => decide (i = f) && decide (u' = u)
      | _ => false
  | .ring a n z o =>
      (match P.lookup a with
        | some (.group n' z' none) => decide (n' = n) && decide (z' = z)
        | _ => false) && keptAt P o && decide [a, n, z, f, o].Nodup &&
        decide ([a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0])
  | .root (.rules rs) =>
      rs.all (fun e => simpleRuleB P f e || rootRuleB P f e && rs.any (unitInstanceB P f e)) &&
        decide (rs.Pairwise fun a b => clash a.1 b.1 = true)
  | .root (.fn _) => false
  | .root (.action X n over) =>
      keptAt P n && expsEntryB P X &&
        match over with
        | none => true
        | some g =>
            match P.lookup g, X with
            | some (.ac n' none), _ => decide (n' = n)
            | some (.ac n' (some (.linear f' 2 1 a (some o)))), .ring a' _ _ _ o' =>
                decide (n' = n) && decide (f' = f) && decide (a' = a) && decide (o' = o)
            | _, _ => false

theorem recognized_of_check {f : TSig.FunSym} {k : SymbolNorm TSig}
    (h : recognizedB P f k = true) : Recognized P f k := by
  have kept : ∀ {u}, keptAt P u = true → (u, .kept) ∈ P.entries := fun hu =>
    mem_of_lookup (lookup_of_keptAt hu)
  match k, h with
  | .kept, _ => trivial
  | .ac u none, h => exact kept h
  | .ac u (some (.linear g n i hh one)), h =>
      simp only [recognizedB, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hu, h⟩ := h
      refine ⟨kept hu, ?_⟩
      rcases h with h | h
      · simp only [decide_eq_true_eq, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨⟨hg, hi⟩, rfl⟩, hm⟩ := h
        refine .inl ⟨kept hg, hi, rfl, ?_⟩
        split at hm
        · next e hl => exact ⟨e, .inl (mem_of_lookup hl)⟩
        · next i' e hl => exact ⟨e, .inr ⟨i', mem_of_lookup hl⟩⟩
        · cases hm
      · split at h
        · next hl =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
            subst h1 h2 h3 h4 h5 h6
            exact .inr ⟨_, _, _, _, mem_of_lookup hl, rfl, rfl, rfl⟩
        · cases h
  | .ac u (some .cancel), h =>
      simp only [recognizedB, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.imp kept id
  | .acOnly, _ => trivial
  | .group i u none, h =>
      simp only [recognizedB, Bool.and_eq_true] at h
      exact ⟨inverse_of_check h.1, kept h.2⟩
  | .group iv u (some (.linear g n i hh one)), h =>
      simp only [recognizedB, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨hiv, hu⟩, hi⟩, rfl⟩, hm⟩ := h
      refine ⟨inverse_of_check hiv, kept hu, hi, rfl, ?_⟩
      split at hm
      · next ih e r hl hg =>
          simp only [decide_eq_true_eq] at hm
          subst hm
          exact ⟨ih, e, mem_of_lookup hl, mem_of_lookup hg⟩
      · cases hm
  | .inverse m u, h =>
      simp only [recognizedB] at h
      split at h
      · next i u' mg hl =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨mg, mem_of_lookup hl⟩
      · cases h
  | .ring a n z o, h =>
      simp only [recognizedB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨ha, ho⟩, hnd⟩, har⟩ := h
      refine ⟨?_, kept ho, hnd, har⟩
      split at ha
      · next n' z' hl =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          obtain ⟨rfl, rfl⟩ := ha
          exact mem_of_lookup hl
      · cases ha
  | .root (.rules rs), h =>
      simp only [recognizedB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
        List.any_eq_true, decide_eq_true_eq] at h
      refine ⟨fun e he => ?_, h.2⟩
      rcases h.1 e he with hs | ⟨hr, c, hc, hu⟩
      · have hs := simpleRule_of_check hs
        obtain ⟨⟨ps, hps, hk⟩, hr, hm⟩ := id hs
        exact ⟨⟨⟨ps, hps, fun q hq => patInTheory_of_kept q (keptPats_iff.mp hk q hq)⟩, hr, hm⟩,
          .inl hs⟩
      · exact ⟨rootRule_of_check hr, .inr ⟨c, hc, unitInstance_of_check hu⟩⟩
  | .root (.action X n over), h =>
      simp only [recognizedB, Bool.and_eq_true] at h
      obtain ⟨⟨hn, hX⟩, ho⟩ := h
      refine ⟨kept hn, expsEntry_of_check hX, ?_⟩
      cases over with
      | none => trivial
      | some g =>
          simp only at ho ⊢
          split at ho
          · next n' hl =>
              simp only [decide_eq_true_eq] at ho
              subst ho
              exact .inl (mem_of_lookup hl)
          · next n' f' a o a' ng z m o' hl =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
              obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ho
              subst h1 h2 h3 h4
              exact .inr ⟨_, _, _, _, _, rfl, mem_of_lookup hl⟩
          · cases ho

/-- The equations a table stands for are among those its normal forms agree on. -/
theorem equations_sub_tableAgreeing {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ P.equations) : e ∈ tableAgreeing P := by
  obtain ⟨⟨f, k⟩, hk, he⟩ := List.mem_flatMap.mp he
  refine mem_tableAgreeing.mpr ⟨f, k, hk, ?_⟩
  match k, he with
  | .group i u none, he =>
      exact groupEquations_sub_lankford (by simpa [SymbolNorm.equations] using he)
  | .kept, he | .ac _ _, he | .acOnly, he | .group _ _ (some _), he | .inverse _ _, he
  | .ring _ _ _ _, he | .root _, he => exact he

/-- **The kernel's check of a part**: each of its entries is a primitive of the part. -/
def partOkB (P : PerSymbol TSig) (sel : TSig.FunSym → Bool) : Bool :=
  (restrict P sel).entries.all fun e => recognizedB (restrict P sel) e.1 e.2

variable (hp : partOkB P sel = true)
include hp

theorem recognized_of_partOk :
    ∀ e ∈ (restrict P sel).entries, Recognized (restrict P sel) e.1 e.2 :=
  fun e he => recognized_of_check (List.all_eq_true.mp hp e he)

/-- **A part's laws**, for AC at its AC symbols and the equations its entries stand for. -/
theorem partLaws :
    Laws (restrict P sel) ((restrict P sel).acSpec.equations ++ (restrict P sel).equations)
      (restrict P sel).equations :=
  Laws.ofShapes [] (fun _ => Iff.rfl) (fun _ he => equations_sub_tableAgreeing he)
    (fun e he _ hr => .inl (List.mem_flatMap.mpr ⟨e, he, hr⟩)) holds_nil
    (recognized_of_partOk hp)

/-- **A part normalizes its symbols as the table does.** -/
theorem top_restrict {f : TSig.FunSym} (hf : sel f = true) : (restrict P sel).top f = P.top f := by
  funext args
  cases hl : P.lookup f with
  | none =>
      rw [top_of_isOpaque (isOpaque_iff.mpr ((lookup_restrict hf).trans hl)),
        top_of_isOpaque (isOpaque_iff.mpr hl)]
  | some k =>
      have hq := (lookup_restrict hf).trans hl
      rw [top_of_lookup hq, top_of_lookup hl,
        apply_base_congr (recognized_of_partOk hp) (mem_of_lookup hq) fun g k' hg => ?_]
      have hgq := lookup_of_mem hg
      have hgp := lookup_of_mem (mem_restrict.mp hg).1
      refine ⟨?_, hgq, hgp⟩
      funext bs
      rw [baseTop_of_lookup hgq, baseTop_of_lookup hgp]

omit hp in
/-- A normalizing constructor that fixes whatever another fixes has its canonical terms. -/
theorem canon_mono {nm nm' : NormConstructor TSig}
    (h : ∀ f args, nm f args = .func f args → nm' f args = .func f args) :
    ∀ {t : GTerm TSig}, Canon nm t → Canon nm' t
  | .fresh _, _ => trivial
  | .const _, _ => trivial
  | .func f args, ht => by
      obtain ⟨hargs, hfix⟩ := canon_func.mp ht
      exact canon_func.mpr ⟨fun a _ => canon_mono h (hargs a ‹_›), h f args hfix⟩

/-- A term canonical for the table is canonical for the part. -/
theorem canon_restrict {t : GTerm TSig} (ht : Canon P.top t) : Canon (restrict P sel).top t :=
  canon_mono (fun f args hfix => by
    cases hs : sel f with
    | true => rw [top_restrict hp hs]; exact hfix
    | false =>
        refine top_of_isOpaque (isOpaque_iff.mpr ?_) args
        cases hl : (restrict P sel).lookup f with
        | none => rfl
        | some k => cases hs.symm.trans (mem_restrict.mp (mem_of_lookup hl)).2) ht

omit hp

/-! ## A part in a carrier -/

section Carrier

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : PerSymbol Sig.toGTermSignature} {sel : Sig.FunSym → Bool} {T : GTheory Sig}

/-- **A carrier that normalizes a table's symbols by it normalizes a part's by the part.** -/
theorem TableCarrier.part (hT : TableCarrier T P) (hp : partOkB P sel = true) :
    TableCarrier T (restrict P sel) where
  normTerm_layer hf _ hargs := by
    obtain ⟨hs, hf⟩ := restrict_isOpaque hf
    rw [hT.normTerm_layer hf hargs, top_restrict hp hs]
  canon ha := canon_restrict hp (hT.canon ha)

/-- **A part's layer-atom law**, for the carrier. -/
theorem TableCarrier.partLayer (hT : TableCarrier T P) (sel : Sig.FunSym → Bool)
    (hp : partOkB P sel = true) :
    T.LayerAtomsLaw (layer (restrict P sel)) :=
  (hT.part hp).layerAtomsLaw (partLaws hp)

/-- **A part that cancels at most to an argument leaves its layer only as an argument**, in the
carrier. -/
theorem TableCarrier.partOffLayer (hT : TableCarrier T P) (sel : Sig.FunSym → Bool)
    (hp : partOkB P sel = true)
    (hn : nonCancellingB (restrict P sel) = true) : T.OffLayerArgument (layer (restrict P sel)) :=
  (hT.part hp).offLayerArgument (partLaws hp) (nonCancelling_of_check (partLaws hp) hn)

/-- A symbol of the table outside the part whose normal forms keep its head. -/
def keepsHeadOutside (P : PerSymbol Sig.toGTermSignature) (sel : Sig.FunSym → Bool)
    (g : Sig.FunSym) : Bool :=
  !sel g && !P.isOpaque g && P.shapeSafe g

/-- **The part's rule at `d` never fires on a term at a symbol of the table outside the part that
keeps its head**: it reads an application of the part's kept symbol. -/
theorem TableCarrier.partFires (hT : TableCarrier T P) (hp : partOkB P sel = true)
    {d : Sig.FunSym} (hx : extractingB (restrict P sel) d = true) {g : Sig.FunSym}
    (hg : keepsHeadOutside P sel g = true) (args keys : List Sig.GTerm)
    (hkn : ∀ k ∈ keys, T.normTerm k = k) :
    extractingFires T d (T.normTerm (.func g args) :: keys) = false := by
  simp only [keepsHeadOutside, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hg
  obtain ⟨⟨hs, ho⟩, hsafe⟩ := hg
  cases hr : extractRule (restrict P sel) d with
  | none => exact absurd hx (by unfold extractingB; rw [hr]; simp)
  | some r =>
      obtain ⟨C, ps, qs, x⟩ := r
      have X := extractor_of_check hr hx
      cases hf : extractingFires T d (T.normTerm (.func g args) :: keys) with
      | false => rfl
      | true =>
          obtain ⟨σ, hcσ, -, -⟩ := fires_spec (hT.part hp) X (T.normTerm_idempotent _) hkn hf
          have hn : ∀ a ∈ args.map T.normTerm, T.normTerm a = a := fun a ha => by
            obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
            exact T.normTerm_idempotent a'
          rw [T.normFunc_congr g args (args.map T.normTerm)
            (by simp [Function.comp_def, T.normTerm_idempotent]), hT.normTerm_layer ho hn] at hcσ
          have hshape := topShape_of_shapeSafe hsafe (args.map T.normTerm)
          rw [← hcσ] at hshape
          obtain rfl : C = g := (Prod.mk.inj (Option.some.inj hshape)).1
          exact absurd (mem_restrict.mp (mem_of_lookup X.kept)).2 (by simp [hs])

/-- **The extracting laws of a part whose rule at `d` extracts**, for the carrier: the part's,
with the rule stuck at the table's symbols outside the part that keep their head too. -/
def TableCarrier.partExtracting (hT : TableCarrier T P) (sel : Sig.FunSym → Bool)
    (hp : partOkB P sel = true) (d : Sig.FunSym) (hx : extractingB (restrict P sel) d = true) :
    Extracting.Laws T (layer (restrict P sel)) d :=
  let L := (hT.part hp).extractingLaws (partLaws hp) hx
  { L with
    stuck := fun g => L.stuck g || keepsHeadOutside P sel g
    stuck_spec := fun g hg args keys hkn => by
      rcases Bool.or_eq_true_iff.mp hg with hg | hg
      · exact L.stuck_spec g hg args keys hkn
      · exact hT.partFires hp hx hg args keys hkn }

/-- A law for symbols the kernel finds equal to another law's. -/
theorem layerAtomsLaw_of_check {inT inT' : Sig.FunSym → Bool} (hl : T.LayerAtomsLaw inT)
    (h : Sig.funSymbols.all (fun f => inT f == inT' f) = true) : T.LayerAtomsLaw inT' := by
  have he : inT = inT' := funext fun f => by
    simpa using List.all_eq_true.mp h f (Sig.funSymbols_complete f)
  exact he ▸ hl

omit [Destructors Sig.toGTermSignature] in
/-- Symbols the kernel finds disjoint. -/
theorem disjoint_of_check {in₁ in₂ : Sig.FunSym → Bool}
    (h : Sig.funSymbols.all (fun f => !(in₁ f && in₂ f)) = true) :
    ∀ g, in₁ g = true → in₂ g = false := fun g h₁ => by
  simpa [h₁] using List.all_eq_true.mp h g (Sig.funSymbols_complete g)

end Carrier

/-! ## Grouping a table's symbols -/

mutual
/-- The symbols of a pattern. -/
def patSymbols : GTermPattern TSig → List TSig.FunSym
  | .func f ps => f :: patSymbolsList ps
  | _ => []

/-- `patSymbols`, argument by argument. -/
def patSymbolsList : List (GTermPattern TSig) → List TSig.FunSym
  | [] => []
  | p :: ps => patSymbols p ++ patSymbolsList ps
end

/-- **The symbols an entry names**: its unit, its merge's, its group's or ring's, its rules'.  The
frontend groups a table's symbols by them into the table's theories. -/
def entryNames : SymbolNorm TSig → List TSig.FunSym
  | .ac u (some (.linear g _ _ h one)) => [u, g, h] ++ one.toList
  | .ac u _ => [u]
  | .group i u (some (.linear g _ _ h one)) => [i, u, g, h] ++ one.toList
  | .group i u _ => [i, u]
  | .inverse m u => [m, u]
  | .ring a n z o => [a, n, z, o]
  | .root (.rules rs) => rs.flatMap fun e => patSymbols e.1 ++ patSymbols e.2
  | .root (.action (.group m i o) n over) => [m, i, o, n] ++ over.toList
  | .root (.action (.ring a ng z m o) n over) => [a, ng, z, m, o, n] ++ over.toList
  | _ => []

end Tamalean.Metatheory.Theories.PerSymbol

namespace Tamalean.Metatheory.Theories

open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Theories.PerSymbol

/-- **A theory whose normalizer is a table's**: the frontend reads the table at a model and gives
each of its theories the slice the kernel's checks accept. -/
class PerSymbolTheory (Symbols : GTermSignature → Type) [T : NormalizedEquationalTheory Symbols]
    where
  table {TSig : GTermSignature} : Symbols TSig → PerSymbol TSig
  rules {TSig : GTermSignature} : Symbols TSig → Equations TSig
  laws {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig) :
    PerSymbol.Laws (table S) (T.equations S) (rules S)
  rtheory_eq {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig) :
    T.rtheory S = PerSymbol.rtheory (table S) _ (rules S) (laws S)

/-- The table of a theory built from it (`NormalizedEquationalTheory.ofPerSymbol`). -/
@[instance_reducible]
def PerSymbolTheory.ofPerSymbol {Symbols : GTermSignature → Type} [EquationalTheory Symbols]
    (P : ∀ {TSig : GTermSignature}, Symbols TSig → PerSymbol TSig)
    (rules : ∀ {TSig : GTermSignature}, Symbols TSig → Equations TSig)
    (h : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      PerSymbol.Laws (P S) (EquationalTheory.equations S) (rules S)) :
    @PerSymbolTheory Symbols (NormalizedEquationalTheory.ofPerSymbol P rules h) :=
  @PerSymbolTheory.mk Symbols (NormalizedEquationalTheory.ofPerSymbol P rules h) P rules h
    fun _ => rfl

namespace PerSymbolTheory

variable {Symbols : GTermSignature → Type} [T : NormalizedEquationalTheory Symbols]
  [PerSymbolTheory Symbols] {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (T.rtheory S))

/-- The carrier of a model over the theory, with the model's layer of equations `D`. -/
abbrev carrier : GTheory Sig :=
  GTheory.ofRTheory (RTheory.withDestructors (T.rtheory S) D (T.composable S) hd)

/-- A fact of the carrier of a model over the table is one of the carrier of a model over the
theory. -/
theorem of_table {Φ : GTheory Sig → Prop}
    (h : ∀ (hc : (PerSymbol.rtheory (table S) _ (rules S) (laws S)).Composable)
      (hd : D.DisjointFrom (PerSymbol.rtheory (table S) _ (rules S) (laws S))),
      Φ (GTheory.ofRTheory (RTheory.withDestructors _ D hc hd))) :
    Φ (carrier S D hd) := by
  have key : ∀ (R : RTheory Sig.toGTermSignature),
      R = PerSymbol.rtheory (table S) _ (rules S) (laws S) → ∀ (hc : R.Composable)
      (hd : D.DisjointFrom R), Φ (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) := by
    intro R hR hc hd
    subst hR
    exact h hc hd
  exact key _ (rtheory_eq S) _ hd

/-- **The carrier normalizes the table's symbols by the table.** -/
theorem tableCarrier : TableCarrier (carrier S D hd) (table S) :=
  of_table (Φ := (TableCarrier · (table S))) S D hd fun hc hd =>
    TableCarrier.withDestructors (laws S) D hc hd

/-- **The table's layer-atom law**, for the carrier. -/
theorem tableLayer : (carrier S D hd).LayerAtomsLaw (layer (table S)) :=
  (tableCarrier S D hd).layerAtomsLaw (laws S)

/-- **xor's facts at a cancelling entry**, for the carrier. -/
theorem cancelCarrier {op u : Sig.FunSym} (hc : cancelAtB (table S) op u = true) :
    Xor.CancelCarrier (carrier S D hd) op u :=
  of_table (Φ := (Xor.CancelCarrier · op u)) S D hd fun _ _ =>
    cancelCarrier_withDestructors (laws S) D _ _ (cancelAt_of_check hc).1
      (cancelAt_of_check hc).2

/-- **The group's facts at a group entry**, for the carrier. -/
theorem groupCarrier {op i u : Sig.FunSym} (hg : groupAtB (table S) op i u = true) :
    Group.GroupCarrier (carrier S D hd) op i u :=
  of_table (Φ := (Group.GroupCarrier · op i u)) S D hd fun hc hd =>
    groupCarrier_withDestructors (laws S) D hc hd (groupAt_of_check hg).1
      (groupAt_of_check hg).2.1 (groupAt_of_check hg).2.2

/-- **The carrier's construction laws**, where every entry keeps every closed property (`keepsB`)
and the theory's symbols are constructors. -/
theorem constructionLaws (hk : keepsB (table S) = true)
    (hconsT : Sig.funSymbols.all (fun f => (table S).isOpaque f || !Sig.isDestructor f) = true)
    (hrhs : D.rhsConstructorB = true) : (carrier S D hd).ConstructionLaws :=
  of_table (Φ := GTheory.ConstructionLaws) S D hd fun hc hd =>
    constructionLaws_withDestructors_of_keeps (laws S) D hc hd (keeps_of_check (laws S) hk)
      (fun g hg => by
        have := List.all_eq_true.mp hconsT g (GTermSignature.funSymbols_complete _ g)
        simpa [hg] using this) hrhs

end PerSymbolTheory

end Tamalean.Metatheory.Theories
