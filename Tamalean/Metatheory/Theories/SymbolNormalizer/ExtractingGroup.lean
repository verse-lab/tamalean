module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Extracting
public import Tamalean.Metatheory.Theories.SymbolNormalizer.MergedEntry
public import Tamalean.Metatheory.Theories.ExtractingOver

/-!
# A rule that extracts, over a table's groups

The rule `hdec` of homomorphic encryption over groups, with its rule at the ciphertexts' unit:

    hdec(henc(x, hpk(y)), y) ⇒ x        hdec(hzero, y) ⇒ pzero

over a table whose ciphertexts are a group with a linear merge into `henc` over the plaintexts'
group.  From the entries, which the kernel checks, come the laws of `hdec` over the slices below
(`overLaws_of_entries`), generic over tables:

* the rule fires only at `C` and at the unit (`fires2_spec`), both on the merged group's layer;
* what it extracts from a term a normal application below made is made as `groupRoute` says: at
  `C`, the argument the rule extracts; at the product, the plaintexts' sum of what it extracts from
  the two factors, which are atoms with the product's key; at the inverse, the plaintexts' inverse
  of what it extracts from the argument; at the unit, the plaintexts' unit.  A normal application
  of another slice lands on that slice's layer, where the rule does not fire.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine Tamalean.Metatheory
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Metatheory.Theories.Group (gcoefT_eq LowerCanon MergedCarrier)

/-- **The two rules at `d`**: one that extracts the value of `x` from `C(ps)` with the keys
`qs`, and one at the unit `u`, which gives `e`. -/
abbrev extRules {TSig : GTermSignature} (d C u e : TSig.FunSym)
    (ps qs qs' : List (GTermPattern TSig)) (x : TermMetaId) : List (GTermPattern TSig × GTermPattern TSig) :=
  [(.func d (.func C ps :: qs), .metaVar x), (.func d (.func u [] :: qs'), .func e [])]

/-! ## Atoms of `C` -/

section Atoms

variable {TSig : GTermSignature} {C : TSig.FunSym} {n j : Nat}

theorem argSplit_eraseIdx {α : Type} (l : List α) (j : Nat) (hj : j < l.length) :
    argSplit j l = some (l.eraseIdx j, l[j]'hj) := by
  have h := argSplit_argPut (k := l.eraseIdx j) (l[j]'hj) (i := j)
    (by rw [List.length_eraseIdx_of_lt hj]; omega)
  rwa [argPut_eraseIdx (List.getElem?_eq_getElem hj)] at h

theorem argPut_eraseIdx_set {α : Type} : ∀ (l : List α) (j : Nat) (v : α), j < l.length →
    argPut j v (l.eraseIdx j) = l.set j v
  | a :: as, 0, v, _ => rfl
  | a :: as, j + 1, v, hj => by
      simp only [List.eraseIdx_cons_succ, List.set_cons_succ]
      cases as with
      | nil => simp at hj
      | cons b bs =>
          show a :: argPut j v ((b :: bs).eraseIdx j) = _
          rw [argPut_eraseIdx_set (b :: bs) j v (by simpa using hj)]

theorem keyOf_func {l : List (GTerm TSig)} (hl : l.length = n) (hj : j < n) :
    keyOf C n j (.func C l) = some (l.eraseIdx j) := by
  simp [keyOf, gSplit, hl, argSplit_eraseIdx l j (by omega)]

theorem valOf_func {l : List (GTerm TSig)} (hl : l.length = n) (hj : j < n) :
    valOf C n j (.func C l) = l[j]'(by omega) := by
  simp [valOf, gSplit, hl, argSplit_eraseIdx l j (by omega)]

/-- **The rule's left side at `C`, with another value at the position it extracts**: where `x`
occurs in `ps` only at `j` and not in `qs`, the valuation updated at `x` evaluates `ps` to the
arguments with the new value there, and `qs` to the same keys. -/
theorem eval_update {ps qs : List (GTermPattern TSig)} {x : TermMetaId}
    (hxj : ps[j]? = some (.metaVar x)) (hlin : linearAt ps qs j = true)
    (σ : TermValuation TSig) (v : GTerm TSig) :
    ∃ σ' : TermValuation TSig, ps.map (·.eval σ') = (ps.map (·.eval σ)).set j v ∧
      qs.map (·.eval σ') = qs.map (·.eval σ) ∧ σ' x = v := by
  unfold linearAt at hlin
  rw [hxj] at hlin
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hlin
  obtain ⟨hps, hqs⟩ := hlin
  have hjl : j < ps.length := by
    by_contra h'
    rw [List.getElem?_eq_none (by omega)] at hxj
    cases hxj
  refine ⟨fun w => if w = x then v else σ w, ?_, ?_, by simp⟩
  · refine List.ext_getElem (by simp) fun m h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_set]
    split
    · rename_i hm
      subst hm
      rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hxj
      rw [hxj]
      simp
    · rename_i hm
      have hmem : ps[m]'(by simpa using h₁) ∈ ps.eraseIdx j := by
        rw [List.mem_eraseIdx_iff_getElem]
        exact ⟨m, by simpa using h₁, Ne.symm hm, rfl⟩
      have hx := hps _ hmem
      exact GTermPattern.eval_congr _ fun w hw => by
        have : w ≠ x := fun h' => by subst h'; simp [hw] at hx
        simp [this]
  · refine List.map_congr_left fun q hq => GTermPattern.eval_congr _ fun w hw => ?_
    have hx := hqs q hq
    have : w ≠ x := fun h' => by subst h'; simp [hw] at hx
    simp [this]

end Atoms

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : SymbolNormalizer Sig.toGTermSignature} {E rules : Equations Sig.toGTermSignature}
  (hL : LawfulSymbolNormalizer P E rules) (D : DestructorRules Sig.toGTermSignature)
  (hc : (rtheory P E rules hL).Composable) (hd : D.DisjointFrom (rtheory P E rules hL))
  {d C u e : Sig.FunSym} {ps qs qs' : List (GTermPattern Sig.toGTermSignature)} {x : TermMetaId}

include hd in
theorem normTerm_d (hdL : P.lookup d = some (.root (.rules (extRules d C u e ps qs qs' x))))
    {args : List Sig.GTerm} (hn : ∀ a ∈ args, (carrier hL D hc hd).normTerm a = a) :
    (carrier hL D hc hd).normTerm (.func d args) =
      (rewriteBy (.func d args) (extRules d C u e ps qs qs' x)).getD (.func d args) := by
  rw [normTerm_layer hL D hc hd (isOpaque_of_lookup hdL) hn, top_root hdL]
  rfl

include hd in
/-- **Where the rule fires** on normal arguments: an instance of the rule at `C`, which extracts
the value of `x`, or the unit, which gives `e`. -/
theorem fires2_spec (hdL : P.lookup d = some (.root (.rules (extRules d C u e ps qs qs' x))))
    {c : Sig.GTerm} {keys : List Sig.GTerm} (hcn : (carrier hL D hc hd).normTerm c = c)
    (hkn : ∀ k ∈ keys, (carrier hL D hc hd).normTerm k = k)
    (hf : extractingFires (carrier hL D hc hd) d (c :: keys) = true) :
    (∃ σ : TermValuation Sig.toGTermSignature, GTerm.func C (ps.map (·.eval σ)) = c ∧
      qs.map (·.eval σ) = keys ∧ Extracting.extract (carrier hL D hc hd) d c keys = σ x) ∨
    (c = .func u [] ∧ Extracting.extract (carrier hL D hc hd) d c keys = .func e []) := by
  have hn : ∀ a ∈ c :: keys, (carrier hL D hc hd).normTerm a = a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hcn
    · exact hkn a ha
  have he := normTerm_d hL D hc hd hdL hn
  unfold extractingFires at hf
  rw [he] at hf
  cases hrw : rewriteBy (.func d (c :: keys)) (extRules d C u e ps qs qs' x) with
  | none => rw [hrw] at hf; simp at hf
  | some t =>
      obtain ⟨r, hr, b, hb, rfl⟩ := rewriteBy_some hrw
      have hev := (matchPat_sound _ _ [] b hb).2.2
      have hx : Extracting.extract (carrier hL D hc hd) d c keys = r.2.eval b.val := by
        change (carrier hL D hc hd).normTerm (.func d (c :: keys)) = _
        rw [he, hrw]
        rfl
      simp only [extRules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp only [GTermPattern.eval_func, List.map_cons, GTerm.func.injEq, List.cons.injEq] at hev
        exact .inl ⟨b.val, hev.2.1, hev.2.2, hx⟩
      · simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, GTerm.func.injEq,
          List.cons.injEq] at hev
        refine .inr ⟨hev.2.1.symm, ?_⟩
        rw [hx]
        rfl

include hd in
/-- **The rule fires on an instance of its rule at `C`**, and extracts the value of `x`. -/
theorem fires2_of_eval (hdL : P.lookup d = some (.root (.rules (extRules d C u e ps qs qs' x))))
    (hclash : clash (GTermPattern.func d (.func C ps :: qs)) (.func d (.func u [] :: qs')) = true)
    (hxps : GTerm.metaVar x ∈ ps) (σ : TermValuation Sig.toGTermSignature) {c : Sig.GTerm}
    {keys : List Sig.GTerm} (hcσ : GTerm.func C (ps.map (·.eval σ)) = c)
    (hkσ : qs.map (·.eval σ) = keys) (hcn : (carrier hL D hc hd).normTerm c = c)
    (hkn : ∀ k ∈ keys, (carrier hL D hc hd).normTerm k = k) :
    extractingFires (carrier hL D hc hd) d (c :: keys) = true ∧
      Extracting.extract (carrier hL D hc hd) d c keys = σ x := by
  have hn : ∀ a ∈ c :: keys, (carrier hL D hc hd).normTerm a = a := by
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
      exact .inl ⟨_, hxps, by simp⟩)
    (rs := extRules d C u e ps qs qs' x) (by simp [extRules, hclash]) (by simp [extRules])
  rw [hl] at hrw
  have heq : (carrier hL D hc hd).normTerm (.func d (c :: keys)) = σ x := by
    rw [normTerm_d hL D hc hd hdL hn, hrw]
    rfl
  refine ⟨?_, heq⟩
  unfold extractingFires
  rw [heq]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro hx
  have h1 : sizeOf (σ x) < sizeOf (ps.map (·.eval σ)) :=
    List.sizeOf_lt_of_mem (List.mem_map.mpr ⟨_, hxps, rfl⟩)
  have h2 : sizeOf c < sizeOf (c :: keys) := List.sizeOf_lt_of_mem (List.mem_cons_self ..)
  have h3 := congrArg sizeOf hx
  have h4 : sizeOf c = 1 + sizeOf C + sizeOf (ps.map (·.eval σ)) := by
    rw [← hcσ, GTerm.func.sizeOf_spec]
  simp only [GTerm.func.sizeOf_spec] at h3
  omega

include hd in
/-- **The rule fires at the unit**, where the keys are an instance of its keys there, and gives
`e`. -/
theorem fires2_of_unit (hdL : P.lookup d = some (.root (.rules (extRules d C u e ps qs qs' x))))
    (hclash : clash (GTermPattern.func d (.func C ps :: qs)) (.func d (.func u [] :: qs')) = true)
    (σ : TermValuation Sig.toGTermSignature) {keys : List Sig.GTerm}
    (hkσ : qs'.map (·.eval σ) = keys)
    (hun : (carrier hL D hc hd).normTerm (.func u []) = .func u [])
    (hkn : ∀ k ∈ keys, (carrier hL D hc hd).normTerm k = k) :
    extractingFires (carrier hL D hc hd) d (.func u [] :: keys) = true ∧
      Extracting.extract (carrier hL D hc hd) d (.func u []) keys = .func e [] := by
  have hn : ∀ a ∈ (.func u [] : Sig.GTerm) :: keys, (carrier hL D hc hd).normTerm a = a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hun
    · exact hkn a ha
  have hl : (GTerm.func d (GTerm.func u [] :: qs')).eval σ = .func d (.func u [] :: keys) := by
    simp [← hkσ]
  have hrw := rewriteBy_eval σ (l := .func d (.func u [] :: qs')) (r := .func e [])
    (fun z hz => by simp at hz)
    (rs := extRules d C u e ps qs qs' x) (by simp [extRules, hclash]) (by simp [extRules])
  rw [hl] at hrw
  have heq : (carrier hL D hc hd).normTerm (.func d (.func u [] :: keys)) = .func e [] := by
    rw [normTerm_d hL D hc hd hdL hn, hrw]
    rfl
  refine ⟨?_, heq⟩
  unfold extractingFires
  rw [heq]
  simp

section Routes

variable {op i h hi : Sig.FunSym} {n j : Nat}

include hd in
/-- In the model, a normal form is normal for the plaintexts' group. -/
theorem lowerCanon_of_normal (hh : P.lookup h = some (.group hi e none))
    (hhi : P.lookup hi = some (.inverse h e)) {v : Sig.GTerm}
    (hv : (carrier hL D hc hd).normTerm v = v) : LowerCanon h hi e v := by
  have hcan : Canon P.top v := by
    have := canon_c_to_r (rtheory P E rules hL) D hd (canon_norm (destrTop_topCanon _ D hc hd) v)
    rwa [show norm (destrTop (rtheory P E rules hL) D) v = v from hv] at this
  have H := canon_gflat (nm := P.top) (top_group hh) (top_inverse hhi hh) v hcan
  exact ⟨H.2.1, H.2.2⟩

include hd in
theorem coef_sum (hh : P.lookup h = some (.group hi e none)) {a b : Sig.GTerm}
    (ha : (carrier hL D hc hd).normTerm a = a) (hb : (carrier hL D hc hd).normTerm b = b)
    (y : Sig.GTerm) :
    coef h hi e y ((carrier hL D hc hd).normTerm (.func h [a, b])) =
      coef h hi e y a + coef h hi e y b := by
  rw [normTerm_layer hL D hc hd (isOpaque_of_lookup hh) (by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb), top_group hh, coef_gmul]

include hd in
theorem coef_neg (hh : P.lookup h = some (.group hi e none))
    (hhi : P.lookup hi = some (.inverse h e)) {a : Sig.GTerm}
    (ha : (carrier hL D hc hd).normTerm a = a) (y : Sig.GTerm) :
    coef h hi e y ((carrier hL D hc hd).normTerm (.func hi [a])) = - coef h hi e y a := by
  rw [normTerm_layer hL D hc hd (isOpaque_of_lookup hhi) (by simpa using ha),
    top_inverse hhi hh, coef_ginv]

variable (hM : MergedCarrier (carrier hL D hc hd) op i u C n j h hi e)
  (hdL : P.lookup d = some (.root (.rules (extRules d C u e ps qs qs' x))))
  (hclash : clash (GTermPattern.func d (.func C ps :: qs)) (.func d (.func u [] :: qs')) = true)
  (hxj : ps[j]? = some (.metaVar x)) (hlin : linearAt ps qs j = true) (hpsn : ps.length = n)
  (hj : j < n) (hCo : C ≠ op) (hCi : C ≠ i) (hCu : C ≠ u)
include hM hdL hclash hxj hlin hpsn hj hCo hCi hCu

/-- **Where the rule fires on a normal form that is an atom of `C`** with the key `k`, it fires on
any normal atom with that key, and extracts its value; the normal form is the atom of its value.
-/
theorem fires_atom {σ : TermValuation Sig.toGTermSignature} {c w : Sig.GTerm}
    {keys : List Sig.GTerm} (hcσ : GTerm.func C (ps.map (·.eval σ)) = c)
    (hkσ : qs.map (·.eval σ) = keys) (hkn : ∀ k ∈ keys, (carrier hL D hc hd).normTerm k = k)
    (hwn : (carrier hL D hc hd).normTerm w = w)
    (hw : keyOf C n j w = keyOf C n j c) :
    extractingFires (carrier hL D hc hd) d (w :: keys) = true ∧
      Extracting.extract (carrier hL D hc hd) d w keys = valOf C n j w := by
  have hxps : GTerm.metaVar x ∈ ps := List.mem_of_getElem? hxj
  have hcl : (ps.map (·.eval σ)).length = n := by simp [hpsn]
  have hkc := keyOf_func (C := C) hcl hj
  rw [← hcσ, hkc] at hw
  obtain ⟨σ', hps', hqs', hσx⟩ := eval_update hxj hlin σ (valOf C n j w)
  have hwe : w = .func C ((ps.map (·.eval σ)).set j (valOf C n j w)) := by
    conv_lhs => rw [hM.eq_of_key hw]
    rw [argPut_eraseIdx_set _ _ _ (by omega)]
  refine (fires2_of_eval hL D hc hd hdL hclash hxps σ' (by rw [hps', ← hwe]) (by rw [hqs', hkσ])
    hwn hkn).imp_right fun h' => by rw [h', hσx]

/-- **What the rule extracts from a product in which nothing cancels** is the plaintexts' sum of
what it extracts from the factors, which are atoms of `C` with the product's key. -/
theorem route_op (hh : P.lookup h = some (.group hi e none))
    (hhi : P.lookup hi = some (.inverse h e)) {a b : Sig.GTerm} {keys : List Sig.GTerm}
    (ha : (carrier hL D hc hd).normTerm a = a) (hb : (carrier hL D hc hd).normTerm b = b)
    (hkn : ∀ k ∈ keys, (carrier hL D hc hd).normTerm k = k)
    (hn : normalAppM op i u C n j h hi e op [a, b] = true)
    (hf : extractingFires (carrier hL D hc hd) d
      ((carrier hL D hc hd).normTerm (.func op [a, b]) :: keys) = true) :
    extractingFires (carrier hL D hc hd) d (a :: keys) = true ∧
      extractingFires (carrier hL D hc hd) d (b :: keys) = true ∧
      (carrier hL D hc hd).normTerm (.func h [Extracting.extract (carrier hL D hc hd) d a keys,
        Extracting.extract (carrier hL D hc hd) d b keys]) =
        Extracting.extract (carrier hL D hc hd) d
          ((carrier hL D hc hd).normTerm (.func op [a, b])) keys := by
  simp only [normalAppM, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hn
  obtain ⟨⟨hau, hbu⟩, hnc⟩ := hn
  have hnc' : noCancelM op i u C n j h hi e b a = true :=
    (hM.view.noCancel_comm ha hb).symm.trans hnc
  generalize hcd : (carrier hL D hc hd).normTerm (.func op [a, b]) = c at hf ⊢
  have hcn : (carrier hL D hc hd).normTerm c = c := by
    rw [← hcd]; exact (carrier hL D hc hd).normTerm_idempotent _
  have hcab : ∀ X, coefM op i u C n j h hi e X c =
      coefM op i u C n j h hi e X a + coefM op i u C n j h hi e X b := fun X => by
    rw [← hcd, hM.coef_mul ha hb]
  have hcba : c = (carrier hL D hc hd).normTerm (.func op [b, a]) :=
    hM.ext hcn ((carrier hL D hc hd).normTerm_idempotent _) fun X => by
      rw [hcab, hM.coef_mul hb ha, Int.add_comm]
  have hidx : ∀ {s : Sig.GTerm}, (carrier hL D hc hd).normTerm s = s → s ≠ .func u [] →
      ∃ X, coefM op i u C n j h hi e X s ≠ 0 := fun hs hsu => by
    by_contra hno
    simp only [not_exists, not_not] at hno
    exact hsu (hM.ext hs hM.one fun X => by rw [hno X, hM.coefM_one])
  rcases fires2_spec hL D hc hd hdL hcn hkn hf with ⟨σ, hcσ, hkσ, hxc⟩ | ⟨hcu, -⟩
  swap
  · -- the product is no unit: a coefficient of `a` stays
    exfalso
    obtain ⟨X, hX⟩ := hidx ha hau
    have k₁ := hM.keeps_of_noCancel ha hb hnc hX
    rw [hcd, hcu] at k₁
    rcases X with x' | ⟨k', y'⟩
    · exact k₁ (hM.coefM_one _)
    · obtain ⟨y'', hy''⟩ := k₁
      exact hy'' (hM.coefM_one _)
  have hcl : (ps.map (·.eval σ)).length = n := by simp [hpsn]
  have hkc := keyOf_func (C := C) hcl hj
  rw [hcσ] at hkc
  have hcat : IsGAtom op i u c := by
    rw [← hcσ]
    exact ⟨fun ⟨_, _, h'⟩ => hCo (GTerm.func.inj h').1, fun _ h' => hCi (GTerm.func.inj h').1,
      fun h' => hCu (GTerm.func.inj h').1⟩
  have hcc := hM.coefM_atom_keyed hcat hkc
  -- the factors: atoms with the key of the product
  have hblk : ∀ {s t : Sig.GTerm}, (carrier hL D hc hd).normTerm s = s →
      (carrier hL D hc hd).normTerm t = t → noCancelM op i u C n j h hi e s t = true →
      c = (carrier hL D hc hd).normTerm (.func op [s, t]) → ∀ X,
      coefM op i u C n j h hi e X s ≠ 0 → ∃ y, X = .inr ((ps.map (·.eval σ)).eraseIdx j, y) := by
    intro s t hs ht hst hct X hX
    have k₁ := hM.keeps_of_noCancel hs ht hst hX
    rw [← hct] at k₁
    rcases X with x' | ⟨k', y'⟩
    · exact absurd (hcc (.inl x')) k₁
    · obtain ⟨y'', hy''⟩ := k₁
      rw [hcc] at hy''
      by_cases hk' : k' = (ps.map (·.eval σ)).eraseIdx j
      · exact ⟨y', by rw [hk']⟩
      · simp [hk'] at hy''
  have hka := hM.eq_atom_of_block ha hau (hblk ha hb hnc hcd.symm)
  have hkb := hM.eq_atom_of_block hb hbu (hblk hb ha hnc' hcba)
  obtain ⟨hfa, hxa⟩ := fires_atom hL D hc hd hM hdL hclash hxj hlin hpsn hj hCo hCi hCu hcσ hkσ hkn
    ha
    (by rw [hka, hkc])
  obtain ⟨hfb, hxb⟩ := fires_atom hL D hc hd hM hdL hclash hxj hlin hpsn hj hCo hCi hCu hcσ hkσ hkn
    hb
    (by rw [hkb, hkc])
  refine ⟨hfa, hfb, ?_⟩
  rw [hxa, hxb]
  -- the value of the product's atom is the plaintexts' sum
  have hxc' : Extracting.extract (carrier hL D hc hd) d c keys = valOf C n j c := by
    rw [hxc, ← hcσ, valOf_func hcl hj]
    simp only [List.getElem_map]
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hxj
    rw [hxj]
    rfl
  rw [hxc']
  have hat : ∀ {s : Sig.GTerm}, keyOf C n j s = some ((ps.map (·.eval σ)).eraseIdx j) →
      IsGAtom op i u s := fun {s} hk => by
    rw [hM.eq_of_key hk]
    exact ⟨fun ⟨_, _, h'⟩ => hCo (GTerm.func.inj h').1, fun _ h' => hCi (GTerm.func.inj h').1,
      fun h' => hCu (GTerm.func.inj h').1⟩
  have hac := hM.coefM_atom_keyed (hat hka) hka
  have hbc := hM.coefM_atom_keyed (hat hkb) hkb
  have hva := (hM.keyed ha a (by simp [gflat_atom (hat hka)]) _ hka).1
  have hvb := (hM.keyed hb b (by simp [gflat_atom (hat hkb)]) _ hkb).1
  have hvc := (hM.keyed hcn c (by simp [gflat_atom hcat]) _ hkc).1
  have hvn : ∀ {s : Sig.GTerm}, (carrier hL D hc hd).normTerm s = s →
      keyOf C n j s = some ((ps.map (·.eval σ)).eraseIdx j) →
      (carrier hL D hc hd).normTerm (valOf C n j s) = valOf C n j s := fun {s} hs hk =>
    hM.sub C _ (by rw [← hM.eq_of_key hk]; exact hs) _ (mem_argPut.mpr (Or.inl rfl))
  refine (hvc.ext (lowerCanon_of_normal hL D hc hd hh hhi
    ((carrier hL D hc hd).normTerm_idempotent _)) fun y => ?_).symm
  rw [coef_sum hL D hc hd hh (hvn ha hka) (hvn hb hkb)]
  have h1 := hcab (.inr ((ps.map (·.eval σ)).eraseIdx j, y))
  rw [hcc, hac, hbc] at h1
  simpa using h1

/-- **What the rule extracts from an inverse** is the plaintexts' inverse of what it extracts from
the argument, an atom of `C` with the inverse's key. -/
theorem route_inv (hh : P.lookup h = some (.group hi e none))
    (hhi : P.lookup hi = some (.inverse h e)) {a : Sig.GTerm} {keys : List Sig.GTerm}
    (ha : (carrier hL D hc hd).normTerm a = a)
    (hkn : ∀ k ∈ keys, (carrier hL D hc hd).normTerm k = k)
    (hio : i ≠ op) (hn : normalAppM op i u C n j h hi e i [a] = true)
    (hf : extractingFires (carrier hL D hc hd) d
      ((carrier hL D hc hd).normTerm (.func i [a]) :: keys) = true) :
    extractingFires (carrier hL D hc hd) d (a :: keys) = true ∧
      (carrier hL D hc hd).normTerm (.func hi [Extracting.extract (carrier hL D hc hd) d a keys]) =
        Extracting.extract (carrier hL D hc hd) d
          ((carrier hL D hc hd).normTerm (.func i [a])) keys := by
  simp only [normalAppM, hio, ↓reduceIte, positive, Bool.and_eq_true, List.isEmpty_iff,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at hn
  have hau : a ≠ .func u [] := by
    rintro rfl
    simp [gflat] at hn
  generalize hcd : (carrier hL D hc hd).normTerm (.func i [a]) = c at hf ⊢
  have hcn : (carrier hL D hc hd).normTerm c = c := by
    rw [← hcd]; exact (carrier hL D hc hd).normTerm_idempotent _
  have hca : ∀ X, coefM op i u C n j h hi e X c = - coefM op i u C n j h hi e X a := fun X => by
    rw [← hcd, hM.coef_inv ha]
  rcases fires2_spec hL D hc hd hdL hcn hkn hf with ⟨σ, hcσ, hkσ, hxc⟩ | ⟨hcu, -⟩
  swap
  · exfalso
    apply hau
    exact hM.ext ha hM.one fun X => by
      have := hca X
      rw [hcu, hM.coefM_one] at this
      rw [hM.coefM_one]
      omega
  have hcl : (ps.map (·.eval σ)).length = n := by simp [hpsn]
  have hkc := keyOf_func (C := C) hcl hj
  rw [hcσ] at hkc
  have hat : ∀ {s : Sig.GTerm}, keyOf C n j s = some ((ps.map (·.eval σ)).eraseIdx j) →
      IsGAtom op i u s := fun {s} hk => by
    rw [hM.eq_of_key hk]
    exact ⟨fun ⟨_, _, h'⟩ => hCo (GTerm.func.inj h').1, fun _ h' => hCi (GTerm.func.inj h').1,
      fun h' => hCu (GTerm.func.inj h').1⟩
  have hcc := hM.coefM_atom_keyed (hat hkc) hkc
  have hka := hM.eq_atom_of_block ha hau fun X hX => by
    have h1 := hca X
    rcases X with x' | ⟨k', y'⟩
    · have h2 : coefM op i u C n j h hi e (.inl x') c = 0 := (hcc (.inl x')).trans rfl
      exact absurd (by omega : coefM op i u C n j h hi e (.inl x') a = 0) hX
    · by_cases hk' : k' = (ps.map (·.eval σ)).eraseIdx j
      · exact ⟨y', by rw [hk']⟩
      · rw [hcc] at h1
        simp only [hk', ↓reduceIte] at h1
        exact absurd (by omega : coefM op i u C n j h hi e (.inr (k', y')) a = 0) hX
  obtain ⟨hfa, hxa⟩ := fires_atom hL D hc hd hM hdL hclash hxj hlin hpsn hj hCo hCi hCu hcσ hkσ hkn
    ha
    (by rw [hka, hkc])
  refine ⟨hfa, ?_⟩
  rw [hxa]
  have hxc' : Extracting.extract (carrier hL D hc hd) d c keys = valOf C n j c := by
    rw [hxc, ← hcσ, valOf_func hcl hj]
    simp only [List.getElem_map]
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hxj
    rw [hxj]
    rfl
  rw [hxc']
  have hac := hM.coefM_atom_keyed (hat hka) hka
  have hvc := (hM.keyed hcn c (by simp [gflat_atom (hat hkc)]) _ hkc).1
  have hvn : (carrier hL D hc hd).normTerm (valOf C n j a) = valOf C n j a :=
    hM.sub C _ (by rw [← hM.eq_of_key hka]; exact ha) _ (mem_argPut.mpr (Or.inl rfl))
  refine (hvc.ext (lowerCanon_of_normal hL D hc hd hh hhi
    ((carrier hL D hc hd).normTerm_idempotent _)) fun y => ?_).symm
  rw [coef_neg hL D hc hd hh hhi hvn]
  have h1 := hca (.inr ((ps.map (·.eval σ)).eraseIdx j, y))
  rw [hcc, hac] at h1
  simpa using h1

/-- **What the rule extracts from a normal application of `C`** is the argument at `j`. -/
theorem route_C {gargs : List Sig.GTerm} {keys : List Sig.GTerm}
    (hlen : gargs.length = n) (hargs : ∀ a ∈ gargs, (carrier hL D hc hd).normTerm a = a)
    (hkn : ∀ k ∈ keys, (carrier hL D hc hd).normTerm k = k)
    (hn : normalAppM op i u C n j h hi e C gargs = true)
    (hf : extractingFires (carrier hL D hc hd) d
      ((carrier hL D hc hd).normTerm (.func C gargs) :: keys) = true) :
    ∃ hj' : j < gargs.length, gargs[j] = Extracting.extract (carrier hL D hc hd) d
      ((carrier hL D hc hd).normTerm (.func C gargs)) keys := by
  simp only [normalAppM, hCo, hCi, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hn
  have hne : gargs[j]? ≠ some (.func e []) := hn.resolve_left (not_not.mpr hlen)
  have happ := hM.app gargs hlen hargs hne
  rw [happ] at hf ⊢
  refine ⟨by omega, ?_⟩
  rcases fires2_spec hL D hc hd hdL (happ ▸ (carrier hL D hc hd).normTerm_idempotent _) hkn hf with
    ⟨σ, hcσ, hkσ, hxc⟩ | ⟨hcu, -⟩
  · rw [hxc]
    have hg := (GTerm.func.inj hcσ).2
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hxj
    simp only [← hg, List.getElem_map, hxj]
    rfl
  · exact absurd (GTerm.func.inj hcu).1 hCu

end Routes

end Model

/-- **How what the rule extracts from `nf(g(gargs))` is made**, at the merged group's symbols: at
`C`, the argument at `j`; at the product, the plaintexts' sum of what it extracts from the two
factors; at the inverse, the plaintexts' inverse of what it extracts from the argument; at the
unit, the plaintexts' unit. -/
def groupRoute {Sig : GProtocolSignature} (op i u C h hi e : Sig.FunSym) (j : Nat) (g : Sig.FunSym)
    (_gargs _keys : List Sig.GTerm) : Extracting.Route Sig :=
  if g = C then .part (.arg j)
  else if g = op then .app h [.ext 0, .ext 1]
  else if g = i then .app hi [.ext 0]
  else if g = u then .app e []
  else .part (.arg 0)

section Laws

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : SymbolNormalizer Sig.toGTermSignature} {E rules : Equations Sig.toGTermSignature}
  (hL : LawfulSymbolNormalizer P E rules) (D : DestructorRules Sig.toGTermSignature)
  (hc : (rtheory P E rules hL).Composable) (hd : D.DisjointFrom (rtheory P E rules hL))
  {d C u e : Sig.FunSym} {ps qs qs' : List (GTermPattern Sig.toGTermSignature)} {x : TermMetaId}
  {op i h hi : Sig.FunSym} {n j : Nat}

/-- **The laws of the rule at `d` over the slices below**: the merged group's (`deductionM`) and
other tests `Bp` whose normal applications land on their own layer, which holds neither `C` nor
the unit. -/
def overLaws_of_entries (hM : MergedCarrier (carrier hL D hc hd) op i u C n j h hi e)
    (hdL : P.lookup d = some (.root (.rules (extRules d C u e ps qs qs' x))))
    (hclash : clash (GTermPattern.func d (.func C ps :: qs)) (.func d (.func u [] :: qs')) = true)
    (hxj : ps[j]? = some (.metaVar x)) (hlin : linearAt ps qs j = true) (hpsn : ps.length = n)
    (hj : j < n) (hCo : C ≠ op) (hCi : C ≠ i) (hCu : C ≠ u) (hio : i ≠ op) (huo : u ≠ op)
    (hui : u ≠ i) (hop : Sig.funArity op = 2) (hi1 : Sig.funArity i = 1) (hu0 : Sig.funArity u = 0)
    (hCn : Sig.funArity C = n)
    (hh : P.lookup h = some (.group hi e none)) (hhi : P.lookup hi = some (.inverse h e))
    (he : P.lookup e = some .kept) (hh2 : Sig.funArity h = 2) (hhi1 : Sig.funArity hi = 1)
    (he0 : Sig.funArity e = 0) (hqs : qs.length + 1 = Sig.funArity d)
    {Bp : TheoryDeduction Sig} (hBpOn : Bp.NormalOnLayer (carrier hL D hc hd))
    (hBpM : ∀ g, Bp.inT g = true → mergedSymbols op i u C g = false) (hdBp : Bp.inT d = false)
    (hdM : mergedSymbols op i u C d = false) (hBph : Bp.inT h = true) (hBphi : Bp.inT hi = true)
    (hBpe : Bp.inT e = true) :
    Extracting.OverLaws (carrier hL D hc hd) (Bp.union (deductionM op i u C n j h hi e)) d where
  route := groupRoute op i u C h hi e j
  stuck _ := false
  notB := by simp [TheoryDeduction.union, TheoryDeduction.unionInT, hdBp, deductionM, hdM]
  fires :=
    { inT_d := by
        simp [TheoryDeduction.union, TheoryDeduction.unionInT, Extracting.atTests, symbolIs]
      arity_d := by omega
      onLayer := fun c keys hcn hkn hf => by
        rcases fires2_spec hL D hc hd hdL hcn hkn hf with ⟨σ, hcσ, -⟩ | ⟨hcu, -⟩
        · rw [← hcσ]
          simp [onLayer, TheoryDeduction.union, TheoryDeduction.unionInT, deductionM, mergedSymbols]
        · rw [hcu]
          simp [onLayer, TheoryDeduction.union, TheoryDeduction.unionInT, deductionM, mergedSymbols,
            groupSymbols]
      not_d := fun args keys hn hkn hnf => by
        have hdn : (carrier hL D hc hd).normTerm (.func d args) = .func d args := by
          simpa [extractingFires] using hnf
        cases hf : extractingFires (carrier hL D hc hd) d (.func d args :: keys) with
        | false => rfl
        | true =>
            exfalso
            simp only [mergedSymbols, groupSymbols, Bool.or_eq_false_iff,
              decide_eq_false_iff_not] at hdM
            rcases fires2_spec hL D hc hd hdL hdn hkn hf with ⟨σ, hcσ, -⟩ | ⟨hcu, -⟩
            · exact hdM.2 (GTerm.func.inj hcσ).1.symm
            · exact hdM.1.2 (GTerm.func.inj hcu).1 }
  stuck_spec _ hg := absurd hg Bool.false_ne_true
  route_ok g hgB gargs hlen hn hBn keys hkn _ hf := by
    have hcn := (carrier hL D hc hd).normTerm_idempotent (.func g gargs)
    by_cases hgm : mergedSymbols op i u C g = true
    · have hgp : Bp.inT g = false := by
        cases hb : Bp.inT g with
        | false => rfl
        | true => rw [hBpM g hb] at hgm; cases hgm
      have hn' : normalAppM op i u C n j h hi e g gargs = true := by
        simpa [TheoryDeduction.union, TheoryDeduction.dispatch, hgp, deductionM] using hBn
      have hUh : ((Bp.union (deductionM op i u C n j h hi e)).union
          (Extracting.atTests (carrier hL D hc hd) d)).inT h = true := by
        simp [TheoryDeduction.union, TheoryDeduction.unionInT, hBph]
      have hhd : h ≠ d := fun h' => by rw [h', hdBp] at hBph; cases hBph
      simp only [mergedSymbols, groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hgm
      rcases hgm with ((hg | hg) | hg) | hg <;> subst g
      · -- the product
        rw [hop] at hlen
        match gargs, hlen, hn, hn', hf with
        | [a, b], _, hn, hn', hf =>
            obtain ⟨hfa, hfb, hv⟩ := route_op hL D hc hd hM hdL hclash hxj hlin hpsn hj hCo hCi
              hCu hh hhi (hn a (by simp)) (hn b (by simp)) hkn hn' hf
            simp only [groupRoute, hCo.symm, ↓reduceIte]
            refine ⟨hUh, hhd, by simp [hh2], fun p hp => ?_, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exact ⟨by simp, hfa⟩
              · exact ⟨by simp, hfb⟩
            · simpa [Extracting.Part.value] using hv
      · -- the inverse
        rw [hi1] at hlen
        match gargs, hlen, hn, hn', hf with
        | [a], _, hn, hn', hf =>
            obtain ⟨hfa, hv⟩ := route_inv hL D hc hd hM hdL hclash hxj hlin hpsn hj hCo hCi
              hCu hh hhi (hn a (by simp)) hkn hio hn' hf
            have hUhi : ((Bp.union (deductionM op i u C n j h hi e)).union
                (Extracting.atTests (carrier hL D hc hd) d)).inT hi = true := by
              simp [TheoryDeduction.union, TheoryDeduction.unionInT, hBphi]
            have hhid : hi ≠ d := fun h' => by rw [h', hdBp] at hBphi; cases hBphi
            simp only [groupRoute, hCi.symm, hio, ↓reduceIte]
            refine ⟨hUhi, hhid, by simp [hhi1], fun p hp => ?_, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rw [hp]
              exact ⟨by simp, hfa⟩
            · simpa [Extracting.Part.value] using hv
      · -- the unit
        rw [hu0] at hlen
        obtain rfl := List.length_eq_zero_iff.mp hlen
        rw [hM.one] at hf
        have hun : (carrier hL D hc hd).normTerm (.func u []) = .func u [] := hM.one
        rcases fires2_spec hL D hc hd hdL hun hkn hf with ⟨σ, hcσ, -⟩ | ⟨-, hxu⟩
        · exact absurd (GTerm.func.inj hcσ).1 hCu
        · have hUe : ((Bp.union (deductionM op i u C n j h hi e)).union
              (Extracting.atTests (carrier hL D hc hd) d)).inT e = true := by
            simp [TheoryDeduction.union, TheoryDeduction.unionInT, hBpe]
          have hed : e ≠ d := fun h' => by rw [h', hdBp] at hBpe; cases hBpe
          have hen : (carrier hL D hc hd).normTerm (.func e []) = .func e [] := by
            rw [normTerm_layer hL D hc hd (isOpaque_of_lookup he) (by simp), top_kept he]
          simp only [groupRoute, hCu.symm, huo, hui, ↓reduceIte]
          refine ⟨hUe, hed, by simp [he0], fun p hp => absurd hp List.not_mem_nil, ?_⟩
          rw [hM.one, hxu]
          simpa using hen
      · -- `C`
        obtain ⟨hj', hv⟩ := route_C hL D hc hd hM hdL hclash hxj hlin hpsn hj hCo hCi hCu
          (hlen.trans hCn) hn hkn hn' hf
        simp only [groupRoute, ↓reduceIte]
        refine ⟨hj', ?_⟩
        simpa [Extracting.Part.value, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          using hv
    · -- another slice's normal application lands on its layer, where the rule does not fire
      exfalso
      rw [Bool.not_eq_true] at hgm
      have hgp : Bp.inT g = true := by
        simpa [TheoryDeduction.union, TheoryDeduction.unionInT, deductionM, hgm] using hgB
      have hBn' : Bp.normalApp g gargs = true := by
        simpa [TheoryDeduction.union, TheoryDeduction.dispatch, hgp] using hBn
      have hon := hBpOn g gargs hgp hlen hn hBn'
      rcases fires2_spec hL D hc hd hdL hcn hkn hf with ⟨σ, hcσ, -⟩ | ⟨hcu, -⟩
      · rw [← hcσ] at hon
        have := hBpM C hon
        simp [mergedSymbols] at this
      · rw [hcu] at hon
        have := hBpM u hon
        simp [mergedSymbols, groupSymbols] at this

end Laws

end Tamalean.Metatheory.Theories.SymbolNormalizer
