module

public import Tamalean.Examples.HEncMonoid.RTheory

/-!
# The laws the bridges read

* **The layer-atom law** (`top_layerAtomsClosed`): at one of the seven symbols, a layer atom of
  `top f args` (a maximal subterm headed by none of them) is a layer atom of an argument.  The
  exposure sources and the normal-construction evidence read it.
* **The swap law in local form** (`rtheory_swapAtEach`): for every normalizer `N` that is `top`
  at the seven symbols, and every map `β` that commutes with them, `M = N ∘ β` commutes with
  `top` on normal arguments.  `M` is `top` at the seven symbols (`M_func`), so it adds plaintexts
  (`M_mulN`: a normal plaintext sum is determined by its atoms up to order) and ciphertexts
  (`M_haddTop`: a normal ciphertext sum is determined by what its factors add up to, and `M`
  sends two ciphertexts under one key to two under one key).  The bridge from the textbook
  attacker reads it.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted Tamalean.Engine.Normalization
  Tamalean.Metatheory.Normalization Tamalean.Metatheory.Theories
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} {S : Symbols TSig}

/-! ## The layer-atom law -/

section Layer

/-- The seven symbols, the heads at which `rtheory` is not argument-wise. -/
abbrev heLayer (S : Symbols TSig) : TSig.FunSym → Bool := fun f => !opaqueGate S f

/-- The layer atoms of a term. -/
abbrev heAtoms (S : Symbols TSig) : GTerm TSig → List (GTerm TSig) := layerAtoms (heLayer S)

private theorem layer_of_gate {f : TSig.FunSym} (h : opaqueGate S f = false) :
    heLayer S f = true := by simp [heLayer, h]

theorem heAtoms_rebuild {op : TSig.FunSym} (hop : opaqueGate S op = false) :
    ∀ (es : List (GTerm TSig)) (base u : GTerm TSig),
      u ∈ heAtoms S (Spine.rebuild op base es) →
        u ∈ heAtoms S base ∨ ∃ e ∈ es, u ∈ heAtoms S e
  | [], base, u, h => Or.inl (by simpa using h)
  | e :: es, base, u, h => by
      rw [Spine.rebuild_cons] at h
      rcases heAtoms_rebuild hop es _ u h with h' | ⟨e', he', hu⟩
      · obtain ⟨a, ha, hu⟩ := (mem_layerAtoms_func_in (layer_of_gate hop)).mp h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr ⟨a, by simp, hu⟩
      · exact Or.inr ⟨e', by simp [he'], hu⟩

/-- The atoms of an encoding are the atoms of its elements. -/
theorem heAtoms_encode {op un : TSig.FunSym} (hop : opaqueGate S op = false)
    (hun : opaqueGate S un = false) (l : List (GTerm TSig)) (u : GTerm TSig)
    (h : u ∈ heAtoms S (encode op un l)) : ∃ e ∈ l, u ∈ heAtoms S e := by
  match l with
  | [] =>
      simp only [encode, Tamalean.Engine.Theories.Xor.zeroT, heAtoms] at h
      rw [layerAtoms_func_in (layer_of_gate hun)] at h
      simp at h
  | c :: cs =>
      simp only [encode] at h
      rcases heAtoms_rebuild hop cs c u h with h' | ⟨e, he, hu⟩
      · exact ⟨c, by simp, h'⟩
      · exact ⟨e, by simp [he], hu⟩

/-- An element's atoms are atoms of the term it was flattened from. -/
theorem heAtoms_of_mem_xflat {op un : TSig.FunSym} (hop : opaqueGate S op = false) :
    ∀ (t : GTerm TSig) {e u : GTerm TSig},
      e ∈ xflat op un t → u ∈ heAtoms S e → u ∈ heAtoms S t := by
  intro t
  induction t using ACU.atomInduction (op := op) (u := un) with
  | fresh n => intro e u he hu; rw [ACU.xflat_atom (ACU.isAtom_fresh n)] at he
               simp at he; subst he; exact hu
  | const s => intro e u he hu; rw [ACU.xflat_atom (ACU.isAtom_const s)] at he
               simp at he; subst he; exact hu
  | unit => intro e u he; rw [ACU.xflat_unit] at he; simp at he
  | other f args _ hat =>
      intro e u he hu
      rw [ACU.xflat_atom hat, List.mem_singleton] at he
      subst he; exact hu
  | app a b iha ihb =>
      intro e u he hu
      rw [ACU.xflat_app] at he
      rw [mem_layerAtoms_func_in (layer_of_gate hop)]
      rcases List.mem_append.mp he with h | h
      · exact ⟨a, by simp, iha h hu⟩
      · exact ⟨b, by simp, ihb h hu⟩

theorem heAtoms_mulN {a b u : GTerm TSig} (h : u ∈ heAtoms S (mulN S.padd S.pzero a b)) :
    u ∈ heAtoms S a ∨ u ∈ heAtoms S b := by
  obtain ⟨e, he, hu⟩ := heAtoms_encode gate_padd gate_pzero _ u h
  have he' : e ∈ xflat S.padd S.pzero a ++ xflat S.padd S.pzero b := by
    rcases mem_insertAll.mp he with h' | h'
    · exact h'
    · simp at h'
  rcases List.mem_append.mp he' with h' | h'
  · exact Or.inl (heAtoms_of_mem_xflat gate_padd a h' hu)
  · exact Or.inr (heAtoms_of_mem_xflat gate_padd b h' hu)

private theorem heAtoms_merge {g f h u : GTerm TSig} (hm : merge S g f = some h)
    (hu : u ∈ heAtoms S h) : u ∈ heAtoms S g ∨ u ∈ heAtoms S f := by
  obtain ⟨m, m', k, rfl, rfl, rfl⟩ := (merge_eq_some S).mp hm
  have hl := layer_of_gate (S := S) gate_henc
  obtain ⟨c, hc, huc⟩ := (mem_layerAtoms_func_in hl).mp hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rcases heAtoms_mulN huc with h' | h'
    · exact Or.inl ((mem_layerAtoms_func_in hl).mpr ⟨m, by simp, h'⟩)
    · exact Or.inr ((mem_layerAtoms_func_in hl).mpr ⟨m', by simp, h'⟩)
  · exact Or.inl ((mem_layerAtoms_func_in hl).mpr
      ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), huc⟩)

private theorem heAtoms_ins {f u : GTerm TSig} : ∀ {L : List (GTerm TSig)} {v : GTerm TSig},
    v ∈ ins S f L → u ∈ heAtoms S v → u ∈ heAtoms S f ∨ ∃ w ∈ L, u ∈ heAtoms S w
  | [], v, hv, hu => by
      rw [ins, List.mem_singleton] at hv; subst hv; exact Or.inl hu
  | g :: gs, v, hv, hu => by
      unfold ins at hv
      cases hm : merge S g f with
      | some h =>
          rw [hm] at hv
          rcases List.mem_cons.mp hv with rfl | hv
          · rcases heAtoms_merge hm hu with h' | h'
            · exact Or.inr ⟨g, by simp, h'⟩
            · exact Or.inl h'
          · exact Or.inr ⟨v, List.mem_cons_of_mem g hv, hu⟩
      | none =>
          rw [hm] at hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inr ⟨_, by simp, hu⟩
          · rcases heAtoms_ins hv hu with h | ⟨w, hw, h⟩
            · exact Or.inl h
            · exact Or.inr ⟨w, List.mem_cons_of_mem g hw, h⟩

private theorem heAtoms_foldr {u : GTerm TSig} (L : List (GTerm TSig)) :
    ∀ {M : List (GTerm TSig)} {v : GTerm TSig}, v ∈ M.foldr (ins S) L → u ∈ heAtoms S v →
      (∃ w ∈ L, u ∈ heAtoms S w) ∨ ∃ w ∈ M, u ∈ heAtoms S w
  | [], v, hv, hu => Or.inl ⟨v, hv, hu⟩
  | m :: ms, v, hv, hu => by
      rw [List.foldr_cons] at hv
      rcases heAtoms_ins hv hu with h | ⟨w, hw, h⟩
      · exact Or.inr ⟨m, by simp, h⟩
      · rcases heAtoms_foldr L hw h with h' | ⟨w', hw', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨w', List.mem_cons_of_mem m hw', h'⟩

theorem heAtoms_haddTop {a b u : GTerm TSig} (h : u ∈ heAtoms S (haddTop S a b)) :
    u ∈ heAtoms S a ∨ u ∈ heAtoms S b := by
  obtain ⟨e, he, hu⟩ := heAtoms_encode gate_hadd gate_hunit _ u h
  have he' : e ∈ (xflat S.hadd S.hunit b).foldr (ins S) (xflat S.hadd S.hunit a) := by
    rcases mem_insertAll.mp he with h' | h'
    · exact h'
    · simp at h'
  rcases heAtoms_foldr _ he' hu with ⟨w, hw, h'⟩ | ⟨w, hw, h'⟩
  · exact Or.inl (heAtoms_of_mem_xflat gate_hadd a hw h')
  · exact Or.inr (heAtoms_of_mem_xflat gate_hadd b hw h')

theorem heAtoms_hdecTop {c s u : GTerm TSig} (h : u ∈ heAtoms S (hdecTop S c s)) :
    u ∈ heAtoms S c ∨ u ∈ heAtoms S s := by
  rcases hdecTop_cases S c s with ⟨m, rfl, he⟩ | ⟨-, he⟩
  · rw [he] at h
    exact Or.inl ((mem_layerAtoms_func_in (layer_of_gate gate_henc)).mpr ⟨m, by simp, h⟩)
  · rw [he] at h
    obtain ⟨a, ha, hu⟩ := (mem_layerAtoms_func_in (layer_of_gate gate_hdec)).mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu

variable (S)

/-- **The layer-atom law of `top`.** -/
theorem top_layerAtomsClosed : LayerAtomsClosed (heLayer S) (top S) := by
  intro f hf args u hu
  by_cases h : (f = S.padd ∨ f = S.hadd ∨ f = S.hdec) ∧ args.length = 2
  · obtain ⟨hf', hl⟩ := h
    match args, hl with
    | [a, b], _ =>
        have key : u ∈ heAtoms S a ∨ u ∈ heAtoms S b → ∃ c ∈ [a, b], u ∈ heAtoms S c :=
          fun h => h.elim (fun h => ⟨a, by simp, h⟩) (fun h => ⟨b, by simp, h⟩)
        rcases hf' with rfl | rfl | rfl
        · rw [top_padd] at hu; exact key (heAtoms_mulN hu)
        · rw [top_hadd] at hu; exact key (heAtoms_haddTop hu)
        · rw [top_hdec] at hu; exact key (heAtoms_hdecTop hu)
  · rw [top_id S f args h] at hu
    exact (mem_layerAtoms_func_in hf).mp hu

/-- The law, read at the rewrite theory. -/
theorem rtheory_layerAtomsClosed :
    LayerAtomsClosed (fun f => !(rtheory S).isOpaque f) (rtheory S).top :=
  top_layerAtomsClosed S

end Layer

/-! ## The swap law -/

private theorem perm_count {l l' : List (GTerm TSig)}
    (h : ∀ v, l.count v = l'.count v) : l.Perm l' := List.perm_iff_count.mpr h

section Swap

variable (S) {N : GTerm TSig → GTerm TSig} (hN : ∀ t, Canon (top S) (N t))
  (hT : ∀ g, opaqueGate S g = false → ∀ args, N (.func g args) = top S g (args.map N))
  {β : GTerm TSig → GTerm TSig}
  (hβ : ∀ g, opaqueGate S g = false → ∀ args, β (.func g args) = .func g (args.map β))

include hT hβ

/-- `N ∘ β` at one of the seven symbols is `top`. -/
theorem M_func {g : TSig.FunSym} (hg : opaqueGate S g = false) (ts : List (GTerm TSig)) :
    N (β (.func g ts)) = top S g (ts.map fun t => N (β t)) := by
  rw [hβ g hg, hT g hg, List.map_map]
  rfl

/-! ### Plaintexts -/

omit hT hβ in
/-- Canonical plaintext sums with the same atoms up to order are equal. -/
theorem P_eq {x y : GTerm TSig} (hx : Canon (top S) x) (hy : Canon (top S) y)
    (h : (xflat S.padd S.pzero x).Perm (xflat S.padd S.pzero y)) : x = y := by
  rw [← encode_xflat_padd S x hx, ← encode_xflat_padd S y hy,
    sorted_eq_of_perm (canon_xflat_padd S x hx).1 (canon_xflat_padd S y hy).1 h]

theorem M_encode_padd : ∀ L : List (GTerm TSig),
    (xflat S.padd S.pzero (N (β (encode S.padd S.pzero L)))).Perm
      (L.flatMap fun c => xflat S.padd S.pzero (N (β c)))
  | [] => by
      show (xflat S.padd S.pzero (N (β (.func S.pzero [])))).Perm []
      rw [M_func S hT hβ gate_pzero, List.map_nil, top_nil, ACU.xflat_unit]
  | c :: cs => by
      show (xflat S.padd S.pzero (N (β (Spine.rebuild S.padd c cs)))).Perm _
      induction cs using Spine.snocRec with
      | nil => simp
      | snoc cs e ih =>
          rw [Spine.rebuild_append_one, M_func S hT hβ gate_padd, List.map_cons, List.map_cons,
            List.map_nil, top_padd, DHMonoid.xflat_mulN]
          refine (perm_insertAll_nil _).trans ?_
          rw [← List.cons_append, List.flatMap_append]
          exact ih.append (by simp)

include hN in
/-- **`N ∘ β` adds plaintexts.** -/
theorem M_mulN {a b : GTerm TSig} (ha : Canon (top S) a) (hb : Canon (top S) b) :
    N (β (mulN S.padd S.pzero a b)) = mulN S.padd S.pzero (N (β a)) (N (β b)) := by
  refine P_eq S (hN _) (canon_mulN S (hN _) (hN _)) ?_
  refine (M_encode_padd S hT hβ _).trans ?_
  rw [DHMonoid.xflat_mulN]
  refine (((perm_insertAll_nil _).flatMap_right _).trans ?_).trans (perm_insertAll_nil _).symm
  rw [List.flatMap_append]
  refine List.Perm.append ?_ ?_
  · refine (M_encode_padd S hT hβ _).symm.trans ?_
    rw [encode_xflat_padd S a ha]
  · refine (M_encode_padd S hT hβ _).symm.trans ?_
    rw [encode_xflat_padd S b hb]

/-! ### Ciphertexts -/

omit hT hβ in
/-- Canonical ciphertext sums whose factors add up to the same are equal. -/
theorem C_eq {x y : GTerm TSig} (hx : Canon (top S) x) (hy : Canon (top S) y)
    (h : DenEq S (xflat S.hadd S.hunit x) (xflat S.hadd S.hunit y)) : x = y := by
  have hx' := canon_xflat_hadd S x hx
  have hy' := canon_xflat_hadd S y hy
  rw [← encode_xflat_hadd S x hx, ← encode_xflat_hadd S y hy,
    eq_of_denEq S hx'.1 hy'.1 hx'.2.2 hy'.2.2 h]

omit hT hβ in
theorem denEq_haddTop (a b : GTerm TSig) :
    DenEq S (xflat S.hadd S.hunit (haddTop S a b))
      (xflat S.hadd S.hunit a ++ xflat S.hadd S.hunit b) := by
  rw [xflat_haddTop]
  exact (DenEq.of_perm (perm_insertAll_nil _)).trans (denEq_foldr S _ _)

theorem M_encode_hadd : ∀ L : List (GTerm TSig),
    DenEq S (xflat S.hadd S.hunit (N (β (encode S.hadd S.hunit L))))
      (L.flatMap fun c => xflat S.hadd S.hunit (N (β c)))
  | [] => by
      show DenEq S (xflat S.hadd S.hunit (N (β (.func S.hunit [])))) []
      rw [M_func S hT hβ gate_hunit, List.map_nil, top_nil, ACU.xflat_unit]
      exact DenEq.refl _
  | c :: cs => by
      show DenEq S (xflat S.hadd S.hunit (N (β (Spine.rebuild S.hadd c cs)))) _
      induction cs using Spine.snocRec with
      | nil => simpa using DenEq.refl _
      | snoc cs e ih =>
          rw [Spine.rebuild_append_one, M_func S hT hβ gate_hadd, List.map_cons, List.map_cons,
            List.map_nil, top_hadd]
          refine (denEq_haddTop S _ _).trans ?_
          rw [← List.cons_append, List.flatMap_append]
          exact DenEq.append ih (by simpa using DenEq.refl _)

/-- What a list of factors adds up to after `N ∘ β`. -/
abbrev Φ (L : List (GTerm TSig)) : List (GTerm TSig) :=
  L.flatMap fun c => xflat S.hadd S.hunit (N (β c))

include hN in
/-- `N ∘ β` sends a merge to a merge. -/
theorem Φ_merge {g f h : GTerm TSig} (hg : Canon (top S) g) (hf : Canon (top S) f)
    (hm : merge S g f = some h) : DenEq S (Φ S (N := N) (β := β) [h]) (Φ S (N := N) (β := β) [g, f]) := by
  obtain ⟨m, m', k, rfl, rfl, rfl⟩ := (merge_eq_some S).mp hm
  have hmc := canon_args hg m (by simp)
  have hmc' := canon_args hf m' (by simp)
  simp only [Φ, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [M_func S hT hβ gate_henc, M_func S hT hβ gate_henc, M_func S hT hβ gate_henc]
  simp only [List.map_cons, List.map_nil, top_henc]
  rw [M_mulN S hN hT hβ hmc hmc', ACU.xflat_atom (isAtom_henc S _ _),
    ACU.xflat_atom (isAtom_henc S _ _), ACU.xflat_atom (isAtom_henc S _ _)]
  have hins : ins S (.func S.henc [N (β m'), N (β k)]) [.func S.henc [N (β m), N (β k)]] =
      [.func S.henc [mulN S.padd S.pzero (N (β m)) (N (β m')), N (β k)]] := by
    simp [ins, merge]
  rw [← hins]
  exact denEq_ins S _ _

include hN in
theorem Φ_ins {f : GTerm TSig} (hf : Canon (top S) f) {R : List (GTerm TSig)}
    (hR : ∀ v ∈ R, Canon (top S) v) :
    DenEq S (Φ S (N := N) (β := β) (ins S f R)) (Φ S (N := N) (β := β) (R ++ [f])) := by
  rcases ins_cases S f R with ⟨l₁, g, l₂, h, rfl, -, hm, hi⟩ | ⟨-, hi⟩
  · rw [hi]
    have hg := hR g (by simp)
    have key := Φ_merge S hN hT hβ hg hf hm
    simp only [Φ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at key ⊢
    refine (DenEq.append (DenEq.refl _) (DenEq.append key (DenEq.refl _))).trans
      (DenEq.of_perm (perm_count fun v => ?_))
    simp only [List.count_append]
    omega
  · rw [hi]; exact DenEq.refl _

include hN in
theorem Φ_foldr {R : List (GTerm TSig)} (hR : ∀ v ∈ R, Canon (top S) v) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, Canon (top S) v) →
      DenEq S (Φ S (N := N) (β := β) (L.foldr (ins S) R)) (Φ S (N := N) (β := β) (R ++ L))
  | [], _ => by simpa using DenEq.refl _
  | b :: L, hL => by
      rw [List.foldr_cons]
      have hc : ∀ v ∈ L.foldr (ins S) R, Canon (top S) v :=
        forall_foldr_ins S (P := Canon (top S)) (fun _ _ _ hg hf hm => canon_merge S hg hf hm)
          hR (fun v hv => hL v (by simp [hv]))
      refine (Φ_ins S hN hT hβ (hL b (by simp)) hc).trans ?_
      have ih := Φ_foldr hR (L := L) (fun v hv => hL v (by simp [hv]))
      simp only [Φ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at ih ⊢
      refine (DenEq.append ih (DenEq.refl _)).trans (DenEq.of_perm (perm_count fun v => ?_))
      simp only [List.count_append]
      omega

include hN in
/-- **`N ∘ β` adds ciphertexts.** -/
theorem M_haddTop {a b : GTerm TSig} (ha : Canon (top S) a) (hb : Canon (top S) b) :
    N (β (haddTop S a b)) = haddTop S (N (β a)) (N (β b)) := by
  have hxa := canon_xflat_hadd S a ha
  have hxb := canon_xflat_hadd S b hb
  refine C_eq S (hN _) (canon_haddTop S (hN _) (hN _)) ?_
  refine (M_encode_hadd S hT hβ _).trans ?_
  refine (DenEq.of_perm ((perm_insertAll_nil _).flatMap_right _)).trans ?_
  refine (Φ_foldr S hN hT hβ hxa.2.1 hxb.2.1).trans ?_
  refine DenEq.trans ?_ (denEq_haddTop S _ _).symm
  simp only [List.flatMap_append]
  refine DenEq.append ?_ ?_
  · refine (M_encode_hadd S hT hβ _).symm.trans ?_
    rw [encode_xflat_hadd S a ha]; exact DenEq.refl _
  · refine (M_encode_hadd S hT hβ _).symm.trans ?_
    rw [encode_xflat_hadd S b hb]; exact DenEq.refl _

/-! ### Decryption -/

omit hN in
/-- **`N ∘ β` decrypts.** -/
theorem M_hdecTop (c s : GTerm TSig) :
    N (β (hdecTop S c s)) = hdecTop S (N (β c)) (N (β s)) := by
  rcases hdecTop_cases S c s with ⟨m, rfl, he⟩ | ⟨-, he⟩
  · rw [he, M_func S hT hβ gate_henc]
    simp only [List.map_cons, List.map_nil, top_henc]
    rw [M_func S hT hβ gate_pk]
    simp only [List.map_cons, List.map_nil, top_pk, hdecTop_henc]
  · rw [he, M_func S hT hβ gate_hdec]
    simp only [List.map_cons, List.map_nil, top_hdec]

include hN in
/-- **`N ∘ β` commutes with `top`** at the seven symbols, on canonical arguments. -/
theorem M_top {f : TSig.FunSym} (hf : opaqueGate S f = false) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, Canon (top S) a) :
    N (β (top S f args)) = top S f (args.map fun t => N (β t)) := by
  by_cases h : (f = S.padd ∨ f = S.hadd ∨ f = S.hdec) ∧ args.length = 2
  · obtain ⟨hf', hl⟩ := h
    match args, hl, hargs with
    | [a, b], _, hargs =>
        have ha := hargs a (by simp)
        have hb := hargs b (by simp)
        simp only [List.map_cons, List.map_nil]
        rcases hf' with rfl | rfl | rfl
        · rw [top_padd, top_padd]; exact M_mulN S hN hT hβ ha hb
        · rw [top_hadd, top_hadd]; exact M_haddTop S hN hT hβ ha hb
        · rw [top_hdec, top_hdec]; exact M_hdecTop S hT hβ a b
  · rw [top_id S f args h]
    exact M_func S hT hβ hf args

end Swap

variable (S)

/-- **The swap law in local form at each of the seven symbols.** -/
theorem rtheory_swapAtEach : (rtheory S).SwapAtEach := by
  intro f hf
  left
  intro N hN hT _ β hβ args hargs
  change ∀ t, Canon (top S) (N t) at hN
  change ∀ g, opaqueGate S g = false → ∀ args, N (.func g args) = top S g (args.map N) at hT
  change ∀ g, opaqueGate S g = false → ∀ args, β (.func g args) = .func g (args.map β) at hβ
  change opaqueGate S f = false at hf
  have hmap : args.map N = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  rw [hT f hf, hmap, hT f hf, List.map_map]
  exact M_top S hN hT hβ hf args fun a ha => hargs a ha ▸ hN a

end Tamalean.Examples.HEncMonoid.HEnc
