module

public import Tamalean.Metatheory.Theories.PerSymbol.Parts

/-!
# A table inside another

`P` has the table `P₁` inside it (`Sub P₁ P`) when `P` has `P₁`'s entries at `P₁`'s symbols.
`P₁` is closed (`closedB`, decided by the kernel per table) when every symbol at which its entries'
normalization reads the table is one of its own: a merge's symbols, a group's inverse, an
inverse's product.  Then `P` normalizes `P₁`'s symbols as `P₁` does (`top_sub`), and `P₁`'s laws
hold in `P`, for `P`'s layer (`symbolLaws_sub`, `agree_sub`): a normal form moves up through
`top_sub`, a layer atom to the larger layer (`mem_layerAtoms_split`), and a canonical result
because its own layer atoms are canonical subterms of the arguments (`canon_lift`).

So a carrier that normalizes `P`'s symbols by `P` has the layer-atom law of `P₁` from `P₁`'s own
laws, whatever its entries (`TableCarrier.subLayer`).  Nothing is proved per pair of tables.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## Where an entry reads the table -/

/-- The symbols at which a merge normalizes its results. -/
def mergeReads : MergeForm TSig → List TSig.FunSym
  | .linear g _ _ h _ => [g, h]
  | .rule R => patSymbols R.result
  | .cancel | .fn _ => []

/-- **The symbols at which an entry's normalization reads the table**: its merge's, a group's
inverse, which a merge over the group reads, and an inverse's product. -/
def reads : SymbolNorm TSig → List TSig.FunSym
  | .ac _ m => (m.map mergeReads).getD []
  | .group i _ m => i :: (m.map mergeReads).getD []
  | .inverse m _ => [m]
  | _ => []

/-- **A closed table**: every symbol its entries read is one of its own. -/
def closedB (P : PerSymbol TSig) : Bool :=
  P.entries.all fun e => (reads e.2).all fun g => (P.lookup g).isSome

/-- **`P` has the table `P₁` inside it**: `P₁`'s entries at `P₁`'s symbols. -/
def Sub (P₁ P : PerSymbol TSig) : Prop :=
  ∀ f k, P₁.lookup f = some k → P.lookup f = some k

theorem Sub.trans {P₁ P₂ P₃ : PerSymbol TSig} (h₁ : Sub P₁ P₂) (h₂ : Sub P₂ P₃) : Sub P₁ P₃ :=
  fun f k h => h₂ f k (h₁ f k h)

variable {P₁ P : PerSymbol TSig}

theorem reads_of_closed (hc : closedB P₁ = true) {f : TSig.FunSym} {k : SymbolNorm TSig}
    (hf : P₁.lookup f = some k) {g : TSig.FunSym} (hg : g ∈ reads k) : (P₁.lookup g).isSome :=
  List.all_eq_true.mp (List.all_eq_true.mp hc _ (mem_of_lookup hf)) g hg

/-! ## A closed table normalizes as any table that has it -/

section Congr

variable (hc : closedB P₁ = true) {look : TSig.FunSym → Option (SymbolNorm TSig)}
  {base : NormConstructor TSig}
  (hl : ∀ g, (P₁.lookup g).isSome → look g = P₁.lookup g)
  (hb : ∀ g, (P₁.lookup g).isSome → base g = P₁.baseTop g)
include hb

omit hb in
theorem evalWith_congr {base' : NormConstructor TSig} {b : Binding TSig} :
    ∀ (p : GTermPattern TSig), (∀ g ∈ patSymbols p, base g = base' g) →
      evalWith base b p = evalWith base' b p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _; rfl
  | func f ps ih =>
      intro h
      have hps : ∀ qs : List (GTermPattern TSig), (∀ q ∈ qs, q ∈ ps) →
          (∀ g ∈ patSymbolsList qs, base g = base' g) →
          evalWithList base b qs = evalWithList base' b qs := by
        intro qs
        induction qs with
        | nil => intro _ _; rfl
        | cons q qs ihq =>
            intro hq h'
            simp only [evalWithList]
            rw [ih q (hq q (by simp)) fun g hg => h' g (by simp [patSymbolsList, hg]),
              ihq (fun q' hq' => hq q' (by simp [hq'])) fun g hg => h' g (by
                simp [patSymbolsList, hg])]
      simp only [evalWith]
      rw [h f (by simp [patSymbols]), hps ps (fun _ h => h) fun g hg => h g (by
        simp [patSymbols, hg])]

/-- A merge reads the table only at its symbols. -/
theorem toMerge_congr {m : MergeForm TSig} (hm : ∀ g ∈ mergeReads m, (P₁.lookup g).isSome)
    (u : TSig.FunSym) : m.toMerge base u = m.toMerge P₁.baseTop u := by
  match m, hm with
  | .linear g n i h one, hm =>
      simp only [MergeForm.toMerge, Merge.linear, linBuild,
        hb g (hm g (by simp [mergeReads])), hb h (hm h (by simp [mergeReads]))]
  | .rule R, hm =>
      have hR : ∀ b, evalWith base b R.result = evalWith P₁.baseTop b R.result := fun _ =>
        evalWith_congr R.result fun g hg => hb g (hm g hg)
      simp only [MergeForm.toMerge, MergeRule.toMerge]
      congr 1
      funext g f
      simp only [MergeRule.combine, hR]
  | .cancel, _ | .fn _, _ => rfl

include hc hl in
/-- So does its negation, at the inverse of its group, which the group's entry names. -/
theorem neg_congr {m : MergeForm TSig} (hm : ∀ g ∈ mergeReads m, (P₁.lookup g).isSome)
    (u : TSig.FunSym) :
    m.neg (SymbolNorm.invOf look) base u = m.neg (SymbolNorm.invOf P₁.lookup) P₁.baseTop u := by
  match m, hm with
  | .linear g n i h one, hm =>
      have hh := hm h (by simp [mergeReads])
      funext t
      simp only [MergeForm.neg, SymbolNorm.invOf, hl h hh]
      split
      · next k v hi hsplit hinv =>
          have hhi : (P₁.lookup hi).isSome := by
            split at hinv
            · next i' u' m' hlh =>
                cases hinv
                exact reads_of_closed hc hlh (by simp [reads])
            · cases hinv
          simp only [linBuild, hb g (hm g (by simp [mergeReads])), hb hi hhi]
      · rfl
  | .rule _, _ | .cancel, _ | .fn _, _ => rfl

include hc hl in
/-- **At a symbol of a closed table, the normal form reads the table only at the table's
symbols.** -/
theorem apply_congr {f : TSig.FunSym} {k : SymbolNorm TSig} (hf : P₁.lookup f = some k) :
    k.apply look base f = k.apply P₁.lookup P₁.baseTop f := by
  funext args
  have hr := fun {g} (hg : g ∈ reads k) => reads_of_closed hc hf hg
  match k, args with
  | .ac u (some m), [a, b] =>
      simp only [SymbolNorm.apply,
        toMerge_congr hb (m := m) (fun g hg => hr (by simp [reads, hg])) u]
  | .group i u (some m), [a, b] =>
      simp only [SymbolNorm.apply,
        toMerge_congr hb (m := m) (fun g hg => hr (by simp [reads, hg])) u,
        neg_congr hc hl hb (m := m) (fun g hg => hr (by simp [reads, hg])) u]
  | .inverse m u, [a] =>
      simp only [SymbolNorm.apply, hl m (hr (by simp [reads]))]
      split
      · next i' u' mf hm =>
          have hmf : ∀ g ∈ mergeReads mf, (P₁.lookup g).isSome := fun g hg =>
            reads_of_closed hc hm (by simp [reads, hg])
          rw [toMerge_congr hb hmf u, neg_congr hc hl hb hmf u]
      · rfl
  | .kept, _ | .acOnly, _ | .root _, _ => rfl
  | .ac _ none, [] | .ac _ none, [_] | .ac _ none, [_, _] | .ac _ none, _ :: _ :: _ :: _ => rfl
  | .ac _ (some _), [] | .ac _ (some _), [_] | .ac _ (some _), _ :: _ :: _ :: _ => rfl
  | .group _ _ none, [] | .group _ _ none, [_] | .group _ _ none, [_, _]
  | .group _ _ none, _ :: _ :: _ :: _ => rfl
  | .group _ _ (some _), [] | .group _ _ (some _), [_]
  | .group _ _ (some _), _ :: _ :: _ :: _ => rfl
  | .inverse _ _, [] | .inverse _ _, _ :: _ :: _ => rfl
  | .ring _ _ _ _, [] | .ring _ _ _ _, [_] | .ring _ _ _ _, [_, _]
  | .ring _ _ _ _, _ :: _ :: _ :: _ => rfl

end Congr

section Sub

variable (hs : Sub P₁ P)
include hs

theorem baseTop_sub {f : TSig.FunSym} (hf : (P₁.lookup f).isSome) : P.baseTop f = P₁.baseTop f := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
  funext args
  rw [baseTop_of_lookup (hs f k hk), baseTop_of_lookup hk]

theorem layer_sub {g : TSig.FunSym} (hg : layer P₁ g = true) : layer P g = true :=
  have ⟨k, hk⟩ := lookup_of_layer hg
  layer_of_lookup (hs g k hk)

variable (hc : closedB P₁ = true)
include hc

/-- **`P` normalizes `P₁`'s symbols as `P₁` does.** -/
theorem top_sub {f : TSig.FunSym} {k : SymbolNorm TSig} (hf : P₁.lookup f = some k) :
    P.top f = P₁.top f := by
  funext args
  rw [top_of_lookup (hs f k hf), top_of_lookup hf]
  exact congrFun (apply_congr hc (fun g hg => by
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hg
      rw [hk', hs g k' hk']) (fun g hg => baseTop_sub hs hg) hf) args

theorem top_sub_layer {f : TSig.FunSym} (hf : layer P₁ f = true) : P.top f = P₁.top f :=
  have ⟨_, hk⟩ := lookup_of_layer hf
  top_sub hs hc hk

/-- Canonical for `P`, canonical for `P₁`. -/
theorem canon_sub {t : GTerm TSig} (ht : Canon P.top t) : Canon P₁.top t :=
  canon_mono (fun f args hfix => by
    cases hl : P₁.lookup f with
    | some k => rw [← top_sub hs hc hl]; exact hfix
    | none => exact top_of_isOpaque (isOpaque_iff.mpr hl) args) ht

/-- **Canonical for `P₁`, with layer atoms canonical for `P`, canonical for `P`.** -/
theorem canon_lift : ∀ {t : GTerm TSig}, Canon P₁.top t →
    (∀ w ∈ layerAtoms (layer P₁) t, Canon P.top w) → Canon P.top t
  | .fresh _, _, _ => trivial
  | .const _, _, _ => trivial
  | .func g bs, h, hw => by
      cases hg : layer P₁ g with
      | false => exact hw _ (by rw [layerAtoms_func_out hg]; simp)
      | true =>
          obtain ⟨hbs, hfix⟩ := canon_func.mp h
          refine canon_func.mpr ⟨fun b hb => canon_lift (hbs b hb) fun w hwb =>
            hw w ((mem_layerAtoms_func_in hg).mpr ⟨b, hb, hwb⟩), ?_⟩
          rw [top_sub_layer hs hc hg]
          exact hfix

omit hc in
/-- Layer atoms from some terms' over `P₁`'s layer, from their layer atoms over `P`'s. -/
theorem atoms_sub {t : GTerm TSig} {as : List (GTerm TSig)}
    (h : ∀ v ∈ layerAtoms (layer P₁) t, ∃ a ∈ as, v ∈ layerAtoms (layer P₁) a) :
    ∀ v ∈ layerAtoms (layer P) t, ∃ a ∈ as, v ∈ layerAtoms (layer P) a := by
  intro v hv
  obtain ⟨w, hw, hvw⟩ := (mem_layerAtoms_split (fun _ => layer_sub hs) t).mp hv
  obtain ⟨a, ha, hwa⟩ := h w hw
  exact ⟨a, ha, (mem_layerAtoms_split (fun _ => layer_sub hs) a).mpr ⟨w, hwa, hvw⟩⟩

/-- A term canonical for `P₁` whose layer atoms are some canonical terms' is canonical for
`P`. -/
theorem canon_of_atoms {t : GTerm TSig} {as : List (GTerm TSig)} (ht : Canon P₁.top t)
    (has : ∀ a ∈ as, Canon P.top a)
    (h : ∀ v ∈ layerAtoms (layer P₁) t, ∃ a ∈ as, v ∈ layerAtoms (layer P₁) a) :
    Canon P.top t :=
  canon_lift hs hc ht fun v hv =>
    have ⟨a, ha, hva⟩ := h v hv
    canon_of_subterm (subterm_of_mem_layerAtoms hva) (has a ha)

/-! ## `P₁`'s laws hold in `P` -/

variable {E₁ E : Equations TSig} (hE : E₁ ⊆ E)
include hE

theorem mergeLaws_sub {M : Merge TSig} {op u : TSig.FunSym} {A : GTerm TSig → Prop}
    (hM : MergeLaws M E₁ op u (layer P₁) fun t => Canon P₁.top t ∧ A t) :
    MergeLaws M E op u (layer P) fun t => Canon P.top t ∧ A t where
  equal g f hm := (hM.equal g f hm).mono hE
  closed g f h hg hf hm hc' :=
    have hh := hM.closed g f h ⟨canon_sub hs hc hg.1, hg.2⟩ ⟨canon_sub hs hc hf.1, hf.2⟩ hm hc'
    ⟨canon_of_atoms hs hc (as := [g, f]) hh.1 (by simp [hg.1, hf.1]) fun v hv => by
      rcases hM.layer g f h hm hc' v hv with hv | hv
      · exact ⟨g, by simp, hv⟩
      · exact ⟨f, by simp, hv⟩, hh.2⟩
  key_combine g f h k hg hf :=
    hM.key_combine g f h k ⟨canon_sub hs hc hg.1, hg.2⟩ ⟨canon_sub hs hc hf.1, hf.2⟩
  comm g f hg hf := hM.comm g f ⟨canon_sub hs hc hg.1, hg.2⟩ ⟨canon_sub hs hc hf.1, hf.2⟩
  assoc a b c k ha hb hc' :=
    hM.assoc a b c k ⟨canon_sub hs hc ha.1, ha.2⟩ ⟨canon_sub hs hc hb.1, hb.2⟩
      ⟨canon_sub hs hc hc'.1, hc'.2⟩
  atom g f h hg hf := hM.atom g f h ⟨canon_sub hs hc hg.1, hg.2⟩ ⟨canon_sub hs hc hf.1, hf.2⟩
  layer g f h hm hc' v hv := by
    obtain ⟨a, ha, hva⟩ := atoms_sub hs (as := [g, f]) (fun v hv => by
      rcases hM.layer g f h hm hc' v hv with hv | hv
      · exact ⟨g, by simp, hv⟩
      · exact ⟨f, by simp, hv⟩) v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl hva
    · exact .inr hva

theorem negLaws_sub {M : Merge TSig} {neg : GTerm TSig → Option (GTerm TSig)}
    {mult inv one : TSig.FunSym} {A : GTerm TSig → Prop}
    (hN : NegLaws M neg E₁ mult inv one (layer P₁) fun t => Canon P₁.top t ∧ A t) :
    NegLaws M neg E mult inv one (layer P) fun t => Canon P.top t ∧ A t where
  equal g hg := (hN.equal g hg).mono hE
  cancel g hg hk :=
    have ⟨h, hn, hh, hkey, hcomb⟩ := hN.cancel g ⟨canon_sub hs hc hg.1, hg.2⟩ hk
    ⟨h, hn, ⟨canon_of_atoms hs hc (as := [g]) hh.1 (by simp [hg.1]) fun v hv =>
      ⟨g, by simp, hN.layer g h hn v hv⟩, hh.2⟩, hkey, hcomb⟩
  layer g h hn v hv := by
    obtain ⟨a, ha, hva⟩ := atoms_sub hs (as := [g]) (fun v hv =>
      ⟨g, by simp, hN.layer g h hn v hv⟩) v hv
    rw [List.mem_singleton.mp ha] at hva
    exact hva

theorem rootLaws_sub {f : TSig.FunSym} {r : List (GTerm TSig) → Option (GTerm TSig)}
    (hR : RootLaws P₁ E₁ f r) : RootLaws P E f r where
  equal args t hr := (hR.equal args t hr).mono hE
  normal args t hargs hr :=
    canon_of_atoms hs hc (hR.normal args t (fun a ha => canon_sub hs hc (hargs a ha)) hr) hargs
      (hR.layer args t hr)
  layer args t hr := atoms_sub hs (hR.layer args t hr)

/-- **A symbol of `P₁` has its laws in `P`.** -/
theorem symbolLaws_sub {f : TSig.FunSym} {k : SymbolNorm TSig} (hf : P₁.lookup f = some k)
    (h : SymbolLaws P₁ E₁ f k) : SymbolLaws P E f k := by
  have hr := fun {g} (hg : g ∈ reads k) => reads_of_closed hc hf hg
  have hl : ∀ g, (P₁.lookup g).isSome → P.lookup g = P₁.lookup g := fun g hg => by
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hg
    rw [hk', hs g k' hk']
  have hb : ∀ g, (P₁.lookup g).isSome → P.baseTop g = P₁.baseTop g := fun g hg =>
    baseTop_sub hs hg
  have hm : ∀ {u : TSig.FunSym} {m : Option (MergeForm TSig)},
      (∀ g ∈ (m.map mergeReads).getD [], (P₁.lookup g).isSome) →
      acMerge P u m = acMerge P₁ u m ∧ groupNeg P u m = groupNeg P₁ u m := by
    intro u m hrm
    cases m with
    | none => exact ⟨rfl, rfl⟩
    | some m =>
        exact ⟨by simp only [acMerge, Option.map_some, Option.getD_some,
            toMerge_congr hb (m := m) hrm u],
          by simp only [groupNeg, Option.map_some, Option.getD_some,
            neg_congr hc hl hb (m := m) hrm u]⟩
  match k, h with
  | .kept, _ | .acOnly, _ => trivial
  | .ac u m, ⟨⟨hu, hlu⟩, heq, hM⟩ =>
      refine ⟨⟨?_, layer_sub hs hlu⟩, hE heq, ?_⟩
      · rw [top_sub_layer hs hc hlu]; exact hu
      · rw [(hm fun g hg => hr hg).1]
        exact mergeLaws_sub hs hc hE hM
  | .group i u m, ⟨hi, hu, heqs, hM, hN⟩ =>
      have hm' := hm (u := u) (m := m) fun g hg => hr (List.mem_cons_of_mem _ hg)
      refine ⟨hs _ _ hi, hs _ _ hu, fun e he => hE (heqs e he), ?_, ?_⟩
      · rw [hm'.1]; exact mergeLaws_sub hs hc hE hM
      · rw [hm'.1, hm'.2]; exact negLaws_sub hs hc hE hN
  | .inverse m u, ⟨mg, hmg⟩ => exact ⟨mg, hs _ _ hmg⟩
  | .ring a n z o, ⟨ha, ho, hnd, har, heqs⟩ =>
      exact ⟨hs _ _ ha, hs _ _ ho, hnd, har, fun e he => hE (heqs e he)⟩
  | .root r, hR => exact rootLaws_sub hs hc hE hR

omit hE in
/-- On a pattern over `P₁`'s symbols, at values canonical for `P`, `P` normalizes as `P₁`. -/
theorem norm_sub {σ : TermValuation TSig} (hσ : ∀ x, Canon P.top (σ x)) :
    ∀ {p : GTermPattern TSig}, patInTheory P₁.isOpaque p = true →
      norm P.top (p.eval σ) = norm P₁.top (p.eval σ)
  | .metaVar x, _ => by
      simp only [GTermPattern.eval_metaVar]
      rw [canon_norm_eq (hσ x), canon_norm_eq (canon_sub hs hc (hσ x))]
  | .fresh _, h | .const _, h => by simp [patInTheory] at h
  | .func f ps, h => by
      simp only [patInTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨hf, hps⟩ := h
      simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
      rw [top_sub_layer hs hc (by simp [layer, hf])]
      congr 1
      exact List.map_congr_left fun p hp => norm_sub hσ (patInTheoryList_iff.mp hps p hp)

omit hE in
/-- **A rule of `P₁` agrees in `P`.** -/
theorem agree_sub {rules : Equations TSig} (h₁ : Laws P₁ E₁ rules) {e} (he : e ∈ rules)
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
  have heE : e ∈ E₁ := (h₁.equations e).mpr (List.mem_append_right _ he)
  rw [norm_sub hs hc hσ (h₁.inTheory e heE).1, norm_sub hs hc hσ (h₁.inTheory e heE).2]
  exact h₁.rules_agree e he σ fun x => canon_sub hs hc (hσ x)

end Sub

/-! ## In a carrier -/

section Carrier

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P₁ P : PerSymbol Sig.toGTermSignature} {T : GTheory Sig}

/-- **A carrier that normalizes a table's symbols by it normalizes a closed table inside it by
that table.** -/
theorem TableCarrier.sub (hT : TableCarrier T P) (hs : Sub P₁ P) (hc : closedB P₁ = true) :
    TableCarrier T P₁ where
  normTerm_layer hf _ hargs := by
    obtain ⟨k, hk⟩ := lookup_of_layer (P := P₁) (by simpa [layer] using hf)
    rw [hT.normTerm_layer (isOpaque_of_lookup (hs _ _ hk)) hargs, top_sub hs hc hk]
  canon ha := canon_sub hs hc (hT.canon ha)

/-- **The layer-atom law of a closed table inside the carrier's**, from that table's laws. -/
theorem TableCarrier.subLayer (hT : TableCarrier T P) (hs : Sub P₁ P) (hc : closedB P₁ = true)
    {E₁ rules : Equations Sig.toGTermSignature} (h₁ : Laws P₁ E₁ rules) :
    T.LayerAtomsLaw (layer P₁) :=
  (hT.sub hs hc).layerAtomsLaw h₁

end Carrier

end Tamalean.Metatheory.Theories.PerSymbol

namespace Tamalean.Metatheory.Theories.PerSymbolTheory

open Tamalean.Engine Tamalean.Metatheory.Theories.PerSymbol

variable {Symbols : GTermSignature → Type} [T : NormalizedEquationalTheory Symbols]
  [PerSymbolTheory Symbols] {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (T.rtheory S))

/-- **The layer-atom law of a closed table inside the theory's**, for the carrier, from that
table's laws. -/
theorem subLayer {P₁ : PerSymbol Sig.toGTermSignature} (hs : Sub P₁ (table S))
    (hc : closedB P₁ = true) {E₁ rules : Equations Sig.toGTermSignature}
    (h₁ : Laws P₁ E₁ rules) : (carrier S D hd).LayerAtomsLaw (layer P₁) :=
  (tableCarrier S D hd).subLayer hs hc h₁

end Tamalean.Metatheory.Theories.PerSymbolTheory
