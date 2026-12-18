module

public import Tamalean.Metatheory.Theories.PerSymbol.Laws
public import Tamalean.Metatheory.Theories.NormalizedEquationalTheory
public import Tamalean.Metatheory.Theory.JoinSound

/-!
# A theory described per symbol, as a rewrite theory with its laws

From `PerSymbol.Laws` alone: `PerSymbol.top` is canonical on canonical arguments
(`topCanon`), certified (`cert`), has the layer-atom law (`layerAtomsClosed`) and is composable
(`composable`), so it has the swap law (`RTheory.Composable.swapAtEach`).  `PerSymbol.rtheory` is
the rewrite theory, whose kept symbols keep their arguments (`RTheory.keepsArgs`: the search
splits an equation of two of their applications), and `NormalizedEquationalTheory.ofPerSymbol`
the theory the frontend reads.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.PerSymbol

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} {P : PerSymbol TSig} {E : Equations TSig}
  {rules : Equations TSig} (h : Laws P E rules)

/-! ## An AC symbol -/

section AC

variable {f u : TSig.FunSym} {m : Option (Merge TSig)} (hf : (f, .ac u m) ∈ P.entries)

include h hf

theorem ac_unit : P.top u [] = .func u [] :=
  top_kept (h.symbols f _ hf).1 []

theorem ac_top (a b : GTerm TSig) : P.top f [a, b] = (acMerge m).sum f u a b :=
  top_ac (lookup_of_mem hf) a b

theorem ac_merge : MergeLaws (acMerge m) E f u (layer P) := (h.symbols f _ hf).2.2.1

theorem ac_canon : ∀ g g' k, Canon P.top g → Canon P.top g' → Mergeable (acMerge m) g g' →
    (acMerge m).combine g g' = some k → Canon P.top k :=
  (h.symbols f _ hf).2.2.2

theorem ac_hasACU : ACU.HasACU E f u where
  ac e he := by
    rw [h.equations]
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨f⟩, ?_, he⟩)
    exact List.mem_filterMap.mpr ⟨(f, .ac u m), hf, rfl⟩
  unit := (h.symbols f _ hf).2.1

theorem canon_ac_top {a b : GTerm TSig} (ha : Canon P.top a) (hb : Canon P.top b) :
    Canon P.top (P.top f [a, b]) := by
  rw [ac_top h hf]
  exact canon_sum (ac_top h hf) (ac_unit h hf) (ac_merge h hf) (ac_canon h hf) ha hb

end AC

/-- An AC entry, from an AC declaration of the theory. -/
theorem acDecl_entry {d : AC.SpineDecl TSig} (hd : d ∈ P.acDecls) :
    ∃ u m, (d.head, SymbolNorm.ac u m) ∈ P.entries := by
  obtain ⟨⟨f, k⟩, hk, he⟩ := List.mem_filterMap.mp hd
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp he
  cases k with
  | ac u' m => exact ⟨u', m, hk⟩
  | kept => cases hu
  | root _ => cases hu

/-! ## Canonical -/

include h in
/-- **`top` maps canonical arguments to canonical results.** -/
theorem topCanon : TopCanon P.top := by
  intro f args hargs
  rw [canonList_iff] at hargs
  have hfunc : P.top f args = .func f args → Canon P.top (P.top f args) := fun he => by
    rw [he]; exact canon_func.mpr ⟨hargs, he⟩
  cases hl : P.lookup f with
  | none => exact hfunc (top_of_isOpaque (isOpaque_iff.mpr hl) args)
  | some k =>
      have hk := h.symbols f k (mem_of_lookup hl)
      cases k with
      | kept => exact hfunc (top_kept hl args)
      | ac u m =>
          by_cases hlen : args.length = 2
          · match args, hlen, hargs with
            | [a, b], _, hargs =>
                exact canon_ac_top h (mem_of_lookup hl) (hargs a (by simp)) (hargs b (by simp))
          · exact hfunc (top_ac_of_length hl hlen)
      | root r =>
          cases hr : r args with
          | none => exact hfunc (by rw [top_root hl, hr]; rfl)
          | some t => rw [top_root hl, hr]; exact hk.normal args t hargs hr

include h in
theorem canon_norm' (t : GTerm TSig) : Canon P.top (norm P.top t) := canon_norm (topCanon h) t

/-! ## Certified -/

include h in
/-- **`top` rewrites by the equations only.** -/
theorem stays_equal (f : TSig.FunSym) (args : List (GTerm TSig)) :
    EquationalEq E (.func f args) (P.top f args) := by
  cases hl : P.lookup f with
  | none => rw [top_of_isOpaque (isOpaque_iff.mpr hl)]; exact .refl _
  | some k =>
      have hk := h.symbols f k (mem_of_lookup hl)
      cases k with
      | kept => rw [top_kept hl]; exact .refl _
      | ac u m =>
          by_cases hlen : args.length = 2
          · match args, hlen with
            | [a, b], _ =>
                rw [ac_top h (mem_of_lookup hl)]
                exact eq_sum (ac_hasACU h (mem_of_lookup hl)) (ac_merge h (mem_of_lookup hl)) a b
          · rw [top_ac_of_length hl hlen]; exact .refl _
      | root r =>
          rw [top_root hl]
          cases hr : r args with
          | none => exact .refl _
          | some t => exact hk.equal args t hr

include h in
/-- **Both sides of each equation have one normal form.** -/
theorem equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ E → ∀ tv, norm P.top (lhs.eval tv) = norm P.top (rhs.eval tv) := by
  intro lhs rhs hmem tv
  have hidem : ∀ t, norm P.top (norm P.top t) = norm P.top t :=
    norm_idempotent_of_topCanon (topCanon h)
  rw [norm_eval_normTerm_valuation hidem tv lhs, norm_eval_normTerm_valuation hidem tv rhs]
  have hc : ∀ x, Canon P.top (norm P.top (tv x)) := fun x => canon_norm' h _
  rw [h.equations] at hmem
  rcases List.mem_append.mp hmem with hac | hr
  · obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp hac
    obtain ⟨u, m, hf⟩ := acDecl_entry hd
    have hop := ac_top h hf
    have hu := ac_unit h hf
    have hM := ac_merge h hf
    have hcan := ac_canon h hf
    simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
        norm_func, canon_norm_eq (hc _), hop]
    · exact sum_swap hop hu hM hcan (hc _) (hc _) (hc _)
    · exact sum_comm hop hM hcan (hc _) (hc _)
  · exact h.rules_agree _ hr _ hc

include h in
/-- **`top` is a certified normalizing constructor for the equations.** -/
theorem cert : NormalizerCert E P.top where
  stays_equal := stays_equal h
  output_normal := output_normal_of_topCanon (topCanon h)
  equations_agree := equations_agree h

/-! ## Only AC reaches the solver -/

/-- A term canonical for each declaration's one-symbol spec is canonical for the spec. -/
theorem acCanon_of_decls (A : AC.ACSpec TSig) :
    ∀ t : GTerm TSig, (∀ d ∈ A.decls, AC.Canon (AC.acSpec₁ d.head) t) → AC.Canon A t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; trivial
  | const s => intro _; trivial
  | func g args ih =>
      intro hd
      rw [AC.canon_func]
      refine ⟨fun a ha => ih a ha fun d hdm => ((AC.canon_func _ _ _).mp (hd d hdm)).1 a ha, ?_⟩
      cases hA : A.declFor g with
      | none => exact AC.acTop_id A g args (.inl hA)
      | some d =>
          have hdm := AC.declFor_mem A hA
          have hhead := AC.declFor_head A hA
          rw [Join.acTop_congr (A' := AC.acSpec₁ d.head) (by simp [hA, AC.declFor_acSpec₁, hhead])]
          exact ((AC.canon_func _ _ _).mp (hd d hdm)).2

include h in
/-- **Normal forms are AC-canonical.** -/
theorem acNormal (t : GTerm TSig) :
    norm (AC.acTop P.acSpec) (norm P.top t) = norm P.top t := by
  refine AC.canon_norm_eq _ _ (acCanon_of_decls _ _ fun d hd => ?_)
  obtain ⟨u, m, hf⟩ := acDecl_entry hd
  have hop := ac_top h hf
  have hM := ac_merge h hf
  exact (ACU.canon_ac (op := d.head) (u := u) (fun _ _ hc => canon_args hc)
    (fun t ht => (canon_xflat hop hM (ac_canon h hf) t ht).1) (encode_xflat hop hM) _
    (canon_norm' h t)).1

/-! ## The clash gates -/

theorem shapeSafe_top {f : TSig.FunSym} (hs : P.shapeSafe f = true) (args : List (GTerm TSig)) :
    P.top f args = .func f args := by
  cases hl : P.lookup f with
  | none => exact top_of_isOpaque (isOpaque_iff.mpr hl) args
  | some k =>
      have hm := mem_of_lookup hl
      cases k with
      | kept => exact top_kept hl args
      | ac u m | root r =>
          exfalso
          simp only [PerSymbol.shapeSafe, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false,
            Bool.and_eq_true, beq_iff_eq, not_and] at hs
          simpa [SymbolNorm.isKept] using hs _ hm rfl

theorem shapeSafe_of_isOpaque {f : TSig.FunSym} (h : P.isOpaque f = true) :
    P.shapeSafe f = true := by
  simp only [PerSymbol.isOpaque, PerSymbol.shapeSafe, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_false, beq_iff_eq, Bool.and_eq_true, not_and] at h ⊢
  exact fun e he hf => absurd hf (h e he)

/-- The clash gates are sound. -/
theorem gatedShape : GTermPattern.GatedShape (norm P.top) P.isOpaque P.shapeSafe where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    rw [norm_func, shapeSafe_top hf]
    simp [Spine.topShape]
  argwise f hf args := by rw [norm_func, top_of_isOpaque hf]
  opaque_shape _ hf := shapeSafe_of_isOpaque hf

/-! ## Local -/

include h in
/-- **The layer-atom law**: at a symbol of the theory, a layer atom of the result is one of an
argument. -/
theorem layerAtomsClosed : LayerAtomsClosed (layer P) P.top := by
  intro f hf args v hv
  obtain ⟨k, hl⟩ := lookup_of_layer hf
  have hk := h.symbols f k (mem_of_lookup hl)
  have hfunc : P.top f args = .func f args → ∃ a ∈ args, v ∈ layerAtoms (layer P) a :=
    fun he => (mem_layerAtoms_func_in hf).mp (he ▸ hv)
  cases k with
  | kept => exact hfunc (top_kept hl args)
  | ac u m =>
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [a, b], _ =>
            have hm := mem_of_lookup hl
            rw [ac_top h hm] at hv
            rcases layerAtoms_sum hf (layer_of_mem (mem_of_lookup (h.symbols f _ hm).1))
              (ac_merge h hm) hv with h' | h'
            · exact ⟨a, by simp, h'⟩
            · exact ⟨b, by simp, h'⟩
      · exact hfunc (top_ac_of_length hl hlen)
  | root r =>
      cases hr : r args with
      | none => exact hfunc (by rw [top_root hl, hr]; rfl)
      | some t =>
          rw [top_root hl, hr] at hv
          exact hk.layer args t hr v hv

include h in
theorem alien_subterm : ∀ f, P.isOpaque f = false → ∀ (args : List (GTerm TSig)) (v : GTerm TSig),
    v.IsSubterm (P.top f args) → (∀ g bs, v = .func g bs → P.isOpaque g = true) →
    ∃ a ∈ args, v.IsSubterm a :=
  fun f hf args v hsub hv => (layerAtomsClosed h).alien_subterm f (by simp [layer, hf]) args v hsub
    fun g bs he => by simp [layer, hv g bs he]

include h in
/-- **The weak freshness law**: a fresh name of a normal form is one of an argument's. -/
theorem fresh_occurs : NormFreshOccurs (norm P.top) := by
  intro f args n he
  rw [norm_func] at he
  cases hf : P.isOpaque f
  · obtain ⟨c, hcm, hsub⟩ := alien_subterm h f hf _ (.fresh n) (by rw [he]; exact .refl _)
      (fun _ _ heq => by cases heq)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    exact ⟨a, ha, hsub⟩
  · rw [top_of_isOpaque hf] at he
    cases he

/-! ## The rewrite theory -/

/-- A kept symbol's application is its own normal form. -/
theorem top_of_keepsArgs {P : PerSymbol TSig} {f : TSig.FunSym} (h : P.keepsArgs f = true)
    (args : List (GTerm TSig)) : P.top f args = .func f args := by
  obtain ⟨⟨g, k⟩, hm, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, hk⟩ := he
  cases k <;> simp at hk
  exact top_kept (lookup_of_mem hm) args

/-- **The theory as a rewrite theory modulo AC.** -/
def rtheory (P : PerSymbol TSig) (E rules : Equations TSig) (h : Laws P E rules) :
    RTheory TSig where
  ac := P.acSpec
  rules := rules
  top := P.top
  cert := h.equations ▸ cert h
  rules_freshFree := h.rules_freshFree
  fresh_occurs := fresh_occurs h
  acNormal := acNormal h
  subtermNormal _ _ ht hsub := isNormalized_of_subterm (topCanon h) hsub ht
  isOpaque := P.isOpaque
  shapeSafe := P.shapeSafe
  gated := gatedShape
  keepsArgs := P.keepsArgs
  keepsArgs_sound _ h := NormConstructor.keepsArgs fun args _ => top_of_keepsArgs h args
  acInTheory d hd := by
    obtain ⟨u, m, hf⟩ := acDecl_entry hd
    exact isOpaque_of_mem hf
  alienHead := true
  alienHead_sound _ := by
    intro f args hf g bs he hg
    have hf' : P.isOpaque f = false := by simpa using hf
    have hg' : P.isOpaque g = true := by simpa using hg
    rw [norm_func] at he
    obtain ⟨c, hcm, hsub⟩ := alien_subterm h f hf' _ (.func g bs) (by rw [he]; exact .refl _)
      (fun _ _ heq => by cases heq; exact hg')
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    exact ⟨a, ha, hsub⟩

theorem rtheory_equations : (rtheory P E rules h).equations = E := h.equations.symm

/-- **The theory is composable** with a model's destructor equations. -/
theorem composable : (rtheory P E rules h).Composable where
  topCanon := topCanon h
  alien_subterm := alien_subterm h
  equations_inTheory e he := h.inTheory e (rtheory_equations h ▸ he)

end Tamalean.Metatheory.Theories.PerSymbol

namespace Tamalean.Metatheory.Theories.NormalizedEquationalTheory

open PerSymbol

/-- **A theory described per symbol, with the laws the frontend reads**: the normalizer `P S`
for the equations, AC followed by `rules S`, from `PerSymbol.Laws`. -/
@[instance_reducible] def ofPerSymbol {Symbols : GTermSignature → Type} [T : EquationalTheory Symbols]
    (P : ∀ {TSig : GTermSignature}, Symbols TSig → PerSymbol TSig)
    (rules : ∀ {TSig : GTermSignature}, Symbols TSig → Equations TSig)
    (h : ∀ {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig),
      Laws (P S) (T.equations S) (rules S)) :
    NormalizedEquationalTheory Symbols where
  toEquationalTheory := T
  rtheory S := PerSymbol.rtheory (P S) _ (rules S) (h S)
  rtheory_equations S := PerSymbol.rtheory_equations (h S)
  composable S := PerSymbol.composable (h S)
  layerAtomsClosed S := PerSymbol.layerAtomsClosed (h S)
  swapAtEach S := (PerSymbol.composable (h S)).swapAtEach

end Tamalean.Metatheory.Theories.NormalizedEquationalTheory
