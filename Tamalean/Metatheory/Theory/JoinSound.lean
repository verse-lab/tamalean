module

public import Tamalean.Engine.Theory.Join
public import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.ModuloE.EquationsSound
public import Tamalean.Metatheory.Theory.ACComposable

/-!
# The union of two disjoint rewrite theories: the proofs

The certificate of the union `joinTop R₁ R₂` (`Join.cert`, `Join.isNormalizingFor`) and the union
as a rewrite theory (`RTheory.join`), from the components' certificates and their `Composable`
laws alone.  The definitions are in `Engine/Theory/Join.lean`.

The spine is as for the destructor layer (`DestructorLayerSound.lean`): a term canonical for the
union is canonical for each component (`canon_join_left`), and a term canonical for a component
whose foreign subterms are canonical for the union is canonical for the union
(`canon_left_join`).  Each law is proved for the left component and carried to the right one by
`top_comm`: for disjoint theories the union does not depend on the order.

The union is itself composable (`join_composable`), so a union of three theories is a union of
two, and a model's destructor layer (`RTheory.withDestructors`) goes on top of it as on a single
builtin.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

namespace Join

variable (R₁ R₂ : RTheory TSig)

theorem top_of_left {f : TSig.FunSym} (hf : R₁.isOpaque f = false) (args : List (GTerm TSig)) :
    joinTop R₁ R₂ f args = R₁.top f args := by
  simp [joinTop, hf]

theorem top_of_right {f : TSig.FunSym} (h₁ : R₁.isOpaque f = true) (hf : R₂.isOpaque f = false)
    (args : List (GTerm TSig)) : joinTop R₁ R₂ f args = R₂.top f args := by
  simp [joinTop, h₁, hf]

theorem top_of_neither {f : TSig.FunSym} (h₁ : R₁.isOpaque f = true) (h₂ : R₂.isOpaque f = true)
    (args : List (GTerm TSig)) : joinTop R₁ R₂ f args = .func f args := by
  simp [joinTop, h₁, h₂]

/-- **The union is symmetric** for disjoint theories: the proofs are written for the left
component and transported to the right one. -/
theorem top_comm (hd : R₁.Disjoint R₂) : joinTop R₁ R₂ = joinTop R₂ R₁ := by
  funext f args
  cases h₁ : R₁.isOpaque f <;> cases h₂ : R₂.isOpaque f
  · rcases hd f with h | h <;> simp_all
  · rw [top_of_left R₁ R₂ h₁, top_of_right R₂ R₁ h₂ h₁]
  · rw [top_of_right R₁ R₂ h₁ h₂, top_of_left R₂ R₁ h₂]
  · rw [top_of_neither R₁ R₂ h₁ h₂, top_of_neither R₂ R₁ h₂ h₁]

theorem disjoint_comm (hd : R₁.Disjoint R₂) : R₂.Disjoint R₁ := fun f => (hd f).symm

/-! ## Canonical forms, from the left component's point of view -/

variable {R₁ R₂}

/-- **Canonical for the union ⇒ canonical for the left component.** -/
theorem canon_join_left (hd : R₁.Disjoint R₂) :
    ∀ {t : GTerm TSig}, Canon (joinTop R₁ R₂) t → Canon R₁.top t
  | .fresh _, _ => trivial
  | .const _, _ => trivial
  | .func g bs, h => by
      obtain ⟨hbs, hfix⟩ := canon_func.mp h
      have hbs' : ∀ b ∈ bs, Canon R₁.top b := fun b hb => canon_join_left hd (hbs b hb)
      refine canon_func.mpr ⟨hbs', ?_⟩
      cases h₁ : R₁.isOpaque g with
      | false => rw [top_of_left R₁ R₂ h₁] at hfix; exact hfix
      | true => exact top_opaque_id R₁ h₁ hbs'

/-- **Canonical for the left component, with union-canonical foreign subterms ⇒ canonical for the
union.** -/
theorem canon_left_join (hd : R₁.Disjoint R₂) :
    ∀ {u : GTerm TSig}, Canon R₁.top u →
      (∀ v, v.IsSubterm u → (∀ g bs, v = .func g bs → R₁.isOpaque g = true) →
        Canon (joinTop R₁ R₂) v) →
      Canon (joinTop R₁ R₂) u
  | .fresh _, _, _ => trivial
  | .const _, _, _ => trivial
  | .func g bs, h, halien => by
      cases hg : R₁.isOpaque g with
      | true => exact halien _ (.refl _) (fun _ _ heq => by cases heq; exact hg)
      | false =>
          obtain ⟨hbs, hfix⟩ := canon_func.mp h
          refine canon_func.mpr ⟨?_, ?_⟩
          · intro b hb
            exact canon_left_join hd (hbs b hb) fun v hv hal =>
              halien v (hv.trans (.func hb (.refl _))) hal
          · rw [top_of_left R₁ R₂ hg]; exact hfix

/-- At a symbol of the left component, on union-canonical arguments, the result is canonical
for the union. -/
theorem canon_left_app (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) {f : TSig.FunSym}
    (hf : R₁.isOpaque f = false) {args : List (GTerm TSig)}
    (hargs : ∀ a ∈ args, Canon (joinTop R₁ R₂) a) : Canon (joinTop R₁ R₂) (R₁.top f args) := by
  have hargs₁ : ∀ a ∈ args, Canon R₁.top a := fun a ha => canon_join_left hd (hargs a ha)
  refine canon_left_join hd (hc₁.topCanon f args (canonList_iff.mpr hargs₁)) ?_
  intro v hv hal
  obtain ⟨a, ha, hva⟩ := hc₁.alien_subterm f hf args v hv hal
  exact canon_of_subterm hva (hargs a ha)

/-- **The union sends canonical arguments to a canonical result.** -/
theorem topCanon (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable) :
    TopCanon (joinTop R₁ R₂) := by
  intro f args hargs
  have hargs' := canonList_iff.mp hargs
  cases h₁ : R₁.isOpaque f with
  | false => rw [top_of_left R₁ R₂ h₁]; exact canon_left_app hd hc₁ h₁ hargs'
  | true =>
      cases h₂ : R₂.isOpaque f with
      | false =>
          rw [top_of_right R₁ R₂ h₁ h₂]
          rw [top_comm R₁ R₂ hd] at hargs' ⊢
          exact canon_left_app (disjoint_comm R₁ R₂ hd) hc₂ h₂ hargs'
      | true =>
          rw [top_of_neither R₁ R₂ h₁ h₂]
          refine canon_func.mpr ⟨hargs', ?_⟩
          exact top_of_neither R₁ R₂ h₁ h₂ args

/-- On a pattern over the left component's symbols, evaluated at union-canonical values, the
union normalizes exactly as the left component does. -/
theorem norm_join_eq_left (hd : R₁.Disjoint R₂) {τ : TermValuation TSig}
    (hτ : ∀ x, Canon (joinTop R₁ R₂) (τ x)) :
    ∀ {p : GTermPattern TSig}, patInTheory R₁.isOpaque p = true →
      norm (joinTop R₁ R₂) (p.eval τ) = norm R₁.top (p.eval τ)
  | .metaVar x, _ => by
      simp only [GTermPattern.eval_metaVar]
      rw [canon_norm_eq (hτ x), canon_norm_eq (canon_join_left hd (hτ x))]
  | .fresh _, h | .const _, h => by simp [patInTheory] at h
  | .func f ps, h => by
      simp only [patInTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨hf, hps⟩ := h
      simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
      rw [top_of_left R₁ R₂ hf]
      congr 1
      exact List.map_congr_left fun p hp =>
        norm_join_eq_left hd hτ (patInTheoryList_iff.mp hps p hp)

/-! ## The certificate -/

theorem stays_equal (f : TSig.FunSym) (args : List (GTerm TSig)) :
    EquationalEq (R₁.equations ++ R₂.equations) (.func f args) (joinTop R₁ R₂ f args) := by
  cases h₁ : R₁.isOpaque f with
  | false =>
      rw [top_of_left R₁ R₂ h₁]
      exact (R₁.cert.stays_equal _ _).mono (List.subset_append_left _ _)
  | true =>
      cases h₂ : R₂.isOpaque f with
      | false =>
          rw [top_of_right R₁ R₂ h₁ h₂]
          exact (R₂.cert.stays_equal _ _).mono (List.subset_append_right _ _)
      | true => rw [top_of_neither R₁ R₂ h₁ h₂]; exact .refl _

/-- An equation of the left component holds in the union. -/
theorem equations_agree_left (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable)
    (lhs rhs : GTermPattern TSig) (hmem : (lhs, rhs) ∈ R₁.equations) (tv : TermValuation TSig) :
    norm (joinTop R₁ R₂) (lhs.eval tv) = norm (joinTop R₁ R₂) (rhs.eval tv) := by
  have htop := topCanon hd hc₁ hc₂
  have hidem := norm_idempotent_of_topCanon htop
  have hτ : ∀ x, Canon (joinTop R₁ R₂) (norm (joinTop R₁ R₂) (tv x)) := fun x =>
    canon_norm htop (tv x)
  rw [norm_eval_normTerm_valuation hidem tv lhs, norm_eval_normTerm_valuation hidem tv rhs]
  obtain ⟨hl, hr⟩ := hc₁.equations_inTheory _ hmem
  rw [norm_join_eq_left hd hτ hl, norm_join_eq_left hd hτ hr]
  exact R₁.cert.equations_agree lhs rhs hmem _

/-- **The certificate of the union**, from the components' certificates and laws alone. -/
theorem cert (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable) :
    NormalizerCert (R₁.equations ++ R₂.equations) (joinTop R₁ R₂) where
  stays_equal := stays_equal
  output_normal := output_normal_of_topCanon (topCanon hd hc₁ hc₂)
  equations_agree := by
    intro lhs rhs hmem tv
    rcases List.mem_append.mp hmem with h | h
    · exact equations_agree_left hd hc₁ hc₂ lhs rhs h tv
    · rw [top_comm R₁ R₂ hd]
      exact equations_agree_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ lhs rhs h tv

/-- **Normal forms of the union decide equality modulo the union.** -/
theorem isNormalizingFor (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable) :
    IsNormalizingFor (R₁.equations ++ R₂.equations) (norm (joinTop R₁ R₂)) :=
  Normalization.isNormalizingFor (cert hd hc₁ hc₂)

/-! ## The union as a rewrite theory

Every remaining field of `RTheory` for the union, from the components' fields, as the destructor
layer does for its base (`DestructorLayerSound.lean`, from `destrTop_fresh_occurs` on).  Each
law is proved for the left component and carried to the right one by `top_comm`. -/

theorem opaque_comm (R₁ R₂ : RTheory TSig) : joinOpaque R₁ R₂ = joinOpaque R₂ R₁ :=
  funext fun _ => Bool.and_comm _ _

section Laws

variable (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable)
include hd hc₁ hc₂

/-- Normalizing at a symbol of the left component: its constructor at union-normal arguments,
which are normal for it. -/
theorem app_left {f : TSig.FunSym} (hf : R₁.isOpaque f = false) (args : List (GTerm TSig)) :
    norm (joinTop R₁ R₂) (.func f args) = R₁.top f (args.map (norm (joinTop R₁ R₂))) ∧
      ∀ c ∈ args.map (norm (joinTop R₁ R₂)), Canon R₁.top c := by
  refine ⟨by rw [norm_func, top_of_left R₁ R₂ hf], ?_⟩
  intro c hc'
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
  exact canon_join_left hd (canon_norm (topCanon hd hc₁ hc₂) a)

omit hc₁ hc₂ in
theorem normal_left (htop : TopCanon (joinTop R₁ R₂)) (t : GTerm TSig)
    (ht : norm (joinTop R₁ R₂) t = t) : norm R₁.top t = t :=
  canon_norm_eq (canon_join_left hd ((isNormalized_iff_canon htop t).mp ht))

theorem fresh_occurs_left {f : TSig.FunSym} (hf : R₁.isOpaque f = false) (args : List (GTerm TSig))
    (n : Nat) (h : norm (joinTop R₁ R₂) (.func f args) = .fresh n) :
    ∃ a ∈ args, (GTerm.fresh n).IsSubterm (norm (joinTop R₁ R₂) a) := by
  obtain ⟨happ, hcs⟩ := app_left hd hc₁ hc₂ hf args
  rw [happ] at h
  have hmap : (args.map (norm (joinTop R₁ R₂))).map (norm R₁.top) =
      args.map (norm (joinTop R₁ R₂)) :=
    (List.map_congr_left fun c h' => canon_norm_eq (hcs c h')).trans (List.map_id _)
  obtain ⟨c, hcmem, hsub⟩ := R₁.fresh_occurs f _ n (by rw [norm_func, hmap]; exact h)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcmem
  exact ⟨a, ha, by rwa [canon_norm_eq (hcs _ hcmem)] at hsub⟩

omit hd hc₂ in
theorem alien_subterm_left {f : TSig.FunSym} (hf : R₁.isOpaque f = false)
    (args : List (GTerm TSig)) (u : GTerm TSig) (hu : u.IsSubterm (joinTop R₁ R₂ f args))
    (hal : ∀ g bs, u = .func g bs → joinOpaque R₁ R₂ g = true) : ∃ a ∈ args, u.IsSubterm a := by
  rw [top_of_left R₁ R₂ hf] at hu
  refine hc₁.alien_subterm f hf args u hu fun g bs h => ?_
  have := hal g bs h
  simp only [joinOpaque, Bool.and_eq_true] at this
  exact this.1

theorem shape_left {f : TSig.FunSym} (hf : R₁.isOpaque f = false) (hs : R₁.shapeSafe f = true)
    (args : List (GTerm TSig)) :
    Spine.topShape (norm (joinTop R₁ R₂) (.func f args)) = some (f, args.length) := by
  obtain ⟨happ, hcs⟩ := app_left hd hc₁ hc₂ hf args
  have hmap : (args.map (norm (joinTop R₁ R₂))).map (norm R₁.top) =
      args.map (norm (joinTop R₁ R₂)) :=
    (List.map_congr_left fun c h' => canon_norm_eq (hcs c h')).trans (List.map_id _)
  have := R₁.gated.shape f hs (args.map (norm (joinTop R₁ R₂)))
  rw [norm_func, hmap, List.length_map] at this
  rw [happ, this]

/-- A symbol of the left component that keeps its arguments keeps them in the union. -/
theorem keepsArgs_left {f : TSig.FunSym} (h : R₁.keepsArgs f = true) (hf : R₁.isOpaque f = false) :
    Engine.KeepsArgs (norm (joinTop R₁ R₂)) f := by
  have hk := R₁.keepsArgs_sound f h
  intro args hl
  obtain ⟨happ, hcs⟩ := app_left hd hc₁ hc₂ hf args
  have hmap : (args.map (norm (joinTop R₁ R₂))).map (norm R₁.top) =
      args.map (norm (joinTop R₁ R₂)) :=
    (List.map_congr_left fun c h' => canon_norm_eq (hcs c h')).trans (List.map_id _)
  have hk' := hk (args.map (norm (joinTop R₁ R₂))) (by rw [List.length_map, hl])
  rw [norm_func, hmap] at hk'
  rw [happ, hk']

omit hd hc₁ hc₂ in
theorem tower_left {f : TSig.FunSym} (h : R₁.towerHead f = true) :
    joinOpaque R₁ R₂ f = false ∧ GTermPattern.TowerTop (joinTop R₁ R₂) f := by
  obtain ⟨hop, ht⟩ := R₁.towerHead_sound f h
  refine ⟨by simp [joinOpaque, hop], fun a ha w e => ?_⟩
  rw [top_of_left R₁ R₂ hop, top_of_left R₁ R₂ hop]
  exact ht a ha w e

/-- On its normal forms, the union normalizes an application of a symbol of the left component
as the left component does. -/
theorem app_eq_left {f : TSig.FunSym} (hf : R₁.isOpaque f = false) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, norm (joinTop R₁ R₂) a = a) :
    norm (joinTop R₁ R₂) (.func f args) = norm R₁.top (.func f args) := by
  have htop := topCanon hd hc₁ hc₂
  have h₂ : args.map (norm (joinTop R₁ R₂)) = args :=
    (List.map_congr_left (g := id) hargs).trans (List.map_id _)
  have h₁ : args.map (norm R₁.top) = args :=
    (List.map_congr_left (g := id) fun a ha => normal_left hd htop a (hargs a ha)).trans
      (List.map_id _)
  rw [norm_func, norm_func, h₂, h₁, top_of_left R₁ R₂ hf]

theorem pat_left {p : GTermPattern TSig} (hp : patInTheory R₁.isOpaque p = true)
    (σ : TermValuation TSig) :
    norm (joinTop R₁ R₂) (p.eval σ) =
      norm R₁.top (p.eval fun m => norm (joinTop R₁ R₂) (σ m)) := by
  have htop := topCanon hd hc₁ hc₂
  rw [norm_eval_normTerm_valuation (norm_idempotent_of_topCanon htop) σ p]
  exact norm_join_eq_left hd (fun x => canon_norm htop (σ x)) hp

/-- **The union keeps the left component's tables of variants.** -/
theorem variants_left {V : SymbolVariants TSig} (h : V ∈ R₁.variants) :
    V.Cover (norm (joinTop R₁ R₂)) ∧
      V.CoverIn (norm (joinTop R₁ R₂)) (fun f => !joinOpaque R₁ R₂ f) ∧
      V.inTheory (joinOpaque R₁ R₂) = true ∧ V.Rewrites (norm (joinTop R₁ R₂)) := by
  obtain ⟨-, hin, hth, hrw⟩ := R₁.variants_sound V h
  obtain ⟨hsym, hpats⟩ := SymbolVariants.patInTheory_of_inTheory hth
  have htop := topCanon hd hc₁ hc₂
  have hmono : ∀ f, R₁.isOpaque f = false → joinOpaque R₁ R₂ f = false := fun f hf => by
    simp [joinOpaque, hf]
  have hcover : V.CoverIn (norm (joinTop R₁ R₂)) (fun f => !joinOpaque R₁ R₂ f) := by
    refine hin.layer (by simp [hsym]) (fun f hf => by simpa using hmono f (by simpa using hf))
      (normal_left hd htop) (fun f args hf hargs => app_eq_left hd hc₁ hc₂ (by simpa using hf)
        args hargs) ?_
    intro c hc' p hp σ hσ
    let τ : TermValuation TSig := fun m => if m ∈ p.metas then σ m else .const ""
    have hτ : ∀ x, Canon (joinTop R₁ R₂) (τ x) := by
      intro x
      by_cases hx : x ∈ p.metas
      · simp only [τ, hx, ↓reduceIte]
        exact (isNormalized_iff_canon htop _).mp (hσ x hx)
      · simp only [τ, hx, ↓reduceIte]
        trivial
    have heval : p.eval τ = p.eval σ := GTermPattern.eval_congr p fun m hm => by simp [τ, hm]
    rw [← heval]
    exact norm_join_eq_left hd hτ (hpats c hc' p hp)
  refine ⟨hcover.cover (SymbolVariants.normalClosed_of_topCanon htop _), hcover, ?_,
    hrw.layer hth (norm_idempotent_of_topCanon htop) (app_eq_left hd hc₁ hc₂ hsym)
      fun p hp σ => pat_left hd hc₁ hc₂ hp σ⟩
  simp only [SymbolVariants.inTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.all_eq_true]
  exact ⟨hmono _ hsym, fun c hc' p hp => patInTheory_mono hmono p (hpats c hc' p hp)⟩

/-- **The union keeps the left component's groups.** -/
theorem groups_left {G : SymbolGroup TSig} (h : G ∈ R₁.groups) :
    G.Law (norm (joinTop R₁ R₂)) ∧ G.DegreeLaw (norm (joinTop R₁ R₂)) ∧
      G.inTheory (joinOpaque R₁ R₂) = true := by
  obtain ⟨hlaw, hdeg, hth⟩ := R₁.groups_sound G h
  have htop := topCanon hd hc₁ hc₂
  have hidem := norm_idempotent_of_topCanon htop
  refine ⟨hlaw.of_isNormalizingFor (Normalization.isNormalizingFor R₁.cert)
      (Normalization.isNormalizingFor (cert hd hc₁ hc₂)) (List.subset_append_left _ _),
    hdeg.of_layer (fun t => normal_left hd htop _ (hidem t)) fun f args hf => ?_,
    SymbolGroup.inTheory_mono (fun f hf => by simp [joinOpaque, hf]) hth⟩
  rw [← app_eq_left hd hc₁ hc₂ (SymbolGroup.inTheory_sym hth f hf) _ fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact hidem b]
  rw [norm_func, norm_func, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => (hidem a).symm

/-- **The union keeps the left component's rings.** -/
theorem rings_left {S : SymbolRing TSig} (h : S ∈ R₁.rings) :
    S.CancelLaw (norm (joinTop R₁ R₂)) ∧ S.inTheory (joinOpaque R₁ R₂) = true := by
  obtain ⟨hlaw, hth⟩ := R₁.rings_sound S h
  have htop := topCanon hd hc₁ hc₂
  have hidem := norm_idempotent_of_topCanon htop
  refine ⟨hlaw.of_layer (fun t => normal_left hd htop _ (hidem t)) fun f args hf => ?_,
    SymbolRing.inTheory_mono (fun f hf => by simp [joinOpaque, hf]) hth⟩
  rw [← app_eq_left hd hc₁ hc₂ (SymbolRing.inTheory_sym hth f hf) _ fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact hidem b]
  rw [norm_func, norm_func, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => (hidem a).symm

/-- **The union keeps the law of the left component's sums.** -/
theorem sums_left {c : List (SumLevel TSig)} (h : c ∈ R₁.sums) :
    SumLevel.Law (norm (joinTop R₁ R₂)) c ∧ c.all (fun L => !joinOpaque R₁ R₂ L.sum) = true := by
  obtain ⟨hlaw, hth⟩ := R₁.sums_sound c h
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hth
  have hidem := norm_idempotent_of_topCanon (topCanon hd hc₁ hc₂)
  refine ⟨hlaw.layer (fun t => normal_left hd (topCanon hd hc₁ hc₂) _ (hidem t))
    fun L hL x y => ?_, List.all_eq_true.mpr fun L hL => by simp [joinOpaque, hth L hL]⟩
  rw [← app_eq_left hd hc₁ hc₂ (hth L hL) [norm (joinTop R₁ R₂) x, norm (joinTop R₁ R₂) y]
    (by simp [hidem]), norm_func, norm_func]
  simp [hidem]

/-- **The union keeps the torsion-freeness of the left component's groups.** -/
theorem torsionFree_left {G : SymbolGroup TSig} (hG : G ∈ R₁.groups)
    (h : G.TorsionFree (norm R₁.top)) : G.TorsionFree (norm (joinTop R₁ R₂)) := by
  have htop := topCanon hd hc₁ hc₂
  obtain ⟨-, -, hth⟩ := R₁.groups_sound G hG
  have hop := SymbolGroup.inTheory_sym hth G.op (.inl rfl)
  have hun := SymbolGroup.inTheory_sym hth G.unit (.inr (.inr rfl))
  intro n a ha
  have hx : norm R₁.top (norm (joinTop R₁ R₂) a) = norm (joinTop R₁ R₂) a :=
    canon_norm_eq (canon_join_left hd (canon_norm htop a))
  have hu : norm (joinTop R₁ R₂) G.unitT = norm R₁.top G.unitT := by
    simp only [SymbolGroup.unitT, norm_func, List.map_nil, top_of_left R₁ R₂ hun]
  have hpow : ∀ k, norm (joinTop R₁ R₂) (G.powT a k) =
      norm R₁.top (G.powT (norm (joinTop R₁ R₂) a) k) := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih =>
        simp only [SymbolGroup.powT, SymbolGroup.mulT, norm_func, List.map_cons, List.map_nil,
          top_of_left R₁ R₂ hop, ih, hx]
  rw [hpow, hu] at ha
  have := h n _ ha
  rw [hx] at this
  rw [this, hu]

end Laws

/-! ### The AC layer of the union -/

theorem acTop_congr {A A' : AC.ACSpec TSig} {f : TSig.FunSym}
    (h : (A.declFor f).isSome = (A'.declFor f).isSome) (args : List (GTerm TSig)) :
    AC.acTop A f args = AC.acTop A' f args := by
  unfold AC.acTop
  cases h₁ : A.declFor f <;> cases h₂ : A'.declFor f <;> simp [h₁, h₂] at h ⊢
  rcases args with _ | ⟨b, _ | ⟨e, _ | ⟨_, _⟩⟩⟩ <;> rfl

theorem acJoin_declFor_isSome (A₁ A₂ : AC.ACSpec TSig) (h) (f : TSig.FunSym) :
    ((acJoin A₁ A₂ h).declFor f).isSome = ((A₁.declFor f).isSome || (A₂.declFor f).isSome) := by
  simp only [AC.ACSpec.declFor, acJoin, List.find?_append]
  cases A₁.decls.find? (fun d => d.head = f) <;> simp

theorem canon_acJoin (A₁ A₂ : AC.ACSpec TSig) (h) :
    ∀ {u : GTerm TSig}, Canon (AC.acTop A₁) u → Canon (AC.acTop A₂) u →
      Canon (AC.acTop (acJoin A₁ A₂ h)) u
  | .fresh _, _, _ => trivial
  | .const _, _, _ => trivial
  | .func g bs, h₁, h₂ => by
      obtain ⟨hbs₁, hfix₁⟩ := canon_func.mp h₁
      obtain ⟨hbs₂, hfix₂⟩ := canon_func.mp h₂
      refine canon_func.mpr ⟨fun b hb => canon_acJoin A₁ A₂ h (hbs₁ b hb) (hbs₂ b hb), ?_⟩
      have hs := acJoin_declFor_isSome A₁ A₂ h g
      cases hA : (A₁.declFor g).isSome with
      | true =>
          rw [acTop_congr (A' := A₁) (by rw [hs, hA]; rfl)]; exact hfix₁
      | false =>
          rw [acTop_congr (A' := A₂) (by rw [hs, hA]; rfl)]; exact hfix₂

/-! ### The record -/

/-- The certificate survives a reordering of the equations. -/
theorem cert_of_mem_iff {E E' : Equations TSig} {nm : NormConstructor TSig}
    (h : NormalizerCert E nm) (hE : ∀ e, e ∈ E' ↔ e ∈ E) : NormalizerCert E' nm where
  stays_equal f args := (h.stays_equal f args).mono (by intro e he; exact (hE e).mpr he)
  output_normal := h.output_normal
  equations_agree l r hm := h.equations_agree l r ((hE _).mp hm)

theorem declFor_acJoin {A₁ A₂ : AC.ACSpec TSig}
    {h : ∀ d₁ ∈ A₁.decls, ∀ d₂ ∈ A₂.decls, d₁.head ≠ d₂.head} {f : TSig.FunSym}
    (hf : (A₁.declFor f).isSome = true ∨ (A₂.declFor f).isSome = true) :
    ((acJoin A₁ A₂ h).declFor f).isSome = true := by
  simp only [AC.ACSpec.declFor, acJoin, List.find?_append, Option.isSome_or,
    Bool.or_eq_true] at hf ⊢
  exact hf

theorem acHeads_ne (hd : R₁.Disjoint R₂) :
    ∀ d₁ ∈ R₁.ac.decls, ∀ d₂ ∈ R₂.ac.decls, d₁.head ≠ d₂.head := by
  intro d₁ h₁ d₂ h₂ heq
  rcases hd d₁.head with h | h
  · rw [R₁.acInTheory d₁ h₁] at h; cases h
  · rw [heq, R₂.acInTheory d₂ h₂] at h; cases h

end Join

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

open Tamalean.Metatheory.Join in
/-- **The union of two disjoint composable rewrite theories, as a rewrite theory.** -/
def RTheory.join (R₁ R₂ : RTheory TSig) (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable)
    (hc₂ : R₂.Composable) : RTheory TSig where
  ac := acJoin R₁.ac R₂.ac (acHeads_ne hd)
  rules := R₁.rules ++ R₂.rules
  top := joinTop R₁ R₂
  cert := cert_of_mem_iff (Join.cert hd hc₁ hc₂) (by
    intro e
    simp only [RTheory.equations, AC.ACSpec.equations, acJoin, List.flatMap_append,
      List.mem_append]
    tauto)
  rules_freshFree := by
    have h₁ := R₁.rules_freshFree
    have h₂ := R₂.rules_freshFree
    simp only [Equations.freshFree, List.all_append, Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  fresh_occurs := by
    intro f args n h
    cases h₁ : R₁.isOpaque f with
    | false => exact fresh_occurs_left hd hc₁ hc₂ h₁ args n h
    | true =>
        cases h₂ : R₂.isOpaque f with
        | false =>
            rw [top_comm R₁ R₂ hd] at h ⊢
            exact fresh_occurs_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ h₂ args n h
        | true =>
            rw [norm_func, top_of_neither R₁ R₂ h₁ h₂] at h
            cases h
  acNormal := by
    intro t
    have htop := topCanon hd hc₁ hc₂
    have hJ := canon_norm htop t
    have hc1 : Canon R₁.top (norm (joinTop R₁ R₂) t) := canon_join_left hd hJ
    have hc2 : Canon R₂.top (norm (joinTop R₁ R₂) t) := by
      rw [top_comm R₁ R₂ hd] at hJ ⊢
      exact canon_join_left (disjoint_comm R₁ R₂ hd) hJ
    have hA₁ := R₁.acNormal (norm (joinTop R₁ R₂) t)
    have hA₂ := R₂.acNormal (norm (joinTop R₁ R₂) t)
    rw [canon_norm_eq hc1] at hA₁
    rw [canon_norm_eq hc2] at hA₂
    exact canon_norm_eq (canon_acJoin _ _ _
      ((isNormalized_iff_canon (AC.acTop_topCanon _) _).mp hA₁)
      ((isNormalized_iff_canon (AC.acTop_topCanon _) _).mp hA₂))
  subtermNormal t u ht hu := isNormalized_of_subterm (topCanon hd hc₁ hc₂) hu ht
  isOpaque := joinOpaque R₁ R₂
  shapeSafe f := R₁.shapeSafe f && R₂.shapeSafe f
  gated :=
    { fresh := fun _ => rfl
      const := fun _ => rfl
      shape := by
        intro f hs args
        simp only [Bool.and_eq_true] at hs
        cases h₁ : R₁.isOpaque f with
        | false => exact shape_left hd hc₁ hc₂ h₁ hs.1 args
        | true =>
            cases h₂ : R₂.isOpaque f with
            | false =>
                rw [top_comm R₁ R₂ hd]
                exact shape_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ h₂ hs.2 args
            | true =>
                rw [norm_func, top_of_neither R₁ R₂ h₁ h₂]
                simp [Spine.topShape]
      argwise := by
        intro f hf args
        simp only [joinOpaque, Bool.and_eq_true] at hf
        rw [norm_func, top_of_neither R₁ R₂ hf.1 hf.2]
      opaque_shape := by
        intro f hf
        simp only [joinOpaque, Bool.and_eq_true] at hf
        simp [R₁.gated.opaque_shape f hf.1, R₂.gated.opaque_shape f hf.2] }
  acInTheory d hd' := by
    rcases List.mem_append.mp hd' with h | h
    · simp [joinOpaque, R₁.acInTheory d h]
    · simp [joinOpaque, R₂.acInTheory d h]
  towerHead f := R₁.towerHead f || R₂.towerHead f
  towerHead_sound := by
    intro f h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact tower_left h
    · rw [top_comm R₁ R₂ hd, opaque_comm R₁ R₂]
      exact tower_left h
  keepsArgs := joinKeptArgs R₁ R₂
  keepsArgs_sound := by
    intro f h
    simp only [joinKeptArgs, RTheory.keptArgs, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with h | h
    · exact keepsArgs_left hd hc₁ hc₂ h.1 h.2
    · rw [top_comm R₁ R₂ hd]
      exact keepsArgs_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ h.1 h.2
  alienHead := R₁.alienHead && R₂.alienHead
  alienHead_sound := by
    intro _ f args hf g bs h hg
    have hf' : joinOpaque R₁ R₂ f = false := by simpa using hf
    have hg' : joinOpaque R₁ R₂ g = true := by simpa using hg
    have hal : ∀ g' bs', GTerm.func g bs = .func g' bs' → joinOpaque R₁ R₂ g' = true := by
      intro g' bs' heq; cases heq; exact hg'
    rw [norm_func] at h
    have hsub : (GTerm.func g bs).IsSubterm (joinTop R₁ R₂ f (args.map (norm (joinTop R₁ R₂)))) :=
      by rw [h]; exact .refl _
    have key : ∃ c ∈ args.map (norm (joinTop R₁ R₂)), (GTerm.func g bs).IsSubterm c := by
      cases h₁ : R₁.isOpaque f with
      | false => exact alien_subterm_left hc₁ h₁ _ _ hsub hal
      | true =>
          have h₂ : R₂.isOpaque f = false := by simp [joinOpaque, h₁] at hf'; exact hf'
          rw [top_comm R₁ R₂ hd] at hsub ⊢
          rw [opaque_comm R₁ R₂] at hal
          exact alien_subterm_left hc₂ h₂ _ _ hsub hal
    obtain ⟨c, hcm, hc⟩ := key
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    exact ⟨a, ha, hc⟩
  unions := R₁.unions ++ R₂.unions
  unions_sound u hu := by
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨hdecl, hin, htop⟩ := R₁.unions_sound u hu
      have hj := declFor_acJoin (h := acHeads_ne hd) (.inl hdecl)
      exact ⟨hj, by simp [joinOpaque, hin], fun args => (top_of_left R₁ R₂ hin args).trans
        ((htop args).trans (acTop_congr (by rw [hdecl, hj]) args))⟩
    · obtain ⟨hdecl, hin, htop⟩ := R₂.unions_sound u hu
      have h₁ : R₁.isOpaque u = true := (hd u).resolve_right (by simp [hin])
      have hj := declFor_acJoin (h := acHeads_ne hd) (.inr hdecl)
      exact ⟨hj, by simp [joinOpaque, hin], fun args => (top_of_right R₁ R₂ h₁ hin args).trans
        ((htop args).trans (acTop_congr (by rw [hdecl, hj]) args))⟩
  sums := R₁.sums ++ R₂.sums
  sums_sound := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact sums_left hd hc₁ hc₂ h
    · rw [top_comm R₁ R₂ hd, opaque_comm R₁ R₂]
      exact sums_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ h
  variants := R₁.variants ++ R₂.variants
  variants_sound := by
    intro V hV
    rcases List.mem_append.mp hV with h | h
    · exact variants_left hd hc₁ hc₂ h
    · rw [top_comm R₁ R₂ hd, opaque_comm R₁ R₂]
      exact variants_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ h
  groups := R₁.groups ++ R₂.groups
  groups_sound := by
    intro G hG
    rcases List.mem_append.mp hG with h | h
    · exact groups_left hd hc₁ hc₂ h
    · rw [top_comm R₁ R₂ hd, opaque_comm R₁ R₂]
      exact groups_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ h
  rings := R₁.rings ++ R₂.rings
  rings_sound := by
    intro S hS
    rcases List.mem_append.mp hS with h | h
    · exact rings_left hd hc₁ hc₂ h
    · rw [top_comm R₁ R₂ hd, opaque_comm R₁ R₂]
      exact rings_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ h
  torsionFree G := (!R₁.isOpaque G.op && R₁.torsionFree G) || (!R₂.isOpaque G.op && R₂.torsionFree G)
  torsionFree_sound := by
    intro G hG htf
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at htf
    rcases List.mem_append.mp hG with h | h
    · obtain ⟨-, -, hth⟩ := R₁.groups_sound G h
      have hop₁ := SymbolGroup.inTheory_sym hth G.op (.inl rfl)
      rcases htf with ⟨-, ht⟩ | ⟨hop₂, -⟩
      · exact torsionFree_left hd hc₁ hc₂ h (R₁.torsionFree_sound G h ht)
      · rcases hd G.op with h' | h' <;> simp_all
    · obtain ⟨-, -, hth⟩ := R₂.groups_sound G h
      have hop₂ := SymbolGroup.inTheory_sym hth G.op (.inl rfl)
      rcases htf with ⟨hop₁, -⟩ | ⟨-, ht⟩
      · rcases hd G.op with h' | h' <;> simp_all
      · rw [top_comm R₁ R₂ hd]
        exact torsionFree_left (disjoint_comm R₁ R₂ hd) hc₂ hc₁ h (R₂.torsionFree_sound G h ht)

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

namespace Join

variable {R₁ R₂ : RTheory TSig}

/-- **The union is composable**, so unions iterate (three builtins and more), and a model's
destructor layer goes on top of it (`RTheory.withDestructors`). -/
theorem join_composable (hd : R₁.Disjoint R₂) (hc₁ : R₁.Composable) (hc₂ : R₂.Composable) :
    (RTheory.join R₁ R₂ hd hc₁ hc₂).Composable where
  topCanon := by show TopCanon (joinTop R₁ R₂); exact topCanon hd hc₁ hc₂
  alien_subterm := by
    intro f hf args u hu hal
    change joinOpaque R₁ R₂ f = false at hf
    change u.IsSubterm (joinTop R₁ R₂ f args) at hu
    change ∀ g bs, u = .func g bs → joinOpaque R₁ R₂ g = true at hal
    have hf' : joinOpaque R₁ R₂ f = false := hf
    cases h₁ : R₁.isOpaque f with
    | false => exact alien_subterm_left hc₁ h₁ args u hu hal
    | true =>
        have h₂ : R₂.isOpaque f = false := by simp [joinOpaque, h₁] at hf'; exact hf'
        have hu' : u.IsSubterm (joinTop R₂ R₁ f args) := by
          rw [← top_comm R₁ R₂ hd]; exact hu
        refine alien_subterm_left hc₂ h₂ args u hu' ?_
        rw [← opaque_comm R₁ R₂]; exact hal
  equations_inTheory := by
    intro e he
    have hmem : e ∈ R₁.equations ∨ e ∈ R₂.equations := by
      simp only [RTheory.equations, RTheory.join, AC.ACSpec.equations, acJoin,
        List.flatMap_append, List.mem_append] at he ⊢
      tauto
    have hm₁ : ∀ f, R₁.isOpaque f = false → joinOpaque R₁ R₂ f = false := fun f hf => by
      simp [joinOpaque, hf]
    have hm₂ : ∀ f, R₂.isOpaque f = false → joinOpaque R₁ R₂ f = false := fun f hf => by
      simp [joinOpaque, hf]
    rcases hmem with h | h
    · obtain ⟨hl, hr⟩ := hc₁.equations_inTheory e h
      exact ⟨patInTheory_mono hm₁ _ hl, patInTheory_mono hm₁ _ hr⟩
    · obtain ⟨hl, hr⟩ := hc₂.equations_inTheory e h
      exact ⟨patInTheory_mono hm₂ _ hl, patInTheory_mono hm₂ _ hr⟩

end Join

end Tamalean.Metatheory
