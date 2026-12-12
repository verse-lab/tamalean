module

public import Tamalean.Core.Theory.DestructorLayerSound
import Tamalean.Core.ModuloE.EquationsSound

/-!
# PROTOTYPE: the union of two disjoint rewrite theories

Scratch branch `combinations-proto`; not for merging as is.

Two rewrite theories whose symbols are disjoint (every symbol is opaque to at least one of them)
combine into one normalizing constructor: at a symbol of the first theory, the first theory's
constructor; at a symbol of the second, the second's; elsewhere, the free constructor.  Since
`norm` is bottom-up, each theory's constructor sees arguments that are already normal for the
union, and treats the foreign ones as atoms.

The certificate of the union follows from the components' certificates and their `Composable`
laws (the same laws the destructor layer asks of a base theory: `TopCanon`, the alien-subterm law,
and equations over the theory's own symbols).  Nothing is proved per pair of theories.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

/-- Two rewrite theories share no symbol: every symbol is opaque to one of them. -/
def RTheory.Disjoint (R₁ R₂ : RTheory TSig) : Prop :=
  ∀ f, R₁.isOpaque f = true ∨ R₂.isOpaque f = true

/-- The union's constructor: dispatch on the theory that owns the head. -/
def joinTop (R₁ R₂ : RTheory TSig) : NormConstructor TSig :=
  fun f args =>
    if R₁.isOpaque f = false then R₁.top f args
    else if R₂.isOpaque f = false then R₂.top f args
    else .func f args

/-- The union's opacity: opaque to both. -/
def joinOpaque (R₁ R₂ : RTheory TSig) (f : TSig.FunSym) : Bool := R₁.isOpaque f && R₂.isOpaque f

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

end Join

end Tamalean.Core
