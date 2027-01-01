module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Laws

/-!
# Matching, and patterns of kept symbols

* **Matching** (`matchPat_sound`, `matchPat_complete`, `matchPat_lookup`): a match is the pattern
  at the values it binds, which extend those it started from, and binds no other variable; an
  instance of a pattern matches it, at its values.
* **Clashing patterns** (`clash`): no instance of one is an instance of the other
  (`eval_ne_of_clash`), so of rules whose left sides clash pairwise, an instance of one's left
  side is rewritten by that one (`rewriteBy_eval`).
* **Patterns of kept symbols** (`KeptPat`): variables under symbols the table keeps.  At canonical
  values such a pattern is canonical, its own normal form, and has the layer atoms of its values.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization

variable {TSig : GTermSignature}

/-! ## Matching -/

/-- `b'` keeps every value of `b`. -/
def Extends (b b' : Binding TSig) : Prop := ∀ x s, b.lookup x = some s → b'.lookup x = some s

/-- Every value `b` binds is `σ`'s. -/
def Agrees (b : Binding TSig) (σ : TermValuation TSig) : Prop :=
  ∀ x s, b.lookup x = some s → σ x = s

theorem val_of_lookup {b : Binding TSig} {x : TermMetaId} {s : GTerm TSig}
    (h : b.lookup x = some s) : b.val x = s := by
  simp [Binding.val, h]

theorem lookup_cons_ne {b : Binding TSig} {x y : TermMetaId} {t : GTerm TSig} (h : y ≠ x) :
    ((x, t) :: b).lookup y = b.lookup y := by
  have : (y == x) = false := by simp [h]
  simp [List.lookup, this]

theorem lookup_cons_self {b : Binding TSig} {x : TermMetaId} {t : GTerm TSig} :
    ((x, t) :: b).lookup x = some t := by
  simp [List.lookup]

/-- **A match is the pattern at its values**: it extends the binding it started from and binds
every variable of the pattern. -/
theorem matchPat_sound (p : GTermPattern TSig) :
    ∀ (t : GTerm TSig) (b b' : Binding TSig), matchPat p t b = some b' →
      Extends b b' ∧ (∀ x ∈ p.metas, ∃ s, b'.lookup x = some s) ∧ p.eval b'.val = t := by
  induction p using GTerm.rec (motive_2 := fun ps =>
      ∀ (ts : List (GTerm TSig)) (b b' : Binding TSig),
      matchPats ps ts b = some b' →
      Extends b b' ∧ (∀ x ∈ ps.flatMap GTerm.metas, ∃ s, b'.lookup x = some s) ∧
        ps.map (GTerm.eval · b'.val) = ts) with
  | metaVar x =>
      intro t b b' h
      simp only [matchPat] at h
      cases hx : b.lookup x with
      | some s =>
          rw [hx] at h
          simp only at h
          split at h
          · next hst =>
              cases h
              exact ⟨fun _ _ h => h, by simp [GTerm.metas, hx], by simp [val_of_lookup hx, hst]⟩
          · cases h
      | none =>
          rw [hx] at h
          cases h
          refine ⟨fun y s hy => ?_, by simp [GTerm.metas], ?_⟩
          · have hne : y ≠ x := by rintro rfl; rw [hx] at hy; cases hy
            rw [lookup_cons_ne hne]; exact hy
          · simp [val_of_lookup lookup_cons_self]
  | fresh n =>
      intro t b b' h
      simp only [matchPat] at h
      split at h
      · next ht => cases h; exact ⟨fun _ _ h => h, by simp, by simp [ht]⟩
      · cases h
  | const s =>
      intro t b b' h
      simp only [matchPat] at h
      split at h
      · next ht => cases h; exact ⟨fun _ _ h => h, by simp, by simp [ht]⟩
      · cases h
  | func f ps ih =>
      intro t b b' h
      match t with
      | .func g ts =>
          simp only [matchPat] at h
          split at h
          · next hfg =>
              obtain ⟨he, hb, hev⟩ := ih ts b b' h
              refine ⟨he, by rw [GTermPattern.metas_func]; exact hb, ?_⟩
              rw [GTermPattern.eval_func, hev, hfg]
          · cases h
      | .fresh _ | .const _ => simp [matchPat] at h
  | nil ts b b' h =>
      match ts with
      | [] => simp only [matchPats] at h; cases h; exact ⟨fun _ _ h => h, by simp, rfl⟩
      | _ :: _ => simp [matchPats] at h
  | cons p ps ihp ihps ts b b' h =>
      match ts with
      | [] => simp [matchPats] at h
      | t :: ts =>
          simp only [matchPats] at h
          cases hm : matchPat p t b with
          | none => rw [hm] at h; cases h
          | some b₁ =>
              rw [hm] at h
              simp only at h
              obtain ⟨he₁, hb₁, hev₁⟩ := ihp t b b₁ hm
              obtain ⟨he₂, hb₂, hev₂⟩ := ihps ts b₁ b' h
              refine ⟨fun x s hx => he₂ x s (he₁ x s hx), fun x hx => ?_, ?_⟩
              · rw [List.flatMap_cons, List.mem_append] at hx
                rcases hx with hx | hx
                · obtain ⟨s, hs⟩ := hb₁ x hx; exact ⟨s, he₂ x s hs⟩
                · exact hb₂ x hx
              · rw [List.map_cons, hev₂, ← hev₁]
                congr 1
                refine GTermPattern.eval_congr p fun x hx => ?_
                obtain ⟨s, hs⟩ := hb₁ x hx
                rw [val_of_lookup hs, val_of_lookup (he₂ x s hs)]

/-- **An instance matches, at its values**: from a binding that agrees with `σ`, matching
`p.eval σ` against `p` succeeds with a binding that agrees with `σ`. -/
theorem matchPat_complete (p : GTermPattern TSig) :
    ∀ (σ : TermValuation TSig) (b : Binding TSig), Agrees b σ →
      ∃ b', matchPat p (p.eval σ) b = some b' ∧ Agrees b' σ := by
  induction p using GTerm.rec (motive_2 := fun ps => ∀ (σ : TermValuation TSig) (b : Binding TSig),
      Agrees b σ → ∃ b', matchPats ps (ps.map (GTerm.eval · σ)) b = some b' ∧ Agrees b' σ) with
  | metaVar x =>
      intro σ b hb
      simp only [matchPat, GTermPattern.eval_metaVar]
      cases hx : b.lookup x with
      | some s =>
          have := hb x s hx
          subst this
          exact ⟨b, by simp, hb⟩
      | none =>
          refine ⟨(x, σ x) :: b, rfl, fun y s hy => ?_⟩
          by_cases hyx : y = x
          · subst hyx; rw [lookup_cons_self] at hy; cases hy; rfl
          · rw [lookup_cons_ne hyx] at hy; exact hb y s hy
  | fresh n => intro σ b hb; exact ⟨b, by simp [matchPat], hb⟩
  | const s => intro σ b hb; exact ⟨b, by simp [matchPat], hb⟩
  | func f ps ih =>
      intro σ b hb
      obtain ⟨b', hm, hb'⟩ := ih σ b hb
      exact ⟨b', by rw [GTermPattern.eval_func]; simpa [matchPat] using hm, hb'⟩
  | nil σ b hb => exact ⟨b, rfl, hb⟩
  | cons p ps ihp ihps σ b hb =>
      obtain ⟨b₁, hm₁, hb₁⟩ := ihp σ b hb
      obtain ⟨b₂, hm₂, hb₂⟩ := ihps σ b₁ hb₁
      exact ⟨b₂, by simp only [List.map_cons, matchPats, hm₁, hm₂], hb₂⟩

/-- **A match binds no variable beyond the pattern's**: off them it looks up as it started. -/
theorem matchPat_lookup (p : GTermPattern TSig) :
    ∀ (t : GTerm TSig) (b b' : Binding TSig), matchPat p t b = some b' →
      ∀ x, x ∉ p.metas → b'.lookup x = b.lookup x := by
  induction p using GTerm.rec (motive_2 := fun ps =>
      ∀ (ts : List (GTerm TSig)) (b b' : Binding TSig), matchPats ps ts b = some b' →
      ∀ x, x ∉ ps.flatMap GTerm.metas → b'.lookup x = b.lookup x) with
  | metaVar y =>
      intro t b b' h x hx
      simp only [matchPat] at h
      cases hy : b.lookup y with
      | some s =>
          rw [hy] at h
          simp only at h
          split at h
          · cases h; rfl
          · cases h
      | none =>
          rw [hy] at h
          cases h
          exact lookup_cons_ne fun he => hx (by simp [GTerm.metas, he])
  | fresh n =>
      intro t b b' h x _
      simp only [matchPat] at h
      split at h
      · cases h; rfl
      · cases h
  | const s =>
      intro t b b' h x _
      simp only [matchPat] at h
      split at h
      · cases h; rfl
      · cases h
  | func f ps ih =>
      intro t b b' h x hx
      match t with
      | .func g ts =>
          simp only [matchPat] at h
          split at h
          · exact ih ts b b' h x (by rwa [GTermPattern.metas_func] at hx)
          · cases h
      | .fresh _ | .const _ => simp [matchPat] at h
  | nil ts b b' h x _ =>
      match ts with
      | [] => simp only [matchPats] at h; cases h; rfl
      | _ :: _ => simp [matchPats] at h
  | cons p ps ihp ihps ts b b' h x hx =>
      match ts with
      | [] => simp [matchPats] at h
      | t :: ts =>
          simp only [matchPats] at h
          rw [List.flatMap_cons, List.mem_append, not_or] at hx
          cases hm : matchPat p t b with
          | none => rw [hm] at h; cases h
          | some b₁ =>
              rw [hm] at h
              exact (ihps ts b₁ b' h x hx.2).trans (ihp t b b₁ hm x hx.1)

theorem agrees_nil (σ : TermValuation TSig) : Agrees ([] : Binding TSig) σ := fun _ _ h => by
  cases h

/-- A match from `[]` of an instance gives its values to the pattern's variables. -/
theorem val_of_match {p : GTermPattern TSig} {σ : TermValuation TSig} {b : Binding TSig}
    (h : matchPat p (p.eval σ) [] = some b) : ∀ x ∈ p.metas, b.val x = σ x := by
  intro x hx
  obtain ⟨b', hm, hb'⟩ := matchPat_complete p σ [] (agrees_nil σ)
  rw [h] at hm
  cases hm
  obtain ⟨s, hs⟩ := (matchPat_sound p _ [] b h).2.1 x hx
  rw [val_of_lookup hs, hb' x s hs]

/-! ## Clashing patterns -/

mutual

/-- **Two patterns clash**: at some position both have a symbol or a name, and they differ. -/
def clash : GTermPattern TSig → GTermPattern TSig → Bool
  | .metaVar _, _ | _, .metaVar _ => false
  | .func f ps, .func g qs => !decide (f = g) || clashList ps qs
  | .fresh n, .fresh n' => !decide (n = n')
  | .const s, .const s' => !decide (s = s')
  | _, _ => true

/-- `clash`, argument by argument; lists of different lengths clash. -/
def clashList : List (GTermPattern TSig) → List (GTermPattern TSig) → Bool
  | [], [] => false
  | p :: ps, q :: qs => clash p q || clashList ps qs
  | _, _ => true

end

/-- **Clashing patterns have no instance in common.** -/
theorem eval_ne_of_clash (p : GTermPattern TSig) :
    ∀ (q : GTermPattern TSig) (σ τ : TermValuation TSig), clash p q = true →
      p.eval σ ≠ q.eval τ := by
  induction p using GTerm.rec (motive_2 := fun ps => ∀ (qs : List (GTermPattern TSig))
      (σ τ : TermValuation TSig), clashList ps qs = true →
      ps.map (GTerm.eval · σ) ≠ qs.map (GTerm.eval · τ)) with
  | metaVar x => intro q σ τ h; simp [clash] at h
  | fresh n =>
      intro q σ τ h he
      cases q <;> simp_all [clash]
  | const s =>
      intro q σ τ h he
      cases q <;> simp_all [clash]
  | func f ps ih =>
      intro q σ τ h he
      cases q with
      | metaVar _ => simp [clash] at h
      | fresh _ => simp at he
      | const _ => simp at he
      | func g qs =>
          simp only [GTermPattern.eval_func, GTerm.func.injEq] at he
          simp only [clash, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_false_iff_not] at h
          rcases h with h | h
          · exact h he.1
          · exact ih qs σ τ h he.2
  | nil qs σ τ h =>
      intro he
      cases qs with
      | nil => simp [clashList] at h
      | cons _ _ => simp at he
  | cons p ps ihp ihps qs σ τ h =>
      intro he
      cases qs with
      | nil => simp at he
      | cons q qs =>
          simp only [List.map_cons, List.cons.injEq] at he
          simp only [clashList, Bool.or_eq_true] at h
          rcases h with h | h
          · exact ihp q σ τ h he.1
          · exact ihps qs σ τ h he.2

theorem matchPat_eq_none_of_clash {l l' : GTermPattern TSig} (h : clash l' l = true)
    (σ : TermValuation TSig) : matchPat l' (l.eval σ) [] = none := by
  cases hm : matchPat l' (l.eval σ) [] with
  | none => rfl
  | some b => exact absurd (matchPat_sound l' _ [] b hm).2.2 (eval_ne_of_clash l' l _ σ h)

/-- What a list of rules makes of `t`, when it makes something: a rule's right side, at the values
that match its left side to `t`. -/
theorem rewriteBy_some {t r' : GTerm TSig} :
    ∀ {rs : List (GTermPattern TSig × GTermPattern TSig)}, rewriteBy t rs = some r' →
      ∃ e ∈ rs, ∃ b, matchPat e.1 t [] = some b ∧ r' = e.2.eval b.val
  | [], h => by cases h
  | (l, r) :: rs, h => by
      simp only [rewriteBy] at h
      cases hm : matchPat l t [] with
      | some b => rw [hm] at h; cases h; exact ⟨(l, r), by simp, b, hm, rfl⟩
      | none =>
          rw [hm] at h
          obtain ⟨e, he, b, hb, rfl⟩ := rewriteBy_some h
          exact ⟨e, by simp [he], b, hb, rfl⟩

/-- **What rules make of a term equals it**, when each rule holds modulo the equations. -/
theorem rewriteBy_equal {E : Equations TSig} {t r' : GTerm TSig}
    {rs : List (GTermPattern TSig × GTermPattern TSig)}
    (hE : ∀ e ∈ rs, ∀ σ : TermValuation TSig, EquationalEq E (e.1.eval σ) (e.2.eval σ))
    (h : rewriteBy t rs = some r') : EquationalEq E t r' := by
  obtain ⟨e, he, b, hb, rfl⟩ := rewriteBy_some h
  have := hE e he b.val
  rwa [(matchPat_sound _ _ [] b hb).2.2] at this

/-- **Of rules whose left sides clash pairwise, an instance of one's left side is rewritten by
that one.** -/
theorem rewriteBy_eval {l r : GTermPattern TSig} (σ : TermValuation TSig)
    (hv : ∀ x ∈ r.metas, x ∈ l.metas) :
    ∀ {rs : List (GTermPattern TSig × GTermPattern TSig)},
      rs.Pairwise (fun a b => clash a.1 b.1 = true) → (l, r) ∈ rs →
        rewriteBy (l.eval σ) rs = some (r.eval σ)
  | [], _, h => by cases h
  | (l', r') :: rs, hp, h => by
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp h with he | h
      · cases he
        obtain ⟨b, hm, -⟩ := matchPat_complete l σ [] (agrees_nil σ)
        simp only [rewriteBy, hm]
        exact congrArg some (GTermPattern.eval_congr r fun x hx => val_of_match hm x (hv x hx))
      · simp only [rewriteBy, matchPat_eq_none_of_clash (hp.1 _ h) σ]
        exact rewriteBy_eval σ hv hp.2 h

/-! ## Patterns of kept symbols -/

variable (P : SymbolNormalizer TSig)

mutual

/-- **`p` is variables under symbols `P` keeps.** -/
def KeptPat : GTermPattern TSig → Prop
  | .metaVar _ => True
  | .fresh _ | .const _ => False
  | .func g ps => (g, .kept) ∈ P.entries ∧ KeptPats ps

/-- `KeptPat`, argument by argument. -/
def KeptPats : List (GTermPattern TSig) → Prop
  | [] => True
  | p :: ps => KeptPat p ∧ KeptPats ps

end

variable {P}

theorem keptPats_iff : ∀ {ps : List (GTermPattern TSig)}, KeptPats P ps ↔ ∀ p ∈ ps, KeptPat P p
  | [] => by simp [KeptPats]
  | p :: ps => by simp only [KeptPats, keptPats_iff, List.mem_cons, forall_eq_or_imp]

/-- At canonical values, a pattern of kept symbols is canonical. -/
theorem canon_eval_kept (σ : TermValuation TSig) (p : GTermPattern TSig) :
    KeptPat P p → (∀ x ∈ p.metas, Canon P.top (σ x)) → Canon P.top (p.eval σ) := by
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro _ h; exact h x (by simp [GTerm.metas])
  | fresh n => intro h; cases h
  | const s => intro h; cases h
  | func g ps ih =>
      intro hk hσ
      simp only [KeptPat] at hk
      rw [GTermPattern.eval_func]
      refine canon_kept (lookup_of_mem hk.1) fun a ha => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ih q hq (keptPats_iff.mp hk.2 q hq) fun x hx =>
        hσ x (by rw [GTermPattern.metas_func]; exact List.mem_flatMap.mpr ⟨q, hq, hx⟩)

/-- At canonical values, a pattern of kept symbols is its own normal form. -/
theorem norm_eval_kept {σ : TermValuation TSig} {p : GTermPattern TSig} (hk : KeptPat P p)
    (hσ : ∀ x ∈ p.metas, Canon P.top (σ x)) : norm P.top (p.eval σ) = p.eval σ :=
  canon_norm_eq (canon_eval_kept σ p hk hσ)

/-- A layer atom of a pattern of kept symbols is one of a value. -/
theorem layerAtoms_eval_kept (σ : TermValuation TSig) (p : GTermPattern TSig) :
    KeptPat P p → ∀ v ∈ layerAtoms (layer P) (p.eval σ), ∃ x ∈ p.metas,
      v ∈ layerAtoms (layer P) (σ x) := by
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro _ v hv; exact ⟨x, by simp, hv⟩
  | fresh n => intro h; cases h
  | const s => intro h; cases h
  | func g ps ih =>
      intro hk v hv
      simp only [KeptPat] at hk
      rw [GTermPattern.eval_func, mem_layerAtoms_func_in (layer_of_mem hk.1)] at hv
      obtain ⟨a, ha, hva⟩ := hv
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x, hx, hvx⟩ := ih q hq (keptPats_iff.mp hk.2 q hq) v hva
      exact ⟨x, by rw [GTermPattern.metas_func]; exact List.mem_flatMap.mpr ⟨q, hq, hx⟩, hvx⟩

theorem patInTheoryList_iff {isOp : TSig.FunSym → Bool} :
    ∀ {ps : List (GTermPattern TSig)}, patInTheoryList isOp ps = true ↔
      ∀ p ∈ ps, patInTheory isOp p = true
  | [] => by simp [patInTheoryList]
  | p :: ps => by
      simp only [patInTheoryList, Bool.and_eq_true, patInTheoryList_iff, List.mem_cons,
        forall_eq_or_imp]

/-- A pattern of kept symbols is over the theory's symbols. -/
theorem patInTheory_of_kept (p : GTermPattern TSig) :
    KeptPat P p → patInTheory P.isOpaque p = true := by
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro _; rfl
  | fresh n => intro h; cases h
  | const s => intro h; cases h
  | func g ps ih =>
      intro hk
      simp only [KeptPat] at hk
      simp only [patInTheory, isOpaque_of_mem hk.1, Bool.not_false, Bool.true_and]
      exact patInTheoryList_iff.mpr fun q hq => ih q hq (keptPats_iff.mp hk.2 q hq)

/-- Through the theory's symbols, a layer atom of a value is one of the instance. -/
theorem layerAtoms_le_eval (σ : TermValuation TSig) (p : GTermPattern TSig) :
    patInTheory P.isOpaque p = true → ∀ x ∈ p.metas, ∀ v ∈ layerAtoms (layer P) (σ x),
      v ∈ layerAtoms (layer P) (p.eval σ) := by
  induction p using GTermPattern.inductionOn with
  | metaVar y => intro _ x hx v hv; simp at hx; subst hx; exact hv
  | fresh n => intro _ x hx; simp at hx
  | const s => intro _ x hx; simp at hx
  | func g ps ih =>
      intro hp x hx v hv
      simp only [patInTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      have hl : layer P g = true := by simp [layer, hp.1]
      rw [GTermPattern.metas_func, List.mem_flatMap] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      rw [GTermPattern.eval_func, mem_layerAtoms_func_in hl]
      exact ⟨q.eval σ, List.mem_map_of_mem hq,
        ih q hq (patInTheoryList_iff.mp hp.2 q hq) x hxq v hv⟩

/-- A value is a subterm of the instance. -/
theorem isSubterm_eval (σ : TermValuation TSig) (p : GTermPattern TSig) :
    ∀ x ∈ p.metas, (σ x).IsSubterm (p.eval σ) := by
  induction p using GTermPattern.inductionOn with
  | metaVar y => intro x hx; simp at hx; subst hx; exact .refl _
  | fresh n => intro x hx; simp at hx
  | const s => intro x hx; simp at hx
  | func g ps ih =>
      intro x hx
      rw [GTermPattern.metas_func, List.mem_flatMap] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      rw [GTermPattern.eval_func]
      exact .func (List.mem_map_of_mem hq) (ih q hq x hxq)

end Tamalean.Metatheory.Theories.SymbolNormalizer
