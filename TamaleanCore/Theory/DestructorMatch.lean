import TamaleanCore.Syntax.Pattern

/-!
# Matching a constructor pattern against a ground term

The destructor layer (`DestructorLayer.lean`) fires a rule `d(p₁, …, pₙ) → x` at a node
`d(t₁, …, tₙ)` whose arguments are already normal forms, by matching the patterns `pᵢ`
against the terms `tᵢ` **syntactically**: the arguments are canonical, so syntactic
equality of normal forms is the theory's equality, and repeated variables (`dec(enc(m,k),k)`)
compare by plain equality.

`dmatch` is that matcher.  Its two properties are what the layer's certificate uses:

* **soundness** — a successful match binds the pattern's variables so that the pattern
  evaluates to the term (`dmatch_sound`);
* **completeness** — if the term *is* an instance `p.eval tv`, the match succeeds with
  bindings that agree with `tv` (`dmatch_complete`).
-/

namespace TamaleanCore

variable {TSig : GTermSignature}

/-- Bindings accumulated by matching. -/
abbrev DBind (TSig : GTermSignature) := List (TermMetaId × GTerm TSig)

namespace DBind

def lookup? (σ : DBind TSig) (x : TermMetaId) : Option (GTerm TSig) :=
  (σ.find? (fun p => p.1 = x)).map (·.2)

/-- The valuation a binding list denotes (unbound variables get a dummy). -/
def toVal (σ : DBind TSig) : TermValuation TSig := fun x => ((DBind.lookup? σ) x).getD (.const "")

/-- `σ'` extends `σ`: every binding of `σ` is a binding of `σ'`. -/
def Extends (σ' σ : DBind TSig) : Prop := ∀ x u, (DBind.lookup? σ) x = some u → (DBind.lookup? σ') x = some u

/-- `σ` agrees with `tv` on everything it binds. -/
def Consistent (σ : DBind TSig) (tv : TermValuation TSig) : Prop :=
  ∀ x u, (DBind.lookup? σ) x = some u → u = tv x

theorem Extends.refl (σ : DBind TSig) : (DBind.Extends σ) σ := fun _ _ h => h

theorem Extends.trans {σ₁ σ₂ σ₃ : DBind TSig} (h₁ : σ₂.Extends σ₁) (h₂ : σ₃.Extends σ₂) :
    σ₃.Extends σ₁ := fun x u h => h₂ x u (h₁ x u h)

@[simp] theorem lookup?_cons_self (σ : DBind TSig) (x : TermMetaId) (t : GTerm TSig) :
    (DBind.lookup? ((x, t) :: σ)) x = some t := by
  simp [lookup?, List.find?]

theorem lookup?_cons_of_ne (σ : DBind TSig) {x y : TermMetaId} (t : GTerm TSig) (h : y ≠ x) :
    (DBind.lookup? ((x, t) :: σ)) y = (DBind.lookup? σ) y := by
  simp [lookup?, List.find?, Ne.symm h]

theorem Extends.cons (σ : DBind TSig) {x : TermMetaId} (hx : (DBind.lookup? σ) x = none)
    (t : GTerm TSig) : (DBind.Extends ((x, t) :: σ)) σ := by
  intro y u hy
  by_cases hyx : y = x
  · subst hyx; rw [hx] at hy; cases hy
  · rw [lookup?_cons_of_ne σ t hyx]; exact hy

theorem toVal_of_lookup {σ : DBind TSig} {x : TermMetaId} {u : GTerm TSig}
    (h : (DBind.lookup? σ) x = some u) : (DBind.toVal σ) x = u := by
  simp [toVal, h]

theorem Consistent.cons {σ : DBind TSig} {tv : TermValuation TSig} (h : (DBind.Consistent σ) tv)
    (x : TermMetaId) : (DBind.Consistent ((x, tv x) :: σ)) tv := by
  intro y u hy
  by_cases hyx : y = x
  · subst hyx; rw [lookup?_cons_self] at hy; exact (Option.some.inj hy).symm
  · rw [lookup?_cons_of_ne σ _ hyx] at hy; exact h y u hy

end DBind

/-! ## The matcher -/

mutual

def dmatch : GTermPattern TSig → GTerm TSig → DBind TSig → Option (DBind TSig)
  | .metaVar x, t, σ =>
      match (DBind.lookup? σ) x with
      | some u => if u = t then some σ else none
      | none => some ((x, t) :: σ)
  | .concrete c, t, σ => if c = t then some σ else none
  | .func f ps, t, σ =>
      match t with
      | .func g ts => if f = g then dmatchList ps ts σ else none
      | _ => none

def dmatchList : List (GTermPattern TSig) → List (GTerm TSig) → DBind TSig →
    Option (DBind TSig)
  | [], [], σ => some σ
  | p :: ps, t :: ts, σ =>
      match dmatch p t σ with
      | some σ' => dmatchList ps ts σ'
      | none => none
  | _, _, _ => none

end

/-! ## Soundness -/

mutual

theorem dmatch_extends : ∀ {p : GTermPattern TSig} {t : GTerm TSig} {σ σ' : DBind TSig},
    dmatch p t σ = some σ' → (DBind.Extends σ') σ
  | .metaVar x, t, σ, σ', h => by
      simp only [dmatch] at h
      split at h
      · split at h
        · exact (Option.some.inj h) ▸ DBind.Extends.refl σ
        · cases h
      · next hx => exact (Option.some.inj h) ▸ DBind.Extends.cons σ hx t
  | .concrete c, t, σ, σ', h => by
      simp only [dmatch] at h
      split at h
      · exact (Option.some.inj h) ▸ DBind.Extends.refl σ
      · cases h
  | .func f ps, t, σ, σ', h => by
      simp only [dmatch] at h
      split at h
      · split at h
        · exact dmatchList_extends h
        · cases h
      · cases h

theorem dmatchList_extends : ∀ {ps : List (GTermPattern TSig)} {ts : List (GTerm TSig)}
    {σ σ' : DBind TSig}, dmatchList ps ts σ = some σ' → (DBind.Extends σ') σ
  | [], [], σ, σ', h => by
      simp only [dmatchList] at h
      exact (Option.some.inj h) ▸ DBind.Extends.refl σ
  | p :: ps, t :: ts, σ, σ', h => by
      simp only [dmatchList] at h
      split at h
      · next hm => exact DBind.Extends.trans (dmatch_extends hm) (dmatchList_extends h)
      · cases h
  | [], _ :: _, _, _, h => by simp [dmatchList] at h
  | _ :: _, [], _, _, h => by simp [dmatchList] at h

end

mutual

/-- **Soundness**: a successful match binds the pattern so that, under any extension of
the resulting bindings, the pattern evaluates to the term. -/
theorem dmatch_sound : ∀ {p : GTermPattern TSig} {t : GTerm TSig} {σ σ' : DBind TSig},
    dmatch p t σ = some σ' → ∀ ρ : DBind TSig, (DBind.Extends ρ) σ' → p.eval (DBind.toVal ρ) = t
  | .metaVar x, t, σ, σ', h, ρ, hρ => by
      simp only [dmatch] at h
      split at h
      · next u hu =>
          split at h
          · next hut =>
              subst hut
              obtain rfl := Option.some.inj h
              simp only [GTermPattern.eval_metaVar]
              exact DBind.toVal_of_lookup (hρ x u hu)
          · cases h
      · obtain rfl := Option.some.inj h
        simp only [GTermPattern.eval_metaVar]
        exact DBind.toVal_of_lookup (hρ x t (DBind.lookup?_cons_self σ x t))
  | .concrete c, t, σ, σ', h, ρ, _ => by
      simp only [dmatch] at h
      split at h
      · next hct => simpa using hct
      · cases h
  | .func f ps, t, σ, σ', h, ρ, hρ => by
      simp only [dmatch] at h
      split at h
      · next g ts =>
          split at h
          · next hfg =>
              subst hfg
              simp only [GTermPattern.eval_func]
              rw [dmatchList_sound h ρ hρ]
          · cases h
      · cases h

theorem dmatchList_sound : ∀ {ps : List (GTermPattern TSig)} {ts : List (GTerm TSig)}
    {σ σ' : DBind TSig}, dmatchList ps ts σ = some σ' →
    ∀ ρ : DBind TSig, (DBind.Extends ρ) σ' → ps.map (·.eval (DBind.toVal ρ)) = ts
  | [], [], σ, σ', h, ρ, _ => by simp
  | p :: ps, t :: ts, σ, σ', h, ρ, hρ => by
      simp only [dmatchList] at h
      split at h
      · next σ₁ hm =>
          have hρ₁ : (DBind.Extends ρ) σ₁ := DBind.Extends.trans (dmatchList_extends h) hρ
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨dmatch_sound hm ρ hρ₁, dmatchList_sound h ρ hρ⟩
      · cases h
  | [], _ :: _, _, _, h, _, _ => by simp [dmatchList] at h
  | _ :: _, [], _, _, h, _, _ => by simp [dmatchList] at h

end

/-! ## Completeness -/

mutual

/-- **Completeness**: an instance `p.eval tv` matches `p`, from any bindings consistent
with `tv`, yielding bindings consistent with `tv` that bind every variable of `p`. -/
theorem dmatch_complete : ∀ (p : GTermPattern TSig) (tv : TermValuation TSig) (σ : DBind TSig),
    (DBind.Consistent σ) tv → ∃ σ', dmatch p (p.eval tv) σ = some σ' ∧ (DBind.Consistent σ') tv ∧
      ∀ x ∈ p.metas, (DBind.lookup? σ') x = some (tv x)
  | .metaVar x, tv, σ, hσ => by
      simp only [GTermPattern.eval_metaVar, dmatch, GTermPattern.metas, List.mem_singleton,
        forall_eq]
      cases hx : (DBind.lookup? σ) x with
      | some u =>
          have := hσ x u hx
          subst this
          exact ⟨σ, by simp, hσ, hx⟩
      | none => exact ⟨(x, tv x) :: σ, rfl, hσ.cons x, DBind.lookup?_cons_self σ x _⟩
  | .concrete c, tv, σ, hσ => by
      simp only [GTermPattern.eval_concrete, dmatch, GTermPattern.metas, List.not_mem_nil,
        false_implies, implies_true, and_true]
      exact ⟨σ, by simp, hσ⟩
  | .func f ps, tv, σ, hσ => by
      simp only [GTermPattern.eval_func, dmatch, GTermPattern.metas, GTermPattern.metasList_eq,
        List.mem_flatMap, ite_true]
      obtain ⟨σ', h, hc, hb⟩ := dmatchList_complete ps tv σ hσ
      exact ⟨σ', h, hc, fun x ⟨p, hp, hx⟩ => hb x p hp hx⟩

theorem dmatchList_complete : ∀ (ps : List (GTermPattern TSig)) (tv : TermValuation TSig)
    (σ : DBind TSig), (DBind.Consistent σ) tv →
    ∃ σ', dmatchList ps (ps.map (·.eval tv)) σ = some σ' ∧ (DBind.Consistent σ') tv ∧
      ∀ x, ∀ p ∈ ps, x ∈ p.metas → (DBind.lookup? σ') x = some (tv x)
  | [], tv, σ, hσ => ⟨σ, rfl, hσ, by simp⟩
  | p :: ps, tv, σ, hσ => by
      obtain ⟨σ₁, h₁, hc₁, hb₁⟩ := dmatch_complete p tv σ hσ
      obtain ⟨σ', h', hc', hb'⟩ := dmatchList_complete ps tv σ₁ hc₁
      refine ⟨σ', ?_, hc', ?_⟩
      · simp only [List.map_cons, dmatchList, h₁, h']
      · intro x q hq hx
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact dmatchList_extends h' x _ (hb₁ x hx)
        · exact hb' x q hq hx

end

/-- A bound variable's value is a subterm of any instance of a pattern containing it. -/
theorem eval_subterm_of_mem_metas (tv : TermValuation TSig) :
    ∀ {p : GTermPattern TSig} {x : TermMetaId}, x ∈ p.metas → (tv x).IsSubterm (p.eval tv)
  | .metaVar y, x, hx => by
      simp only [GTermPattern.metas, List.mem_singleton] at hx
      subst hx; exact .refl _
  | .concrete _, x, hx => by simp [GTermPattern.metas] at hx
  | .func f ps, x, hx => by
      simp only [GTermPattern.metas, GTermPattern.metasList_eq, List.mem_flatMap] at hx
      obtain ⟨p, hp, hx⟩ := hx
      simp only [GTermPattern.eval_func]
      exact .func (List.mem_map_of_mem hp) (eval_subterm_of_mem_metas tv hx)

end TamaleanCore
