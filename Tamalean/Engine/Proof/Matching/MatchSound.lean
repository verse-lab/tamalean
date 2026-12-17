module

public import Tamalean.Engine.Proof.Matching.Match

/-!
# Matcher soundness

The positive counterpart of `clash`: a successful match reconstructs the query
by instantiating the schema's parameters.

```
matchTermPat s q σ = some σ' → s.subst σ'.toSubst = q
```

(and the fact/action versions).  Combined with `eval_subst`, this gives the
checker its binding extraction: when a rule's pattern matches the queried
fact/action, the rule's premises become queries over the property's variables.

Only this *soundness* direction is needed (a successful match is faithful);
completeness of the matcher is not required for proof-soundness.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature}

namespace Bindings

/-- `σ'` keeps every binding of `σ` (matching only ever extends bindings). -/
def Sub (σ σ' : Bindings Sig) : Prop :=
  ∀ p v, σ.lookup p = some v → σ'.lookup p = some v

theorem Sub.refl (σ : Bindings Sig) : Sub σ σ := fun _ _ h => h
theorem Sub.trans {σ₁ σ₂ σ₃ : Bindings Sig} (h₁ : Sub σ₁ σ₂) (h₂ : Sub σ₂ σ₃) :
    Sub σ₁ σ₃ := fun p v h => h₂ p v (h₁ p v h)

@[simp] theorem lookup_cons (k : TermMetaId) (v : Sig.GTermPattern)
    (σ : Bindings Sig) (p : TermMetaId) :
    Bindings.lookup ((k, v) :: σ) p = if k = p then some v else Bindings.lookup σ p := by
  unfold Bindings.lookup
  rw [List.find?_cons]
  by_cases h : k = p <;> simp_all

/-- A successful `bind` records the binding. -/
theorem bind_lookup {p : TermMetaId} {q : Sig.GTermPattern} {σ σ' : Bindings Sig}
    (h : σ.bind p q = some σ') : σ'.lookup p = some q := by
  unfold bind at h
  cases hl : σ.lookup p with
  | some old =>
    rw [hl] at h
    by_cases he : old = q
    · simp [he] at h; subst h; rw [← he]; exact hl
    · simp [he] at h
  | none =>
    rw [hl] at h
    simp only [Option.some.injEq] at h; subst h; simp

/-- `bind` extends the bindings. -/
theorem bind_sub {p : TermMetaId} {q : Sig.GTermPattern} {σ σ' : Bindings Sig}
    (h : σ.bind p q = some σ') : Sub σ σ' := by
  unfold bind at h
  cases hl : σ.lookup p with
  | some old =>
    rw [hl] at h
    by_cases he : old = q
    · simp [he] at h; subst h; exact Sub.refl _
    · simp [he] at h
  | none =>
    rw [hl] at h
    simp only [Option.some.injEq] at h; subst h
    intro p' v hv
    rw [lookup_cons]
    by_cases hpp : p = p'
    · subst hpp; rw [hl] at hv; exact absurd hv (by simp)
    · simp [hpp]; exact hv

end Bindings

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature}

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

-- `Sub`-monotonicity of matching: the result extends the input bindings.
mutual
theorem matchTermPat_sub : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → Bindings.Sub σ σ'
  | .metaVar p, q, σ, σ', h => by
    simp only [matchTermPat] at h; exact Bindings.bind_sub h
  | .fresh t, .fresh t', σ, σ', h => by
    simp only [matchTermPat] at h
    by_cases htt : t = t' <;> simp [htt] at h
    · subst h; exact Bindings.Sub.refl _
  | .const t, .const t', σ, σ', h => by
    simp only [matchTermPat] at h
    by_cases htt : t = t' <;> simp [htt] at h
    · subst h; exact Bindings.Sub.refl _
  | .func f xs, .func g ys, σ, σ', h => by
    simp only [matchTermPat] at h
    by_cases hfg : f = g <;> simp only [hfg, ite_true, ite_false] at h
    · exact matchTermPatList_sub h
    · simp at h
  | .fresh _, .metaVar _, _, _, h | .fresh _, .const _, _, _, h
  | .fresh _, .func _ _, _, _, h | .const _, .metaVar _, _, _, h
  | .const _, .fresh _, _, _, h | .const _, .func _ _, _, _, h | .func _ _, .metaVar _, _, _, h
  | .func _ _, .fresh _, _, _, h | .func _ _, .const _, _, _, h => by simp [matchTermPat] at h

theorem matchTermPatList_sub : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → Bindings.Sub σ σ'
  | [], [], σ, σ', h => by
    simp only [matchTermPatList, Option.some.injEq] at h; subst h; exact Bindings.Sub.refl _
  | x :: xs, y :: ys, σ, σ', h => by
    simp only [matchTermPatList, Option.bind_eq_some_iff] at h
    obtain ⟨σ₁, h1, h2⟩ := h
    exact Bindings.Sub.trans (matchTermPat_sub h1) (matchTermPatList_sub h2)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [matchTermPatList] at h
end

-- Soundness, parameterized over any further extension `σ''` of the result (so
-- the list case can reuse a head's equation under the final bindings).
mutual
theorem matchTermPat_subst : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' →
    ∀ σ'', Bindings.Sub σ' σ'' → s.subst σ''.toSubst = q
  | .metaVar p, q, σ, σ', h, σ'', hsub => by
    simp only [matchTermPat] at h
    have hp : σ'.lookup p = some q := Bindings.bind_lookup h
    have hp'' : σ''.lookup p = some q := hsub p q hp
    simp [subst, Bindings.toSubst, hp'']
  | .fresh t, .fresh t', σ, σ', h, σ'', _ => by
    simp only [matchTermPat] at h
    by_cases htt : t = t' <;> simp [htt] at h
    · subst h; simp [subst, htt]
  | .const t, .const t', σ, σ', h, σ'', _ => by
    simp only [matchTermPat] at h
    by_cases htt : t = t' <;> simp [htt] at h
    · subst h; simp [subst, htt]
  | .func f xs, .func g ys, σ, σ', h, σ'', hsub => by
    simp only [matchTermPat] at h
    by_cases hfg : f = g <;> simp only [hfg, ite_true, ite_false] at h
    · subst hfg; simp only [subst_func]
      congr 1; exact matchTermPatList_subst h σ'' hsub
    · simp at h
  | .fresh _, .metaVar _, _, _, h, _, _ | .fresh _, .const _, _, _, h, _, _
  | .fresh _, .func _ _, _, _, h, _, _ | .const _, .metaVar _, _, _, h, _, _
  | .const _, .fresh _, _, _, h, _, _ | .const _, .func _ _, _, _, h, _, _
  | .func _ _, .metaVar _, _, _, h, _, _ | .func _ _, .fresh _, _, _, h, _, _
  | .func _ _, .const _, _, _, h, _, _ => by simp [matchTermPat] at h

theorem matchTermPatList_subst : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' →
    ∀ σ'', Bindings.Sub σ' σ'' → xs.map (subst σ''.toSubst) = ys
  | [], [], σ, σ', h, _, _ => by
    simp only [matchTermPatList, Option.some.injEq] at h; subst h; rfl
  | x :: xs, y :: ys, σ, σ', h, σ'', hsub => by
    simp only [matchTermPatList, Option.bind_eq_some_iff] at h
    obtain ⟨σ₁, h1, h2⟩ := h
    simp only [List.map_cons]
    rw [matchTermPat_subst h1 σ'' (Bindings.Sub.trans (matchTermPatList_sub h2) hsub),
        matchTermPatList_subst h2 σ'' hsub]
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchTermPatList] at h
end

/-- Matcher soundness for terms: a match reconstructs the query. -/
theorem matchTermPat_sound {s q : Sig.GTermPattern} {σ' : Bindings Sig}
    (h : matchTermPat s q [] = some σ') : s.subst σ'.toSubst = q :=
  matchTermPat_subst h σ' (Bindings.Sub.refl _)

end GTermPattern

-- ============================================================================
-- Fact / action matcher soundness
-- ============================================================================

namespace GFactPattern

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

theorem matchFactPat_sound {s q : GFactPattern Sig} {σ' : Bindings Sig}
    (h : matchFactPat s q [] = some σ') : s.subst σ'.toSubst = q := by
  cases s <;> cases q <;> simp only [matchFactPat] at h <;>
    first
      | (rename_i a b; simp only [subst]; rw [GTermPattern.matchTermPat_sound h])
      | (rename_i s as s' bs
         by_cases hs : s = s' <;> simp only [hs, ite_true, ite_false] at h
         · subst hs; simp only [subst]
           congr 1
           exact GTermPattern.matchTermPatList_subst h σ' (Bindings.Sub.refl _)
         · simp at h)
      | simp at h

end GFactPattern

namespace GActionPattern

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

theorem matchActionPat_sound {s q : GActionPattern Sig} {σ' : Bindings Sig}
    (h : matchActionPat s q [] = some σ') : s.subst σ'.toSubst = q := by
  cases s <;> cases q <;> simp only [matchActionPat] at h <;>
    first
      | (rename_i a b; simp only [subst]; rw [GTermPattern.matchTermPat_sound h])
      | (rename_i s as s' bs
         by_cases hs : s = s' <;> simp only [hs, ite_true, ite_false] at h
         · subst hs; simp only [subst]
           congr 1
           exact GTermPattern.matchTermPatList_subst h σ' (Bindings.Sub.refl _)
         · simp at h)
      | simp at h

end GActionPattern

end Tamalean.Spec
