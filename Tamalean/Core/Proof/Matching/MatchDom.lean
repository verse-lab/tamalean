module

public import Tamalean.Engine.Proof.Matching.Match
public import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# Match domain: a successful match binds only metas of the matched pattern

`matchFactPat src F [] = some σ → σ.lookup id = some _ → id ∈ src.metas`.

This is the invariant the unification chase needs: a determined parameter is
bound by `σ` (so it stays a query subpattern), and an *undetermined* one is
*not* in `σ` (so it gets renamed to a fresh meta).  Together with the matcher's
own soundness it lets the soundness proof split a premise's metas cleanly into
"bound, use the bindings" and "fresh, use the trace value".
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

namespace Bindings

@[simp] theorem lookup_nil (id : TermMetaId) : ([] : Bindings Sig).lookup id = none := rfl

/-- `bind` only ever adds `p` to the domain. -/
theorem bind_dom {p : TermMetaId} {q : Sig.GTermPattern} {σ σ' : Bindings Sig}
    (h : σ.bind p q = some σ') (id : TermMetaId) (hid : (σ'.lookup id).isSome) :
    (σ.lookup id).isSome ∨ id = p := by
  unfold bind at h
  cases hl : σ.lookup p with
  | some old =>
    rw [hl] at h
    by_cases he : old = q <;> simp [he] at h
    · subst h; exact .inl hid
  | none =>
    rw [hl] at h
    simp only [Option.some.injEq] at h; subst h
    rw [lookup_cons] at hid
    by_cases hpi : p = id
    · exact .inr hpi.symm
    · simp [hpi] at hid; exact .inl hid

end Bindings

namespace GTermPattern

mutual

/-- A successful term match binds only metas of `s` (beyond what `σ` already had). -/
theorem matchTermPat_dom : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → ∀ id, (σ'.lookup id).isSome →
      (σ.lookup id).isSome ∨ id ∈ s.metas
  | .metaVar p, q, σ, σ', h, id, hid => by
    simp only [matchTermPat] at h
    rcases Bindings.bind_dom h id hid with h1 | h1
    · exact .inl h1
    · exact .inr (by subst h1; simp [metas])
  | .fresh t, .fresh t', σ, σ', h, id, hid => by
    simp only [matchTermPat] at h
    by_cases htt : t = t' <;> simp [htt] at h
    · subst h; exact .inl hid
  | .const t, .const t', σ, σ', h, id, hid => by
    simp only [matchTermPat] at h
    by_cases htt : t = t' <;> simp [htt] at h
    · subst h; exact .inl hid
  | .func f xs, .func g ys, σ, σ', h, id, hid => by
    simp only [matchTermPat] at h
    by_cases hfg : f = g <;> simp only [hfg, ite_true, ite_false] at h
    · rcases matchTermPatList_dom h id hid with h1 | h1
      · exact .inl h1
      · exact .inr (by simpa [metas_func] using h1)
    · simp at h
  | .fresh _, .metaVar _, _, _, h, _, _ | .fresh _, .const _, _, _, h, _, _
  | .fresh _, .func _ _, _, _, h, _, _ | .const _, .metaVar _, _, _, h, _, _
  | .const _, .fresh _, _, _, h, _, _ | .const _, .func _ _, _, _, h, _, _
  | .func _ _, .metaVar _, _, _, h, _, _ | .func _ _, .fresh _, _, _, h, _, _
  | .func _ _, .const _, _, _, h, _, _ => by simp [matchTermPat] at h

theorem matchTermPatList_dom : ∀ {xs ys : List (GTermPattern Sig.toGTermSignature)}
    {σ σ' : Bindings Sig}, matchTermPatList xs ys σ = some σ' → ∀ id, (σ'.lookup id).isSome →
      (σ.lookup id).isSome ∨ id ∈ xs.flatMap metas
  | [], [], σ, σ', h, id, hid => by
    simp only [matchTermPatList, Option.some.injEq] at h; subst h; exact .inl hid
  | x :: xs, y :: ys, σ, σ', h, id, hid => by
    simp only [matchTermPatList, Option.bind_eq_some_iff] at h
    obtain ⟨σ₁, h1, h2⟩ := h
    rcases matchTermPatList_dom h2 id hid with hh | hh
    · rcases matchTermPat_dom h1 id hh with hhh | hhh
      · exact .inl hhh
      · exact .inr (by simp only [List.flatMap_cons, List.mem_append]; exact .inl hhh)
    · exact .inr (by simp only [List.flatMap_cons, List.mem_append]; exact .inr hh)
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchTermPatList] at h

end

end GTermPattern

/-- A successful fact match (from empty) binds only metas of `src`. -/
theorem matchFactPat_dom {src q : GFactPattern Sig} {σ : Bindings Sig}
    (h : matchFactPat src q [] = some σ) (id : TermMetaId) (hid : (σ.lookup id).isSome) :
    id ∈ src.metas := by
  cases src <;> cases q <;> simp only [matchFactPat] at h <;>
    first
      | injection h
      | (rename_i s as s' bs
         by_cases hs : s = s' <;> simp only [hs, ite_true, ite_false] at h <;>
           first
             | injection h
             | (rcases GTermPattern.matchTermPatList_dom h id hid with h1 | h1 <;>
                 first
                   | simpa only [GFactPattern.metas] using h1
                   | simp [Bindings.lookup] at h1))
      | (rcases GTermPattern.matchTermPat_dom h id hid with h1 | h1 <;>
          first
            | simpa only [GFactPattern.metas] using h1
            | simp [Bindings.lookup] at h1)

/-- A successful action match (from empty) binds only metas of `src`. -/
theorem matchActionPat_dom {src q : GActionPattern Sig} {σ : Bindings Sig}
    (h : matchActionPat src q [] = some σ) (id : TermMetaId) (hid : (σ.lookup id).isSome) :
    id ∈ src.metas := by
  cases src <;> cases q <;> simp only [matchActionPat] at h <;>
    first
      | injection h
      | (rename_i s as s' bs
         by_cases hs : s = s' <;> simp only [hs, ite_true, ite_false] at h <;>
           first
             | injection h
             | (rcases GTermPattern.matchTermPatList_dom h id hid with h1 | h1 <;>
                 first
                   | simpa only [GActionPattern.metas] using h1
                   | simp [Bindings.lookup] at h1))
      | (rcases GTermPattern.matchTermPat_dom h id hid with h1 | h1 <;>
          first
            | simpa only [GActionPattern.metas] using h1
            | simp [Bindings.lookup] at h1)

end Tamalean.Core
