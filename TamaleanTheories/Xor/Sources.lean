import TamaleanTheories.Xor.Theory
import TamaleanCore.TheorySources

/-!
# `KU` sources over xor

Like the DH group, xor has collapse rules, and its one-step `KU` source analysis fails
in the same way: from `KU(h(a) ⊕ k)` and `KU(k)` the attacker concludes `KU(h(a))`.  The
alien-head law `NormOpaqueOccurs` holds — an `xr` node normalizes to a non-xor-headed term
only when the parity list is that single atom, which came from flattening an argument —
and the theory-generic `ku_opaque_sources_weak` then gives the three-way analysis.
-/

namespace TamaleanTheories.Xor

open TamaleanCore TamaleanCore.Normalization TamaleanCore.Sorted

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

/-- `xorTop` yields an alien-headed term only by exposing it. -/
theorem xorTop_alien {f : TSig.FunSym} {args : List (GTerm TSig)} {g : TSig.FunSym}
    {bs : List (GTerm TSig)} (hf : f = xr ∨ f = zr) (hgx : g ≠ xr) (hgz : g ≠ zr)
    (h : xorTop xr zr f args = .func g bs) : ∃ a ∈ args, (GTerm.func g bs).IsSubterm a := by
  by_cases hfx : f = xr ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hfx
    match args, hl with
    | [a, b], _ =>
        rw [xorTop_xr] at h
        have hmem := mem_of_mem_parity (ACU.encode_eq_alien hgx hgz h)
        rcases List.mem_append.mp hmem with h' | h'
        · exact ⟨a, by simp, isSubterm_of_mem_xflat h'⟩
        · exact ⟨b, by simp, isSubterm_of_mem_xflat h'⟩
  · rw [xorTop_id f args hfx] at h
    injection h with h1
    subst h1
    rcases hf with rfl | rfl
    · exact (hgx rfl).elim
    · exact (hgz rfl).elim

/-- **The alien-head law** for xor, with "in the theory" read off the clash gate. -/
theorem xorTop_opaque_occurs :
    NormOpaqueOccurs (norm (xorTop xr zr)) (fun f => !(xorTheory xr zr).isOpaque f) := by
  intro f args hf g bs h hg
  rw [norm_func] at h
  have hf' : f = xr ∨ f = zr := by
    simp only [xorTheory, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq] at hf
    exact hf
  have hg' : g ≠ xr ∧ g ≠ zr := by
    simpa [xorTheory] using hg
  obtain ⟨a', ha', hsub⟩ := xorTop_alien xr zr hf' hg'.1 hg'.2 h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  exact ⟨a, ha, hsub⟩

variable {Sig : GProtocolSignature}

theorem theory_opaque_occurs (xr zr : Sig.FunSym) :
    NormOpaqueOccurs (theory Sig xr zr).normTerm (fun f => !(xorTheory xr zr).isOpaque f) :=
  xorTop_opaque_occurs xr zr

/-- **`KU` sources at any non-xor constructor.**  Coerced from `KD`, built from the
arguments, or collapsed out of an earlier-known term containing it (`f(args) ⊕ k` with
`k` known). -/
theorem ku_opaque_sources
    {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    {xr zr : Sig.FunSym} (hth : registry.theory = theory Sig xr zr)
    (f : Sig.FunSym) (hf : (xorTheory xr zr).isOpaque f = true) (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u := by
  refine TamaleanCore.ku_opaque_sources_weak hstd (fun g => !(xorTheory xr zr).isOpaque g)
    ?_ ?_ f (by simpa using hf) args htr hpre hKU
  · rw [hth]; exact theory_opaque_occurs xr zr
  · intro g hg as
    rw [hth]
    exact (xorTheory xr zr).gated.argwise g (by simpa using hg) as

end TamaleanTheories.Xor
