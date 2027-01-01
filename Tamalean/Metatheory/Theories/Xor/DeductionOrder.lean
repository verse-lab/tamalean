module

public import Tamalean.Metatheory.Theories.Xor.NormalDeduction
public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder

/-!
# Deconstruction before construction under xor: the block

What xor supplies for the first pass of deconstruction before construction with normal deduction
(`DeductionOrder.OrderClosure`, `RedundancyDeductionOrder.lean`): the steps that answer
`d_xor_0(x, k)` where the new run has `x` only as `KU`, or has its `KD` from another `d_xor_0`.
The step concludes `KD((x ⊕ k)↓)`, and normal deduction admits no other step that does: `x` was
built by `ku_xor` from parts that need not be the summands the key cancels.  The block makes
`(x ⊕ k)↓` known as normal deduction's closure does (`DeductionClosure.lean`), by the **leaves**
of `x` and of `k` read off the new run, and then derives its `KU`:

* the sum of the leaves is made known by `ku_xor` where the two parts share no summand, and by
  `d_xor_0` on an extracted leaf where they share one (`sumBlockKU`), as `sumBlock` does; this is
  why the block deconstructs at `⊕` (`OrderClosure.unfollowed`).  After `KU(~a ⊕ ~b)` is built from
  `~a` and `~b` and its `KD` dropped, `d_xor_0(~a ⊕ ~b, ~b ⊕ ~c)` on a received `~b ⊕ ~c` is
  answered by `d_xor_0(~b ⊕ ~c, ~b)` and `ku_xor(~c, ~a)`: the run knows `~c` only inside
  `~b ⊕ ~c`, and no construction cancels `~b`;
* a part the run has only as `KD` gets its `KU` by the derivation that projects only what the run
  does not know (`DeductionOrder.kuFromKD`), never by a `coerce` of a pair: the pass comes after
  pairing, where normal deduction's closure coerces;
* a `d_xor_0` is emitted only for a sum the run does not know, so that no `KD` of a term comes
  after its `KU`; and with the flag of fresh names, a sum without a fresh name is built from
  public names instead (`constructKU`), so that the run concludes no `KD` of such a term.

The block is proved locally (`Local.localOrderClosure`), as normal deduction's closure is.
`DeductionRequirements.order` assembles the requirements of the criterion from those of normal
deduction, of the commutative criterion and the check that the carrier's commutative symbols are
xor's (`⊕`), which the kernel decides.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff)
open Tamalean.Metatheory.DeductionOrder (Kept Grows GrowsBy kuFromKD kuFromKD_spec)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The blocks -/

section Blocks

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry))
  {xr zr : Sig.FunSym} (K : Constructors xr zr)

/-- **`KU` of a known term, after the run `cur`**: nothing where the run has it; its derivation
from `KD` otherwise (`kuFromKD`, with the flag of fresh names). -/
def kuOf (fresh : Bool) (cur : GDetailedTrace Sig) (u : Sig.GTerm) : GDetailedTrace Sig :=
  if kuConcludedIn cur u then [] else kuFromKD registry heads fresh cur u

/-- **The block that makes the sum of a list of leaves known, after the run `cur`**, with the
fuel `n`, keeping what the first pass keeps: as `sumBlock`, with `kuOf` where `sumBlock` coerces;
with `fresh`, the construction from public names of a sum without a fresh name; and
`d_xor_0(ℓ, v)` only where the sum is not known after `v` is. -/
def sumBlockKU (fresh : Bool) : Nat → GDetailedTrace Sig → List Sig.GTerm → GDetailedTrace Sig
  | 0, cur, _ => if knownIn cur (.func zr []) then [] else [kuZero registry K]
  | n + 1, cur, L =>
      if knownIn cur (xsum registry.theory xr zr L) then []
      else if xsum registry.theory xr zr L = .func zr [] then [kuZero registry K]
      else if fresh && (xsum registry.theory xr zr L).freshFree then
        constructKU registry (xsum registry.theory xr zr L)
      else
        match (xflat xr zr (xsum registry.theory xr zr L)).head? with
        | none => []
        | some σ =>
            match L.find? (fun ℓ => (xflat xr zr ℓ).contains σ) with
            | none => []
            | some ℓ =>
                if disjointSums xr zr (xsum registry.theory xr zr (L.erase ℓ)) ℓ then
                  sumBlockKU fresh n cur (L.erase ℓ) ++
                    (kuOf registry heads fresh (cur ++ sumBlockKU fresh n cur (L.erase ℓ))
                        (xsum registry.theory xr zr (L.erase ℓ)) ++
                      (kuOf registry heads fresh
                          (cur ++ sumBlockKU fresh n cur (L.erase ℓ) ++
                            kuOf registry heads fresh (cur ++ sumBlockKU fresh n cur (L.erase ℓ))
                              (xsum registry.theory xr zr (L.erase ℓ))) ℓ ++
                        [kuXor registry K (xsum registry.theory xr zr (L.erase ℓ)) ℓ]))
                else
                  sumBlockKU fresh n cur (L.erase ℓ) ++
                    (kuOf registry heads fresh (cur ++ sumBlockKU fresh n cur (L.erase ℓ))
                        (xsum registry.theory xr zr (L.erase ℓ)) ++
                      if knownIn (cur ++ sumBlockKU fresh n cur (L.erase ℓ) ++
                          kuOf registry heads fresh (cur ++ sumBlockKU fresh n cur (L.erase ℓ))
                            (xsum registry.theory xr zr (L.erase ℓ)))
                          (xsum registry.theory xr zr L) then []
                      else [dXor registry K ℓ (xsum registry.theory xr zr (L.erase ℓ))])

/-- The leaves of the two premises of `d_xor_0(x, k)`, read off the run `acc`. -/
def orderLeaves (acc : GDetailedTrace Sig) (st : GStep Sig) : List Sig.GTerm :=
  leaves registry.theory xr zr acc (registry.theory.normTerm (st.valuation ⟨0⟩)) ++
    leaves registry.theory xr zr acc (registry.theory.normTerm (st.valuation ⟨1⟩))

/-- **The block for `d_xor_0(x, k)`**: the sum of the leaves of `x` and `k`, then its `KU`. -/
def orderBlock (fresh : Bool) (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  sumBlockKU registry heads K fresh (orderLeaves registry (xr := xr) (zr := zr) acc st).length acc
      (orderLeaves registry (xr := xr) (zr := zr) acc st) ++
    kuOf registry heads fresh
      (acc ++ sumBlockKU registry heads K fresh
        (orderLeaves registry (xr := xr) (zr := zr) acc st).length acc
        (orderLeaves registry (xr := xr) (zr := zr) acc st))
      (xsum registry.theory xr zr (orderLeaves registry (xr := xr) (zr := zr) acc st))

end Blocks

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}
  (C : Local registry xr zr) (heads : List (TransparentHead registry))

/-! ## The steps, and what each keeps -/

include C in
/-- **`KU` of a known term** is made known by steps that keep what the run keeps. -/
theorem kuOf_grows {D : TheoryDeduction Sig}
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) {cur : GDetailedTrace Sig}
    {t : GState Sig} (hcur : GSteps registry initialState cur t)
    (hk : Kept registry D heads fresh cur) {u : Sig.GTerm} (hu : Known t u) :
    ∃ t', Grows registry D heads fresh cur t (kuOf registry heads fresh cur u) t' ∧
      GFact.KU u ∈ t'.persistent := by
  unfold kuOf
  by_cases h : kuConcludedIn cur u = true
  · rw [ite_eq_left h]
    exact ⟨t, Grows.refl hk t, (ku_mem_iff hcur).mpr h⟩
  · rw [ite_eq_right h]
    have hKD : GFact.KD u ∈ t.persistent :=
      hu.resolve_left fun h' => h ((ku_mem_iff hcur).mp h')
    exact kuFromKD_spec hsing harg C.coerce hF u cur t hcur hk
      (Known.normal hcur hu) hKD

/-- A step of a block that keeps `¬ Unfollowed` is no `d_xor_0`. -/
theorem not_dXor_of_followed {D : TheoryDeduction Sig} (hD : D.AgreesOn (localTests xr zr))
    {st : GStep Sig} (h : ¬ DeductionOrder.Unfollowed D st) :
    st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig xr 0 :=
  fun hr => h ⟨(xr, xr), (hD.notFollows (xr, xr) (.inl (by simp [localTests, deduction,
    xorSymbols]))).mpr (by simp [localTests, deduction]), hr⟩

/-- **`ku_zero`**, as a block that keeps what the run keeps. -/
theorem kuZero_grows {D : TheoryDeduction Sig} (hD : D.AgreesOn (localTests xr zr)) {fresh : Bool}
    {cur : GDetailedTrace Sig} {t : GState Sig}
    (hk : Kept registry D heads fresh cur) :
    ∃ t', Grows registry D heads fresh cur t [kuZero registry C.constructors] t' ∧
      GFact.KU (.func zr []) ∈ t'.persistent := by
  obtain ⟨t', e, hKU⟩ := C.kuZero_extends hD (t := t) hk.deduction
  exact ⟨t', Grows.of_extends hk e fun st hst => by
    rw [List.mem_singleton.mp hst]
    exact DeductionOrder.construction_plain (g := zr) rfl, hKU⟩

include C in
/-- **The sum of a list of constructible terms is constructible**, under the carrier's
construction laws. -/
theorem xsum_constructible (hlaws : registry.theory.ConstructionLaws) :
    ∀ L : List Sig.GTerm, (∀ x ∈ L, x.Constructible) →
      (xsum registry.theory xr zr L).Constructible
  | [], _ => GTerm.constructible_func C.constructors.zero (by simp [C.ok.arity_zero]) (by simp)
  | x :: xs, h => by
      have ih := xsum_constructible hlaws xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hc := GTerm.constructible_func (args := [x, xsum registry.theory xr zr xs])
        C.constructors.xor (by simp [C.ok.arity_xor]) fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact h a (List.mem_cons_self ..)
          · exact ih
      exact hlaws.constructible _ hc.1 hc.2

/-- A known term of a run is constructible, where the registry has what building a term from
public names needs. -/
theorem known_constructible {D : TheoryDeduction Sig} (hF : DeductionOrder.FreshFacts registry D)
    {cur : GDetailedTrace Sig} {t : GState Sig} (hcur : GSteps registry initialState cur t)
    {u : Sig.GTerm} (hu : Known t u) : u.Constructible := by
  rcases hu with h | h
  · exact hF.reachable hcur _ (GState.mem_def.mpr (.inr h)) u (by simp [GFact.terms])
  · exact hF.reachable hcur _ (GState.mem_def.mpr (.inr h)) u (by simp [GFact.terms])

/-! ## The sum of a list of leaves -/

/-- **The sum of a list of leaves is made known**, after a run that keeps what the first pass
keeps and on which every term of the list is a leaf, by a block that keeps it too, every xor
deconstruction of which concludes a term that was not known. -/
theorem sumBlockKU_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn (localTests xr zr))
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) :
    ∀ (n : Nat) (L : List Sig.GTerm) {cur : GDetailedTrace Sig} {t : GState Sig},
    L.length ≤ n → GSteps registry initialState cur t →
    Kept registry D heads fresh cur → (∀ ℓ ∈ L, Leaf registry xr zr cur t ℓ) →
    ∃ t', GrowsBy registry D heads true fresh cur t
        (sumBlockKU registry heads C.constructors fresh n cur L) t' ∧
      Known t' (xsum registry.theory xr zr L) ∧
      ∀ a ∈ sumBlockKU registry heads C.constructors fresh n cur L,
        a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig xr 0 →
        ∀ u, GFact.KD u ∈ a.conclusion → ¬ Known t u
  | 0, L, cur, t, hlen, hcur, hk, _ => by
      obtain rfl : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      simp only [sumBlockKU]
      split
      · rename_i hkn
        exact ⟨t, (Grows.refl hk t).toBy true, (known_iff hcur).mpr hkn,
          fun _ h => absurd h List.not_mem_nil⟩
      · obtain ⟨t', g, hKU⟩ := C.kuZero_grows heads hD (t := t) hk
        exact ⟨t', g.toBy true, .inl hKU, fun a ha hr =>
          absurd hr (not_dXor_of_followed hD (g.noUnfollowed a ha))⟩
  | n + 1, L, cur, t, hlen, hcur, hk, hL => by
      have hT := C.carrier
      have hidem := registry.theory.normTerm_idempotent
      have hLn : ∀ x ∈ L, registry.theory.normTerm x = x := fun x hx => (hL x hx).1
      have hw := hT.xsum_normal L
      simp only [sumBlockKU]
      split
      · rename_i hkn
        exact ⟨t, (Grows.refl hk t).toBy true, (known_iff hcur).mpr hkn,
          fun _ h => absurd h List.not_mem_nil⟩
      rename_i hkn
      have hkn' : ¬ Known t (xsum registry.theory xr zr L) := fun h =>
        hkn ((known_iff hcur).mp h)
      split
      · rename_i hz
        obtain ⟨t', g, hKU⟩ := C.kuZero_grows heads hD (t := t) hk
        exact ⟨t', g.toBy true, .inl (hz ▸ hKU), fun a ha hr =>
          absurd hr (not_dXor_of_followed hD (g.noUnfollowed a ha))⟩
      rename_i hz
      split
      · -- with fresh names, a sum without one: its construction from public names
        rename_i hff
        rw [Bool.and_eq_true] at hff
        have hF' := hF hff.1
        obtain ⟨t', g, hKU⟩ := DeductionOrder.Grows.ofConstruction hF' hk hw hff.2
          (C.xsum_constructible hF'.laws L fun x hx =>
            known_constructible hF' hcur (hL x hx).2.1)
        exact ⟨t', g.toBy true, .inl hKU, fun a ha hr =>
          absurd hr (not_dXor_of_followed hD (g.noUnfollowed a ha))⟩
      rename_i hff
      -- the first summand of the sum, and a leaf that has it
      have hne := hT.xflat_ne_nil hw hz
      obtain ⟨σ, hσ⟩ : ∃ σ, (xflat xr zr (xsum registry.theory xr zr L)).head? = some σ := by
        cases hh : (xflat xr zr (xsum registry.theory xr zr L)) with
        | nil => exact absurd hh hne
        | cons c cs => exact ⟨c, rfl⟩
      have hσw : σ ∈ xflat xr zr (xsum registry.theory xr zr L) := List.mem_of_head? hσ
      have hσ1 : (xflat xr zr (xsum registry.theory xr zr L)).count σ = 1 := by
        have := List.count_pos_iff.mpr hσw
        have := hT.count_le_one hw σ
        omega
      have hodd : xcountL xr zr σ L % 2 = 1 := by
        rw [← hT.count_xsum hLn σ, hσ1]
      obtain ⟨ℓ, hℓf⟩ : ∃ ℓ, L.find? (fun ℓ => (xflat xr zr ℓ).contains σ) = some ℓ := by
        cases hf : L.find? (fun ℓ => (xflat xr zr ℓ).contains σ) with
        | some ℓ => exact ⟨ℓ, rfl⟩
        | none =>
            exfalso
            have h0 := xcountL_eq_zero (xr := xr) (zr := zr) (u := σ) (L := L) fun x hx hσx => by
              have := List.find?_eq_none.mp hf x hx
              simp [hσx] at this
            rw [h0] at hodd
            cases hodd
      simp only [hσ, hℓf]
      have hℓL : ℓ ∈ L := List.mem_of_find?_eq_some hℓf
      have hσℓ : σ ∈ xflat xr zr ℓ := by simpa using List.find?_some hℓf
      have hleaf := hL ℓ hℓL
      have hℓn := hleaf.1
      have hℓk := hleaf.2.1
      -- the sum of the other leaves first
      generalize hL' : L.erase ℓ = L' at *
      have hperm : L.Perm (ℓ :: L') := hL' ▸ List.perm_cons_erase hℓL
      have hlen' : L'.length ≤ n := by
        have := hperm.length_eq
        simp at this
        omega
      have hL'sub : ∀ x ∈ L', x ∈ L := fun x hx => hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx)
      obtain ⟨t₂, g₁, hKv, hdx₁⟩ := sumBlockKU_spec hD hsing harg hF n L' hlen' hcur hk
        fun x hx => hL x (hL'sub x hx)
      generalize hv : xsum registry.theory xr zr L' = v at *
      have hvn : registry.theory.normTerm v = v := hv ▸ hT.xsum_normal L'
      -- the sum is `v ⊕ ℓ`
      have hcount : ∀ u, (xflat xr zr (xsum registry.theory xr zr L)).count u % 2 =
          ((xflat xr zr v).count u + (xflat xr zr ℓ).count u) % 2 := by
        intro u
        rw [hT.count_xsum hLn u, xcountL_perm hperm, xcountL_cons, ← hv,
          hT.count_xsum (fun x hx => hLn x (hL'sub x hx)) u]
        omega
      have hwvl : xsum registry.theory xr zr L = registry.theory.normTerm (.func xr [v, ℓ]) :=
        hT.eq_of_count_mod hw (hidem _) fun u => by
          rw [hcount u, hT.count_xor hvn hℓn]
          omega
      have hwlv : xsum registry.theory xr zr L = registry.theory.normTerm (.func xr [ℓ, v]) :=
        hT.eq_of_count_mod hw (hidem _) fun u => by
          rw [hcount u, hT.count_xor hℓn hvn]
          omega
      -- `σ` is no summand of `v`, and `v` is not `zero`
      have hσv : σ ∉ xflat xr zr v := by
        intro h
        have h₁ := hcount σ
        rw [hσ1, List.count_eq_one_of_mem (hT.xflat_nodup hvn) h,
          List.count_eq_one_of_mem (hT.xflat_nodup hℓn) hσℓ] at h₁
        cases h₁
      have hvz : v ≠ .func zr [] := by
        rintro rfl
        apply hkn'
        have : xsum registry.theory xr zr L = ℓ := hT.eq_of_count_mod hw hℓn fun u => by
          rw [hcount u, show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero]
          simp
        rw [this]
        exact hℓk
      have hℓz : ℓ ≠ .func zr [] := by
        rintro rfl
        rw [show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero] at hσℓ
        cases hσℓ
      -- `ℓ` is still a leaf after the block
      have hcur₁ := g₁.steps hcur
      have hleaf₁ : Leaf registry xr zr
          (cur ++ sumBlockKU registry heads C.constructors fresh n cur L') t₂ ℓ := by
        refine ⟨hℓn, hℓk.mono g₁.le.2, hleaf.2.2.imp_left fun ⟨hKD, hcl⟩ => ⟨g₁.le.2 hKD, ?_⟩⟩
        intro a ha hr hc
        rcases List.mem_append.mp ha with ha | ha
        · exact hcl a ha hr hc
        · exact hdx₁ a ha hr ℓ hc hℓk
      obtain ⟨t₃, g₂, hKUv⟩ := C.kuOf_grows heads hsing harg hF hcur₁ g₁.kept hKv
      split
      · -- no common summand: `ku_xor(v, ℓ)`
        rename_i hdisj
        obtain ⟨t₄, g₃, hKUℓ⟩ := C.kuOf_grows heads hsing harg hF (g₂.steps hcur₁) g₂.kept
          (hℓk.mono (g₁.le.trans g₂.le).2)
        obtain ⟨t₅, e₄, hKU⟩ := C.kuXor_extends hD g₃.kept.deduction hvn hℓn (g₃.le.2 hKUv) hKUℓ
          (xorNormal_iff.mpr ⟨hvz, hℓz, disjointSums_iff.mp hdisj⟩)
        have g₄ := Grows.of_extends g₃.kept e₄ fun st hst => by
          rw [List.mem_singleton.mp hst]
          exact DeductionOrder.construction_plain (g := xr) rfl
        refine ⟨t₅, g₁.trans ((g₂.trans (g₃.trans g₄)).toBy true), .inl (hwvl ▸ hKU), ?_⟩
        intro a ha hr
        rcases List.mem_append.mp ha with ha | ha
        · exact hdx₁ a ha hr
        rcases List.mem_append.mp ha with ha | ha
        · exact absurd hr (not_dXor_of_followed hD (g₂.noUnfollowed a ha))
        rcases List.mem_append.mp ha with ha | ha
        · exact absurd hr (not_dXor_of_followed hD (g₃.noUnfollowed a ha))
        · exact absurd hr (not_dXor_of_followed hD (g₄.noUnfollowed a ha))
      · -- a common summand: `ℓ` is extracted, and `d_xor_0(ℓ, v)` is admitted
        rename_i hdisj
        have hcur₂ := g₂.steps hcur₁
        split
        · -- the sum is known already
          rename_i hkn₃
          refine ⟨t₃, g₁.trans ((g₂.trans (Grows.refl g₂.kept t₃)).toBy true),
            (known_iff hcur₂).mpr hkn₃, ?_⟩
          intro a ha hr
          rcases List.mem_append.mp ha with ha | ha
          · exact hdx₁ a ha hr
          rcases List.mem_append.mp ha with ha | ha
          · exact absurd hr (not_dXor_of_followed hD (g₂.noUnfollowed a ha))
          · exact absurd ha List.not_mem_nil
        rename_i hkn₃
        have hkn₃' : ¬ Known t₃ (xsum registry.theory xr zr L) := fun h =>
          hkn₃ ((known_iff hcur₂).mp h)
        obtain ⟨x, hxv, hxℓ⟩ : ∃ x ∈ xflat xr zr v, x ∈ xflat xr zr ℓ := by
          by_contra hno
          exact hdisj (disjointSums_iff.mpr fun y hy hyl => hno ⟨y, hy, hyl⟩)
        have hxσ : x ≠ σ := fun h => hσv (h ▸ hxv)
        have hlen2 : ¬ (xflat xr zr ℓ).length ≤ 1 := by
          intro hle
          match hl : xflat xr zr ℓ, hle with
          | [], _ => rw [hl] at hσℓ; cases hσℓ
          | [y], _ =>
              rw [hl, List.mem_singleton] at hσℓ hxℓ
              exact hxσ (hxℓ.trans hσℓ.symm)
        obtain ⟨-, -, hl⟩ := hleaf₁
        obtain ⟨hKDℓ, hclℓ⟩ := hl.resolve_right hlen2
        obtain ⟨t₄, e₃, hKD⟩ := C.dXor_extends hD g₂.kept.deduction hℓn hvn (g₂.le.2 hKDℓ) hKUv
          (admitsKey_iff.mpr ⟨⟨x, hxℓ, hxv⟩, σ, hσℓ, hσv⟩)
          (fun a ha hr hc => by
            rcases List.mem_append.mp ha with ha | ha
            · exact hclℓ a ha hr hc
            · exact absurd hr (not_dXor_of_followed hD (g₂.noUnfollowed a ha)))
        have hrule : (dXor registry C.constructors ℓ v).lawfulRule.rule =
            AttackerRules.kdTheoryRule Sig xr 0 := rfl
        have hi : 0 < Sig.funArity xr := by rw [C.ok.arity_xor]; exact Nat.two_pos
        have hconc : ∀ u, GFact.KD u ∈ (dXor registry C.constructors ℓ v).conclusion →
            u = xsum registry.theory xr zr L := fun u hu => by
          rw [C.dXor_conclusion hu, ← hwlv]
        have g₃ := DeductionOrder.GrowsBy.of_extends_single g₂.kept e₃
          (fun hco => (coerce_ne_kdTheoryRule ((congrArg (·.rule) hco).symm.trans hrule)).elim)
          (fun f _ hf => absurd (kdTheoryRule_inj hi (hrule.symm.trans hf)).2 (by omega))
          (fun u hu => by
            rw [hconc u hu]
            cases h : kuConcludedIn (cur ++ sumBlockKU registry heads C.constructors fresh n cur L' ++
              kuOf registry heads fresh (cur ++ sumBlockKU registry heads C.constructors fresh n cur L')
                v) (xsum registry.theory xr zr L) with
            | false => rfl
            | true => exact absurd (.inl ((ku_mem_iff hcur₂).mpr h)) hkn₃')
          (fun hf u hu => by
            rw [hconc u hu]
            simpa [hf] using hff)
        refine ⟨t₄, g₁.trans ((g₂.toBy true).trans g₃), .inr (hwlv ▸ hKD), ?_⟩
        intro a ha hr u hu
        rcases List.mem_append.mp ha with ha | ha
        · exact hdx₁ a ha hr u hu
        rcases List.mem_append.mp ha with ha | ha
        · exact absurd hr (not_dXor_of_followed hD (g₂.noUnfollowed a ha))
        · rw [List.mem_singleton.mp ha] at hu
          rw [hconc u hu]
          exact fun h => hkn' h

/-! ## The closure -/

include C in
/-- `orderBlock` answers the `d_xor_0` whose `KD` premise the run has only as `KU`, or from
another `d_xor_0`; it may deconstruct at `⊕`. -/
theorem orderBlock_localSpec :
    LocalOrderClosure.Spec registry (localTests xr zr) heads true
      (orderBlock registry heads C.constructors) := by
  intro D hD hl hsing harg fresh acc t st g i hF hacc hk honce hth hg hi hrule hadm hkeys hprem
    hnk
  have hT := C.carrier
  have hidem := registry.theory.normTerm_idempotent
  have ha := hadm g i (hD.inT g hg) hi hrule
  rw [hth, hD.admits g hg] at ha
  simp only [deduction, admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  obtain ⟨⟨hgx, hi0⟩, -⟩ := ha
  subst g i
  have har := C.ok.arity_xor
  -- the two premises are known
  have hKx : Known t (registry.theory.normTerm (st.valuation ⟨0⟩)) := by
    rcases hprem with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact .inl h
    · exact h
  have hKk : Known t (registry.theory.normTerm (st.valuation ⟨1⟩)) :=
    .inl (hkeys 1 (by rw [har]; exact Nat.one_lt_two) (by omega))
  -- what the step concludes
  have hr : registry.theory.normTerm (.func xr (constructionArgs st.valuation xr)) =
      registry.theory.normTerm (.func xr [registry.theory.normTerm (st.valuation ⟨0⟩),
        registry.theory.normTerm (st.valuation ⟨1⟩)]) := by
    refine (registry.theory.normFunc_congr xr _ _ ?_)
    simp [constructionArgs, har, List.range_succ, hidem]
  rw [hr] at hnk ⊢
  obtain ⟨ca, la⟩ := C.leaves_spec hl hacc honce hk.deduction hKx
  obtain ⟨cb, lb⟩ := C.leaves_spec hl hacc honce hk.deduction hKk
  have hLleaf : ∀ ℓ ∈ orderLeaves registry (xr := xr) (zr := zr) acc st,
      Leaf registry xr zr acc t ℓ := by
    intro ℓ hℓ
    rcases List.mem_append.mp hℓ with hℓ | hℓ
    · exact la ℓ hℓ
    · exact lb ℓ hℓ
  have hsum : xsum registry.theory xr zr (orderLeaves registry (xr := xr) (zr := zr) acc st) =
      registry.theory.normTerm (.func xr [registry.theory.normTerm (st.valuation ⟨0⟩),
        registry.theory.normTerm (st.valuation ⟨1⟩)]) :=
    hT.eq_of_count_mod (hT.xsum_normal _) (hidem _) fun u => by
      rw [hT.count_xsum (fun x hx => (hLleaf x hx).1) u, hT.count_xor (hidem _) (hidem _) u,
        orderLeaves, xcountL_append]
      have := ca u
      have := cb u
      omega
  obtain ⟨t₁, g₁, hK, -⟩ := C.sumBlockKU_spec heads hD hsing harg hF _ _ (Nat.le_refl _) hacc hk
    hLleaf
  obtain ⟨t₂, g₂, hKU⟩ := C.kuOf_grows heads hsing harg hF (g₁.steps hacc) g₁.kept hK
  refine ⟨t₂, g₁.trans (g₂.toBy true), ?_⟩
  rw [← hsum]
  exact hKU

include C in
/-- **What xor supplies for deconstruction before construction**: the block for `d_xor_0`
whose `KD` premise the run has only as `KU`, or from another `d_xor_0` (`orderBlock`), which
may deconstruct at `⊕`. -/
def localOrderClosure : LocalOrderClosure registry (localTests xr zr) heads where
  unfollowed := true
  unfollowed_of _ _ := rfl
  exists_block := ⟨_, C.orderBlock_localSpec heads⟩

end Local

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}
  (C : DeductionRequirements registry xr zr) (heads : List (TransparentHead registry))

/-- **What xor supplies for deconstruction before construction**, for a registry over xor. -/
def orderClosure : DeductionOrder.OrderClosure registry C.tests heads where
  unfollowed := true
  exists_block := ⟨orderBlock registry heads C.constructors,
    fun {_ _ _ _ g _} hF hacc hk honce hth hg hi hrule hadm hkeys hprem hnk => by
    have hgX : xorSymbols xr zr g = true := by rw [← C.inT_eq]; exact hg
    refine Local.orderBlock_localSpec C.toLocal heads C.agrees C.landsOff
      C.requirements.notFollows_spec (fun g h => C.normal.not_argwise h) hF hacc hk
      honce hth hgX hi hrule hadm hkeys ?_ hnk
    rcases hprem with h | ⟨hs, hgs, h⟩ | ⟨-, h, -⟩
    · exact .inl h
    · obtain ⟨p, hp, hpg⟩ := hgs
      exact .inr ⟨hs, ⟨p, (C.agrees.notFollows p (.inr (hpg ▸ hgX))).mp hp, hpg⟩, h⟩
    · cases h⟩

/-- **The requirements of deconstruction before construction for a registry over xor**: those
of normal deduction, those of the commutative criterion, the check that the carrier's
commutative symbols are xor's, which the kernel decides, and xor's block (`orderClosure`), for
the transparent heads `heads`. -/
def order (hc : CommutativeDeconstruction.Requirements registry)
    (hcomm : registry.theory.commutative.all C.normal.inT = true) :
    DeductionOrder.Requirements registry heads where
  deduction := C.requirements
  commutative := hc
  commutativeTheory := hcomm
  closure := C.orderClosure heads

end DeductionRequirements

end Tamalean.Metatheory.Theories.Xor
