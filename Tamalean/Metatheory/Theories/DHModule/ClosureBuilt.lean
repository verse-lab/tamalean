module

public import Tamalean.Metatheory.Theories.DHModule.Monomials
public import Tamalean.Metatheory.NonRedundant.Known
public import Tamalean.Metatheory.Normalized.Constructible

/-!
# Sums built without theory deconstructions

A monomial is **multiplied** in a state (`Multiplied`) when the attacker can build it by
multiplying monomials it knows and ring atoms without a fresh name.  Under a mode that builds from
public names, a block then makes known each multiplied monomial (`Multiplied.builds`) and each
normal form all of whose monomials are multiplied (`closes_of_multiplied`).  The block keeps the
mode's invariant whatever the tests admit, so under tests that refuse the deconstructions at
`add`, `neg` and `mult` it takes none of them.  The ring is any of the exponent ring's shape in a
carrier that computes it (`NormalForm.RingCarrier`), with its symbols among the theory's and `mult`
commutative in the carrier.  Importing this module puts Mathlib's `MvPolynomial` notation in
scope, as `DHModule.Monomials` does.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom)
open Tamalean.Metatheory.Theories.ExpRing (expo)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A multiplied monomial** in the state `s`, as an exponent vector: a sum of the exponent vectors
of normal monomials known in `s`, and of normal ring atoms without a fresh name that have a
construction. -/
inductive Multiplied (T : GTheory Sig) (S : ExpRingSyms Sig.toGTermSignature) (s : GState Sig) :
    (Sig.GTerm →₀ ℕ) → Prop
  | zero : Multiplied T S s 0
  | known {m : Sig.GTerm} : T.normTerm m = m → IsGAtom S.add S.neg S.zero m → Known s m →
      Multiplied T S s (expo S m)
  | atom {a : Sig.GTerm} : T.normTerm a = a → IsRingAtom S a → a.freshFree = true →
      a.Constructible → Multiplied T S s (Finsupp.single a 1)
  | add {e₁ e₂ : Sig.GTerm →₀ ℕ} : Multiplied T S s e₁ → Multiplied T S s e₂ →
      Multiplied T S s (e₁ + e₂)

/-- A monomial multiplied in a state is multiplied in every state that knows more. -/
theorem Multiplied.mono {T : GTheory Sig} {S : ExpRingSyms Sig.toGTermSignature}
    {s s' : GState Sig} (h : s.persistent ⊆ s'.persistent) {e : Sig.GTerm →₀ ℕ}
    (he : Multiplied T S s e) : Multiplied T S s' e := by
  induction he with
  | zero => exact .zero
  | known hn ha hk => exact .known hn ha (hk.mono h)
  | atom hn ha hf hc => exact .atom hn ha hf hc
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

/-! ## Building a multiplied normal form -/

section Built

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : ExpRingSyms Sig.toGTermSignature}

omit [Destructors Sig.toGTermSignature] in
/-- `one`'s exponent vector is zero. -/
theorem expo_one : expo S (.func S.one [] : Sig.GTerm) = 0 := by
  simp [expo, ACU.xflat_unit]

omit [Destructors Sig.toGTermSignature] in
/-- A ring atom's exponent vector is the atom once. -/
theorem expo_of_ringAtom {a : Sig.GTerm} (ha : IsRingAtom S a) :
    expo S a = Finsupp.single a 1 := by
  simp [expo, ACU.xflat_atom ha.2, Multiset.toFinsupp_singleton]

/-- Two normal monomials with the same exponent vector are equal. -/
theorem eq_of_expo {T : GTheory Sig} (h : NormalForm.RingCarrier T S) {m n : Sig.GTerm}
    (hm : T.normTerm m = m) (hn : T.normTerm n = n)
    (ham : IsGAtom S.add S.neg S.zero m) (han : IsGAtom S.add S.neg S.zero n)
    (he : expo S m = expo S n) : m = n := by
  obtain ⟨R, hT, hR⟩ := h
  exact (isMono_of_gatom (NormalForm.RingCarrier.isPoly ⟨R, hT, hR⟩ hT hR hm) ham).eq_of_expo
    (isMono_of_gatom (NormalForm.RingCarrier.isPoly ⟨R, hT, hR⟩ hT hR hn) han) he

variable {nf : List (Sig.FunSym × Sig.FunSym)} (C : Requirements registry nf)
  (h : NormalForm.RingCarrier registry.theory S)
  (hring : ∀ f, NormalForm.RingSym S f → C.normal.inT f = true)
  (hcomm : S.mult ∈ registry.theory.commutative)
  {D : TheoryDeduction Sig} (hD : C.SameConstructions D) {M : Mode registry D}
  (hpub : M.BuildsPublic)

include h hring hcomm hD hpub in
/-- **A multiplied monomial is made known by a block**: it is the exponent vector of a normal
monomial that a block of the mode makes known after every run that knows what the state knows.
A known monomial needs no step, an atom is built from public names (`Mode.BuildsPublic`), `one`
is a construction, and two monomials other than `one` are multiplied by a normal construction at
`mult` (`normalApp_mult_monomials`). -/
theorem Multiplied.builds {t : GState Sig} {e : Sig.GTerm →₀ ℕ}
    (he : Multiplied registry.theory S t e) :
    ∃ m, registry.theory.normTerm m = m ∧ IsGAtom S.add S.neg S.zero m ∧ expo S m = e ∧
      ∀ {acc : GDetailedTrace Sig} {t' : GState Sig}, GSteps registry initialState acc t' →
        M.Inv acc → t.persistent ⊆ t'.persistent →
        ∃ blk t'', M.Ext acc t' blk t'' ∧ Known t'' m := by
  obtain ⟨hmar, honear⟩ := Requirements.arities_mult S
  have hmult : C.normal.inT S.mult = true := hring _ (.inr (.inr (.inr (.inl rfl))))
  have hone : C.normal.inT S.one = true := hring _ (.inr (.inr (.inr (.inr rfl))))
  induction he with
  | zero =>
      refine ⟨.func S.one [], h.normTerm_one, ?_, expo_one, fun hacc hnd _ => ?_⟩
      · exact DHGroup.isGAtom_func (by simp) (by simp) fun h' => S.zero_ne_one h'.1.symm
      · obtain ⟨blk, t'', he', hk⟩ := Mode.closes_of_normal (M := M) (args := []) hacc hnd
          (hD.inT _ hone) (by simp [honear]) (by simp)
          (hD.normalApp_of_normal hone h.normTerm_one)
        exact ⟨blk, t'', he', by rwa [h.normTerm_one] at hk⟩
  | known hn ha hk =>
      exact ⟨_, hn, ha, rfl, fun _ hnd hsub => ⟨[], _, M.refl hnd _, hk.mono hsub⟩⟩
  | atom hn ha hf hc =>
      refine ⟨_, hn, ha.1, expo_of_ringAtom ha, fun hacc hnd _ => ?_⟩
      obtain ⟨blk, t'', he', hKU⟩ := hpub hacc hnd hn hf hc
      exact ⟨blk, t'', he', .inl hKU⟩
  | add _ _ ih₁ ih₂ =>
      obtain ⟨m₁, hn₁, ha₁, rfl, hb₁⟩ := ih₁
      obtain ⟨m₂, hn₂, ha₂, rfl, hb₂⟩ := ih₂
      by_cases ho₁ : m₁ = .func S.one []
      · subst ho₁
        exact ⟨m₂, hn₂, ha₂, by rw [expo_one, zero_add], hb₂⟩
      by_cases ho₂ : m₂ = .func S.one []
      · subst ho₂
        exact ⟨m₁, hn₁, ha₁, by rw [expo_one, add_zero], hb₁⟩
      have hN := normalApp_mult_monomials h hcomm hn₁ hn₂ ha₁ ha₂ ho₁ ho₂
      refine ⟨registry.theory.normTerm (.func S.mult [m₁, m₂]),
        registry.theory.normTerm_idempotent _, ?_, ?_, fun {acc t'} hacc hnd hsub => ?_⟩
      · have hN' := hN
        simp only [normalApp, decide_eq_true_eq] at hN'
        obtain ⟨bs, hbs⟩ := registry.theory.acCanon_law.head S.mult [m₁, m₂]
        rw [hN', hbs]
        exact DHGroup.isGAtom_func (fun h' => S.add_ne_mult h'.1.symm)
          (fun h' => S.neg_ne_mult h'.1.symm) (fun h' => S.zero_ne_mult h'.1.symm)
      · rw [normTerm_mult_monomials h hn₁ hn₂ ha₁ ha₂, ExpRing.expo_mulN]
      · obtain ⟨blk₁, t₁, he₁, hk₁⟩ := Mode.knowAll hnd [m₁, m₂] fun x hx {blk t₁} he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hb₁ (he.steps hacc) he.criterion fun _ hf => he.le.2 (hsub hf)
          · exact hb₂ (he.steps hacc) he.criterion fun _ hf => he.le.2 (hsub hf)
        obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_normal (M := M) (args := [m₁, m₂])
          (he₁.steps hacc) he₁.criterion (hD.inT _ hmult) (by simp [hmar])
          (fun a ha => ⟨by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hn₁
            · exact hn₂, hk₁ a ha⟩)
          (by rw [hD.normalApp _ hmult]; exact hN)
        exact ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, hk₂⟩

include h hring hcomm hD hpub in
/-- **A normal form all of whose monomials are multiplied is made known** by a block of the mode
after the run: its monomials (`Multiplied.builds`), then their sum
(`NormalForm.Requirements.atomsCloses`). -/
theorem closes_of_multiplied {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc) {c : Sig.GTerm}
    (hc : registry.theory.normTerm c = c)
    (hm : ∀ e ∈ monomials S c, Multiplied registry.theory S t e) :
    ∃ blk t', M.Ext acc t blk t' ∧ Known t' c := by
  have hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧
      C.normal.inT S.zero = true :=
    ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
  obtain ⟨L, hLc, hL⟩ := sval_monomials h hc
  -- each monomial, all known after one block
  obtain ⟨blk₁, t₁, he₁, hk₁⟩ := Mode.knowAll hnd (L.map Prod.snd) fun x hx {blk t₁} he => by
    obtain ⟨e, heL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hn, ha, hmem⟩ := hL e heL
    obtain ⟨m, hmn, hma, hme, hb⟩ := (hm _ hmem).builds C h hring hcomm hD hpub
    rw [← eq_of_expo h hmn hn hma ha hme]
    exact hb (he.steps hacc) he.criterion he.le.2
  -- their sum
  obtain ⟨blk₂, t₂, he₂, hk₂⟩ := C.atomsCloses h.toGroup hsyms hD (he₁.steps hacc)
    he₁.criterion L fun e he => ⟨(hL e he).1, hk₁ _ (List.mem_map_of_mem he), (hL e he).2.1⟩
  exact ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, hLc ▸ hk₂⟩

end Built

end Tamalean.Metatheory.Theories.DHModule
