module

public import Tamalean.Metatheory.Theories.Xor.DeductionOrder
import Tamalean.Metatheory.Theories.Xor.Composable
import Tamalean.Metatheory.Theory.BagCountSound

/-!
# Fresh names under xor

What xor supplies for the first pass of deconstruction before construction with fresh names
(`DeductionOrder.FreshRequirements`, `RedundancyDeductionOrder.lean`), where the pass builds a
term without a fresh name from public names instead of concluding its `KD`:

* **an application of `⊕` that is its own normal form is a normal application**
  (`CancelCarrier.normalApp_of_normal`): its summands are those of its two arguments, each
  once, so the arguments share none, and neither is `zero`, which would make the application
  equal to the other argument, of which it is no subterm.  So the construction of a normal form,
  one application at a time, meets normal deduction;
* **the construction laws of the frontend's carrier** (`constructionLaws_withDestructors`):
  normalizing a destructor-free, well-formed term gives one, without a fresh name when the term
  has none.  At a constructor the layer of the model's equations is xor's normalizing
  constructor, which builds a comb of `⊕` over summands of its arguments, which are their
  subterms, or `zero`; or, at the head of a ground equation (`builtins: xor, signing`), it gives
  the equation's right-hand side, a public constant or a nullary constructor.

`DeductionRequirements.freshOrder` assembles the requirements from these, the check of the rules
and the carrier's laws (`FreshNames.Construction`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## A normal form at `⊕` is a normal application -/

namespace CancelCarrier

variable {T : GTheory Sig} {xr zr : Sig.FunSym}

/-- **An application of xor's symbols that is its own normal form is a normal application**:
at `⊕`, its arguments, which are normal forms, have its summands between them, each once, so
they share none; and neither is `zero`, since the application would then be the other one. -/
theorem normalApp_of_normal (h : CancelCarrier T xr zr) (g : Sig.FunSym)
    (args : List Sig.GTerm) (ht : T.normTerm (.func g args) = .func g args) :
    normalApp xr zr g args = true := by
  match args, ht with
  | [a, b], ht =>
      by_cases hg : g = xr
      · subst g
        have ha : T.normTerm a = a := T.subtermNormal _ a ht (.func (by simp) (.refl a))
        have hb : T.normTerm b = b := T.subtermNormal _ b ht (.func (by simp) (.refl b))
        have hc := h.count_xor ha hb
        rw [ht, xflat_xr] at hc
        simp only [normalApp, ↓reduceIte]
        refine xorNormal_iff.mpr ⟨?_, ?_, fun x hxa hxb => ?_⟩
        · rintro rfl
          have : (.func xr [.func zr [], b] : Sig.GTerm) = b := h.ext_count ht hb fun u => by
            have := hc u
            rw [xflat_xr, List.count_append]
            rw [show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero] at this ⊢
            simp only [List.count_nil, Nat.zero_add] at this ⊢
          have hs := congrArg sizeOf this
          simp at hs
          omega
        · rintro rfl
          have : (.func xr [a, .func zr []] : Sig.GTerm) = a := h.ext_count ht ha fun u => by
            have := hc u
            rw [xflat_xr, List.count_append]
            rw [show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero] at this ⊢
            simp only [List.count_nil, Nat.add_zero] at this ⊢
          have hs := congrArg sizeOf this
          simp at hs
          omega
        · have h₁ := hc x
          rw [List.count_append] at h₁
          have h₂ := List.count_pos_iff.mpr hxa
          have h₃ := List.count_pos_iff.mpr hxb
          omega
      · simp [normalApp, hg]
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _ :: _, _ => rfl

end CancelCarrier

/-! ## The construction laws of the carrier -/

/-- **The two symbols of xor are constructors, at their arities**: decidable. -/
@[expose] def xorSymbolsB (xr zr : Sig.FunSym) : Bool :=
  !Sig.isDestructor xr && !Sig.isDestructor zr && decide (Sig.funArity xr = 2) &&
    decide (Sig.funArity zr = 0)

section Laws

variable {xr zr : Sig.FunSym} (hS : xorSymbolsB xr zr = true)
include hS

omit hS in
/-- **xor's normalizing constructor keeps a property of terms** that every subterm of a term
that has it has, that `zero` has, and that an application of `⊕` to two terms that have it has:
at `⊕` it builds a comb of `⊕` over summands of its arguments, which are their subterms, or
`zero`. -/
theorem xorTop_closed (Q : Sig.GTerm → Prop)
    (hsub : ∀ {u t : Sig.GTerm}, u.IsSubterm t → Q t → Q u) (hzero : Q (.func zr []))
    (hxor : ∀ a b, Q a → Q b → Q (.func xr [a, b])) (f : Sig.FunSym) (args : List Sig.GTerm)
    (hargs : ∀ a ∈ args, Q a) (hdef : Q (.func f args)) : Q (xorTop xr zr f args) := by
  by_cases hfx : f = xr ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := hfx
    subst f
    match args, hl with
    | [a, b], _ =>
        rw [xorTop_xr]
        have hel : ∀ e ∈ parity (xflat xr zr a ++ xflat xr zr b), Q e := by
          intro e he
          rcases List.mem_append.mp (mem_of_mem_parity he) with h | h
          · exact hsub (isSubterm_of_mem_xflat h) (hargs a (by simp))
          · exact hsub (isSubterm_of_mem_xflat h) (hargs b (by simp))
        generalize parity (xflat xr zr a ++ xflat xr zr b) = l at hel
        match l, hel with
        | [], _ => exact hzero
        | c :: cs, hel =>
            show Q (Spine.rebuild xr c cs)
            have : ∀ (cs : List Sig.GTerm) (c : Sig.GTerm), Q c → (∀ e ∈ cs, Q e) →
                Q (Spine.rebuild xr c cs) := by
              intro cs
              induction cs with
              | nil => intro c hc _; exact hc
              | cons d ds ih =>
                  intro c hc hds
                  exact ih _ (hxor c d hc (hds d (by simp))) fun e he => hds e (by simp [he])
            exact this cs c (hel c (by simp)) fun e he => hel e (by simp [he])
  · rw [xorTop_id f args hfx]
    exact hdef

/-- **xor's normalizing constructor keeps terms constructible**, at a constructor applied at its
arity to constructible terms. -/
theorem xorTop_constructible (f : Sig.FunSym) (args : List Sig.GTerm)
    (hf : Sig.isDestructor f = false) (hlen : args.length = Sig.funArity f)
    (h : ∀ a ∈ args, a.Constructible) : (xorTop xr zr f args).Constructible := by
  simp only [xorSymbolsB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hS
  obtain ⟨⟨⟨hx, hz⟩, hax⟩, haz⟩ := hS
  refine xorTop_closed GTerm.Constructible (fun hs ht => ht.of_subterm hs)
    (GTerm.constructible_func hz (by simp [haz]) (by simp))
    (fun a b ha hb => GTerm.constructible_func hx (by simp [hax]) fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ha
      · exact hb)
    f args h (GTerm.constructible_func hf hlen h)

omit hS in
/-- **xor's normalizing constructor keeps terms without a fresh name without one.** -/
theorem xorTop_freshFree (f : Sig.FunSym) (args : List Sig.GTerm)
    (h : ∀ a ∈ args, a.freshFree = true) : (xorTop xr zr f args).freshFree = true := by
  by_cases hfx : f = xr ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := hfx
    subst f
    match args, hl with
    | [a, b], _ =>
        rw [xorTop_xr]
        have hel : ∀ e ∈ parity (xflat xr zr a ++ xflat xr zr b), e.freshFree = true := by
          intro e he
          rcases List.mem_append.mp (mem_of_mem_parity he) with h' | h'
          · exact GTerm.freshFree_of_subterm (isSubterm_of_mem_xflat h') (h a (by simp))
          · exact GTerm.freshFree_of_subterm (isSubterm_of_mem_xflat h') (h b (by simp))
        generalize parity (xflat xr zr a ++ xflat xr zr b) = l at hel
        match l, hel with
        | [], _ => rfl
        | c :: cs, hel =>
            show (Spine.rebuild xr c cs).freshFree = true
            have : ∀ (cs : List Sig.GTerm) (c : Sig.GTerm), c.freshFree = true →
                (∀ e ∈ cs, e.freshFree = true) → (Spine.rebuild xr c cs).freshFree = true := by
              intro cs
              induction cs with
              | nil => intro c hc _; exact hc
              | cons d ds ih =>
                  intro c hc hds
                  refine ih _ ?_ fun e he => hds e (by simp [he])
                  rw [GTerm.freshFree_func, List.all_eq_true]
                  intro x hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · exact hc
                  · exact hds x (by simp)
            exact this cs c (hel c (by simp)) fun e he => hel e (by simp [he])
  · rw [xorTop_id f args hfx, GTerm.freshFree_func, List.all_eq_true]
    exact h

omit hS in
/-- **The layer over xor is xor's normalizing constructor, or gives the right-hand side of a rule
at the head.** -/
theorem destrTop_of_constructor (D : DestructorRules Sig.toGTermSignature) (f : Sig.FunSym)
    (args : List Sig.GTerm) :
    destrTop (rtheory xr zr) D f args = xorTop xr zr f args ∨
      ∃ r ∈ D.rules, r.head = f ∧ ∃ τ, destrTop (rtheory xr zr) D f args = r.rhs.eval τ := by
  cases hr : D.ruleFor f with
  | none => exact .inl ((destrTop_of_none (rtheory xr zr) D hr args).trans (by rw [rtheory_top]))
  | some r =>
      cases hm : dmatchList r.args args [] with
      | none => exact .inl ((destrTop_of_nomatch (rtheory xr zr) D hr hm).trans (by rw [rtheory_top]))
      | some σ =>
          obtain ⟨hrm, hh⟩ := D.ruleFor_some hr
          exact .inr ⟨r, hrm, hh, _, destrTop_of_match (rtheory xr zr) D hr hm⟩

/-- **The carrier of a model over xor has the construction laws** (`GTheory.ConstructionLaws`):
xor with the model's equations layered on it, its ground ones among them, whose right-hand sides
at constructors are public constants or nullary constructors (`hrhs`; a model whose equations are
all at destructors passes, `DestructorRules.rhsConstructorB_of_heads`), over `⊕` and `zero` as
constructors at their arities (`hS`).  A destructor-free term normalizes, one application at a
time, by xor's normalizing constructor, which keeps terms constructible and without fresh names,
or to a ground right-hand side. -/
theorem constructionLaws_withDestructors (D : DestructorRules Sig.toGTermSignature)
    (hc : (rtheory xr zr).Composable) (hd : D.DisjointFrom (rtheory xr zr))
    (hrhs : D.rhsConstructorB = true) :
    (GTheory.ofRTheory (Sig := Sig)
      (RTheory.withDestructors (rtheory xr zr) D hc hd)).ConstructionLaws := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · change t.constructorOnly = true → t.wellFormed = true →
      (norm (destrTop (rtheory xr zr) D) t).constructorOnly = true ∧
        (norm (destrTop (rtheory xr zr) D) t).wellFormed = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro hco hwf; exact ⟨hco, hwf⟩
    | func f args ih =>
        intro hco hwf
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rw [norm_func]
        rcases destrTop_of_constructor (xr := xr) (zr := zr) D f (args.map _) with
          h | ⟨r, hr, rfl, τ, h⟩
        · rw [h]
          refine xorTop_constructible hS _ _ hf (by simpa using hwf.1) fun a ha => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact ih b hb (hco.2 b hb) (hwf.2 b hb)
        · rw [h]
          obtain ⟨h1, h2, -⟩ := DestructorRules.rhsConstructorB_spec hrhs hr hf τ
          exact ⟨h1, h2⟩
  · change t.constructorOnly = true → t.freshFree = true →
      (norm (destrTop (rtheory xr zr) D) t).freshFree = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro _ hff; exact hff
    | func f args ih =>
        intro hco hff
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.freshFree_func, List.all_eq_true] at hff
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rw [norm_func]
        rcases destrTop_of_constructor (xr := xr) (zr := zr) D f (args.map _) with
          h | ⟨r, hr, rfl, τ, h⟩
        · rw [h]
          refine xorTop_freshFree _ _ fun a ha => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact ih b hb (hco.2 b hb) (hff b hb)
        · rw [h]
          exact (DestructorRules.rhsConstructorB_spec hrhs hr hf τ).2.2

end Laws

/-! ## The requirements -/

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}
  (C : DeductionRequirements registry xr zr)

/-- **An application of a symbol of xor that is its own normal form is a normal application**
of the registry's tests. -/
theorem canonical : ∀ (g : Sig.FunSym) (args : List Sig.GTerm), C.tests.inT g = true →
    registry.theory.normTerm (.func g args) = .func g args → C.tests.normalApp g args = true :=
  fun g args _ ht => C.carrier.normalApp_of_normal g args ht

/-- **The requirements of fresh names with normal deduction for a registry over xor**: what
building a term without a fresh name from public names needs (`FreshNames.Construction`: the
check of the rules, which the kernel decides, and the carrier's construction laws,
`constructionLaws_withDestructors`), and xor's law that its normal forms are normal applications
(`canonical`). -/
def freshOrder (F : FreshNames.Construction registry) :
    DeductionOrder.FreshRequirements registry C.tests :=
  ⟨F, C.canonical⟩

end DeductionRequirements

end Tamalean.Metatheory.Theories.Xor
