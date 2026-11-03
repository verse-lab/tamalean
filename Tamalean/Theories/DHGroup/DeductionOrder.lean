module

public import Tamalean.Theories.DHGroup.NormalDeduction
public import Tamalean.Core.Proof.Checker.RedundancyDeductionOrder

/-!
# Deconstruction before construction under Diffie–Hellman

What the Diffie–Hellman group supplies for deconstruction before construction with normal
deduction (`DeductionOrder.OrderClosure`, `RedundancyDeductionOrder.lean`): the steps that answer
a deconstruction at a symbol of the group whose `KD` premise the new run has only as `KU`.

* **`d_exp_0(q^w, x)`**: `q^w` was built by `ku_exp(q, w)` (`exp_built`), so `q`, `w` and `x`
  are known by construction, and `(q^w)^x = q^((w*x)↓)` (`dh_tower`).  The block makes the
  merged exponent `(w*x)↓` known by construction, then concludes `KU(q^((w*x)↓))` by
  `ku_exp(q, (w*x)↓)`: the branch of normal deduction's closure at `exp` for a base known only by
  construction (`expBlock`), with this difference, that an atom of the exponent is made known by
  construction without coercing a transparent application (`atomBlockKU`): from `KD` of it, or
  of its inverse by `d_inv_0`, by the derivation that projects only what the run does not know
  (`DeductionOrder.kuFromKD`).  Normal deduction's closure may coerce a pair, since pairing comes
  after it; this block comes after pairing.
* **`d_inv_0(inv(a))`**: `inv(a)` was built by `ku_inv(a)` (`inv_built`), so the run knows
  `a = inv(inv(a))↓`, what the step concludes: the step was left out, and the block is empty.

`DeductionRequirements.order` assembles the requirements of the criterion from those of normal
deduction, of the commutative criterion and the check that the carrier's commutative symbols are
the group's (`mult`), which the kernel decides.

The blocks take the flag of fresh names (`DeductionOrder.OrderClosure`): with it, the derivation
of an atom's `KU` builds a component without a fresh name from public names
(`DeductionOrder.kuFromKD`), and `d_inv_0` of a `KD` the run has concludes a term with a fresh
name, since the run has `KD` of no other.
-/

@[expose] public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization
open Tamalean.Core.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff)
open Tamalean.Core.DeductionOrder (Kept Grows kuFromKD kuFromKD_spec)

variable {Sig : GProtocolSignature}

/-! ## The blocks -/

section Blocks

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
  {S : Symbols Sig.toGTermSignature} (K : Constructors S)

/-- **The steps that make an atom known by construction, after the run `cur`**: none where the
run has `KU` of it; the derivation of its `KU` from its `KD` (`kuFromKD`, with the flag of fresh
names) where the run has `KD` of it; `d_inv_0` and that derivation where the run has `KD` of its
inverse. -/
def atomBlockKU (fresh : Bool) (cur : GDetailedTrace Sig) (u : Sig.GTerm) : GDetailedTrace Sig :=
  if kuConcludedIn cur u then []
  else if kdConcludedIn cur u then kuFromKD registry heads fresh cur u
  else if kdConcludedIn cur (.func S.inv [u]) then
    dInv registry K (.func S.inv [u]) ::
      kuFromKD registry heads fresh (cur ++ [dInv registry K (.func S.inv [u])]) u
  else []

/-- The steps that make a list of atoms known by construction, one after the other. -/
def atomsBlockKU (fresh : Bool) (cur : GDetailedTrace Sig) :
    List Sig.GTerm → GDetailedTrace Sig
  | [] => []
  | u :: us =>
      atomBlockKU registry heads K fresh cur u ++
        atomsBlockKU fresh (cur ++ atomBlockKU registry heads K fresh cur u) us

/-- **The block that makes a group normal form known by construction**: its atoms, then the
normal form from them (`bagSteps`). -/
def groupBlockKU (fresh : Bool) (cur : GDetailedTrace Sig) (r : Sig.GTerm) :
    GDetailedTrace Sig :=
  atomsBlockKU registry heads K fresh cur
      ((gflat S.mult S.inv S.one r).1 ++ (gflat S.mult S.inv S.one r).2) ++
    bagSteps registry K (gflat S.mult S.inv S.one r).1 (gflat S.mult S.inv S.one r).2

/-- **The block for a deconstruction whose `KD` premise the run has only as `KU`**: for
`d_exp_0(q^w, x)`, the merged exponent `(w*x)↓`, then `ku_exp(q, (w*x)↓)`; nothing for any other
step. -/
def orderBlock (fresh : Bool) (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  if st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.exp 0 then
    match registry.theory.normTerm (st.valuation ⟨0⟩) with
    | .func _ [q, w] =>
        groupBlockKU registry heads K fresh acc (registry.theory.normTerm
            (.func S.mult [w, registry.theory.normTerm (st.valuation ⟨1⟩)])) ++
          [kuExp registry K q (registry.theory.normTerm
            (.func S.mult [w, registry.theory.normTerm (st.valuation ⟨1⟩)]))]
    | _ => []
  else []

end Blocks

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S) {heads : List (TransparentHead registry)}

/-! ## What the blocks extend -/

/-- The steps of `bagSteps` are constructions. -/
theorem bagSteps_constructions {P Q : List Sig.GTerm} :
    ∀ st ∈ bagSteps registry C.constructors P Q,
      ∃ g, st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g := by
  have prod : ∀ (ps : List Sig.GTerm) (x : Sig.GTerm),
      ∀ st ∈ prodSteps registry C.constructors x ps,
        ∃ g, st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g := by
    intro ps
    induction ps with
    | nil => intro x st hst; simp [prodSteps] at hst
    | cons p ps ih =>
        intro x st hst
        simp only [prodSteps, List.mem_cons] at hst
        rcases hst with rfl | hst
        · exact ⟨S.mult, rfl⟩
        · exact ih _ st hst
  intro st hst
  unfold bagSteps at hst
  split at hst
  · rw [List.mem_singleton.mp hst]; exact ⟨S.one, rfl⟩
  · exact prod _ _ st hst
  · rcases List.mem_append.mp hst with hst | hst
    · exact prod _ _ st hst
    · rw [List.mem_singleton.mp hst]; exact ⟨S.inv, rfl⟩
  · rcases List.mem_append.mp hst with hst | hst
    · exact prod _ _ st hst
    · rcases List.mem_append.mp hst with hst | hst
      · exact prod _ _ st hst
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl
        · exact ⟨S.inv, rfl⟩
        · exact ⟨S.mult, rfl⟩

include C in
/-- The inverse of the inverse of a normal form, whose inverse is an `inv` node, is the term. -/
theorem inv_inv_normal {a : Sig.GTerm} (ha : registry.theory.normTerm a = a)
    (hn : registry.theory.normTerm (.func S.inv [a]) = .func S.inv [a]) :
    registry.theory.normTerm (.func S.inv [.func S.inv [a]]) = a := by
  rw [C.dh.inv_normal hn, ginv, gflat_inv, Prod.swap_swap]
  exact (C.dh.normal_bag ha).2

/-- **An atom known up to inverse is made known by construction**, by steps that keep what the
run keeps. -/
theorem atomBlockKU_grows {fresh : Bool} (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests)
    {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hk : Kept registry C.tests heads fresh cur)
    {u : Sig.GTerm} (hu : IsGAtom S.mult S.inv S.one u) (hknown : KnownUpToInverse S t u) :
    ∃ t', Grows registry C.tests heads fresh cur t
        (atomBlockKU registry heads C.constructors fresh cur u) t' ∧
      GFact.KU u ∈ t'.persistent := by
  have hs := fun g (hg : g ∈ C.tests.single) => C.requirements.single_spec hg
  have hna := fun g (hg : C.tests.inT g = true) => C.normal.not_argwise hg
  have hco := C.normal.coerce_mem
  unfold atomBlockKU
  by_cases h₁ : kuConcludedIn cur u = true
  · rw [ite_eq_left h₁]
    exact ⟨t, Grows.refl hk t, (ku_mem_iff hcur).mpr h₁⟩
  rw [ite_eq_right h₁]
  by_cases h₂ : kdConcludedIn cur u = true
  · rw [ite_eq_left h₂]
    have hKD := (kd_mem_iff hcur).mpr h₂
    exact kuFromKD_spec hs hna hco hF u cur t hcur hk (Known.normal hcur (.inr hKD)) hKD
  rw [ite_eq_right h₂]
  by_cases h₃ : kdConcludedIn cur (.func S.inv [u]) = true
  · -- `KD` of the inverse: `d_inv_0`, then the derivation of the atom's `KU`
    rw [ite_eq_left h₃]
    have hKD := (kd_mem_iff hcur).mpr h₃
    have hnorm := Known.normal hcur (.inr hKD)
    obtain ⟨t₁, b₁, hKD₁⟩ := C.dInv_builds hk.deduction hnorm hKD (by simp [isInv])
    rw [C.inv_inv_atom hu hnorm] at hKD₁
    have hi : 0 < Sig.funArity S.inv := by rw [C.ok.arity_inv]; exact Nat.one_pos
    have hrule : (dInv registry C.constructors (.func S.inv [u])).lawfulRule.rule =
        AttackerRules.kdTheoryRule Sig S.inv 0 := rfl
    -- the value of `d_inv_0`, the atom
    have hval : ∀ v, GFact.KD v ∈ (dInv registry C.constructors (.func S.inv [u])).conclusion →
        v = u := by
      intro v hv
      rw [deconstruction_mem_conclusion hrule, GFact.KD.injEq] at hv
      rw [hv]
      change registry.theory.normTerm (.func S.inv
        (constructionArgs (argVal [.func S.inv [u]]) S.inv)) = u
      rw [constructionArgs_argVal (by simp [C.ok.arity_inv])]
      exact C.inv_inv_atom hu hnorm
    have g₁ : Grows registry C.tests heads fresh cur t
        [dInv registry C.constructors (.func S.inv [u])] t₁ := by
      refine Grows.of_extends_single hk b₁.ext (fun hco' => ?_) (fun f _ hf => ?_)
        (fun v hv => ?_) (fun hf v hv => ?_) (fun ⟨g, hg, hg'⟩ => ?_)
      · have := congrArg (·.rule) hco'
        exact absurd (this.symm.trans hrule) coerce_ne_kdTheoryRule
      · exact absurd (kdTheoryRule_inj hi (hrule.symm.trans hf)).2 (by omega)
      · rw [hval v hv]
        simpa using h₁
      · -- the run has `KD` of the inverse, which has a fresh name, and so has the atom
        rw [hval v hv]
        have := hk.kd_freshFree hcur hf hKD
        simpa [GTerm.freshFree_func] using this
      · rw [show C.tests.single = [S.exp] from rfl, List.mem_singleton] at hg
        subst hg
        exact S.exp_ne_inv (kdTheoryRule_inj hi (hrule.symm.trans hg')).1.symm
    obtain ⟨t₂, g₂, hKU⟩ := kuFromKD_spec hs hna hco hF u _ t₁ (g₁.steps hcur) g₁.kept
      (Known.normal (g₁.steps hcur) (.inr hKD₁)) hKD₁
    exact ⟨t₂, g₁.trans g₂, hKU⟩
  · -- the inverse is known only by construction: `ku_inv` built it from the atom
    rw [ite_eq_right h₃]
    exfalso
    have hkd : GFact.KD (.func S.inv [u]) ∉ t.persistent :=
      fun h => h₃ ((kd_mem_iff hcur).mp h)
    rcases hknown with (hk' | hk') | hk' | hk'
    · exact h₁ ((ku_mem_iff hcur).mp hk')
    · exact h₂ ((kd_mem_iff hcur).mp hk')
    · exact h₁ ((ku_mem_iff hcur).mp (C.inv_built hcur hk.deduction hk' hkd))
    · exact hkd hk'

theorem atomsBlockKU_grows {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests) :
    ∀ (us : List Sig.GTerm) {cur : GDetailedTrace Sig} {t : GState Sig},
    GSteps registry initialState cur t → Kept registry C.tests heads fresh cur →
    (∀ u ∈ us, IsGAtom S.mult S.inv S.one u ∧ KnownUpToInverse S t u) →
    ∃ t', Grows registry C.tests heads fresh cur t
        (atomsBlockKU registry heads C.constructors fresh cur us) t' ∧
      ∀ u ∈ us, GFact.KU u ∈ t'.persistent
  | [], _, t, _, hk, _ => ⟨t, Grows.refl hk t, by simp⟩
  | u :: us, cur, t, hcur, hk, hus => by
      obtain ⟨t₁, g₁, hKU⟩ := C.atomBlockKU_grows hF hcur hk (hus u (List.mem_cons_self ..)).1
        (hus u (List.mem_cons_self ..)).2
      obtain ⟨t₂, g₂, hall⟩ := atomsBlockKU_grows hF us (g₁.steps hcur) g₁.kept
        (fun v hv => ⟨(hus v (List.mem_cons_of_mem _ hv)).1,
          (hus v (List.mem_cons_of_mem _ hv)).2.mono g₁.le.2⟩)
      refine ⟨t₂, g₁.trans g₂, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact g₂.le.2 hKU
      · exact hall v hv

/-- **A group normal form whose atoms are known up to inverse is made known by construction**, by
steps that keep what the run keeps. -/
theorem groupBlockKU_grows {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests) {cur : GDetailedTrace Sig}
    {t : GState Sig} (hcur : GSteps registry initialState cur t)
    (hk : Kept registry C.tests heads fresh cur)
    {r : Sig.GTerm} (hr : registry.theory.normTerm r = r)
    (hatoms : ∀ u, InBag u (gflat S.mult S.inv S.one r) → KnownUpToInverse S t u) :
    ∃ t', Grows registry C.tests heads fresh cur t
        (groupBlockKU registry heads C.constructors fresh cur r) t' ∧
      GFact.KU r ∈ t'.persistent := by
  obtain ⟨t₁, g₁, hKU⟩ := C.atomsBlockKU_grows hF
    ((gflat S.mult S.inv S.one r).1 ++ (gflat S.mult S.inv S.one r).2) hcur hk
    (fun u hu => ⟨isGAtom_of_inBag (t := r) (List.mem_append.mp hu),
      hatoms u (List.mem_append.mp hu)⟩)
  obtain ⟨t₂, b₂, hK⟩ := C.bagSteps_builds (g₁.steps hcur) g₁.kept.deduction hr rfl hKU
  have g₂ := Grows.of_extends g₁.kept b₂.ext fun st hst =>
    let ⟨_, hg⟩ := C.bagSteps_constructions st hst
    DeductionOrder.construction_plain hg
  exact ⟨t₂, g₁.trans g₂, hK⟩

/-! ## The closure -/

/-- **What Diffie–Hellman supplies for deconstruction before construction**: the block for a
deconstruction at a symbol of the group whose `KD` premise the run has only as `KU`
(`orderBlock`). -/
def orderClosure (heads : List (TransparentHead registry)) :
    DeductionOrder.OrderClosure registry C.tests heads where
  block := orderBlock registry heads C.constructors
  singles := false
  spec := by
    intro fresh acc t st g i hF hacc hk _ hth hg hi hrule hadm hkeys hprem hnk
    obtain ⟨hKU, hKDn⟩ := hprem.resolve_right fun h => Bool.false_ne_true h.1
    have hidem := registry.theory.normTerm_idempotent
    have hcongr : registry.theory.normTerm (.func g (constructionArgs st.valuation g)) =
        registry.theory.normTerm
          (.func g ((constructionArgs st.valuation g).map registry.theory.normTerm)) :=
      (registry.theory.normFunc_congr g _ _ (by simp [hidem])).symm
    have ha := hadm g i hg hi hrule
    rw [hth] at ha
    simp only [deduction, admits, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      decide_eq_true_eq] at ha
    obtain ⟨rfl, ⟨rfl, hexp⟩ | ⟨rfl, hinv⟩⟩ := ha
    · -- `d_exp_0(q^w, x)`: the merged exponent, then `ku_exp(q, (w*x)↓)`
      obtain ⟨q, w, hc⟩ := isExp_iff.mp hexp
      have har := C.ok.arity_exp
      have hx := hkeys 1 (by rw [har]; exact Nat.one_lt_two) (by omega)
      rw [hc] at hKU hKDn
      obtain ⟨hKq, hKw, hn⟩ := C.exp_built hacc hk.deduction hKU hKDn
      have hq : registry.theory.normTerm q = q := Known.normal hacc (.inl hKq)
      have hw : registry.theory.normTerm w = w := Known.normal hacc (.inl hKw)
      have hb : registry.theory.normTerm (.func S.exp [q, w]) = .func S.exp [q, w] :=
        Known.normal hacc (.inl hKU)
      generalize hxe : registry.theory.normTerm (st.valuation ⟨1⟩) = x at hx
      have hxn : registry.theory.normTerm x = x := by rw [← hxe, hidem]
      -- what the step concludes
      have hr : registry.theory.normTerm (.func S.exp (constructionArgs st.valuation S.exp)) =
          registry.theory.normTerm (.func S.exp [q, registry.theory.normTerm
            (.func S.mult [w, x])]) := by
        rw [hcongr]
        have hargs : constructionArgs st.valuation S.exp =
            [st.valuation ⟨0⟩, st.valuation ⟨1⟩] := by
          simp [constructionArgs, har, List.range_succ]
        rw [hargs]
        simp only [List.map_cons, List.map_nil, hc, hxe]
        rw [← dh_tower C.dh q w x, hb]
      rw [hr] at hnk ⊢
      -- the merged exponent is not `one`: the conclusion would be `q`, which the run knows
      have hk1 : registry.theory.normTerm (.func S.mult [w, x]) ≠ .func S.one [] := by
        intro h
        rw [h, dh_exp_one C.dh, hq] at hnk
        exact hnk (.inl hKq)
      have hrule' : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.exp 0 := hrule
      simp only [orderBlock, hrule', ↓reduceIte, hc, hxe]
      obtain ⟨t₁, g₁, hK₁⟩ := C.groupBlockKU_grows hF hacc hk (hidem (.func S.mult [w, x]))
        (C.atoms_mult_known hacc hw hxn (.inl hKw) (.inl hx))
      simp only [expNormal, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hn
      obtain ⟨t₂, e₂, hK₂⟩ := C.kuExp_extends g₁.kept.deduction hq (hidem _) (g₁.le.2 hKq) hK₁
        (by simp [expNormal, hn.1.1, hn.1.2, hk1])
      have g₂ := Grows.of_extends g₁.kept e₂ fun st' hst' => by
        rw [List.mem_singleton.mp hst']
        exact DeductionOrder.construction_plain (g := S.exp) rfl
      exact ⟨t₂, (g₁.trans g₂).toBy false, hK₂⟩
    · -- `d_inv_0(inv(a))`: `ku_inv(a)` built the premise, and the run knows `a`
      exfalso
      obtain ⟨a, hc⟩ := isInv_iff.mp hinv
      rw [hc] at hKU hKDn
      have hKa := C.inv_built hacc hk.deduction hKU hKDn
      have har := C.ok.arity_inv
      have hargs : constructionArgs st.valuation S.inv = [st.valuation ⟨0⟩] := by
        simp [constructionArgs, har, List.range_succ]
      rw [hcongr, hargs] at hnk
      simp only [List.map_cons, List.map_nil, hc] at hnk
      rw [C.inv_inv_normal (Known.normal hacc (.inl hKa)) (Known.normal hacc (.inl hKU))] at hnk
      exact hnk (.inl hKa)

/-- **The requirements of deconstruction before construction for a registry over the DH
group**: those of normal deduction, those of the commutative criterion, the check that the
carrier's commutative symbols are the group's, which the kernel decides, and the group's block
(`orderClosure`), for the transparent heads `heads`. -/
def order (hc : CommutativeDeconstruction.Requirements registry)
    (hcomm : registry.theory.commutative.all C.normal.inT = true)
    (heads : List (TransparentHead registry)) : DeductionOrder.Requirements registry heads where
  deduction := C.requirements
  commutative := hc
  commutativeTheory := hcomm
  closure := C.orderClosure heads

end DeductionRequirements

end Tamalean.Theories.DHGroup
