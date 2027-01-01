module

public import Tamalean.Metatheory.Theories.Group.Closure
public import Tamalean.Metatheory.Theories.Xor.DeductionOrder
import Mathlib.Tactic.Linarith

/-!
# Deconstruction before construction at a group: the block

What a group supplies for the first pass of deconstruction before construction
(`LocalOrderClosure`): the steps that answer `d_op_0(x, k)` or `d_inv_0(x)` where the run has `x`
only as `KU`.  They make the step's conclusion known as the group's closure does
(`Closure.lean`), from the signed leaves of the premises, keeping what the first pass keeps: no
step concludes `KD` of a term the run knows, and with the flag of fresh names, none concludes `KD`
of a term without one, which is built from public names instead (`constructKU`).

* **The inverse of a known term** (`invBlock`): where the run has the term as `KD`, `d_inv_0`; for
  an atom, `ku_inv`; where the run built it by `ku_op(a, b)`, `ku_op` of the inverses of `a` and
  `b`, which is again a normal application.  A term built by `ku_inv` has its inverse known.
* **The signed product of a list of leaves** (`sumBlockKU`), as `sumBlock`, except where the leaf
  `ℓ` has a negative sign and an atom cancels: the run need not have `ℓ⁻¹` as `KD`, so the block
  makes the inverse `v⁻¹` of the other leaves' product known, deconstructs `d_op_0(ℓ, v⁻¹)`, which
  concludes the inverse of the product, and takes its inverse.
* **The block** (`orderBlock`): for `d_op_0(x, k)`, the product of the leaves of `x` and `k`; for
  `d_inv_0(x)`, the inverse of `x`.  It deconstructs only at the product and the inverse, which are
  followed by every symbol.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff
  concluded_of_mem)
open Tamalean.Metatheory.DeductionOrder (Kept Grows GrowsBy kuFromKD kuFromKD_spec)
open Tamalean.Metatheory.Theories.Xor (kuOf runSplit persistentPrefix)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The first step of a run that concludes `KU t` by `ku_op`, with the run before it. -/
def firstOp (op : Sig.FunSym) (t : Sig.GTerm) :
    GDetailedTrace Sig → Option (GDetailedTrace Sig × GStep Sig)
  | [] => none
  | a :: rest =>
      if GFact.KU t ∈ a.conclusion ∧ a.lawfulRule.rule = AttackerRules.kuApplyRule Sig op then
        some ([], a)
      else (firstOp op t rest).map fun p => (a :: p.1, p.2)

theorem firstOp_some {op : Sig.FunSym} {t : Sig.GTerm} :
    ∀ {dt pre : GDetailedTrace Sig} {a : GStep Sig}, firstOp op t dt = some (pre, a) →
      ∃ rest, dt = pre ++ a :: rest ∧ GFact.KU t ∈ a.conclusion ∧
        a.lawfulRule.rule = AttackerRules.kuApplyRule Sig op
  | [], _, _, h => by cases h
  | b :: rest, pre, a, h => by
      unfold firstOp at h
      split at h
      · rename_i hb
        cases h
        exact ⟨rest, rfl, hb.1, hb.2⟩
      · obtain ⟨⟨pre', a'⟩, hp, hpa⟩ := Option.map_eq_some_iff.mp h
        cases hpa
        obtain ⟨rest', hr, hc, hrule⟩ := firstOp_some hp
        exact ⟨rest', by rw [hr]; rfl, hc, hrule⟩

theorem firstOp_none {op : Sig.FunSym} {t : Sig.GTerm} :
    ∀ {dt : GDetailedTrace Sig}, firstOp op t dt = none → ∀ b ∈ dt, GFact.KU t ∈ b.conclusion →
      b.lawfulRule.rule ≠ AttackerRules.kuApplyRule Sig op
  | [], _, _, hb => by cases hb
  | a :: rest, h, b, hb => by
      unfold firstOp at h
      split at h
      · cases h
      · rename_i ha
        rcases List.mem_cons.mp hb with rfl | hb
        · exact fun hc hr => ha ⟨hc, hr⟩
        · exact firstOp_none (Option.map_eq_none_iff.mp h) b hb

/-! ## The blocks -/

section Blocks

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) {op i u : Sig.FunSym} (K : Constructors op i u)
    (V : GroupView registry.theory op i u) (D₀ : TheoryDeduction Sig)

/-- **`KU` of the inverse of a known term `t`, after the run `cur`**, with the fuel `n`, reading
how the run `dt` built `t`: nothing where the inverse is known; with `fresh`, the construction
from public names of an inverse without a fresh name; `ku_inv` of an atom; `d_inv_0` where the
run has `t` as `KD`; and `ku_op` of the inverses of the premises of the `ku_op` that built `t`. -/
def invAux (fresh : Bool) :
    Nat → GDetailedTrace Sig → GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig
  | 0, _, _, _ => []
  | n + 1, dt, cur, t =>
      if knownIn cur (registry.theory.normTerm (.func i [t])) then
        kuOf registry heads fresh cur (registry.theory.normTerm (.func i [t]))
      else if fresh && (registry.theory.normTerm (.func i [t])).freshFree then
        constructKU registry (registry.theory.normTerm (.func i [t]))
      else if isAtom op i u t then
        kuOf registry heads fresh cur t ++ [kuInv registry K t]
      else if kdConcludedIn cur t then
        [dInv registry K t] ++
          kuOf registry heads fresh (cur ++ [dInv registry K t])
            (registry.theory.normTerm (.func i [t]))
      else
        match firstOp op t dt with
        | some (pre, a) =>
            invAux fresh n pre cur (registry.theory.normTerm (a.valuation ⟨0⟩)) ++
              (invAux fresh n pre
                  (cur ++ invAux fresh n pre cur (registry.theory.normTerm (a.valuation ⟨0⟩)))
                  (registry.theory.normTerm (a.valuation ⟨1⟩)) ++
                [kuOp registry K
                  (registry.theory.normTerm (.func i [registry.theory.normTerm (a.valuation ⟨0⟩)]))
                  (registry.theory.normTerm
                    (.func i [registry.theory.normTerm (a.valuation ⟨1⟩)]))])
        | none => []

/-- **`KU` of the inverse of a known term**, after the run `cur`. -/
def invBlock (fresh : Bool) (cur : GDetailedTrace Sig) (t : Sig.GTerm) : GDetailedTrace Sig :=
  invAux registry heads K fresh cur.length cur cur t

/-- **`KU` of a signed leaf's value**: nothing for the leaf itself, the inverse otherwise. -/
def valueKU (fresh : Bool) (cur : GDetailedTrace Sig) (e : Bool × Sig.GTerm) :
    GDetailedTrace Sig :=
  if e.1 then [] else invBlock registry heads K fresh cur e.2

/-- `ku_op(v, m)` for the value `m` of the leaf `e`, after the run `cur` that knows `v`. -/
def opTail (fresh : Bool) (cur : GDetailedTrace Sig) (v : Sig.GTerm) (e : Bool × Sig.GTerm) :
    GDetailedTrace Sig :=
  kuOf registry heads fresh cur v ++
    (valueKU registry heads K fresh (cur ++ kuOf registry heads fresh cur v) e ++
      (kuOf registry heads fresh (cur ++ kuOf registry heads fresh cur v ++
          valueKU registry heads K fresh (cur ++ kuOf registry heads fresh cur v) e)
          (value registry.theory i e) ++
        [kuOp registry K v (value registry.theory i e)]))

/-- `d_op_0(ℓ, v)` for the product `w`, after the run `cur` that knows `v`, where `w` is not
known. -/
def posTail (fresh : Bool) (cur : GDetailedTrace Sig) (w v ℓ : Sig.GTerm) : GDetailedTrace Sig :=
  kuOf registry heads fresh cur v ++
    if knownIn (cur ++ kuOf registry heads fresh cur v) w then [] else [dOp registry K ℓ v]

/-- **`y = ℓ · v'` made known**, after the run `cur` that has `ℓ` as `KD` and knows `v'`: by
`d_op_0(ℓ, v')` where it is not known, and with `fresh` from public names where it has no fresh
name. -/
def negFirst (fresh : Bool) (cur : GDetailedTrace Sig) (y v' ℓ : Sig.GTerm) : GDetailedTrace Sig :=
  if knownIn cur y then [] else if fresh && y.freshFree then constructKU registry y
  else [dOp registry K ℓ v']

/-- **The inverse of `y = ℓ · v'` made known**: `y`, then its inverse. -/
def negFinish (fresh : Bool) (cur : GDetailedTrace Sig) (y v' ℓ : Sig.GTerm) :
    GDetailedTrace Sig :=
  negFirst registry K fresh cur y v' ℓ ++
    invBlock registry heads K fresh (cur ++ negFirst registry K fresh cur y v' ℓ) y

/-- The product `w` for a leaf `ℓ` of negative sign, after the run `cur` that knows the inverse
`v'` of the other leaves' product: the inverse of `ℓ · v'`, where `w` is not known. -/
def negTail (fresh : Bool) (cur : GDetailedTrace Sig) (w v' ℓ : Sig.GTerm) : GDetailedTrace Sig :=
  kuOf registry heads fresh cur v' ++
    if knownIn (cur ++ kuOf registry heads fresh cur v') w then []
    else negFinish registry heads K fresh (cur ++ kuOf registry heads fresh cur v')
      (registry.theory.normTerm (.func i [w])) v' ℓ

/-- **The block that makes the signed product of a list of leaves known**, after the run `cur`,
with the fuel `n`, keeping what the first pass keeps: as `sumBlock`, with `KU` where `sumBlock`
coerces; with `fresh`, the construction from public names of a product without a fresh name; and
for a leaf of negative sign where an atom cancels, the inverse of the other leaves' product. -/
def sumBlockKU (fresh : Bool) : Nat → GDetailedTrace Sig → List (Bool × Sig.GTerm) →
    GDetailedTrace Sig
  | 0, cur, _ => if knownIn cur (.func u []) then [] else [kuOne registry K]
  | n + 1, cur, L =>
      if knownIn cur (gprod registry.theory op i u L) then []
      else if gprod registry.theory op i u L = .func u [] then [kuOne registry K]
      else if fresh && (gprod registry.theory op i u L).freshFree then
        constructKU registry (gprod registry.theory op i u L)
      else
        match (V.supp (gprod registry.theory op i u L)).head? with
        | none => []
        | some σ =>
            match L.find? (fun e => decide (0 < sgn e.1 * V.coef σ e.2 *
                V.coef σ (gprod registry.theory op i u L))) with
            | none => []
            | some e =>
                if gprod registry.theory op i u (L.erase e) = .func u [] then
                  valueKU registry heads K fresh cur e
                else if D₀.normalApp op [gprod registry.theory op i u (L.erase e),
                    value registry.theory i e] then
                  sumBlockKU fresh n cur (L.erase e) ++
                    opTail registry heads K fresh (cur ++ sumBlockKU fresh n cur (L.erase e))
                      (gprod registry.theory op i u (L.erase e)) e
                else if e.1 then
                  sumBlockKU fresh n cur (L.erase e) ++
                    posTail registry heads K fresh (cur ++ sumBlockKU fresh n cur (L.erase e))
                      (gprod registry.theory op i u L) (gprod registry.theory op i u (L.erase e))
                      e.2
                else
                  sumBlockKU fresh n cur (negL (L.erase e)) ++
                    negTail registry heads K fresh
                      (cur ++ sumBlockKU fresh n cur (negL (L.erase e)))
                      (gprod registry.theory op i u L)
                      (gprod registry.theory op i u (negL (L.erase e))) e.2

/-- **`KU` of the product of two known terms**, after the run `acc`: the signed product of their
leaves, then its `KU`. -/
def productKU (fresh : Bool) (acc : GDetailedTrace Sig) (a b : Sig.GTerm) : GDetailedTrace Sig :=
  sumBlockKU registry heads K V D₀ fresh
      (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b).length acc
      (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b) ++
    kuOf registry heads fresh
      (acc ++ sumBlockKU registry heads K V D₀ fresh
        (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b).length acc
        (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b))
      (gprod registry.theory op i u
        (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b))

/-- **The block for `d_op_0(x, k)` and `d_inv_0(x)`**: `KU` of the product of `x` and `k`; the
inverse of `x`. -/
def orderBlock (fresh : Bool) (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  if st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig i 0 then
    invBlock registry heads K fresh acc (registry.theory.normTerm (st.valuation ⟨0⟩))
  else
    productKU registry heads K V D₀ fresh acc (registry.theory.normTerm (st.valuation ⟨0⟩))
      (registry.theory.normTerm (st.valuation ⟨1⟩))

end Blocks

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {op i u : Sig.FunSym}
  {V : GroupView registry.theory op i u} {D₀ : TheoryDeduction Sig} (C : Local registry op i u V D₀)
  (heads : List (TransparentHead registry))

/-! ## The steps, and what each keeps -/

include C in
/-- **`KU` of a known term** is made known by steps that keep what the run keeps. -/
theorem kuOf_grows {D : TheoryDeduction Sig}
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) {cur : GDetailedTrace Sig}
    {t : GState Sig} (hcur : GSteps registry initialState cur t)
    (hk : Kept registry D heads fresh cur) {w : Sig.GTerm} (hw : Known t w) :
    ∃ t', Grows registry D heads fresh cur t (kuOf registry heads fresh cur w) t' ∧
      GFact.KU w ∈ t'.persistent := by
  unfold kuOf
  by_cases h : kuConcludedIn cur w = true
  · rw [ite_eq_left h]
    exact ⟨t, Grows.refl hk t, (ku_mem_iff hcur).mpr h⟩
  · rw [ite_eq_right h]
    have hKD : GFact.KD w ∈ t.persistent :=
      hw.resolve_left fun h' => h ((ku_mem_iff hcur).mp h')
    exact kuFromKD_spec hsing harg C.coerce hF w cur t hcur hk (Known.normal hcur hw) hKD

include C in
theorem dOp_conclusion {t k w : Sig.GTerm}
    (h : GFact.KD w ∈ (dOp registry C.constructors t k).conclusion) :
    w = registry.theory.normTerm (.func op [t, k]) := by
  have hr : (dOp registry C.constructors t k).lawfulRule.rule =
      AttackerRules.kdTheoryRule Sig op 0 := rfl
  rw [deconstruction_mem_conclusion hr, GFact.KD.injEq] at h
  rw [h]
  change registry.theory.normTerm (.func op (constructionArgs (argVal [t, k]) op)) = _
  rw [constructionArgs_argVal (by simp [C.arity_op])]

include C in
theorem dInv_conclusion {t w : Sig.GTerm}
    (h : GFact.KD w ∈ (dInv registry C.constructors t).conclusion) :
    w = registry.theory.normTerm (.func i [t]) := by
  have hr : (dInv registry C.constructors t).lawfulRule.rule =
      AttackerRules.kdTheoryRule Sig i 0 := rfl
  rw [deconstruction_mem_conclusion hr, GFact.KD.injEq] at h
  rw [h]
  change registry.theory.normTerm (.func i (constructionArgs (argVal [t]) i)) = _
  rw [constructionArgs_argVal (by simp [C.arity_inv])]

include C in
/-- **A deconstruction at the group's first argument that concludes `KD` only of a term the run
does not know**, and with `fresh` of one with a fresh name, keeps what the run keeps. -/
theorem kd_grows {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀) {fresh : Bool}
    {cur : GDetailedTrace Sig} {t t' : GState Sig} {st : GStep Sig} {g : Sig.FunSym}
    {y : Sig.GTerm} (hcur : GSteps registry initialState cur t)
    (hk : Kept registry D heads fresh cur) (he : Extends registry D cur t [st] t')
    (hg : groupSymbols op i u g = true) (hi : 0 < Sig.funArity g)
    (hr : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g 0)
    (hconc : ∀ w, GFact.KD w ∈ st.conclusion → w = y) (hy : ¬ Known t y)
    (hfy : fresh = true → y.freshFree = false) :
    Grows registry D heads fresh cur t [st] t' :=
  Grows.of_extends_single hk he
    (fun hco => (coerce_ne_kdTheoryRule ((congrArg (·.rule) hco).symm.trans hr)).elim)
    (fun f _ hf => absurd (kdTheoryRule_inj hi (hr.symm.trans hf)).2 (by omega))
    (fun w hw => by
      rw [hconc w hw]
      cases h : kuConcludedIn cur y with
      | false => rfl
      | true => exact absurd (.inl ((ku_mem_iff hcur).mpr h)) hy)
    (fun hf w hw => by rw [hconc w hw]; exact hfy hf)
    (fun ⟨p, hp, hr'⟩ => by
      obtain ⟨rfl, -⟩ := kdTheoryRule_inj hi (hr.symm.trans hr')
      exact C.not_notFollows hD (.inl hg) hp)

/-! ## Constructible terms -/

include C in
theorem inv_constructible (hlaws : registry.theory.ConstructionLaws) {t : Sig.GTerm}
    (ht : t.Constructible) : (registry.theory.normTerm (.func i [t])).Constructible := by
  have hc := GTerm.constructible_func (args := [t]) C.constructors.inv (by simp [C.arity_inv])
    fun a ha => by rw [List.mem_singleton.mp ha]; exact ht
  exact hlaws.constructible _ hc.1 hc.2

include C in
theorem op_constructible (hlaws : registry.theory.ConstructionLaws) {a b : Sig.GTerm}
    (ha : a.Constructible) (hb : b.Constructible) :
    (registry.theory.normTerm (.func op [a, b])).Constructible := by
  have hc := GTerm.constructible_func (args := [a, b]) C.constructors.op (by simp [C.arity_op])
    fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
  exact hlaws.constructible _ hc.1 hc.2

include C in
theorem gprod_constructible (hlaws : registry.theory.ConstructionLaws) :
    ∀ L : List (Bool × Sig.GTerm), (∀ e ∈ L, e.2.Constructible) →
      (gprod registry.theory op i u L).Constructible
  | [], _ => by
      have hc := GTerm.constructible_func (args := []) C.constructors.one (by simp [C.arity_one])
        (by simp)
      exact hc
  | e :: L, h => by
      refine C.op_constructible hlaws ?_ (gprod_constructible hlaws L fun e' he' => h e' (by
        simp [he']))
      unfold value
      split
      · exact h e (by simp)
      · exact C.inv_constructible hlaws (h e (by simp))

/-- A known term of a run is constructible, where the registry has what building a term from
public names needs. -/
theorem known_constructible {D : TheoryDeduction Sig} (hF : DeductionOrder.FreshFacts registry D)
    {cur : GDetailedTrace Sig} {t : GState Sig} (hcur : GSteps registry initialState cur t)
    {w : Sig.GTerm} (hw : Known t w) : w.Constructible := by
  rcases hw with h | h
  · exact hF.reachable hcur _ (GState.mem_def.mpr (.inr h)) w (by simp [GFact.terms])
  · exact hF.reachable hcur _ (GState.mem_def.mpr (.inr h)) w (by simp [GFact.terms])

/-- A fact of a prefix's state is one of the run's. -/
theorem persistent_of_prefix {dt cur : GDetailedTrace Sig} (hp : dt <+: cur) {s t : GState Sig}
    (hdt : GSteps registry initialState dt s) (hcur : GSteps registry initialState cur t)
    {w : Sig.GTerm} : (GFact.KU w ∈ s.persistent → GFact.KU w ∈ t.persistent) ∧
      (GFact.KD w ∈ s.persistent → GFact.KD w ∈ t.persistent) := by
  obtain ⟨suf, rfl⟩ := hp
  exact ⟨fun h => persistentPrefix hdt hcur h rfl, fun h => persistentPrefix hdt hcur h rfl⟩

/-! ## The inverse of a known term -/

include C in
/-- **The inverse of a known term is made known**, after a run that keeps what the first pass
keeps, reading how a prefix of the run built the term. -/
theorem invAux_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀)
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) :
    ∀ (n : Nat) (dt cur : GDetailedTrace Sig) {s tc : GState Sig} (t : Sig.GTerm),
    dt.length ≤ n → dt <+: cur → GSteps registry initialState dt s →
    GSteps registry initialState cur tc → Kept registry D heads fresh cur → Known s t →
    ∃ t', Grows registry D heads fresh cur tc
      (invAux registry heads C.constructors fresh n dt cur t)
      t' ∧ GFact.KU (registry.theory.normTerm (.func i [t])) ∈ t'.persistent
  | 0, dt, cur, s, tc, t, hlen, _, hdt, _, _, hkt => by
      obtain rfl : dt = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      exfalso
      rcases hkt with hkt | hkt <;>
        · obtain ⟨c, hc, -⟩ := concluded_of_mem hdt (GState.mem_def.mpr (.inr hkt))
          cases hc
  | n + 1, dt, cur, s, tc, t, hlen, hp, hdt, hcur, hk, hkt => by
      have hidem := registry.theory.normTerm_idempotent
      have hpf := fun w => persistent_of_prefix (w := w) hp hdt hcur
      have hkt' : Known tc t := hkt.imp (hpf t).1 (hpf t).2
      have htn : registry.theory.normTerm t = t := Known.normal hcur hkt'
      have hyn := hidem (.func i [t])
      unfold invAux
      by_cases hkn : knownIn cur (registry.theory.normTerm (.func i [t])) = true
      · rw [ite_eq_left hkn]
        exact C.kuOf_grows heads hsing harg hF hcur hk ((known_iff hcur).mpr hkn)
      rw [ite_eq_right hkn]
      have hkn' : ¬ Known tc (registry.theory.normTerm (.func i [t])) := fun h =>
        hkn ((known_iff hcur).mp h)
      by_cases hff : (fresh && (registry.theory.normTerm (.func i [t])).freshFree) = true
      · rw [ite_eq_left hff]
        rw [Bool.and_eq_true] at hff
        have hF' := hF hff.1
        exact DeductionOrder.Grows.ofConstruction hF' hk hyn hff.2
          (C.inv_constructible hF'.laws (known_constructible hF' hcur hkt'))
      rw [ite_eq_right hff]
      have hfy : fresh = true → (registry.theory.normTerm (.func i [t])).freshFree = false :=
        fun hf => by simpa [hf] using hff
      by_cases hat : isAtom op i u t = true
      · rw [ite_eq_left hat]
        obtain ⟨t₁, g₁, hKU⟩ := C.kuOf_grows heads hsing harg hF hcur hk hkt'
        have hpos : D₀.normalApp i [t] = true := C.tests.normalApp_inv (isAtom_iff.mp hat)
        obtain ⟨t₂, e₂, hKU₂⟩ := C.kuInv_extends hD g₁.kept.deduction htn hKU hpos
        exact ⟨t₂, g₁.trans (Grows.of_extends g₁.kept e₂ fun st hst => by
          rw [List.mem_singleton.mp hst]
          exact DeductionOrder.construction_plain (g := i) rfl), hKU₂⟩
      rw [ite_eq_right hat]
      have hna : ¬ IsGAtom op i u t := fun h => hat (isAtom_iff.mpr h)
      by_cases hkd : kdConcludedIn cur t = true
      · rw [ite_eq_left hkd]
        have hKD := (kd_mem_iff hcur).mpr hkd
        obtain ⟨t₁, e₁, hKD₁⟩ := C.dInv_extends hD hk.deduction htn hKD hna
        have g₁ := C.kd_grows heads hD hcur hk e₁ (by simp [groupSymbols])
          (by rw [C.arity_inv]; exact Nat.one_pos) rfl (fun w hw => C.dInv_conclusion hw) hkn' hfy
        obtain ⟨t₂, g₂, hKU⟩ := C.kuOf_grows heads hsing harg hF (g₁.steps hcur) g₁.kept
          (.inr hKD₁)
        exact ⟨t₂, g₁.trans g₂, hKU⟩
      rw [ite_eq_right hkd]
      have hKDn : GFact.KD t ∉ s.persistent := fun h => hkd ((kd_mem_iff hcur).mp ((hpf t).2 h))
      have hKU : GFact.KU t ∈ s.persistent := hkt.resolve_right hKDn
      have hnd : normalDeduction D dt := hk.deduction.sublist hp.sublist
      cases hfo : firstOp op t dt with
      | none =>
          exfalso
          rcases ku_only_cases_of C.split C.payload hdt hKU hKDn with
            ⟨c, rfl⟩ | ⟨m, rfl⟩ | ⟨st, hst, g, hgd, hrg, hstT, hug, hprem⟩
          · exact hna (isGAtom_const c)
          · exact hna (isGAtom_fresh m)
          · have hcst : GFact.KU t ∈ st.conclusion := by
              rw [construction_mem_conclusion hrg, hstT, hug]
            cases hgX : groupSymbols op i u g with
            | false =>
                apply hna
                rw [hug]
                exact C.atom_of_construction hD hl hdt hnd hst hgd hgX hrg
            | true =>
                simp only [groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hgX
                rcases hgX with (hgX | hgX) | hgX <;> subst g
                · exact firstOp_none hfo st hst hcst hrg
                · -- built by `ku_inv(c)`: its inverse `c` is known
                  have hc := hprem 0 (by rw [C.arity_inv]; exact Nat.one_pos)
                  apply hkn'
                  have : registry.theory.normTerm (.func i [t]) =
                      registry.theory.normTerm (st.valuation ⟨0⟩) := by
                    have ht' : t = registry.theory.normTerm (.func i
                        [registry.theory.normTerm (st.valuation ⟨0⟩)]) := by
                      rw [hug]
                      refine registry.theory.normFunc_congr i _ _ ?_
                      simp [constructionArgs, C.arity_inv, hidem]
                    refine V.ext hyn (hidem _) fun x => ?_
                    rw [V.coef_inv htn, ht', V.coef_inv (hidem _)]
                    omega
                  rw [this]
                  exact .inl ((hpf _).1 hc)
                · -- the unit: its inverse is known
                  apply hkn'
                  have htu : t = .func u [] := by
                    rw [hug]
                    have : constructionArgs st.valuation u = [] := by
                      simp [constructionArgs, C.arity_one]
                    rw [this, V.one]
                  have : registry.theory.normTerm (.func i [t]) = t :=
                    V.ext hyn htn fun x => by
                      rw [V.coef_inv htn, htu, V.coef_one]; omega
                  rw [this]
                  exact hkt'
      | some p =>
          obtain ⟨pre, a⟩ := p
          obtain ⟨rest, hsplit, hca, hr⟩ := firstOp_some hfo
          simp only []
          have hdt' := hdt
          rw [hsplit] at hdt'
          obtain ⟨s₁, s₂, hpre, htr⟩ := runSplit hdt'
          have hth : a.theory = registry.theory := htr.theory_eq
          have hlen' : pre.length ≤ n := by rw [hsplit] at hlen; simp at hlen; omega
          have hpp : pre <+: cur := (List.prefix_append pre (a :: rest)).trans (hsplit ▸ hp)
          have har := C.arity_op
          have hKU₀ := htr.persistent_premise
            (construction_mem_premise hr (k := 0) (by rw [har]; exact Nat.two_pos)) rfl
          have hKU₁ := htr.persistent_premise
            (construction_mem_premise hr (k := 1) (by rw [har]; exact Nat.one_lt_two)) rfl
          rw [hth] at hKU₀ hKU₁
          generalize ha₀ : registry.theory.normTerm (a.valuation ⟨0⟩) = a₀ at *
          generalize ha₁ : registry.theory.normTerm (a.valuation ⟨1⟩) = a₁ at *
          have ha₀n : registry.theory.normTerm a₀ = a₀ := ha₀ ▸ hidem _
          have ha₁n : registry.theory.normTerm a₁ = a₁ := ha₁ ▸ hidem _
          have hteq : t = registry.theory.normTerm (.func op [a₀, a₁]) := by
            rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hca
            rw [hca, ← ha₀, ← ha₁]
            refine registry.theory.normFunc_congr op _ _ ?_
            simp [constructionArgs, har, List.range_succ, hidem]
          -- the `ku_op` was a normal application
          have hnApp : D₀.normalApp op [a₀, a₁] = true := by
            have ham : a ∈ cur :=
              hp.subset (hsplit ▸ List.mem_append_right _ (List.mem_cons_self ..))
            have hopT := C.tests.inT op (by simp [groupSymbols])
            have h := (hk.deduction.1 a ham).1 op (hD.inT op hopT) hr
            rw [hD.normalApp op hopT, hth] at h
            simpa [constructionArgs, har, List.range_succ, ha₀, ha₁] using h
          obtain ⟨hu₀, hu₁, hnc⟩ := (C.tests.normalApp_op ha₀n ha₁n).mp hnApp
          -- the inverses of the two premises
          obtain ⟨t₁, g₁, hK₁⟩ := invAux_spec hD hl hsing harg hF n pre cur a₀ hlen' hpp hpre hcur
            hk (.inl hKU₀)
          obtain ⟨t₂, g₂, hK₂⟩ := invAux_spec hD hl hsing harg hF n pre
            (cur ++ invAux registry heads C.constructors fresh n pre cur a₀) a₁ hlen'
            (hpp.trans (List.prefix_append _ _)) hpre (g₁.steps hcur) g₁.kept (.inl hKU₁)
          have hi₀n := hidem (.func i [a₀])
          have hi₁n := hidem (.func i [a₁])
          have hnApp' : D₀.normalApp op [registry.theory.normTerm (.func i [a₀]),
              registry.theory.normTerm (.func i [a₁])] = true := by
            refine (C.tests.normalApp_op hi₀n hi₁n).mpr ⟨fun h => hu₀ ?_, fun h => hu₁ ?_, ?_⟩
            · exact V.eq_one ha₀n fun x => by
                have := congrArg (V.coef x) h
                rw [V.coef_inv ha₀n, V.coef_one] at this
                omega
            · exact V.eq_one ha₁n fun x => by
                have := congrArg (V.coef x) h
                rw [V.coef_inv ha₁n, V.coef_one] at this
                omega
            · rw [V.noCancel_inv ha₀n ha₁n]; exact hnc
          obtain ⟨t₃, e₃, hKU₃⟩ := C.kuOp_extends hD g₂.kept.deduction hi₀n hi₁n
            (g₂.le.2 hK₁) hK₂ hnApp'
          have g₃ := Grows.of_extends g₂.kept e₃ fun st hst => by
            rw [List.mem_singleton.mp hst]
            exact DeductionOrder.construction_plain (g := op) rfl
          refine ⟨t₃, g₁.trans (g₂.trans g₃), ?_⟩
          have : registry.theory.normTerm (.func i [t]) = registry.theory.normTerm
              (.func op [registry.theory.normTerm (.func i [a₀]),
                registry.theory.normTerm (.func i [a₁])]) :=
            V.ext hyn (hidem _) fun x => by
              rw [V.coef_inv htn, hteq, V.coef_mul ha₀n ha₁n, V.coef_mul hi₀n hi₁n,
                V.coef_inv ha₀n, V.coef_inv ha₁n]
              omega
          rw [this]
          exact hKU₃

/-! ## Signed leaves' values, and the inverse of a product -/

include C in
/-- **A signed leaf's value is made known.** -/
theorem valueKU_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀)
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) {cur : GDetailedTrace Sig}
    {tc : GState Sig} (hcur : GSteps registry initialState cur tc)
    (hk : Kept registry D heads fresh cur) {e : Bool × Sig.GTerm}
    (hleaf : Leaf registry op i u tc e.2) :
    ∃ t', Grows registry D heads fresh cur tc (valueKU registry heads C.constructors fresh cur e)
      t' ∧ Known t' (value registry.theory i e) := by
  obtain ⟨b, ℓ⟩ := e
  cases b with
  | true => exact ⟨tc, Grows.refl hk tc, hleaf.2.1⟩
  | false =>
      obtain ⟨t', g, hKU⟩ := C.invAux_spec heads hD hl hsing harg hF cur.length cur cur ℓ
        (Nat.le_refl _) (List.prefix_refl _) hcur hcur hk hleaf.2.1
      exact ⟨t', g, .inl hKU⟩

include C in
/-- **The inverse of `ℓ · v'` is made known**, after a run that has `ℓ` as `KD`, knows `v'`, and
where the key `v'` is admitted. -/
theorem negFinish_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀)
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) {cur : GDetailedTrace Sig}
    {tc : GState Sig} (hcur : GSteps registry initialState cur tc)
    (hk : Kept registry D heads fresh cur) {y v' ℓ : Sig.GTerm}
    (hℓn : registry.theory.normTerm ℓ = ℓ) (hvn : registry.theory.normTerm v' = v')
    (hKDℓ : GFact.KD ℓ ∈ tc.persistent) (hKv : GFact.KU v' ∈ tc.persistent)
    (hnc : V.noCancel ℓ v' = false) (hkp : V.keeps ℓ v' = true)
    (hy : y = registry.theory.normTerm (.func op [ℓ, v'])) :
    ∃ t', Grows registry D heads fresh cur tc
        (negFinish registry heads C.constructors fresh cur y v' ℓ) t' ∧
      GFact.KU (registry.theory.normTerm (.func i [y])) ∈ t'.persistent := by
  have hyn : registry.theory.normTerm y = y := by
    rw [hy]; exact registry.theory.normTerm_idempotent _
  obtain ⟨t₁, g₁, hKy⟩ : ∃ t₁, Grows registry D heads fresh cur tc
      (negFirst registry C.constructors fresh cur y v' ℓ) t₁ ∧ Known t₁ y := by
    unfold negFirst
    by_cases hkn : knownIn cur y = true
    · rw [ite_eq_left hkn]
      exact ⟨tc, Grows.refl hk tc, (known_iff hcur).mpr hkn⟩
    rw [ite_eq_right hkn]
    by_cases hff : (fresh && y.freshFree) = true
    · rw [ite_eq_left hff]
      rw [Bool.and_eq_true] at hff
      have hF' := hF hff.1
      obtain ⟨t₁, g₁, hKU⟩ := DeductionOrder.Grows.ofConstruction hF' hk hyn hff.2 (by
        rw [hy]
        exact C.op_constructible hF'.laws (known_constructible hF' hcur (.inr hKDℓ))
          (known_constructible hF' hcur (.inl hKv)))
      exact ⟨t₁, g₁, .inl hKU⟩
    rw [ite_eq_right hff]
    obtain ⟨t₁, e₁, hKD⟩ := C.dOp_extends hD hk.deduction hℓn hvn hKDℓ hKv hnc hkp
    refine ⟨t₁, C.kd_grows heads hD hcur hk e₁ (by simp [groupSymbols])
      (by rw [C.arity_op]; exact Nat.two_pos) rfl (fun w hw => (C.dOp_conclusion hw).trans hy.symm)
      (fun h => hkn ((known_iff hcur).mp h)) (fun hf => by simpa [hf] using hff), .inr (hy ▸ hKD)⟩
  obtain ⟨t₂, g₂, hKU⟩ := C.invAux_spec heads hD hl hsing harg hF _ _ _ y (Nat.le_refl _)
    (List.prefix_refl _) (g₁.steps hcur) (g₁.steps hcur) g₁.kept hKy
  exact ⟨t₂, g₁.trans g₂, hKU⟩

/-! ## The signed product of a list of leaves -/

include C in
/-- **The signed product of a list of leaves is made known**, after a run that keeps what the
first pass keeps and on which every term of the list is a leaf, by a block that keeps it too. -/
theorem sumBlockKU_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀)
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) :
    ∀ (n : Nat) (L : List (Bool × Sig.GTerm)) {cur : GDetailedTrace Sig} {tc : GState Sig},
    L.length ≤ n → GSteps registry initialState cur tc → Kept registry D heads fresh cur →
    (∀ e ∈ L, Leaf registry op i u tc e.2) →
    ∃ t', Grows registry D heads fresh cur tc
        (sumBlockKU registry heads C.constructors V D₀ fresh n cur L) t' ∧
      Known t' (gprod registry.theory op i u L)
  | 0, L, cur, tc, hlen, hcur, hk, _ => by
      obtain rfl : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      simp only [sumBlockKU]
      split
      · rename_i hkn
        exact ⟨tc, Grows.refl hk tc, (known_iff hcur).mpr hkn⟩
      · obtain ⟨t', ext, hKU⟩ := C.kuOne_extends hD (t := tc) hk.deduction
        refine ⟨t', Grows.of_extends hk ext fun st hst => ?_, .inl hKU⟩
        rw [List.mem_singleton.mp hst]
        exact DeductionOrder.construction_plain (g := u) rfl
  | n + 1, L, cur, tc, hlen, hcur, hk, hL => by
      have hidem := registry.theory.normTerm_idempotent
      have hLn : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 := fun e he => (hL e he).1
      have hw := V.gprod_normal L
      simp only [sumBlockKU]
      split
      · rename_i hkn
        exact ⟨tc, Grows.refl hk tc, (known_iff hcur).mpr hkn⟩
      rename_i hkn
      split
      · rename_i hz
        obtain ⟨t', ext, hKU⟩ := C.kuOne_extends hD (t := tc) hk.deduction
        refine ⟨t', Grows.of_extends hk ext fun st hst => ?_, .inl ?_⟩
        · rw [List.mem_singleton.mp hst]
          exact DeductionOrder.construction_plain (g := u) rfl
        · rw [hz]; exact hKU
      rename_i hz
      split
      · -- with fresh names, a product without one: its construction from public names
        rename_i hff
        rw [Bool.and_eq_true] at hff
        have hF' := hF hff.1
        obtain ⟨t', g, hKU⟩ := DeductionOrder.Grows.ofConstruction hF' hk hw hff.2
          (C.gprod_constructible hF'.laws L fun e he =>
            known_constructible hF' hcur (hL e he).2.1)
        exact ⟨t', g, .inl hKU⟩
      rename_i hff
      have hfw : fresh = true → (gprod registry.theory op i u L).freshFree = false := fun hf => by
        simpa [hf] using hff
      generalize hW : gprod registry.theory op i u L = w at *
      -- an atom of the product, and a leaf of its sign there
      obtain ⟨σ, hσ⟩ : ∃ σ, (V.supp w).head? = some σ := by
        cases hh : V.supp w with
        | nil => exact absurd hh (V.supp_ne_nil hw hz)
        | cons c cs => exact ⟨c, rfl⟩
      have hσw : V.coef σ w ≠ 0 := V.coef_ne_zero hw (List.mem_of_head? hσ)
      have hcw : ∀ x, V.coef x w = V.wcoef x L := fun x => by
        rw [← hW]; exact V.coef_gprod hLn x
      obtain ⟨e, heL, -⟩ : ∃ e, L.find? (fun e => decide (0 < sgn e.1 * V.coef σ e.2 *
          V.coef σ w)) = some e ∧ True := by
        cases hf : L.find? (fun e => decide (0 < sgn e.1 * V.coef σ e.2 *
            V.coef σ w)) with
        | some e => exact ⟨e, rfl, trivial⟩
        | none =>
            exfalso
            obtain ⟨e', he', hp⟩ := V.exists_sign (hcw σ).symm hσw
            have := List.find?_eq_none.mp hf e' he'
            simp [hp] at this
      have heL' : e ∈ L := List.mem_of_find?_eq_some heL
      have hpe : 0 < sgn e.1 * V.coef σ e.2 * V.coef σ w := by
        simpa using List.find?_some heL
      simp only [hσ, heL]
      generalize hL' : L.erase e = L' at *
      have hperm : L.Perm (e :: L') := hL' ▸ List.perm_cons_erase heL'
      have hlen' : L'.length ≤ n := by
        have := hperm.length_eq
        simp at this
        omega
      have hL'sub : ∀ x ∈ L', x ∈ L := fun x hx => hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx)
      have hL'n : ∀ x ∈ L', registry.theory.normTerm x.2 = x.2 := fun x hx => hLn x (hL'sub x hx)
      have hleaf := hL e heL'
      have hℓn := hleaf.1
      have hcm : ∀ x, V.coef x (value registry.theory i e) = sgn e.1 * V.coef x e.2 :=
        fun x => V.coef_value hℓn x
      have hmn := value_normal (i := i) (e := e) hℓn
      have hcount : ∀ x, V.coef x w = V.coef x (gprod registry.theory op i u L') +
          sgn e.1 * V.coef x e.2 := by
        intro x
        rw [hcw x, V.wcoef_perm _ hperm, V.wcoef_cons, V.coef_gprod hL'n x]
        omega
      have hvn := V.gprod_normal L'
      have hwvm : w = registry.theory.normTerm (.func op [gprod registry.theory op i u L',
          value registry.theory i e]) :=
        V.ext hw (hidem _) fun x => by rw [hcount x, V.coef_mul hvn hmn, hcm x]
      split
      · -- the other leaves' product is the unit: the product is the leaf's value
        rename_i hvu
        obtain ⟨t', g, hK⟩ := C.valueKU_spec heads hD hl hsing harg hF hcur hk hleaf
        refine ⟨t', g, ?_⟩
        have : w = value registry.theory i e := V.ext hw hmn fun x => by
          rw [hcount x, hvu, V.coef_one, hcm x]; omega
        rw [this]; exact hK
      rename_i hvu
      split
      · -- no atom cancels: `ku_op(v, m)`
        rename_i hnorm
        obtain ⟨t₂, g₁, hKv⟩ := sumBlockKU_spec hD hl hsing harg hF n L' hlen' hcur hk
          fun x hx => hL x (hL'sub x hx)
        have hcur₁ := g₁.steps hcur
        obtain ⟨t₃, g₂, hKUv⟩ := C.kuOf_grows heads hsing harg hF hcur₁ g₁.kept hKv
        have hcur₂ := g₂.steps hcur₁
        obtain ⟨t₄, g₃, hKm⟩ := C.valueKU_spec heads hD hl hsing harg hF hcur₂ g₂.kept
          (hleaf.mono (g₁.le.trans g₂.le).2)
        obtain ⟨t₅, g₄, hKUm⟩ := C.kuOf_grows heads hsing harg hF (g₃.steps hcur₂) g₃.kept hKm
        obtain ⟨t₆, e₅, hKU⟩ := C.kuOp_extends hD g₄.kept.deduction hvn hmn
          ((g₃.le.trans g₄.le).2 hKUv) hKUm hnorm
        have g₅ := Grows.of_extends g₄.kept e₅ fun st hst => by
          rw [List.mem_singleton.mp hst]
          exact DeductionOrder.construction_plain (g := op) rfl
        exact ⟨t₆, g₁.trans (g₂.trans (g₃.trans (g₄.trans g₅))), .inl (hwvm ▸ hKU)⟩
      rename_i hnorm
      -- something cancels
      have hmσ : V.coef σ (value registry.theory i e) ≠ 0 := by
        rw [hcm]; intro h0; rw [h0] at hpe; simp at hpe
      have hmu : value registry.theory i e ≠ .func u [] := by
        intro h; apply hmσ; rw [h, V.coef_one]
      have hnc :
          V.noCancel (gprod registry.theory op i u L') (value registry.theory i e) = false := by
        cases h : V.noCancel (gprod registry.theory op i u L') (value registry.theory i e) with
        | false => rfl
        | true => exact absurd ((C.tests.normalApp_op hvn hmn).mpr ⟨hvu, hmu, h⟩) hnorm
      have hna : ¬ IsGAtom op i u e.2 := fun hat => by
        have h := V.atom_noCancel hat hℓn hvn hw (fun x => by rw [hcount x]) hpe
        rw [Prod.mk.eta, hnc] at h
        cases h
      rw [hcm] at hmσ
      have hKDℓ : GFact.KD e.2 ∈ tc.persistent := hleaf.2.2.resolve_right hna
      split
      · -- a leaf of positive sign: `d_op_0(ℓ, v)`, admitted
        rename_i hpos
        have hs : sgn e.1 = 1 := by simp [sgn, hpos]
        rw [hs] at hcount hpe
        have hme : value registry.theory i e = e.2 := by simp [value, hpos]
        obtain ⟨t₂, g₁, hKv⟩ := sumBlockKU_spec hD hl hsing harg hF n L' hlen' hcur hk
          fun x hx => hL x (hL'sub x hx)
        have hcur₁ := g₁.steps hcur
        obtain ⟨t₃, g₂, hKUv⟩ := C.kuOf_grows heads hsing harg hF hcur₁ g₁.kept hKv
        have hcur₂ := g₂.steps hcur₁
        unfold posTail
        by_cases hkn₃ : knownIn
            (cur ++ sumBlockKU registry heads C.constructors V D₀ fresh n cur L' ++
              kuOf registry heads fresh
                (cur ++ sumBlockKU registry heads C.constructors V D₀ fresh n cur L')
              (gprod registry.theory op i u L')) w = true
        · rw [ite_eq_left hkn₃]
          refine ⟨t₃, ?_, (known_iff (by simpa [List.append_assoc] using hcur₂)).mpr ?_⟩
          · rw [List.append_nil]; exact g₁.trans g₂
          · simpa [List.append_assoc] using hkn₃
        rw [ite_eq_right hkn₃]
        obtain ⟨t₄, e₃, hKD⟩ := C.dOp_extends hD g₂.kept.deduction hℓn hvn
          ((g₁.le.trans g₂.le).2 hKDℓ) hKUv
          (by rw [V.noCancel_comm hℓn hvn, ← hme]; exact hnc)
          (V.keeps_of hℓn hvn (by
            have h1 := hcount σ
            have h2 : V.coef σ e.2 + V.coef σ (gprod registry.theory op i u L') =
                V.coef σ w := by omega
            rw [h2]; simpa using hpe))
        have hwmv : registry.theory.normTerm (.func op [e.2, gprod registry.theory op i u L']) =
            w := (V.ext hw (hidem _) fun x => by
              rw [hcount x, V.coef_mul hℓn hvn]; omega).symm
        have g₃ := C.kd_grows heads hD (y := w) hcur₂ g₂.kept e₃ (by simp [groupSymbols])
          (by rw [C.arity_op]; exact Nat.two_pos) rfl
          (fun w' hw' => (C.dOp_conclusion hw').trans hwmv)
          (fun h => hkn₃ (by simpa [List.append_assoc] using (known_iff hcur₂).mp h)) hfw
        exact ⟨t₄, g₁.trans (g₂.trans g₃), .inr (hwmv ▸ hKD)⟩
      · -- a leaf of negative sign: the inverse of `ℓ · v⁻¹`
        rename_i hneg
        have hs : sgn e.1 = -1 := by simp [sgn, hneg]
        rw [hs] at hcount hpe
        have hme : value registry.theory i e = registry.theory.normTerm (.func i [e.2]) := by
          simp [value, hneg]
        have hnegn : ∀ x ∈ negL L', registry.theory.normTerm x.2 = x.2 := fun x hx => by
          obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
          exact hL'n x' hx'
        obtain ⟨t₂, g₁, hKv⟩ := sumBlockKU_spec hD hl hsing harg hF n (negL L')
          (by simpa [negL] using hlen') hcur hk fun x hx => by
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact hL x' (hL'sub x' hx')
        have hcv' : ∀ x, V.coef x (gprod registry.theory op i u (negL L')) =
            - V.coef x (gprod registry.theory op i u L') := fun x => by
          rw [V.coef_gprod hnegn x, V.wcoef_negL, V.coef_gprod hL'n x]
        have hv'n := V.gprod_normal (negL L')
        have hcur₁ := g₁.steps hcur
        obtain ⟨t₃, g₂, hKUv⟩ := C.kuOf_grows heads hsing harg hF hcur₁ g₁.kept hKv
        have hcur₂ := g₂.steps hcur₁
        unfold negTail
        by_cases hkn₃ : knownIn (cur ++ sumBlockKU registry heads C.constructors V D₀ fresh n cur
            (negL L') ++ kuOf registry heads fresh
              (cur ++ sumBlockKU registry heads C.constructors V D₀ fresh n cur (negL L'))
              (gprod registry.theory op i u (negL L'))) w = true
        · rw [ite_eq_left hkn₃]
          refine ⟨t₃, ?_, (known_iff (by simpa [List.append_assoc] using hcur₂)).mpr ?_⟩
          · rw [List.append_nil]; exact g₁.trans g₂
          · simpa [List.append_assoc] using hkn₃
        rw [ite_eq_right hkn₃]
        have hvv : registry.theory.normTerm (.func i [gprod registry.theory op i u (negL L')]) =
            gprod registry.theory op i u L' :=
          V.ext (hidem _) hvn fun x => by rw [V.coef_inv hv'n, hcv']; omega
        have hnc' : V.noCancel e.2 (gprod registry.theory op i u (negL L')) = false := by
          rw [← V.noCancel_inv hℓn hv'n, hvv, ← hme, V.noCancel_comm hmn hvn]; exact hnc
        have hkp := V.keeps_of hℓn hv'n (by
          rw [hcv']
          have h1 := hcount σ
          have h2 : V.coef σ e.2 + - V.coef σ (gprod registry.theory op i u L') =
              - V.coef σ w := by omega
          rw [h2, Int.mul_neg]
          have := hpe
          simp only [Int.neg_mul, Int.one_mul] at this
          omega)
        have hy : registry.theory.normTerm (.func i [w]) = registry.theory.normTerm
            (.func op [e.2, gprod registry.theory op i u (negL L')]) :=
          V.ext (hidem _) (hidem _) fun x => by
            rw [V.coef_inv hw, V.coef_mul hℓn hv'n, hcv', hcount x]; omega
        obtain ⟨t₄, g₃, hKU⟩ := C.negFinish_spec heads hD hl hsing harg hF hcur₂ g₂.kept hℓn hv'n
          ((g₁.le.trans g₂.le).2 hKDℓ) hKUv hnc' hkp hy
        refine ⟨t₄, g₁.trans (g₂.trans g₃), .inl ?_⟩
        have : registry.theory.normTerm (.func i [registry.theory.normTerm (.func i [w])]) = w :=
          V.ext (hidem _) hw fun x => by rw [V.coef_inv (hidem _), V.coef_inv hw]; omega
        rwa [this] at hKU

include C in
/-- **`KU` of the product of two known terms** is made known by a block that keeps what the run
keeps. -/
theorem productKU_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀)
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) {acc : GDetailedTrace Sig}
    {t : GState Sig} (hacc : GSteps registry initialState acc t)
    (hk : Kept registry D heads fresh acc) {a b : Sig.GTerm}
    (ha : registry.theory.normTerm a = a) (hb : registry.theory.normTerm b = b)
    (hKa : Known t a) (hKb : Known t b) :
    ∃ t', GrowsBy registry D heads false fresh acc t
        (productKU registry heads C.constructors V D₀ fresh acc a b) t' ∧
      GFact.KU (registry.theory.normTerm (.func op [a, b])) ∈ t'.persistent := by
  obtain ⟨ca, la⟩ := C.leaves_spec hD hl hacc hk.deduction hKa
  obtain ⟨cb, lb⟩ := C.leaves_spec hD hl hacc hk.deduction hKb
  have hLleaf : ∀ e ∈ leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b,
      Leaf registry op i u t e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact la e he
    · exact lb e he
  have hprod : gprod registry.theory op i u
      (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b) =
      registry.theory.normTerm (.func op [a, b]) :=
    V.ext (V.gprod_normal _) (registry.theory.normTerm_idempotent _) fun x => by
      rw [V.coef_gprod (fun e he => (hLleaf e he).1) x, V.coef_mul ha hb, V.wcoef_append, ca, cb]
  obtain ⟨t₁, g₁, hK⟩ := C.sumBlockKU_spec heads hD hl hsing harg hF _ _ (Nat.le_refl _) hacc
    hk hLleaf
  obtain ⟨t₂, g₂, hKU'⟩ := C.kuOf_grows heads hsing harg hF (g₁.steps hacc) g₁.kept hK
  refine ⟨t₂, (g₁.trans g₂).toBy false, ?_⟩
  rw [← hprod]
  exact hKU'

/-! ## The closure -/

include C in
/-- **What a group supplies for deconstruction before construction**: the block for `d_op_0`
and `d_inv_0` whose `KD` premise the run has only as `KU` (`orderBlock`).  Every symbol follows
every other. -/
def localOrderClosure : LocalOrderClosure registry D₀ heads where
  unfollowed := false
  unfollowed_of _ hg := by rw [C.tests.notFollows] at hg; cases hg
  exists_block := ⟨orderBlock registry heads C.constructors V D₀, by
    intro D hD hl hsing harg fresh acc t st g idx hF hacc hk honce hth hg hi hrule hadm hkeys hprem
      hnk
    have hidem := registry.theory.normTerm_idempotent
    obtain ⟨hKU, -⟩ := hprem.resolve_right fun h => Bool.false_ne_true h.1
    have ha := hadm g idx (hD.inT g hg) hi hrule
    rw [hth, hD.admits g hg] at ha
    by_cases hgX : groupSymbols op i u g = true
    swap
    · rw [Bool.not_eq_true] at hgX
      rw [C.tests.otherAdmits g idx _ _ hg hgX] at ha
      cases ha
    simp only [groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hgX
    rcases hgX with (hgX | hgX) | hgX <;> subst g
    · -- `d_op_0(x, k)`: the product of the leaves of `x` and `k`
      have har := C.arity_op
      have hi0 : idx = 0 := by
        rw [C.tests.admits_op] at ha
        simp only [Bool.and_eq_true, beq_iff_eq] at ha
        exact ha.1
      subst idx
      have hne : st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig i 0 := fun h =>
        C.inv_ne_op (kdTheoryRule_inj (by rw [har]; exact Nat.two_pos) (hrule.symm.trans h)).1.symm
      simp only [orderBlock, hne, ↓reduceIte]
      have hKx : Known t (registry.theory.normTerm (st.valuation ⟨0⟩)) := .inl hKU
      have hKk : Known t (registry.theory.normTerm (st.valuation ⟨1⟩)) :=
        .inl (hkeys 1 (by rw [har]; exact Nat.one_lt_two) (by omega))
      have hr : registry.theory.normTerm (.func op (constructionArgs st.valuation op)) =
          registry.theory.normTerm (.func op [registry.theory.normTerm (st.valuation ⟨0⟩),
            registry.theory.normTerm (st.valuation ⟨1⟩)]) := by
        refine registry.theory.normFunc_congr op _ _ ?_
        simp [constructionArgs, har, List.range_succ, hidem]
      rw [hr]
      exact C.productKU_spec heads hD hl hsing harg hF hacc hk (hidem _) (hidem _) hKx hKk
    · -- `d_inv_0(x)`: the inverse of `x`
      have har := C.arity_inv
      obtain rfl : idx = 0 := by rw [har] at hi; omega
      simp only [orderBlock, hrule, ↓reduceIte]
      have hr : registry.theory.normTerm (.func i (constructionArgs st.valuation i)) =
          registry.theory.normTerm (.func i [registry.theory.normTerm (st.valuation ⟨0⟩)]) := by
        refine registry.theory.normFunc_congr i _ _ ?_
        simp [constructionArgs, har, hidem]
      rw [hr]
      obtain ⟨t', g, hK⟩ := C.invAux_spec heads hD hl hsing harg hF acc.length acc acc _
        (Nat.le_refl _) (List.prefix_refl _) hacc hacc hk (.inl hKU)
      exact ⟨t', g.toBy false, hK⟩
    · rw [C.arity_one] at hi
      omega⟩

end Local


end Tamalean.Metatheory.Theories.Group
