module

public import Tamalean.Metatheory.Theories.Group.Carrier
public import Tamalean.Metatheory.Theories.Xor.DeductionClosure
import Mathlib.Tactic.Linarith

/-!
# Normal deduction at a group: the known terms are closed under its symbols

For a registry whose carrier has an abelian group at `op`, `i`, `u` (`Local`), the terms the
attacker knows are closed under the three symbols by steps that meet the group's tests, next to any
other theories: the group's closure in local form (`Local.localClosure`).  The argument is xor's
(`Xor/DeductionClosure.lean`), with integer coefficients for parities and signs for inverses:

* **the leaves of a known term** (`leaves`), signed: a term the run has as `KD` is its own leaf;
  otherwise the unit has none, a term whose `KU` the run first concludes by `ku_op` has the leaves
  of the step's two premises, one it first concludes by `ku_inv` the leaves of its premise with
  their signs changed, and any other is an atom, its own leaf.  A known term is the signed product
  of its leaves (`leaves_spec`); a leaf is known, and the run has it as `KD` or it is an atom
  (`Leaf`).  A construction at another theory's symbol concludes an atom
  (`TheoryDeduction.LandsOff`).
* **the signed product of a list of leaves is made known** (`sumBlock`, by induction on the list):
  where it is known, nothing; where it is the unit, `ku_one`.  Otherwise take an atom `σ` of it and
  a leaf whose signed coefficient at `σ` has the product's sign; make the leaf's signed value `m`
  known (`valueBlock`: an inverse by `ku_inv` of an atom, or by `d_inv_0` of a term the run has as
  `KD`), and the product `v` of the other leaves.  Then `ku_op(v, m)` where no atom cancels, and
  `d_op_0(m, v)` otherwise, which is admitted: `m` is then no atom's value, so the run has it as
  `KD`, an atom cancels, and `σ` stays.
* **at the symbols** (`closureBlock`): the product of the leaves of the two arguments, the inverse
  of an argument's, and `ku_one`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff
  concluded_of_mem)
open Tamalean.Metatheory.Theories.Xor (firstConcluding firstConcluding_some firstConcluding_none
  runSplit persistentPrefix derives_of_construction)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem isAtom_iff {op i u : Sig.FunSym} {t : Sig.GTerm} :
    isAtom op i u t = true ↔ IsGAtom op i u t := by
  match t with
  | .metaVar e => exact e.elim
  | .fresh n => exact ⟨fun _ => isGAtom_fresh n, fun _ => rfl⟩
  | .const c => exact ⟨fun _ => isGAtom_const c, fun _ => rfl⟩
  | .func f [] => simp [isAtom, IsGAtom, Spine.IsApp]
  | .func f [a] => simp [isAtom, IsGAtom, Spine.IsApp]
  | .func f [a, b] => simp [isAtom, IsGAtom, Spine.IsApp]
  | .func f (_ :: _ :: _ :: _) => simp [isAtom, IsGAtom, Spine.IsApp]

/-- The three symbols of the group are constructors. -/
structure Constructors (op i u : Sig.FunSym) : Prop where
  op : Sig.isDestructor op = false
  inv : Sig.isDestructor i = false
  one : Sig.isDestructor u = false

open Tamalean.Engine.KnowledgeInvariant in
/-- **What the group's closures read of a registry**: the carrier's group at `op`, `i`, `u`
(`GroupCarrier`), the registry's shape and fresh names' payload, `coerce`, the deconstruction
rules at the first arguments of the product and the inverse, and the three symbols, constructors
with their arities.  Nothing about other symbols. -/
structure Local (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (op i u : Sig.FunSym) : Prop where
  carrier : GroupCarrier registry.theory op i u
  split : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys
  payload : registry.freshPayloadCheck = true
  coerce : AttackerRules.coerce Sig ∈ registry.rules
  constructors : Constructors op i u
  arity_op : Sig.funArity op = 2
  arity_inv : Sig.funArity i = 1
  arity_one : Sig.funArity u = 0
  kdOp : AttackerRules.kdTheory Sig op 0 constructors.op ∈ registry.rules
  kdInv : AttackerRules.kdTheory Sig i 0 constructors.inv ∈ registry.rules

/-! ## Signed products -/

/-- The sign of a signed term. -/
def sgn (b : Bool) : Int := if b then 1 else -1

/-- The value of a signed term: the term, or its inverse. -/
def value (T : GTheory Sig) (i : Sig.FunSym) (e : Bool × Sig.GTerm) : Sig.GTerm :=
  if e.1 then e.2 else T.normTerm (.func i [e.2])

/-- The product of the values of a list of signed terms, in normal form. -/
def gprod (T : GTheory Sig) (op i u : Sig.FunSym) : List (Bool × Sig.GTerm) → Sig.GTerm
  | [] => .func u []
  | e :: es => T.normTerm (.func op [value T i e, gprod T op i u es])

/-- The signed sum of the coefficients at `x` of a list of signed terms. -/
def wcoef (op i u : Sig.FunSym) (x : Sig.GTerm) (L : List (Bool × Sig.GTerm)) : Int :=
  (L.map fun e => sgn e.1 * coef op i u x e.2).sum

/-- The signs changed. -/
def negL (L : List (Bool × Sig.GTerm)) : List (Bool × Sig.GTerm) := L.map fun e => (!e.1, e.2)

section Wcoef

variable {op i u : Sig.FunSym} {x : Sig.GTerm}

theorem wcoef_nil : wcoef op i u x [] = 0 := rfl

theorem wcoef_cons (e : Bool × Sig.GTerm) (L : List (Bool × Sig.GTerm)) :
    wcoef op i u x (e :: L) = sgn e.1 * coef op i u x e.2 + wcoef op i u x L := by
  simp [wcoef]

theorem wcoef_append (L M : List (Bool × Sig.GTerm)) :
    wcoef op i u x (L ++ M) = wcoef op i u x L + wcoef op i u x M := by
  simp [wcoef]

theorem wcoef_negL (L : List (Bool × Sig.GTerm)) :
    wcoef op i u x (negL L) = - wcoef op i u x L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      simp only [negL, List.map_cons] at ih ⊢
      rw [wcoef_cons, wcoef_cons, ih]
      cases e.1 <;> simp [sgn] <;> omega

theorem wcoef_perm {L M : List (Bool × Sig.GTerm)} (h : L.Perm M) :
    wcoef op i u x L = wcoef op i u x M := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [wcoef_cons, wcoef_cons, ih]
  | swap e e' L => rw [wcoef_cons, wcoef_cons, wcoef_cons, wcoef_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A nonzero signed sum has a term of its sign.** -/
theorem exists_sign {L : List (Bool × Sig.GTerm)} {c : Int} (hc : wcoef op i u x L = c)
    (h0 : c ≠ 0) : ∃ e ∈ L, 0 < sgn e.1 * coef op i u x e.2 * c := by
  by_contra hno
  simp only [not_exists, not_and, not_lt] at hno
  have : wcoef op i u x L * c ≤ 0 := by
    clear hc
    induction L with
    | nil => simp [wcoef]
    | cons e L ih =>
        rw [wcoef_cons, Int.add_mul]
        have h1 := hno e (by simp)
        have h2 := ih fun e' he' => hno e' (by simp [he'])
        omega
  rw [hc] at this
  rcases lt_or_gt_of_ne h0 with h | h <;> nlinarith

end Wcoef

namespace GroupCarrier

variable {T : GTheory Sig} {op i u : Sig.FunSym} (h : GroupCarrier T op i u)
include h

theorem value_normal {e : Bool × Sig.GTerm} (he : T.normTerm e.2 = e.2) :
    T.normTerm (value T i e) = value T i e := by
  unfold value
  split
  · exact he
  · exact T.normTerm_idempotent _

theorem coef_value {e : Bool × Sig.GTerm} (he : T.normTerm e.2 = e.2) (x : Sig.GTerm) :
    coef op i u x (value T i e) = sgn e.1 * coef op i u x e.2 := by
  unfold value sgn
  split
  · simp
  · rw [h.coef_inv he]; simp

theorem gprod_normal :
    ∀ L : List (Bool × Sig.GTerm), T.normTerm (gprod T op i u L) = gprod T op i u L
  | [] => h.one
  | _ :: _ => T.normTerm_idempotent _

/-- **The coefficients of a signed product** are the signed sums of the terms'. -/
theorem coef_gprod : ∀ {L : List (Bool × Sig.GTerm)}, (∀ e ∈ L, T.normTerm e.2 = e.2) →
    ∀ x, coef op i u x (gprod T op i u L) = wcoef op i u x L
  | [], _, x => by simp [gprod, wcoef]
  | e :: L, hL, x => by
      rw [gprod, h.coef_mul (h.value_normal (hL e (by simp))) (h.gprod_normal L),
        h.coef_value (hL e (by simp)), coef_gprod (fun e' he' => hL e' (by simp [he'])) x,
        wcoef_cons]

end GroupCarrier

/-! ## Leaves -/

/-- **The signed leaves of a known term**, read off the run `dt` with the fuel `n`: a term the run
has as `KD` is its own leaf; otherwise the unit has none, a term whose `KU` the run first concludes
by `ku_op` the leaves of the two premises, by `ku_inv` those of the premise with their signs
changed, and any other term is its own leaf. -/
def leavesAux (T : GTheory Sig) (op i u : Sig.FunSym) :
    Nat → GDetailedTrace Sig → Sig.GTerm → List (Bool × Sig.GTerm)
  | 0, _, w => [(true, w)]
  | n + 1, dt, w =>
      if kdConcludedIn dt w then [(true, w)]
      else if w = .func u [] then []
      else
        match firstConcluding (.KU w) dt with
        | some (pre, a) =>
            if a.lawfulRule.rule = AttackerRules.kuApplyRule Sig op then
              leavesAux T op i u n pre (T.normTerm (a.valuation ⟨0⟩)) ++
                leavesAux T op i u n pre (T.normTerm (a.valuation ⟨1⟩))
            else if a.lawfulRule.rule = AttackerRules.kuApplyRule Sig i then
              negL (leavesAux T op i u n pre (T.normTerm (a.valuation ⟨0⟩)))
            else [(true, w)]
        | none => [(true, w)]

/-- The leaves of a known term of a run. -/
def leaves (T : GTheory Sig) (op i u : Sig.FunSym) (dt : GDetailedTrace Sig) (w : Sig.GTerm) :
    List (Bool × Sig.GTerm) :=
  leavesAux T op i u dt.length dt w

/-- **A leaf**: a known normal form the run has as `KD`, or an atom. -/
def Leaf (registry : GRuleRegistry Sig) [RegistryCarrier registry] (op i u : Sig.FunSym)
    (t : GState Sig) (ℓ : Sig.GTerm) : Prop :=
  registry.theory.normTerm ℓ = ℓ ∧ Known t ℓ ∧ (GFact.KD ℓ ∈ t.persistent ∨ IsGAtom op i u ℓ)

theorem Leaf.mono {registry : GRuleRegistry Sig} [RegistryCarrier registry] {op i u : Sig.FunSym}
    {t t' : GState Sig} (hle : t.persistent ⊆ t'.persistent) {ℓ : Sig.GTerm}
    (hl : Leaf registry op i u t ℓ) : Leaf registry op i u t' ℓ :=
  ⟨hl.1, hl.2.1.mono hle, hl.2.2.imp_left fun h => hle h⟩

/-! ## The blocks -/

section Blocks

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {op i u : Sig.FunSym} (K : Constructors op i u)

/-- `ku_op(a, b)`. -/
def kuOp (a b : Sig.GTerm) : GStep Sig := kuStep registry op K.op [a, b]

/-- `ku_inv(a)`. -/
def kuInv (a : Sig.GTerm) : GStep Sig := kuStep registry i K.inv [a]

/-- `ku_one`. -/
def kuOne : GStep Sig := kuStep registry u K.one []

/-- `d_op_0(t, k)`: from `KD t` and `KU k`. -/
def dOp (t k : Sig.GTerm) : GStep Sig := deconstructionStep registry op 0 K.op [t, k]

/-- `d_inv_0(t)`: from `KD t`. -/
def dInv (t : Sig.GTerm) : GStep Sig := deconstructionStep registry i 0 K.inv [t]

/-- **The block that makes a signed leaf's value known**, after the run `cur`: nothing for the
leaf itself; for its inverse, `ku_inv` of an atom, and otherwise `d_inv_0` where the run has no
`KD` of the inverse. -/
def valueBlock (cur : GDetailedTrace Sig) (e : Bool × Sig.GTerm) : GDetailedTrace Sig :=
  if e.1 then []
  else if isAtom op i u e.2 then coerceTo registry cur e.2 ++ [kuInv registry K e.2]
  else if kdConcludedIn cur (registry.theory.normTerm (.func i [e.2])) then []
  else [dInv registry K e.2]

/-- **The block that makes the signed product of a list of leaves known**, after the run `cur`,
with the fuel `n`. -/
def sumBlock : Nat → GDetailedTrace Sig → List (Bool × Sig.GTerm) → GDetailedTrace Sig
  | 0, cur, _ => if knownIn cur (.func u []) then [] else [kuOne registry K]
  | n + 1, cur, L =>
      if knownIn cur (gprod registry.theory op i u L) then []
      else if gprod registry.theory op i u L = .func u [] then [kuOne registry K]
      else
        match (gatoms op i u (gprod registry.theory op i u L)).head? with
        | none => []
        | some σ =>
            match L.find? (fun e => decide (0 < sgn e.1 * coef op i u σ e.2 *
                coef op i u σ (gprod registry.theory op i u L))) with
            | none => []
            | some e =>
                sumBlock n cur (L.erase e) ++
                  (valueBlock registry K (cur ++ sumBlock n cur (L.erase e)) e ++
                    if knownIn (cur ++ sumBlock n cur (L.erase e) ++
                        valueBlock registry K (cur ++ sumBlock n cur (L.erase e)) e)
                        (gprod registry.theory op i u L) then []
                    else if normalApp op i u op [gprod registry.theory op i u (L.erase e),
                        value registry.theory i e] then
                      coerceTo registry (cur ++ sumBlock n cur (L.erase e) ++
                          valueBlock registry K (cur ++ sumBlock n cur (L.erase e)) e)
                          (gprod registry.theory op i u (L.erase e)) ++
                        (coerceTo registry (cur ++ sumBlock n cur (L.erase e) ++
                            valueBlock registry K (cur ++ sumBlock n cur (L.erase e)) e ++
                            coerceTo registry (cur ++ sumBlock n cur (L.erase e) ++
                              valueBlock registry K (cur ++ sumBlock n cur (L.erase e)) e)
                              (gprod registry.theory op i u (L.erase e)))
                            (value registry.theory i e) ++
                          [kuOp registry K (gprod registry.theory op i u (L.erase e))
                            (value registry.theory i e)])
                    else
                      coerceTo registry (cur ++ sumBlock n cur (L.erase e) ++
                          valueBlock registry K (cur ++ sumBlock n cur (L.erase e)) e)
                          (gprod registry.theory op i u (L.erase e)) ++
                        [dOp registry K (value registry.theory i e)
                          (gprod registry.theory op i u (L.erase e))])

/-- **The block of the closure**, by the symbol: the signed product of the leaves of the
arguments, with their signs changed under the inverse; `ku_one` for the unit. -/
def closureBlock (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) :
    GDetailedTrace Sig :=
  match args with
  | [a, b] =>
      if g = op then
        sumBlock registry K
          (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b).length acc
          (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b)
      else []
  | [a] =>
      if g = i then
        sumBlock registry K (negL (leaves registry.theory op i u acc a)).length acc
          (negL (leaves registry.theory op i u acc a))
      else []
  | [] => if g = u then [kuOne registry K] else []
  | _ => []

end Blocks

/-! ## The tests, read -/

section TestFacts

variable {op i u : Sig.FunSym}

theorem normalApp_op_iff {a b : Sig.GTerm} :
    normalApp op i u op [a, b] = true ↔ a ≠ .func u [] ∧ b ≠ .func u [] ∧
      ∀ x ∈ gatoms op i u a, 0 ≤ coef op i u x a * coef op i u x b := by
  simp only [normalApp, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    noCancel, List.all_eq_true, gcoefT_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun x hx => of_decide_eq_true (h3 x hx)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun x hx => decide_eq_true (h3 x hx)⟩

theorem admits_op {t k : Sig.GTerm} (h : admitsKey op i u t k = true) :
    admits op i u op 0 t [k] = true := by
  simp [admits, h]

theorem admitsKey_of {t k : Sig.GTerm} {x y : Sig.GTerm} (hx : x ∈ gatoms op i u t)
    (hxk : coef op i u x t * coef op i u x k < 0) (hy : y ∈ gatoms op i u t)
    (hyt : coef op i u y t ≠ 0) (hyk : coef op i u y t + coef op i u y k ≠ 0) :
    admitsKey op i u t k = true := by
  simp only [admitsKey, Bool.and_eq_true, List.any_eq_true, gcoefT_eq]
  exact ⟨⟨x, hx, decide_eq_true hxk⟩, y, hy, decide_eq_true hyt, decide_eq_true hyk⟩

end TestFacts

/-! ## The closure -/

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {op i u : Sig.FunSym}
  (C : Local registry op i u)

include C in
theorem kuApply_mem {g : Sig.FunSym} (hg : Sig.isDestructor g = false) :
    AttackerRules.kuApply Sig g hg ∈ registry.rules := by
  obtain ⟨axioms, ps, thys, hs⟩ := C.split
  exact kuApply_mem_of_split hs hg

include C in
theorem inv_ne_op : i ≠ op := fun he => by
  have := C.arity_inv; rw [he, C.arity_op] at this; cases this

include C in
theorem one_ne_op : u ≠ op := fun he => by
  have := C.arity_one; rw [he, C.arity_op] at this; cases this

include C in
theorem one_ne_inv : u ≠ i := fun he => by
  have := C.arity_one; rw [he, C.arity_inv] at this; cases this

/-- **A construction at another symbol concludes a term off the group's layer**, on a run that
meets tests landing off it there. -/
theorem offLayer_of_landsOff {D : TheoryDeduction Sig}
    (hl : D.LandsOff registry.theory (deduction op i u)) {dt : GDetailedTrace Sig}
    {t : GState Sig} (hdt : GSteps registry initialState dt t) (hnd : normalDeduction D dt)
    {st : GStep Sig} (hst : st ∈ dt) {g : Sig.FunSym} (hgd : Sig.isDestructor g = false)
    (hgX : groupSymbols op i u g = false)
    (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    onLayer (groupSymbols op i u)
      (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) = false := by
  have hth : st.theory = registry.theory := hdt.step_theory st hst
  have h := hl g hgd hgX ((constructionArgs st.valuation g).map registry.theory.normTerm)
    (by simp [constructionArgs])
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact registry.theory.normTerm_idempotent b)
    (fun hDg => by
      have := (hnd.1 st hst).1 g hDg hr
      rwa [hth] at this)
  rwa [registry.theory.normFunc_congr g _ (constructionArgs st.valuation g)
    (by simp [registry.theory.normTerm_idempotent])] at h

include C in
/-- **What the leaves of a known term are**: the term is the signed product of its leaves, and
each is a leaf of the run. -/
theorem leavesAux_spec {D : TheoryDeduction Sig}
    (hl : D.LandsOff registry.theory (deduction op i u)) :
    ∀ (n : Nat) (dt : GDetailedTrace Sig) {t : GState Sig} (w : Sig.GTerm),
    dt.length ≤ n → GSteps registry initialState dt t → DerivedOnce dt → normalDeduction D dt →
    Known t w →
    (∀ x, coef op i u x w = wcoef op i u x (leavesAux registry.theory op i u n dt w)) ∧
    ∀ e ∈ leavesAux registry.theory op i u n dt w, Leaf registry op i u t e.2
  | 0, dt, t, w, hlen, hdt, _, _, hk => by
      obtain rfl : dt = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      exfalso
      rcases hk with hk | hk <;>
        · obtain ⟨c, hc, -⟩ := concluded_of_mem hdt (GState.mem_def.mpr (.inr hk))
          cases hc
  | n + 1, dt, t, w, hlen, hdt, honce, hnd, hk => by
      have hT := C.carrier
      have hw : registry.theory.normTerm w = w := Known.normal hdt hk
      have self : (GFact.KD w ∈ t.persistent ∨ IsGAtom op i u w) →
          (∀ x, coef op i u x w = wcoef op i u x [(true, w)]) ∧
            ∀ e ∈ [(true, w)], Leaf registry op i u t e.2 :=
        fun hlf => ⟨fun x => by simp [wcoef, sgn], fun e he => by
          rw [List.mem_singleton.mp he]; exact ⟨hw, hk, hlf⟩⟩
      unfold leavesAux
      by_cases hkd : kdConcludedIn dt w = true
      · rw [ite_eq_left hkd]
        exact self (.inl ((kd_mem_iff hdt).mpr hkd))
      rw [ite_eq_right hkd]
      have hKDn : GFact.KD w ∉ t.persistent := fun h => hkd ((kd_mem_iff hdt).mp h)
      have hKU : GFact.KU w ∈ t.persistent := hk.resolve_right hKDn
      by_cases hz : w = .func u []
      · rw [ite_eq_left hz]
        exact ⟨fun x => by rw [hz, coef_one]; rfl, fun _ h => absurd h List.not_mem_nil⟩
      rw [ite_eq_right hz]
      cases hfu : firstConcluding (GFact.KU w) dt with
      | none =>
          exfalso
          obtain ⟨c, hc, hcf⟩ := concluded_of_mem hdt (GState.mem_def.mpr (.inr hKU))
          exact firstConcluding_none hfu c hc hcf
      | some p =>
          obtain ⟨pre, a⟩ := p
          obtain ⟨rest, hsplit, hca, hfirst⟩ := firstConcluding_some hfu
          simp only []
          have hdt' := hdt
          rw [hsplit] at hdt'
          obtain ⟨s₁, s₂, hpre, htr⟩ := runSplit hdt'
          have hth : a.theory = registry.theory := htr.theory_eq
          have hlen' : pre.length ≤ n := by rw [hsplit] at hlen; simp at hlen; omega
          have hsub : List.Sublist pre dt := hsplit ▸ List.sublist_append_left _ _
          have honce' : DerivedOnce pre := ⟨honce.1.sublist hsub, honce.2.sublist hsub⟩
          have hnd' : normalDeduction D pre := hnd.sublist hsub
          have lift : ∀ ℓ, Leaf registry op i u s₁ ℓ → Leaf registry op i u t ℓ := by
            intro ℓ ⟨h1, h2, h3⟩
            refine ⟨h1, h2.imp (fun h => persistentPrefix hpre hdt' h rfl)
              (fun h => persistentPrefix hpre hdt' h rfl), h3.imp_left fun h =>
                persistentPrefix hpre hdt' h rfl⟩
          -- a construction of the run concluding `KU w` after the first one derives it again
          have twice : ∀ (g : Sig.FunSym),
              a.lawfulRule.rule ≠ AttackerRules.kuApplyRule Sig g → ∀ st ∈ dt,
              st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g → GFact.KU w ∈ st.conclusion →
              False := by
            intro g hng st hst hrg hcst
            have honce'' := honce
            rw [hsplit] at hst honce''
            rcases List.mem_append.mp hst with hst | hst
            · exact hfirst st hst hcst
            · rcases List.mem_cons.mp hst with rfl | hst
              · exact hng hrg
              · have hpair : MergedPair GFact.isKU a st := by
                  have h1 := honce''.1
                  unfold MergedBy PairwiseOrdered at h1
                  exact (List.pairwise_cons.mp (List.pairwise_append.mp h1).2.1).1 st hst
                exact hpair _ hcst rfl (derives_of_construction hrg hcst) hca
          split
          · -- `ku_op` concluded `KU w` first: the leaves of its two premises
            rename_i hr
            have har := C.arity_op
            have hKU₀ := htr.persistent_premise
              (construction_mem_premise hr (k := 0) (by rw [har]; exact Nat.two_pos)) rfl
            have hKU₁ := htr.persistent_premise
              (construction_mem_premise hr (k := 1) (by rw [har]; exact Nat.one_lt_two)) rfl
            rw [hth] at hKU₀ hKU₁
            obtain ⟨c₀, l₀⟩ := leavesAux_spec hl n pre _ hlen' hpre honce' hnd' (.inl hKU₀)
            obtain ⟨c₁, l₁⟩ := leavesAux_spec hl n pre _ hlen' hpre honce' hnd' (.inl hKU₁)
            have hweq : w = registry.theory.normTerm (.func op
                [registry.theory.normTerm (a.valuation ⟨0⟩),
                  registry.theory.normTerm (a.valuation ⟨1⟩)]) := by
              rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hca
              rw [hca]
              refine registry.theory.normFunc_congr op _ _ ?_
              simp [constructionArgs, har, List.range_succ, registry.theory.normTerm_idempotent]
            refine ⟨fun x => ?_, fun e he => ?_⟩
            · rw [hweq, hT.coef_mul (registry.theory.normTerm_idempotent _)
                (registry.theory.normTerm_idempotent _), wcoef_append, c₀, c₁]
            · rcases List.mem_append.mp he with he | he
              · exact lift _ (l₀ e he)
              · exact lift _ (l₁ e he)
          · split
            · -- `ku_inv` concluded `KU w` first: the leaves of its premise, signs changed
              rename_i _ hr
              have har := C.arity_inv
              have hKU₀ := htr.persistent_premise
                (construction_mem_premise hr (k := 0) (by rw [har]; exact Nat.one_pos)) rfl
              rw [hth] at hKU₀
              obtain ⟨c₀, l₀⟩ := leavesAux_spec hl n pre _ hlen' hpre honce' hnd' (.inl hKU₀)
              have hweq : w = registry.theory.normTerm (.func i
                  [registry.theory.normTerm (a.valuation ⟨0⟩)]) := by
                rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hca
                rw [hca]
                refine registry.theory.normFunc_congr i _ _ ?_
                simp [constructionArgs, har, registry.theory.normTerm_idempotent]
              refine ⟨fun x => ?_, fun e he => ?_⟩
              · rw [hweq, hT.coef_inv (registry.theory.normTerm_idempotent _), wcoef_negL, c₀]
              · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
                exact lift _ (l₀ e' he')
            · -- another step concluded `KU w` first: an atom
              rename_i hr₁ hr₂
              refine self (.inr ?_)
              rcases ku_only_cases_of C.split C.payload hdt hKU hKDn with
                ⟨c, rfl⟩ | ⟨m, rfl⟩ | ⟨st, hst, g, hgd, hrg, hstT, hug, -⟩
              · exact isGAtom_const c
              · exact isGAtom_fresh m
              · have hcst : GFact.KU w ∈ st.conclusion := by
                  rw [construction_mem_conclusion hrg, hstT, hug]
                cases hgX : groupSymbols op i u g with
                | false =>
                    rw [hug]
                    exact isGAtom_of_offLayer (offLayer_of_landsOff hl hdt hnd hst hgd hgX hrg)
                | true =>
                    exfalso
                    simp only [groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hgX
                    rcases hgX with (rfl | rfl) | rfl
                    · exact twice _ hr₁ st hst hrg hcst
                    · exact twice _ hr₂ st hst hrg hcst
                    · apply hz
                      rw [hug]
                      have : constructionArgs st.valuation g = [] := by
                        simp [constructionArgs, C.arity_one]
                      rw [this, hT.one]

include C in
theorem leaves_spec {D : TheoryDeduction Sig} (hl : D.LandsOff registry.theory (deduction op i u))
    {dt : GDetailedTrace Sig} {t : GState Sig} {w : Sig.GTerm}
    (hdt : GSteps registry initialState dt t) (honce : DerivedOnce dt) (hnd : normalDeduction D dt)
    (hk : Known t w) :
    (∀ x, coef op i u x w = wcoef op i u x (leaves registry.theory op i u dt w)) ∧
    ∀ e ∈ leaves registry.theory op i u dt w, Leaf registry op i u t e.2 :=
  C.leavesAux_spec hl dt.length dt w (Nat.le_refl _) hdt honce hnd hk

/-! ### The steps, and what each extends -/

variable {D : TheoryDeduction Sig} (hD : D.AgreesOn (deduction op i u))
include hD

theorem not_notFollows {p : Sig.FunSym × Sig.FunSym}
    (hg : groupSymbols op i u p.1 = true ∨ groupSymbols op i u p.2 = true) : p ∉ D.notFollows :=
  fun hs => absurd ((hD.notFollows p hg).mp hs) (List.not_mem_nil)

include C in
/-- **`ku_op(a, b)`**, for a normal application. -/
theorem kuOp_extends {cur : GDetailedTrace Sig} {t : GState Sig} (hcrit : normalDeduction D cur)
    {a b : Sig.GTerm} (ha : registry.theory.normTerm a = a) (hb : registry.theory.normTerm b = b)
    (hKa : GFact.KU a ∈ t.persistent) (hKb : GFact.KU b ∈ t.persistent)
    (hn : normalApp op i u op [a, b] = true) :
    ∃ t', Extends registry D cur t [kuOp registry C.constructors a b] t' ∧
      GFact.KU (registry.theory.normTerm (.func op [a, b])) ∈ t'.persistent :=
  Extends.construction (D := D) (C.kuApply_mem C.constructors.op) hcrit (args := [a, b])
    (by simp [C.arity_op])
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rwa [ha]
      · rwa [hb])
    (fun _ => by
      rw [hD.normalApp op (by simp [deduction, groupSymbols])]
      simp only [List.map_cons, List.map_nil, ha, hb]
      exact hn)

include C in
/-- **`ku_inv(a)`**, for a normal application. -/
theorem kuInv_extends {cur : GDetailedTrace Sig} {t : GState Sig} (hcrit : normalDeduction D cur)
    {a : Sig.GTerm} (ha : registry.theory.normTerm a = a) (hKa : GFact.KU a ∈ t.persistent)
    (hn : normalApp op i u i [a] = true) :
    ∃ t', Extends registry D cur t [kuInv registry C.constructors a] t' ∧
      GFact.KU (registry.theory.normTerm (.func i [a])) ∈ t'.persistent :=
  Extends.construction (D := D) (C.kuApply_mem C.constructors.inv) hcrit (args := [a])
    (by simp [C.arity_inv])
    (by
      intro x hx
      rw [List.mem_singleton.mp hx, ha]; exact hKa)
    (fun _ => by
      rw [hD.normalApp i (by simp [deduction, groupSymbols])]
      simp only [List.map_cons, List.map_nil, ha]
      exact hn)

include C in
/-- **`ku_one`.** -/
theorem kuOne_extends {cur : GDetailedTrace Sig} {t : GState Sig} (hcrit : normalDeduction D cur) :
    ∃ t', Extends registry D cur t [kuOne registry C.constructors] t' ∧
      GFact.KU (.func u []) ∈ t'.persistent := by
  obtain ⟨t', ext, hKU⟩ := Extends.construction (D := D) (C.kuApply_mem C.constructors.one)
    hcrit (args := []) (by simp [C.arity_one]) (by simp)
    (fun _ => by
      rw [hD.normalApp u (by simp [deduction, groupSymbols])]
      rfl)
  rw [C.carrier.one] at hKU
  exact ⟨t', ext, hKU⟩

include C in
/-- **`d_op_0(t, k)`**, for a normal `t` the run has as `KD` and a normal key `k` it has as `KU`
that `admitsKey`. -/
theorem dOp_extends {cur : GDetailedTrace Sig} {s : GState Sig} (hcrit : normalDeduction D cur)
    {t k : Sig.GTerm} (ht : registry.theory.normTerm t = t) (hk : registry.theory.normTerm k = k)
    (hKD : GFact.KD t ∈ s.persistent) (hKU : GFact.KU k ∈ s.persistent)
    (hadm : admitsKey op i u t k = true) :
    ∃ s', Extends registry D cur s [dOp registry C.constructors t k] s' ∧
      GFact.KD (registry.theory.normTerm (.func op [t, k])) ∈ s'.persistent := by
  have har := C.arity_op
  have hi : 0 < Sig.funArity op := by rw [har]; exact Nat.two_pos
  refine Extends.deconstruction (D := D) C.kdOp hcrit (args := [t, k]) (by simp [har]) hi
    (by
      intro j hj
      match j, hj with
      | 0, _ => simpa [ht] using hKD
      | 1, _ => simpa [hk] using hKU)
    (by
      rw [hD.admits op (by simp [deduction, groupSymbols])]
      simp [deduction, admits, argVal, har, List.range_succ, ht, hk, hadm])
    (fun _ p hp hpg => absurd hp (not_notFollows hD (.inr (by rw [hpg]; simp [groupSymbols]))))

include C in
/-- **`d_inv_0(t)`**, for a normal `t` the run has as `KD` that is no atom. -/
theorem dInv_extends {cur : GDetailedTrace Sig} {s : GState Sig} (hcrit : normalDeduction D cur)
    {t : Sig.GTerm} (ht : registry.theory.normTerm t = t) (hKD : GFact.KD t ∈ s.persistent)
    (hna : ¬ IsGAtom op i u t) :
    ∃ s', Extends registry D cur s [dInv registry C.constructors t] s' ∧
      GFact.KD (registry.theory.normTerm (.func i [t])) ∈ s'.persistent := by
  have har := C.arity_inv
  have hi : 0 < Sig.funArity i := by rw [har]; exact Nat.one_pos
  have hna' : isAtom op i u t = false := by
    cases h : isAtom op i u t with
    | false => rfl
    | true => exact absurd (isAtom_iff.mp h) hna
  refine Extends.deconstruction (D := D) C.kdInv hcrit (args := [t]) (by simp [har]) hi
    (by
      intro j hj
      match j, hj with
      | 0, _ => simpa [ht] using hKD)
    (by
      rw [hD.admits i (by simp [deduction, groupSymbols])]
      simp [deduction, admits, argVal, har, ht, hna', C.inv_ne_op])
    (fun _ p hp hpg => absurd hp (not_notFollows hD (.inr (by rw [hpg]; simp [groupSymbols]))))

include C in
/-- **The block that makes a signed leaf's value known**, after a run on which the term is a leaf:
the run then has the value as `KD` where the term is no atom. -/
theorem valueBlock_spec {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction D cur)
    {e : Bool × Sig.GTerm} (hleaf : Leaf registry op i u t e.2) :
    ∃ t', Extends registry D cur t (valueBlock registry C.constructors cur e) t' ∧
      Known t' (value registry.theory i e) ∧
      (¬ IsGAtom op i u e.2 → GFact.KD (value registry.theory i e) ∈ t'.persistent) := by
  obtain ⟨b, ℓ⟩ := e
  obtain ⟨hℓn, hℓk, hℓl⟩ := hleaf
  cases b with
  | true =>
      exact ⟨t, Extends.refl hcrit t, hℓk, fun hna => hℓl.resolve_right hna⟩
  | false =>
      simp only [valueBlock, Bool.false_eq_true, ↓reduceIte, value]
      by_cases hat : isAtom op i u ℓ = true
      · rw [ite_eq_left hat]
        obtain ⟨t₁, e₁, hKU⟩ := coerceTo_extends (D := D) C.coerce hcur hℓk hcrit (fun _ h => h)
        have hpos : normalApp op i u i [ℓ] = true := by
          simp [normalApp, positive, gflat_atom (isAtom_iff.mp hat)]
        obtain ⟨t₂, e₂, hKU₂⟩ := C.kuInv_extends hD e₁.criterion hℓn hKU hpos
        exact ⟨t₂, e₁.trans e₂, .inl hKU₂, fun hna => absurd (isAtom_iff.mp hat) hna⟩
      · rw [ite_eq_right hat]
        have hna : ¬ IsGAtom op i u ℓ := fun h => hat (isAtom_iff.mpr h)
        have hKDℓ := hℓl.resolve_right hna
        by_cases hkd : kdConcludedIn cur (registry.theory.normTerm (.func i [ℓ])) = true
        · rw [ite_eq_left hkd]
          have := (kd_mem_iff hcur).mpr hkd
          exact ⟨t, Extends.refl hcrit t, .inr this, fun _ => this⟩
        · rw [ite_eq_right hkd]
          obtain ⟨t₂, e₂, hKD₂⟩ := C.dInv_extends hD hcrit hℓn hKDℓ hna
          exact ⟨t₂, e₂, .inr hKD₂, fun _ => hKD₂⟩

include C in
/-- **The signed product of a list of leaves is made known**, after a run on which every term of
the list is a leaf, by a block that extends the run. -/
theorem sumBlock_spec : ∀ (n : Nat) (L : List (Bool × Sig.GTerm)) {cur : GDetailedTrace Sig}
    {t : GState Sig}, L.length ≤ n → GSteps registry initialState cur t →
    normalDeduction D cur → (∀ e ∈ L, Leaf registry op i u t e.2) →
    ∃ t', Extends registry D cur t (sumBlock registry C.constructors n cur L) t' ∧
      Known t' (gprod registry.theory op i u L)
  | 0, L, cur, t, hlen, hcur, hcrit, _ => by
      obtain rfl : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      simp only [sumBlock]
      split
      · rename_i hkn
        exact ⟨t, Extends.refl hcrit t, (known_iff hcur).mpr hkn⟩
      · obtain ⟨t', ext, hKU⟩ := C.kuOne_extends hD (t := t) hcrit
        exact ⟨t', ext, .inl hKU⟩
  | n + 1, L, cur, t, hlen, hcur, hcrit, hL => by
      have hT := C.carrier
      have hidem := registry.theory.normTerm_idempotent
      have hLn : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 := fun e he => (hL e he).1
      have hw := hT.gprod_normal L
      simp only [sumBlock]
      split
      · rename_i hkn
        exact ⟨t, Extends.refl hcrit t, (known_iff hcur).mpr hkn⟩
      rename_i hkn
      split
      · rename_i hz
        obtain ⟨t', ext, hKU⟩ := C.kuOne_extends hD (t := t) hcrit
        exact ⟨t', ext, .inl (hz ▸ hKU)⟩
      rename_i hz
      generalize hW : gprod registry.theory op i u L = w at *
      -- an atom of the product, and a leaf of its sign there
      obtain ⟨σ, hσ⟩ : ∃ σ, (gatoms op i u w).head? = some σ := by
        cases hh : gatoms op i u w with
        | nil => exact absurd hh (hT.gatoms_ne_nil hw hz)
        | cons c cs => exact ⟨c, rfl⟩
      have hσw : coef op i u σ w ≠ 0 := hT.coef_ne_zero hw (List.mem_of_head? hσ)
      have hcw : ∀ x, coef op i u x w = wcoef op i u x L := fun x => by
        rw [← hW]; exact hT.coef_gprod hLn x
      obtain ⟨e, heL, hpos⟩ : ∃ e, L.find? (fun e => decide (0 < sgn e.1 * coef op i u σ e.2 *
          coef op i u σ w)) = some e ∧ True := by
        cases hf : L.find? (fun e => decide (0 < sgn e.1 * coef op i u σ e.2 *
            coef op i u σ w)) with
        | some e => exact ⟨e, rfl, trivial⟩
        | none =>
            exfalso
            obtain ⟨e', he', hp⟩ := exists_sign (hcw σ).symm hσw
            have := List.find?_eq_none.mp hf e' he'
            simp [hp] at this
      clear hpos
      have heL' : e ∈ L := List.mem_of_find?_eq_some heL
      have hpe : 0 < sgn e.1 * coef op i u σ e.2 * coef op i u σ w := by
        simpa using List.find?_some heL
      simp only [hσ, heL]
      -- the product of the other leaves first
      generalize hL' : L.erase e = L' at *
      have hperm : L.Perm (e :: L') := hL' ▸ List.perm_cons_erase heL'
      have hlen' : L'.length ≤ n := by
        have := hperm.length_eq
        simp at this
        omega
      have hL'sub : ∀ x ∈ L', x ∈ L := fun x hx => hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx)
      obtain ⟨t₂, e₁, hKv⟩ := sumBlock_spec n L' hlen' hcur hcrit fun x hx => hL x (hL'sub x hx)
      have hcur₁ := e₁.steps hcur
      generalize hv : gprod registry.theory op i u L' = v at *
      have hvn : registry.theory.normTerm v = v := hv ▸ hT.gprod_normal L'
      -- then the leaf's value
      have hleaf₁ := (hL e heL').mono e₁.le.2
      obtain ⟨t₃, e₂, hKm, hKDm⟩ := C.valueBlock_spec hD hcur₁ e₁.criterion hleaf₁
      have hcur₂ := e₂.steps hcur₁
      generalize hm : value registry.theory i e = m at *
      have hmn : registry.theory.normTerm m = m := hm ▸ hT.value_normal (hLn e heL')
      have hcm : ∀ x, coef op i u x m = sgn e.1 * coef op i u x e.2 := fun x => by
        rw [← hm]; exact hT.coef_value (hLn e heL') x
      -- the product is `v · m`
      have hcount : ∀ x, coef op i u x w = coef op i u x v + coef op i u x m := by
        intro x
        rw [hcw x, wcoef_perm hperm, wcoef_cons, hcm x, ← hv, hT.coef_gprod
          (fun x hx => hLn x (hL'sub x hx)) x]
        omega
      have hwvm : w = registry.theory.normTerm (.func op [v, m]) :=
        hT.ext hw (hidem _) fun x => by rw [hcount x, hT.coef_mul hvn hmn]
      have hwmv : w = registry.theory.normTerm (.func op [m, v]) :=
        hT.ext hw (hidem _) fun x => by rw [hcount x, hT.coef_mul hmn hvn]; omega
      have hmσ : coef op i u σ m ≠ 0 := by
        rw [hcm]; intro h0; rw [h0] at hpe; simp at hpe
      have hmw : 0 < coef op i u σ m * coef op i u σ w := by rw [hcm]; exact hpe
      split
      · rename_i hkn₂
        refine ⟨t₃, ?_, (known_iff hcur₂).mpr hkn₂⟩
        rw [List.append_nil]
        exact e₁.trans e₂
      rename_i hkn₂
      have hkn₂' : ¬ Known t₃ w := fun h => hkn₂ ((known_iff hcur₂).mp h)
      -- `v` is not the unit: the product would be `m`, known
      have hvu : v ≠ .func u [] := by
        rintro rfl
        apply hkn₂'
        have : w = m := hT.ext hw hmn fun x => by rw [hcount x, coef_one]; omega
        rw [this]; exact hKm
      have hmu : m ≠ .func u [] := by
        rintro rfl; exact hmσ (coef_one _)
      split
      · -- no atom cancels: `ku_op(v, m)`
        rename_i hnorm
        obtain ⟨t₄, e₃, hKUv⟩ := coerceTo_extends (D := D) C.coerce hcur₂
          ((hKv.mono e₂.le.2)) e₂.criterion (fun _ h => h)
        obtain ⟨t₅, e₄, hKUm⟩ := coerceTo_extends (D := D) C.coerce (e₃.steps hcur₂)
          (hKm.mono e₃.le.2) e₃.criterion (fun _ h => h)
        obtain ⟨t₆, e₅, hKU⟩ := C.kuOp_extends hD e₄.criterion hvn hmn (e₄.le.2 hKUv) hKUm hnorm
        exact ⟨t₆, e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅))), .inl (hwvm ▸ hKU)⟩
      · -- an atom cancels: `d_op_0(m, v)`, admitted
        rename_i hnorm
        obtain ⟨x, hx, hxc⟩ : ∃ x ∈ gatoms op i u v, coef op i u x v * coef op i u x m < 0 := by
          by_contra hno
          simp only [not_exists, not_and, not_lt] at hno
          exact hnorm (normalApp_op_iff.mpr ⟨hvu, hmu, hno⟩)
        have hxm : coef op i u x m ≠ 0 := by intro h0; rw [h0] at hxc; simp at hxc
        -- `m` is no atom's value: an atom's value has one atom, which would be `σ`
        have hna : ¬ IsGAtom op i u e.2 := by
          intro hat
          have hc : ∀ y, coef op i u y m = sgn e.1 * (if y = e.2 then 1 else 0) := fun y => by
            rw [hcm, coef_atom hat]
          have hxe : x = e.2 := by
            by_contra hne; apply hxm; rw [hc x, ite_eq_right hne]; simp
          have hσe : σ = e.2 := by
            by_contra hne; apply hmσ; rw [hc σ, ite_eq_right hne]; simp
          have h2 := hc σ
          rw [ite_eq_left hσe] at h2
          rw [hxe, ← hσe] at hxc
          have h1 := hcount σ
          by_cases hb : e.1 = true
          · simp only [sgn, hb, ↓reduceIte, Int.mul_one] at h2
            rw [h2] at hxc hmw h1
            omega
          · simp only [sgn, hb, Bool.false_eq_true, ↓reduceIte] at h2
            rw [h2] at hxc hmw h1
            omega
        have hKDm₃ := hKDm hna
        obtain ⟨t₄, e₃, hKUv⟩ := coerceTo_extends (D := D) C.coerce hcur₂
          ((hKv.mono e₂.le.2)) e₂.criterion (fun _ h => h)
        have hadm : admitsKey op i u m v = true :=
          admitsKey_of (hT.mem_gatoms hxm) (by rw [Int.mul_comm]; exact hxc)
            (hT.mem_gatoms hmσ) hmσ (by rw [← Int.add_comm, ← hcount]; exact hσw)
        obtain ⟨t₅, e₄, hKD⟩ := C.dOp_extends hD e₃.criterion hmn hvn (e₃.le.2 hKDm₃) hKUv hadm
        exact ⟨t₅, e₁.trans (e₂.trans (e₃.trans e₄)), .inr (hwmv ▸ hKD)⟩

include C in
/-- **The closure of the known terms under the symbols of the group, locally**: for any tests
that agree with the group's at its symbols and land off its layer elsewhere. -/
def localClosure : LocalClosure registry (deduction op i u) where
  block := closureBlock registry C.constructors
  spec := by
    intro D hD hl acc t g args hacc hcrit honce hg hlen hargs hnew
    have hT := C.carrier
    have hidem := registry.theory.normTerm_idempotent
    simp only [deduction, groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hg
    rcases hg with (hg | hg) | hg <;> subst g
    · rw [C.arity_op] at hlen
      match args, hlen, hargs, hnew with
      | [a, b], _, hargs, hnew =>
          simp only [closureBlock, ↓reduceIte]
          obtain ⟨ha, hKa⟩ := hargs a (by simp)
          obtain ⟨hb, hKb⟩ := hargs b (by simp)
          obtain ⟨ca, la⟩ := C.leaves_spec hl hacc honce hcrit hKa
          obtain ⟨cb, lb⟩ := C.leaves_spec hl hacc honce hcrit hKb
          generalize hL : leaves registry.theory op i u acc a ++
            leaves registry.theory op i u acc b = L
          have hLleaf : ∀ e ∈ L, Leaf registry op i u t e.2 := by
            intro e he
            rw [← hL] at he
            rcases List.mem_append.mp he with he | he
            · exact la e he
            · exact lb e he
          obtain ⟨t', ext, hK⟩ := C.sumBlock_spec hD L.length L (Nat.le_refl _) hacc hcrit hLleaf
          refine ⟨t', ext, ?_⟩
          have : gprod registry.theory op i u L = registry.theory.normTerm (.func op [a, b]) :=
            hT.ext (hT.gprod_normal L) (hidem _) fun x => by
              rw [hT.coef_gprod (fun e he => (hLleaf e he).1) x, hT.coef_mul ha hb, ← hL,
                wcoef_append, ca, cb]
          rwa [this] at hK
    · rw [C.arity_inv] at hlen
      match args, hlen, hargs, hnew with
      | [a], _, hargs, hnew =>
          simp only [closureBlock, ↓reduceIte]
          obtain ⟨ha, hKa⟩ := hargs a (by simp)
          obtain ⟨ca, la⟩ := C.leaves_spec hl hacc honce hcrit hKa
          generalize hL : negL (leaves registry.theory op i u acc a) = L
          have hLleaf : ∀ e ∈ L, Leaf registry op i u t e.2 := by
            intro e he
            rw [← hL] at he
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            exact la e' he'
          obtain ⟨t', ext, hK⟩ := C.sumBlock_spec hD L.length L (Nat.le_refl _) hacc hcrit hLleaf
          refine ⟨t', ext, ?_⟩
          have : gprod registry.theory op i u L = registry.theory.normTerm (.func i [a]) :=
            hT.ext (hT.gprod_normal L) (hidem _) fun x => by
              rw [hT.coef_gprod (fun e he => (hLleaf e he).1) x, hT.coef_inv ha, ← hL,
                wcoef_negL, ca]
          rwa [this] at hK
    · rw [C.arity_one] at hlen
      obtain rfl := List.length_eq_zero_iff.mp hlen
      simp only [closureBlock, ↓reduceIte]
      obtain ⟨t', ext, hK⟩ := C.kuOne_extends hD (t := t) hcrit
      exact ⟨t', ext, .inl (by rwa [hT.one])⟩

end Local

end Tamalean.Metatheory.Theories.Group
