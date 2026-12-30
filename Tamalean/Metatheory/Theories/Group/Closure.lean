module

public import Tamalean.Metatheory.Theories.Group.View
public import Tamalean.Metatheory.Theories.Xor.DeductionClosure
import Mathlib.Tactic.Linarith
import Tamalean.Metatheory.Proof.Sources.Deduction

/-!
# Normal deduction at a group: the known terms are closed under its symbols

For a registry whose carrier has an abelian group at `op`, `i`, `u`, read through integer
coefficients (`GroupView`), and tests that read it so (`GroupTests`, `Local`), the terms the
attacker knows are closed under the three symbols by steps that meet the tests, next to any other
theories: the group's closure in local form (`Local.localClosure`), with a closure at the tests'
other symbols (`OtherClosure`).  The argument is xor's (`Xor/DeductionClosure.lean`), with integer
coefficients for parities and signs for inverses:

* **the leaves of a known term** (`leaves`), signed: a term the run has as `KD` is its own leaf;
  otherwise the unit has none, a term whose `KU` the run first concludes by `ku_op` has the leaves
  of the step's two premises, one it first concludes by `ku_inv` the leaves of its premise with
  their signs changed, and any other is an atom, its own leaf.  A known term is the signed product
  of its leaves (`leaves_spec`); a leaf is known, and the run has it as `KD` or it is an atom
  (`Leaf`).  A construction at another theory's symbol concludes an atom
  (`TheoryDeduction.LandsOff`), and so does one at another of the tests' symbols.
* **the signed product of a list of leaves is made known** (`sumBlock`, by induction on the list):
  where it is known, nothing; where it is the unit, `ku_one`.  Otherwise take an atom `σ` of it and
  a leaf whose signed coefficient at `σ` has the product's sign; make the leaf's signed value `m`
  known (`valueBlock`: an inverse by `ku_inv` of an atom, or by `d_inv_0` of a term the run has as
  `KD`), and the product `v` of the other leaves.  Then `ku_op(v, m)` where nothing cancels
  (`noCancel`), and `d_op_0(m, v)` otherwise, which is admitted: `m` is then no atom's value
  (`atom_noCancel`), so the run has it as `KD`, something cancels, and `σ` stays.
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

/-- **What the group's closures read of a registry**: the carrier's group through a view `V`, and
the tests `D₀` through it (`GroupTests`), the registry's shape and fresh names' payload, `coerce`,
the deconstruction rules at the first arguments of the product and the inverse, and the three
symbols, constructors with their arities.  Nothing about other symbols. -/
structure Local (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (op i u : Sig.FunSym) (V : GroupView registry.theory op i u) (D₀ : TheoryDeduction Sig) :
    Prop where
  tests : GroupTests V D₀
  split : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys
  payload : registry.freshPayloadCheck = true
  coerce : AttackerRules.coerce Sig ∈ registry.rules
  constructors : Constructors op i u
  arity_op : Sig.funArity op = 2
  arity_inv : Sig.funArity i = 1
  arity_one : Sig.funArity u = 0
  kdOp : AttackerRules.kdTheory Sig op 0 constructors.op ∈ registry.rules
  kdInv : AttackerRules.kdTheory Sig i 0 constructors.inv ∈ registry.rules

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
    {op i u : Sig.FunSym} (K : Constructors op i u) (V : GroupView registry.theory op i u)
    (D₀ : TheoryDeduction Sig)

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
        match (V.supp (gprod registry.theory op i u L)).head? with
        | none => []
        | some σ =>
            match L.find? (fun e => decide (0 < sgn e.1 * V.coef σ e.2 *
                V.coef σ (gprod registry.theory op i u L))) with
            | none => []
            | some e =>
                sumBlock n cur (L.erase e) ++
                  (valueBlock registry K (cur ++ sumBlock n cur (L.erase e)) e ++
                    if knownIn (cur ++ sumBlock n cur (L.erase e) ++
                        valueBlock registry K (cur ++ sumBlock n cur (L.erase e)) e)
                        (gprod registry.theory op i u L) then []
                    else if D₀.normalApp op [gprod registry.theory op i u (L.erase e),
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
        sumBlock registry K V D₀
          (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b).length acc
          (leaves registry.theory op i u acc a ++ leaves registry.theory op i u acc b)
      else []
  | [a] =>
      if g = i then
        sumBlock registry K V D₀ (negL (leaves registry.theory op i u acc a)).length acc
          (negL (leaves registry.theory op i u acc a))
      else []
  | [] => if g = u then [kuOne registry K] else []
  | _ => []

end Blocks

/-! ## The closure -/

/-- What `OtherClosure.spec` states of the block `block`. -/
abbrev OtherClosure.Spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (op i u : Sig.FunSym)
    (block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig) : Prop :=
  ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ → D.LandsOff registry.theory D₀ →
    ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm},
    GSteps registry initialState acc t → normalDeduction D acc →
    D₀.inT g = true → groupSymbols op i u g = false → args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    ∃ t', Extends registry D acc t (block acc g args) t' ∧
      Known t' (registry.theory.normTerm (.func g args))

/-- **The closure at the tests' symbols other than the group's**, as `LocalClosure` asks. -/
structure OtherClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (op i u : Sig.FunSym) : Type where
  /-- A block exists, with `Spec`. -/
  exists_block : ∃ block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig,
    OtherClosure.Spec registry D₀ op i u block

/-- The block, chosen (`exists_block`). -/
noncomputable def OtherClosure.block {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {op i u : Sig.FunSym}
    (c : OtherClosure registry D₀ op i u) :
    GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig :=
  Classical.choose c.exists_block

/-- What `OtherClosure.block` does. -/
theorem OtherClosure.spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {op i u : Sig.FunSym}
    (c : OtherClosure registry D₀ op i u) :
    OtherClosure.Spec registry D₀ op i u c.block :=
  Classical.choose_spec c.exists_block

/-- Tests without other symbols need no closure there. -/
def OtherClosure.none {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {op i u : Sig.FunSym}
    (h : ∀ g, D₀.inT g = true → groupSymbols op i u g = true) :
    OtherClosure registry D₀ op i u where
  exists_block := ⟨fun _ _ _ => [], by
    intro _ _ _ _ _ _ _ _ _ hg hgX
    exact absurd (h _ hg) (by simp [hgX])⟩

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {op i u : Sig.FunSym}
  {V : GroupView registry.theory op i u} {D₀ : TheoryDeduction Sig} (C : Local registry op i u V D₀)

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
    (hl : D.LandsOff registry.theory D₀) {dt : GDetailedTrace Sig}
    {t : GState Sig} (hdt : GSteps registry initialState dt t) (hnd : normalDeduction D dt)
    {st : GStep Sig} (hst : st ∈ dt) {g : Sig.FunSym} (hgd : Sig.isDestructor g = false)
    (hgX : D₀.inT g = false)
    (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    onLayer D₀.inT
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
/-- **A normal construction at a symbol other than the group's concludes an atom**: off the tests'
layer, or at another of their symbols. -/
theorem atom_of_construction {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀) {dt : GDetailedTrace Sig} {t : GState Sig}
    (hdt : GSteps registry initialState dt t) (hnd : normalDeduction D dt) {st : GStep Sig}
    (hst : st ∈ dt) {g : Sig.FunSym} (hgd : Sig.isDestructor g = false)
    (hgX : groupSymbols op i u g = false)
    (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    IsGAtom op i u (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) := by
  cases hgD : D₀.inT g with
  | false =>
      refine isGAtom_of_offLayer ?_
      have h := offLayer_of_landsOff hl hdt hnd hst hgd hgD hr
      generalize registry.theory.normTerm (.func g (constructionArgs st.valuation g)) = w at h ⊢
      cases w with
      | func f _ =>
          simp only [onLayer] at h ⊢
          cases hf : groupSymbols op i u f with
          | false => rfl
          | true => rw [C.tests.inT f hf] at h; cases h
      | _ => rfl
  | true =>
      have hth : st.theory = registry.theory := hdt.step_theory st hst
      have hn := (hnd.1 st hst).1 g (hD.inT g hgD) hr
      rw [hD.normalApp g hgD, hth] at hn
      have h := C.tests.other g _ hgD hgX (by simp [constructionArgs])
        (fun a ha => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
          exact registry.theory.normTerm_idempotent b) hn
      rwa [registry.theory.normFunc_congr g _ (constructionArgs st.valuation g)
        (by simp [registry.theory.normTerm_idempotent])] at h

include C in
/-- **What the leaves of a known term are**: the term is the signed product of its leaves, and
each is a leaf of the run. -/
theorem leavesAux_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀) :
    ∀ (n : Nat) (dt : GDetailedTrace Sig) {t : GState Sig} (w : Sig.GTerm),
    dt.length ≤ n → GSteps registry initialState dt t → normalDeduction D dt →
    Known t w →
    (∀ x, V.coef x w = V.wcoef x (leavesAux registry.theory op i u n dt w)) ∧
    ∀ e ∈ leavesAux registry.theory op i u n dt w, Leaf registry op i u t e.2
  | 0, dt, t, w, hlen, hdt, _, hk => by
      obtain rfl : dt = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      exfalso
      rcases hk with hk | hk <;>
        · obtain ⟨c, hc, -⟩ := concluded_of_mem hdt (GState.mem_def.mpr (.inr hk))
          cases hc
  | n + 1, dt, t, w, hlen, hdt, hnd, hk => by
      have hw : registry.theory.normTerm w = w := Known.normal hdt hk
      have self : (GFact.KD w ∈ t.persistent ∨ IsGAtom op i u w) →
          (∀ x, V.coef x w = V.wcoef x [(true, w)]) ∧
            ∀ e ∈ [(true, w)], Leaf registry op i u t e.2 :=
        fun hlf => ⟨fun x => by simp [GroupView.wcoef, sgn], fun e he => by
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
        exact ⟨fun x => by rw [hz, V.coef_one]; rfl, fun _ h => absurd h List.not_mem_nil⟩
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
          have hnd' : normalDeduction D pre := hnd.sublist hsub
          have lift : ∀ ℓ, Leaf registry op i u s₁ ℓ → Leaf registry op i u t ℓ := by
            intro ℓ ⟨h1, h2, h3⟩
            refine ⟨h1, h2.imp (fun h => persistentPrefix hpre hdt' h rfl)
              (fun h => persistentPrefix hpre hdt' h rfl), h3.imp_left fun h =>
                persistentPrefix hpre hdt' h rfl⟩
          split
          · -- `ku_op` concluded `KU w` first: the leaves of its two premises
            rename_i hr
            have har := C.arity_op
            have hKU₀ := htr.persistent_premise
              (construction_mem_premise hr (k := 0) (by rw [har]; exact Nat.two_pos)) rfl
            have hKU₁ := htr.persistent_premise
              (construction_mem_premise hr (k := 1) (by rw [har]; exact Nat.one_lt_two)) rfl
            rw [hth] at hKU₀ hKU₁
            obtain ⟨c₀, l₀⟩ := leavesAux_spec hD hl n pre _ hlen' hpre hnd' (.inl hKU₀)
            obtain ⟨c₁, l₁⟩ := leavesAux_spec hD hl n pre _ hlen' hpre hnd' (.inl hKU₁)
            have hweq : w = registry.theory.normTerm (.func op
                [registry.theory.normTerm (a.valuation ⟨0⟩),
                  registry.theory.normTerm (a.valuation ⟨1⟩)]) := by
              rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hca
              rw [hca]
              refine registry.theory.normFunc_congr op _ _ ?_
              simp [constructionArgs, har, List.range_succ, registry.theory.normTerm_idempotent]
            refine ⟨fun x => ?_, fun e he => ?_⟩
            · rw [hweq, V.coef_mul (registry.theory.normTerm_idempotent _)
                (registry.theory.normTerm_idempotent _), V.wcoef_append, c₀, c₁]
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
              obtain ⟨c₀, l₀⟩ := leavesAux_spec hD hl n pre _ hlen' hpre hnd' (.inl hKU₀)
              have hweq : w = registry.theory.normTerm (.func i
                  [registry.theory.normTerm (a.valuation ⟨0⟩)]) := by
                rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hca
                rw [hca]
                refine registry.theory.normFunc_congr i _ _ ?_
                simp [constructionArgs, har, registry.theory.normTerm_idempotent]
              refine ⟨fun x => ?_, fun e he => ?_⟩
              · rw [hweq, V.coef_inv (registry.theory.normTerm_idempotent _), V.wcoef_negL, c₀]
              · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
                exact lift _ (l₀ e' he')
            · -- another step concluded `KU w` first: an atom
              rename_i hr₁ hr₂
              refine self (.inr ?_)
              obtain ⟨axioms, ps, thys, hs⟩ := C.split
              rcases KnowledgeInvariant.ku_producer hs htr.rule_mem hca with
                hco | hp | hgf | ⟨g, hgd, hrg⟩
              · exfalso
                rw [coerce_mem_conclusion hco, GFact.KU.injEq] at hca
                subst hca
                exact hKDn (persistentPrefix hpre hdt'
                  (htr.persistent_premise (coerce_mem_premise hco) rfl) rfl)
              · have := AttackerRules.pub_concludes_const (dt := [a]) (p := 0) (by simp) hp hca
                  htr.side
                rcases w with e | n' | c | ⟨f, args⟩
                · exact e.elim
                · simp [GTerm.IsConst] at this
                · exact isGAtom_const c
                · simp [GTerm.IsConst] at this
              · have hFr := AttackerRules.genFresh_consumes_fresh (dt := [a]) (p := 0) (by simp) hgf
                  hca
                have hFrs : GFact.Fr w ∈ s₁ := htr.premise_avail _ (Multiset.mem_of_mem_filter hFr)
                have := reachable_Fr_isFresh registry C.payload (dt := pre) (i := pre.length)
                  (by rwa [List.take_length]) hFrs
                rcases w with e | n' | c | ⟨f, args⟩
                · exact e.elim
                · exact isGAtom_fresh n'
                · simp [GTerm.IsFresh] at this
                · simp [GTerm.IsFresh] at this
              · have ha : a ∈ dt := by
                  rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
                have hweq :
                    w = registry.theory.normTerm (.func g (constructionArgs a.valuation g)) := by
                  rw [construction_mem_conclusion hrg, hth, GFact.KU.injEq] at hca
                  exact hca
                cases hgX : groupSymbols op i u g with
                | false =>
                    rw [hweq]
                    exact C.atom_of_construction hD hl hdt hnd ha hgd hgX hrg
                | true =>
                    exfalso
                    simp only [groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hgX
                    rcases hgX with (rfl | rfl) | rfl
                    · exact hr₁ hrg
                    · exact hr₂ hrg
                    · apply hz
                      rw [hweq]
                      have : constructionArgs a.valuation g = [] := by
                        simp [constructionArgs, C.arity_one]
                      rw [this, V.one]

include C in
theorem leaves_spec {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
    (hl : D.LandsOff registry.theory D₀)
    {dt : GDetailedTrace Sig} {t : GState Sig} {w : Sig.GTerm}
    (hdt : GSteps registry initialState dt t) (hnd : normalDeduction D dt)
    (hk : Known t w) :
    (∀ x, V.coef x w = V.wcoef x (leaves registry.theory op i u dt w)) ∧
    ∀ e ∈ leaves registry.theory op i u dt w, Leaf registry op i u t e.2 :=
  C.leavesAux_spec hD hl dt.length dt w (Nat.le_refl _) hdt hnd hk

/-! ### The steps, and what each extends -/

section Steps

variable {D : TheoryDeduction Sig} (hD : D.AgreesOn D₀)
include hD

include C in
theorem not_notFollows {p : Sig.FunSym × Sig.FunSym}
    (hg : groupSymbols op i u p.1 = true ∨ groupSymbols op i u p.2 = true) : p ∉ D.notFollows :=
  fun hs => by
    have := (hD.notFollows p (hg.imp (C.tests.inT _) (C.tests.inT _))).mp hs
    rw [C.tests.notFollows] at this
    cases this

include C in
/-- **`ku_op(a, b)`**, for a normal application. -/
theorem kuOp_extends {cur : GDetailedTrace Sig} {t : GState Sig} (hcrit : normalDeduction D cur)
    {a b : Sig.GTerm} (ha : registry.theory.normTerm a = a) (hb : registry.theory.normTerm b = b)
    (hKa : GFact.KU a ∈ t.persistent) (hKb : GFact.KU b ∈ t.persistent)
    (hn : D₀.normalApp op [a, b] = true) :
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
      rw [hD.normalApp op (C.tests.inT op (by simp [groupSymbols]))]
      simp only [List.map_cons, List.map_nil, ha, hb]
      exact hn)

include C in
/-- **`ku_inv(a)`**, for a normal application. -/
theorem kuInv_extends {cur : GDetailedTrace Sig} {t : GState Sig} (hcrit : normalDeduction D cur)
    {a : Sig.GTerm} (ha : registry.theory.normTerm a = a) (hKa : GFact.KU a ∈ t.persistent)
    (hn : D₀.normalApp i [a] = true) :
    ∃ t', Extends registry D cur t [kuInv registry C.constructors a] t' ∧
      GFact.KU (registry.theory.normTerm (.func i [a])) ∈ t'.persistent :=
  Extends.construction (D := D) (C.kuApply_mem C.constructors.inv) hcrit (args := [a])
    (by simp [C.arity_inv])
    (by
      intro x hx
      rw [List.mem_singleton.mp hx, ha]; exact hKa)
    (fun _ => by
      rw [hD.normalApp i (C.tests.inT i (by simp [groupSymbols]))]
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
      rw [hD.normalApp u (C.tests.inT u (by simp [groupSymbols]))]
      exact C.tests.normalApp_one)
  rw [V.one] at hKU
  exact ⟨t', ext, hKU⟩

include C in
/-- **`d_op_0(t, k)`**, for a normal `t` the run has as `KD` and a normal key `k` it has as `KU`
that `admitsKey`. -/
theorem dOp_extends {cur : GDetailedTrace Sig} {s : GState Sig} (hcrit : normalDeduction D cur)
    {t k : Sig.GTerm} (ht : registry.theory.normTerm t = t) (hk : registry.theory.normTerm k = k)
    (hKD : GFact.KD t ∈ s.persistent) (hKU : GFact.KU k ∈ s.persistent)
    (hnc : V.noCancel t k = false) (hkp : V.keeps t k = true) :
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
      rw [hD.admits op (C.tests.inT op (by simp [groupSymbols]))]
      simp [C.tests.admits_op, argVal, har, List.range_succ, ht, hk, hnc, hkp])
    (fun _ p hp hpg => absurd hp (C.not_notFollows hD (.inr (by rw [hpg]; simp [groupSymbols]))))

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
      rw [hD.admits i (C.tests.inT i (by simp [groupSymbols]))]
      simp [C.tests.admits_inv, argVal, har, ht, hna'])
    (fun _ p hp hpg => absurd hp (C.not_notFollows hD (.inr (by rw [hpg]; simp [groupSymbols]))))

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
        have hpos : D₀.normalApp i [ℓ] = true := C.tests.normalApp_inv (isAtom_iff.mp hat)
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
    ∃ t', Extends registry D cur t (sumBlock registry C.constructors V D₀ n cur L) t' ∧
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
      have hidem := registry.theory.normTerm_idempotent
      have hLn : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 := fun e he => (hL e he).1
      have hw := V.gprod_normal L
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
      obtain ⟨σ, hσ⟩ : ∃ σ, (V.supp w).head? = some σ := by
        cases hh : V.supp w with
        | nil => exact absurd hh (V.supp_ne_nil hw hz)
        | cons c cs => exact ⟨c, rfl⟩
      have hσw : V.coef σ w ≠ 0 := V.coef_ne_zero hw (List.mem_of_head? hσ)
      have hcw : ∀ x, V.coef x w = V.wcoef x L := fun x => by
        rw [← hW]; exact V.coef_gprod hLn x
      obtain ⟨e, heL, hpos⟩ : ∃ e, L.find? (fun e => decide (0 < sgn e.1 * V.coef σ e.2 *
          V.coef σ w)) = some e ∧ True := by
        cases hf : L.find? (fun e => decide (0 < sgn e.1 * V.coef σ e.2 *
            V.coef σ w)) with
        | some e => exact ⟨e, rfl, trivial⟩
        | none =>
            exfalso
            obtain ⟨e', he', hp⟩ := V.exists_sign (hcw σ).symm hσw
            have := List.find?_eq_none.mp hf e' he'
            simp [hp] at this
      clear hpos
      have heL' : e ∈ L := List.mem_of_find?_eq_some heL
      have hpe : 0 < sgn e.1 * V.coef σ e.2 * V.coef σ w := by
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
      have hvn : registry.theory.normTerm v = v := hv ▸ V.gprod_normal L'
      -- then the leaf's value
      have hleaf₁ := (hL e heL').mono e₁.le.2
      obtain ⟨t₃, e₂, hKm, hKDm⟩ := C.valueBlock_spec hD hcur₁ e₁.criterion hleaf₁
      have hcur₂ := e₂.steps hcur₁
      generalize hm : value registry.theory i e = m at *
      have hmn : registry.theory.normTerm m = m := hm ▸ value_normal (hLn e heL')
      have hcm : ∀ x, V.coef x m = sgn e.1 * V.coef x e.2 := fun x => by
        rw [← hm]; exact V.coef_value (hLn e heL') x
      -- the product is `v · m`
      have hcount : ∀ x, V.coef x w = V.coef x v + V.coef x m := by
        intro x
        rw [hcw x, V.wcoef_perm _ hperm, V.wcoef_cons, hcm x, ← hv, V.coef_gprod
          (fun x hx => hLn x (hL'sub x hx)) x]
        omega
      have hwvm : w = registry.theory.normTerm (.func op [v, m]) :=
        V.ext hw (hidem _) fun x => by rw [hcount x, V.coef_mul hvn hmn]
      have hwmv : w = registry.theory.normTerm (.func op [m, v]) :=
        V.ext hw (hidem _) fun x => by rw [hcount x, V.coef_mul hmn hvn]; omega
      have hmσ : V.coef σ m ≠ 0 := by
        rw [hcm]; intro h0; rw [h0] at hpe; simp at hpe
      have hmw : 0 < V.coef σ m * V.coef σ w := by rw [hcm]; exact hpe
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
        have : w = m := V.ext hw hmn fun x => by rw [hcount x, V.coef_one]; omega
        rw [this]; exact hKm
      have hmu : m ≠ .func u [] := by
        rintro rfl; exact hmσ (V.coef_one _)
      split
      · -- no atom cancels: `ku_op(v, m)`
        rename_i hnorm
        obtain ⟨t₄, e₃, hKUv⟩ := coerceTo_extends (D := D) C.coerce hcur₂
          ((hKv.mono e₂.le.2)) e₂.criterion (fun _ h => h)
        obtain ⟨t₅, e₄, hKUm⟩ := coerceTo_extends (D := D) C.coerce (e₃.steps hcur₂)
          (hKm.mono e₃.le.2) e₃.criterion (fun _ h => h)
        obtain ⟨t₆, e₅, hKU⟩ := C.kuOp_extends hD e₄.criterion hvn hmn (e₄.le.2 hKUv) hKUm hnorm
        exact ⟨t₆, e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅))), .inl (hwvm ▸ hKU)⟩
      · -- something cancels: `d_op_0(m, v)`, admitted
        rename_i hnorm
        have hnc : V.noCancel v m = false := by
          cases h : V.noCancel v m with
          | false => rfl
          | true => exact absurd ((C.tests.normalApp_op hvn hmn).mpr ⟨hvu, hmu, h⟩) hnorm
        -- `m` is no atom's value: an atom of its sign at `σ` cancels nothing
        have hna : ¬ IsGAtom op i u e.2 := fun hat => by
          have h := V.atom_noCancel hat (hLn e heL') hvn hw (fun x => by rw [hcount x, hcm x]) hpe
          rw [Prod.mk.eta, hm, hnc] at h
          cases h
        have hKDm₃ := hKDm hna
        obtain ⟨t₄, e₃, hKUv⟩ := coerceTo_extends (D := D) C.coerce hcur₂
          ((hKv.mono e₂.le.2)) e₂.criterion (fun _ h => h)
        obtain ⟨t₅, e₄, hKD⟩ := C.dOp_extends hD e₃.criterion hmn hvn (e₃.le.2 hKDm₃) hKUv
          (by rw [V.noCancel_comm hmn hvn]; exact hnc)
          (V.keeps_of hmn hvn hmσ (by rw [Int.add_comm, ← hcount]; exact hσw))
        exact ⟨t₅, e₁.trans (e₂.trans (e₃.trans e₄)), .inr (hwmv ▸ hKD)⟩

end Steps

include C in
/-- **The closure at the tests' symbols**, on any run that meets normal deduction under tests that
agree with them and land off their layer: the group's block at its symbols, `rest` at the others. -/
theorem closureAt_spec (rest : OtherClosure registry D₀ op i u) {D : TheoryDeduction Sig}
    (hD : D.AgreesOn D₀) (hl : D.LandsOff registry.theory D₀) {acc : GDetailedTrace Sig}
    {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm}
    (hacc : GSteps registry initialState acc t) (hcrit : normalDeduction D acc)
    (hgT : D₀.inT g = true) (hlen : args.length = Sig.funArity g)
    (hargs : ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) :
    ∃ t', Extends registry D acc t
        (if groupSymbols op i u g then closureBlock registry C.constructors V D₀ acc g args
          else rest.block acc g args) t' ∧
      Known t' (registry.theory.normTerm (.func g args)) := by
    have hidem := registry.theory.normTerm_idempotent
    by_cases hg : groupSymbols op i u g = true
    swap
    · rw [Bool.not_eq_true] at hg
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      exact rest.spec hD hl hacc hcrit hgT hg hlen hargs
    simp only [hg, ↓reduceIte]
    simp only [groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hg
    rcases hg with (hg | hg) | hg <;> subst g
    · rw [C.arity_op] at hlen
      match args, hlen, hargs with
      | [a, b], _, hargs =>
          simp only [closureBlock, ↓reduceIte]
          obtain ⟨ha, hKa⟩ := hargs a (by simp)
          obtain ⟨hb, hKb⟩ := hargs b (by simp)
          obtain ⟨ca, la⟩ := C.leaves_spec hD hl hacc hcrit hKa
          obtain ⟨cb, lb⟩ := C.leaves_spec hD hl hacc hcrit hKb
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
            V.ext (V.gprod_normal L) (hidem _) fun x => by
              rw [V.coef_gprod (fun e he => (hLleaf e he).1) x, V.coef_mul ha hb, ← hL,
                V.wcoef_append, ca, cb]
          rwa [this] at hK
    · rw [C.arity_inv] at hlen
      match args, hlen, hargs with
      | [a], _, hargs =>
          simp only [closureBlock, ↓reduceIte]
          obtain ⟨ha, hKa⟩ := hargs a (by simp)
          obtain ⟨ca, la⟩ := C.leaves_spec hD hl hacc hcrit hKa
          generalize hL : negL (leaves registry.theory op i u acc a) = L
          have hLleaf : ∀ e ∈ L, Leaf registry op i u t e.2 := by
            intro e he
            rw [← hL] at he
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            exact la e' he'
          obtain ⟨t', ext, hK⟩ := C.sumBlock_spec hD L.length L (Nat.le_refl _) hacc hcrit hLleaf
          refine ⟨t', ext, ?_⟩
          have : gprod registry.theory op i u L = registry.theory.normTerm (.func i [a]) :=
            V.ext (V.gprod_normal L) (hidem _) fun x => by
              rw [V.coef_gprod (fun e he => (hLleaf e he).1) x, V.coef_inv ha, ← hL,
                V.wcoef_negL, ca]
          rwa [this] at hK
    · rw [C.arity_one] at hlen
      obtain rfl := List.length_eq_zero_iff.mp hlen
      simp only [closureBlock, ↓reduceIte]
      obtain ⟨t', ext, hK⟩ := C.kuOne_extends hD (t := t) hcrit
      exact ⟨t', ext, .inl (by rwa [V.one])⟩


include C in
/-- **The closure of the known terms under the symbols of the group, locally**: for any tests
that agree with the tests at their symbols and land off their layer elsewhere, with a closure
`rest` at the tests' other symbols. -/
def localClosure (rest : OtherClosure registry D₀ op i u) : LocalClosure registry D₀ where
  exists_block := ⟨fun acc g args =>
      if groupSymbols op i u g then closureBlock registry C.constructors V D₀ acc g args
      else rest.block acc g args, by
    intro D hD hl acc t g args hacc hcrit _ hgT hlen hargs _
    exact C.closureAt_spec rest hD hl hacc hcrit hgT hlen hargs⟩

end Local

end Tamalean.Metatheory.Theories.Group
