module

public import Tamalean.Metatheory.Theories.Group.Order
public import Tamalean.Metatheory.Proof.Checker.RedundancyStack

/-!
# A group's closure on any run

What a group supplies to a slice above it (`RunClosure`): the group's closure and its `KU`
version, on any run, not only on one that derives nothing twice.  The leaves of a known term do
not need that (`leaves_spec`), so the blocks are the closure's and the order closure's:

* the closure's block at the group's symbols (`closureBlock`), then `coerce` of the result;
* `KU` of a product by the signed product of the leaves (`productKU`), of an inverse by the inverse
  block (`invBlock`), and of the unit by `ku_one`.

At the tests' other symbols the closure and its `KU` version are given (`OtherClosure`,
`OtherKUClosure`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn ku_mem_iff)
open Tamalean.Metatheory.DeductionOrder (Kept Grows GrowsBy)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- What `OtherKUClosure.spec` states of the block `block`. -/
abbrev OtherKUClosure.Spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (op i u : Sig.FunSym) (heads : List (TransparentHead registry))
    (block : Bool → GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig) : Prop :=
  ∀ {D : TheoryDeduction Sig}, D.AgreesOn D₀ → D.LandsOff registry.theory D₀ →
    (∀ g ∈ D.single, D.inT g = true ∧ 0 < Sig.funArity g) →
    (∀ g, D.inT g = true → registry.theory.argwise g = false) →
    ∀ {fresh : Bool} {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym}
      {args : List Sig.GTerm}, (fresh = true → DeductionOrder.FreshFacts registry D) →
    GSteps registry initialState acc t → Kept registry D heads fresh acc → D₀.inT g = true →
    groupSymbols op i u g = false → args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    ∃ t', GrowsBy registry D heads false fresh acc t (block fresh acc g args) t' ∧
      GFact.KU (registry.theory.normTerm (.func g args)) ∈ t'.persistent

/-- **`KU` at the tests' symbols other than the group's**, as `RunClosure.kuSpec` asks. -/
structure OtherKUClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D₀ : TheoryDeduction Sig) (op i u : Sig.FunSym) (heads : List (TransparentHead registry)) :
    Type where
  /-- A block exists, with `Spec`. -/
  exists_block :
    ∃ block : Bool → GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig,
    OtherKUClosure.Spec registry D₀ op i u heads block

/-- The block, chosen (`exists_block`). -/
noncomputable def OtherKUClosure.block {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {op i u : Sig.FunSym} {heads : List (TransparentHead registry)}
    (c : OtherKUClosure registry D₀ op i u heads) :
    Bool → GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig :=
  Classical.choose c.exists_block

/-- What `OtherKUClosure.block` does. -/
theorem OtherKUClosure.spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {op i u : Sig.FunSym} {heads : List (TransparentHead registry)}
    (c : OtherKUClosure registry D₀ op i u heads) :
    OtherKUClosure.Spec registry D₀ op i u heads c.block :=
  Classical.choose_spec c.exists_block

/-- Tests without other symbols need no `KU` closure there. -/
def OtherKUClosure.none {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D₀ : TheoryDeduction Sig} {op i u : Sig.FunSym} {heads : List (TransparentHead registry)}
    (h : ∀ g, D₀.inT g = true → groupSymbols op i u g = true) :
    OtherKUClosure registry D₀ op i u heads where
  exists_block := ⟨fun _ _ _ _ => [], by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hg hgX
    exact absurd (h _ hg) (by simp [hgX])⟩

section Blocks

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) {op i u : Sig.FunSym} (K : Constructors op i u)
    (V : GroupView registry.theory op i u) (D₀ : TheoryDeduction Sig)
    (rest : OtherClosure registry D₀ op i u) (restKU : OtherKUClosure registry D₀ op i u heads)

/-- The closure's block, then `coerce` of the result. -/
noncomputable def runBlock (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) :
    GDetailedTrace Sig :=
  (if groupSymbols op i u g then closureBlock registry K V D₀ acc g args
    else rest.block acc g args) ++
  coerceTo registry
    (acc ++ if groupSymbols op i u g then closureBlock registry K V D₀ acc g args
      else rest.block acc g args)
    (registry.theory.normTerm (.func g args))

/-- `KU` of a product, an inverse or the unit; the given block at the tests' other symbols. -/
noncomputable def runKUBlock (fresh : Bool) (acc : GDetailedTrace Sig) (g : Sig.FunSym)
    (args : List Sig.GTerm) : GDetailedTrace Sig :=
  if groupSymbols op i u g then
    match args with
    | [a, b] => productKU registry heads K V D₀ fresh acc a b
    | [a] => invBlock registry heads K fresh acc a
    | _ => if kuConcludedIn acc (.func u []) then [] else [kuOne registry K]
  else restKU.block fresh acc g args

end Blocks

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {op i u : Sig.FunSym}
  {V : GroupView registry.theory op i u} {D₀ : TheoryDeduction Sig} (C : Local registry op i u V D₀)
  (heads : List (TransparentHead registry))

include C in
/-- **The group's closure on any run.** -/
def runClosure (rest : OtherClosure registry D₀ op i u)
    (restKU : OtherKUClosure registry D₀ op i u heads) : RunClosure registry D₀ heads where
  exists_block := ⟨runBlock registry C.constructors V D₀ rest, by
    intro D hD hl acc t g args hacc hnd hgT hlen hargs
    obtain ⟨t₁, e₁, hK⟩ := C.closureAt_spec rest hD hl hacc hnd hgT hlen hargs
    obtain ⟨t₂, e₂, hKU⟩ := coerceTo_extends (D := D) C.coerce (e₁.steps hacc) hK e₁.criterion
      (fun _ h => h)
    exact ⟨t₂, e₁.trans e₂, hKU⟩⟩
  exists_kuBlock := ⟨runKUBlock registry heads C.constructors V D₀ restKU, by
    intro D hD hl hsg hna fresh acc t g args hF hacc hk hgT hlen hargs
    unfold runKUBlock
    by_cases hg : groupSymbols op i u g = true
    swap
    · rw [Bool.not_eq_true] at hg
      rw [ite_eq_right (by simp [hg])]
      exact restKU.spec hD hl hsg hna hF hacc hk hgT hg hlen hargs
    rw [ite_eq_left hg]
    simp only [groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hg
    rcases hg with (hg | hg) | hg <;> subst g
    · rw [C.arity_op] at hlen
      match args, hlen, hargs with
      | [a, b], _, hargs =>
          obtain ⟨ha, hKa⟩ := hargs a (by simp)
          obtain ⟨hb, hKb⟩ := hargs b (by simp)
          exact C.productKU_spec heads hD hl hsg hna hF hacc hk ha hb hKa hKb
    · rw [C.arity_inv] at hlen
      match args, hlen, hargs with
      | [a], _, hargs =>
          obtain ⟨t', g, hKU⟩ := C.invAux_spec heads hD hl hsg hna hF acc.length acc acc a
            (Nat.le_refl _) (List.prefix_refl _) hacc hacc hk (hargs a (by simp)).2
          exact ⟨t', g.toBy false, hKU⟩
    · rw [C.arity_one] at hlen
      obtain rfl := List.length_eq_zero_iff.mp hlen
      rw [V.one]
      by_cases hku : kuConcludedIn acc (.func u []) = true
      · rw [ite_eq_left hku]
        exact ⟨t, (Grows.refl hk t).toBy false, (ku_mem_iff hacc).mpr hku⟩
      · rw [ite_eq_right hku]
        obtain ⟨t', ext, hKU⟩ := C.kuOne_extends hD (t := t) hk.deduction
        exact ⟨t', (Grows.of_extends hk ext fun st hst => by
          rw [List.mem_singleton.mp hst]
          exact DeductionOrder.construction_plain (g := u) rfl).toBy false, hKU⟩⟩

end Local

end Tamalean.Metatheory.Theories.Group
