module

public import Tamalean.Metatheory.Theories.NonCancelling

/-!
# A theory without criteria of its own: the exempt slice

A theory that supplies only its layer-atom law still takes part in a model's criteria over
several theories, at no cost to the others (`Slice.union`): its slice (`slice`) restricts the
steps at its symbols only as normal construction does.

* **The tests** (`tests`): a construction is normal when its normal form is on the theory's layer
  (`normalApp`, what normal construction asks); every deconstruction is admitted but at the
  second argument of a commutative symbol, which the commutative criterion rules out anyway
  (`admits`); every symbol follows every other.
* **The closure** (`localClosure`): with the arguments known as `KU`, the construction where the
  normal form is on the layer; otherwise the normal form is a layer atom of an argument, and normal
  construction's route (`normalBlock`) reaches it by deconstructions at the theory's symbols, each
  at the first argument of a commutative symbol (`CommutativeDeconstruction.commuteStep`).  The
  route reads that the earlier constructions at the other symbols conclude terms off the layer,
  which the other theories' tests give (`TheoryDeduction.LandsOff`).
* **No order closure**: a theory that cancels has none in general, so a model with an exempt
  theory gets the criteria up to deconstruction at a commutative symbol
  (`Slice.deductionCriteria`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Exempt
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests -/

/-- **An exempt theory's tests**, with the carrier `T`: an application is normal when its normal
form is on the layer, and every deconstruction is admitted but at the second argument of a
commutative symbol. -/
def tests (T : GTheory Sig) (inE : Sig.FunSym → Bool) : TheoryDeduction Sig where
  inT := inE
  normalApp := nonCancellingNormalApp T inE
  admits := exemptAdmits T
  notFollows := []

/-! ## The closure -/

section Closure

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **The criterion with a block after a run**, for a block whose steps are good and follow every
step. -/
theorem normalDeduction_append_of {D : TheoryDeduction Sig} {acc blk : GDetailedTrace Sig}
    (h : normalDeduction D acc)
    (hb : ∀ x ∈ blk, (NormalApplication D x ∧ AdmittedDeconstruction D x) ∧
      ∀ p ∈ D.notFollows, x.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig p.2 0) :
    normalDeduction D (acc ++ blk) := by
  induction blk using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l x ih =>
      rw [← List.append_assoc]
      exact normalDeduction_snoc (ih fun y hy => hb y (by simp [hy])) (hb x (by simp)).1
        (fun _ _ => followsDeconstruction_of_not (hb x (by simp)).2)

/-- The steps of a route are deconstructions at symbols of the layer. -/
theorem kdRouteRev_steps_of {inT : Sig.FunSym → Bool} (w : Sig.GTerm) :
    ∀ (rpre : List (GStep Sig)) (u : Sig.GTerm) (D : GDetailedTrace Sig),
      kdRouteRev registry inT w rpre u = some D → ∀ st ∈ D,
        ∃ g i hg σ, inT g = true ∧ i < Sig.funArity g ∧ st = kdTheoryStep registry g i hg σ
  | [], _, _, h => by simp [kdRouteRev] at h
  | st :: rest, u, D, h => by
      intro st' hst'
      by_cases hc : GFact.KU u ∈ st.conclusion
      · by_cases hco : st.lawfulRule = AttackerRules.coerce Sig
        · simp [kdRouteRev, hc, hco] at h
          subst h; cases hst'
        · cases hgc : theoryConstruction? inT st with
          | none => simp [kdRouteRev, hc, hco, hgc] at h
          | some g =>
              by_cases hg : Sig.isDestructor g = false
              · cases hi : firstArg registry inT w st.valuation g with
                | none => simp [kdRouteRev, hc, hco, hgc, hg, hi] at h
                | some i =>
                    simp only [kdRouteRev, hc, hco, hgc, hg, hi, ↓reduceIte, ↓reduceDIte,
                      Option.map_eq_some_iff] at h
                    obtain ⟨D', hD', rfl⟩ := h
                    rcases List.mem_append.mp hst' with h' | h'
                    · exact kdRouteRev_steps_of w rest _ D' hD' st' h'
                    · simp only [List.mem_singleton] at h'
                      exact ⟨g, i, hg, st.valuation, (theoryConstruction?_eq_some.mp hgc).1,
                        (firstArg_spec hi).1, h'⟩
              · simp [kdRouteRev, hc, hco, hgc, hg] at h
      · simp only [kdRouteRev, hc, ↓reduceIte] at h
        exact kdRouteRev_steps_of w rest u D h st' hst'

/-- **The block**: `coerce` the arguments where needed; then the construction where the normal
form is on the layer, and otherwise normal construction's route to it, each deconstruction at the
first argument of a commutative symbol. -/
def block (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inE : Sig.FunSym → Bool)
    (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) : GDetailedTrace Sig :=
  if hg : Sig.isDestructor g = false then
    args.flatMap (coerceTo registry acc) ++
      if onLayer inE (registry.theory.normTerm (.func g args)) then [kuStep registry g hg args]
      else (normalBlock registry inE (acc ++ args.flatMap (coerceTo registry acc))
        (kuStep registry g hg args)).map
          (CommutativeDeconstruction.commuteStep registry.theory.commutative)
  else []

/-- The steps of `coerceTo` are `coerce`s. -/
theorem coerce_of_mem_coerceTo {acc : GDetailedTrace Sig} {args : List Sig.GTerm}
    {x : GStep Sig} (hx : x ∈ args.flatMap (coerceTo registry acc)) :
    x.lawfulRule = AttackerRules.coerce Sig := by
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hx
  unfold coerceTo at hv
  split at hv
  · cases hv
  · rw [List.mem_singleton.mp hv]
    rfl

/-- A deconstruction at a symbol of the layer, through `commuteStep`, is admitted by an exempt
theory's tests, and it follows every step. -/
theorem commuteStep_good (hc : CommutativeDeconstruction.Requirements registry)
    {inE : Sig.FunSym → Bool} {D : TheoryDeduction Sig}
    (hD : D.AgreesOn (tests registry.theory inE)) {h : Sig.FunSym} {j : Nat}
    {hh : Sig.isDestructor h = false} {σ : Sig.TermValuation} (hinE : inE h = true)
    (hj : j < Sig.funArity h) :
    (NormalApplication D
        (CommutativeDeconstruction.commuteStep registry.theory.commutative
          (kdTheoryStep registry h j hh σ)) ∧
      AdmittedDeconstruction D
        (CommutativeDeconstruction.commuteStep registry.theory.commutative
          (kdTheoryStep registry h j hh σ))) ∧
      ∀ p ∈ D.notFollows, (CommutativeDeconstruction.commuteStep registry.theory.commutative
        (kdTheoryStep registry h j hh σ)).lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig p.2 0 := by
  have hnot : ∀ p ∈ D.notFollows, inE p.2 = true → False := fun p hp hpE => by
    have := (hD.notFollows p (.inr hpE)).mp hp
    cases this
  rcases CommutativeDeconstruction.commuteStep_cases registry.theory.commutative
      (kdTheoryStep registry h j hh σ) with ⟨f, hf, hd, hrule, heq⟩ | ⟨heq, hne⟩
  · have hrule' : AttackerRules.kdTheoryRule Sig h j = AttackerRules.kdTheoryRule Sig f 1 := hrule
    obtain ⟨rfl, -⟩ := kdTheoryRule_inj hj hrule'
    rw [heq]
    have hr : (AttackerRules.kdTheory Sig h 0 hd).rule = AttackerRules.kdTheoryRule Sig h 0 := rfl
    have ha := hc.arity hf
    refine ⟨⟨fun g _ hr' => absurd (hr.symm.trans hr') kdTheoryRule_ne_kuApplyRule,
      fun g i hg hi hr' => ?_⟩, fun p hp hr' => ?_⟩
    · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi (hr'.symm.trans hr)
      rw [hD.admits g hinE]
      simp [tests, exemptAdmits]
    · obtain ⟨rfl, -⟩ := kdTheoryRule_inj (by omega : 0 < Sig.funArity h) (hr.symm.trans hr')
      exact hnot p hp hinE
  · rw [heq]
    have hr : (kdTheoryStep registry h j hh σ).lawfulRule.rule = AttackerRules.kdTheoryRule Sig h j
        :=
      rfl
    refine ⟨⟨fun g _ hr' => absurd (hr.symm.trans hr') kdTheoryRule_ne_kuApplyRule,
      fun g i hg hi hr' => ?_⟩, fun p hp hr' => ?_⟩
    · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi (hr'.symm.trans hr)
      rw [hD.admits g hinE]
      simp only [tests, exemptAdmits, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
      by_cases hm : g ∈ registry.theory.commutative
      · exact .inr fun h1 => hne g hm hh (h1 ▸ hr)
      · exact .inl hm
    · obtain ⟨rfl, -⟩ := kdTheoryRule_inj hj (hr.symm.trans hr')
      exact hnot p hp hinE

variable {inE : Sig.FunSym → Bool} (hok : NormalConstruction.okB registry inE = true)
  (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
  (hc : CommutativeDeconstruction.Requirements registry)
  (hlayer : registry.theory.LayerAtomsLaw inE)

/-- **The closure of an exempt theory, locally**: the block extends the run to one that knows the
normal form.  The route reads, of the steps before, that a construction at another symbol
concludes a term off the layer: a normal application of the other theories, which land off it,
or one of no theory. -/
def localClosure : LocalClosure registry (tests registry.theory inE) where
  exists_block {D} hD hl := ⟨block registry inE, by
    intro acc t g args hacc hnd _ hg hlen hargs hnot
    have hco := (NormalConstruction.okB_parts hok).1
    have hgd := NormalConstruction.okB_not_destructor hok hg
    obtain ⟨_, _, _, hs⟩ := hsplit
    obtain ⟨t₁, h₁, hKU⟩ := Theories.NonCancelling.coerceAll_extends (D := D)
      hco hacc args (fun v hv => (hargs v hv).2) hnd (fun _ h => h)
    have hmap : args.map registry.theory.normTerm = args :=
      (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
    have hKUn : ∀ a ∈ args, GFact.KU (registry.theory.normTerm a) ∈ t₁.persistent :=
      fun a ha => by rw [(hargs a ha).1]; exact hKU a ha
    unfold block
    rw [dite_eq_left hgd]
    cases hon : onLayer inE (registry.theory.normTerm (.func g args)) with
    | true =>
        obtain ⟨t₂, h₂, hres⟩ := Extends.construction (D := D)
          (kuApply_mem_of_split hs hgd) h₁.criterion hlen (t := t₁) hKUn
          (fun _ => by
            rw [hD.normalApp g hg]
            change onLayer _ _ = true
            rw [hmap]
            exact hon)
        exact ⟨t₂, by rw [ite_eq_left rfl]; exact h₁.trans h₂, .inl hres⟩
    | false =>
        rw [ite_eq_right Bool.false_ne_true]
        set pre := acc ++ args.flatMap (coerceTo registry acc) with hpre_def
        set st := kuStep registry g hgd args with hst_def
        set w := registry.theory.normTerm (.func g args) with hw
        have hpre : GSteps registry initialState pre t₁ := hacc.append h₁.run
        obtain ⟨s', hst, hle₁, hKUw⟩ := kuStep_fires (kuApply_mem_of_split hs hgd) hlen hKUn
        have hcargs : constructionArgs st.valuation g = args := constructionArgs_argVal hlen
        have hroots : ∀ x ∈ pre, ∀ g', Sig.isDestructor g' = false → inE g' = false →
            x.lawfulRule.rule = AttackerRules.kuApplyRule Sig g' →
            onLayer inE (registry.theory.normTerm
              (.func g' (constructionArgs x.valuation g'))) = false := by
          intro x hx g' hgd' hgE hr
          rcases List.mem_append.mp hx with hx | hx
          · have hth : x.theory = registry.theory := hacc.step_theory x hx
            have hlen' : ((constructionArgs x.valuation g').map registry.theory.normTerm).length =
                Sig.funArity g' := by simp [constructionArgs]
            have h := hl g' hgd' hgE _ hlen'
              (fun a ha => by
                obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
                exact registry.theory.normTerm_idempotent b)
              (fun hDg => by
                have := (hnd.1 x hx).1 g' hDg hr
                rwa [hth] at this)
            rwa [registry.theory.normFunc_congr g' _ (constructionArgs x.valuation g')
              (by simp [registry.theory.normTerm_idempotent])] at h
          · rw [coerce_of_mem_coerceTo hx] at hr
            exact absurd hr coerce_not_construction
        obtain ⟨t', hrun, hle'⟩ := normalBlock_spec_of hs (NormalConstruction.okB_parts hok).2.1
          hco (fun hgE hgd' _ hi => NormalConstruction.okB_kdTheory_mem hok hgE hgd' hi) hlayer
          hpre hroots hst (GState.Le.refl t₁)
        have hgc : theoryConstruction? inE st = some g :=
          theoryConstruction?_eq_some.mpr ⟨hg, rfl⟩
        have hl' : onLayer inE (registry.theory.normTerm
            (.func g (constructionArgs st.valuation g))) = false := by rw [hcargs]; exact hon
        obtain ⟨i, hi⟩ : ∃ i, firstArg registry inE
            (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))
            st.valuation g = some i := by
          refine Option.isSome_iff_exists.mp (firstArg_isSome ?_)
          have hw' : w ∈ layerAtoms inE w := by
            rw [layerAtoms_of_onLayer hon]; exact List.mem_singleton_self _
          obtain ⟨v, hv, hwv⟩ := hlayer g hg args w hw'
          exact ⟨v, by rw [hcargs]; exact hv, by rw [hcargs]; exact hwv⟩
        have hsteps : ∀ x ∈ normalBlock registry inE pre st,
            (∃ h j hh σ, inE h = true ∧ j < Sig.funArity h ∧ x = kdTheoryStep registry h j hh σ) ∨
              x.lawfulRule = AttackerRules.coerce Sig := by
          intro x hx
          cases hD : kdRoute registry inE
              (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) pre
              (registry.theory.normTerm (st.valuation ⟨i⟩)) with
          | none =>
              have hb : normalBlock registry inE pre st = [] := by
                simp [normalBlock, hgc, hl', hgd, hi, hD]
              rw [hb] at hx
              cases hx
          | some R =>
              have hb : normalBlock registry inE pre st = R ++ [kdTheoryStep registry g i hgd
                  st.valuation, coerceStep registry
                    (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))] := by
                simp [normalBlock, hgc, hl', hgd, hi, hD]
              rw [hb] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact .inl (kdRouteRev_steps_of _ _ _ R hD x hx)
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact .inl ⟨g, i, hgd, st.valuation, hg, (firstArg_spec hi).1, rfl⟩
                · rw [List.mem_singleton.mp hx]
                  exact .inr rfl
        have hgood : ∀ x ∈ (normalBlock registry inE pre st).map
            (CommutativeDeconstruction.commuteStep registry.theory.commutative),
            (NormalApplication D x ∧ AdmittedDeconstruction D x) ∧
              ∀ p ∈ D.notFollows, x.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig p.2 0 := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          rcases hsteps y hy with ⟨h, j, hh, σ, hinE, hj, rfl⟩ | hco'
          · exact commuteStep_good hc hD hinE hj
          · rcases CommutativeDeconstruction.commuteStep_cases registry.theory.commutative y with
              ⟨f, -, -, hrule, -⟩ | ⟨heq, -⟩
            · rw [hco'] at hrule
              exact absurd hrule coerce_ne_kdTheoryRule
            · rw [heq]
              exact ⟨(outsideTheory_of_coerce hco').normal, fun g _ hr => by
                rw [hco'] at hr; exact coerce_ne_kdTheoryRule hr⟩
        have hext : Extends registry D pre t₁ ((normalBlock registry inE pre st).map
            (CommutativeDeconstruction.commuteStep registry.theory.commutative)) t' :=
          ⟨CommutativeDeconstruction.steps_map hc hrun, hle₁.trans hle',
            normalDeduction_append_of h₁.criterion hgood, fun x hx a ha => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              have hth : y.theory = registry.theory := by
                rcases hsteps y hy with ⟨h, j, hh, σ, -, -, rfl⟩ | hco'
                · rfl
                · exact hrun.step_theory y hy
              rw [(CommutativeDeconstruction.commuteStep_facts hc hth).2.2] at ha
              rcases hsteps y hy with ⟨h, j, hh, σ, -, -, rfl⟩ | hco'
              · rw [kdTheoryStep_label] at ha
                cases ha
              · exact coerce_label_isKU hco' a ha⟩
        exact ⟨t', h₁.trans hext, .inl (hle'.2 hKUw)⟩⟩

/-- **The exempt slice** of a theory with the symbols `inE`, which supplies only its layer-atom law
(`hlayer`), with normal construction's check of its symbols (`hok`), the registry's shape and the
commutative criterion's requirements: no order closure. -/
def slice (heads : List (TransparentHead registry)) : Slice registry heads where
  tests := tests registry.theory inE
  onLayer _ _ _ _ _ h := h
  notFollows p hp := absurd hp List.not_mem_nil
  commutative g hg _ _ _ := by simp [tests, exemptAdmits, hg]
  canonical g _ hg h := by
    change onLayer _ _ = true
    rw [h]
    exact hg
  closure := localClosure hok hsplit hc hlayer
  patterns := NormalDeduction.PatternTests.none registry _
  order := none

end Closure

end Tamalean.Metatheory.Theories.Exempt
