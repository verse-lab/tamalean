module

public import Tamalean.Metatheory.Normalized.DestructorFreeSound
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory

/-!
# Why some law about the normalizer is still needed

A counterexample for `Tamalean/Metatheory/Normalized/DestructorFreeSound.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.CollapseCounterexample

open Tamalean.Metatheory Tamalean.Engine

-- ============================================================================
-- §12  Why *some* law about the normalizer is still needed
--
-- `Grounded` + `PreservesDestructorFree` alone do **not** imply the invariant.  The
-- normalizer below preserves destructor-freeness, the registry is variable-originating
-- and every rule is `valid`, yet a two-step run from `initialState` reaches a state
-- holding the stuck term `d(c)`.  It fails `ConstructorStructural` in its `argwise`
-- field only: `h` is a constructor at which normalization is not argument-wise.
--
-- This is the honest reason the migration cannot simply drop the third hypothesis: a
-- theory that *collapses a constructor context* (`x ⊕ x = zero`, `x * inv(x) = one`,
-- `exp(exp(x,y),z) = exp(x,y*z)`) can hide a stuck argument, and then a rule may read a
-- clean premise and re-emit the stuck subterm.
-- ============================================================================

/-- `h` is a unary **constructor**, `d` a unary destructor. -/
inductive Fun where
  | h
  | d
  deriving DecidableEq

@[expose] def tsig : GTermSignature where
  FunSym := Fun
  funArity := fun _ => 1
  funName := fun f => match f with | .h => "h" | .d => "d"
  funSymbols := [.h, .d]

@[expose] def sig : GProtocolSignature where
  toGTermSignature := tsig
  FactSym := Empty
  ActionSym := Empty
  factArity := fun s => nomatch s
  actionArity := fun a => nomatch a
  persistent := fun s => nomatch s
  factName := fun s => nomatch s
  actionName := fun a => nomatch a
  deqFact := fun a _ => nomatch a
  deqAction := fun a _ => nomatch a

/-- `d` is the destructor: the engine reads it from an instance (`Destructors`), which a model
gets from its destructor equations; this test has none, and declares it. -/
instance : Destructors sig.toGTermSignature := ⟨fun f => match f with | .h => false | .d => true⟩

/-! The collapsing normalizer: `h(t) = c` for every `t`, argument-wise elsewhere.
(Read `h` as `fun x => x ⊕ x` and `c` as `zero`.) -/

mutual
def nrm : GTerm tsig → GTerm tsig
  | .fresh n => .fresh n
  | .const s => .const s
  | .func .h _ => .const "c"
  | .func .d args => .func .d (nrmList args)
def nrmList : List (GTerm tsig) → List (GTerm tsig)
  | [] => []
  | t :: ts => nrm t :: nrmList ts
end

theorem nrmList_eq : ∀ ts : List (GTerm tsig), nrmList ts = ts.map nrm
  | [] => rfl
  | t :: ts => by rw [nrmList, nrmList_eq ts, List.map_cons]

theorem nrm_idem : ∀ t : GTerm tsig, nrm (nrm t) = nrm t
  | .fresh _ => rfl
  | .const _ => rfl
  | .func .h _ => rfl
  | .func .d args => by
      rw [nrm, nrm, nrmList_eq, nrmList_eq, List.map_map]
      exact congrArg _ (List.map_congr_left fun a ha => nrm_idem a)

decreasing_by
  have := List.sizeOf_lt_of_mem ha
  have := GTerm.func.sizeOf_spec (TSig := tsig) Fun.d args
  omega

theorem nrm_fresh_occurs : NormFreshOccurs nrm := by
  intro f args n h
  cases f <;> simp [nrm] at h

theorem nrm_congr : ∀ (f : Fun) (as bs : List (GTerm tsig)), as.map nrm = bs.map nrm →
    nrm (.func f as) = nrm (.func f bs) := by
  intro f as bs h
  cases f
  · rfl
  · rw [nrm, nrm, nrmList_eq, nrmList_eq, h]

/-- Normalizing commutes with replacing fresh atoms: the equation `h(x) = c` mentions no fresh
name. -/
theorem nrm_substFresh (σ : Nat → GTerm tsig) (s : GTerm tsig) :
    nrm (s.substFresh σ) = (nrm s).substFresh (nrm ∘ σ) := by
  induction s using GTerm.inductionOn with
  | fresh n => rfl
  | const c => rfl
  | func f args ih =>
      cases f with
      | h => rfl
      | d =>
          show GTerm.func Fun.d (nrmList (GTerm.substFreshList σ args))
            = GTerm.func Fun.d (GTerm.substFreshList (nrm ∘ σ) (nrmList args))
          rw [nrmList_eq, nrmList_eq, GTerm.substFreshList_eq, GTerm.substFreshList_eq,
            List.map_map, List.map_map]
          exact congrArg _ (List.map_congr_left fun a ha => ih a ha)

/-- **The open-comparison law** holds. -/
theorem nrm_freshSubstStable : Normalization.FreshSubstStable nrm := by
  intro σ s t hst
  rw [nrm_substFresh σ s, nrm_substFresh σ t, hst]

/-- **The subterm law** (`SubtermNormal`): a normal form is an atom or a `d` node of normal
forms. -/
theorem nrm_subtermNormal : SubtermNormal nrm := by
  intro t u ht hsub
  induction hsub with
  | refl => exact ht
  | @func f args a ha _ ih =>
      cases f with
      | h => cases (show (GTerm.const "c" : GTerm tsig) = .func Fun.h args from ht)
      | d =>
          have ht' : GTerm.func Fun.d (nrmList args) = .func Fun.d args := ht
          rw [nrmList_eq] at ht'
          injection ht' with _ ht'
          have key : ∀ l : List (GTerm tsig), l.map nrm = l → ∀ x ∈ l, nrm x = x := by
            intro l
            induction l with
            | nil => simp
            | cons y ys ihl =>
                intro hl x hx
                simp only [List.map_cons, List.cons.injEq] at hl
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hl.1
                · exact ihl hl.2 x hx
          exact ih (key args ht' a ha)

/-- The carrier.  It is not argument-wise anywhere; `freshSafe` stays `false`. -/
def theory : GTheory sig := GTheory.ofNormalizerWeak nrm nrm_idem nrm_fresh_occurs nrm_congr
  nrm_freshSubstStable ⟨fun _ => rfl, fun _ => rfl⟩ nrm_subtermNormal

/-- **It does satisfy `PreservesDestructorFree`**: the only thing it rewrites is `h(_)`,
and it rewrites it to a public constant. -/
theorem theory_preserves : theory.PreservesDestructorFree := by
  intro t ht
  match t with
  | .fresh _ => exact ht
  | .const _ => exact ht
  | .func .h _ => rfl
  | .func .d args =>
      have hd : (GTerm.func Fun.d args : sig.GTerm).constructorOnly = false := by
        rfl
      exact absurd ht (by rw [GTerm.DestructorFree, hd]; simp)

/-- …but not `ConstructorStructural`: `h` is not a destructor, yet normalization is not
argument-wise there. -/
theorem theory_not_structural : ¬ theory.ConstructorStructural := by
  intro hstr
  have := hstr.argwise .h rfl [.const "a"]
  simp [theory, GTheory.ofNormalizerWeak, nrm] at this

/-- `[In(h(x))] --> [Out(x)]` — a perfectly valid, variable-originating protocol rule. -/
def badRule : GLawfulProtocolRule sig where
  rule :=
    { name := "bad"
      params := [⟨0⟩]
      premises := [.In (.func .h [.metaVar ⟨0⟩])]
      actions := []
      conclusions := [.Out (.metaVar ⟨0⟩)] }

/-- `[] --> [In(c)]`, in attacker role: the intruder sends the public constant. -/
def feedRule : GLawfulProtocolRule sig where
  rule :=
    { name := "feed"
      params := []
      premises := []
      actions := []
      conclusions := [.In (.const "c")] }
  role := .attacker

def badRegistry : GRuleRegistry sig := { rules := [feedRule, badRule] }

instance : RegistryCarrier badRegistry := ⟨theory⟩

/-- The stuck term `d(c)`: a normal form, and not destructor-free. -/
def stuck : sig.GTerm := .func .d [.const "c"]

example : nrm stuck = stuck := rfl

example : ¬ stuck.DestructorFree := by decide

def feedStep : GStep sig where
  lawfulRule := feedRule
  valuation := fun _ => .const "c"
  theory := theory

/-- The valuation sends `x` to the stuck term; the premise `In(h(x))` still normalizes to
the clean `In(c)`. -/
def badStep : GStep sig where
  lawfulRule := badRule
  valuation := fun _ => stuck
  theory := theory

def fedState : GState sig := ⟨{GFact.In (.const "c")}, ∅⟩

def badState : GState sig := ⟨{GFact.Out stuck}, ∅⟩

example : badRegistry.Grounded := by decide

example : badStep.premise = {GFact.In (.const "c")} := by decide

example : badStep.conclusion = {GFact.Out stuck} := by decide

/-- **`Grounded` and `PreservesDestructorFree` are not enough.** -/
theorem structural_necessary :
    badRegistry.Grounded ∧ badRegistry.theory.PreservesDestructorFree ∧
      GSteps badRegistry initialState [feedStep, badStep] badState ∧
      ¬ (∀ F ∈ badState, ∀ t ∈ F.terms, t.DestructorFree) := by
  refine ⟨by decide, theory_preserves, ?_, ?_⟩
  · have h1 : GTransition badRegistry initialState feedStep fedState :=
      GTransition.mk' feedStep initialState (by simp [badRegistry, feedStep]) rfl
        (by intro c hc; simp [feedStep, feedRule] at hc)
        (by decide) (by decide) (by decide)
    have h2 : GTransition badRegistry fedState badStep badState :=
      GTransition.mk' badStep initialState (by simp [badRegistry, badStep]) rfl
        (by intro c hc; simp [badStep, badRule] at hc)
        (by decide) (by decide) (by decide)
    simpa using GSteps.ext (GSteps.ext (GSteps.refl initialState) h1) h2
  · intro h
    exact absurd (h (GFact.Out stuck) (GState.mem_def.mpr (Or.inl (by decide))) stuck
        (by simp [GFact.terms]))
      (by decide)

end Tamalean.Test.Semantics.CollapseCounterexample
