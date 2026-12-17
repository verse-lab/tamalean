module

public import Tamalean.Engine.Theory.DestructorConservative
public import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.Theory.ACComposable

/-!
# L1: the destructor layer is conservative on destructor-free terms

A model's own `functions:`/`equations:` block contributes destructor rules `d(c(x⃗),…) = xᵢ`.
`RTheory.withDestructors` folds them into a certified rewrite theory, and the resulting
normalizer is what the checker uses for *every* term it sees.  Almost every term the
checker sees, though, is **destructor-free**: protocol states, premises, conclusions and
trace terms are constructor-built.  This section says that on such terms the destructor
layer changes nothing.

* `destrTop_conservative` — on a destructor-free term the combined normalizer agrees with
  the base theory's own normalizer, so adding destructors is conservative;
* `destrTop_free_id` — with the *free* base (`RTheory.ofAC (AC.ACSpec.empty _)`, i.e. a
  model with no equational builtin) the combined normalizer is the **identity** on
  destructor-free terms.

The second is what replaces an identity-normalizing carrier flag for a builtin-free model:
the carrier's `normTerm`/`normFact`/`normAction` are pointwise the identity exactly where
the free-algebra arguments used to be needed.

The definitions it is about are in `DestructorConservative.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]

/-! ## Destructor-free terms -/

theorem destrFreeList_iff {D : DestructorRules TSig} :
    ∀ {ts : List (GTerm TSig)}, destrFreeList D ts = true ↔ ∀ t ∈ ts, destrFree D t = true
  | [] => by simp [destrFreeList]
  | _ :: _ => by
      simp only [destrFreeList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => destrFreeList_iff

@[simp] theorem destrFree_fresh (D : DestructorRules TSig) (n : Nat) :
    destrFree D (.fresh n) = true := rfl

@[simp] theorem destrFree_const (D : DestructorRules TSig) (s : String) :
    destrFree D (.const s) = true := rfl

/-- The characterisation used everywhere: a destructor-free application has no rule at its
head, and destructor-free arguments. -/
theorem destrFree_func {D : DestructorRules TSig} {f : TSig.FunSym}
    {args : List (GTerm TSig)} :
    destrFree D (.func f args) = true ↔
      D.ruleFor f = none ∧ ∀ a ∈ args, destrFree D a = true := by
  simp only [destrFree, Bool.and_eq_true, Option.isNone_iff_eq_none, destrFreeList_iff]

/-- Destructor-freeness is inherited by subterms. -/
theorem destrFree_of_subterm {D : DestructorRules TSig} :
    ∀ {u t : GTerm TSig}, u.IsSubterm t → destrFree D t = true → destrFree D u = true := by
  intro u t hsub ht
  induction hsub with
  | refl => exact ht
  | func ha _ ih => exact ih ((destrFree_func.mp ht).2 _ ha)

/-! ## Conservativity -/

/-- **The destructor layer is conservative.**  On a term with no destructor symbol in it,
the combined normalizer is the base theory's normalizer. -/
theorem destrTop_conservative (R : RTheory TSig) (D : DestructorRules TSig) :
    ∀ (t : GTerm TSig), destrFree D t = true → norm (destrTop R D) t = norm R.top t
  | .fresh _, _ => rfl
  | .const _, _ => rfl
  | .func f args, h => by
      obtain ⟨hf, hargs⟩ := destrFree_func.mp h
      have hmap : args.map (norm (destrTop R D)) = args.map (norm R.top) :=
        List.map_congr_left fun a ha => destrTop_conservative R D a (hargs a ha)
      rw [norm_func, norm_func, hmap, destrTop_of_none R D hf]

/-! ## The free base: the combined normalizer is the identity -/

/-- The free base theory: no AC declarations, no rules. -/
abbrev freeBase (TSig : GTermSignature) [Destructors TSig] : RTheory TSig :=
  RTheory.ofAC (AC.ACSpec.empty TSig)

/-- **The corollary the migration consumes.**  With no equational builtin, the destructor
layer normalizes every destructor-free term to itself. -/
theorem destrTop_free_id (D : DestructorRules TSig) (t : GTerm TSig)
    (ht : destrFree D t = true) :
    norm (destrTop (freeBase TSig) D) t = t := by
  rw [destrTop_conservative _ D t ht]
  show norm (AC.acTop (AC.ACSpec.empty TSig)) t = t
  rw [AC.acTop_empty]
  exact norm_freeNorm t

/-- The free base is composable, so `freeBase TSig |>.withDestructors D` exists as soon as
the rules are disjoint from it. -/
theorem freeBase_composable : (freeBase TSig).Composable :=
  AC.ofAC_composable (AC.ACSpec.empty TSig)

/-- Over the free base every head is opaque, so `DisjointFrom` is only a condition on the
rules' argument patterns and right-hand sides — a `decide` for a concrete model. -/
@[simp] theorem freeBase_isOpaque (f : TSig.FunSym) : (freeBase TSig).isOpaque f = true := rfl

theorem freeBase_disjointFrom (D : DestructorRules TSig)
    (hargs : ∀ r ∈ D.rules,
      patConstructorList (freeBase TSig).isOpaque (fun g => (D.ruleFor g).isSome) r.args = true)
    (hrhs : ∀ r ∈ D.rules,
      patConstructor (freeBase TSig).isOpaque (fun g => (D.ruleFor g).isSome) r.rhs = true) :
    D.DisjointFrom (freeBase TSig) where
  head_opaque := fun _ _ => rfl
  args_constructor := hargs
  rhs_constructor := hrhs

/-- …and then its `rNorm` is the identity on destructor-free terms. -/
theorem withDestructors_free_rNorm_id (D : DestructorRules TSig)
    (hd : D.DisjointFrom (freeBase TSig)) (t : GTerm TSig) (ht : destrFree D t = true) :
    (RTheory.withDestructors (freeBase TSig) D freeBase_composable hd).rNorm t = t :=
  destrTop_free_id D t ht

/-! ## Facts and actions -/

section FactsActions

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

private theorem map_free_id (D : DestructorRules Sig.toGTermSignature)
    {args : List Sig.GTerm} (h : args.all (Tamalean.Engine.destrFree D) = true) :
    args.map (norm (destrTop (freeBase Sig.toGTermSignature) D)) = args := by
  rw [List.all_eq_true] at h
  exact (List.map_congr_left fun a ha => destrTop_free_id D a (h a ha)).trans (List.map_id _)

end FactsActions
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
section FactsActions
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The fact version: with no equational builtin, the destructor layer leaves a
destructor-free fact alone. -/
theorem GFact.mapTerms_free_id (D : DestructorRules Sig.toGTermSignature) (F : GFact Sig)
    (hF : F.destrFree D = true) :
    F.mapTerms (norm (destrTop (freeBase Sig.toGTermSignature) D)) = F := by
  cases F with
  | ProtoFact s args =>
      simp only [GFact.mapTerms, map_free_id D hF]
  | _ => simp only [GFact.mapTerms, destrTop_free_id D _ hF]

/-- The action version. -/
theorem GAction.mapTerms_free_id (D : DestructorRules Sig.toGTermSignature) (A : GAction Sig)
    (hA : A.destrFree D = true) :
    A.mapTerms (norm (destrTop (freeBase Sig.toGTermSignature) D)) = A := by
  cases A with
  | ProtoAction a args =>
      simp only [GAction.mapTerms, map_free_id D hA]
  | _ => simp only [GAction.mapTerms, destrTop_free_id D _ hA]

end FactsActions
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
section FactsActions

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ### …as read off the theory carrier -/

variable (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (freeBase Sig.toGTermSignature))

/-- `normTerm` of the carrier built from the free base plus destructors is the identity on
destructor-free terms. -/
theorem ofRTheory_normTerm_free_id (t : Sig.GTerm) (ht : Tamalean.Engine.destrFree D t = true) :
    (GTheory.ofRTheory
      (RTheory.withDestructors (freeBase Sig.toGTermSignature) D freeBase_composable hd)).normTerm t
      = t :=
  destrTop_free_id D t ht

theorem ofRTheory_normFact_free_id (F : GFact Sig) (hF : F.destrFree D = true) :
    (GTheory.ofRTheory
      (RTheory.withDestructors (freeBase Sig.toGTermSignature) D freeBase_composable hd)).normFact F
      = F :=
  GFact.mapTerms_free_id D F hF

theorem ofRTheory_normAction_free_id (A : GAction Sig) (hA : A.destrFree D = true) :
    (GTheory.ofRTheory
      (RTheory.withDestructors (freeBase Sig.toGTermSignature) D freeBase_composable hd)).normAction A
      = A :=
  GAction.mapTerms_free_id D A hA

end FactsActions

end Tamalean.Metatheory
