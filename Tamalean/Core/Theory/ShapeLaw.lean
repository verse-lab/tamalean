module

public import Tamalean.Core.Theory.GroundLayerSound
public import Tamalean.Core.Normalized.ConstructorLaws
public import Tamalean.Engine.Syntax.Names
import Tamalean.Core.Normalized.DestructorFreeSound

/-!
# The shape law: normalization keeps the shape tests

The search computes some of the data of its moves with the normalizer: the target of a rewriting
and the term an equation in a group is solved for are normal forms (`normPat`), and the
saturation matches a guard modulo the theory against the normal form of an observation.  The
completeness statements follow only the moves whose data pass the shape tests of the scope
(`Reduction.dataPasses`, `ShapeTest.scope`).  The search's filter tests two of them, that the data
apply no destructor and have every application at its arity (`Reduction.dataChecked`).  The third,
that no public name has a prime, is a test of the leaves: the data pass it where the context does,
since the normalizer invents no such name.

**The shape law** (`GTheory.ShapeLaw`) says so: normalizing a term that applies no destructor and
has no public name with a prime gives such a term, and the operations of the carrier's groups are
no destructors, so that the term a group's equation is solved for is normalized from such a term.
Every structural carrier without groups has it (`GTheory.ShapeLaw.of_structural`): it is the
identity on terms without destructors.

So has every carrier the frontend builds over a rewrite theory, one application at a time
(`NormShapeStep`): a subterm of the normal form of an application of a symbol that is no destructor
lies in the normal form of an argument, or is new and passes both tests at its head
(`GTerm.headKept`).

* A composable rewrite theory has it where its own symbols are no destructors
  (`RTheory.Composable.normShapeStep`): at a symbol of the theory, a subterm that is an atom or is
  headed by a foreign symbol lies in an argument (`Composable.alien_subterm`), and at a foreign
  symbol normalization is argument-wise.  Diffie–Hellman, xor and multiset union are such
  theories, and so is the free one.
* The destructor layer keeps it (`destrTop_normShapeStep`): at a symbol that is no destructor, no
  destructor equation applies.
* A ground layer keeps it where every right-hand side is a public name without a prime or a
  nullary constructor (`groundTop_normShapeStep`, `GroundRules.rhsKeptB`): an application that
  matches a ground equation normalizes to its right-hand side.

`GTheory.ShapeLaw.ofRTheory` turns the step into the law of the carrier.
-/

public section

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

namespace GTerm

/-- **The head of the term passes the two tests the shape law keeps**: an application of a symbol
that is no destructor, a public name without a prime, or a fresh name. -/
def headKept : GTerm TSig → Bool
  | .fresh _ => true
  | .const c => unprimedName c
  | .func f _ => !TSig.isDestructor f

/-- **A term applies no destructor and has no public name with a prime exactly where every
subterm's head passes both tests** (`headKept`). -/
theorem kept_iff_subterms :
    ∀ t : GTerm TSig, (t.constructorOnly = true ∧ t.unprimed = true) ↔
      ∀ u : GTerm TSig, u.IsSubterm t → u.headKept = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      refine ⟨fun _ u hu => ?_, fun _ => ⟨rfl, rfl⟩⟩
      cases hu
      rfl
  | const c =>
      refine ⟨fun h u hu => ?_, fun h => ⟨rfl, h _ (.refl _)⟩⟩
      cases hu
      exact h.2
  | func f args ih =>
      simp only [GTerm.constructorOnly_func, GTerm.unprimed_func, Bool.and_eq_true,
        List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
      refine ⟨fun ⟨⟨hf, hco⟩, hun⟩ u hu => ?_, fun h => ?_⟩
      · cases hu with
        | refl => simp [headKept, hf]
        | func ha hsub => exact (ih _ ha).mp ⟨hco _ ha, hun _ ha⟩ u hsub
      · have hf : TSig.isDestructor f = false := by
          simpa [headKept] using h _ (.refl _)
        have hargs := fun a ha => (ih a ha).mpr fun u hu => h u (.func ha hu)
        exact ⟨⟨hf, fun a ha => (hargs a ha).1⟩, fun a ha => (hargs a ha).2⟩

end GTerm

/-- **The shape law, at one application**: every subterm of the normal form of an application of
a symbol that is no destructor lies in the normal form of an argument, or its head passes the two
tests (`GTerm.headKept`). -/
def NormShapeStep (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args, TSig.isDestructor f = false → ∀ u : GTerm TSig,
    u.IsSubterm (nrm (.func f args)) → (∃ a ∈ args, u.IsSubterm (nrm a)) ∨ u.headKept = true

/-- **The closed form**: a normalizer with the law at every application, which fixes the atoms,
sends a term that applies no destructor and has no public name with a prime to such a term. -/
theorem NormShapeStep.kept {nrm : GTerm TSig → GTerm TSig} (h : NormShapeStep nrm)
    (hfr : ∀ n, nrm (.fresh n) = .fresh n) (hc : ∀ c, nrm (.const c) = .const c) :
    ∀ t : GTerm TSig, t.constructorOnly = true → t.unprimed = true →
      (nrm t).constructorOnly = true ∧ (nrm t).unprimed = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _ _; rw [hfr]; exact ⟨rfl, rfl⟩
  | const c => intro _ hu; rw [hc]; exact ⟨rfl, hu⟩
  | func f args ih =>
      intro hco hun
      simp only [GTerm.constructorOnly_func, GTerm.unprimed_func, Bool.and_eq_true,
        List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hco hun
      refine (GTerm.kept_iff_subterms _).mpr fun u hu => ?_
      rcases h f args hco.1 u hu with ⟨a, ha, hsub⟩ | hk
      · exact (GTerm.kept_iff_subterms _).mp (ih a ha (hco.2 a ha) (hun a ha)) u hsub
      · exact hk

/-! ## Composable rewrite theories -/

/-- **A composable rewrite theory has the law at every application**, where its own symbols are
no destructors: at a foreign symbol normalization is argument-wise, and at a symbol of the theory
a subterm that is an atom or is headed by a foreign symbol lies in an argument
(`Composable.alien_subterm`); every other subterm is headed by a symbol of the theory. -/
theorem RTheory.Composable.normShapeStep {R : RTheory TSig} (hc : R.Composable)
    (hth : ∀ f, R.isOpaque f = false → TSig.isDestructor f = false) :
    NormShapeStep R.rNorm := by
  intro f args hf u hu
  change u.IsSubterm (norm R.top (.func f args)) at hu
  show (∃ a ∈ args, u.IsSubterm (norm R.top a)) ∨ _
  cases hop : R.isOpaque f with
  | true =>
      rw [R.gated.argwise f hop args] at hu
      cases hu with
      | refl => exact .inr (by simp [GTerm.headKept, hf])
      | func ha hsub =>
          obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
          exact .inl ⟨a, ha', hsub⟩
  | false =>
      rw [norm_func] at hu
      by_cases hg : ∃ g bs, u = .func g bs ∧ R.isOpaque g = false
      · obtain ⟨g, bs, rfl, hg⟩ := hg
        exact .inr (by simp [GTerm.headKept, hth g hg])
      · obtain ⟨c, hcm, hsub⟩ := hc.alien_subterm f hop _ u hu fun g bs he => by
          cases hgo : R.isOpaque g
          · exact absurd ⟨g, bs, he, hgo⟩ hg
          · rfl
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
        exact .inl ⟨a, ha, hsub⟩

/-! ## The destructor layer -/

section Destructors

variable (R : RTheory TSig) (D : DestructorRules TSig) (hc : R.Composable) (hd : D.DisjointFrom R)

include hc hd in
/-- **The destructor layer keeps the law**, where every destructor equation's head is a
destructor: at a symbol that is no destructor, no destructor equation applies, and the layer is
the theory's own constructor on arguments in its normal form. -/
theorem destrTop_normShapeStep (hR : NormShapeStep R.rNorm)
    (hD : ∀ r ∈ D.rules, TSig.isDestructor r.head = true) :
    NormShapeStep (norm (destrTop R D)) := by
  intro f args hf u hu
  rw [norm_func] at hu
  have hcsR : ∀ c ∈ args.map (norm (destrTop R D)), Canon R.top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r R D (canon_norm (destrTop_topCanon R D hc hd) a)
  have hnone : D.ruleFor f = none := by
    cases hr : D.ruleFor f with
    | none => rfl
    | some r =>
        obtain ⟨hr', rfl⟩ := D.ruleFor_some hr
        rw [hD r hr'] at hf
        cases hf
  rw [destrTop_of_none R D hnone] at hu
  have hmap : (args.map (norm (destrTop R D))).map (norm R.top) =
      args.map (norm (destrTop R D)) :=
    (List.map_congr_left fun c h' => canon_norm_eq (hcsR c h')).trans (List.map_id _)
  rcases hR f _ hf u (by
      change u.IsSubterm (norm R.top (.func f _))
      rw [norm_func, hmap]
      exact hu) with ⟨c, hcm, hsub⟩ | hk
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    change u.IsSubterm (norm R.top _) at hsub
    rw [canon_norm_eq (hcsR _ (List.mem_map_of_mem ha))] at hsub
    exact .inl ⟨a, ha, hsub⟩
  · exact .inr hk

end Destructors

/-! ## The ground layer -/

namespace GroundRules

/-- **Every right-hand side passes both tests**: a public name without a prime, or a nullary
constructor (Tamarin's `true`).  Decidable. -/
@[expose] def rhsKeptB (G : GroundRules TSig) : Bool :=
  G.rules.all fun r => match r.rhs with
    | .const c => unprimedName c
    | .func c [] => !TSig.isDestructor c
    | _ => false

end GroundRules

section Ground

variable (B : RTheory TSig) (G : GroundRules TSig) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)

include hB hG in
/-- **A ground layer keeps the law**, where every right-hand side passes both tests
(`GroundRules.rhsKeptB`): an application that matches a ground equation normalizes to its
right-hand side, whose only subterm is itself, and every other is the base's constructor on
arguments in its normal form. -/
theorem groundTop_normShapeStep (hBs : NormShapeStep B.rNorm) (hrhs : G.rhsKeptB = true) :
    NormShapeStep (norm (groundTop B G)) := by
  intro f args hf u hu
  rw [norm_func] at hu
  have hcsB := canon_b_of_norm B G hB hG args
  have base : u.IsSubterm (B.top f (args.map (norm (groundTop B G)))) →
      (∃ a ∈ args, u.IsSubterm (norm (groundTop B G) a)) ∨ u.headKept = true := by
    intro hu
    rcases hBs f _ hf u (by
        change u.IsSubterm (norm B.top (.func f _))
        rw [norm_func, map_norm_of_canon B hcsB]
        exact hu) with ⟨c, hcm, hsub⟩ | hk
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
      change u.IsSubterm (norm B.top _) at hsub
      rw [canon_norm_eq (hcsB _ (List.mem_map_of_mem ha))] at hsub
      exact .inl ⟨a, ha, hsub⟩
    · exact .inr hk
  cases hr : G.ruleFor f with
  | none => rw [groundTop_of_none B G hr] at hu; exact base hu
  | some r =>
      cases hm : dmatchList r.args (args.map (norm (groundTop B G))) [] with
      | none => rw [groundTop_of_nomatch B G hr hm] at hu; exact base hu
      | some σ =>
          rw [groundTop_of_match B G hr hm] at hu
          right
          have hrr := List.all_eq_true.mp hrhs r (G.ruleFor_some hr).1
          split at hrr
          · rename_i c hc'
            rw [hc'] at hu
            cases hu
            exact hrr
          · rename_i c hc'
            rw [hc'] at hu
            cases hu with
            | refl => simpa [GTerm.headKept] using hrr
            | func ha _ => cases ha
          · cases hrr

end Ground

/-! ## The law of a carrier -/

variable {Sig : GProtocolSignature}

/-- **The shape law of a carrier**: normalizing a term that applies no destructor and has no public
name with a prime gives such a term, and the operations of its groups are no destructors.  With
it the search's data pass the test of names where the context does (`SearchFacts.dataPass`): the
normalizer computes them from such terms. -/
structure GTheory.ShapeLaw (T : GTheory Sig) : Prop where
  /-- Normalizing a term without a destructor and a public name with a prime gives one. -/
  norm : ∀ t : Sig.GTerm, t.constructorOnly = true → t.unprimed = true →
    (T.normTerm t).constructorOnly = true ∧ (T.normTerm t).unprimed = true
  /-- The operation and the inverse of every group of the carrier are no destructors. -/
  groups : ∀ G ∈ T.groups, Sig.isDestructor G.op = false ∧
    G.inv.all (fun i => !Sig.isDestructor i) = true

/-- **A structural carrier without groups has the shape law**: it is the identity on terms without
destructors. -/
theorem GTheory.ShapeLaw.of_structural {T : GTheory Sig} (hT : T.constructorStructural = true)
    (hg : T.groups = []) : T.ShapeLaw where
  norm t hco hun := by
    rw [T.normTerm_id_of_constructorStructural hT t hco]
    exact ⟨hco, hun⟩
  groups G hG := by rw [hg] at hG; cases hG

/-- **The carrier of a rewrite theory with the law at every application has the shape law**, where
the operations of its groups are no destructors. -/
theorem GTheory.ShapeLaw.ofRTheory {R : RTheory Sig.toGTermSignature}
    (hs : NormShapeStep R.rNorm)
    (hg : ∀ G ∈ R.groups, Sig.isDestructor G.op = false ∧
      G.inv.all (fun i => !Sig.isDestructor i) = true) :
    (GTheory.ofRTheory R).ShapeLaw where
  norm := hs.kept R.gated.fresh R.gated.const
  groups := hg

/-- **The structural carrier of a rewrite theory has the shape law where its rewrite theory's
carrier does**: they have one normalizer and one list of groups. -/
theorem GTheory.ShapeLaw.ofRTheoryCS {R : RTheory Sig.toGTermSignature}
    {hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false → R.isOpaque f = true}
    (h : (GTheory.ofRTheory R).ShapeLaw) : (GTheory.ofRTheoryCS R hop).ShapeLaw :=
  ⟨h.norm, h.groups⟩

/-- **A model's carrier has the shape law**: a composable builtin whose own symbols are no
destructors, the model's destructor equations, whose heads are destructors, and its ground
equations, whose right-hand sides pass both tests (`GroundRules.rhsKeptB`), where the builtin's
groups apply no destructor. -/
theorem RTheory.withGround_shapeLaw (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hth : ∀ f, R.isOpaque f = false → Sig.isDestructor f = false)
    (hD : ∀ r ∈ D.rules, Sig.isDestructor r.head = true)
    (hg : ∀ G ∈ R.groups, Sig.isDestructor G.op = false ∧
      G.inv.all (fun i => !Sig.isDestructor i) = true)
    (G : GroundRules Sig.toGTermSignature)
    (hG : G.DisjointFrom (RTheory.withDestructors R D hc hd)) (hrhs : G.rhsKeptB = true) :
    (GTheory.ofRTheory (RTheory.withGround (RTheory.withDestructors R D hc hd) G
      (withDestructors_alienSubterm R D hc hd) hG)).ShapeLaw :=
  .ofRTheory (groundTop_normShapeStep _ G (withDestructors_alienSubterm R D hc hd) hG
    (destrTop_normShapeStep R D hc hd (hc.normShapeStep hth) hD) hrhs) hg

/-- **A model's carrier without ground equations has the shape law**: a composable builtin whose
own symbols are no destructors, and the model's destructor equations, whose heads are
destructors, where the builtin's groups apply no destructor. -/
theorem RTheory.withDestructors_shapeLaw (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hth : ∀ f, R.isOpaque f = false → Sig.isDestructor f = false)
    (hD : ∀ r ∈ D.rules, Sig.isDestructor r.head = true)
    (hg : ∀ G ∈ R.groups, Sig.isDestructor G.op = false ∧
      G.inv.all (fun i => !Sig.isDestructor i) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).ShapeLaw :=
  .ofRTheory (destrTop_normShapeStep R D hc hd (hc.normShapeStep hth) hD) hg

end Tamalean.Core
