module

public import Tamalean.Metatheory.Normalized.WellFormed
public import Tamalean.Metatheory.Theory.RootHeads
public import Tamalean.Metatheory.Theory.UnionNormalForm
public import Tamalean.Engine.Theory.FreshSubterm
public import Tamalean.Engine.Normalized.ArgwiseBound
import Tamalean.Metatheory.Normalized.ConstructorLaws
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Theory.ACComposable
import Tamalean.Metatheory.Theory.FreshSubtermSound

/-!
# Reachable terms are constructible, under a structural normalizer or with ground equations

Two redundancy criteria rebuild what the attacker knows.  Fresh names replaces a `coerce` of a
term without a fresh name by the construction of the term from public names, and deconstruction
before construction moves a destruction onto a component the attacker built.  Both used to ask for
a structural normalizer (`GTheory.ConstructorStructural`), which every ground equation breaks:
`verify(sign(m, k), m, pk(k)) = true` normalizes an application of the constructor `verify` to
`true`.  They read less of the normalizer than that, and this file states what:

* **The gate** (`GTheory.argwiseAt`): the symbols at which normalization is known to be
  argument-wise.  These are the carrier's own gate (`GTheory.argwise`) and, under a structural
  normalizer, every constructor.
* **The metavariables a pattern keeps** (`GTermPattern.argwiseMetas`): those at a position below
  gated symbols only.  Normalizing an instance of the pattern keeps the value of each of them as a
  subterm (`GTermPattern.argwiseMetas_subterm`).  So a check on a rule's patterns says where
  normalization erases no name.
* **The subterms a pattern keeps** (`GTermPattern.argwiseSubterms`): the pattern, and those below
  gated symbols only.  Normalizing an instance keeps the normal form of each as a subterm
  (`GTermPattern.argwiseSubterms_subterm`).
* **A union, element by element** (`GTheory.UnionGate`, `GTheory.keptAt`): normalizing a union
  keeps the elements of its parts' normal forms, not the parts.  So a check may descend through
  the carrier's union too, and what it reads below it is what the elements say: a property closed
  under subterms and under unions passes from the instance's normal form to the normal form of
  each subterm it keeps (`GTermPattern.argwiseSubterms_transfer`).
* **The construction laws** (`GTheory.ConstructionLaws`): normalizing a destructor-free,
  well-formed term gives a destructor-free, well-formed term, and one without a fresh name when
  the term has none.  A structural normalizer has them (`GTheory.ConstructionLaws.of_structural`).
  So has the layer of a model's equations, ground ones among them, over a theory that is
  argument-wise at every constructor (`RTheory.withDestructors_constructionLaws`): a ground head
  normalizes to itself or to its right-hand side, which is a public constant or a nullary
  constructor.  So has a carrier over multiset union, with or without ground equations
  (`GTheory.ConstructionLaws.of_union`): the normal form of a union is the comb of its parts'
  elements.
* **Reachable terms are constructible** (`reachable_constructible`): every term of every
  reachable state is destructor-free and well-formed.  It holds for a carrier with the
  construction laws and a constructor-only registry whose rules have every metavariable of a
  conclusion in a subterm of the conclusion that a premise keeps, or from a side condition
  (`GProtocolRule.argwiseGrounded`).  A conclusion that repeats a kept premise subterm whole
  takes its value from the premise's term, which is reachable, so constructible.

That last check is Tamarin's own well-formedness condition on reducible function symbols in a
rule's premises (`multRestrictedReport'` in `Theory/Tools/Wellformedness.hs`), whose abstraction
descends through multiset union, which Tamarin counts as irreducible.  Tamarin replaces
every premise subterm with a reducible head by a fresh variable, and that subterm by the same
variable wherever a conclusion repeats it whole, and asks that the variables of the conclusions
stay bound: it accepts `[!Pk(A, 'g'^e)] --> [Out('g'^e)]`.  The check is needed: with
`[In(verify(x, y, z))] --> [Out(y)]`, the attacker sends `true`, the rule takes `y` to be the
stuck destructor application `fst('c')`, and no construction rule builds `fst('c')`
(`Test/Redundancy/GroundCriteria.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The gate -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace GTheory

/-- At a gated symbol, normalization is argument-wise. -/
theorem argwiseAt_sound (T : GTheory Sig) {f : Sig.FunSym} (h : T.argwiseAt f = true)
    (args : List Sig.GTerm) :
    T.normTerm (.func f args) = .func f (args.map T.normTerm) := by
  simp only [argwiseAt, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨hs, hd⟩ | h
  · exact (T.constructorStructural_sound hs).2.2 f hd args
  · exact T.argwise_sound f h args

/-- **A carrier that brings no argument-wise head to the root brings no gated head there**:
normalizing an application of a constructor `g` yields an application of a gated symbol `f` only
for `f = g`.  Under a structural normalizer the application keeps its head anyway. -/
theorem KeepsArgwiseRoots.atGate {T : GTheory Sig} (h : T.KeepsArgwiseRoots) {g : Sig.FunSym}
    (hg : Sig.isDestructor g = false) {f : Sig.FunSym} (hf : T.argwiseAt f = true)
    {vs bs : List Sig.GTerm} (heq : T.normTerm (.func g vs) = .func f bs) : g = f := by
  simp only [argwiseAt, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hf
  rcases hf with ⟨hs, -⟩ | hf
  · rw [(T.constructorStructural_sound hs).2.2 g hg vs] at heq
    injection heq
  · exact h g hg f hf vs bs heq

/-- **What the checks read of a union of the carrier**: `u` is a union of the carrier
(`GTheory.UnionCarrier`), a constructor of two arguments.  The normal form of a union is the comb
of its elements (`AC.bag`), each an element of the normal form of one of its two parts. -/
structure UnionGate (T : GTheory Sig) (u : Sig.FunSym) : Prop where
  carrier : T.UnionCarrier u
  isConstructor : Sig.isDestructor u = false
  binary : Sig.funArity u = 2

/-- A kept symbol is the union, or a gated symbol other than it. -/
theorem keptAt_cases {T : GTheory Sig} {union : Option Sig.FunSym} {f : Sig.FunSym}
    (h : T.keptAt union f = true) : union = some f ∨ (union ≠ some f ∧ T.argwiseAt f = true) := by
  by_cases hu : union = some f
  · exact .inl hu
  · refine .inr ⟨hu, ?_⟩
    cases union with
    | none => exact h
    | some u =>
        simp only [keptAt, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | rfl
        · exact h
        · exact absurd rfl hu

end GTheory

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## A union, element by element -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- A subterm of a term without fresh names has none. -/
theorem GTerm.freshFree_of_subterm {TSig : GTermSignature} {u t : GTerm TSig}
    (hsub : u.IsSubterm t) (ht : t.freshFree = true) : u.freshFree = true := by
  induction hsub with
  | refl => exact ht
  | @func f args a ha _ ih =>
      refine ih ?_
      rw [GTerm.freshFree_func, List.all_eq_true] at ht
      exact ht a ha

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **A term is the comb of its elements**: what holds of every element of `t` at `u` (`AC.bag`)
holds of `t`, for a property that holds of an application of `u` to two terms that have it. -/
theorem AC.of_bag {P : GTerm TSig → Prop} (u : TSig.FunSym)
    (hcomb : ∀ a b, P a → P b → P (.func u [a, b])) :
    ∀ t : GTerm TSig, (∀ e ∈ AC.bag u t, P e) → P t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro h
      exact h _ (by rw [AC.bag_of_not_app u (by rintro ⟨_, _, h⟩; cases h)]; simp)
  | const c =>
      intro h
      exact h _ (by rw [AC.bag_of_not_app u (by rintro ⟨_, _, h⟩; cases h)]; simp)
  | func f args ih =>
      intro h
      by_cases happ : Spine.IsApp u (.func f args)
      · obtain ⟨b, e, heq⟩ := happ
        injection heq with hf hargs
        subst hf hargs
        have hbag : AC.bag f (.func f [b, e]) = AC.bag f b ++ [e] := by
          simp [AC.bag, Spine.spineOf_exp]
        rw [hbag] at h
        exact hcomb b e (ih b (by simp) fun x hx => h x (List.mem_append_left _ hx))
          (h e (by simp))
      · exact h _ (by rw [AC.bag_of_not_app u happ]; simp)

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

namespace GTheory.UnionGate

variable {T : GTheory Sig} {u : Sig.FunSym} (hg : T.UnionGate u)
include hg

/-- **The normal form of a part of a union keeps what the union's normal form has**, for a
property closed under subterms and under unions: each element of the part's normal form is an
element of the union's (`UnionCarrier.mem_bag`), hence a subterm of it. -/
theorem transfer {P : Sig.GTerm → Prop} (hsub : ∀ {s t : Sig.GTerm}, s.IsSubterm t → P t → P s)
    (hcomb : ∀ a b : Sig.GTerm, P a → P b → P (.func u [a, b])) {x y : Sig.GTerm}
    (h : P (T.normTerm (.func u [x, y]))) :
    P (T.normTerm x) ∧ P (T.normTerm y) := by
  have hel : ∀ e, e ∈ AC.bag u (T.normTerm x) ∨ e ∈ AC.bag u (T.normTerm y) → P e :=
    fun e he => hsub (AC.bag_subterm u _ e ((hg.carrier.mem_bag x y e).mpr he)) h
  exact ⟨AC.of_bag u hcomb _ fun e he => hel e (.inl he),
    AC.of_bag u hcomb _ fun e he => hel e (.inr he)⟩

/-- An application of the union to two constructible terms is constructible. -/
theorem constructible_func {a b : Sig.GTerm} (ha : a.constructorOnly = true ∧ a.wellFormed = true)
    (hb : b.constructorOnly = true ∧ b.wellFormed = true) :
    (GTerm.func u [a, b]).constructorOnly = true ∧ (GTerm.func u [a, b]).wellFormed = true := by
  refine ⟨?_, ?_⟩
  · simp [hg.isConstructor, ha.1, hb.1]
  · simp [hg.binary, ha.2, hb.2]

end GTheory.UnionGate

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-! ## The metavariables a pattern keeps -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

mutual

/-- **The metavariables of the pattern below gated symbols only**: a metavariable at the root,
and those of the arguments of an application of a gated symbol. -/
def argwiseMetas (argwise : TSig.FunSym → Bool) : GTermPattern TSig → List TermMetaId
  | .metaVar m => [m]
  | .fresh _ | .const _ => []
  | .func f args => if argwise f then argwiseMetasList argwise args else []

/-- `argwiseMetas` of each pattern of the list, one after the other. -/
def argwiseMetasList (argwise : TSig.FunSym → Bool) : List (GTermPattern TSig) → List TermMetaId
  | [] => []
  | p :: ps => argwiseMetas argwise p ++ argwiseMetasList argwise ps

end

@[simp] theorem argwiseMetasList_eq (argwise : TSig.FunSym → Bool) (ps : List (GTermPattern TSig)) :
    argwiseMetasList argwise ps = ps.flatMap (argwiseMetas argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [argwiseMetasList, ih]

theorem argwiseMetas_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    argwiseMetas argwise (GTermPattern.func f args) =
      if argwise f then args.flatMap (argwiseMetas argwise) else [] := by
  rw [show argwiseMetas argwise (GTermPattern.func f args) =
      if argwise f then argwiseMetasList argwise args else [] from rfl, argwiseMetasList_eq]

/-- **Normalizing an instance keeps the value of a metavariable below gated symbols**: it is a
subterm of the normal form. -/
theorem argwiseMetas_subterm (T : GTheory Sig) (tv : Sig.TermValuation) {m : TermMetaId} :
    ∀ p : Sig.GTermPattern, m ∈ p.argwiseMetas T.argwiseAt →
      (T.normTerm (tv m)).IsSubterm (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' =>
      intro hm
      simp only [argwiseMetas, List.mem_singleton] at hm
      subst hm
      exact .refl _
  | fresh _ | const _ => intro hm; simp [argwiseMetas] at hm
  | func f args ih =>
      intro hm
      rw [argwiseMetas_func] at hm
      split at hm
      · rename_i hf
        obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
        rw [GTermPattern.eval_func, T.argwiseAt_sound hf, List.map_map]
        exact .func (List.mem_map.mpr ⟨q, hq, rfl⟩) (ih q hq hmq)
      · simp at hm

/-- A metavariable the pattern keeps is one of its metavariables. -/
theorem mem_metas_of_mem_argwiseMetas {argwise : TSig.FunSym → Bool} {m : TermMetaId} :
    ∀ p : GTermPattern TSig, m ∈ p.argwiseMetas argwise → m ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' => intro hm; simpa [argwiseMetas] using hm
  | fresh _ | const _ => intro hm; simp [argwiseMetas] at hm
  | func f args ih =>
      intro hm
      rw [argwiseMetas_func] at hm
      split at hm
      · obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
        simp only [GTermPattern.metas_func, List.mem_flatMap]
        exact ⟨q, hq, ih q hq hmq⟩
      · simp at hm

/-- **A constructor-only pattern keeps all its metavariables** at a gate that admits every
constructor (a structural normalizer's). -/
theorem argwiseMetas_eq_metas {argwise : TSig.FunSym → Bool}
    (h : ∀ f, TSig.isDestructor f = false → argwise f = true) :
    ∀ p : GTermPattern TSig, p.constructorOnly = true → p.argwiseMetas argwise = p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro hco
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [argwiseMetas_func, h f (by simpa using hco.1), GTermPattern.metas_func]
      simp only [↓reduceIte]
      have key : ∀ qs : List (GTermPattern TSig), (∀ q ∈ qs, q ∈ args) →
          qs.flatMap (argwiseMetas argwise) = qs.flatMap GTerm.metas := by
        intro qs
        induction qs with
        | nil => intro _; rfl
        | cons q qs ihq =>
            intro hsub
            simp only [List.flatMap_cons]
            rw [ih q (hsub q (List.mem_cons_self ..)) (hco.2 q (hsub q (List.mem_cons_self ..))),
              ihq fun x hx => hsub x (List.mem_cons_of_mem _ hx)]
      exact key args fun _ h => h

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (argwiseMetas argwiseMetasList)
end GTerm

/-! ## The subterms a pattern keeps -/

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

@[simp] theorem argwiseSubtermsList_eq (argwise : TSig.FunSym → Bool)
    (ps : List (GTermPattern TSig)) :
    argwiseSubtermsList argwise ps = ps.flatMap (argwiseSubterms argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [argwiseSubtermsList, ih]

theorem argwiseSubterms_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).argwiseSubterms argwise =
      .func f args :: if argwise f then args.flatMap (argwiseSubterms argwise) else [] := by
  rw [show (GTermPattern.func f args).argwiseSubterms argwise =
      .func f args :: if argwise f then argwiseSubtermsList argwise args else [] from rfl,
    argwiseSubtermsList_eq]

/-- **Normalizing an instance keeps the normal form of a subterm below gated symbols**: it is a
subterm of the instance's normal form. -/
theorem argwiseSubterms_subterm (T : GTheory Sig) (tv : Sig.TermValuation)
    {q : Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, q ∈ p.argwiseSubterms T.argwiseAt →
      (T.normTerm (q.eval tv)).IsSubterm (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro hq
      simp only [argwiseSubterms, List.mem_singleton] at hq
      subst hq
      exact .refl _
  | func f args ih =>
      intro hq
      rw [argwiseSubterms_func, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact .refl _
      split at hq
      · rename_i hf
        obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
        rw [GTermPattern.eval_func, T.argwiseAt_sound hf, List.map_map]
        exact (ih a ha hqa).trans (.func (List.mem_map.mpr ⟨a, ha, rfl⟩) (.refl _))
      · simp at hq

/-- **Normalizing an instance keeps what the instance's normal form has, at a subterm below kept
symbols**, for a property closed under subterms and under applications of the carrier's union
(`GTheory.keptAt`): below a gated symbol the subterm's normal form is a subterm of the instance's,
and below the union each element of a part's normal form is an element of the union's
(`GTheory.UnionGate.transfer`). -/
theorem argwiseSubterms_transfer (T : GTheory Sig) {union : Option Sig.FunSym}
    (hgate : ∀ u ∈ union, T.UnionGate u) {P : Sig.GTerm → Prop}
    (hsub : ∀ {s t : Sig.GTerm}, s.IsSubterm t → P t → P s)
    (hcomb : ∀ u ∈ union, ∀ a b : Sig.GTerm, P a → P b → P (.func u [a, b]))
    (tv : Sig.TermValuation) {q : Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, p.wellFormed = true → q ∈ p.argwiseSubterms (T.keptAt union) →
      P (T.normTerm (p.eval tv)) → P (T.normTerm (q.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro _ hq hp
      simp only [argwiseSubterms, List.mem_singleton] at hq
      subst hq
      exact hp
  | func f args ih =>
      intro hwf hq hp
      rw [argwiseSubterms_func, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hp
      split at hq
      · rename_i hf
        obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
        rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        refine ih a ha (hwf.2 a ha) hqa ?_
        rcases GTheory.keptAt_cases hf with hu | ⟨-, hgf⟩
        · -- below the union: the elements of each part's normal form are the union's
          have hg := hgate f hu
          match args, hwf, ha with
          | [x, y], _, ha =>
              have := hg.transfer hsub (hcomb f hu) (x := x.eval tv) (y := y.eval tv)
                (by simpa [GTermPattern.eval_func] using hp)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · exact this.1
              · exact this.2
          | [], hwf, _ => simp [hg.binary] at hwf
          | [_], hwf, _ => simp [hg.binary] at hwf
          | _ :: _ :: _ :: _, hwf, _ => simp [hg.binary] at hwf
        · -- below a gated symbol: a subterm of the instance's normal form
          rw [GTermPattern.eval_func, T.argwiseAt_sound hgf, List.map_map] at hp
          exact hsub (.func (List.mem_map.mpr ⟨a, ha, rfl⟩) (.refl _)) hp
      · simp at hq

/-- A metavariable the pattern keeps is a subterm it keeps. -/
theorem metaVar_mem_argwiseSubterms {argwise : TSig.FunSym → Bool} {m : TermMetaId} :
    ∀ p : GTermPattern TSig, m ∈ p.argwiseMetas argwise → .metaVar m ∈ p.argwiseSubterms argwise := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' =>
      intro hm
      simp only [argwiseMetas, List.mem_singleton] at hm
      subst hm
      simp [argwiseSubterms]
  | fresh _ | const _ => intro hm; simp [argwiseMetas] at hm
  | func f args ih =>
      intro hm
      rw [argwiseMetas_func] at hm
      rw [argwiseSubterms_func, List.mem_cons]
      split at hm
      · rename_i hf
        obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
        simp only [hf, ↓reduceIte, List.mem_flatMap]
        exact .inr ⟨q, hq, ih q hq hmq⟩
      · simp at hm

/-- **Normalizing an instance keeps what the instance's normal form has, at the value of a
metavariable below kept symbols** (`argwiseSubterms_transfer`). -/
theorem argwiseMetas_transfer (T : GTheory Sig) {union : Option Sig.FunSym}
    (hgate : ∀ u ∈ union, T.UnionGate u) {P : Sig.GTerm → Prop}
    (hsub : ∀ {s t : Sig.GTerm}, s.IsSubterm t → P t → P s)
    (hcomb : ∀ u ∈ union, ∀ a b : Sig.GTerm, P a → P b → P (.func u [a, b]))
    (tv : Sig.TermValuation) {m : TermMetaId} (p : Sig.GTermPattern) (hwf : p.wellFormed = true)
    (hm : m ∈ p.argwiseMetas (T.keptAt union)) (hp : P (T.normTerm (p.eval tv))) :
    P (T.normTerm (tv m)) :=
  argwiseSubterms_transfer T hgate hsub hcomb tv p hwf (metaVar_mem_argwiseSubterms p hm) hp

mutual

/-- **Every metavariable of the pattern lies in a subterm that `keep` admits**: the pattern is
admitted, or it is an atom, or an application whose arguments are covered.  Tamarin's
replacement in a conclusion (`replaceAbstracted` in `multRestrictedReport'`): it replaces a
subterm equal to an abstracted premise subterm by that subterm's variable, and descends through
every other application. -/
def coveredBy (keep : GTermPattern TSig → Bool) : GTermPattern TSig → Bool
  | .metaVar m => keep (.metaVar m)
  | .fresh _ | .const _ => true
  | .func f args => keep (.func f args) || coveredByList keep args

/-- `coveredBy` of every pattern of the list. -/
def coveredByList (keep : GTermPattern TSig → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => coveredBy keep p && coveredByList keep ps

end

@[simp] theorem coveredByList_eq (keep : GTermPattern TSig → Bool)
    (ps : List (GTermPattern TSig)) : coveredByList keep ps = ps.all (coveredBy keep) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [coveredByList, ih]

theorem coveredBy_func (keep : GTermPattern TSig → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    coveredBy keep (GTermPattern.func f args) =
      (keep (.func f args) || args.all (coveredBy keep)) := by
  rw [show coveredBy keep (GTermPattern.func f args) =
      (keep (.func f args) || coveredByList keep args) from rfl, coveredByList_eq]

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (coveredBy coveredByList)
end GTerm

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-! ## The construction laws -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

namespace GTheory

/-- **The construction laws of a carrier**: normalizing a destructor-free, well-formed term gives a
destructor-free, well-formed term, and one without a fresh name when the term has none.  With
them, every term of a reachable state is one the attacker's construction rules build, applied to
the declared number of arguments (`reachable_constructible`), and a pattern without a fresh name
has none in an instance at public names. -/
structure ConstructionLaws (T : GTheory Sig) : Prop where
  /-- normalizing a destructor-free, well-formed term gives one -/
  constructible : ∀ t : Sig.GTerm, t.constructorOnly = true → t.wellFormed = true →
    (T.normTerm t).constructorOnly = true ∧ (T.normTerm t).wellFormed = true
  /-- normalizing a destructor-free term without a fresh name gives one without a fresh name -/
  freshFree : ∀ t : Sig.GTerm, t.constructorOnly = true → t.freshFree = true →
    (T.normTerm t).freshFree = true

/-- **A structural normalizer has the construction laws**: it is the identity on destructor-free
terms. -/
theorem ConstructionLaws.of_structural (T : GTheory Sig) (h : T.constructorStructural = true) :
    T.ConstructionLaws where
  constructible t hco hwf := by
    rw [T.normTerm_id_of_constructorStructural h t hco]
    exact ⟨hco, hwf⟩
  freshFree t hco hff := by
    rw [T.normTerm_id_of_constructorStructural h t hco]
    exact hff

end GTheory

/-! ## The construction laws of the layer of a model's equations -/

namespace DestructorRules

/-- **Every rule at a constructor's head has a public constant for its right-hand side, or a
nullary constructor declared nullary** (Tamarin's `true`); a rule at a destructor's head may have
any right-hand side.  Decidable. -/
def rhsConstructorB (D : DestructorRules Sig.toGTermSignature) : Bool :=
  D.rules.all fun r => Sig.isDestructor r.head || match r.rhs with
    | .const _ => true
    | .func c [] => !Sig.isDestructor c && decide (Sig.funArity c = 0)
    | _ => false

/-- **Rules whose heads are all destructors pass the check**, whatever their right-hand sides. -/
theorem rhsConstructorB_of_heads {D : DestructorRules Sig.toGTermSignature}
    (h : (D.rules.all fun r => Sig.isDestructor r.head) = true) : D.rhsConstructorB = true :=
  List.all_eq_true.mpr fun r hr => by rw [List.all_eq_true.mp h r hr, Bool.true_or]

theorem rhsConstructorB_spec {D : DestructorRules Sig.toGTermSignature}
    (h : D.rhsConstructorB = true) {r : GRewriteRule Sig.toGTermSignature} (hr : r ∈ D.rules)
    (hf : Sig.isDestructor r.head = false) (τ : Sig.TermValuation) :
    (r.rhs.eval τ).constructorOnly = true ∧ (r.rhs.eval τ).wellFormed = true ∧
      (r.rhs.eval τ).freshFree = true := by
  have hrr := List.all_eq_true.mp h r hr
  rw [hf, Bool.false_or] at hrr
  split at hrr
  · rename_i c hc
    rw [hc]
    exact ⟨rfl, rfl, rfl⟩
  · rename_i c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrr
    rw [hc]
    refine ⟨?_, ?_, rfl⟩
    · simp [GTermPattern.eval_func, hrr.1]
    · simp [GTermPattern.eval_func, hrr.2]
  · cases hrr

end DestructorRules

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

section Layer

variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hc : R.Composable) (hd : D.DisjointFrom R)

/-- **At a symbol `R` keeps, the layer keeps it too or gives the right-hand side of a rule at
that head**: on canonical arguments, `R.top` is the identity at an `R`-opaque head. -/
theorem destrTop_opaque_cases {f : Sig.FunSym} (hf : R.isOpaque f = true) {cs : List Sig.GTerm}
    (hcs : ∀ c ∈ cs, Canon R.top c) :
    destrTop R D f cs = .func f cs ∨
      ∃ r ∈ D.rules, r.head = f ∧ ∃ τ, destrTop R D f cs = r.rhs.eval τ := by
  cases hr : D.ruleFor f with
  | none =>
      left
      rw [destrTop_of_none R D hr]
      exact top_opaque_id R hf hcs
  | some r =>
      cases hm : dmatchList r.args cs [] with
      | none =>
          left
          rw [destrTop_of_nomatch R D hr hm]
          exact top_opaque_id R hf hcs
      | some σ =>
          right
          obtain ⟨hrm, hh⟩ := D.ruleFor_some hr
          exact ⟨r, hrm, hh, _, destrTop_of_match R D hr hm⟩

include hc hd in
/-- Every argument list the layer's `norm` hands to a node is canonical for `R`. -/
theorem canon_r_of_norm (args : List Sig.GTerm) :
    ∀ c ∈ args.map (norm (destrTop R D)), Canon R.top c := by
  intro c hc'
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
  exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)

end Layer
end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]
section Layer
variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hc : R.Composable) (hd : D.DisjointFrom R)

/-- **The layer over a theory that is argument-wise at every constructor has the construction
laws**, when its right-hand sides at constructors' heads are public constants or nullary
constructors (`DestructorRules.rhsConstructorB`): a constructor application normalizes to the
application of its normalized arguments, or to a ground right-hand side. -/
theorem RTheory.withDestructors_constructionLaws
    (hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false → R.isOpaque f = true)
    (hrhs : D.rhsConstructorB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).ConstructionLaws := by
  -- the normal form of a constructor application, from its arguments' normal forms
  have shape : ∀ (f : Sig.FunSym) (args : List Sig.GTerm), Sig.isDestructor f = false →
      norm (destrTop R D) (.func f args) = .func f (args.map (norm (destrTop R D))) ∨
        ∃ r ∈ D.rules, r.head = f ∧ ∃ τ, norm (destrTop R D) (.func f args) = r.rhs.eval τ := by
    intro f args hf
    rw [norm_func]
    exact destrTop_opaque_cases R D (hop f hf) (canon_r_of_norm R D hc hd args)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · change t.constructorOnly = true → t.wellFormed = true →
      (norm (destrTop R D) t).constructorOnly = true ∧ (norm (destrTop R D) t).wellFormed = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro hco hwf; exact ⟨hco, hwf⟩
    | func f args ih =>
        intro hco hwf
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rcases shape f args hf with h | ⟨r, hr, rfl, τ, h⟩
        · rw [h, GTerm.constructorOnly_func, GTerm.wellFormed_func, List.length_map, hwf.1]
          simp only [hf, Bool.not_false, Bool.true_and, beq_self_eq_true, List.all_eq_true,
            List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          exact ⟨fun a ha => (ih a ha (hco.2 a ha) (hwf.2 a ha)).1,
            fun a ha => (ih a ha (hco.2 a ha) (hwf.2 a ha)).2⟩
        · rw [h]
          obtain ⟨h1, h2, -⟩ := DestructorRules.rhsConstructorB_spec hrhs hr hf τ
          exact ⟨h1, h2⟩
  · change t.constructorOnly = true → t.freshFree = true →
      (norm (destrTop R D) t).freshFree = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro _ hff; exact hff
    | func f args ih =>
        intro hco hff
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.freshFree_func, List.all_eq_true] at hff
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rcases shape f args hf with h | ⟨r, hr, rfl, τ, h⟩
        · rw [h, GTerm.freshFree_func, List.all_eq_true]
          intro b hb
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
          exact ih a ha (hco.2 a ha) (hff a ha)
        · rw [h]
          exact (DestructorRules.rhsConstructorB_spec hrhs hr hf τ).2.2

end Layer
end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-! ## Reachable terms are constructible -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

namespace GProtocolRule

/-- A subterm the rule's premises keep, or a metavariable of a `~`/`$` side condition. -/
def argwiseKept (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) (q : Sig.GTermPattern) :
    Bool :=
  decide (q ∈ r.argwisePremiseSubterms argwise) || decide (q ∈ r.pinnedMetas.map .metaVar)

/-- **Every metavariable of a conclusion lies in a subterm of the conclusion that a premise keeps,
or comes from a side condition**: a subterm equal to one a premise has below gated symbols only,
or a `~`/`$` side condition.  Tamarin's well-formedness check on reducible function symbols in
premises, for the symbols outside the gate: it replaces every premise subterm with a reducible
head by a variable, and that subterm by the same variable wherever a conclusion repeats it whole
(`[!Pk(A, 'g'^e)] --> [Out('g'^e)]`). -/
def argwiseGrounded (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Bool :=
  r.conclusions.all fun C => C.termArgs.all (GTermPattern.coveredBy (r.argwiseKept argwise))

theorem argwiseKept_cases {argwise : Sig.FunSym → Bool} {r : GProtocolRule Sig}
    {q : Sig.GTermPattern} (h : r.argwiseKept argwise q = true) :
    (∃ P ∈ r.premises, ∃ p ∈ P.termArgs, q ∈ p.argwiseSubterms argwise) ∨
      ∃ m, q = .metaVar m ∧ m ∈ r.pinnedMetas := by
  rw [argwiseKept, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · left
    obtain ⟨P, hP, hqP⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hqP
    exact ⟨P, hP, p, hp, hqp⟩
  · right
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨m, rfl, hm⟩

end GProtocolRule

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **Every rule of the registry has the metavariables of its conclusions in subterms its premises
keep** (`GProtocolRule.argwiseGrounded`, at the carrier's gate, and through its union `union` if
it has one: `GTheory.keptAt`). -/
def GRuleRegistry.argwiseGroundedB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (union : Option Sig.FunSym := none) : Bool :=
  registry.rules.all fun lr => lr.rule.argwiseGrounded (registry.theory.keptAt union)

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- A term the attacker's construction rules build: destructor-free and well-formed. -/
abbrev GTerm.Constructible (t : GTerm TSig) : Prop := t.constructorOnly = true ∧ t.wellFormed = true

theorem GTerm.Constructible.of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t)
    (h : t.Constructible) : u.Constructible :=
  ⟨GTerm.DestructorFree.of_subterm hsub h.1, GTerm.wellFormed_of_subterm hsub h.2⟩

/-- An application of a constructor at its arity to constructible terms is constructible. -/
theorem GTerm.constructible_func {f : Sig.FunSym} {args : List Sig.GTerm}
    (hf : Sig.isDestructor f = false) (hlen : args.length = Sig.funArity f)
    (h : ∀ a ∈ args, a.Constructible) : (GTerm.func f args).Constructible := by
  refine ⟨?_, ?_⟩
  · rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
    exact ⟨by simpa using hf, fun a ha => (h a ha).1⟩
  · rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨hlen, fun a ha => (h a ha).2⟩

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **A carrier that never invents a fresh name keeps a term without one without one**
(`NormFreshSubterm`). -/
theorem GTheory.freshFree_normTerm {T : GTheory Sig} (hfresh : NormFreshSubterm T.normTerm)
    {t : Sig.GTerm} (ht : t.freshFree = true) : (T.normTerm t).freshFree = true := by
  suffices key : ∀ s : Sig.GTerm, (∀ n, (GTerm.fresh n).IsSubterm s →
      (GTerm.fresh n).IsSubterm t) → s.freshFree = true from
    key _ fun n hn => hfresh.subterm_of_norm T.atomsFixed.1 T.atomsFixed.2 t hn
  intro s
  induction s using GTerm.inductionOn with
  | fresh n =>
      intro h
      have := GTerm.freshFree_of_subterm (h n (.refl _)) ht
      simp [GTerm.freshFree] at this
  | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTerm.freshFree_func, List.all_eq_true]
      exact fun a ha => ih a ha fun n hn => h n (.func ha hn)

/-- **A carrier with a union has the construction laws** when it never invents a fresh name
(`NormFreshSubterm`), and normalizes an application of any other constructor to normal forms to
itself or to a constructible term (a ground equation's right-hand side).  The normal form of a
union is the comb of its elements, which are subterms of its parts' normal forms
(`GTheory.UnionGate`). -/
theorem GTheory.ConstructionLaws.of_union {T : GTheory Sig} {u : Sig.FunSym} (hg : T.UnionGate u)
    (hfresh : NormFreshSubterm T.normTerm)
    (hother : ∀ f, Sig.isDestructor f = false → f ≠ u → ∀ args : List Sig.GTerm,
      (∀ a ∈ args, T.normTerm a = a) →
        T.normTerm (.func f args) = .func f args ∨ (T.normTerm (.func f args)).Constructible) :
    T.ConstructionLaws where
  constructible t := by
    induction t using GTerm.inductionOn with
    | fresh n => intro hco hwf; rw [T.atomsFixed.1]; exact ⟨hco, hwf⟩
    | const c => intro hco hwf; rw [T.atomsFixed.2]; exact ⟨hco, hwf⟩
    | func f args ih =>
        intro hco hwf
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        -- the instance normalizes as the application to its arguments' normal forms
        have hargs : ∀ b ∈ args.map T.normTerm, T.normTerm b = b ∧ b.Constructible := by
          intro b hb
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
          exact ⟨T.normTerm_idempotent a, ih a ha (hco.2 a ha) (hwf.2 a ha)⟩
        have hcongr : T.normTerm (.func f args) = T.normTerm (.func f (args.map T.normTerm)) :=
          T.normFunc_congr f _ _ (by
            rw [List.map_map]
            exact List.map_congr_left fun a _ => (T.normTerm_idempotent a).symm)
        have hlen : (args.map T.normTerm).length = Sig.funArity f := by simpa using hwf.1
        rw [hcongr]
        by_cases hfu : f = u
        · -- a union: the comb of its parts' elements
          subst hfu
          rw [hg.binary] at hlen
          match hm : args.map T.normTerm, hlen with
          | [x, y], _ =>
              rw [hm] at hargs
              refine AC.of_bag (P := GTerm.Constructible) f
                (fun a b ha hb => hg.constructible_func ha hb) _ fun e he => ?_
              rcases (hg.carrier.mem_bag x y e).mp he with he | he
              · rw [(hargs x (by simp)).1] at he
                exact (hargs x (by simp)).2.of_subterm (AC.bag_subterm f x e he)
              · rw [(hargs y (by simp)).1] at he
                exact (hargs y (by simp)).2.of_subterm (AC.bag_subterm f y e he)
        · rcases hother f hf hfu _ fun b hb => (hargs b hb).1 with h | h
          · rw [h]
            exact GTerm.constructible_func hf hlen fun b hb => (hargs b hb).2
          · exact h
  freshFree _ _ hff := GTheory.freshFree_normTerm hfresh hff

/-- **A carrier argument-wise at every constructor but its union has the construction laws**,
when it never invents a fresh name: the carrier of a model over multiset union, with the model's
destructor equations (`withDestructors_theory_normFreshSubterm`). -/
theorem GTheory.ConstructionLaws.of_union_argwise {T : GTheory Sig} {u : Sig.FunSym}
    (hg : T.UnionGate u) (hfresh : NormFreshSubterm T.normTerm)
    (hop : ∀ f, Sig.isDestructor f = false → f ≠ u → T.argwise f = true) :
    T.ConstructionLaws :=
  .of_union hg hfresh fun f hf hfu args hargs => .inl (by
    rw [T.argwise_sound f (hop f hf hfu) args]
    congr 1
    exact (List.map_congr_left hargs).trans (List.map_id _))

/-- **The layer over a carrier argument-wise at every constructor but its union has the
construction laws**, when its right-hand sides at constructors' heads are public constants or
nullary constructors: the carrier of a model over multiset union with ground equations.  At a
constructor other than the union the layer gives the application itself or a ground right-hand
side (`destrTop_opaque_cases`). -/
theorem RTheory.withDestructors_constructionLaws_union (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    {u : Sig.FunSym} (hg : (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).UnionGate u)
    (hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false → f ≠ u → R.isOpaque f = true)
    (hrhs : D.rhsConstructorB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).ConstructionLaws := by
  refine .of_union hg (withDestructors_theory_normFreshSubterm R D hc hd)
    fun f hf hfu args hargs => ?_
  change norm (destrTop R D) (.func f args) = .func f args ∨
    (norm (destrTop R D) (.func f args)).Constructible
  have hargs' : args.map (norm (destrTop R D)) = args :=
    (List.map_congr_left hargs).trans (List.map_id _)
  have hcanon : ∀ c ∈ args, Canon R.top c := by
    have := canon_r_of_norm R D hc hd args
    rwa [hargs'] at this
  rw [norm_func, hargs']
  rcases destrTop_opaque_cases R D (hop f hf hfu) hcanon with h | ⟨r, hr, rfl, τ, h⟩
  · exact .inl h
  · rw [h]
    obtain ⟨h1, h2, -⟩ := DestructorRules.rhsConstructorB_spec hrhs hr hf τ
    exact .inr ⟨h1, h2⟩

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **A destructor-free, well-formed pattern covered by subterms with constructible normal forms
has a constructible normal form**, under a carrier with the construction laws.  Normalizing an
application normalizes its arguments first (`GTheory.normFunc_congr`), and the laws keep the
normal form of a constructor applied to constructible terms constructible. -/
theorem GTermPattern.coveredBy_constructible {T : GTheory Sig} (hlaws : T.ConstructionLaws)
    (tv : Sig.TermValuation) {keep : Sig.GTermPattern → Bool}
    (hkeep : ∀ q, keep q = true → (T.normTerm (q.eval tv)).Constructible) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → p.wellFormed = true →
      p.coveredBy keep = true → (T.normTerm (p.eval tv)).Constructible := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _ _ hc; exact hkeep _ hc
  | fresh n => intro _ _ _; exact hlaws.constructible (.fresh n) rfl rfl
  | const c => intro _ _ _; exact hlaws.constructible (.const c) rfl rfl
  | func f args ih =>
      intro hco hwf hc
      rw [GTermPattern.coveredBy_func, Bool.or_eq_true, List.all_eq_true] at hc
      rcases hc with hc | hc
      · exact hkeep _ hc
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
      have hargs : ∀ a ∈ args, (T.normTerm (a.eval tv)).Constructible :=
        fun a ha => ih a ha (hco.2 a ha) (hwf.2 a ha) (hc a ha)
      -- the instance normalizes as the application to its arguments' normal forms
      have hcongr : T.normTerm ((GTermPattern.func f args).eval tv) =
          T.normTerm (.func f (args.map fun a => T.normTerm (a.eval tv))) := by
        rw [GTermPattern.eval_func]
        refine T.normFunc_congr f _ _ ?_
        simp only [List.map_map]
        exact List.map_congr_left fun a _ => (T.normTerm_idempotent _).symm
      rw [hcongr]
      refine hlaws.constructible _ ?_ ?_
      · rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
        refine ⟨hco.1, fun b hb => ?_⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact (hargs a ha).1
      · rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, List.length_map, hwf.1]
        refine ⟨beq_self_eq_true _, fun b hb => ?_⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact (hargs a ha).2

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- Every term of every fact of the state is constructible. -/
def GState.Constructible (s : GState Sig) : Prop := ∀ f ∈ s, ∀ t ∈ f.terms, t.Constructible

section Invariant

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hlaws : registry.theory.ConstructionLaws)
  (hco : registry.ConstructorOnly) {union : Option Sig.FunSym}
  (hgate : ∀ u ∈ union, registry.theory.UnionGate u) (horig : registry.argwiseGroundedB union = true)
include hlaws hco hgate horig

/-- **A step concludes constructible facts from constructible premises.**  A subterm of a
conclusion that a premise keeps normalizes to a subterm of the premise's term, or below the union
to the comb of elements of it (`GTermPattern.argwiseSubterms_transfer`), a metavariable of a side
condition is valued by an atom, and the laws keep the instance's normal form constructible
(`GTermPattern.coveredBy_constructible`). -/
theorem GTransition.conclusion_constructible {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hs : s.Constructible) :
    ∀ f ∈ st.conclusion, ∀ t ∈ f.terms, t.Constructible := by
  have hT := h.theory_eq
  have hmem := h.rule_mem
  have hrco := hco st.lawfulRule hmem
  have hor : st.lawfulRule.rule.argwiseGrounded (registry.theory.keptAt union) = true :=
    List.all_eq_true.mp horig _ hmem
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hrco
  have hwfr := GProtocolRule.wellFormed_of_valid st.lawfulRule.valid
  simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwfr
  intro f hf t ht
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  rw [GFactPattern.terms_evalT, List.mem_map] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  have hqco : q.constructorOnly = true := by
    have := hrco.2 C hC
    rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at this
    exact this q hq
  have hqwf : q.wellFormed = true := C.wellFormed_eq_termArgs (hwfr.1.2 C hC) q hq
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hor C hC) q hq
  have hlaws' : st.theory.ConstructionLaws := hT ▸ hlaws
  refine GTermPattern.coveredBy_constructible hlaws' st.valuation (fun p hp => ?_) q hqco hqwf hcov
  -- the normal form of each subterm the rule keeps is constructible
  rcases GProtocolRule.argwiseKept_cases hp with ⟨P, hP, p', hp', hpp⟩ | ⟨m, rfl, hpin⟩
  · have hprem : P.evalT st.theory st.valuation ∈ st.premise := GStep.mem_premise.mpr ⟨P, hP, rfl⟩
    have hterm : st.theory.normTerm (p'.eval st.valuation) ∈
        (P.evalT st.theory st.valuation).terms := by
      rw [GFactPattern.terms_evalT]
      exact List.mem_map.mpr ⟨p', hp', rfl⟩
    have hpwf : p'.wellFormed = true := P.wellFormed_eq_termArgs (hwfr.1.1.1 P hP) p' hp'
    have hgate' : ∀ u ∈ union, st.theory.UnionGate u := hT ▸ hgate
    exact GTermPattern.argwiseSubterms_transfer st.theory hgate'
      (fun hs h => GTerm.Constructible.of_subterm hs h)
      (fun u hu _ _ ha hb => (hgate' u hu).constructible_func ha hb) st.valuation p' hpwf
      (hT ▸ hpp) (hs _ (h.premise_mem hprem) _ hterm)
  · show (st.theory.normTerm (st.valuation m)).Constructible
    rcases GProtocolRule.mem_pinnedMetas hpin with hc | hc
    · exact ⟨GTerm.DestructorFree.of_isFresh (h.side _ hc), GTerm.wellFormed_of_isFresh (h.side _ hc)⟩
    · exact ⟨GTerm.DestructorFree.of_isConst (h.side _ hc), GTerm.wellFormed_of_isConst (h.side _ hc)⟩

/-- **The invariant is preserved by every transition.** -/
theorem GTransition.constructible {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hs : s.Constructible) : s'.Constructible := by
  have hconcl := h.conclusion_constructible hlaws hco hgate horig hs
  cases h with
  | mk st frame hmem htheory hside hpers =>
    intro f hf
    rcases GState.mem_def.mp hf with hlin | hper
    · rcases Multiset.mem_add.mp hlin with h1 | h2
      · exact hs f (GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1))))
      · exact hconcl f (Multiset.mem_filter.mp h2).1
    · rcases Finset.mem_union.mp hper with h1 | h2
      · exact hs f (GState.mem_def.mpr (Or.inr h1))
      · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
        exact hconcl f h2.1

/-- **The invariant is preserved by every run.** -/
theorem GSteps.constructible {s₀ s : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s₀ dt s) (h₀ : s₀.Constructible) : s.Constructible := by
  induction h with
  | refl => exact h₀
  | ext _ hlast ih => exact hlast.constructible hlaws hco hgate horig ih

/-- **Every term of every reachable state is constructible**: destructor-free and well-formed,
for a carrier with the construction laws and a constructor-only registry whose rules have the
metavariables of their conclusions in subterms their premises keep. -/
theorem reachable_constructible {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.Constructible :=
  hpre.constructible hlaws hco hgate horig (fun f hf => by simp at hf)

end Invariant

/-- **The state before a step of a trace**: the prefix before it reaches a state from which the
step makes a transition. -/
theorem GSteps.step_of_prefix {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt pre : GDetailedTrace Sig}
    {st : GStep Sig} {s₀ s : GState Sig} (h : GSteps registry s₀ dt s) (hp : pre ++ [st] <+: dt) :
    ∃ s₁ s₂, GSteps registry s₀ pre s₁ ∧ GTransition registry s₁ st s₂ := by
  obtain ⟨rest, rfl⟩ := hp
  have hi : pre.length < (pre ++ [st] ++ rest).length := by simp
  obtain ⟨s₁, s₂, h₁, h₂⟩ := h.decompose hi
  refine ⟨s₁, s₂, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₂

end Tamalean.Metatheory
