module

public import Tamalean.Metatheory.Search.Genericity
public import Tamalean.Metatheory.Theory.NamesKept
public import Tamalean.Engine.Proof.Constraints.SortedClash
import Tamalean.Metatheory.Theory.DestructorMatchSound
import Tamalean.Metatheory.Theory.RTheorySound

/-!
# Renaming keeps a normal application: the law, and where a rewrite theory has it

The trace built from a solved leaf gives the variables the leaf leaves open names of its own, and
the check names them by fresh atoms in the order of the variables: the construction's value of a
normal-form condition's argument is the check's, its atoms renamed and normalized again
(`SolvedForm.SolvedPre.renamed_normal`).  What the realization reads of the carrier is a property
at the condition's head (`Normalization.RenamingKeeps`): an application of normal forms that is
its own normal form (or, for `irreducibleAC`, whose normal form is its canonical arrangement of AC
factors) stays so after its arguments are renamed and normalized again.

* At a symbol at which the carrier is argument-wise it holds (`RenamingKeeps.of_argwise`).
* At a product of Diffie–Hellman it fails with the identity: the order of a product's factors puts
  every fresh name before every public name, so `mult(~0, ~1)` is a normal form and its renaming
  `mult('A'', ~5)` is not.

**Renaming back.**  An injective renaming `σ` of fresh atoms into names that a term does not
mention has an inverse on that term (`Normalization.unrename`, `unrename_substFresh`).  Over a
faithful normalizer for equations that mention no name, equal normal forms stay equal under every
renaming of atoms (`IsNormalizingFor.renameAtoms_congr`); so the inverse takes the normal form of
a renamed term to a term with the term's normal form (`IsNormalizingFor.unrename_norm`), and the
renaming reflects equality of normal forms on every term (`IsNormalizingFor.renamed_inj`): what
genericity says (`Normalization.Generic`), without its restriction to terms without destructors.

**At the head of a rule of a model's equations** (`RTheory.withDestructors_renamingKeeps_rule`),
over every composable rewrite theory with the layer of a model's equations, all of which mention
no name: the application is its own normal form exactly where the rule's argument patterns do not
match its arguments, and a match of the renamed arguments renames back to a match of the
arguments, since the patterns are built of constructors, at which the carrier is argument-wise.
The tables of the ground equations' heads, whose normal-form pattern is the bare application of
the head, are such (`RTheory.withDestructors_groundHeadsKept`).

**The carrier's law** (`GTheory.TableHeadsKept`): every normal-form pattern of a case of a table of
variants is an application of a symbol at which the carrier keeps a normal application under
renaming.  The checker writes the normal-form conditions of a table's case at those patterns, so a
leaf the search reaches has its normal-form conditions where the law holds.  A carrier without a
table has it vacuously (`GTheory.TableHeadsKept.of_nil`); a rewrite theory with the layer of a
model's equations has it where the base theory's own tables have it
(`RTheory.withDestructors_tableHeadsKept`): Diffie–Hellman's, whose table is that of `exp`
(`Theories.DHGroup.withDestructors_tableHeadsKept`), and every theory without a table of its own.

**A constraint at a head where the law holds** (`Constraint.HeadKept`, `Constraint.HeadKeptOr`),
and **a graph source whose cases bring their normal-form conditions at such heads**
(`GraphSource.HeadsKept`): what the scope asks of every graph source it admits
(`GraphSource.KeepsInvariant`, `GraphSource.PremiseKeepsInvariant`), and what shows that a leaf
the search reaches has its conditions where the law holds (`Search.OpenReachable.normalHeadsKept`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Normalization
open Tamalean.Engine Tamalean.Engine.Normalization

open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)

variable {TSig : GTermSignature} [Destructors TSig]

/-- **Renaming keeps a normal application at `f`**, up to `C`: where the application of `f` to the
normal forms of terms `us` without destructors is a normal form up to `C` (`N t = C t`), so is its
application to the normal forms of the terms' renamings, under an injective renaming of fresh
atoms into names the terms do not mention, fresh or public.  With `C` the identity, the condition
`irreducible` reads it; with the canonical arrangement of AC factors, `irreducibleAC`.  The
renaming's hypotheses are those of genericity (`Generic`). -/
@[expose] def RenamingKeeps (N C : GTerm TSig → GTerm TSig) (f : TSig.FunSym) : Prop :=
  ∀ σ : Nat → GTerm TSig, (∀ k k', σ k = σ k' → k = k') →
    (∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) →
    ∀ us : List (GTerm TSig), (∀ u ∈ us, u.constructorOnly = true) →
      (∀ k c, σ k = .const c → c ∉ us.flatMap termConsts) →
      N (.func f (us.map N)) = C (.func f (us.map N)) →
      N (.func f (us.map fun u => N (u.substFresh σ))) =
        C (.func f (us.map fun u => N (u.substFresh σ)))

/-! ## Renaming back -/

/-- **The renaming of atoms back**, of an injective renaming `σ` of fresh atoms into atoms: the
atom `σ k` becomes `~k`, every other atom stays. -/
@[expose] noncomputable def unrename (σ : Nat → GTerm TSig) : GTerm TSig → GTerm TSig :=
  open Classical in
  renameAtoms
    (fun n => if hk : ∃ k, σ k = .fresh n then .fresh hk.choose else .fresh n)
    (fun c => if hk : ∃ k, σ k = .const c then .fresh hk.choose else .const c)

/-- **The renaming back takes a renamed term back**, where the renaming is injective, gives atoms,
and gives no public name of the term. -/
theorem unrename_substFresh {σ : Nat → GTerm TSig} (hinj : ∀ k k', σ k = σ k' → k = k')
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) :
    ∀ u : GTerm TSig, (∀ k c, σ k = .const c → c ∉ termConsts u) →
      unrename σ (u.substFresh σ) = u := by
  classical
  intro u
  induction u using GTerm.inductionOn with
  | fresh k =>
      intro _
      simp only [GTerm.substFresh_fresh, unrename]
      cases hk : σ k with
      | metaVar e => exact e.elim
      | fresh n =>
          have hex : ∃ k', σ k' = .fresh n := ⟨k, hk⟩
          simp only [renameAtoms_fresh, dite_eq_left hex]
          rw [hinj _ _ (hex.choose_spec.trans hk.symm)]
      | const c =>
          have hex : ∃ k', σ k' = .const c := ⟨k, hk⟩
          simp only [renameAtoms_const, dite_eq_left hex]
          rw [hinj _ _ (hex.choose_spec.trans hk.symm)]
      | func f args =>
          exfalso
          rcases hatom k with ⟨n, hn⟩ | ⟨c, hc'⟩
          · rw [hn] at hk; cases hk
          · rw [hc'] at hk; cases hk
  | const c =>
      intro hu
      simp only [GTerm.substFresh_const, unrename, renameAtoms_const]
      rw [dite_eq_right]
      rintro ⟨k, hk⟩
      exact hu k c hk (by simp [termConsts])
  | func f args ih =>
      intro hu
      rw [GTerm.substFresh_func, unrename, renameAtoms_func, List.map_map]
      congr 1
      conv => rhs; rw [← List.map_id args]
      refine List.map_congr_left fun a ha => ih a ha fun k c hk hca => hu k c hk ?_
      rw [termConsts_func]
      exact List.mem_flatMap.mpr ⟨a, ha, hca⟩

/-- The public names of a subterm are the term's. -/
theorem termConsts_of_subterm {c : String} {u : GTerm TSig} :
    ∀ {t : GTerm TSig}, u.IsSubterm t → c ∈ termConsts u → c ∈ termConsts t := by
  intro t h
  induction h with
  | refl => exact id
  | func ha _ ih =>
      intro hc
      rw [termConsts_func]
      exact List.mem_flatMap.mpr ⟨_, ha, ih hc⟩

/-- **A public name of a term is a subterm of it.** -/
theorem mem_termConsts_iff {c : String} :
    ∀ t : GTerm TSig, c ∈ termConsts t ↔ (GTerm.const c).IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => simp only [termConsts, List.not_mem_nil, false_iff]; intro h; cases h
  | const c' =>
      simp only [termConsts, List.mem_singleton]
      constructor
      · rintro rfl; exact .refl _
      · intro h; cases h; rfl
  | func f args ih =>
      rw [termConsts_func, List.mem_flatMap]
      constructor
      · rintro ⟨a, ha, hc⟩; exact .func ha ((ih a ha).mp hc)
      · intro h
        cases h with
        | func ha hsub => exact ⟨_, ha, (ih _ ha).mpr hsub⟩

/-! ## A faithful normalizer for equations that mention no name -/

end Tamalean.Metatheory.Normalization

namespace Tamalean.Engine.Normalization
open Tamalean.Metatheory Tamalean.Metatheory.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
variable {TSig : GTermSignature} [Destructors TSig]
section Faithful
variable {E : Equations TSig} {N : GTerm TSig → GTerm TSig}

/-- **Equal normal forms stay equal under every renaming of atoms**, for a faithful normalizer of
equations that mention no name (`EquationalEq.renameAtoms`). -/
theorem IsNormalizingFor.renameAtoms_congr (h : IsNormalizingFor E N) (hE : E.nameFree = true)
    (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig) {s t : GTerm TSig} (hst : N s = N t) :
    N (renameAtoms φ ψ s) = N (renameAtoms φ ψ t) :=
  (h _ _).mp (EquationalEq.renameAtoms hE φ ψ ((h s t).mpr hst))

/-- **The renaming back keeps equal normal forms equal.** -/
theorem IsNormalizingFor.unrename_congr (h : IsNormalizingFor E N) (hE : E.nameFree = true)
    (σ : Nat → GTerm TSig) {s t : GTerm TSig} (hst : N s = N t) :
    N (unrename σ s) = N (unrename σ t) := by
  unfold unrename
  exact h.renameAtoms_congr hE _ _ hst

/-- **The renaming back of the normal form of a renamed term has the term's normal form.** -/
theorem IsNormalizingFor.unrename_norm (h : IsNormalizingFor E N) (hE : E.nameFree = true)
    (hidem : ∀ t, N (N t) = N t) {σ : Nat → GTerm TSig} (hinj : ∀ k k', σ k = σ k' → k = k')
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) {u : GTerm TSig}
    (hu : ∀ k c, σ k = .const c → c ∉ termConsts u) :
    N (unrename σ (N (u.substFresh σ))) = N u := by
  rw [h.unrename_congr hE σ (hidem (u.substFresh σ)), unrename_substFresh hinj hatom u hu]

/-- **A renaming reflects equality of normal forms**, on every term whose public names it does
not give. -/
theorem IsNormalizingFor.renamed_inj (h : IsNormalizingFor E N) (hE : E.nameFree = true)
    {σ : Nat → GTerm TSig} (hinj : ∀ k k', σ k = σ k' → k = k')
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) {s t : GTerm TSig}
    (hs : ∀ k c, σ k = .const c → c ∉ termConsts s)
    (ht : ∀ k c, σ k = .const c → c ∉ termConsts t)
    (hst : N (s.substFresh σ) = N (t.substFresh σ)) : N s = N t := by
  have := h.unrename_congr hE σ hst
  rwa [unrename_substFresh hinj hatom s hs, unrename_substFresh hinj hatom t ht] at this

end Faithful
end Tamalean.Engine.Normalization

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)

variable {TSig : GTermSignature} [Destructors TSig]

/-! ## The heads of a model's equations -/

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig) (hc : R.Composable)
  (hd : D.DisjointFrom R)

include hc hd

/-- **At a constructor the carrier is argument-wise**: a symbol foreign to the base theory with no
rule of the layer. -/
theorem destrNorm_constructor {g : TSig.FunSym} (hg : R.isOpaque g = true)
    (hr : D.ruleFor g = none) (xs : List (GTerm TSig)) :
    norm (destrTop R D) (.func g xs) = .func g (xs.map (norm (destrTop R D))) := by
  rw [norm_func, destrTop_of_none R D hr]
  exact top_opaque_id R hg fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) x)

/-- **The instance of a constructor pattern under normal values is the normal form of the
instance.** -/
theorem destrNorm_eval_constructor (τ : TermValuation TSig) :
    ∀ p : GTermPattern TSig, patConstructor R.isOpaque (fun g => (D.ruleFor g).isSome) p = true →
      norm (destrTop R D) (p.eval τ) = p.eval fun m => norm (destrTop R D) (τ m) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | fresh n => intro _; rfl
  | const c => intro _; rfl
  | func g ps ih =>
      intro hp
      simp only [patConstructor, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hp
      rw [GTermPattern.eval_func, GTermPattern.eval_func,
        destrNorm_constructor R D hc hd hp.1.1 hp.1.2, List.map_map]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      exact ih q hq (patConstructorList_iff.mp hp.2 q hq)

/-- **At the head of a rule of the layer, renaming keeps a normal application** of normal forms
that mention no public name the renaming gives: the application is its own normal form exactly
where the rule's argument patterns do not match the arguments, and a match of the renamed
arguments renames back to one of the arguments (`IsNormalizingFor.unrename_norm`), the patterns
being built of constructors that mention no name. -/
theorem destrTop_rule_renamed (hE : (RTheory.withDestructors R D hc hd).equations.nameFree = true)
    {r : GRewriteRule TSig} (hr : r ∈ D.rules) {σ : Nat → GTerm TSig}
    (hinj : ∀ k k', σ k = σ k' → k = k')
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) {vs : List (GTerm TSig)}
    (hvs : ∀ v ∈ vs, norm (destrTop R D) v = v)
    (hcs : ∀ v ∈ vs, ∀ k c, σ k = .const c → c ∉ termConsts v)
    (hfix : destrTop R D r.head vs = .func r.head vs) :
    destrTop R D r.head (vs.map fun v => norm (destrTop R D) (v.substFresh σ)) =
      .func r.head (vs.map fun v => norm (destrTop R D) (v.substFresh σ)) := by
  set N := norm (destrTop R D)
  have hN : IsNormalizingFor (RTheory.withDestructors R D hc hd).equations N :=
    RTheory.rNorm_isNormalizingFor _
  have hidem : ∀ t, N (N t) = N t := RTheory.rNorm_idempotent (RTheory.withDestructors R D hc hd)
  have hrule := D.ruleFor_of_mem hr
  have hnone : dmatchList r.args vs [] = none := by
    cases hm : dmatchList r.args vs [] with
    | none => rfl
    | some θ =>
        rw [destrTop_of_match R D hrule hm] at hfix
        exact absurd hfix (match_result_ne R D hd hr hm)
  -- the rule's argument patterns mention no name
  have hfree : ∀ p ∈ r.args, p.nameFree = true := by
    have h1 := List.all_eq_true.mp hE _ (by
      rw [withDestructors_equations]
      exact List.mem_append_right _ (D.mem_equations hr))
    simp only [Bool.and_eq_true] at h1
    have h2 : (GTermPattern.func r.head r.args).nameFree = true := h1.1
    simp only [GTermPattern.nameFree, nameFreeList_eq, List.all_eq_true] at h2
    exact h2
  have hcon := patConstructorList_iff.mp (hd.args_constructor r hr)
  set ws := vs.map fun v => N (v.substFresh σ)
  have hws : dmatchList r.args ws [] = none := by
    cases hm : dmatchList r.args ws [] with
    | none => rfl
    | some θ =>
        exfalso
        have hsound := dmatchList_sound hm θ (DBind.Extends.refl θ)
        -- the renamed match, renamed back, is a match of the arguments
        set τ' : TermValuation TSig := fun m => N (unrename σ (DBind.toVal θ m))
        have hback : r.args.map (·.eval τ') = vs := by
          have hlen : r.args.length = vs.length := by
            have := congrArg List.length hsound
            simpa [ws] using this
          refine List.ext_getElem (by simpa using hlen) fun i h₁ h₂ => ?_
          have hi : i < r.args.length := by simpa using h₁
          have hw := congrArg (·[i]?) hsound
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
            ws] at hw
          rw [List.getElem?_eq_getElem (by simpa [hlen] using hi)] at hw
          simp only [Option.map_some, Option.some.injEq] at hw
          simp only [List.getElem_map]
          have hvi : vs[i] ∈ vs := List.getElem_mem _
          calc (r.args[i]).eval τ'
              = N ((r.args[i]).eval fun m => unrename σ (DBind.toVal θ m)) :=
                (destrNorm_eval_constructor R D hc hd _ _ (hcon _ (List.getElem_mem _))).symm
            _ = N (unrename σ ((r.args[i]).eval (DBind.toVal θ))) := by
                rw [unrename, eval_renameAtoms _ _ _ _ (hfree _ (List.getElem_mem _))]
            _ = N (unrename σ (N (vs[i].substFresh σ))) := by rw [hw]
            _ = N vs[i] := hN.unrename_norm hE hidem
                hinj hatom (hcs _ hvi)
            _ = vs[i] := hvs _ hvi
        obtain ⟨σ', hm', -⟩ := dmatchList_complete r.args τ' [] (fun _ _ h => by
          simp [DBind.lookup?] at h)
        rw [hback, hnone] at hm'
        cases hm'
  rw [destrTop_of_nomatch R D hrule hws]
  exact top_opaque_id R (hd.head_opaque r hr) fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) _)

/-- **A public name of a normal form is one of the term**, over the layer of a model's equations
none of whose ground right-hand sides is a public name. -/
theorem destrNorm_termConsts (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) {c : String}
    {u : GTerm TSig} (h : c ∈ termConsts (norm (destrTop R D) u)) : c ∈ termConsts u := by
  have hK : NormConstSubterm (norm (destrTop R D)) :=
    withDestructors_normConstSubterm R D hc hd hrhs
  exact (mem_termConsts_iff u).mpr (hK.subterm_of_norm (fun _ => rfl) (fun _ => rfl) u
    ((mem_termConsts_iff _).mp h))

/-- **The renamed arguments of an application, normalized, are the normalized arguments renamed and
normalized again** (`FreshSubstStable`). -/
theorem destrNorm_substFresh (σ : Nat → GTerm TSig) (u : GTerm TSig) :
    norm (destrTop R D) (u.substFresh σ) =
      norm (destrTop R D) ((norm (destrTop R D) u).substFresh σ) :=
  RTheory.rNorm_freshSubstStable (RTheory.withDestructors R D hc hd) σ _ _
    (RTheory.rNorm_idempotent (RTheory.withDestructors R D hc hd) u).symm

end Layer
end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
variable {TSig : GTermSignature} [Destructors TSig]
section Layer
variable (R : RTheory TSig) (D : DestructorRules TSig) (hc : R.Composable)
  (hd : D.DisjointFrom R)
include hc hd

/-- **At the head of a rule of the layer, renaming keeps a normal application**
(`Normalization.RenamingKeeps` with the identity), over every composable rewrite theory with the
layer of a model's equations, which mention no name, and none of whose ground right-hand sides is
a public name (`destrTop_rule_renamed`). -/
theorem RTheory.withDestructors_renamingKeeps_rule
    (hE : (RTheory.withDestructors R D hc hd).equations.nameFree = true)
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) {r : GRewriteRule TSig} (hr : r ∈ D.rules) :
    RenamingKeeps (RTheory.withDestructors R D hc hd).rNorm id r.head := by
  intro σ hinj hatom us _ hcs hfix
  rw [withDestructors_rNorm] at hfix ⊢
  simp only [id] at hfix ⊢
  rw [norm_func] at hfix ⊢
  set N := norm (destrTop R D)
  have hidem : ∀ t, N (N t) = N t := RTheory.rNorm_idempotent (RTheory.withDestructors R D hc hd)
  have hmap : ∀ xs : List (GTerm TSig), (xs.map N).map N = xs.map N := fun xs => by
    rw [List.map_map]; exact List.map_congr_left fun x _ => hidem x
  rw [hmap] at hfix
  have hws : (us.map fun u => N (u.substFresh σ)) =
      (us.map N).map fun v => N (v.substFresh σ) := by
    rw [List.map_map]
    exact List.map_congr_left fun u _ => destrNorm_substFresh R D hc hd σ u
  rw [hws]
  have hm : (((us.map N).map fun v => N (v.substFresh σ)).map N) =
      (us.map N).map fun v => N (v.substFresh σ) := by
    rw [List.map_map]
    exact List.map_congr_left fun v _ => hidem _
  rw [hm]
  exact destrTop_rule_renamed R D hc hd hE hr hinj hatom
    (fun v hv => by obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv; exact hidem u)
    (fun v hv k c hk hcv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact hcs k c hk (List.mem_flatMap.mpr ⟨u, hu, destrNorm_termConsts R D hc hd hrhs hcv⟩))
    hfix

end Layer
end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
variable {TSig : GTermSignature} [Destructors TSig]

/-! ## The carrier's law at the heads of its tables -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
variable {TSig : GTermSignature} [Destructors TSig]
section Carrier
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier keeps a normal application under renaming at the head of every normal-form
pattern of its tables** (`Normalization.RenamingKeeps` with the identity): each such pattern is an
application of a symbol where it does.  The checker writes a case's normal-form conditions at
those patterns (`Constraint.irreducible`), so the conditions of a leaf the search reaches are at
heads where the realization of the leaf can read the law
(`Search.NormalHeadsKept`). -/
@[expose] def GTheory.TableHeadsKept (T : GTheory Sig) : Prop :=
  ∀ V ∈ T.variants, ∀ c ∈ V.cases, ∀ p ∈ c.normal,
    ∃ f ps, p = .func f ps ∧ RenamingKeeps T.normTerm id f

/-- **A carrier without a table of variants has the law**, vacuously. -/
theorem GTheory.TableHeadsKept.of_nil {T : GTheory Sig} (h : T.variants = []) :
    T.TableHeadsKept := by
  intro V hV
  rw [h] at hV
  cases hV

end Carrier
end Tamalean.Engine

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
variable {TSig : GTermSignature} [Destructors TSig]
section Carrier
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hc : R.Composable) (hd : D.DisjointFrom R)

/-- **Every normal-form pattern of a case of the table is an application of the table's own symbol
at the table's arity**: Diffie–Hellman's `exp(?0, ?1)`, a ground equation's head applied to
metavariables. -/
@[expose] def SymbolVariants.SelfHeaded {TSig : GTermSignature} (V : SymbolVariants TSig) : Prop :=
  ∀ c ∈ V.cases, ∀ p ∈ c.normal, ∃ qs, p = .func V.sym qs ∧ qs.length = V.arity

/-- **Every head of a normal-form pattern of the carrier's tables has a table at that number of
arguments** (`Checker.variantsOf`).  The checker writes a case's normal-form conditions at those
patterns, so a condition a split writes is at an application whose symbol has a table the search
can evaluate.  Every carrier the frontend builds has it by construction: each table's normal-form
patterns are its own symbol's (`SymbolVariants.SelfHeaded`), Diffie–Hellman's
(`Theories.DHGroup.expVariants_selfHeaded`) and the ground equations' heads'
(`GroundRules.ruleVariants_selfHeaded`), and the layer of a model's equations keeps that
(`RTheory.withDestructors_tableHeadsTabled`). -/
@[expose] def GTheory.TableHeadsTabled (T : GTheory Sig) : Prop :=
  ∀ V ∈ T.variants, ∀ c ∈ V.cases, ∀ f qs, GTermPattern.func f qs ∈ c.normal →
    (Refutation.Checker.variantsOf T f qs.length).isSome = true

/-- **A carrier whose tables are each headed by their own symbol has the law**: the table itself
is one at the head and the number of arguments. -/
theorem GTheory.TableHeadsTabled.of_selfHeaded {T : GTheory Sig}
    (h : ∀ V ∈ T.variants, V.SelfHeaded) : T.TableHeadsTabled := by
  intro V hV c hc f qs hq
  obtain ⟨qs', heq, hlen⟩ := h V hV c hc _ hq
  cases heq
  unfold Refutation.Checker.variantsOf
  exact List.find?_isSome.mpr ⟨V, hV, by simp [hlen]⟩

/-- **A carrier without a table of variants has the law**, vacuously. -/
theorem GTheory.TableHeadsTabled.of_nil {T : GTheory Sig} (h : T.variants = []) :
    T.TableHeadsTabled := by
  intro V hV
  rw [h] at hV
  cases hV

/-- **The table of a ground equation's head is headed by the head**: its normal-form pattern is the
bare application, to as many metavariables as the rule has arguments. -/
theorem GroundRules.ruleVariants_selfHeaded {TSig : GTermSignature} (r : GRewriteRule TSig) :
    (GroundRules.ruleVariants r).SelfHeaded := by
  intro c hc p hp
  simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · cases hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨_, rfl, by simp [GroundRules.ruleVariants]⟩

/-- **The layer of a model's equations keeps the law**, where the base theory's own tables are
headed by their symbols: its other tables are the ground equations' heads'
(`GroundRules.ruleVariants_selfHeaded`). -/
theorem RTheory.withDestructors_tableHeadsTabled
    (hR : ∀ V ∈ R.variants, V.SelfHeaded) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).TableHeadsTabled := by
  refine GTheory.TableHeadsTabled.of_selfHeaded fun V hV => ?_
  rcases List.mem_append.mp hV with hV | hV
  · exact hR V hV
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hV
    exact GroundRules.ruleVariants_selfHeaded r

/-- **A composable rewrite theory without a table of its own, with the layer of a model's
equations, has the law**: xor, multiset union and the free constructors. -/
theorem RTheory.withDestructors_tableHeadsTabled_of_nil (hR : R.variants = []) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).TableHeadsTabled :=
  RTheory.withDestructors_tableHeadsTabled R D hc hd fun V hV => by
    rw [hR] at hV
    cases hV

/-- **A composable rewrite theory with the layer of a model's equations has the law** where the
base theory's own tables have it: the tables of the ground equations' heads have the bare
application of the head for their normal-form pattern, where the law holds
(`RTheory.withDestructors_renamingKeeps_rule`). -/
theorem RTheory.withDestructors_tableHeadsKept
    (hE : (RTheory.withDestructors R D hc hd).equations.nameFree = true)
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false)
    (hR : ∀ V ∈ R.variants, ∀ c ∈ V.cases, ∀ p ∈ c.normal, ∃ f ps, p = .func f ps ∧
      RenamingKeeps (RTheory.withDestructors R D hc hd).rNorm id f) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).TableHeadsKept := by
  intro V hV c hc' p hp
  rcases List.mem_append.mp hV with hV | hV
  · exact hR V hV c hc' p hp
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hV
    have hrm := (D.mem_groundRules.mp hr).1
    simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · cases hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨_, _, rfl, RTheory.withDestructors_renamingKeeps_rule R D hc hd hE hrhs hrm⟩

/-- **A composable rewrite theory without a table of its own, with the layer of a model's
equations, has the law**: xor, multiset union and the free constructors. -/
theorem RTheory.withDestructors_tableHeadsKept_of_nil
    (hE : (RTheory.withDestructors R D hc hd).equations.nameFree = true)
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) (hR : R.variants = []) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).TableHeadsKept :=
  RTheory.withDestructors_tableHeadsKept R D hc hd hE hrhs fun V hV => by
    rw [hR] at hV
    cases hV

end Carrier
end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
variable {TSig : GTermSignature} [Destructors TSig]

/-! ## A constraint at a head where the law holds -/

section Heads

open Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A normal-form condition on an application of a symbol where the carrier keeps a normal
application under renaming** (`Normalization.RenamingKeeps`): with the identity for
`irreducible`, with the canonical arrangement of AC factors for `irreducibleAC`.  A normal-form
condition on a name or a metavariable is none; every other constraint is one. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.Constraint.HeadKept (T : GTheory Sig) :
    Constraint Sig → Prop
  | .irreducible (.func f _) => Normalization.RenamingKeeps T.normTerm id f
  | .irreducibleAC (.func f _) => Normalization.RenamingKeeps T.normTerm T.acCanon f
  | .irreducible _ | .irreducibleAC _ => False
  | _ => True

/-- **The kind and the head of a normal-form condition on an application**: `false` and `f` for
`irreducible (f(…))`, `true` and `f` for `irreducibleAC (f(…))`; none for every other
constraint.  Whether a condition is at a head where the law holds (`Constraint.HeadKept`) reads
only these. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.Constraint.normalHead? :
    Constraint Sig → Option (Bool × Sig.FunSym)
  | .irreducible (.func f _) => some (false, f)
  | .irreducibleAC (.func f _) => some (true, f)
  | _ => none

/-- **The kinds and heads of a context's normal-form conditions on applications**
(`Constraint.normalHead?`). -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.Ctx.normalHeads (ctx : Ctx Sig) :
    List (Bool × Sig.FunSym) :=
  ctx.filterMap Constraint.normalHead?

/-- **A constraint at a head where the law holds, or at one of the heads `H`**: no normal-form
condition, a normal-form condition at a head where the carrier keeps a normal application under
renaming (`Constraint.HeadKept`), or one whose kind and head are among `H`
(`Constraint.normalHead?`).  With no heads, the law (`Search.Constraint.HeadKeptOr.nil`). -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.Constraint.HeadKeptOr (T : GTheory Sig)
    (H : List (Bool × Sig.FunSym)) (c : Constraint Sig) : Prop :=
  c.HeadKept T ∨ ∃ h ∈ H, c.normalHead? = some h

/-- **The sources' cases are at heads where the law holds, or at the heads of the goal's own
normal-form conditions**: every constraint of a leaf of a case of `g` is
(`Constraint.HeadKeptOr`, with the heads `Ctx.normalHeads` of the goal).  A use of the source
finds each normal-form condition of the goal in the using context, at its head
(`Search.GraphSource.normalHead_found`), so a case's condition at such a head is at a head of the
using context: `KU(exp(?0, ?1))` with `irreducible (exp(?0, ?1))` brings its condition at `exp`
whatever the carrier.  The scope asks it of every graph source it admits, over a carrier with the
certificate's laws (`GraphSource.KeepsInvariant.headsKept`,
`GraphSource.PremiseKeepsInvariant.headsKept`); an entry of a source table has it by its
certificate (`Search.SourceEntry.headsKept_of_checks`). -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.GraphSource.HeadsKept (T : GTheory Sig)
    (g : GraphSource Sig) : Prop :=
  ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs, ∀ c ∈ leaf,
    c.HeadKeptOr T g.goal.normalHeads

end Heads

end Tamalean.Metatheory
