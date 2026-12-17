module

public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Metatheory.Theory.LayerAtomsSound
import Tamalean.Metatheory.Proof.Invariants.InvariantCoverSound
import Tamalean.Metatheory.Proof.Invariants.ExposureCoverSound
import Tamalean.Metatheory.Theory.DestructorMatchSound
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# The exposure law of a theory with destructors, once for all such carriers

The exposure analysis (`ExposureCover`) consumes one law of the carrier, `ExposureLaw T opn`:
normalizing an application exposes a fresh name only if some normalized argument does.  This
file proves it for **every** carrier made of a certified rewrite theory `R` and a model's
equations `D` (`GTheory.ofRTheory (RTheory.withDestructors R D hc hd)`: a builtin with or
without the model's `equations:`, ground equations included), from one fact about `R` alone:
its layer-atom law (`LayerAtomsClosed`, with the layer `!R.isOpaque`).  At the head of a ground
equation that the table closes, the carrier also has the law the analysis takes at an
argument-wise head (`argwiseExposure_groundArgwise`).

## The open table

`theoryOpen R D` opens

* **every argument position of a symbol of `R`**: whatever `R.top` does there, it rearranges
  and cancels the layer atoms of its arguments, and never makes a new one, so exposure (which
  passes through the whole layer) is never invented;
* **every position on the way from a destructor rule's left-hand side to its result variable**
  (`DestructorRules.openPositions`, the rules' `InvariantCover.pathTo`s): a projection returns
  a subterm of an argument, reached through exactly those positions.

Every other position is closed; at an argument-wise head a closed position hides what is under
it, which is what makes `pk(~k)` or `h(~k)` harmless.  Any larger table works too
(`exposureLaw_withDestructors`): the law only needs the two families above to be open.

The table is decidable data, computed from `R`'s gate and `D`'s rules, so a model checks its
exposure table against it by `decide` (`entryValid`, or `tableValidAt` with the positions its
analysis followed), with no proof of its own.

The definitions it is about are in `TheoryExposure.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Exposure
open Tamalean.Engine Tamalean.Engine.Exposure

open Tamalean.Metatheory Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
  Tamalean.Metatheory.InvariantCover Tamalean.Engine.InvariantCover

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Destructor paths -/

section Paths

variable {TSig : GTermSignature} [Destructors TSig]

theorem pathToL_mem {x : TermMetaId} {f : TSig.FunSym} {k : Nat} :
    ∀ (ps : List (GTermPattern TSig)) (i j : Nat) (p : GTermPattern TSig),
      ps[j]? = some p → x ∈ p.metas →
        (f, i + j, k) ∈ pathToL x f k i ps ∧ ∀ e ∈ pathTo x p, e ∈ pathToL x f k i ps
  | [], _, _, _, h, _ => by simp at h
  | q :: qs, i, j, p, h, hx => by
      rw [pathToL]
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp only [hx, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
            Nat.add_zero, true_or, true_and]
          intro e he
          exact .inr (.inl he)
      | succ j =>
          simp only [List.getElem?_cons_succ] at h
          obtain ⟨h1, h2⟩ := pathToL_mem qs (i + 1) j p h hx
          refine ⟨List.mem_append_right _ ?_, fun e he => List.mem_append_right _ (h2 e he)⟩
          rwa [Nat.add_assoc, Nat.add_comm 1 j] at h1

end Paths

/-- **Exposure survives the way up a destructor path**: if every position on the way from the
root of `p` to `x` is open, a value exposed in `x`'s value is exposed in `p`'s value. -/
theorem exposes_eval_of_pathTo {opn : OpenTable Sig} {V : Sig.GTerm}
    (τ : Sig.TermValuation) {x : TermMetaId} :
    ∀ {p : Sig.GTermPattern}, x ∈ p.metas →
      (∀ e ∈ pathTo x p, opn e.1 e.2.1 e.2.2 = true) →
      exposes opn V (τ x) = true → exposes opn V (p.eval τ) = true
  | .metaVar y, hx, _, h => by
      simp only [GTerm.metas, List.mem_singleton] at hx
      subst hx
      simpa [GTermPattern.eval_metaVar] using h
  | .fresh _, hx, _, _ | .const _, hx, _, _ => by simp [GTerm.metas] at hx
  | .func f ps, hx, hpath, h => by
      have hx' := hx
      simp only [GTerm.metas, GTermPattern.metasList_eq, List.mem_flatMap] at hx'
      obtain ⟨p, hp, hxp⟩ := hx'
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
      obtain ⟨hpos, hsub⟩ := pathToL_mem (f := f) (k := ps.length) ps 0 j p hj hxp
      have hpath' : ∀ e ∈ pathTo x p, opn e.1 e.2.1 e.2.2 = true :=
        fun e he => hpath e (hsub e he)
      have hrec := exposes_eval_of_pathTo τ hxp hpath' h
      rw [GTermPattern.eval_func]
      refine exposes_func_iff.mpr (.inr ⟨j, p.eval τ, by simp [hj], ?_, hrec⟩)
      simpa using hpath _ hpos

/-! ## Exposure through a theory's layer -/

/-- **Where every position of the layer is open, exposure of a value off the layer lives on the
layer atoms**: `V` is exposed in `t` exactly when it is exposed in one of `t`'s layer atoms. -/
theorem exposes_iff_layerAtoms_of_offLayer {inT : Sig.FunSym → Bool} {opn : OpenTable Sig}
    (hopn : ∀ f, inT f = true → ∀ i k, opn f i k = true) {V : Sig.GTerm} (hV : OffLayer inT V)
    (t : Sig.GTerm) :
    exposes opn V t = true ↔ ∃ w ∈ layerAtoms inT t, exposes opn V w = true := by
  induction t using GTerm.inductionOn with
  | fresh m => simp
  | const c => simp
  | func f args ih =>
      cases hf : inT f with
      | false => simp [layerAtoms_func_out hf]
      | true =>
          rw [exposes_func_iff]
          constructor
          · rintro (he | ⟨j, a, ha, -, hexp⟩)
            · exact absurd hf (by rw [hV f args he.symm]; simp)
            have hamem := List.mem_of_getElem? ha
            obtain ⟨w, hw, hew⟩ := (ih a hamem).mp hexp
            exact ⟨w, (mem_layerAtoms_func_in hf).mpr ⟨a, hamem, hw⟩, hew⟩
          · rintro ⟨w, hw, hew⟩
            obtain ⟨a, hamem, hwa⟩ := (mem_layerAtoms_func_in hf).mp hw
            obtain ⟨j, hj⟩ := List.getElem?_of_mem hamem
            exact .inr ⟨j, a, hj, hopn f hf _ _, (ih a hamem).mpr ⟨w, hwa, hew⟩⟩

/-- At a name: a name is off every layer. -/
theorem exposes_iff_layerAtoms {inT : Sig.FunSym → Bool} {opn : OpenTable Sig}
    (hopn : ∀ f, inT f = true → ∀ i k, opn f i k = true) {n : Nat} (t : Sig.GTerm) :
    exposes opn (.fresh n) t = true ↔ ∃ w ∈ layerAtoms inT t, exposes opn (.fresh n) w = true :=
  exposes_iff_layerAtoms_of_offLayer hopn (fun _ _ he => by cases he) t

/-! ## The law -/

section Law

variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hc : R.Composable) (hd : D.DisjointFrom R)

/-- **A value the law holds at, over the carrier of `R` with `D`**: a fresh name, or an
application of a symbol at which the carrier is argument-wise (`destrOpaque`). -/
def TheoryValue (V : Sig.GTerm) : Prop :=
  (∃ n, V = .fresh n) ∨ ∃ f us, V = .func f us ∧ destrOpaque R D f = true

variable {R D} in
/-- A fresh name is a value the law holds at. -/
theorem TheoryValue.fresh (n : Nat) : TheoryValue R D (.fresh n) := .inl ⟨n, rfl⟩

variable {R D} in
/-- An application of a symbol at which the carrier is argument-wise is a value the law holds
at. -/
theorem TheoryValue.app {f : Sig.FunSym} (us : List Sig.GTerm) (hf : destrOpaque R D f = true) :
    TheoryValue R D (.func f us) := .inr ⟨f, us, rfl, hf⟩

variable {R D} in
theorem TheoryValue.offLayer {V : Sig.GTerm} (h : TheoryValue R D V) :
    OffLayer (fun f => !R.isOpaque f) V := by
  intro g bs he
  rcases h with ⟨n, rfl⟩ | ⟨f, us, rfl, hf⟩
  · cases he
  · injection he with he
    subst he
    simp [((destrOpaque_iff R D).mp hf).1]

variable {R D} in
/-- An application that is the value is one of an argument-wise symbol. -/
theorem TheoryValue.argwise {V : Sig.GTerm} (h : TheoryValue R D V) {f : Sig.FunSym}
    {us : List Sig.GTerm} (he : GTerm.func f us = V) : destrOpaque R D f = true := by
  rcases h with ⟨n, rfl⟩ | ⟨g, us', rfl, hg⟩
  · cases he
  · injection he with he
    subst he
    exact hg

variable {R D} in
/-- The value is no public name, and no head of a ground right-hand side. -/
theorem TheoryValue.ne_ground {V : Sig.GTerm} (h : TheoryValue R D V) :
    (∀ s, GTerm.const s ≠ V) ∧ ∀ c, D.isRhsHead c = true → GTerm.func c [] ≠ V := by
  refine ⟨fun s he => ?_, fun c hc he => ?_⟩
  · rcases h with ⟨n, rfl⟩ | ⟨g, us, rfl, -⟩ <;> cases he
  · have := ((destrOpaque_iff R D).mp (h.argwise he)).2.2
    rw [hc] at this
    cases this

include hc hd in
/-- **Normalizing an application of a symbol at which the carrier is not argument-wise exposes a
value only if some normalized argument does**, from `R`'s layer-atom law.  At a symbol of `R`, an
exposing layer atom of the result is a layer atom of a normalized argument (`hR`).  At any other
head the normalizer either keeps the application, which is then not the value (the value's head is
argument-wise), so an open position exposes an argument; or projects by a destructor rule, whose
result is reached from the matched argument through open positions; or gives a ground
right-hand side, which is not the value. -/
theorem exposes_norm_of_not_argwise (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top)
    {V : Sig.GTerm} (hV : TheoryValue R D V) {f : Sig.FunSym} (hf : destrOpaque R D f = false)
    (ts : List Sig.GTerm)
    (h : exposes (theoryOpen R D) V
      ((GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func f ts)) = true) :
    ∃ t ∈ ts, exposes (theoryOpen R D) V
      ((GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm t) = true := by
  -- the carrier's normalizer, and the normalized arguments
  change exposes (theoryOpen R D) V (norm (destrTop R D) (.func f ts)) = true at h
  rw [norm_func] at h
  suffices hs : ∃ c ∈ ts.map (norm (destrTop R D)), exposes (theoryOpen R D) V c = true by
    obtain ⟨c, hc', he⟩ := hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc'
    exact ⟨t, ht, he⟩
  generalize hcs : ts.map (norm (destrTop R D)) = cs at h
  have hcsC : ∀ c ∈ cs, Canon (destrTop R D) c := by
    intro c hc'
    rw [← hcs] at hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_norm (destrTop_topCanon R D hc hd) a
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D hd (hcsC c h')
  -- an application kept as it is exposes through one of its arguments, not at its root
  have kept : exposes (theoryOpen R D) V (.func f cs) = true →
      ∃ c ∈ cs, exposes (theoryOpen R D) V c = true := by
    intro he
    rcases exposes_func_iff.mp he with he | ⟨j, a, ha, -, hea⟩
    · rw [hV.argwise he] at hf
      cases hf
    · exact ⟨a, List.mem_of_getElem? ha, hea⟩
  cases hop : R.isOpaque f with
  | false =>
      -- a symbol of `R`: the layer-atom law
      have hopn : ∀ g, (fun g => !R.isOpaque g) g = true → ∀ i k,
          theoryOpen R D g i k = true := fun g hg i k => by simp_all [theoryOpen]
      rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd hop)] at h
      obtain ⟨w, hw, hew⟩ := (exposes_iff_layerAtoms_of_offLayer hopn hV.offLayer _).mp h
      obtain ⟨c, hc', hwc⟩ := hR f (by simp [hop]) cs w hw
      exact ⟨c, hc', (exposes_iff_layerAtoms_of_offLayer hopn hV.offLayer c).mpr ⟨w, hwc, hew⟩⟩
  | true =>
      have hid : R.top f cs = .func f cs := top_opaque_id R hop hcsR
      cases hr : D.ruleFor f with
      | none =>
          rw [destrTop_of_none R D hr, hid] at h
          exact kept h
      | some r =>
          cases hm : dmatchList r.args cs [] with
          | none =>
              rw [destrTop_of_nomatch R D hr hm, hid] at h
              exact kept h
          | some σ =>
              -- a projection: the result variable's value, under the matched argument
              rw [destrTop_of_match R D hr hm] at h
              obtain ⟨hrmem, -⟩ := D.ruleFor_some hr
              obtain ⟨x, hrhs, p, hp, hxp⟩ | hg := D.rhs_cases hrmem
              swap
              · -- a ground right-hand side, a constant or a nullary application, is not the value
                rcases ground_result_cases R D hd hrmem hg (DBind.toVal σ) with ⟨s, hs⟩ |
                  ⟨c, -, hv, -, -, hrh⟩
                · rw [hs] at h
                  exact absurd (eq_of_exposes_atom (u := .const s) (.inr trivial) h)
                    (hV.ne_ground.1 s)
                · rw [hv, exposes_func_iff] at h
                  rcases h with he | ⟨j, a, ha, -, -⟩
                  · exact absurd he (hV.ne_ground.2 c hrh)
                  · simp at ha
              have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
              rw [hrhs, GTermPattern.eval_metaVar] at h
              have hpath : ∀ e ∈ pathTo x p, theoryOpen R D e.1 e.2.1 e.2.2 = true := by
                intro e he
                simp only [theoryOpen, Bool.or_eq_true]
                refine .inr (List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨r, hrmem, ?_⟩))
                simp only [ruleOpenPositions, hrhs]
                exact List.mem_flatMap.mpr ⟨p, hp, he⟩
              exact ⟨p.eval (DBind.toVal σ), hargs ▸ List.mem_map_of_mem hp,
                exposes_eval_of_pathTo _ hxp hpath h⟩

/-- `theoryOpen R D` opens every position of a symbol of `R`. -/
theorem theoryOpen_of_inTheory {f : Sig.FunSym} (hf : R.isOpaque f = false) (i k : Nat) :
    theoryOpen R D f i k = true := by
  simp [theoryOpen, hf]

/-- `theoryOpen R D` closes every position of a head `theoryClosed R D` names. -/
theorem theoryOpen_of_theoryClosed {f : Sig.FunSym} (h : theoryClosed R D f = true)
    (i k : Nat) : theoryOpen R D f i k = false := by
  simp only [theoryClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [theoryOpen, h.1, Bool.not_true, Bool.false_or]
  cases hpos : D.openPositions.contains (f, i, k) with
  | false => rfl
  | true => exact absurd rfl (h.2 _ (List.contains_iff_mem.mp hpos))

include hc hd in
/-- **At the head of a ground equation that the table closes, a normal form exposes no value**:
the equation's right-hand side is a public constant or a nullary application of a head of a
ground right-hand side, neither the value; the application kept as it is exposes nothing through
its closed positions, and is not the value, whose head is argument-wise. -/
theorem exposes_norm_groundHead {V : Sig.GTerm} (hV : TheoryValue R D V) {f : Sig.FunSym}
    (hg : (D.ruleFor f).any (fun r => GRewriteRule.publicGround r.rhs) = true)
    (hcl : theoryClosed R D f = true) (args : List Sig.GTerm) :
    exposes (theoryOpen R D) V
      ((GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func f args)) =
        false := by
  have hclosed := theoryOpen_of_theoryClosed R D hcl
  have hop : R.isOpaque f = true := by
    simp only [theoryClosed, Bool.and_eq_true] at hcl
    exact hcl.1
  obtain ⟨r, hr, hground⟩ : ∃ r, D.ruleFor f = some r ∧ GRewriteRule.publicGround r.rhs = true := by
    cases h : D.ruleFor f with
    | none => rw [h] at hg; simp at hg
    | some r => rw [h] at hg; exact ⟨r, rfl, by simpa using hg⟩
  -- the application kept as it is: closed positions, and not the value
  have kept : ∀ cs, exposes (theoryOpen R D) V (.func f cs) = false := by
    intro cs
    cases he : exposes (theoryOpen R D) V (.func f cs) with
    | false => rfl
    | true =>
        rcases exposes_func_iff.mp he with he | ⟨j, a, -, hopn, -⟩
        · have := ((destrOpaque_iff R D).mp (hV.argwise he)).2.1
          rw [hr] at this
          cases this
        · rw [hclosed] at hopn
          cases hopn
  change exposes (theoryOpen R D) V (norm (destrTop R D) (.func f args)) = false
  rw [norm_func]
  have hcsR : ∀ c ∈ args.map (norm (destrTop R D)), Canon R.top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)
  cases hm : dmatchList r.args (args.map (norm (destrTop R D))) [] with
  | none =>
      rw [destrTop_of_nomatch R D hr hm, top_opaque_id R hop hcsR]
      exact kept _
  | some σ =>
      rw [destrTop_of_match R D hr hm]
      rcases ground_result_cases R D hd (D.ruleFor_some hr).1 hground (DBind.toVal σ) with
        ⟨s, hs⟩ | ⟨c, -, hv, -, -, hrh⟩
      · rw [hs]
        cases he : exposes (theoryOpen R D) V (.const s) with
        | false => rfl
        | true =>
          exact absurd (eq_of_exposes_atom (u := .const s) (.inr trivial) he) (hV.ne_ground.1 s)
      · rw [hv]
        cases he : exposes (theoryOpen R D) V (.func c []) with
        | false => rfl
        | true =>
            rcases exposes_func_iff.mp he with he | ⟨j, a, ha, -, -⟩
            · exact absurd he (hV.ne_ground.2 c hrh)
            · simp at ha

include hc hd in
/-- **The law of the carrier of `R` with `D`**, for the open table `theoryOpen R D` and the heads
`groundArgwise` reads as argument-wise, at every value of `TheoryValue`, from `R`'s layer-atom law
alone: at an argument-wise head by the normalizer's shape; at the head of a ground equation the
table closes because the normal form exposes nothing (`exposes_norm_groundHead`); elsewhere by
`exposes_norm_of_not_argwise`. -/
theorem law_withDestructors (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top)
    {V : Sig.GTerm} (hV : TheoryValue R D V) :
    Law (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      (groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise)
      (theoryOpen R D) [] V where
  exposure f ts h := by
    set C := GTheory.ofRTheory (RTheory.withDestructors R D hc hd)
    cases hA : C.argwise f with
    | true =>
        rw [C.argwise_sound f hA, exposes_func_iff] at h
        rcases h with he | ⟨j, a, ha, hopn, hexp⟩
        · exact .inl ⟨_, he.symm, by rw [C.argwise_sound f hA]; exact he⟩
        · simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
          obtain ⟨t, ht, rfl⟩ := ha
          exact .inr ⟨j, t, ht, by simp only [List.length_map] at hopn; simp [hopn], hexp⟩
    | false =>
        cases hG : groundArgwise R D C.argwise f with
        | false =>
            obtain ⟨t, ht, hexp⟩ := exposes_norm_of_not_argwise R D hc hd hR hV hA ts h
            obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
            exact .inr ⟨j, t, hj, by simp, hexp⟩
        | true =>
            simp only [groundArgwise, hA, Bool.false_or, Bool.and_eq_true] at hG
            rw [exposes_norm_groundHead R D hc hd hV hG.1 hG.2] at h
            cases h
  argwise f hf ts j t ht hopn hexp := by
    set C := GTheory.ofRTheory (RTheory.withDestructors R D hc hd)
    cases hA : C.argwise f with
    | true =>
        rw [C.argwise_sound f hA]
        exact exposes_func_iff.mpr (.inr ⟨j, C.normTerm t, by simp [List.getElem?_map, ht],
          by simpa using hopn, hexp⟩)
    | false =>
        simp only [groundArgwise, hA, Bool.false_or, Bool.and_eq_true] at hf
        rw [theoryOpen_of_theoryClosed R D hf.2] at hopn
        cases hopn
  union u hu := by simp at hu

include hc hd in
/-- **The exposure law for `theoryOpen R D`**, from `R`'s layer-atom law alone: the law at every
name (`law_withDestructors`). -/
theorem exposureLaw_theoryOpen (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top) :
    ExposureLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) (theoryOpen R D) := by
  intro n f ts h
  rcases (law_withDestructors R D hc hd hR (.inl ⟨n, rfl⟩)).exposure f ts h with
    ⟨us, hn, -⟩ | ⟨j, t, ht, -, hexp⟩
  · cases hn
  · exact ⟨t, List.mem_of_getElem? ht, hexp⟩

end Law

/-! ## The heads of ground equations

A model's ground equations (`builtins: signing`'s `verify(sign(m, k), m, pk(k)) = true`) are in
its layer `D`, so the carrier is not argument-wise at their heads, and the analysis would open
every position there (`sites`).  Where the table closes every position of such a head, its
normal form exposes no name, whether the equation applies (a public constant or a nullary
application) or not (the application itself, at closed positions only), and the analysis may
read the head as argument-wise with its positions closed (`argwiseExposure_groundArgwise`). -/

section Ground

variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hc : R.Composable) (hd : D.DisjointFrom R)

/-- An application whose head the table closes at every position exposes no name. -/
theorem exposes_func_closed {opn : OpenTable Sig} {f : Sig.FunSym}
    (h : ∀ i k, opn f i k = false) (n : Nat) (args : List Sig.GTerm) :
    exposes opn (.fresh n) (.func f args) = false := by
  cases he : exposes opn (.fresh n) (.func f args) with
  | false => rfl
  | true =>
      obtain ⟨j, a, -, hopn, -⟩ := exposes_fresh_func_iff.mp he
      rw [h] at hopn
      cases hopn

include hc hd in
/-- **The reading of `groundArgwise`**: the carrier of `R` with the layer `D` has the law of
`ArgwiseExposure` for the table `theoryOpen R D` at every head `groundArgwise` names, at its own
argument-wise heads by its normalizer's shape, and at the head of a ground equation that the
table closes because neither the normal form nor the application exposes a name
(`exposes_norm_groundHead`). -/
theorem argwiseExposure_groundArgwise :
    ArgwiseExposure (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      (groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise)
      (theoryOpen R D) := by
  intro f hf n args
  simp only [groundArgwise, Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with ha | ⟨hg, hcl⟩
  · exact argwiseExposure_argwise _ _ f ha n args
  rw [exposes_func_closed (theoryOpen_of_theoryClosed R D hcl),
    exposes_norm_groundHead R D hc hd (.inl ⟨n, rfl⟩) hg hcl]

end Ground

end Tamalean.Metatheory.Exposure
