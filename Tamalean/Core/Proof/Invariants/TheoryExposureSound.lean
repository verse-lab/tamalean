module

public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Core.Theory.LayerAtomsSound
import Tamalean.Core.Proof.Invariants.InvariantCoverSound
import Tamalean.Core.Proof.Invariants.ExposureCoverSound
import Tamalean.Core.Theory.DestructorMatchSound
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
* **every position on the way from a destructor rule's head to its result variable**
  (`DestructorRules.openPositions`): a projection returns a subterm of an argument, reached
  through exactly those positions, the first of them a position of the head.

Every other position is closed; at an argument-wise head a closed position hides what is under
it, which is what makes `pk(~k)` or `h(~k)` harmless.  Any larger table works too
(`exposureLaw_withDestructors`): the law only needs the two families above to be open.

## Per position, and closed positions of a theory

The analysis reads the law per position (`PositionExposureLaw`: an exposing normal form has an
exposing argument at an open position of its head), so that it reads only the open positions
of every head.  The law lifts from the theory's own symbols to every carrier over the theory
(`positionExposureLaw_withDestructors`), from one statement about the theory's normalizer step
(`TopPositionExposure`).  Every theory with a layer-atom law has that statement with all of its
positions open (`topPositionExposure_of_layerAtoms`), which gives today's table back
(`positionExposureLaw_theoryOpen`).  A theory that never brings an argument at some position of
its own symbols to an open one may close it (`theoryOpenExcept`,
`positionExposureLaw_theoryOpenExcept`): Diffie–Hellman closes the exponent of `exp`
(`Tamalean.Theories.DHGroup.positionExposureLaw_expOpen`).

The table is decidable data, computed from `R`'s gate and `D`'s rules, so a model checks its
exposure table (`entryValid`) against it by `decide`, with no proof of its own.

The definitions it is about are in `TheoryExposure.lean`.
-/

public section

namespace Tamalean.Core.Exposure

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.InvariantCover

variable {Sig : GProtocolSignature}

/-! ## Destructor paths -/

section Paths

variable {TSig : GTermSignature}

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
root of `p` to `x` is open, a name exposed in `x`'s value is exposed in `p`'s value. -/
theorem exposes_eval_of_pathTo {opn : OpenTable Sig} {n : Nat}
    (τ : Sig.TermValuation) {x : TermMetaId} :
    ∀ {p : Sig.GTermPattern}, x ∈ p.metas →
      (∀ e ∈ pathTo x p, opn e.1 e.2.1 e.2.2 = true) →
      exposes opn n (τ x) = true → exposes opn n (p.eval τ) = true
  | .metaVar y, hx, _, h => by
      simp only [GTermPattern.metas, List.mem_singleton] at hx
      subst hx
      simpa [GTermPattern.eval_metaVar] using h
  | .fresh _, hx, _, _ | .const _, hx, _, _ => by simp [GTermPattern.metas] at hx
  | .func f ps, hx, hpath, h => by
      have hx' := hx
      simp only [GTermPattern.metas, GTermPattern.metasList_eq, List.mem_flatMap] at hx'
      obtain ⟨p, hp, hxp⟩ := hx'
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
      obtain ⟨hpos, hsub⟩ := pathToL_mem (f := f) (k := ps.length) ps 0 j p hj hxp
      have hpath' : ∀ e ∈ pathTo x p, opn e.1 e.2.1 e.2.2 = true :=
        fun e he => hpath e (hsub e he)
      have hrec := exposes_eval_of_pathTo τ hxp hpath' h
      rw [GTermPattern.eval_func]
      refine exposes_func_iff.mpr ⟨j, p.eval τ, by simp [hj], ?_, hrec⟩
      simpa using hpath _ hpos

/-! ## Exposure through a theory's layer -/

/-- **Where every position of the layer is open, exposure lives on the layer atoms**: `~n` is
exposed in `t` exactly when it is exposed in one of `t`'s layer atoms. -/
theorem exposes_iff_layerAtoms {inT : Sig.FunSym → Bool} {opn : OpenTable Sig}
    (hopn : ∀ f, inT f = true → ∀ i k, opn f i k = true) {n : Nat} (t : Sig.GTerm) :
    exposes opn n t = true ↔ ∃ w ∈ layerAtoms inT t, exposes opn n w = true := by
  induction t using GTerm.inductionOn with
  | fresh m => simp
  | const c => simp
  | func f args ih =>
      cases hf : inT f with
      | false => simp [layerAtoms_func_out hf]
      | true =>
          rw [exposes_func_iff]
          constructor
          · rintro ⟨j, a, ha, -, hexp⟩
            have hamem := List.mem_of_getElem? ha
            obtain ⟨w, hw, hew⟩ := (ih a hamem).mp hexp
            exact ⟨w, (mem_layerAtoms_func_in hf).mpr ⟨a, hamem, hw⟩, hew⟩
          · rintro ⟨w, hw, hew⟩
            obtain ⟨a, hamem, hwa⟩ := (mem_layerAtoms_func_in hf).mp hw
            obtain ⟨j, hj⟩ := List.getElem?_of_mem hamem
            exact ⟨j, a, hj, hopn f hf _ _, (ih a hamem).mpr ⟨w, hwa, hew⟩⟩

/-! ## The law -/

section Law

variable (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hc : R.Composable) (hd : D.DisjointFrom R)

/-- **A theory with a layer-atom law has the per-position law at its symbols** for every table
that opens every position of its symbols: an exposing layer atom of the result is a layer atom of
an argument (`hR`), at an open position. -/
theorem topPositionExposure_of_layerAtoms
    (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top) {opn : OpenTable Sig}
    (hth : ∀ f, R.isOpaque f = false → ∀ i k, opn f i k = true) :
    TopPositionExposure R opn := by
  intro f hop cs n h
  have hopn : ∀ g, (fun g => !R.isOpaque g) g = true → ∀ i k, opn g i k = true :=
    fun g hg => hth g (by simpa using hg)
  obtain ⟨w, hw, hew⟩ := (exposes_iff_layerAtoms hopn _).mp h
  obtain ⟨c, hc', hwc⟩ := hR f (by simp [hop]) cs w hw
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc'
  exact ⟨j, c, hj, hth f hop _ _, (exposes_iff_layerAtoms hopn c).mpr ⟨w, hwc, hew⟩⟩

/-- **The per-position exposure law of `R` with destructors `D`**, for any table at which `R` has
the per-position law at its own symbols (`hR`) and that opens every destructor path (`hD`).

At a symbol of `R`, the theory's law.  At any other head the normalizer either keeps the
application (argument-wise on normalized arguments), so an open position exposes an argument, or
projects by a destructor rule, whose result is reached from the matched argument through open
positions, the first of them a position of the head, or gives a ground right-hand side, which
exposes nothing. -/
theorem positionExposureLaw_withDestructors {opn : OpenTable Sig}
    (hR : TopPositionExposure R opn)
    (hD : ∀ e ∈ D.openPositions, opn e.1 e.2.1 e.2.2 = true) :
    PositionExposureLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) opn := by
  intro n f ts h
  -- the carrier's normalizer, and the normalized arguments
  change exposes opn n (norm (destrTop R D) (.func f ts)) = true at h
  rw [norm_func] at h
  suffices hs : ∃ j c, (ts.map (norm (destrTop R D)))[j]? = some c ∧
      opn f j ts.length = true ∧ exposes opn n c = true by
    obtain ⟨j, c, hc', hopn, he⟩ := hs
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hc'
    obtain ⟨t, ht, rfl⟩ := hc'
    exact ⟨j, t, ht, hopn, he⟩
  have hlen : ts.length = (ts.map (norm (destrTop R D))).length := by simp
  rw [hlen]
  generalize hcs : ts.map (norm (destrTop R D)) = cs at h
  have hcsC : ∀ c ∈ cs, Canon (destrTop R D) c := by
    intro c hc'
    rw [← hcs] at hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_norm (destrTop_topCanon R D hc hd) a
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D hd (hcsC c h')
  -- an application kept as it is exposes through an open position
  have kept : exposes opn n (.func f cs) = true →
      ∃ j c, cs[j]? = some c ∧ opn f j cs.length = true ∧ exposes opn n c = true :=
    exposes_func_iff.mp
  cases hop : R.isOpaque f with
  | false =>
      -- a symbol of `R`: the theory's law
      rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd hop)] at h
      exact hR f hop cs n h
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
              obtain ⟨hrmem, hhead⟩ := D.ruleFor_some hr
              obtain ⟨x, hrhs, p, hp, hxp⟩ | hg := D.rhs_cases hrmem
              swap
              · -- a ground right-hand side, a constant or a nullary application, exposes nothing
                rcases ground_result_cases R D hd hrmem hg (DBind.toVal σ) with ⟨s, hs⟩ |
                  ⟨c, -, hv, -, -, -⟩
                · rw [hs] at h; cases h
                · rw [hv] at h; cases h
              have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
              rw [hrhs, GTermPattern.eval_metaVar] at h
              have hruleOpen : ∀ e ∈ pathToL x r.head r.args.length 0 r.args,
                  opn e.1 e.2.1 e.2.2 = true := by
                intro e he
                refine hD e (List.mem_flatMap.mpr ⟨r, hrmem, ?_⟩)
                simp only [hrhs]
                exact he
              -- the path starts at the matched argument's position of the head
              obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
              obtain ⟨hpos, hsub⟩ :=
                pathToL_mem (f := r.head) (k := r.args.length) r.args 0 j p hj hxp
              have hpath : ∀ e ∈ pathTo x p, opn e.1 e.2.1 e.2.2 = true :=
                fun e he => hruleOpen e (hsub e he)
              have hlen' : r.args.length = cs.length := by
                rw [← hargs]; simp
              refine ⟨j, p.eval (DBind.toVal σ), ?_, ?_, exposes_eval_of_pathTo _ hxp hpath h⟩
              · rw [← hargs]; simp [hj]
              · rw [← hlen', ← hhead]; simpa using hruleOpen _ hpos

/-- **The exposure law of `R` with destructors `D`**, for any table that opens every position
of `R`'s symbols and every destructor path, from `R`'s layer-atom law alone: the per-position
law (`positionExposureLaw_withDestructors`), the position forgotten. -/
theorem exposureLaw_withDestructors
    (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top) {opn : OpenTable Sig}
    (hth : ∀ f, R.isOpaque f = false → ∀ i k, opn f i k = true)
    (hD : ∀ e ∈ D.openPositions, opn e.1 e.2.1 e.2.2 = true) :
    ExposureLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) opn :=
  exposureLaw_of_position
    (positionExposureLaw_withDestructors R D hc hd (topPositionExposure_of_layerAtoms R hR hth) hD)

/-- `theoryOpen R D` opens every position of a symbol of `R`. -/
theorem theoryOpen_of_inTheory {f : Sig.FunSym} (hf : R.isOpaque f = false) (i k : Nat) :
    theoryOpen R D f i k = true := by
  simp [theoryOpen, hf]

/-- **The per-position exposure law for `theoryOpen R D`**, from `R`'s layer-atom law alone:
today's table, every position of a symbol of `R` open. -/
theorem positionExposureLaw_theoryOpen (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top) :
    PositionExposureLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      (theoryOpen R D) :=
  positionExposureLaw_withDestructors R D hc hd
    (topPositionExposure_of_layerAtoms R hR (fun f hf i k => by simp [theoryOpen, hf]))
    (fun e he => by simp [theoryOpen, he])

/-- **The exposure law for `theoryOpen R D`**, from `R`'s layer-atom law alone. -/
theorem exposureLaw_theoryOpen (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top) :
    ExposureLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) (theoryOpen R D) :=
  exposureLaw_of_position (positionExposureLaw_theoryOpen R D hc hd hR)

/-- `theoryOpen R D` is the table with no position of the theory closed. -/
theorem theoryOpenExcept_nil : theoryOpenExcept R D [] = theoryOpen R D := by
  funext f i k
  simp [theoryOpenExcept, theoryOpen]

/-- **The per-position exposure law for a table with closed positions of the theory**
(`theoryOpenExcept R D closed`), from the theory's per-position law for that table: one proof per
theory, for every model over it. -/
theorem positionExposureLaw_theoryOpenExcept {closed : List (Sig.FunSym × Nat × Nat)}
    (hR : TopPositionExposure R (theoryOpenExcept R D closed)) :
    PositionExposureLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      (theoryOpenExcept R D closed) :=
  positionExposureLaw_withDestructors R D hc hd hR
    (fun e he => by simp [theoryOpenExcept, he])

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
    exposes opn n (.func f args) = false := by
  cases he : exposes opn n (.func f args) with
  | false => rfl
  | true =>
      obtain ⟨j, a, -, hopn, -⟩ := exposes_func_iff.mp he
      rw [h] at hopn
      cases hopn

/-- `theoryOpen R D` closes every position of a head `theoryClosed R D` names. -/
theorem theoryOpen_of_theoryClosed {f : Sig.FunSym} (h : theoryClosed R D f = true)
    (i k : Nat) : theoryOpen R D f i k = false := by
  simp only [theoryClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [theoryOpen, h.1, Bool.not_true, Bool.false_or]
  cases hpos : D.openPositions.contains (f, i, k) with
  | false => rfl
  | true => exact absurd rfl (h.2 _ (List.contains_iff_mem.mp hpos))

/-- `theoryOpenExcept R D closed` closes every position of a head `theoryClosed R D` names. -/
theorem theoryOpenExcept_of_theoryClosed {closed : List (Sig.FunSym × Nat × Nat)}
    {f : Sig.FunSym} (h : theoryClosed R D f = true) (i k : Nat) :
    theoryOpenExcept R D closed f i k = false := by
  have h0 := theoryOpen_of_theoryClosed R D h i k
  simp only [theoryOpen, Bool.or_eq_false_iff, Bool.not_eq_false'] at h0
  have h2 : (f, i, k) ∉ D.openPositions := by simpa using h0.2
  simp [theoryOpenExcept, h0.1, h2]

include hc hd in
/-- **The reading of `groundArgwise`, for any table that closes the heads `theoryClosed` names**:
the carrier of `R` with the layer `D` has the law of `ArgwiseExposure` at every head
`groundArgwise` names, at its own argument-wise heads by its normalizer's shape, and at the head
of a ground equation that the table closes because neither the normal form nor the application
exposes a name. -/
theorem argwiseExposure_groundArgwise_of {opn : OpenTable Sig}
    (hopn : ∀ f, theoryClosed R D f = true → ∀ i k, opn f i k = false) :
    ArgwiseExposure (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      (groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise)
      opn := by
  intro f hf n args
  simp only [groundArgwise, Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with ha | ⟨hg, hcl⟩
  · exact argwiseExposure_argwise _ _ f ha n args
  have hclosed := hopn f hcl
  rw [exposes_func_closed hclosed]
  have hop : R.isOpaque f = true := by
    simp only [theoryClosed, Bool.and_eq_true] at hcl
    exact hcl.1
  obtain ⟨r, hr, hground⟩ : ∃ r, D.ruleFor f = some r ∧ GRewriteRule.publicGround r.rhs = true := by
    cases h : D.ruleFor f with
    | none => rw [h] at hg; simp at hg
    | some r => rw [h] at hg; exact ⟨r, rfl, by simpa using hg⟩
  -- the carrier's normalizer, on the normalized arguments
  change exposes opn n (norm (destrTop R D) (.func f args)) = false
  rw [norm_func]
  have hcsR : ∀ c ∈ args.map (norm (destrTop R D)), Canon R.top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)
  cases hm : dmatchList r.args (args.map (norm (destrTop R D))) [] with
  | none =>
      -- the equation does not apply: the application itself
      rw [destrTop_of_nomatch R D hr hm, top_opaque_id R hop hcsR]
      exact exposes_func_closed hclosed n _
  | some σ =>
      -- it applies: a public constant or a nullary application
      rw [destrTop_of_match R D hr hm]
      rcases ground_result_cases R D hd (D.ruleFor_some hr).1 hground (DBind.toVal σ) with
        ⟨s, hs⟩ | ⟨c, -, hv, -, -, -⟩
      · rw [hs]; rfl
      · rw [hv]; rfl

/-- **The reading of `groundArgwise`** for the table `theoryOpen R D`. -/
theorem argwiseExposure_groundArgwise :
    ArgwiseExposure (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      (groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise)
      (theoryOpen R D) :=
  argwiseExposure_groundArgwise_of R D hc hd (fun _ h => theoryOpen_of_theoryClosed R D h)

/-- **The reading of `groundArgwise`** for a table with closed positions of the theory. -/
theorem argwiseExposure_groundArgwise_except (closed : List (Sig.FunSym × Nat × Nat)) :
    ArgwiseExposure (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      (groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise)
      (theoryOpenExcept R D closed) :=
  argwiseExposure_groundArgwise_of R D hc hd
    (fun _ h => theoryOpenExcept_of_theoryClosed R D h)

end Ground

end Tamalean.Core.Exposure
