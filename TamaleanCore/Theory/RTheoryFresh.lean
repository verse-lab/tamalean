import TamaleanCore.Theory.RTheory
import TamaleanCore.Theory.ACComposable

/-!
# L3: `ofRTheory` inherits `freshSafe` when the theory has no collapse rules

`GTheory.ofRTheory` hardcodes `freshSafe := false`.  That is a conservative default, not a
consequence: `GTheory.ofACSpec` proves `freshSafe := true` from `AC.acNorm_not_fresh`, and
`ofRTheory_ofAC_normTerm` shows the two normalizers are *definitionally* equal at
`R = RTheory.ofAC A`.  So a model whose only equations are user-declared AC operators
currently loses the closer disjuncts that rest on the strong freshness law for no reason.

Two results:

* `GTheory.ofRTheoryFresh R hfs` — `ofRTheory R` with `freshSafe := true`, proved from a
  supplied `NormFuncNotFresh R.rNorm`.  Every other field agrees with `ofRTheory R` by
  `rfl`, and at `R = RTheory.ofAC A` the whole normalizer agrees with `ofACSpec A` by `rfl`.
* `RTheory.rNorm_not_fresh_of_rules` — the hypothesis is *derivable* from a decidable
  syntactic test on `R.rules` alone: no rule side is a bare metavariable or a concrete
  fresh atom.  The AC layer always passes the test (`AC.ACSpec.equations_noFreshCollapse`),
  and destructor rules always fail it (`DestructorRules.noFreshCollapse_eq_false`) — which
  is correct, since `extract(sign(~n, k))` really does normalize to a fresh atom.
-/

namespace TamaleanCore

open TamaleanCore.Normalization

/-! ## Part 1 — the strong-law variant of `ofRTheory` -/

namespace GTheory

variable {Sig : GProtocolSignature}

/-- **`ofRTheory` keeping the strong freshness law.**  Same normalizer, clash test and
open-comparison gate as `GTheory.ofRTheory`, with `freshSafe := true` *proved* rather than
defaulted away.  The argument-wise and alien-head fields keep their conservative defaults
(`ofRTheory` sets them from `R.isOpaque` and `R.alienHead`), so this variant never uses
those laws. -/
def ofRTheoryFresh (R : RTheory Sig.toGTermSignature)
    (hfs : NormFuncNotFresh R.rNorm) : GTheory Sig where
  normTerm := R.rNorm
  normFact := GFact.mapTerms R.rNorm
  normAction := GAction.mapTerms R.rNorm
  normTerm_idempotent := R.rNorm_idempotent
  normFreshOccurs := R.fresh_occurs
  freshSafe := true
  freshSafe_sound := fun _ => hfs
  normFunc_congr := R.rNorm_func_congr
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  clashTerm := GTermPattern.clashGated R.rNorm R.isOpaque R.shapeSafe
  clashTerm_sound := GTermPattern.clashGated_sound R.gated
  openSubst := Equations.freshFree R.equations
  openSubst_sound := fun h => IsNormalizingFor.freshSubstStable R.rNorm_isNormalizingFor h
  openAtoms_sound := fun _ =>
    ⟨fun n => by simp [RTheory.rNorm], fun c => by simp [RTheory.rNorm]⟩

section AgreesWithOfRTheory

variable (R : RTheory Sig.toGTermSignature) (hfs : NormFuncNotFresh R.rNorm)

/-- The point of the variant. -/
theorem ofRTheoryFresh_freshSafe : (ofRTheoryFresh R hfs).freshSafe = true := rfl

/-- The open-comparison gate is `ofRTheory`'s. -/
theorem ofRTheoryFresh_openSubst :
    (ofRTheoryFresh R hfs).openSubst = (ofRTheory R).openSubst := rfl

theorem ofRTheoryFresh_normTerm :
    (ofRTheoryFresh R hfs).normTerm = (ofRTheory R).normTerm := rfl

theorem ofRTheoryFresh_normFact :
    (ofRTheoryFresh R hfs).normFact = (ofRTheory R).normFact := rfl

theorem ofRTheoryFresh_normAction :
    (ofRTheoryFresh R hfs).normAction = (ofRTheory R).normAction := rfl

theorem ofRTheoryFresh_clashTerm :
    (ofRTheoryFresh R hfs).clashTerm = (ofRTheory R).clashTerm := rfl


/-- …so the carrier still represents precisely the equation closure of the whole theory. -/
theorem ofRTheoryFresh_termEq_iff (s t : Sig.GTerm) :
    (ofRTheoryFresh R hfs).TermEq s t ↔ Normalization.EquationalEq R.equations s t :=
  ofRTheory_termEq_iff R s t

/-- The strong law, as the downstream predicate. -/
theorem ofRTheoryFresh_FreshSafe : (ofRTheoryFresh R hfs).FreshSafe :=
  (ofRTheoryFresh R hfs).freshSafe_of_flag rfl

end AgreesWithOfRTheory

end GTheory

/-! ## The AC instance

`NormFuncNotFresh` is a plain `def … : Prop`, not a class, so this is a theorem rather
than an `instance`; it is the value callers pass to `ofRTheoryFresh`. -/

namespace RTheory

variable {TSig : GTermSignature}

/-- Pure AC, no rules: the strong law holds, straight from `AC.acNorm_not_fresh`. -/
theorem ofAC_rNorm_not_fresh (A : AC.ACSpec TSig) :
    NormFuncNotFresh (RTheory.ofAC A).rNorm :=
  AC.acNorm_not_fresh A

end RTheory

namespace GTheory

variable {Sig : GProtocolSignature}

/-- **Tripwire**: with no rules, the strong-law rewrite carrier is the AC carrier —
definitionally, exactly as `ofRTheory_ofAC_normTerm` is for the weak one. -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheoryFresh (RTheory.ofAC A) (RTheory.ofAC_rNorm_not_fresh A)).normTerm
      = (ofACSpec A).normTerm := rfl

/-- …and the flag the whole exercise is about now agrees with the AC carrier's too. -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheoryFresh (RTheory.ofAC A) (RTheory.ofAC_rNorm_not_fresh A)).freshSafe
      = (ofACSpec A).freshSafe := rfl

end GTheory

/-! ## Part 2 — deriving the hypothesis from a decidable syntactic test

The normalizer is only constrained by its certificate, so nothing can be read off
`R.top` directly.  But `SoundNormalizer.stays_equal` gives `t ≈_E norm nm t`, and
`GTerm.IsFresh` is an **invariant of `EquationalEq E`** as soon as no equation of `E` can
equate a fresh atom with anything: the congruence rule only ever relates two
`func`-headed terms, and the equation rule relates two instances that are, by the test,
never fresh.  So the test is on the equations alone. -/

/-- A term that is not a fresh atom, as a `Bool`. -/
def GTerm.notFreshB {TSig : GTermSignature} : GTerm TSig → Bool
  | .fresh _ => false
  | _ => true

theorem GTerm.notFreshB_sound {TSig : GTermSignature} {t : GTerm TSig}
    (h : t.notFreshB = true) : ¬ t.IsFresh := by
  cases t <;> simp_all [GTerm.notFreshB, GTerm.IsFresh]

/-- **The syntactic test on one side of an equation**: a pattern that can never evaluate
to a fresh atom.  A bare metavariable can (`x := ~n`), a concrete fresh atom is one, and
an application never is. -/
def GTermPattern.neverFresh {TSig : GTermSignature} : GTermPattern TSig → Bool
  | .metaVar _ => false
  | .concrete t => t.notFreshB
  | .func _ _ => true

theorem GTermPattern.neverFresh_sound {TSig : GTermSignature} {p : GTermPattern TSig}
    (h : p.neverFresh = true) (tv : TermValuation TSig) : ¬ (p.eval tv).IsFresh := by
  cases p with
  | metaVar i => simp [GTermPattern.neverFresh] at h
  | concrete t => exact GTerm.notFreshB_sound h
  | func f args => simp [GTermPattern.eval, GTerm.IsFresh]

namespace Normalization

variable {TSig : GTermSignature}

/-- **The decidable condition**: no equation of the theory has a side that can be a fresh
atom.  (`Equations` is a `List`, so this computes; `by decide`/`by rfl` discharges it for
any concrete rule set.) -/
def Equations.noFreshCollapse (E : Equations TSig) : Bool :=
  E.all fun e => e.1.neverFresh && e.2.neverFresh

@[simp] theorem Equations.noFreshCollapse_nil :
    Equations.noFreshCollapse ([] : Equations TSig) = true := rfl

theorem Equations.noFreshCollapse_append {E E' : Equations TSig} :
    (E ++ E').noFreshCollapse = (E.noFreshCollapse && E'.noFreshCollapse) := by
  simp [Equations.noFreshCollapse, List.all_append]

theorem Equations.noFreshCollapse_mem {E : Equations TSig}
    (h : E.noFreshCollapse = true) {l r : GTermPattern TSig} (hmem : (l, r) ∈ E) :
    l.neverFresh = true ∧ r.neverFresh = true := by
  have := List.all_eq_true.mp h _ hmem
  simpa using this

/-- **Freshness is an invariant of the equational closure** once the test passes: the
theory can neither invent nor destroy a fresh atom. -/
theorem EquationalEq.isFresh_iff {E : Equations TSig} (hE : E.noFreshCollapse = true)
    {s t : GTerm TSig} (h : EquationalEq E s t) : s.IsFresh ↔ t.IsFresh := by
  induction h using EquationalEq.rec (motive_2 := fun _ _ _ => True) with
  | refl t => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr _ _ => exact Iff.rfl
  | equation hmem tv =>
      obtain ⟨hl, hr⟩ := Equations.noFreshCollapse_mem hE hmem
      exact iff_of_false (GTermPattern.neverFresh_sound hl tv)
        (GTermPattern.neverFresh_sound hr tv)
  | nil => trivial
  | cons _ _ _ _ => trivial

/-- Hence any certified normalizer for such a theory satisfies the **strong** freshness
law.  Only `SoundNormalizer` is needed — faithfulness plays no part. -/
theorem NormFuncNotFresh.of_noFreshCollapse {E : Equations TSig} {nm : NormConstructor TSig}
    (hs : SoundNormalizer E nm) (hE : E.noFreshCollapse = true) :
    NormFuncNotFresh (norm nm) := by
  intro f args hfresh
  exact ((eq_norm hs (.func f args)).isFresh_iff hE).mpr hfresh

end Normalization

/-! ### The test only has to be run on `R.rules`

Every equation an `AC.ACSpec` denotes is an application on both sides, so the AC layer
passes unconditionally. -/

namespace AC

variable {TSig : GTermSignature}

theorem SpineDecl.equations_noFreshCollapse (d : SpineDecl TSig) :
    (SpineDecl.equations d).noFreshCollapse = true := by
  cases d with
  | mk head baseInBag =>
      cases baseInBag <;>
        simp [SpineDecl.equations, Spine.towerEq, Equations.noFreshCollapse,
          GTermPattern.neverFresh]

theorem ACSpec.equations_noFreshCollapse (A : ACSpec TSig) :
    A.equations.noFreshCollapse = true := by
  rw [ACSpec.equations, Equations.noFreshCollapse, List.all_eq_true]
  intro e he
  rw [List.mem_flatMap] at he
  obtain ⟨d, _, hd⟩ := he
  have := List.all_eq_true.mp (SpineDecl.equations_noFreshCollapse d) e hd
  simpa using this

end AC

namespace RTheory

variable {TSig : GTermSignature}

/-- **The derived hypothesis.**  A rewrite theory modulo AC whose *rules* pass the
syntactic test satisfies the strong freshness law — no assumption, no per-theory proof. -/
theorem rNorm_not_fresh_of_rules (R : RTheory TSig)
    (h : R.rules.noFreshCollapse = true) : NormFuncNotFresh R.rNorm :=
  Normalization.NormFuncNotFresh.of_noFreshCollapse R.cert.toSoundNormalizer
    (by rw [Equations.noFreshCollapse_append, AC.ACSpec.equations_noFreshCollapse, h]; rfl)

/-- The degenerate instance passes the test by computation. -/
example (A : AC.ACSpec TSig) : (RTheory.ofAC A).rules.noFreshCollapse = true := rfl

end RTheory

namespace GTheory

variable {Sig : GProtocolSignature}

/-- **The usable constructor**: for a theory whose rules pass the decidable test, the
`freshSafe` carrier needs no proof argument at all — `by rfl` discharges `h` for any
concrete rule set. -/
def ofRTheoryFreshOfRules (R : RTheory Sig.toGTermSignature)
    (h : R.rules.noFreshCollapse = true) : GTheory Sig :=
  ofRTheoryFresh R (R.rNorm_not_fresh_of_rules h)

theorem ofRTheoryFreshOfRules_freshSafe (R : RTheory Sig.toGTermSignature)
    (h : R.rules.noFreshCollapse = true) : (ofRTheoryFreshOfRules R h).freshSafe = true := rfl

theorem ofRTheoryFreshOfRules_normTerm (R : RTheory Sig.toGTermSignature)
    (h : R.rules.noFreshCollapse = true) :
    (ofRTheoryFreshOfRules R h).normTerm = (ofRTheory R).normTerm := rfl

/-- Tripwire for the derived version: pure AC, test discharged by `rfl`. -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheoryFreshOfRules (RTheory.ofAC A) rfl).normTerm = (ofACSpec A).normTerm := rfl

end GTheory

/-! ### Sharpness: the test rejects exactly the collapse rules it must

A destructor rule's right-hand side is an argument *variable*, so a nonempty
`DestructorRules` never passes — correctly, since `extract(sign(~n, k))` normalizes to a
fresh atom. -/

namespace DestructorRules

variable {TSig : GTermSignature}

theorem noFreshCollapse_eq_false (D : DestructorRules TSig) {r : GRewriteRule TSig}
    (hr : r ∈ D.rules) : D.equations.noFreshCollapse = false := by
  obtain ⟨x, hx, _⟩ := D.rhs_eq hr
  by_contra hcon
  rw [Bool.not_eq_false] at hcon
  obtain ⟨-, hrhs⟩ := Equations.noFreshCollapse_mem hcon (D.mem_equations hr)
  rw [hx] at hrhs
  simp [GTermPattern.neverFresh] at hrhs

end DestructorRules

/-! ### The case the migration is for: AC builtins and no user equations

A frontend model's theory is `R.withDestructors D` — the builtin's rules together with the
model's own destructor equations.  The test is `List.all`, so it splits over the two, and a
model that declares **no equations of its own** over an AC builtin passes by `rfl`. -/

section NoUserEquations

variable {TSig : GTermSignature}

/-- No destructor rules: the model declares no equations of its own. -/
def DestructorRules.empty (TSig : GTermSignature) : DestructorRules TSig where
  rules := []
  rhs_var := by simp
  heads_nodup := List.Pairwise.nil

@[simp] theorem DestructorRules.empty_equations :
    (DestructorRules.empty TSig).equations = ([] : Equations TSig) := rfl

theorem DestructorRules.empty_disjointFrom (R : RTheory TSig) :
    (DestructorRules.empty TSig).DisjointFrom R where
  head_opaque := by simp [DestructorRules.empty]
  args_constructor := by simp [DestructorRules.empty]

/-- The test splits over the two layers of the combination. -/
theorem RTheory.withDestructors_noFreshCollapse (R : RTheory TSig) (D : DestructorRules TSig)
    (hc : R.Composable) (hd : D.DisjointFrom R) :
    (RTheory.withDestructors R D hc hd).rules.noFreshCollapse
      = (R.rules.noFreshCollapse && D.equations.noFreshCollapse) :=
  Equations.noFreshCollapse_append

end NoUserEquations

namespace GTheory

variable {Sig : GProtocolSignature}

/-- **The carrier a builtins-only model gets**: AC builtins, no user equations, and the
strong freshness law kept — the test is discharged by `rfl`. -/
def acBuiltinsOnly (A : AC.ACSpec Sig.toGTermSignature) : GTheory Sig :=
  ofRTheoryFreshOfRules
    ((RTheory.ofAC A).withDestructors (DestructorRules.empty _) (AC.ofAC_composable A)
      (DestructorRules.empty_disjointFrom _)) rfl

example (A : AC.ACSpec Sig.toGTermSignature) : (acBuiltinsOnly A).freshSafe = true := rfl

/-- …and it is still the AC carrier's normalizer, definitionally. -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (acBuiltinsOnly A).normTerm = (ofACSpec A).normTerm := rfl

end GTheory

/-! Two sanity checks on the test itself, over a concrete signature. -/

section Sanity

private inductive SanityFun where
  | f
  | g
  deriving DecidableEq

private def sigT : GTermSignature where
  FunSym := SanityFun
  funArity := fun _ => 1
  funName := fun _ => "f"
  funSymbols := [.f, .g]

/-- A unit law `f(x, c) = x` is rejected: its right-hand side is a bare metavariable. -/
example : Equations.noFreshCollapse
    ([(GTermPattern.func (TSig := sigT) SanityFun.f [.metaVar ⟨0⟩, .concrete (.const "c")],
      GTermPattern.metaVar ⟨0⟩)] : Equations sigT) = false := rfl

/-- A shape-preserving rule `f(x) = g(x)` is accepted. -/
example : Equations.noFreshCollapse
    ([(GTermPattern.func (TSig := sigT) SanityFun.f [.metaVar ⟨0⟩],
      GTermPattern.func SanityFun.g [.metaVar ⟨0⟩])] : Equations sigT) = true := rfl

end Sanity

/-! The test is not vacuous on a shipped theory either: xor's unit and nilpotence rules fail
it (`TamaleanTheories/Xor/Theory.lean`). -/

end TamaleanCore

/-! ## Axioms -/
