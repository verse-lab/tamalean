import TamaleanCore.RTheory
import TamaleanCore.ACComposable
import TamaleanCore.ConstructorLaws
import TamaleanCore.AtomicSources
import TamaleanTheories.Xor.Theory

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

/-! ### Sharpness on a real theory

Not vacuous: xor's unit and nilpotence rules are rejected by the test, so `xorTheory`
keeps the weak law and `GTheory.ofRTheory` — exactly as today.  (On integration this
check belongs in `TamaleanTheories/Xor/Theory.lean`, not in `TamaleanCore`; it is here
only to exercise the test against a shipped theory.) -/

section RealTheory

open TamaleanTheories.Xor

example {TSig : GTermSignature} (xr zr : TSig.FunSym) :
    (xorTheory xr zr).rules.noFreshCollapse = false := rfl

end RealTheory

end TamaleanCore

/-! ## Axioms -/


/-! # Part 3 — the freshness law a destructor carrier *does* satisfy

`GTheory.FreshSafe` ("a function application never normalizes to a fresh atom") is
genuinely false once a model's `equations:` are folded into the carrier:
`normTerm (sdec (senc ~n k) k) = ~n`.  So `GTheory.ofRTheory` sets `freshSafe := false`
and every consumer written as `GTheory.freshSafe_of_flag _ rfl` stops elaborating.

The law survives **at every constructor head**, which is all the attacker's construction
rules ever use: `AttackerRules.kuApplyRules` is generated only for symbols with
`Sig.isDestructor f = false` (`Attacker.lean:154`), and a step's own `valid` certificate
re-derives that from its `constructorOnly` conjunct.  So the whole `FreshSafe` hypothesis
of the `KU` source analysis can be replaced by the weaker

    ∀ f, Sig.isDestructor f = false → ∀ args, ¬ (normTerm (.func f args)).IsFresh

with *no* side condition at the call site, and no reachability argument: the
destructor-freeness that `DestructorFree.lean` supplies is not even needed, because the
head alone decides the branch.

Two carriers discharge it:

* a `ConstructorStructural` carrier (`GTheory.ofRTheoryCS`, MinimalPSK) — normalization is
  argument-wise at a constructor head, so the normal form is still headed by that symbol;
* `GTheory.ofRTheory (R.withDestructors D)` over a base whose `top` is never fresh (pure
  AC / the tower fragment, i.e. the signed-DH model) — at a head carrying no destructor
  rule `destrTop` *is* the base's `top`.

Nothing here helps a base with a collapsing constructor law (`exp(x, one) = x`,
`x ⊕ 0 = x`): there `KU(~n)` really can be concluded by a construction step, and the
one-disjunct source lemma is false, not merely unproved.  Use
`AtomicSources.honestFresh_KU_source_KD_or_super` for those. -/

namespace TamaleanCore

open TamaleanCore.Normalization

/-! ## §1 The predicate and its two providers -/

/-- **The strong freshness law, restricted to constructor heads.**  Weaker than
`GTheory.FreshSafe`, and strong enough for every `kuApply` rule-out. -/
def GTheory.FreshSafeOnConstructors {Sig : GProtocolSignature} (T : GTheory Sig) : Prop :=
  ∀ f : Sig.FunSym, Sig.isDestructor f = false →
    ∀ args : List Sig.GTerm, ¬ (T.normTerm (.func f args)).IsFresh

namespace GTheory

variable {Sig : GProtocolSignature}

/-- The unconditional law implies the conditional one. -/
theorem FreshSafe.freshSafeOnConstructors {T : GTheory Sig} (h : T.FreshSafe) :
    T.FreshSafeOnConstructors := fun f _ args => h f args

/-- **The conditional law from `ConstructorStructural`.**  At a non-destructor head the
normal form is that same head applied to the normalized arguments, which is not an atom. -/
theorem ConstructorStructural.freshSafeOnConstructors {T : GTheory Sig}
    (h : T.ConstructorStructural) : T.FreshSafeOnConstructors := by
  intro f hf args
  rw [h.argwise f hf args]
  simp [GTerm.IsFresh]

/-- The same law in the `constructorOnly` spelling of the task: a destructor-free
application never normalizes to a fresh atom.  (The arguments play no part — only the
head does — so this is strictly weaker than
`ConstructorStructural.freshSafeOnConstructors`.) -/
theorem ConstructorStructural.normFunc_not_fresh_of_constructorOnly {T : GTheory Sig}
    (h : T.ConstructorStructural) (f : Sig.FunSym) (args : List Sig.GTerm)
    (hco : (GTerm.func f args).constructorOnly = true) :
    ¬ (T.normTerm (.func f args)).IsFresh := by
  rw [GTerm.constructorOnly_func, Bool.and_eq_true] at hco
  exact h.freshSafeOnConstructors f (by simpa using hco.1) args

/-- …and its `GTerm.DestructorFree` spelling. -/
theorem ConstructorStructural.normFunc_not_fresh_of_destructorFree {T : GTheory Sig}
    (h : T.ConstructorStructural) {f : Sig.FunSym} {args : List Sig.GTerm}
    (hdf : (GTerm.func f args : Sig.GTerm).DestructorFree) :
    ¬ (T.normTerm (.func f args)).IsFresh :=
  h.normFunc_not_fresh_of_constructorOnly f args hdf

/-- **The conditional law for a rewrite carrier**, read off the normalizing constructor:
`norm top` applies `top` at the head, so it is enough that `top` is never fresh there. -/
theorem ofRTheory_freshSafeOnConstructors (R : RTheory Sig.toGTermSignature)
    (h : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      ∀ args : List Sig.GTerm, ¬ (R.top f args).IsFresh) :
    (GTheory.ofRTheory R).FreshSafeOnConstructors := by
  intro f hf args
  show ¬ ((norm R.top) (.func f args)).IsFresh
  rw [norm_func]
  exact h f hf _

end GTheory

/-! ## §2 The destructor-layer carrier

At a head carrying no destructor rule, `destrTop R D` *is* `R.top`
(`destrTop_of_none`), so the base theory's freshness law transfers verbatim. -/

namespace GTheory

variable {Sig : GProtocolSignature}

/-- **The migration target.**  Folding a model's destructor equations into a base theory
keeps the constructor-head freshness law, provided the base has it and no *constructor*
carries a destructor rule — one `decide` per model. -/
theorem withDestructors_freshSafeOnConstructors
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hbase : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      ∀ args : List Sig.GTerm, ¬ (R.top f args).IsFresh)
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).FreshSafeOnConstructors :=
  GTheory.ofRTheory_freshSafeOnConstructors _ fun f hf args => by
    show ¬ (destrTop R D f args).IsFresh
    rw [destrTop_of_none R D (hnone f hf)]
    exact hbase f hf args

/-- **The instance the signed-DH model is**: an AC base (pure AC or the tower fragment)
with the model's own destructor equations layered on top.  `AC.acTop_not_fresh` gives the
base law at *every* head, so only the `decide`-able `hnone` is left. -/
theorem withDestructors_ofAC_freshSafeOnConstructors
    (A : AC.ACSpec Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : (RTheory.ofAC A).Composable) (hd : D.DisjointFrom (RTheory.ofAC A))
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    (GTheory.ofRTheory
      (RTheory.withDestructors (RTheory.ofAC A) D hc hd)).FreshSafeOnConstructors :=
  withDestructors_freshSafeOnConstructors _ _ _ _
    (fun f _ args => AC.acTop_not_fresh A f args) hnone

end GTheory

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

/-- The registry-level phrasing for a model whose carrier is "an AC builtin plus the
model's own `equations:`".  `hT` is `rfl` for a frontend-generated model. -/
theorem freshSafeOnConstructors_of_ofAC_destructors {registry : GRuleRegistry Sig}
    {A : AC.ACSpec Sig.toGTermSignature} {D : DestructorRules Sig.toGTermSignature}
    {hc : (RTheory.ofAC A).Composable} {hd : D.DisjointFrom (RTheory.ofAC A)}
    (hT : registry.theory
      = GTheory.ofRTheory (RTheory.withDestructors (RTheory.ofAC A) D hc hd))
    (hnone : ∀ f : Sig.FunSym, Sig.isDestructor f = false → D.ruleFor f = none) :
    registry.theory.FreshSafeOnConstructors :=
  hT ▸ GTheory.withDestructors_ofAC_freshSafeOnConstructors A D hc hd hnone

/-- `FreshSafeOnConstructors` of the registry theory transfers to every step of a valid
trace — the twin of `GRuleRegistry.step_freshSafe`. -/
theorem step_freshSafeOnConstructors {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} (hi : i < dt.length) (h : registry.theory.FreshSafeOnConstructors) :
    (dt[i]'hi).theory.FreshSafeOnConstructors := by
  rw [registry.step_theory htr hi]; exact h

end GRuleRegistry

end TamaleanCore

/-! ## §3 The `kuApply` rule-out without `FreshSafe`

`AttackerRules.kuApply_not_producer` asks for `FreshSafe` because it has to exclude a
fresh conclusion of `KU (normTerm (f x₁ … xₙ))`.  But the step carries its own
`GLawfulProtocolRule.valid` certificate, whose `constructorOnly` conjunct says precisely
that `f` is **not** a destructor — so `FreshSafeOnConstructors` suffices, with no extra
hypothesis at the call site. -/

namespace TamaleanCore.AttackerRules

open TamaleanCore

variable {Sig : GProtocolSignature}

/-- The `constructorOnly` conjunct of a `kuApply` rule's validity *is* "the head is a
constructor". -/
theorem kuApplyRule_not_destructor {f : Sig.FunSym}
    (h : (AttackerRules.kuApplyRule Sig f).constructorOnly = true) :
    Sig.isDestructor f = false := by
  simp only [GProtocolRule.constructorOnly, AttackerRules.kuApplyRule, List.all_map,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Function.comp_def,
    GFactPattern.constructorOnly_KU, GTermPattern.constructorOnly_func,
    GTermPattern.constructorOnly_metaVar, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  simpa using h

/-- **Every `kuApply` step in a lawful registry applies a constructor.**  No hypothesis
beyond the step's own validity certificate: `kuApplyRules` is generated only for symbols
the signature does not declare a destructor, and `valid` re-derives that. -/
theorem kuApply_head_not_destructor {f : Sig.FunSym} {step : GStep Sig}
    (hku : step.lawfulRule.rule = AttackerRules.kuApplyRule Sig f) :
    Sig.isDestructor f = false :=
  kuApplyRule_not_destructor
    (hku ▸ GProtocolRule.constructorOnly_of_valid step.lawfulRule.valid)

/-- **`kuApply` rule-out under the conditional freshness law.**  Same statement as
`AttackerRules.kuApply_not_producer`, with `FreshSafe` weakened to
`FreshSafeOnConstructors`. -/
theorem kuApply_not_producer_of_constructors {f : Sig.FunSym} {dt : GDetailedTrace Sig}
    {p : Nat} (hp : p < dt.length)
    (hku : (dt[p]'hp).lawfulRule.rule = AttackerRules.kuApplyRule Sig f)
    (hfs : (dt[p]'hp).theory.FreshSafeOnConstructors)
    {s : Sig.GTerm} (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) (hfresh : s.IsFresh) :
    False := by
  have hf := kuApply_head_not_destructor hku
  rw [GStep.conclusion, hku] at hconcl
  simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
    GFact.mapTerms, GFactPattern.eval, GTermPattern.eval_func] at hconcl
  have hs := GFact.KU.injEq .. ▸ hconcl
  rw [hs] at hfresh
  exact hfs f hf _ hfresh

end TamaleanCore.AttackerRules

/-! ## §4 The atomic `KU` source analysis without `FreshSafe`

Verbatim copies of `AtomicSources.honestFresh_KU_source_KD`,
`AtomicSources.honestFreshKURefined`, `AtomicSources.honestFreshKUSources`,
`AtomicSources.honestFreshKUAliasedRefined` and
`AtomicSources.honestFreshKUAliasedSources`, with the single hypothesis
`registry.theory.FreshSafe` weakened to `registry.theory.FreshSafeOnConstructors`.  It is
the *only* place the strong law was used: `pub` is excluded by its `isConst` side
condition and `gen_fresh` by freshness uniqueness, neither of which mentions the theory.

The default value of the new hypothesis covers a `constructorStructural` carrier
(`GTheory.ofRTheoryCS`, i.e. every frontend model with no equational builtin), so those
models need no argument at all; a model over an AC builtin passes
`GRuleRegistry.freshSafeOnConstructors_of_ofAC_destructors rfl (by decide)`. -/

namespace TamaleanCore.AtomicSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-- **The atomic `KU` source, under the constructor-head freshness law.**  For an honestly
consumed fresh atom the only immediate source of construction knowledge is the `KD → KU`
coercion. -/
theorem honestFresh_KU_source_KD_of_constructors {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    ReachableFactBefore registry dt i (GFact.KD t) := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  have hKUNorm : registry.theory.normFact (GFact.KU t) = GFact.KU t := by
    rcases hKU with hlinear | hpersistent
    · exact hstateNorm.1 _ hlinear
    · exact hstateNorm.2 _ hpersistent
  have htNorm : registry.theory.normTerm t = t := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms] using hKUNorm
  have hfresh : t.IsFresh := HonestFreshUse.isFresh hstd.1 htr huse
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  rcases ku_producer_classification hstd hrule hconcl with
      hcoerce | hpub | hgenFresh | ⟨f, hku⟩
  · -- coerce: the `KD` fact was a premise, hence available in the reachable pre-state
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : (dt[p]'hp).theory.normTerm
        ((dt[p]'hp).valuation ⟨0⟩) = t := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : t = (dt[p]'hp).theory.normTerm
          ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD t ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]; simp [AttackerRules.coerce]
      · simp [GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms,
          AttackerRules.x, AttackerRules.x_id, ht]
    exact ⟨p, hpi, state0, hpre0, by
      simpa [registry.theory.normFact_eq, GFact.mapTerms, htNorm] using
        htrans.premise_avail _ hKDPrem⟩
  · exact (AttackerRules.pub_not_producer hp hpub hconcl hside hfresh).elim
  · obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
    exact (AttackerRules.genFresh_not_producer hwf htr hfu hp hq hgenFresh hconcl
      hqcons hqnotGenFresh).elim
  · exact (AttackerRules.kuApply_not_producer_of_constructors hp hku
      (registry.step_freshSafeOnConstructors htr hp hfs) hconcl hfresh).elim

/-- The derived refinement for an atomic `KU` query, under the conditional law. -/
def honestFreshKURefined_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafeOnConstructors) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAlternatives t
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    simp only [honestFreshKUAlternatives] at hcases
    cases hslot : honestFreshSlot? t ctx with
    | none => rw [hslot] at hcases; simp at hcases
    | some freshSlot =>
        rw [hslot] at hcases
        simp only [Option.some.injEq] at hcases
        subst cases
        obtain ⟨tv, iv, henv⟩ := hreal
        obtain ⟨state, hpre, hKU⟩ := henv _ hknow
        have huse := honestFreshUse_of_slot henv hslot
        have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
          simpa [GFactPattern.evalT, registry.theory.normFact_eq,
            GFactPattern.eval, GFact.mapTerms] using hKU
        have hKD := honestFresh_KU_source_KD_of_constructors hstd hwf htr hfu hpre huse
          hKU' hfs
        refine ⟨{ description := "honest fresh value learned via KD",
                  ingredientFacts := [.KD t] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
          (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKD

/-- **The plug-in refinement**, under the conditional law. -/
def honestFreshKUSources_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefined_of_constructors registry hstd hwf hfs t) }

/-- The alias-aware refinement for an atomic `KU` query, under the conditional law. -/
def honestFreshKUAliasedRefined_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafeOnConstructors) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAliasedAlternatives inj t
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    simp only [honestFreshKUAliasedAlternatives] at hcases
    cases hslot : honestFreshSlotAliased? inj t ctx with
    | none => rw [hslot] at hcases; simp at hcases
    | some freshSlot =>
        rw [hslot] at hcases
        simp only [Option.some.injEq] at hcases
        subst cases
        obtain ⟨tv, iv, henv⟩ := hreal
        obtain ⟨state, hpre, hKU⟩ := henv _ hknow
        have huse := honestFreshUseAliased_of_slot hinj henv hslot
        have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
          simpa [GFactPattern.evalT, registry.theory.normFact_eq,
            GFactPattern.eval, GFact.mapTerms] using hKU
        have hKD := honestFresh_KU_source_KD_of_constructors hstd hwf htr hfu hpre huse
          hKU' hfs
        refine ⟨{ description := "honest fresh value learned via KD",
                  ingredientFacts := [.KD t] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
          (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKD

/-- **The alias-aware plug-in refinement**, under the conditional law. -/
def honestFreshKUAliasedSources_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with
      refined :=
        some (honestFreshKUAliasedRefined_of_constructors registry hstd hwf hfs inj hinj t) }

end TamaleanCore.AtomicSources
