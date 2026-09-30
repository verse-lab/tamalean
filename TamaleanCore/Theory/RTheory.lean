import TamaleanCore.Theory.ACNormalizeSpec
import TamaleanCore.Theory.ClashGated
import TamaleanCore.Theory.Theory

/-!
# Rewriting modulo AC: the upper layer of `E = R ⊎ AC`

Tamarin splits an equational theory into a convergent rewrite system `R` and an AC part
that `R` is taken modulo.  Here the certified AC engine (`ACNormalize*`) is the **lower**
layer; an `RTheory` is the **upper** one: a single bottom-up normalizing constructor
`top` for the whole theory `ac.equations ++ rules`, certified against the
`Normalization.NormalizerCert` specification, whose normal forms are *already AC-normal*
(`acNormal` — "only AC reaches the solver").

There is deliberately no rewrite-to-fixpoint loop and no AC unification (plan decision
D4): at each node the normal form is a function of the already-normal children, and the
kernel never unifies.

What a theory has to supply beyond `NormalizerCert`:

* `fresh_occurs` — the **weak** freshness law.  Unit and nilpotence laws genuinely break
  the strong one (`x ⊕ 0 = x` at `x := ~n`), so `GTheory.ofRTheory` sets
  `freshSafe := false`;
* `gated` — which heads keep their shape, and which are argument-wise, under `norm top`,
  so the checker's clash test is sound (`ClashGated.lean`).

`RTheory.ofAC A` is the degenerate instance (no rules) and `GTheory.ofRTheory` of it
has definitionally the same `normTerm` as `GTheory.ofACSpec A`.
-/

namespace TamaleanCore

open TamaleanCore.Normalization

/-- **A rewrite theory modulo AC.**  One bottom-up normalizing constructor `top`,
certified good for the AC equations together with the rules, whose normal forms are
AC-normal, which never invents a fresh name, and whose clash gates are sound. -/
structure RTheory (TSig : GTermSignature) where
  /-- the AC layer the rules are taken modulo -/
  ac : AC.ACSpec TSig
  /-- the non-AC equations (the rewrite rules, read as equations) -/
  rules : Equations TSig
  /-- the normalizing constructor for the whole theory -/
  top : NormConstructor TSig
  /-- `top` is a good normalizing constructor for `ac.equations ++ rules` -/
  cert : NormalizerCert (ac.equations ++ rules) top
  /-- the weak freshness law -/
  fresh_occurs : NormFreshOccurs (norm top)
  /-- normal forms are already AC-normal: only AC reaches the solver -/
  acNormal : ∀ t, norm (AC.acTop ac) (norm top t) = norm top t
  /-- heads at which normalization is argument-wise -/
  isOpaque : TSig.FunSym → Bool
  /-- heads at which normalization keeps the head symbol and arity -/
  shapeSafe : TSig.FunSym → Bool
  /-- the gates are sound for `norm top` -/
  gated : GTermPattern.GatedShape (norm top) isOpaque shapeSafe
  /-- whether the alien-head law is known: a symbol of the theory yields an opaque-headed
  result only by exposing a subterm of an argument -/
  alienHead : Bool := false
  alienHead_sound : alienHead = true → NormOpaqueOccurs (norm top) (fun f => !isOpaque f) := by
    intro h
    simp at h

namespace RTheory

variable {TSig : GTermSignature}

/-- The theory's normalizer. -/
def rNorm (R : RTheory TSig) : GTerm TSig → GTerm TSig := norm R.top

/-- The whole theory: AC equations and rules. -/
def equations (R : RTheory TSig) : Equations TSig := R.ac.equations ++ R.rules

theorem rNorm_idempotent (R : RTheory TSig) (t : GTerm TSig) :
    R.rNorm (R.rNorm t) = R.rNorm t :=
  norm_idempotent R.cert.toSoundNormalizer t

/-- **The payoff.**  Equal normal forms is equality modulo the whole theory. -/
theorem rNorm_isNormalizingFor (R : RTheory TSig) :
    IsNormalizingFor R.equations R.rNorm :=
  isNormalizingFor R.cert

/-- Normal forms are fixed points of the AC normalizer. -/
theorem rNorm_ac (R : RTheory TSig) (t : GTerm TSig) :
    AC.acNorm R.ac (R.rNorm t) = R.rNorm t :=
  R.acNormal t

theorem rNorm_func_congr (R : RTheory TSig) (f : TSig.FunSym) (as bs : List (GTerm TSig))
    (h : as.map R.rNorm = bs.map R.rNorm) : R.rNorm (.func f as) = R.rNorm (.func f bs) :=
  norm_func_congr R.top f as bs h

/-- **The degenerate instance**: pure AC, no rules.  Its normalizer is `AC.acNorm A`. -/
def ofAC (A : AC.ACSpec TSig) : RTheory TSig where
  ac := A
  rules := []
  top := AC.acTop A
  cert := by rw [List.append_nil]; exact AC.acTop_cert A
  fresh_occurs := .of_not_fresh (AC.acNorm_not_fresh A)
  acNormal := AC.acNorm_idempotent A
  isOpaque := fun f => (A.declFor f).isNone
  shapeSafe := fun _ => true
  gated := AC.acGatedShape A

theorem ofAC_rNorm (A : AC.ACSpec TSig) : (ofAC A).rNorm = AC.acNorm A := rfl

end RTheory

namespace GTheory

variable {Sig : GProtocolSignature}

/-- **A rewrite theory modulo AC as a theory carrier.**  `freshSafe := false`: a theory
with rules (unit, nilpotence, destructors) only satisfies the weak freshness law.  The
clash test is the gated one, with the theory's own gates. -/
def ofRTheory (R : RTheory Sig.toGTermSignature) : GTheory Sig where
  normTerm := R.rNorm
  normFact := GFact.mapTerms R.rNorm
  normAction := GAction.mapTerms R.rNorm
  normTerm_idempotent := R.rNorm_idempotent
  normFreshOccurs := R.fresh_occurs
  freshSafe := false
  normFunc_congr := R.rNorm_func_congr
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  argwise := R.isOpaque
  argwise_sound := R.gated.argwise
  clashTerm := GTermPattern.clashGated R.rNorm R.isOpaque R.shapeSafe
  clashTerm_sound := GTermPattern.clashGated_sound R.gated
  openSubst := Normalization.Equations.freshFree R.equations
  openSubst_sound := fun h =>
    Normalization.IsNormalizingFor.freshSubstStable R.rNorm_isNormalizingFor h
  openAtoms_sound := fun _ =>
    ⟨fun n => by simp [RTheory.rNorm], fun c => by simp [RTheory.rNorm]⟩
  alienOpaque := fun f => !R.alienHead || R.isOpaque f
  alienOpaque_sound := by
    intro f args hf g bs h hg
    cases hA : R.alienHead
    · simp [hA] at hf
    · simp only [hA, Bool.not_true, Bool.false_or] at hf hg
      exact R.alienHead_sound hA f args hf g bs h hg

theorem ofRTheory_freshSafe (R : RTheory Sig.toGTermSignature) :
    (ofRTheory R).freshSafe = false := rfl

/-- The carrier represents precisely the equation closure of the whole theory. -/
theorem ofRTheory_termEq_iff (R : RTheory Sig.toGTermSignature) (s t : Sig.GTerm) :
    (ofRTheory R).TermEq s t ↔ Normalization.EquationalEq R.equations s t :=
  (R.rNorm_isNormalizingFor s t).symm

/-- **Tripwire**: with no rules, the rewrite layer is the AC carrier — definitionally. -/
theorem ofRTheory_ofAC_normTerm (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheory (RTheory.ofAC A)).normTerm = (ofACSpec A).normTerm := rfl

end GTheory

end TamaleanCore
