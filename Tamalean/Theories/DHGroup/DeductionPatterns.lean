import Tamalean.Theories.DHGroup.DeductionClosure

/-!
# Normal deduction under Diffie–Hellman: the tests on patterns

The forbidden patterns of normal deduction (`RedundancyDeductionCriteria.lean`) close a context
in which a step at a symbol of the DH group is one the criterion excludes.  They are generic in
a theory's tests on the patterns of a context (`NormalDeduction.PatternTests`); these are the
DH group's (`DeductionRequirements.patterns`):

* **the rules without an admitted instance** (`neverAdmits`): the deconstruction rules at the
  exponent of `exp` and at both arguments of `mult`, which Tamarin does not have;
* **a `KD` premise that no instance of which is admitted** (`unadmitted`): under `d_exp_0`, a
  pattern whose normal forms are no exponentiation; under `d_inv_0`, one whose normal forms are
  no inverse;
* **a construction that cancels**, by its arguments (`cancels`): `ku_exp` whose base is an
  exponentiation or `DH-neutral`, or whose exponent is `one`; `ku_mult` with an argument `one`;
  `ku_inv` of an inverse or of `one`; and by what it concludes (`cancelsTo`): a normal
  exponentiation is an exponentiation, a normal product a product and a normal inverse an
  inverse, so `ku_mult` concludes neither `DH-neutral` nor `'g'^~x`.

A pattern stands for the normal forms of its instances, and an application of a symbol of the
DH group to open terms may normalize to anything: `mult(?a, ?b)` to an exponentiation (at
`?b = one`), `inv(?a)` to one (at `?a = inv('g'^~x)`), `exp(?b, ?k)` to an inverse.  So the
tests read what is the same under every valuation (`patternShape`): a term the context sorts, an
application of a constructor outside the theory or a closed term, whose normal form is off the
theory's layer; an exponentiation or an inverse of such terms, which is its own normal form;
and the two constants.  Under `d_inv_0` they also read the base of a tower of exponentiations
(`towerBase`): the normal form of `exp(exp(c, x), k)` is `c` or an exponentiation of `c`
(`tower_normal`), so no inverse when `c` is off the layer.  This is what ends a chain that goes
through `d_exp_0` once: no `d_inv_0` follows on `('g'^~x)^?k`.
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization
open Tamalean.Theories.DHMonoid (expTop expTop_one expTop_exp expTop_other)

variable {Sig : GProtocolSignature}

/-! ## What the normal forms of a pattern's instances are -/

/-- **What the normal form of every instance of a pattern is known to be**: a term off the
theory's layer (a fresh name, a constant, an application of a constructor outside the theory),
an exponentiation, an inverse, `one`, `DH-neutral`, or nothing. -/
inductive PatternShape where
  | offLayer | exp | inv | one | neutral | unknown
  deriving DecidableEq

namespace PatternShape

/-- A shape of terms that are no exponentiation. -/
def noExp : PatternShape → Bool
  | .offLayer | .inv | .one | .neutral => true
  | _ => false

/-- A shape of terms that are no inverse. -/
def noInv : PatternShape → Bool
  | .offLayer | .exp | .one | .neutral => true
  | _ => false

/-- A shape of terms that are no product: every shape that says something. -/
def noMult : PatternShape → Bool
  | .unknown => false
  | _ => true

/-- What a shape says of a term. -/
def Holds (S : Symbols Sig.toGTermSignature) (inT : Sig.FunSym → Bool) :
    PatternShape → Sig.GTerm → Prop
  | .offLayer, t => onLayer inT t = false
  | .exp, t => isExp S t = true
  | .inv, t => isInv S t = true
  | .one, t => t = .func S.one []
  | .neutral, t => t = .func S.neutral []
  | .unknown, _ => True

end PatternShape

section Shapes

variable (S : Symbols Sig.toGTermSignature) (inT : Sig.FunSym → Bool) (T : GTheory Sig)

/-- The shape of a closed normal form. -/
def termShape (t : Sig.GTerm) : PatternShape :=
  if isExp S t then .exp else if isInv S t then .inv
  else if t = .func S.one [] then .one else if t = .func S.neutral [] then .neutral
  else .unknown

/-- **The shape of a pattern**, with the test `sorted` of the terms a context sorts: off the
layer where normal construction's test says so (`offLayerPattern`); the shape of a closed term's
normal form; an exponentiation or an inverse of patterns off the layer, which nothing rewrites;
the two constants.  Any other application of a symbol of the DH group may normalize to
anything. -/
def patternShape (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) : PatternShape :=
  if offLayerPattern inT T sorted p then .offLayer
  else match p with
    | .concrete t => termShape S (T.normTerm t)
    | .func g [b, x] =>
        if decide (g = S.exp) && offLayerPattern inT T sorted b && offLayerPattern inT T sorted x
        then .exp else .unknown
    | .func g [a] =>
        if decide (g = S.inv) && offLayerPattern inT T sorted a then .inv else .unknown
    | .func g [] =>
        if g = S.one then .one else if g = S.neutral then .neutral else .unknown
    | _ => .unknown

/-- **The base under the exponentiations at the root of a pattern**: `c` for
`exp(exp(c, x), k)`. -/
def towerBase : Sig.GTermPattern → Sig.GTermPattern
  | .func g [b, x] => if g = S.exp then towerBase b else .func g [b, x]
  | p => p

/-! ## The tests -/

/-- **The deconstruction rule of `g` at position `i` has no admitted instance**: every rule but
the one at the base of `exp` and the one at `inv`. -/
def neverAdmits (g : Sig.FunSym) (i : Nat) : Bool :=
  !(i == 0 && (decide (g = S.exp) || decide (g = S.inv)))

/-- **No instance of the pattern is admitted as the `KD` premise of `d_g_i`**: under `d_exp_0`
its normal forms are no exponentiation; under `d_inv_0` they are no inverse, by their shape or
because the pattern is a tower of exponentiations over a base off the layer. -/
def unadmitted (g : Sig.FunSym) (i : Nat) (sorted : Sig.GTermPattern → Bool)
    (p : Sig.GTermPattern) : Bool :=
  i == 0 &&
    ((decide (g = S.exp) && (patternShape S inT T sorted p).noExp) ||
      (decide (g = S.inv) && ((patternShape S inT T sorted p).noInv ||
        offLayerPattern inT T sorted (towerBase S p))))

/-- **No instance of the application of `g` to the patterns is a normal application**: an
exponentiation of an exponentiation or of `DH-neutral`, or to the exponent `one`; a product with
`one`; an inverse of an inverse or of `one`. -/
def cancels (g : Sig.FunSym) (sorted : Sig.GTermPattern → Bool) (ps : List Sig.GTermPattern) :
    Bool :=
  match ps with
  | [a, b] =>
      if g = S.exp then
        decide (patternShape S inT T sorted a = .exp) ||
          decide (patternShape S inT T sorted a = .neutral) ||
          decide (patternShape S inT T sorted b = .one)
      else if g = S.mult then
        decide (patternShape S inT T sorted a = .one) ||
          decide (patternShape S inT T sorted b = .one)
      else false
  | [a] =>
      if g = S.inv then
        decide (patternShape S inT T sorted a = .inv) ||
          decide (patternShape S inT T sorted a = .one)
      else false
  | _ => false

/-- **No instance of the pattern is the normal form of a normal application of `g`**: a normal
exponentiation is an exponentiation, a normal product a product, a normal inverse an inverse,
and the pattern's normal forms are none. -/
def cancelsTo (g : Sig.FunSym) (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    Bool :=
  if g = S.exp then (patternShape S inT T sorted p).noExp
  else if g = S.mult then (patternShape S inT T sorted p).noMult
  else if g = S.inv then (patternShape S inT T sorted p).noInv
  else false

end Shapes

/-! ## What a shape says -/

section Sound

variable {S : Symbols Sig.toGTermSignature} {inT : Sig.FunSym → Bool}

theorem isExp_of_offLayer (hok : SymbolsOk S inT) {t : Sig.GTerm} (h : onLayer inT t = false) :
    isExp S t = false := by
  rw [Bool.eq_false_iff]
  intro he
  obtain ⟨b, x, rfl⟩ := isExp_iff.mp he
  simp [onLayer, hok.exp] at h

theorem isInv_of_offLayer (hok : SymbolsOk S inT) {t : Sig.GTerm} (h : onLayer inT t = false) :
    isInv S t = false := by
  rw [Bool.eq_false_iff]
  intro he
  obtain ⟨a, rfl⟩ := isInv_iff.mp he
  simp [onLayer, hok.inv] at h

theorem isExp_of_isInv {t : Sig.GTerm} (h : isInv S t = true) : isExp S t = false := by
  obtain ⟨a, rfl⟩ := isInv_iff.mp h
  rfl

theorem isInv_of_isExp {t : Sig.GTerm} (h : isExp S t = true) : isInv S t = false := by
  obtain ⟨b, x, rfl⟩ := isExp_iff.mp h
  rfl

/-- A term of a shape without exponentiations is none. -/
theorem PatternShape.isExp_of_noExp (hok : SymbolsOk S inT) {sh : PatternShape} {t : Sig.GTerm}
    (h : sh.Holds S inT t) (hn : sh.noExp = true) : isExp S t = false := by
  cases sh with
  | offLayer => exact isExp_of_offLayer hok h
  | inv => exact isExp_of_isInv h
  | one => rw [show t = _ from h]; rfl
  | neutral => rw [show t = _ from h]; rfl
  | exp => cases hn
  | unknown => cases hn

/-- A term of a shape without inverses is none. -/
theorem PatternShape.isInv_of_noInv (hok : SymbolsOk S inT) {sh : PatternShape} {t : Sig.GTerm}
    (h : sh.Holds S inT t) (hn : sh.noInv = true) : isInv S t = false := by
  cases sh with
  | offLayer => exact isInv_of_offLayer hok h
  | exp => exact isInv_of_isExp h
  | one => rw [show t = _ from h]; rfl
  | neutral => rw [show t = _ from h]; rfl
  | inv => cases hn
  | unknown => cases hn

/-- A term of a shape that says something is no product. -/
theorem PatternShape.not_isApp_of_noMult (hok : SymbolsOk S inT) {sh : PatternShape}
    {t : Sig.GTerm} (h : sh.Holds S inT t) (hn : sh.noMult = true) : ¬ Spine.IsApp S.mult t := by
  rintro ⟨a, b, rfl⟩
  cases sh with
  | offLayer => simp [PatternShape.Holds, onLayer, hok.mult] at h
  | exp =>
      obtain ⟨u, v, huv⟩ := isExp_iff.mp h
      simp only [GTerm.func.injEq] at huv
      exact S.exp_ne_mult huv.1.symm
  | inv =>
      obtain ⟨u, hu⟩ := isInv_iff.mp h
      simp at hu
  | one => simp [PatternShape.Holds] at h
  | neutral => simp [PatternShape.Holds] at h
  | unknown => cases hn

theorem termShape_holds (t : Sig.GTerm) : (termShape S t).Holds S inT t := by
  unfold termShape
  split_ifs with h₁ h₂ h₃ h₄
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · trivial

end Sound

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S) {tv : Sig.TermValuation}
  {sorted : Sig.GTermPattern → Bool}
  (hsorted : ∀ q, sorted q = true → (registry.theory.normTerm (q.eval tv)).IsFresh ∨
    (registry.theory.normTerm (q.eval tv)).IsConst)
include C hsorted

/-- A pattern off the layer is valued off the layer. -/
theorem offLayer_sound {p : Sig.GTermPattern}
    (h : offLayerPattern C.normal.inT registry.theory sorted p = true) :
    onLayer C.normal.inT (registry.theory.normTerm (p.eval tv)) = false :=
  offLayerPattern_sound C.normal hsorted h

/-- **The shape of a pattern holds of the normal form of every instance**, under a valuation
that values the sorted terms as fresh names or public constants. -/
theorem patternShape_sound (p : Sig.GTermPattern) :
    (patternShape S C.normal.inT registry.theory sorted p).Holds S C.normal.inT
      (registry.theory.normTerm (p.eval tv)) := by
  unfold patternShape
  split
  · rename_i h
    exact C.offLayer_sound hsorted h
  · split
    · exact termShape_holds _
    · rename_i g b x _
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨rfl, hb⟩, hx⟩ := hc
        have hb' := C.offLayer_sound hsorted hb
        have hx' := C.offLayer_sound hsorted hx
        show isExp S (registry.theory.normTerm ((GTermPattern.func S.exp [b, x]).eval tv)) = true
        rw [GTermPattern.eval_func]
        simp only [List.map_cons, List.map_nil]
        rw [C.dh.exp_eq, expTop_other]
        · simp [isExp]
        · rintro h
          rw [h] at hx'
          simp [onLayer, C.ok.one] at hx'
        · rintro h
          rw [h] at hb'
          simp [onLayer, C.ok.neutral] at hb'
        · rintro ⟨u, v, h⟩
          rw [h] at hb'
          simp [onLayer, C.ok.exp] at hb'
      · trivial
    · rename_i g a _
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, ha⟩ := hc
        have ha' := C.offLayer_sound hsorted ha
        show isInv S (registry.theory.normTerm ((GTermPattern.func S.inv [a]).eval tv)) = true
        rw [GTermPattern.eval_func]
        simp only [List.map_cons, List.map_nil]
        have hatom : IsGAtom S.mult S.inv S.one (registry.theory.normTerm (a.eval tv)) := by
          refine ⟨?_, fun u h => ?_, fun h => ?_⟩
          · rintro ⟨u, v, h⟩
            rw [h] at ha'
            simp [onLayer, C.ok.mult] at ha'
          · rw [h] at ha'
            simp [onLayer, C.ok.inv] at ha'
          · rw [h] at ha'
            simp [onLayer, C.ok.one] at ha'
        rw [C.dh.inv_eq, C.dh.inv_of_numerator (registry.theory.normTerm_idempotent _)
          (by rw [gflat_atom hatom]; simp) (by rw [gflat_atom hatom])]
        simp [isInv]
      · trivial
    · rename_i g _
      split
      · rename_i hg
        show registry.theory.normTerm ((GTermPattern.func g []).eval tv) = _
        rw [GTermPattern.eval_func, hg]
        exact C.dh.one
      · split
        · rename_i hg
          show registry.theory.normTerm ((GTermPattern.func g []).eval tv) = _
          rw [GTermPattern.eval_func, hg]
          exact C.dh.neutral
        · trivial
    · trivial

omit hsorted in
/-- **The normal form of a tower of exponentiations over a base whose normal form is off the
layer** is that normal form, or an exponentiation of it: the exponents merge, and cancel or do
not. -/
theorem tower_normal : ∀ p : Sig.GTermPattern,
    onLayer C.normal.inT (registry.theory.normTerm ((towerBase S p).eval tv)) = false →
    registry.theory.normTerm (p.eval tv) =
        registry.theory.normTerm ((towerBase S p).eval tv) ∨
      ∃ y, registry.theory.normTerm (p.eval tv) =
        .func S.exp [registry.theory.normTerm ((towerBase S p).eval tv), y] := by
  intro p
  induction p using towerBase.induct S with
  | case1 b x ih =>
      intro hoff
      rw [towerBase, ite_eq_left rfl] at hoff ⊢
      rw [GTermPattern.eval_func]
      simp only [List.map_cons, List.map_nil]
      rw [C.dh.exp_eq]
      by_cases hx : registry.theory.normTerm (x.eval tv) = .func S.one []
      · rw [hx, expTop_one]
        exact ih hoff
      · rcases ih hoff with hb | ⟨y, hb⟩
        · rw [hb, expTop_other hx]
          · exact .inr ⟨_, rfl⟩
          · rintro h
            rw [h] at hoff
            simp [onLayer, C.ok.neutral] at hoff
          · rintro ⟨u, v, h⟩
            rw [h] at hoff
            simp [onLayer, C.ok.exp] at hoff
        · rw [hb, expTop_exp hx]
          split
          · exact .inl rfl
          · exact .inr ⟨_, rfl⟩
  | case2 g b x hg =>
      intro _
      rw [towerBase, ite_eq_right hg]
      exact .inl rfl
  | case3 p hp =>
      intro _
      rw [towerBase]
      · exact .inl rfl
      · exact hp

/-- An instance of a pattern `unadmitted` accepts is not admitted. -/
theorem unadmitted_sound {g : Sig.FunSym} {i : Nat} {p : Sig.GTermPattern}
    (h : unadmitted S C.normal.inT registry.theory g i sorted p = true)
    (keys : List Sig.GTerm) :
    admits S g i (registry.theory.normTerm (p.eval tv)) keys = false := by
  simp only [unadmitted, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  have hsh := C.patternShape_sound hsorted p
  rcases h with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · simp [admits, PatternShape.isExp_of_noExp C.ok hsh hn, S.exp_ne_inv]
  · have hinv : isInv S (registry.theory.normTerm (p.eval tv)) = false := by
      rcases hn with hn | hn
      · exact PatternShape.isInv_of_noInv C.ok hsh hn
      · have hoff := C.offLayer_sound hsorted hn
        rcases C.tower_normal p hoff with heq | ⟨y, heq⟩
        · rw [heq]
          exact isInv_of_offLayer C.ok hoff
        · rw [heq]
          rfl
    simp [admits, hinv, S.exp_ne_inv.symm]

/-- The instances of patterns `cancels` accepts are the arguments of no normal application. -/
theorem cancels_sound {g : Sig.FunSym} {ps : List Sig.GTermPattern}
    (h : cancels S C.normal.inT registry.theory g sorted ps = true) :
    normalApp S g (ps.map fun p => registry.theory.normTerm (p.eval tv)) = false := by
  unfold cancels at h
  split at h
  · rename_i a b
    have ha := C.patternShape_sound hsorted a
    have hb := C.patternShape_sound hsorted b
    split at h
    · rename_i hg
      subst hg
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, List.map_nil, normalApp, S.exp_ne_mult, ↓reduceIte, expNormal]
      rcases h with (h | h) | h
      · rw [h] at ha
        simp [show isExp S _ = true from ha]
      · rw [h] at ha
        simp [show _ = GTerm.func S.neutral [] from ha]
      · rw [h] at hb
        simp [show _ = GTerm.func S.one [] from hb]
    · split at h
      · rename_i hg
        subst hg
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        simp only [List.map_cons, List.map_nil, normalApp, ↓reduceIte, multNormal]
        rcases h with h | h
        · rw [h] at ha
          simp [show _ = GTerm.func S.one [] from ha]
        · rw [h] at hb
          simp [show _ = GTerm.func S.one [] from hb]
      · cases h
  · rename_i a
    have ha := C.patternShape_sound hsorted a
    split at h
    · rename_i hg
      subst hg
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [List.map_cons, List.map_nil, normalApp, ↓reduceIte, invNormal]
      rcases h with h | h
      · rw [h] at ha
        obtain ⟨u, hu⟩ := isInv_iff.mp ha
        have hnorm : registry.theory.normTerm (.func S.inv [u]) = .func S.inv [u] := by
          rw [← hu, registry.theory.normTerm_idempotent]
        rw [hu, C.dh.inv_numerator_nil hnorm]
        rfl
      · rw [h] at ha
        rw [show _ = GTerm.func S.one [] from ha, gflat_one]
        rfl
    · cases h
  · cases h

/-- No instance of a pattern `cancelsTo` accepts is the normal form of a normal application. -/
theorem cancelsTo_sound {g : Sig.FunSym} {p : Sig.GTermPattern}
    (h : cancelsTo S C.normal.inT registry.theory g sorted p = true) (args : List Sig.GTerm)
    (hlen : args.length = Sig.funArity g) (hargs : ∀ a ∈ args, registry.theory.normTerm a = a)
    (hn : normalApp S g args = true) :
    registry.theory.normTerm (.func g args) ≠ registry.theory.normTerm (p.eval tv) := by
  have hsh := C.patternShape_sound hsorted p
  intro heq
  unfold cancelsTo at h
  split at h
  · rename_i hg
    subst hg
    rw [C.ok.arity_exp] at hlen
    match args, hlen with
    | [b, x], _ =>
        have hn' : expNormal S b x = true := by simpa [normalApp, S.exp_ne_mult] using hn
        have hexp := PatternShape.isExp_of_noExp C.ok hsh h
        rw [← heq, C.dh.normal_exp (hargs b (by simp)) (hargs x (by simp)) hn'] at hexp
        simp [isExp] at hexp
  · split at h
    · rename_i hg
      subst hg
      rw [C.ok.arity_mult] at hlen
      match args, hlen with
      | [a, b], _ =>
          have hn' : multNormal S a b = true := by simpa [normalApp] using hn
          refine PatternShape.not_isApp_of_noMult C.ok hsh h ?_
          rw [← heq, C.dh.mul_normal (hargs a (by simp)) (hargs b (by simp))]
          exact (C.dh.normal_mult (hargs a (by simp)) (hargs b (by simp)) hn').2
    · split at h
      · rename_i hg
        subst hg
        rw [C.ok.arity_inv] at hlen
        match args, hlen with
        | [a], _ =>
            have hn' : invNormal S a = true := by simpa [normalApp] using hn
            have hinv := PatternShape.isInv_of_noInv C.ok hsh h
            rw [← heq, C.dh.inv_normal (hargs a (by simp)),
              C.dh.normal_inv (hargs a (by simp)) hn'] at hinv
            simp [isInv] at hinv
      · cases h

omit hsorted in
/-- **The tests of normal deduction under Diffie–Hellman on the patterns of a context.** -/
def patterns : NormalDeduction.PatternTests registry C.tests where
  never := neverAdmits S
  unadmitted := unadmitted S C.normal.inT registry.theory
  cancels := cancels S C.normal.inT registry.theory
  cancelsTo := cancelsTo S C.normal.inT registry.theory
  never_sound {g i} h t keys := by
    simp only [neverAdmits, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    rcases h with h | h
    · simp [deduction, admits, h]
    · simp [deduction, admits, h.1, h.2]
  unadmitted_sound hs h keys := C.unadmitted_sound hs h keys
  cancels_sound hs h := C.cancels_sound hs h
  cancelsTo_sound hs h := C.cancelsTo_sound hs h

end DeductionRequirements

end Tamalean.Theories.DHGroup
