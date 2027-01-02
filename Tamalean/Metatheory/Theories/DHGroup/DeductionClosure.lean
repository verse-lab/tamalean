module

public import Tamalean.Metatheory.Theories.DHGroup.Deduction
public import Tamalean.Metatheory.Theories.DHGroup.FactorInvariant

/-!
# Normal deduction under Diffie–Hellman: the known terms are closed under the theory's symbols

For a registry over the DH group whose rules pass the multiplication restriction, the terms the
attacker knows (as `KU` or as `KD`) are closed under `mult`, `inv` and `exp` by steps that meet
the criterion of normal deduction.  It is the theory's part of the criterion's elimination
(`TheoryClosure`), and follows CSF'12, extended version, pp. 29–32.

* **At `mult` and `inv`** (the paper's Lemmas 15–17; `groupBlock`).  Every atom of the normal
  form of a product or an inverse of known terms is an atom of one of them, hence known up to
  inverse (the factor invariant, `FactorRestricted.atoms_known`).  An atom is made known by
  construction (`atomBlock`): by a `coerce`; or, from `KD` of its inverse, by `d_inv_0`, which
  reads an inverse, and a `coerce`; and where the inverse is known only by construction, the
  atom is, since `ku_inv` built the inverse from it (`inv_built`: this is where constructions
  that do not cancel are read).  The normal form is then built from its atoms (`bagSteps`): the
  numerator and the denominator as products, by `ku_mult` one atom at a time, the denominator's
  inverse by `ku_inv`, and their product by `ku_mult`.  None of these constructions cancels, and
  no exponentiation and no deconstruction of a product is used.
* **At `exp`** (the cases of the paper's Lemma 1; `expBlock`), for a base `b` and an exponent
  `x`, where `b^x` is not known yet:
  - `b` is no exponentiation: `ku_exp(b, x)`, which does not cancel;
  - `b = q^w` is known only by construction: `ku_exp(q, w)` built it (`exp_built`), so one
    construction from `q` with the merged exponent `(w*x)↓` does;
  - `KD(q^w)` was concluded by no exponentiation: `d_exp_0(q^w, x)`;
  - `KD(q^w)` was concluded by `d_exp_0(c, f)`: one exponentiation from `c` with the merged
    exponent `(f*x)↓` does, and `KD(c)` was concluded by no exponentiation, because the run so
    far meets the criterion and derives no `KD` fact twice.
  The merged exponent is known by the closure at `mult`; the law is `(c^f)^x = c^(f*x)`
  (`dh_tower`).

`DeductionRequirements registry S` is what a registry must satisfy, and `closure` the result.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What normal deduction needs of a registry over the DH group at `S`**:

* normal construction's requirements (`normal`), whose Boolean part the kernel decides;
* the multiplication restriction on the registry's rules, with the carrier's accessible-factor
  law (`factors`: `FactorRestricted`, whose check the kernel decides);
* the theory symbols are the five symbols of the DH group, with their arities (`symbols`,
  decided by the kernel);
* every rule that reads `KD` is `coerce`, a deconstruction rule of a theory
  symbol, or a destruction whose walk is closed (`readers`, decided by the kernel). -/
structure DeductionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : Type where
  normal : NormalConstruction.Requirements registry
  factors : FactorRestricted registry S
  symbols : symbolsOkB S normal.inT = true
  readers : registry.rules.all (NormalDeduction.readerOkB registry normal.inT) = true

/-- The product of `x` and the atoms `ps`, multiplied onto it one by one. -/
def prodOf (T : GTheory Sig) (mult : Sig.FunSym) (x : Sig.GTerm) : List Sig.GTerm → Sig.GTerm
  | [] => x
  | p :: ps => prodOf T mult (T.normTerm (.func mult [x, p])) ps

/-- **The five symbols of the DH group are constructors**: what the attacker's steps at them
need, to be steps of the default attacker's rules. -/
structure Constructors (S : Symbols Sig.toGTermSignature) : Prop where
  exp : Sig.isDestructor S.exp = false
  mult : Sig.isDestructor S.mult = false
  inv : Sig.isDestructor S.inv = false
  one : Sig.isDestructor S.one = false
  neutral : Sig.isDestructor S.neutral = false

/-! ## The blocks

The steps the closures emit, as functions of the run so far: data, which the kernel evaluates
in the criterion's elimination.  They are defined for every registry over the five symbols;
what they do is proved below for the registries with the requirements. -/

section Blocks

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature} (K : Constructors S)

/-- `ku_mult(a, b)`. -/
def kuMult (a b : Sig.GTerm) : GStep Sig := kuStep registry S.mult K.mult [a, b]

/-- `ku_inv(a)`. -/
def kuInv (a : Sig.GTerm) : GStep Sig := kuStep registry S.inv K.inv [a]

/-- `ku_exp(b, x)`. -/
def kuExp (b x : Sig.GTerm) : GStep Sig := kuStep registry S.exp K.exp [b, x]

/-- `ku_one`. -/
def kuOne : GStep Sig := kuStep registry S.one K.one []

/-- `ku_DH_neutral`. -/
def kuNeutral : GStep Sig := kuStep registry S.neutral K.neutral []

/-- `d_exp_0(b, x)`: from `KD b` and `KU x`. -/
def dExp (b x : Sig.GTerm) : GStep Sig :=
  deconstructionStep registry S.exp 0 K.exp [b, x]

/-- `d_inv_0(a)`: from `KD a`. -/
def dInv (a : Sig.GTerm) : GStep Sig := deconstructionStep registry S.inv 0 K.inv [a]

/-- **The steps that make an atom known by construction**: none where `KU` of it is concluded;
a `coerce` where `KD` of it is; `d_inv_0` and a `coerce` where `KD` of its inverse is. -/
def atomBlock (cur : GDetailedTrace Sig) (u : Sig.GTerm) : GDetailedTrace Sig :=
  if kuConcludedIn cur u then []
  else if kdConcludedIn cur u then [coerceStep registry u]
  else if kdConcludedIn cur (.func S.inv [u]) then
    [dInv registry K (.func S.inv [u]), coerceStep registry u]
  else []

/-- The steps that make a list of atoms known by construction, one after the other. -/
def atomsBlock (cur : GDetailedTrace Sig) : List Sig.GTerm → GDetailedTrace Sig
  | [] => []
  | u :: us =>
      atomBlock registry K cur u ++ atomsBlock (cur ++ atomBlock registry K cur u) us

/-- The `ku_mult` steps that multiply the atoms `ps` onto `x`, one by one. -/
def prodSteps (x : Sig.GTerm) : List Sig.GTerm → GDetailedTrace Sig
  | [] => []
  | p :: ps =>
      kuMult registry K x p :: prodSteps (registry.theory.normTerm (.func S.mult [x, p])) ps

/-- **The steps that build a group normal form from its atoms**: `ku_one` for the empty bag;
the numerator and the denominator as products, the inverse of the denominator's, and the
product of the two. -/
def bagSteps (P Q : List Sig.GTerm) : GDetailedTrace Sig :=
  match P, Q with
  | [], [] => [kuOne registry K]
  | p :: ps, [] => prodSteps registry K p ps
  | [], q :: qs =>
      prodSteps registry K q qs ++ [kuInv registry K (prodOf registry.theory S.mult q qs)]
  | p :: ps, q :: qs =>
      prodSteps registry K p ps ++ (prodSteps registry K q qs ++
        [kuInv registry K (prodOf registry.theory S.mult q qs),
          kuMult registry K (prodOf registry.theory S.mult p ps)
            (registry.theory.normTerm (.func S.inv [prodOf registry.theory S.mult q qs]))])

/-- **The block that makes a group normal form known by construction**: its atoms, then the
normal form from them. -/
def groupBlock (cur : GDetailedTrace Sig) (r : Sig.GTerm) : GDetailedTrace Sig :=
  atomsBlock registry K cur ((gflat S.mult S.inv S.one r).1 ++ (gflat S.mult S.inv S.one r).2) ++
    bagSteps registry K (gflat S.mult S.inv S.one r).1 (gflat S.mult S.inv S.one r).2

/-- **The block that makes `b^x` known**, for a base and an exponent that are known:

* `b = q^w` with `KD(q^w)` concluded by no exponentiation: `d_exp_0(q^w, x)`;
* `b = q^w` with `KD(q^w)` concluded by `d_exp_0(c, f)`: the exponent `(f*x)↓`, then
  `d_exp_0(c, (f*x)↓)`;
* `b = q^w` known only by construction: the exponent `(w*x)↓`, then `ku_exp(q, (w*x)↓)`;
* `b` no exponentiation: `ku_exp(b, x)`. -/
def expBlock (acc : GDetailedTrace Sig) (b x : Sig.GTerm) : GDetailedTrace Sig :=
  match b with
  | .func g [q, w] =>
      if g = S.exp then
        if kdConcludedIn acc b then
          match acc.find? (fun a =>
              decide (a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.exp 0) &&
                decide (GFact.KD b ∈ a.conclusion)) with
          | none => coerceTo registry acc x ++ [dExp registry K b x]
          | some a =>
              groupBlock registry K acc (registry.theory.normTerm (.func S.mult
                  [registry.theory.normTerm (a.valuation ⟨1⟩), x])) ++
                [dExp registry K (registry.theory.normTerm (a.valuation ⟨0⟩))
                  (registry.theory.normTerm (.func S.mult
                    [registry.theory.normTerm (a.valuation ⟨1⟩), x]))]
        else
          groupBlock registry K acc (registry.theory.normTerm (.func S.mult [w, x])) ++
            [kuExp registry K q (registry.theory.normTerm (.func S.mult [w, x]))]
      else coerceTo registry acc b ++ (coerceTo registry acc x ++ [kuExp registry K b x])
  | _ => coerceTo registry acc b ++ (coerceTo registry acc x ++ [kuExp registry K b x])

/-- **The block of the closure**, by the symbol: the group normal form at `mult` and `inv`, the
exponentiation at `exp`, the construction of a constant. -/
def closureBlock (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) :
    GDetailedTrace Sig :=
  match args with
  | [a, b] =>
      if g = S.mult then groupBlock registry K acc (registry.theory.normTerm (.func S.mult [a, b]))
      else if g = S.exp then expBlock registry K acc a b
      else []
  | [a] =>
      if g = S.inv then groupBlock registry K acc (registry.theory.normTerm (.func S.inv [a]))
      else []
  | [] =>
      if g = S.one then [kuOne registry K]
      else if g = S.neutral then [kuNeutral registry K]
      else []
  | _ => []

end Blocks

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S)

/-- The theory's tests, for the registry's theory symbols. -/
abbrev tests : TheoryDeduction Sig := deduction S C.normal.inT

theorem ok : SymbolsOk S C.normal.inT := symbolsOk_of C.symbols

include C in
theorem dh : DHCarrier registry.theory S.exp S.mult S.inv S.one S.neutral := C.factors.carrier.dh

include C in
theorem exp_constructor : Sig.isDestructor S.exp = false := C.normal.not_destructor C.ok.exp
include C in
theorem mult_constructor : Sig.isDestructor S.mult = false := C.normal.not_destructor C.ok.mult
include C in
theorem inv_constructor : Sig.isDestructor S.inv = false := C.normal.not_destructor C.ok.inv
include C in
theorem one_constructor : Sig.isDestructor S.one = false := C.normal.not_destructor C.ok.one
include C in
theorem neutral_constructor : Sig.isDestructor S.neutral = false :=
  C.normal.not_destructor C.ok.neutral

include C in
/-- The five symbols are constructors. -/
theorem constructors : Constructors S :=
  ⟨C.exp_constructor, C.mult_constructor, C.inv_constructor, C.one_constructor,
    C.neutral_constructor⟩

include C in
theorem kuApply_mem {g : Sig.FunSym} (hg : Sig.isDestructor g = false) :
    AttackerRules.kuApply Sig g hg ∈ registry.rules := by
  obtain ⟨axioms, ps, thys, unions, hs⟩ := C.normal.split
  exact kuApply_mem_of_split hs hg

/-! ## The steps, and what each extends -/

/-- **The block extends the run without an exponentiation deconstruction**: what the closure at
`mult` and `inv` emits, so that an exponentiation after it follows none of its steps. -/
structure Builds (cur : GDetailedTrace Sig) (t : GState Sig) (blk : GDetailedTrace Sig)
    (t' : GState Sig) : Prop where
  ext : Extends registry C.tests cur t blk t'
  noExp : ∀ st ∈ blk, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.exp 0

variable {C}

theorem Builds.refl {cur : GDetailedTrace Sig} (h : normalDeduction C.tests cur)
    (t : GState Sig) : C.Builds cur t [] t :=
  ⟨Extends.refl h t, fun _ h => absurd h List.not_mem_nil⟩

theorem Builds.trans {cur b₁ b₂ : GDetailedTrace Sig} {t t₁ t₂ : GState Sig}
    (h₁ : C.Builds cur t b₁ t₁) (h₂ : C.Builds (cur ++ b₁) t₁ b₂ t₂) :
    C.Builds cur t (b₁ ++ b₂) t₂ :=
  ⟨h₁.ext.trans h₂.ext, fun st hst => (List.mem_append.mp hst).elim (h₁.noExp st) (h₂.noExp st)⟩

variable (C)

/-- A `coerce` of a term the run has as `KD`. -/
theorem coerce_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction C.tests cur)
    {v : Sig.GTerm} (hKD : GFact.KD v ∈ t.persistent) :
    ∃ t', C.Builds cur t [coerceStep registry v] t' ∧ GFact.KU v ∈ t'.persistent := by
  obtain ⟨t', ext, hKU⟩ := Extends.coerce (D := C.tests) C.normal.coerce_mem hcrit
    (Known.normal hcur (.inr hKD)) hKD
  refine ⟨t', ⟨ext, fun st hst => ?_⟩, hKU⟩
  rw [List.mem_singleton.mp hst]
  exact coerce_ne_kdTheoryRule

/-- A construction is no deconstruction. -/
private theorem noExp_kuStep {g : Sig.FunSym} {hg : Sig.isDestructor g = false}
    {args : List Sig.GTerm} :
    ∀ st ∈ [kuStep registry g hg args],
      st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.exp 0 := by
  intro st hst
  rw [List.mem_singleton.mp hst]
  exact fun h => kdTheoryRule_ne_kuApplyRule h.symm

/-- **`ku_mult(a, b)`**, for a product of two normal forms in which nothing cancels. -/
theorem kuMult_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcrit : normalDeduction C.tests cur) {a b : Sig.GTerm}
    (ha : registry.theory.normTerm a = a) (hb : registry.theory.normTerm b = b)
    (hKa : GFact.KU a ∈ t.persistent) (hKb : GFact.KU b ∈ t.persistent)
    (hn : multNormal S a b = true) :
    ∃ t', C.Builds cur t [kuMult registry C.constructors a b] t' ∧
      GFact.KU (gmul S.mult S.inv S.one a b) ∈ t'.persistent := by
  obtain ⟨t', ext, hKU⟩ := Extends.construction (D := C.tests) (C.kuApply_mem C.mult_constructor)
    hcrit (args := [a, b]) (by simp [C.ok.arity_mult])
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rwa [ha]
      · rwa [hb])
    (fun _ => by
      change normalApp S S.mult [registry.theory.normTerm a, registry.theory.normTerm b] = true
      rw [ha, hb]
      simpa [normalApp] using hn)
  rw [C.dh.mul_normal ha hb] at hKU
  exact ⟨t', ⟨ext, noExp_kuStep⟩, hKU⟩

/-- **`ku_inv(a)`**, for a normal form with a numerator and no denominator. -/
theorem kuInv_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcrit : normalDeduction C.tests cur) {a : Sig.GTerm}
    (ha : registry.theory.normTerm a = a) (hKa : GFact.KU a ∈ t.persistent)
    (hn : invNormal S a = true) :
    ∃ t', C.Builds cur t [kuInv registry C.constructors a] t' ∧
      GFact.KU (registry.theory.normTerm (.func S.inv [a])) ∈ t'.persistent := by
  obtain ⟨t', ext, hKU⟩ := Extends.construction (D := C.tests) (C.kuApply_mem C.inv_constructor)
    hcrit (args := [a]) (by simp [C.ok.arity_inv])
    (by
      intro x hx
      rw [List.mem_singleton.mp hx, ha]
      exact hKa)
    (fun _ => by
      change normalApp S S.inv [registry.theory.normTerm a] = true
      rw [ha]
      simpa [normalApp] using hn)
  exact ⟨t', ⟨ext, noExp_kuStep⟩, hKU⟩

/-- **A construction of one of the two constants.** -/
theorem kuConst_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcrit : normalDeduction C.tests cur) {g : Sig.FunSym} (hg : Sig.isDestructor g = false)
    (har : Sig.funArity g = 0) :
    ∃ t', C.Builds cur t [kuStep registry g hg []] t' ∧
      GFact.KU (registry.theory.normTerm (.func g [])) ∈ t'.persistent := by
  obtain ⟨t', ext, hKU⟩ := Extends.construction (D := C.tests) (C.kuApply_mem hg) hcrit
    (args := []) (by simp [har]) (by simp) (fun _ => rfl)
  exact ⟨t', ⟨ext, noExp_kuStep⟩, hKU⟩

/-- **`ku_exp(b, x)`**, for an exponentiation of two normal forms that is an `exp` node. -/
theorem kuExp_extends {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcrit : normalDeduction C.tests cur) {b x : Sig.GTerm}
    (hb : registry.theory.normTerm b = b) (hx : registry.theory.normTerm x = x)
    (hKb : GFact.KU b ∈ t.persistent) (hKx : GFact.KU x ∈ t.persistent)
    (hn : expNormal S b x = true) :
    ∃ t', Extends registry C.tests cur t [kuExp registry C.constructors b x] t' ∧
      GFact.KU (registry.theory.normTerm (.func S.exp [b, x])) ∈ t'.persistent :=
  Extends.construction (D := C.tests) (C.kuApply_mem C.exp_constructor)
    hcrit (args := [b, x]) (by simp [C.ok.arity_exp])
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rwa [hb]
      · rwa [hx])
    (fun _ => by
      change normalApp S S.exp [registry.theory.normTerm b, registry.theory.normTerm x] = true
      rw [hb, hx]
      simpa [normalApp, S.exp_ne_mult] using hn)

/-- **`d_inv_0(a)`**, for a normal inverse the run has as `KD`. -/
theorem dInv_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcrit : normalDeduction C.tests cur) {a : Sig.GTerm}
    (ha : registry.theory.normTerm a = a) (hKD : GFact.KD a ∈ t.persistent)
    (hinv : isInv S a = true) :
    ∃ t', C.Builds cur t [dInv registry C.constructors a] t' ∧
      GFact.KD (registry.theory.normTerm (.func S.inv [a])) ∈ t'.persistent := by
  have hi : 0 < Sig.funArity S.inv := by rw [C.ok.arity_inv]; exact Nat.one_pos
  obtain ⟨t', ext, hK⟩ := Extends.deconstruction (D := C.tests)
    (C.normal.kdTheory_mem C.ok.inv C.inv_constructor hi) hcrit (args := [a])
    (by simp [C.ok.arity_inv]) hi
    (by
      intro k hk
      match k, hk with
      | 0, _ => simpa [ha] using hKD)
    (by simp [deduction, admits, argVal, ha, hinv])
    (fun _ p hp hpg => by
      obtain ⟨hp1, hp2⟩ := TheoryDeduction.mem_notItself.mp hp
      rw [List.mem_singleton.mp hp1] at hp2
      exact (S.exp_ne_inv (hp2.symm.trans hpg)).elim)
  refine ⟨t', ⟨ext, fun st hst => ?_⟩, hK⟩
  rw [List.mem_singleton.mp hst]
  exact fun h => S.exp_ne_inv (kdTheoryRule_inj hi h).1.symm

/-- **`d_exp_0(b, x)`**, for a normal exponentiation `b` the run has as `KD`, which no
exponentiation of the run concluded. -/
theorem dExp_extends {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcrit : normalDeduction C.tests cur) {b x : Sig.GTerm}
    (hb : registry.theory.normTerm b = b) (hx : registry.theory.normTerm x = x)
    (hKD : GFact.KD b ∈ t.persistent) (hKU : GFact.KU x ∈ t.persistent)
    (hexp : isExp S b = true)
    (hnf : ∀ a ∈ cur, a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.exp 0 →
      GFact.KD b ∉ a.conclusion) :
    ∃ t', Extends registry C.tests cur t [dExp registry C.constructors b x] t' ∧
      GFact.KD (registry.theory.normTerm (.func S.exp [b, x])) ∈ t'.persistent := by
  have hi : 0 < Sig.funArity S.exp := by rw [C.ok.arity_exp]; exact Nat.two_pos
  refine Extends.deconstruction (D := C.tests)
    (C.normal.kdTheory_mem C.ok.exp C.exp_constructor hi) hcrit (args := [b, x])
    (by simp [C.ok.arity_exp]) hi
    (by
      intro k hk
      match k, hk with
      | 0, _ => simpa [hb] using hKD
      | 1, _ => simpa [hx] using hKU)
    (by simp [deduction, admits, argVal, hb, hexp])
    (fun _ p hp hpg a ha hra => ?_)
  obtain ⟨-, hp1⟩ := TheoryDeduction.mem_notItself.mp hp
  rw [← hp1, hpg] at hra
  have : registry.theory.normTerm (argVal [b, x] ⟨0⟩) = b := by simp [argVal, hb]
  rw [this]
  exact hnf a ha hra

/-! ## How a term of the theory known only by construction was built -/

/-- **A term on the theory's layer known only by construction**, on a run that meets the
criterion, is the conclusion of a normal application: an `exp` node of two terms known by
construction, a product, the `inv` node of a term known by construction, or one of the two
constants. -/
theorem built_cases {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction C.tests cur)
    {u : Sig.GTerm} (hku : GFact.KU u ∈ t.persistent) (hkd : GFact.KD u ∉ t.persistent)
    (hl : onLayer C.normal.inT u = true) :
    (∃ b x, u = .func S.exp [b, x] ∧ GFact.KU b ∈ t.persistent ∧ GFact.KU x ∈ t.persistent ∧
        expNormal S b x = true) ∨
      Spine.IsApp S.mult u ∨ (∃ a, u = .func S.inv [a] ∧ GFact.KU a ∈ t.persistent) ∨
      u = .func S.one [] ∨ u = .func S.neutral [] := by
  obtain ⟨st, hst, g, hgT, hr, hT, hu, hprem⟩ := ku_only_onLayer C.normal hcur hku hkd hl
  have hna : normalApp S g ((constructionArgs st.valuation g).map registry.theory.normTerm)
      = true := by
    have := (hcrit.1 st hst).1 g hgT hr
    rwa [hT] at this
  have hcongr : registry.theory.normTerm
      (.func g ((constructionArgs st.valuation g).map registry.theory.normTerm)) = u := by
    rw [hu]
    exact registry.theory.normFunc_congr g _ _ (by simp [registry.theory.normTerm_idempotent])
  have hidem := registry.theory.normTerm_idempotent
  rcases C.ok.only g hgT with rfl | rfl | rfl | rfl | rfl
  · -- `ku_exp`
    have hargs : constructionArgs st.valuation S.exp = [st.valuation ⟨0⟩, st.valuation ⟨1⟩] := by
      simp [constructionArgs, C.ok.arity_exp, List.range_succ]
    rw [hargs] at hna hcongr
    have hn : expNormal S (registry.theory.normTerm (st.valuation ⟨0⟩))
        (registry.theory.normTerm (st.valuation ⟨1⟩)) = true := by
      simpa [normalApp, S.exp_ne_mult] using hna
    simp only [List.map_cons, List.map_nil] at hcongr
    rw [C.dh.normal_exp (hidem _) (hidem _) hn] at hcongr
    exact .inl ⟨_, _, hcongr.symm, hprem 0 (by rw [C.ok.arity_exp]; exact Nat.two_pos),
      hprem 1 (by rw [C.ok.arity_exp]; exact Nat.one_lt_two), hn⟩
  · -- `ku_mult`
    have hargs : constructionArgs st.valuation S.mult = [st.valuation ⟨0⟩, st.valuation ⟨1⟩] := by
      simp [constructionArgs, C.ok.arity_mult, List.range_succ]
    rw [hargs] at hna hcongr
    have hn : multNormal S (registry.theory.normTerm (st.valuation ⟨0⟩))
        (registry.theory.normTerm (st.valuation ⟨1⟩)) = true := by
      simpa [normalApp] using hna
    simp only [List.map_cons, List.map_nil] at hcongr
    rw [C.dh.mul_normal (hidem _) (hidem _)] at hcongr
    rw [← hcongr]
    exact .inr (.inl (C.dh.normal_mult (hidem _) (hidem _) hn).2)
  · -- `ku_inv`
    have hargs : constructionArgs st.valuation S.inv = [st.valuation ⟨0⟩] := by
      simp [constructionArgs, C.ok.arity_inv, List.range_succ]
    rw [hargs] at hna hcongr
    have hn : invNormal S (registry.theory.normTerm (st.valuation ⟨0⟩)) = true := by
      simpa [normalApp] using hna
    simp only [List.map_cons, List.map_nil] at hcongr
    rw [C.dh.inv_normal (hidem _), C.dh.normal_inv (hidem _) hn] at hcongr
    exact .inr (.inr (.inl ⟨_, hcongr.symm,
      hprem 0 (by rw [C.ok.arity_inv]; exact Nat.one_pos)⟩))
  · have hargs : constructionArgs st.valuation S.one = [] := by
      simp [constructionArgs, C.ok.arity_one]
    rw [hargs] at hcongr
    simp only [List.map_nil] at hcongr
    rw [C.dh.one] at hcongr
    exact .inr (.inr (.inr (.inl hcongr.symm)))
  · have hargs : constructionArgs st.valuation S.neutral = [] := by
      simp [constructionArgs, C.ok.arity_neutral]
    rw [hargs] at hcongr
    simp only [List.map_nil] at hcongr
    rw [C.dh.neutral] at hcongr
    exact .inr (.inr (.inr (.inr hcongr.symm)))

/-- **An inverse known only by construction was built by `ku_inv`**: its argument is known by
construction. -/
theorem inv_built {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction C.tests cur)
    {x : Sig.GTerm} (hku : GFact.KU (.func S.inv [x]) ∈ t.persistent)
    (hkd : GFact.KD (.func S.inv [x]) ∉ t.persistent) : GFact.KU x ∈ t.persistent := by
  rcases C.built_cases hcur hcrit hku hkd C.ok.inv with
    ⟨b, y, h, -⟩ | ⟨a, b, h⟩ | ⟨a, h, hKa⟩ | h | h
  · simp only [GTerm.func.injEq] at h; exact absurd h.1.symm S.exp_ne_inv
  · simp only [GTerm.func.injEq] at h; exact absurd h.1.symm S.mult_ne_inv
  · simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at h
    rwa [h]
  · simp only [GTerm.func.injEq] at h; exact absurd h.1 S.inv_ne_one
  · simp only [GTerm.func.injEq] at h; exact absurd h.1 S.inv_ne_neutral

/-- **An exponentiation known only by construction was built by `ku_exp`**, from its base and
its exponent, which are known by construction; the base is no exponentiation and not
`DH-neutral`. -/
theorem exp_built {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction C.tests cur)
    {q w : Sig.GTerm} (hku : GFact.KU (.func S.exp [q, w]) ∈ t.persistent)
    (hkd : GFact.KD (.func S.exp [q, w]) ∉ t.persistent) :
    GFact.KU q ∈ t.persistent ∧ GFact.KU w ∈ t.persistent ∧ expNormal S q w = true := by
  rcases C.built_cases hcur hcrit hku hkd C.ok.exp with
    ⟨b, y, h, hKb, hKy, hn⟩ | ⟨a, b, h⟩ | ⟨a, h, -⟩ | h | h
  · simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hKb, hKy, hn⟩
  · simp only [GTerm.func.injEq] at h; exact absurd h.1 S.exp_ne_mult
  · simp only [GTerm.func.injEq] at h; exact absurd h.1 S.exp_ne_inv
  · simp only [GTerm.func.injEq] at h; exact absurd h.1 S.exp_ne_one
  · simp only [GTerm.func.injEq] at h; exact absurd h.1 S.exp_ne_neutral

/-! ## The closure at `mult` and `inv` -/

include C in
/-- The inverse of the inverse of an atom is the atom. -/
theorem inv_inv_atom {u : Sig.GTerm} (hu : IsGAtom S.mult S.inv S.one u)
    (hn : registry.theory.normTerm (.func S.inv [u]) = .func S.inv [u]) :
    registry.theory.normTerm (.func S.inv [.func S.inv [u]]) = u := by
  rw [C.dh.inv_normal hn, ginv, gflat_inv, gflat_atom hu]
  exact gNF_singleton u

/-- **An atom known up to inverse is made known by construction.** -/
theorem atomBlock_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction C.tests cur)
    {u : Sig.GTerm} (hu : IsGAtom S.mult S.inv S.one u) (hk : KnownUpToInverse S t u) :
    ∃ t', C.Builds cur t (atomBlock registry C.constructors cur u) t' ∧ GFact.KU u ∈ t'.persistent := by
  unfold atomBlock
  by_cases h₁ : kuConcludedIn cur u = true
  · rw [ite_eq_left h₁]
    exact ⟨t, Builds.refl hcrit t, (ku_mem_iff hcur).mpr h₁⟩
  rw [ite_eq_right h₁]
  by_cases h₂ : kdConcludedIn cur u = true
  · rw [ite_eq_left h₂]
    exact C.coerce_builds hcur hcrit ((kd_mem_iff hcur).mpr h₂)
  rw [ite_eq_right h₂]
  by_cases h₃ : kdConcludedIn cur (.func S.inv [u]) = true
  · -- `KD` of the inverse: `d_inv_0`, then a `coerce`
    rw [ite_eq_left h₃]
    have hKD := (kd_mem_iff hcur).mpr h₃
    have hnorm := Known.normal hcur (.inr hKD)
    obtain ⟨t₁, b₁, hKD₁⟩ := C.dInv_builds hcrit hnorm hKD (by simp [isInv])
    rw [C.inv_inv_atom hu hnorm] at hKD₁
    obtain ⟨t₂, b₂, hKU⟩ := C.coerce_builds (b₁.ext.steps hcur) b₁.ext.criterion hKD₁
    exact ⟨t₂, b₁.trans b₂, hKU⟩
  · -- the inverse is known only by construction: `ku_inv` built it from the atom
    rw [ite_eq_right h₃]
    exfalso
    have hkd : GFact.KD (.func S.inv [u]) ∉ t.persistent := fun h => h₃ ((kd_mem_iff hcur).mp h)
    rcases hk with (hk | hk) | hk | hk
    · exact h₁ ((ku_mem_iff hcur).mp hk)
    · exact h₂ ((kd_mem_iff hcur).mp hk)
    · exact h₁ ((ku_mem_iff hcur).mp (C.inv_built hcur hcrit hk hkd))
    · exact hkd hk

theorem atomsBlock_builds : ∀ (us : List Sig.GTerm) {cur : GDetailedTrace Sig} {t : GState Sig},
    GSteps registry initialState cur t → normalDeduction C.tests cur →
    (∀ u ∈ us, IsGAtom S.mult S.inv S.one u ∧ KnownUpToInverse S t u) →
    ∃ t', C.Builds cur t (atomsBlock registry C.constructors cur us) t' ∧ ∀ u ∈ us, GFact.KU u ∈ t'.persistent
  | [], _, t, _, hcrit, _ => ⟨t, Builds.refl hcrit t, by simp⟩
  | u :: us, cur, t, hcur, hcrit, hus => by
      obtain ⟨t₁, b₁, hKU⟩ := C.atomBlock_builds hcur hcrit (hus u (List.mem_cons_self ..)).1
        (hus u (List.mem_cons_self ..)).2
      obtain ⟨t₂, b₂, hall⟩ := atomsBlock_builds us (b₁.ext.steps hcur) b₁.ext.criterion
        (fun v hv => ⟨(hus v (List.mem_cons_of_mem _ hv)).1,
          (hus v (List.mem_cons_of_mem _ hv)).2.mono b₁.ext.le.2⟩)
      refine ⟨t₂, b₁.trans b₂, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact b₂.ext.le.2 hKU
      · exact hall v hv

omit C in
/-- A normal form with an atom in its bag is not `one`. -/
theorem ne_one_of_numerator {x : Sig.GTerm} {L : List Sig.GTerm}
    (hperm : (gflat S.mult S.inv S.one x).1.Perm L) (hL : L ≠ []) : x ≠ .func S.one [] := by
  rintro rfl
  rw [gflat_one] at hperm
  exact hL hperm.symm.eq_nil

/-- **Multiplying atoms onto a numerator**: from a normal form `x` without a denominator, known
by construction, and atoms known by construction, the steps conclude the product, which is a
normal form without a denominator whose numerator has the atoms of `x` and the new ones. -/
theorem prodSteps_builds : ∀ (ps : List Sig.GTerm) {cur : GDetailedTrace Sig} {t : GState Sig}
    {x : Sig.GTerm} {L : List Sig.GTerm},
    GSteps registry initialState cur t → normalDeduction C.tests cur →
    registry.theory.normTerm x = x → (gflat S.mult S.inv S.one x).1.Perm L → L ≠ [] →
    (gflat S.mult S.inv S.one x).2 = [] → GFact.KU x ∈ t.persistent →
    (∀ p ∈ ps, IsGAtom S.mult S.inv S.one p ∧ GFact.KU p ∈ t.persistent) →
    ∃ t', C.Builds cur t (prodSteps registry C.constructors x ps) t' ∧ GFact.KU (prodOf registry.theory S.mult x ps) ∈ t'.persistent ∧
      registry.theory.normTerm (prodOf registry.theory S.mult x ps) = prodOf registry.theory S.mult x ps ∧
      (gflat S.mult S.inv S.one (prodOf registry.theory S.mult x ps)).1.Perm (L ++ ps) ∧
      (gflat S.mult S.inv S.one (prodOf registry.theory S.mult x ps)).2 = []
  | [], _, t, _, _, _, hcrit, hx, hperm, _, hx2, hKx, _ =>
      ⟨t, Builds.refl hcrit t, hKx, hx, by simpa [prodOf] using hperm, hx2⟩
  | p :: ps, cur, t, x, L, hcur, hcrit, hx, hperm, hL, hx2, hKx, hps => by
      obtain ⟨hpa, hKp⟩ := hps p (List.mem_cons_self ..)
      have hp : registry.theory.normTerm p = p := Known.normal hcur (.inl hKp)
      have hbp : gflat S.mult S.inv S.one p = ([p], []) := gflat_atom hpa
      have hn : multNormal S x p = true := by
        simp [multNormal, ne_one_of_numerator hperm hL, hpa.2.2, hx2, hbp]
      obtain ⟨t₁, b₁, hKU₁⟩ := C.kuMult_builds hcrit hx hp hKx hKp hn
      have hx' : registry.theory.normTerm (.func S.mult [x, p]) = gmul S.mult S.inv S.one x p :=
        C.dh.mul_normal hx hp
      obtain ⟨⟨hp1, hp2⟩, -⟩ := C.dh.normal_mult hx hp hn
      rw [hbp] at hp1 hp2
      rw [hx2] at hp2
      obtain ⟨t₂, b₂, hKU₂, hnorm, hperm₂, hden⟩ := prodSteps_builds ps
        (x := gmul S.mult S.inv S.one x p) (L := L ++ [p]) (b₁.ext.steps hcur) b₁.ext.criterion
        (by rw [← hx', registry.theory.normTerm_idempotent]) (hp1.trans (hperm.append_right [p]))
        (by simp) (by simpa using hp2.eq_nil) hKU₁
        (fun q hq => ⟨(hps q (List.mem_cons_of_mem _ hq)).1,
          b₁.ext.le.2 (hps q (List.mem_cons_of_mem _ hq)).2⟩)
      simp only [prodSteps, prodOf, hx']
      exact ⟨t₂, b₁.trans b₂, hKU₂, hnorm, by simpa using hperm₂, hden⟩

/-- The product of a nonempty list of atoms known by construction. -/
theorem prod_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction C.tests cur)
    {p : Sig.GTerm} {ps : List Sig.GTerm}
    (hatoms : ∀ u ∈ p :: ps, IsGAtom S.mult S.inv S.one u ∧ GFact.KU u ∈ t.persistent) :
    ∃ t', C.Builds cur t (prodSteps registry C.constructors p ps) t' ∧ GFact.KU (prodOf registry.theory S.mult p ps) ∈ t'.persistent ∧
      registry.theory.normTerm (prodOf registry.theory S.mult p ps) = prodOf registry.theory S.mult p ps ∧
      (gflat S.mult S.inv S.one (prodOf registry.theory S.mult p ps)).1.Perm (p :: ps) ∧
      (gflat S.mult S.inv S.one (prodOf registry.theory S.mult p ps)).2 = [] := by
  obtain ⟨hpa, hKp⟩ := hatoms p (List.mem_cons_self ..)
  have hbp : gflat S.mult S.inv S.one p = ([p], []) := gflat_atom hpa
  exact C.prodSteps_builds ps (L := [p]) hcur hcrit (Known.normal hcur (.inl hKp))
    (by rw [hbp]) (by simp) (by rw [hbp]) hKp
    (fun q hq => hatoms q (List.mem_cons_of_mem _ hq))

include C in
/-- The inverse of a product of atoms: a normal form whose bag is the product's, swapped. -/
theorem inv_prod {y : Sig.GTerm} {Q : List Sig.GTerm}
    (hy : registry.theory.normTerm y = y) (hperm : (gflat S.mult S.inv S.one y).1.Perm Q)
    (hQ : Q ≠ []) (hden : (gflat S.mult S.inv S.one y).2 = []) :
    invNormal S y = true ∧
      (gflat S.mult S.inv S.one (registry.theory.normTerm (.func S.inv [y]))).1 = [] ∧
      (gflat S.mult S.inv S.one (registry.theory.normTerm (.func S.inv [y]))).2.Perm Q := by
  have hne : (gflat S.mult S.inv S.one y).1 ≠ [] := fun h => by
    rw [h] at hperm; exact hQ hperm.symm.eq_nil
  refine ⟨by simp [invNormal, hne, hden], ?_, ?_⟩
  · rw [C.dh.inv_normal hy, C.dh.gflat_inv_normal hy]
    exact hden
  · rw [C.dh.inv_normal hy, C.dh.gflat_inv_normal hy]
    exact hperm

/-- **A group normal form is built from its atoms**, when they are known by construction. -/
theorem bagSteps_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction C.tests cur)
    {r : Sig.GTerm} (hr : registry.theory.normTerm r = r) {P Q : List Sig.GTerm}
    (hX : gflat S.mult S.inv S.one r = (P, Q))
    (hKU : ∀ u ∈ P ++ Q, GFact.KU u ∈ t.persistent) :
    ∃ t', C.Builds cur t (bagSteps registry C.constructors P Q) t' ∧ GFact.KU r ∈ t'.persistent := by
  have hred : Reduced (P, Q) := hX ▸ (C.dh.normal_bag hr).1
  have hatom : ∀ u ∈ P ++ Q, IsGAtom S.mult S.inv S.one u := fun u hu =>
    isGAtom_of_inBag (t := r) (by rw [hX]; exact List.mem_append.mp hu)
  match P, Q, hX, hKU, hred, hatom with
  | [], [], hX, _, _, _ =>
      obtain ⟨t', b, hK⟩ := C.kuConst_builds hcrit C.one_constructor C.ok.arity_one
      rw [C.dh.one, ← C.dh.eq_one_of_bag hr hX] at hK
      exact ⟨t', b, hK⟩
  | p :: ps, [], hX, hKU, _, hatom =>
      obtain ⟨t', b, hK, hnorm, hperm, hden⟩ := C.prod_builds hcur hcrit (p := p) (ps := ps)
        (fun u hu => ⟨hatom u (by simpa using hu), hKU u (by simpa using hu)⟩)
      have : prodOf registry.theory S.mult p ps = r := C.dh.ext_perm hnorm hr (by rw [hX]; exact hperm)
        (by rw [hX, hden])
      rw [this] at hK
      exact ⟨t', b, hK⟩
  | [], q :: qs, hX, hKU, _, hatom =>
      obtain ⟨t₁, b₁, hK₁, hnorm, hperm, hden⟩ := C.prod_builds hcur hcrit (p := q) (ps := qs)
        (fun u hu => ⟨hatom u (by simpa using hu), hKU u (by simpa using hu)⟩)
      obtain ⟨hinv, hz1, hz2⟩ := C.inv_prod hnorm hperm (by simp) hden
      obtain ⟨t₂, b₂, hK₂⟩ := C.kuInv_builds b₁.ext.criterion hnorm hK₁ hinv
      have : registry.theory.normTerm (.func S.inv [prodOf registry.theory S.mult q qs]) = r :=
        C.dh.ext_perm (registry.theory.normTerm_idempotent _) hr (by rw [hX, hz1])
          (by rw [hX]; exact hz2)
      rw [this] at hK₂
      exact ⟨t₂, b₁.trans b₂, hK₂⟩
  | p :: ps, q :: qs, hX, hKU, hred, hatom =>
      obtain ⟨t₁, b₁, hK₁, hxn, hxp, hxd⟩ := C.prod_builds hcur hcrit (p := p) (ps := ps)
        (fun u hu => ⟨hatom u (List.mem_append.mpr (.inl hu)),
          hKU u (List.mem_append.mpr (.inl hu))⟩)
      obtain ⟨t₂, b₂, hK₂, hyn, hyp, hyd⟩ := C.prod_builds (b₁.ext.steps hcur) b₁.ext.criterion
        (p := q) (ps := qs)
        (fun u hu => ⟨hatom u (List.mem_append.mpr (.inr hu)),
          b₁.ext.le.2 (hKU u (List.mem_append.mpr (.inr hu)))⟩)
      obtain ⟨hinv, hz1, hz2⟩ := C.inv_prod hyn hyp (by simp) hyd
      obtain ⟨t₃, b₃, hK₃⟩ := C.kuInv_builds b₂.ext.criterion hyn hK₂ hinv
      have hzn := registry.theory.normTerm_idempotent (.func S.inv [prodOf registry.theory S.mult q qs])
      -- the product of the numerator and the inverse of the denominator
      have hdisj₁ : ∀ x ∈ (gflat S.mult S.inv S.one (prodOf registry.theory S.mult p ps)).1,
          x ∉ (gflat S.mult S.inv S.one
            (registry.theory.normTerm (.func S.inv [prodOf registry.theory S.mult q qs]))).2 := by
        intro x hx₁ hx₂
        have h₁ := List.count_pos_iff.mpr (hxp.mem_iff.mp hx₁)
        have h₂ := List.count_pos_iff.mpr (hz2.mem_iff.mp hx₂)
        have := hred.disjoint x
        simp only at this
        omega
      have hdisj₂ : ∀ x ∈ (gflat S.mult S.inv S.one
            (registry.theory.normTerm (.func S.inv [prodOf registry.theory S.mult q qs]))).1,
          x ∉ (gflat S.mult S.inv S.one (prodOf registry.theory S.mult p ps)).2 := by
        intro x hx
        rw [hz1] at hx
        cases hx
      have hzone : registry.theory.normTerm (.func S.inv [prodOf registry.theory S.mult q qs]) ≠ .func S.one [] := by
        intro h
        rw [h, gflat_one] at hz2
        exact absurd hz2.symm.eq_nil (by simp)
      have hn : multNormal S (prodOf registry.theory S.mult p ps)
          (registry.theory.normTerm (.func S.inv [prodOf registry.theory S.mult q qs])) = true := by
        simp only [multNormal, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
          List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not]
        exact ⟨⟨⟨⟨ne_one_of_numerator hxp (by simp), hzone⟩, .inl hxd⟩, hdisj₁⟩, hdisj₂⟩
      obtain ⟨t₄, b₄, hK₄⟩ := C.kuMult_builds b₃.ext.criterion hxn hzn
        (b₃.ext.le.2 (b₂.ext.le.2 hK₁)) hK₃ hn
      obtain ⟨hm1, hm2⟩ := C.dh.gflat_mul_perm hxn hzn hdisj₁ hdisj₂
      have : gmul S.mult S.inv S.one (prodOf registry.theory S.mult p ps)
          (registry.theory.normTerm (.func S.inv [prodOf registry.theory S.mult q qs])) = r := by
        refine C.dh.ext_perm ?_ hr ?_ ?_
        · rw [← C.dh.mul_normal hxn hzn, registry.theory.normTerm_idempotent]
        · rw [hX]
          refine hm1.trans ?_
          rw [hz1, List.append_nil]
          exact hxp
        · rw [hX]
          refine hm2.trans ?_
          rw [hxd, List.nil_append]
          exact hz2
      rw [this] at hK₄
      exact ⟨t₄, b₁.trans (b₂.trans (b₃.trans b₄)), hK₄⟩

/-- **A group normal form whose atoms are known up to inverse is made known by construction**,
by steps none of which is an exponentiation. -/
theorem groupBlock_builds {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) (hcrit : normalDeduction C.tests cur)
    {r : Sig.GTerm} (hr : registry.theory.normTerm r = r)
    (hatoms : ∀ u, InBag u (gflat S.mult S.inv S.one r) → KnownUpToInverse S t u) :
    ∃ t', C.Builds cur t (groupBlock registry C.constructors cur r) t' ∧ GFact.KU r ∈ t'.persistent := by
  obtain ⟨t₁, b₁, hKU⟩ := C.atomsBlock_builds
    ((gflat S.mult S.inv S.one r).1 ++ (gflat S.mult S.inv S.one r).2) hcur hcrit
    (fun u hu => ⟨isGAtom_of_inBag (t := r) (List.mem_append.mp hu),
      hatoms u (List.mem_append.mp hu)⟩)
  obtain ⟨t₂, b₂, hK⟩ := C.bagSteps_builds (b₁.ext.steps hcur) b₁.ext.criterion hr rfl hKU
  exact ⟨t₂, b₁.trans b₂, hK⟩

include C in
/-- **The atoms of a product of known terms are known up to inverse** (the factor invariant). -/
theorem atoms_mult_known {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) {a b : Sig.GTerm}
    (ha : registry.theory.normTerm a = a) (hb : registry.theory.normTerm b = b)
    (hKa : Known t a) (hKb : Known t b) :
    ∀ u, InBag u (gflat S.mult S.inv S.one (registry.theory.normTerm (.func S.mult [a, b]))) →
      KnownUpToInverse S t u := by
  intro u hu
  rw [C.dh.mul_normal ha hb, gmul, gflat_gNF (atoms_gadd_gflat a b)] at hu
  rcases inBag_gadd (mem_nfPair hu) with h | h
  · exact C.factors.atoms_known hcur hKa h
  · exact C.factors.atoms_known hcur hKb h

include C in
/-- The atoms of the inverse of a known term are known up to inverse. -/
theorem atoms_inv_known {cur : GDetailedTrace Sig} {t : GState Sig}
    (hcur : GSteps registry initialState cur t) {a : Sig.GTerm}
    (ha : registry.theory.normTerm a = a) (hKa : Known t a) :
    ∀ u, InBag u (gflat S.mult S.inv S.one (registry.theory.normTerm (.func S.inv [a]))) →
      KnownUpToInverse S t u := by
  intro u hu
  rw [C.dh.inv_normal ha, C.dh.gflat_inv_normal ha] at hu
  exact C.factors.atoms_known hcur hKa hu.symm

/-! ## The closure at `exp` -/

/-- The block for a base that is no exponentiation. -/
theorem expBlock_other {acc : GDetailedTrace Sig} {b x : Sig.GTerm}
    (hb : isExp S b = false) :
    expBlock registry C.constructors acc b x = coerceTo registry acc b ++ (coerceTo registry acc x ++ [kuExp registry C.constructors b x]) := by
  unfold expBlock
  split
  · rename_i g q w
    have hg : g ≠ S.exp := by simpa [isExp] using hb
    rw [ite_eq_right hg]
  · rfl

variable {acc : GDetailedTrace Sig} {t : GState Sig}

/-- **The closure at `exp`**: on a run that meets the criterion and derives no knowledge twice,
in which the base and the exponent are known and their exponentiation's normal form is not,
the block extends the run to one in which it is. -/
theorem expBlock_extends (hacc : GSteps registry initialState acc t)
    (hcrit : normalDeduction C.tests acc) (honce : DerivedOnce acc) {b x : Sig.GTerm}
    (hb : registry.theory.normTerm b = b) (hx : registry.theory.normTerm x = x)
    (hKb : Known t b) (hKx : Known t x)
    (hnew : ¬ Known t (registry.theory.normTerm (.func S.exp [b, x]))) :
    ∃ t', Extends registry C.tests acc t (expBlock registry C.constructors acc b x) t' ∧
      Known t' (registry.theory.normTerm (.func S.exp [b, x])) := by
  have hco := C.normal.coerce_mem
  -- the exponent is not `one`, the base not `DH-neutral`: the result would be the base
  have hx1 : x ≠ .func S.one [] := by
    rintro rfl
    rw [dh_exp_one C.dh, hb] at hnew
    exact hnew hKb
  have hbn : b ≠ .func S.neutral [] := by
    rintro rfl
    rw [dh_exp_neutral C.dh] at hnew
    exact hnew hKb
  by_cases hbe : isExp S b = true
  swap
  · -- no exponentiation: `ku_exp(b, x)`
    have hbe' : isExp S b = false := by simpa using hbe
    rw [C.expBlock_other hbe']
    obtain ⟨t₁, e₁, hK₁⟩ := coerceTo_extends (D := C.tests) hco hacc hKb hcrit (fun _ h => h)
    obtain ⟨t₂, e₂, hK₂⟩ := coerceTo_extends (D := C.tests) hco hacc hKx e₁.criterion e₁.le.2
    obtain ⟨t₃, e₃, hK₃⟩ := C.kuExp_extends e₂.criterion hb hx (e₂.le.2 hK₁) hK₂
      (by simp [expNormal, hbe', hbn, hx1])
    exact ⟨t₃, e₁.trans (e₂.trans e₃), .inl hK₃⟩
  obtain ⟨q, w, rfl⟩ := isExp_iff.mp hbe
  -- the tower law, from a term whose exponentiation with `f` is the base
  have tower : ∀ c f : Sig.GTerm,
      registry.theory.normTerm (.func S.exp [c, f]) = .func S.exp [q, w] →
      registry.theory.normTerm (.func S.exp [.func S.exp [q, w], x]) =
        registry.theory.normTerm (.func S.exp
          [c, registry.theory.normTerm (.func S.mult [f, x])]) := by
    intro c f hcf
    rw [← dh_tower C.dh c f x, hcf]
  simp only [expBlock, ↓reduceIte]
  by_cases hkd : kdConcludedIn acc (.func S.exp [q, w]) = true
  · rw [ite_eq_left hkd]
    have hKD := (kd_mem_iff hacc).mpr hkd
    cases hfind : acc.find? (fun a =>
        decide (a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.exp 0) &&
          decide (GFact.KD (.func S.exp [q, w]) ∈ a.conclusion)) with
    | none =>
        -- no exponentiation concluded `KD` of the base: `d_exp_0(q^w, x)`
        simp only []
        obtain ⟨t₁, e₁, hK₁⟩ := coerceTo_extends (D := C.tests) hco hacc hKx hcrit (fun _ h => h)
        obtain ⟨t₂, e₂, hK₂⟩ := C.dExp_extends e₁.criterion hb hx (e₁.le.2 hKD) hK₁ hbe
          (fun a ha hra hc => by
            rcases List.mem_append.mp ha with ha | ha
            · have := List.find?_eq_none.mp hfind a ha
              simp [hra, hc] at this
            · unfold coerceTo at ha
              split at ha
              · cases ha
              · rw [List.mem_singleton.mp ha] at hra
                exact coerce_ne_kdTheoryRule hra)
        exact ⟨t₂, e₁.trans e₂, .inr hK₂⟩
    | some a =>
        -- `d_exp_0(c, f)` concluded `KD` of the base: one exponentiation from `c`
        simp only []
        have ha := List.mem_of_find?_eq_some hfind
        have hpa := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
        obtain ⟨hra, hca⟩ := hpa
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨s₁, s₂, hpre, htr⟩ := hacc.decompose hj
        have hth : (acc[j]).theory = registry.theory := htr.theory_eq
        have har := C.ok.arity_exp
        -- what the step read and concluded
        have hKDc : GFact.KD (registry.theory.normTerm ((acc[j]).valuation ⟨0⟩)) ∈ s₁.persistent := by
          have := deconstruction_mem_premise hra (k := 0) (by rw [har]; exact Nat.two_pos)
          rw [hth] at this
          exact htr.persistent_premise this rfl
        have hKUf : GFact.KU (registry.theory.normTerm ((acc[j]).valuation ⟨1⟩)) ∈ s₁.persistent := by
          have := deconstruction_mem_premise hra (k := 1) (by rw [har]; exact Nat.one_lt_two)
          rw [hth] at this
          exact htr.persistent_premise this rfl
        have hcf : registry.theory.normTerm (.func S.exp
            [registry.theory.normTerm ((acc[j]).valuation ⟨0⟩),
              registry.theory.normTerm ((acc[j]).valuation ⟨1⟩)]) = .func S.exp [q, w] := by
          rw [deconstruction_mem_conclusion hra, hth, GFact.KD.injEq] at hca
          rw [hca]
          refine registry.theory.normFunc_congr S.exp _ _ ?_
          simp [constructionArgs, har, List.range_succ, registry.theory.normTerm_idempotent]
        have hcexp : isExp S (registry.theory.normTerm ((acc[j]).valuation ⟨0⟩)) = true := by
          have := (hcrit.1 _ ha).2 S.exp 0 C.ok.exp (by rw [har]; exact Nat.two_pos) hra
          rw [hth] at this
          simpa [deduction, admits, S.exp_ne_inv] using this
        have hidem := registry.theory.normTerm_idempotent
        generalize hceq : registry.theory.normTerm ((acc[j]).valuation ⟨0⟩) = c at *
        generalize registry.theory.normTerm ((acc[j]).valuation ⟨1⟩) = f at *
        have hKDc' : GFact.KD c ∈ t.persistent := hacc.persistent_of_take hpre hKDc rfl
        have hKUf' : GFact.KU f ∈ t.persistent := hacc.persistent_of_take hpre hKUf rfl
        have hc : registry.theory.normTerm c = c := Known.normal hacc (.inr hKDc')
        have hf : registry.theory.normTerm f = f := Known.normal hacc (.inl hKUf')
        -- the merged exponent, by the closure at `mult`
        obtain ⟨t₁, b₁, hK₁⟩ := C.groupBlock_builds hacc hcrit (hidem (.func S.mult [f, x]))
          (C.atoms_mult_known hacc hf hx (.inl hKUf') hKx)
        -- no exponentiation of the run concluded `KD c`
        obtain ⟨t₂, e₂, hK₂⟩ := C.dExp_extends b₁.ext.criterion hc (hidem _) (b₁.ext.le.2 hKDc')
          hK₁ hcexp (fun a' ha' hra' hc' => by
            rcases List.mem_append.mp ha' with ha' | ha'
            · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ha'
              -- `KD c` was concluded before the step at `j`
              obtain ⟨l, hl, hlj, hcl, -, -⟩ := fact_origin hpre (GState.mem_def.mpr (.inr hKDc))
              by_cases hjj : j' < j
              · -- before it: the run meets the criterion
                have := List.pairwise_iff_getElem.mp hcrit.2 j' j hj' hj hjj (S.exp, S.exp)
                  (TheoryDeduction.mem_notItself.mpr ⟨List.mem_singleton_self _, rfl⟩) hra' hra
                rw [hth, hceq] at this
                exact this hc'
              · -- at it or after it: the run derives no `KD` fact twice
                have hder : (acc[j']).Derives (GFact.KD c) := by
                  refine ⟨hc', fun g hg => ?_, by simp [deconstruction_label hra']⟩
                  rw [deconstruction_mem_conclusion hra'] at hg hc'
                  rw [hg, hc']
                exact List.pairwise_iff_getElem.mp honce.2 l j' hl hj' (by omega) _ hc' rfl
                  hder hcl
            · exact b₁.noExp a' ha' hra')
        rw [← tower c f hcf] at hK₂
        exact ⟨t₂, b₁.ext.trans e₂, .inr hK₂⟩
  · -- the base is known only by construction: `ku_exp(q, w)` built it
    rw [ite_eq_right hkd]
    have hKDn : GFact.KD (.func S.exp [q, w]) ∉ t.persistent := fun h => hkd ((kd_mem_iff hacc).mp h)
    have hKU : GFact.KU (.func S.exp [q, w]) ∈ t.persistent := by
      rcases hKb with h | h
      · exact h
      · exact absurd h hKDn
    obtain ⟨hKq, hKw, hn⟩ := C.exp_built hacc hcrit hKU hKDn
    have hq : registry.theory.normTerm q = q := Known.normal hacc (.inl hKq)
    have hw : registry.theory.normTerm w = w := Known.normal hacc (.inl hKw)
    have hidem := registry.theory.normTerm_idempotent
    obtain ⟨t₁, b₁, hK₁⟩ := C.groupBlock_builds hacc hcrit (hidem (.func S.mult [w, x]))
      (C.atoms_mult_known hacc hw hx (.inl hKw) hKx)
    have htow := tower q w hb
    -- the merged exponent is not `one`: the result would be `q`, which is known
    have hk1 : registry.theory.normTerm (.func S.mult [w, x]) ≠ .func S.one [] := by
      intro h
      rw [htow, h, dh_exp_one C.dh, hq] at hnew
      exact hnew (.inl hKq)
    simp only [expNormal, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hn
    obtain ⟨t₂, e₂, hK₂⟩ := C.kuExp_extends b₁.ext.criterion hq (hidem _) (b₁.ext.le.2 hKq) hK₁
      (by simp [expNormal, hn.1.1, hn.1.2, hk1])
    rw [← htow] at hK₂
    exact ⟨t₂, b₁.ext.trans e₂, .inl hK₂⟩

/-! ## The closure -/

/-- `closureBlock` closes the known terms under the symbols of the DH group. -/
theorem closureBlock_spec :
    TheoryClosure.Spec registry C.tests (closureBlock registry C.constructors) := by
  intro acc t g args hacc hcrit honce hg hlen hargs hnew
  have hidem := registry.theory.normTerm_idempotent
  rcases C.ok.only g hg with rfl | rfl | rfl | rfl | rfl
  · rw [C.ok.arity_exp] at hlen
    match args, hlen, hargs, hnew with
    | [b, x], _, hargs, hnew =>
        simp only [closureBlock, S.exp_ne_mult, ↓reduceIte]
        exact C.expBlock_extends hacc hcrit honce (hargs b (by simp)).1 (hargs x (by simp)).1
          (hargs b (by simp)).2 (hargs x (by simp)).2 hnew
  · rw [C.ok.arity_mult] at hlen
    match args, hlen, hargs with
    | [a, b], _, hargs =>
        simp only [closureBlock, ↓reduceIte]
        obtain ⟨t', bld, hK⟩ := C.groupBlock_builds hacc hcrit (hidem (.func S.mult [a, b]))
          (C.atoms_mult_known hacc (hargs a (by simp)).1 (hargs b (by simp)).1
            (hargs a (by simp)).2 (hargs b (by simp)).2)
        exact ⟨t', bld.ext, .inl hK⟩
  · rw [C.ok.arity_inv] at hlen
    match args, hlen, hargs with
    | [a], _, hargs =>
        simp only [closureBlock, ↓reduceIte]
        obtain ⟨t', bld, hK⟩ := C.groupBlock_builds hacc hcrit (hidem (.func S.inv [a]))
          (C.atoms_inv_known hacc (hargs a (by simp)).1 (hargs a (by simp)).2)
        exact ⟨t', bld.ext, .inl hK⟩
  · rw [C.ok.arity_one] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    simp only [closureBlock, ↓reduceIte]
    obtain ⟨t', bld, hK⟩ := C.kuConst_builds hcrit C.one_constructor C.ok.arity_one
    exact ⟨t', bld.ext, .inl hK⟩
  · rw [C.ok.arity_neutral] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    simp only [closureBlock, S.one_ne_neutral.symm, ↓reduceIte]
    obtain ⟨t', bld, hK⟩ := C.kuConst_builds hcrit C.neutral_constructor C.ok.arity_neutral
    exact ⟨t', bld.ext, .inl hK⟩

/-- **The closure of the known terms under the symbols of the DH group.** -/
def closure : TheoryClosure registry C.tests where
  exists_block := ⟨_, C.closureBlock_spec⟩

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHGroup
