import TamaleanCore.Pattern

/-!
# What a normalization function has to satisfy

`TamaleanCore/DHNormalize.lean` computes a Diffie–Hellman normal form, and nothing
says what it *is*.  This module supplies the specification, and the two theorems that
make it worth discharging.

The shape is the one Bob DyLean uses (ePrint 2026/1493, §2.2, and
`DY/Bytes/NormalizationMetaTheory.lean`), restated here over `GTerm`:

* an equational theory `E` is a list of pattern pairs — metavariables are the
  equation's variables, and an instance is both sides evaluated at one valuation;
* `EquationalEq E` is the equational closure: reflexivity, symmetry, transitivity,
  congruence, and the instances of `E`;
* a **normalizing constructor** `nm : FunSym → List (GTerm) → GTerm` is a smart
  replacement for `GTerm.func`, and `norm nm` is the bottom-up traversal that applies
  it — every `nm` call therefore sees already-normalized arguments;
* `IsNormalizingFor E N` is the property that makes syntactic equality of normal forms
  *be* equality modulo `E`.

The payoff is `isNormalizingFor`: three local conditions on `nm`, none of them
mentioning the closure's induction, imply the global property.  A protocol author who
wants a new equational theory writes `nm` and discharges `Good`; exact correspondence
between its normal forms and the equation closure then follows.

Two deliberate differences from DyLean's version, both forced by this framework:

* terms here are the framework's own three-constructor `GTerm` with `List`-valued
  arguments, not an arity-indexed `Fin`-valued `Term`.  So the recursions are written
  in the mutual-with-list-helper shape (`Pattern.lean`'s discipline), which is what
  keeps them structural and hence reducible in the **kernel** — plan acceptance is a
  kernel `decide`, so a well-founded normalizer would be unusable downstream.
* `Good.eq_implies` quantifies over valuations rather than substitutions, matching
  `GTermPattern.eval`.

This module is the metatheory for constructing and certifying a normalizer; the
operational bridge is `GTheory` in `Theory.lean`.  A protocol author installs a term
normalizer (and its required laws) with `GTheory.ofNormalizer`, which lifts it to facts
and actions.  Rule projections, state/trace observations, formula equality, and
checker constraints then use normalized evaluation, so equality modulo the theory is
ordinary syntactic equality of the resulting normal forms.

One free-algebra operation deliberately cannot be inherited unchanged:
`Determinacy.eval_determines` is false modulo a non-trivial theory.  Reductions that
recover a valuation from syntactic pattern matching are therefore guarded by
`GTheory.syntacticMatching`; theory-aware reductions instead compare normalized
evaluations or emit normalized argument equations for the kernel checker.
-/

namespace TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-! ## Equational theories and their closure -/

/-- An equational theory: pairs of patterns.  Metavariables are the equation's
variables; the instances are the two sides evaluated at a common valuation. -/
abbrev Equations (TSig : GTermSignature) : Type :=
  List (GTermPattern TSig × GTermPattern TSig)

mutual

/-- Equality modulo `E`: the congruence closure of `E`'s instances. -/
inductive EquationalEq (E : Equations TSig) : GTerm TSig → GTerm TSig → Prop where
  | refl (t : GTerm TSig) : EquationalEq E t t
  | symm {s t : GTerm TSig} : EquationalEq E s t → EquationalEq E t s
  | trans {r s t : GTerm TSig} :
      EquationalEq E r s → EquationalEq E s t → EquationalEq E r t
  | congr {f : TSig.FunSym} {as bs : List (GTerm TSig)} :
      EquationalEqList E as bs → EquationalEq E (.func f as) (.func f bs)
  | equation {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ E) (tv : TermValuation TSig) :
      EquationalEq E (lhs.eval tv) (rhs.eval tv)

/-- Pointwise `EquationalEq`, for the congruence rule's argument lists. -/
inductive EquationalEqList (E : Equations TSig) :
    List (GTerm TSig) → List (GTerm TSig) → Prop where
  | nil : EquationalEqList E [] []
  | cons {a b : GTerm TSig} {as bs : List (GTerm TSig)} :
      EquationalEq E a b → EquationalEqList E as bs →
        EquationalEqList E (a :: as) (b :: bs)

end

/-! ## Normalizing constructors -/

/-- A smart replacement for `GTerm.func`, applied bottom-up by `norm`. -/
abbrev NormConstructor (TSig : GTermSignature) : Type :=
  TSig.FunSym → List (GTerm TSig) → GTerm TSig

mutual

/-- Normalize a term by rebuilding it with `nm` instead of `GTerm.func`.  Structural,
so it reduces in the kernel. -/
def norm (nm : NormConstructor TSig) : GTerm TSig → GTerm TSig
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => nm f (normList nm args)

def normList (nm : NormConstructor TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => []
  | t :: ts => norm nm t :: normList nm ts

end

@[simp] lemma normList_eq (nm : NormConstructor TSig) (ts : List (GTerm TSig)) :
    normList nm ts = ts.map (norm nm) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [normList, ih]

/-- `t` is already in normal form. -/
def IsNormalized (nm : NormConstructor TSig) (t : GTerm TSig) : Prop := norm nm t = t

/-- **The property worth having**: syntactic equality of normal forms *is* equality
modulo `E`.  Everything downstream of a normalizer needs exactly this. -/
def IsNormalizingFor (E : Equations TSig) (N : GTerm TSig → GTerm TSig) : Prop :=
  ∀ s t, EquationalEq E s t ↔ N s = N t

/-- The three local conditions on a normalizing constructor.  None mentions the
closure's induction, so they are what a protocol author actually proves.

* `eq_implies` — `nm` identifies both sides of every instance of every equation;
* `implies_eq` — `nm` only ever returns something `E`-equal to what it replaced;
* `normalizes` — `nm` applied to normalized arguments returns a normalized term. -/
structure Good (E : Equations TSig) (nm : NormConstructor TSig) : Prop where
  eq_implies : ∀ lhs rhs, (lhs, rhs) ∈ E →
    ∀ tv, norm nm (lhs.eval tv) = norm nm (rhs.eval tv)
  implies_eq : ∀ f args, EquationalEq E (.func f args) (nm f args)
  normalizes : ∀ f args, (∀ a ∈ args, IsNormalized nm a) → IsNormalized nm (nm f args)

/-! ## The two theorems -/

variable {E : Equations TSig} {nm : NormConstructor TSig}

private theorem eqList_of_pointwise :
    ∀ (args : List (GTerm TSig)), (∀ q ∈ args, EquationalEq E q (norm nm q)) →
      EquationalEqList E args (normList nm args)
  | [], _ => .nil
  | a :: as, h =>
      .cons (h a (List.mem_cons_self ..))
        (eqList_of_pointwise as fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Normalizing never leaves the equivalence class: `t ≈_E norm nm t`.  Only
`implies_eq` is needed. -/
theorem eq_norm (hg : Good E nm) : ∀ t : GTerm TSig, EquationalEq E t (norm nm t) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => exact .refl _
  | const s => exact .refl _
  | func f args ih =>
      exact .trans (.congr (eqList_of_pointwise args ih)) (hg.implies_eq f (normList nm args))

/-- Equal normal forms ⇒ `E`-equal. -/
theorem eq_of_norm_eq (hg : Good E nm) {s t : GTerm TSig}
    (h : norm nm s = norm nm t) : EquationalEq E s t :=
  .trans (h ▸ eq_norm hg s) (eq_norm hg t).symm

/-- `E`-equal ⇒ equal normal forms.  This is where `eq_implies` is spent. -/
theorem norm_eq_of_eq (hg : Good E nm) {s t : GTerm TSig}
    (h : EquationalEq E s t) : norm nm s = norm nm t := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ => normList nm as = normList nm bs) with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr _ ih => simp only [norm, ih]
  | equation hmem tv => exact hg.eq_implies _ _ hmem tv
  | nil => rfl
  | cons _ _ ih₁ ih₂ => simp only [normList, ih₁, ih₂]

/-- **Theorem 2.**  The three local conditions give the global property. -/
theorem isNormalizingFor (hg : Good E nm) : IsNormalizingFor E (norm nm) :=
  fun _ _ => ⟨norm_eq_of_eq hg, eq_of_norm_eq hg⟩

/-- **Theorem 1.**  A normalization function decides equality modulo `E`: normalize
and compare.  This is the whole reason to want one. -/
def decEquationalEq {N : GTerm TSig → GTerm TSig} (h : IsNormalizingFor E N)
    (s t : GTerm TSig) : Decidable (EquationalEq E s t) :=
  decidable_of_iff (N s = N t) (h s t).symm

/-- Normal forms are fixed points.  This is the condition `normalizes` buys, and the
reason `nm` may assume its arguments are already normalized. -/
theorem norm_idempotent (hg : Good E nm) (t : GTerm TSig) :
    norm nm (norm nm t) = norm nm t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      show norm nm (nm f (normList nm args)) = nm f (normList nm args)
      refine hg.normalizes f (normList nm args) ?_
      intro a ha
      simp only [normList_eq, List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact ih q hq

/-- …and hence `norm nm t` really is a normal form, for every `t`. -/
theorem isNormalized_norm (hg : Good E nm) (t : GTerm TSig) :
    IsNormalized nm (norm nm t) := norm_idempotent hg t

/-! ## Sanity: the free algebra is the empty theory

The degenerate instance, which also exercises every part of the interface: with no
equations and `GTerm.func` itself as the normalizing constructor, `norm` is the
identity and `≈_E` is syntactic equality.  If the definitions above were subtly wrong
this is the first thing that would break. -/

section Free

/-- `GTerm.func`, as a normalizing constructor. -/
def freeNorm (TSig : GTermSignature) : NormConstructor TSig := fun f args => .func f args

theorem norm_freeNorm (t : GTerm TSig) : norm (freeNorm TSig) t = t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      show GTerm.func f (normList (freeNorm TSig) args) = .func f args
      simp only [normList_eq]
      congr 1
      exact List.map_congr_left ih |>.trans (List.map_id _)

theorem good_free : Good ([] : Equations TSig) (freeNorm TSig) where
  eq_implies := by intro _ _ hmem; exact absurd hmem (List.not_mem_nil)
  implies_eq := fun f args => .refl _
  normalizes := fun f args _ => by simp [IsNormalized, norm_freeNorm]

/-- Modulo the empty theory, `≈` is `=`. -/
example (s t : GTerm TSig) : EquationalEq ([] : Equations TSig) s t ↔ s = t := by
  have h := isNormalizingFor (good_free (TSig := TSig)) s t
  simpa [norm_freeNorm] using h

end Free

end TamaleanCore.Normalization
