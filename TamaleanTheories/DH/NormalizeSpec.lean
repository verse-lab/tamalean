import Mathlib.Data.List.Basic
import TamaleanTheories.DH.Normalize
import TamaleanCore.Theory.ACNormalizeSpec
import TamaleanCore.Theory.SpineSpec
import TamaleanCore.Theory.NormalizationSpec

open TamaleanCore

/-!
# The DH normalizer, against the specification

`DH/Normalize.lean` computes a normal form for exponent commutativity;
`NormalizationSpec.lean` says what a normal form has to be.  This file discharges the
obligation, and so answers what `dhNorm` *is*:

    dhNorm exp s = dhNorm exp t  ↔  s ≈ t  modulo  exp(exp(b, x), y) = exp(exp(b, y), x)

(`dhNorm_isNormalizingFor`), from which `decEquationalEq` gives a decision procedure for
the theory (`decDhEq`).  This is the step Bob DyLean's `NormalizationMetaTheory.lean`
sets up and never takes: it proves the two theorems and never instantiates
`NormConstructorGood` for `dh` or anything else.

This is intentionally the DH fragment represented by the current protocol signature,
not Tamarin's full `diffie-hellman` algebra: it has a designated binary `exp` symbol
and the commutation equation above, but introduces no exponent multiplication,
inverse, unit, or their associated equations.  Any other function symbols are opaque
to `dhNorm`.

Four independent pieces, in the order they are consumed:

* `§1` — the term order really is a total order: `cmp_eq_iff`, `cmp_swap`,
  `le_total`/`le_antisymm`/`le_trans`.  `funIdx_inj` is what makes `cmp_eq_iff`'s
  forward direction go through in the `func`/`func` case, and hence `le_antisymm` —
  this is the part that a `funName` comparison could not supply.
* `Insert` — `sortedInsert` commutes, for *any* list (sortedness is not needed).
  It needs the order total, antisymmetric and transitive; the mixed case genuinely
  needs transitivity.
* `Spine` — the `spineOf`/`rebuild` algebra, and `NormalizerCert.stays_equal`: reordering a
  tower's exponents is a chain of instances of the one equation.  No order facts.
* `Fix` — `dhNorm = norm dhTop`, and `NormalizerCert.output_normal`.  The invariant that makes it
  work is `Canon`: a structural predicate satisfied by every output of `norm`, hence by
  every fixed point, which is how "a normalized base has a sorted spine" is *proved*
  rather than assumed.

The order (`§1`), insertion (`Insert`), and the spine/`Canon` development (`Spine`,
`Fix`) are generic in the symbol and now live in `TamaleanCore/Theory/TermOrder.lean`,
`SortedInsert.lean`, `Spine.lean`, `SpineSpec.lean`; the DH namespaces below re-export
them, so every `DH.`-qualified name is the same constant it always was.

`§5` is now a **corollary section**.  `dhNorm exp` is *defined* as
`AC.acNorm (AC.towerSpec₁ exp)` — the spine engine of `TamaleanCore/Theory/ACNormalize.lean` at its
one-declaration, base-not-in-the-bag instance — so `dhEq`/`dhTop` are that instance's
equations and constructor, and `dhTop_cert`, `dhNorm_isNormalizingFor`, `decDhEq`,
`dhNorm_idempotent` are one line each: the generic `AC.acTop_cert_of_noAC` &co. at
`AC.towerSpec₁ exp`, whose single declaration is a tower (`AC.noAC_towerSpec₁`).  The
`NormalizerCert.equations_agree` argument — both sides of the equation normalize to the same tower
because `spineOf` undoes `rebuild` and the two insertions commute — is `AC`'s
`acTop_eq_implies_of_noAC`, stated for any number of tower declarations.  Every
statement in this file is unchanged; only the proofs moved.

`DH.theory` is the operational installation of this certified normalizer.  Once a
registry selects it, rule premises, labels, conclusions, state/trace queries, formula
equality, and checker constraints are evaluated through the DH normal form; the
remaining membership and equality tests are syntactic.  `clashDH` supplies the
corresponding sound non-coincidence test.

Syntactic pattern matching is not itself made modulo DH:
`Determinacy.eval_determines` is *false* for a non-trivial theory.  Reductions that
depend on recovering a valuation from such a match remain guarded, while theory-aware
paths compare normalized evaluations or generate normalized argument equations.
-/


/-! ## §1 The term order is a total order -/

/-!
# The structural term order of `DH/Normalize` is a genuine total order

`cmp` / `le` from `TamaleanCore/Theory/TermOrder.lean` (re-exported by `DH/Normalize.lean`) are shown here to be a decidable
linear order on ground terms: `cmp` is antisymmetric (`cmp_swap`), identifies exactly
equal terms (`cmp_eq_iff`) and is transitive (`cmp_lt_trans`), so `le` is reflexive,
total, antisymmetric and transitive.  These are what makes `sortedInsert` produce a
canonical exponent list, hence what makes `dhNorm` a normal form.
-/

namespace TamaleanTheories.DH

open TamaleanCore

variable {TSig : GTermSignature}

/-! The order and its total-order proof now live in `TamaleanCore/Theory/TermOrder.lean`; these
are aliases of those constants, so every `DH.`-qualified name below is unchanged. -/

export TamaleanCore.TermOrder (funIdx_inj cmpList_eq_iff_aux cmp_eq_iff cmpList_eq_iff
  then_swap cmpList_swap_aux cmp_swap cmpList_swap cmpList_lt_trans_aux cmp_lt_trans
  cmpList_lt_trans le_refl le_total le_antisymm le_trans)

end TamaleanTheories.DH

/-! ## The shared target's definitions (group A does not use them, but they fix the
statement of the theory this order serves). -/

/-! ## §2 Sorted insertion commutes -/

/-!
# Group B: `sortedInsert` commutes (plus length / membership)

All order facts are taken as explicit hypotheses so this file is independent of
the concrete `le`/`cmp` on `GTerm`.
-/

open TamaleanCore TamaleanTheories.DH TamaleanCore.Normalization

namespace TamaleanTheories.DH.Insert

variable {TSig : GTermSignature}

/-! ## Shared target definitions (each group carries its own copy) -/

def dhEq {TSig : GTermSignature} (exp : TSig.FunSym) : Equations TSig :=
  [(.func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
    .func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩])]

def dhTop {TSig : GTermSignature} (exp : TSig.FunSym) : NormConstructor TSig :=
  fun f args => canonTop exp (.func f args)

/-! The insertion lemmas now live in `TamaleanCore/Theory/SortedInsert.lean`; these are aliases
of those constants. -/

export TamaleanCore.Sorted (sortedInsert_nil sortedInsert_cons sortedInsert_length
  mem_sortedInsert)

/-- `sortedInsert` commutes, for *any* list, under abstract order hypotheses
(`Sorted.sortedInsert_comm_of`). -/
alias sortedInsert_comm := TamaleanCore.Sorted.sortedInsert_comm_of

end TamaleanTheories.DH.Insert

/-! ## §3 The spine algebra, and `stays_equal` -/

/-!
# Group C: the spine algebra and `NormalizerCert.stays_equal` for the DH exponent theory.
-/

namespace TamaleanTheories.DH.Spine

open TamaleanCore TamaleanTheories.DH TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- The DH exponent-commutativity theory: `exp(exp(b,x),y) = exp(exp(b,y),x)`. -/
abbrev dhEq (exp : TSig.FunSym) : Equations TSig := TamaleanCore.Spine.towerEq exp

/-- The normalizing constructor: build with `func`, then canonicalize the top spine. -/
abbrev dhTop (exp : TSig.FunSym) : NormConstructor TSig := TamaleanCore.Spine.towerTop exp

/-- `t` is an application of the designated exponentiation symbol. -/
abbrev IsExpApp (exp : TSig.FunSym) (t : GTerm TSig) : Prop := TamaleanCore.Spine.IsApp exp t

/-! The spine algebra now lives in `TamaleanCore/Theory/SpineSpec.lean`, generic in the symbol;
these are aliases of those constants. -/

export TamaleanCore.Spine (rebuild_nil rebuild_append_one rebuild_cons spineOf_exp
  spineOf_fresh spineOf_const spineOf_nil spineOf_one spineOf_many spineOf_of_not_expApp
  spineOf_fst_not_expApp rebuild_spineOf spineOf_rebuild eq_rebuild_congr eq_swap_last
  eq_rebuild_move_last eq_rebuild_sortedInsert canonTop_exp)

/-- `NormalizerCert.stays_equal` for `dhEq`: `Spine.towerTop_stays_equal` at `exp`. -/
alias dhTop_stays_equal := TamaleanCore.Spine.towerTop_stays_equal

end TamaleanTheories.DH.Spine

/-! ## §4 Fixed points, and `output_normal` -/

/-!
# Group D: `dhNorm` is `norm dhTop`, and normal forms are fixed points

Two results:

* `dhNorm_eq_norm` — the existing `dhNorm` *is* `norm (dhTop exp)`, so the specification
  in `NormalizationSpec.lean` really talks about the implemented normalizer;
* `dhTop_output_normal` — the `NormalizerCert.output_normal` field: `dhTop exp` applied to already
  normalized arguments returns a fixed point of `norm (dhTop exp)`.

The order facts about `DH.le` (totality, transitivity, antisymmetry) are taken as
explicit hypotheses; they are proved elsewhere.
-/

namespace TamaleanTheories.DH.Fix

open TamaleanCore TamaleanTheories.DH TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- The DH exponent-commutativity theory `exp(exp(b,x),y) = exp(exp(b,y),x)`. -/
abbrev dhEq (exp : TSig.FunSym) : Equations TSig := TamaleanCore.Spine.towerEq exp

/-- The normalizing constructor for `dhEq`: `canonTop` on the rebuilt application. -/
abbrev dhTop (exp : TSig.FunSym) : NormConstructor TSig := TamaleanCore.Spine.towerTop exp

/-- `t` is a two-argument application of `exp` — exactly the shape `spineOf` and
`canonTop` look through. -/
abbrev IsExpApp (exp : TSig.FunSym) (t : GTerm TSig) : Prop := TamaleanCore.Spine.IsApp exp t

/-! ## 1. `dhNorm` is `norm (dhTop exp)` -/

/-- **The bridge**: the implemented `dhNorm` is the specification's `norm` for the
normalizing constructor `dhTop`.

`dhNorm exp` is *defined* as `AC.acNorm (AC.towerSpec₁ exp)`, so this is the spine
engine's own bridge `AC.acNorm_towerSpec₁` — `acTop (towerSpec₁ exp) = Spine.towerTop exp` —
read at `t`.  (It is not `rfl`: `ACSpec.declFor`'s `List.find?` and `canonTop`'s
`if f = exp` are not definitionally equal at a variable head.) -/
theorem dhNorm_eq_norm (exp : TSig.FunSym) (t : GTerm TSig) :
    dhNorm exp t = norm (dhTop exp) t :=
  congrFun (AC.acNorm_towerSpec₁ exp) t

/-! ## 2–5. Plumbing, sorted lists, `Canon`, and `output_normal`

All generic in the symbol, and now living in `TamaleanCore/Theory/SpineSpec.lean` (the spine
plumbing and the `Canon` development) and `TamaleanCore/Theory/SortedInsert.lean` (sorted
lists).  These are aliases of those constants. -/

export TamaleanCore.Spine (spineOf_exp spineOf_ne spineOf_len canonTop_exp canonTop_ne
  canonTop_len rebuild_nil rebuild_append_one not_expApp_of_len not_expApp_of_ne
  not_expApp_fresh not_expApp_const spineOf_of_not_expApp spineOf_fst_not_expApp
  rebuild_spineOf snocRec spineOf_rebuild rebuild_inj Canon CanonList canonList_iff
  canon_func canon_norm_eq canon_spine canon_rebuild canon_canonTop canon_norm
  canon_of_isNormalized norm_rebuild_of_sorted)

export TamaleanCore.Sorted (Sorted sorted_nil sorted_cons sorted_append_one sortedInsert_mem
  sortedInsert_sorted sortedInsert_eq_append)

/-- **`NormalizerCert.output_normal` for `dhTop`**: `Spine.towerTop_output_normal` at `exp`. -/
alias dhTop_output_normal := TamaleanCore.Spine.towerTop_output_normal

end TamaleanTheories.DH.Fix

/-! ## §5 The obligation, discharged -/

namespace TamaleanTheories.DH

open TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- The DH equational theory: one equation, exponent commutativity — the equations
of the one-declaration spine specification `AC.towerSpec₁ exp`. -/
abbrev dhEq (exp : TSig.FunSym) : Equations TSig := (AC.towerSpec₁ exp).equations

/-- The DH normalizing constructor: the spine engine's, at `AC.towerSpec₁ exp`. -/
abbrev dhTop (exp : TSig.FunSym) : NormConstructor TSig := AC.acTop (AC.towerSpec₁ exp)

/-! `sortedInsert` commutes — `Sorted.sortedInsert_comm`, §2 with §1's order facts
supplied; re-exported. -/
export TamaleanCore.Sorted (sortedInsert_comm)

/-- `NormalizerCert.equations_agree`: both sides of the equation normalize to the same tower.

`spineOf` undoes `rebuild` (§3), so each side is the common base with the two exponents
inserted in the opposite order — and the insertions commute (§2).  This is the
condition the ordering fix was for: with a non-antisymmetric order the two insertion
orders give different lists, and the two sides get different normal forms.

The argument is `AC.acTop_eq_implies_of_noAC`, at the one-declaration spec. -/
theorem dhTop_equations_agree (exp : TSig.FunSym) :
    ∀ lhs rhs, (lhs, rhs) ∈ dhEq exp →
      ∀ tv, norm (dhTop exp) (lhs.eval tv) = norm (dhTop exp) (rhs.eval tv) :=
  AC.acTop_eq_implies_of_noAC (AC.towerSpec₁ exp) (AC.noAC_towerSpec₁ exp)

/-- **`canonTop` is a good normalizing constructor for the DH theory.**  All three
conditions of `Normalization.NormalizerCert`, none of them assumed — the spine engine's
`AC.acTop_cert_of_noAC` at `AC.towerSpec₁ exp`, whose single declaration is a tower. -/
theorem dhTop_cert (exp : TSig.FunSym) : NormalizerCert (dhEq exp) (dhTop exp) :=
  AC.acTop_cert_of_noAC (AC.towerSpec₁ exp) (AC.noAC_towerSpec₁ exp)

/-- **The payoff.**  `dhNorm` decides equality modulo exponent commutativity:
`dhNorm exp s = dhNorm exp t` *is* `s ≈ t` modulo `exp(exp(b,x),y) = exp(exp(b,y),x)`. -/
theorem dhNorm_isNormalizingFor (exp : TSig.FunSym) :
    IsNormalizingFor (dhEq exp) (dhNorm exp) :=
  AC.acNorm_isNormalizingFor_of_noAC (AC.towerSpec₁ exp) (AC.noAC_towerSpec₁ exp)

/-- …so the theory is decidable: normalize and compare. -/
def decDhEq (exp : TSig.FunSym) (s t : GTerm TSig) :
    Decidable (EquationalEq (dhEq exp) s t) :=
  decEquationalEq (dhNorm_isNormalizingFor exp) s t

/-- …and `dhNorm` really does produce normal forms. -/
theorem dhNorm_idempotent (exp : TSig.FunSym) (t : GTerm TSig) :
    dhNorm exp (dhNorm exp t) = dhNorm exp t :=
  AC.acNorm_idempotent_of_noAC (AC.towerSpec₁ exp) (AC.noAC_towerSpec₁ exp) t

end TamaleanTheories.DH

/-! ## §6 The payoff, concretely

A two-symbol signature, and the DH identity decided by `decide` in the kernel.  The
`↔` is doing real work in both directions: it proves the identities *and* refutes a
non-identity, which a one-directional "normalizing is sound" lemma could not. -/

namespace TamaleanTheories.DH.Demo

open TamaleanCore TamaleanTheories.DH TamaleanCore.Normalization

inductive F | e
  deriving DecidableEq

/-- One binary symbol, `exp`. -/
def sig : GTermSignature where
  FunSym := F
  funArity | .e => 2
  funName | .e => "exp"
  funSymbols := [.e]

private abbrev T := GTerm sig
private def g : T := .const "g"
private def a : T := .fresh 0
private def b : T := .fresh 1
private def c : T := .fresh 2
private def ex (s t : T) : T := .func .e [s, t]

-- `(g^a)^b` and `(g^b)^a` share a normal form …
example : dhNorm F.e (ex (ex g a) b) = dhNorm F.e (ex (ex g b) a) := by decide

-- … and are therefore equal modulo the theory.
example : EquationalEq (dhEq F.e) (ex (ex g a) b) (ex (ex g b) a) :=
  (dhNorm_isNormalizingFor F.e (ex (ex g a) b) (ex (ex g b) a)).mpr (by decide)

/-- Iterated towers too — any permutation of the exponents.  This is the case a
single commutativity rewrite does not reach, and where flatten-and-sort earns its
keep. -/
example : EquationalEq (dhEq F.e) (ex (ex (ex g a) b) c) (ex (ex (ex g c) a) b) :=
  (dhNorm_isNormalizingFor F.e (ex (ex (ex g a) b) c) (ex (ex (ex g c) a) b)).mpr (by decide)

/-- And the other direction: distinct exponents are *not* identified.  This is what
makes the theory a theory rather than a collapse — it needs the `←` of the
biconditional, which is exactly what `NormalizerCert` buys and a soundness-only lemma does not. -/
example : ¬ EquationalEq (dhEq F.e) (ex g a) (ex g b) := by
  intro h
  have h' := (dhNorm_isNormalizingFor F.e (ex g a) (ex g b)).mp h
  revert h'
  decide

end TamaleanTheories.DH.Demo
