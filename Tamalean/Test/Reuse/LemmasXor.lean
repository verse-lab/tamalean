module

public import Tamalean.Examples.Xor.ExposureLaw
public import Tamalean.Examples.Xor.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Xor.ExposureLaw
meta import Tamalean.Examples.Xor.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# LAK06: reusing a lemma modulo xor

Tamarin instantiates a reuse lemma whenever its guard matches the constraint system's actions
modulo AC, on terms it keeps in normal form for the rest of the theory: `k ⊕ r ⊕ r` is only
ever `k`.  The search does the same (`Refutation.Search.matchActModE`), and the checker accepts
the instance because it compares the instantiated guard with the observation modulo the theory
(`Refutation.Checker.atomEquiv`).

* `create_unique`: a key is created once.  `certify` proves it over the model's graph
  sources: both `setup` steps consume `Fr(k)`.
* `create_unique_xor`: the same for a second creation whose key is written `k ⊕ (r ⊕ r)`,
  which is `k` by nilpotence and the unit law.  `certify with [createUnique]` proves it as it
  proves `create_unique`, without the seeded lemma: the checker writes the goal's context in
  normal form (`Constraint.toNormal`), where the second key is `k` too.  The matcher's
  instances modulo xor are the `decide` tests below.

These are tests of the matcher.  Tamarin rejects `create_unique_xor` and the lemma `fHash`
below as ill-formed: `⊕` is a reducible symbol of its xor theory (`xorReducibleFunSig`,
`Term/Maude/Signature.hs`), and a formula may not contain one (`Theory/Tools/Wellformedness.hs`).
They, and the hand-built contexts below, put side by side two forms of one term that a
well-formed statement meets only after solving; `Tamalean.Test.Reuse.LemmasDH` has such a
well-formed case.

The `decide` tests below evaluate the search's move (`saturationMove?`) and the checker's step
in the kernel, on hand-built contexts: nilpotence under pairs, the unit, and a guard with xor
structure whose variable takes the rest of an xor by AC matching.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Reuse.LemmasXor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Examples.Xor Tamalean.Examples.Xor.LAK06

/-- A key is created once. -/
theorem create_unique : model.Holds (tamarinFormula
    All k #i #j. Create(k) @ #i & Create(k) @ #j ==> #i = #j) := by
  certify

/-- `create_unique`, ready to be seeded. -/
def createUnique : ReusableLemma registry :=
  ReusableLemma.ofHolds ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp create_unique)

/--
warning: certify: the lemma `create_unique_xor` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?1` in `∃ ?1 #0 #1. Create(?0) @ #0 ∧ Create(xor(?0, xor(?1, ?1))) @ #1 ∧ #0 ≠ #1`.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
-/
#guard_msgs (warning) in
/-- The same, for a second creation whose key is written `k ⊕ (r ⊕ r)`, which the goal's context
writes `k`: proved as `create_unique` is, the seeded lemma unused. -/
theorem create_unique_xor : model.Holds (tamarinFormula
    All k r #i #j. Create(k) @ #i & Create(xor(k, xor(r, r))) @ #j ==> #i = #j) := by
  certify with [createUnique]

#print axioms create_unique
#print axioms create_unique_xor

/-! ## The search's instance, in the kernel -/

section Matching

open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def cst (s : String) : S.GTermPattern := .const s
private def xr (a b : S.GTermPattern) : S.GTermPattern := .func Fun.xor [a, b]
private def pr (a b : S.GTermPattern) : S.GTermPattern := .func Fun.pair [a, b]
private def hh (a : S.GTermPattern) : S.GTermPattern := .func Fun.h [a]

/-- A lemma as it is seeded: its binders moved above the test contexts' variables. -/
private def seed (f : TraceFormula S) : NNFFormula S :=
  (f.toNNF true).mapVars (shiftM 50) (shiftT 50)

/-- The move is the instance of `φ` at `σ`/`ρ`. -/
private def isInstance (φ : NNFFormula S) (σ : Bindings S) (ρ : List (TimeMetaId × TimeMetaId)) :
    Option (Refutation.Reduction S) → Bool
  | some (.instantiate φ' σ' ρ') => decide (φ' = φ ∧ σ' = σ ∧ ρ' = ρ)
  | _ => false

/-- The theory's AC symbol is `⊕`, and `?2 ⊕ ?1 ⊕ ?2` is `?1` in normal form. -/
example : acSymbols registry.theory = [Fun.xor] := by decide
example : normPat registry.theory (xr (xr (mv 2) (mv 1)) (mv 2)) = mv 1 := by decide

/-- `Create(k) @ #i & Running(<'R', 'T', k, t>) @ #j ==> #i < #j`.  Not a lemma of the model:
the checker instantiates whatever universal the context holds, and here every disjunct is
refuted. -/
private def fTag : TraceFormula S := tamarinFormula
  All k t #i #j. Create(k) @ #i & Running(⟨"R", ⟨"T", ⟨k, t⟩⟩⟩) @ #j ==> #i < #j

private def run (k t : S.GTermPattern) : GActionPattern S :=
  .ProtoAction .Running [pr (cst "R") (pr (cst "T") (pr k t))]

private def ρ2 : List (TimeMetaId × TimeMetaId) := [(⟨51⟩, ⟨2⟩), (⟨50⟩, ⟨1⟩)]

/-- `Create(?1)` and a run with the key `?1 ⊕ (?2 ⊕ ?2)`, the run first. -/
private def ctxN : Ctx S :=
  [.formula (seed fTag), .observed (.ProtoAction .Create [mv 1]) ⟨1⟩,
   .observed (run (xr (mv 1) (xr (mv 2) (mv 2))) (mv 3)) ⟨2⟩, .ltIdx ⟨2⟩ ⟨1⟩]

/-- Syntactically, the guard's `Running` at `k := ?1` does not match. -/
example : matchActionPat (run (mv 50) (mv 51)) (run (xr (mv 1) (xr (mv 2) (mv 2))) (mv 3))
    [(⟨50⟩, mv 1)] = none := by decide

/-- Modulo xor it does (nilpotence and the unit): the search takes the instance, and the
checker refutes both guards and the consequence, so the branch closes. -/
example : isInstance (seed fTag) [(⟨51⟩, mv 3), (⟨50⟩, mv 1)] ρ2
    (saturationMove? registry ctxN {}) = true := by decide
example : checkReduction registry ctxN
    (.instantiate (seed fTag) [(⟨51⟩, mv 3), (⟨50⟩, mv 1)] ρ2) =
    some [] := by decide

/-- The unit alone: a key `?1 ⊕ zero`. -/
example : isInstance (seed fTag) [(⟨51⟩, mv 3), (⟨50⟩, mv 1)] ρ2
    (saturationMove? registry
      [.formula (seed fTag), .observed (.ProtoAction .Create [mv 1]) ⟨1⟩,
       .observed (run (xr (mv 1) (.func Fun.zero [])) (mv 3)) ⟨2⟩, .ltIdx ⟨2⟩ ⟨1⟩] {}) =
    true := by decide

/-- A guard with xor structure, `K(h(x ⊕ k))`: against `K(h(?2 ⊕ (?1 ⊕ ?3)))` with `k := ?1`,
AC matching gives `x` the rest, `?2 ⊕ ?3`. -/
private def fHash : TraceFormula S := tamarinFormula
  All k x #i #j. Create(k) @ #i & K(h(xor(x, k))) @ #j ==> #i < #j

example : isInstance (seed fHash) [(⟨51⟩, xr (mv 2) (mv 3)), (⟨50⟩, mv 1)] ρ2
    (saturationMove? registry
      [.formula (seed fHash), .observed (.ProtoAction .Create [mv 1]) ⟨1⟩,
       .observed (.K (hh (xr (mv 2) (xr (mv 1) (mv 3))))) ⟨2⟩, .ltIdx ⟨2⟩ ⟨1⟩] {}) =
    true := by decide

end Matching

end Tamalean.Test.Reuse.LemmasXor
