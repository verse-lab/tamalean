import TamaleanTheories.DH.Theory
import TamaleanCore.Proof.Sources.TheorySources

open TamaleanCore

/-!
# DH source lemmas

The theory-generic source lemmas of `TamaleanCore.Proof.Sources.TheorySources`, instantiated at the
DH carrier `TamaleanTheories.DH.theory`: every constructor but `exp` is injective modulo
DH (`theory_headInjective`), and `KU` of such a constructor was coerced from `KD` or
built from `KU` of its arguments (`ku_nonExp_sources`).
-/

namespace TamaleanTheories.DH

open TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-- The DH spec declares only `exp`. -/
theorem spec_declFor_ne {TSig : GTermSignature} (exp f : TSig.FunSym) (hf : f ≠ exp) :
    (AC.towerSpec₁ exp).declFor f = none := by
  simp [AC.ACSpec.declFor, AC.towerSpec₁, Ne.symm hf]

/-- **Every constructor but `exp` is injective modulo DH.**  At `exp` this is false:
`(g^x)^y` and `(g^y)^x` share a normal form with different arguments. -/
theorem theory_headInjective (Sig : GProtocolSignature) (exp : Sig.FunSym) :
    AtomicSources.HeadInjective (theory Sig exp) (fun f => decide (f ≠ exp)) := by
  intro f hf as bs hlen heq p hp
  have hf' : f ≠ exp := by simpa using hf
  exact GTheory.ofACSpec_headInjective (AC.towerSpec₁ exp) f
    (by simp [spec_declFor_ne exp f hf']) as bs hlen heq p hp

/-- `ku_opaque_sources` at the DH theory: every constructor but `exp`. -/
theorem ku_nonExp_sources
    {registry : GRuleRegistry Sig} {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    {exp : Sig.FunSym} (hth : registry.theory = theory Sig exp)
    (f : Sig.FunSym) (hf : f ≠ exp) (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      ∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a) := by
  have hnone : (AC.towerSpec₁ exp).declFor f = none := spec_declFor_ne exp f hf
  refine ku_opaque_sources hstd ?_ f ?_ args htr hpre hKU
  · intro t; rw [hth]; exact AC.topShape_acNorm _ t
  · intro as; rw [hth]; exact GTheory.ofACSpec_normFunc_argwise _ hnone as

end TamaleanTheories.DH
