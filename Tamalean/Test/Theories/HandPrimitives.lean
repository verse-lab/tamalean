module

public import Tamalean.Metatheory.Theories.PerSymbol

/-!
# Hand-written primitives

xor at `xr` with the unit `zr`, its merge hand-written (`Merge.cancel` as a function, with the laws
`cancel_laws`), and the projection `pr(x, k) = x` at `pr`, its root hand-written (the rule's
rewriting as a function, with the laws `rootLaws_of_rules`); `zr` and `k` are free.  The table of
the four primitives has its laws by the union theorem (`laws`).  The projection is also rules at
its root (`prRules`), the model's check by `simp`.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.HandPrimitives

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.PerSymbol
open GTermPattern (x)

variable {TSig : GTermSignature} (xr zr pr k : TSig.FunSym)

/-- xor's equations besides AC. -/
def xorRules : Equations TSig := [SymbolNorm.unitEquation xr zr, (.func xr [x, x], .func zr [])]

/-- The projection's rule. -/
def prRule : GTermPattern TSig × GTermPattern TSig := (.func pr [x, .func k []], x)

/-- xor, its merge a function. -/
def xorHand : Primitive TSig :=
  .hand xr (.ac zr (some (.fn Merge.cancel))) rfl [(zr, .kept)] (xorRules xr zr)
    (by simp [SymbolNorm.equations, MergeForm.equation, xorRules])
    fun P E hx hd hR _ => by
      have hl := lookup_of_mem hx
      have hz : (zr, .kept) ∈ P.entries := hd _ (by simp)
      have hu : P.top zr [] = .func zr [] := top_kept (lookup_of_mem hz) []
      have hM : MergeLaws Merge.cancel E xr zr (layer P) (CanonAtom P.top xr zr) :=
        cancel_laws (hR _ (by simp [xorRules]))
      have hin : ∀ {f k'}, (f, k') ∈ P.entries → P.isOpaque f = false := isOpaque_of_mem
      have hunit : AgreedRule P (SymbolNorm.unitEquation xr zr) :=
        ⟨by simp [SymbolNorm.unitEquation, patInTheory, patInTheoryList, hin hx, hin hz],
          agree_unit hl hu hM⟩
      refine ⟨⟨⟨⟨hu, layer_of_mem hz⟩, hR _ (by simp [xorRules, Theories.ACU.unitEq,
        SymbolNorm.unitEquation, GTermPattern.x]), hM⟩, ?_⟩, ?_⟩
      · simpa [agreeing, SymbolNorm.equations, MergeForm.equation] using hunit
      · simp only [xorRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq]
        exact ⟨hunit, by simp [patInTheory, patInTheoryList, hin hx, hin hz],
          agree_cancel hl rfl hu (cancel_laws (hR _ (by simp [xorRules])))⟩

/-- The projection, its root a function. -/
def prHand : Primitive TSig :=
  .hand pr (.root (.fn ((RootForm.rules [prRule pr k]).rewrite pr))) rfl [(k, .kept)]
    [prRule pr k] (by simp [SymbolNorm.equations, RootForm.equations])
    fun P E hp hd hR _ => by
      have hk : (k, .kept) ∈ P.entries := hd _ (by simp)
      have hs : SimpleRule P pr (prRule pr k) :=
        ⟨⟨_, rfl, ⟨trivial, ⟨hk, trivial⟩, trivial⟩⟩, trivial, by simp [prRule]⟩
      refine ⟨⟨rootLaws_of_rules (fun e he => ?_) fun e he σ => ?_, by
        simp [agreeing, SymbolNorm.equations, RootForm.equations]⟩, fun e he => ?_⟩
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      · exact rootRule_of_simple hs
      · exact EquationalEq.equation (hR _ (by simp)) σ
      · exact ⟨by simp [prRule, patInTheory, patInTheoryList, isOpaque_of_mem hp,
            isOpaque_of_mem hk], agree_root (lookup_of_mem hp) (fun _ => rfl) (by simp) hs
            (by simp)⟩

/-- The projection as rules at its root, the model's check by `simp`. -/
def prRules : Primitive TSig :=
  .rulesAt pr [prRule pr k] [k] (by simp [Primitive.rulesAtB, simpleRuleB, prRule, patInTheory,
    patInTheoryList])

/-- The primitives. -/
def primitives : List (Primitive TSig) :=
  [xorHand xr zr, .free zr, prHand pr k, .free k]

/-- The theory's equations: AC at `xr`, xor's and the projection's. -/
def equations : Equations TSig :=
  Tamalean.Spec.Theories.AC.equations xr ++ xorRules xr zr ++ [prRule pr k]

/-- **The table of the four primitives has its laws**, by the union theorem. -/
theorem laws (h : [xr, zr, pr, k].Nodup) :
    Laws (Primitive.table (primitives xr zr pr k) h) (equations xr zr pr k)
      (xorRules xr zr ++ [prRule pr k]) := by
  primitive_laws (primitives xr zr pr k) h [primitives, equations, xorHand, prHand, xorRules,
    prRule]

/-- So its normalizer is certified. -/
theorem cert (h : [xr, zr, pr, k].Nodup) :
    NormalizerCert (equations xr zr pr k) (Primitive.table (primitives xr zr pr k) h).top :=
  Theories.PerSymbol.cert (laws xr zr pr k h)

end Tamalean.Test.Theories.HandPrimitives
