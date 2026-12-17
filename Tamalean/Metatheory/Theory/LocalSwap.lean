module

public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theory.UnionNormalForm

/-!
# The swap's theory law in local form

The bridge from the textbook attacker asks, at each symbol of the model's theory, that
normalizing commute, up to normalization, with every map that commutes with the theory's symbols
(`GTheory.SwapLaw.theory`).  Each builtin proves it today for the carrier of its own rewrite
theory (`Xor.Swap.swapLaw`, `DHGroup.Swap.swapLaw`, `DHModule.Swap.swapLaw`).

**The local form** (`RTheory.LocalSwapAt`) states the law at a symbol of a theory `R` for every
normalizer that agrees with `R` there: one whose results are canonical for `R`, that is `R`'s
constructor at `R`'s symbols, and that is idempotent.  It does not mention any other symbol.

**Why a union needs it**: the normalizer of a union, or of a theory under a model's destructor
layer, agrees with each component at that component's symbols, so a law stated in local form holds
there with no further proof (`RTheory.withDestructors_localSwapAt`; for a union, `JoinLaws.lean`),
and nothing is proved per pair of theories.

A symbol has its law in local form or is a union (`RTheory.UnionAt`, multiset's symbol, whose law
holds for every theory where it is a union); `RTheory.SwapAtEach` asks one of the two at every
symbol of the theory.  Each theory proves it next to its own swap law.

Nothing in the search or the frontend uses the local form yet: the frontend still reads each
builtin's carrier-level law.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

/-- **The swap's theory law at `f`, for every normalizer that agrees with `R` at its symbols.** -/
def RTheory.LocalSwapAt (R : RTheory TSig) (f : TSig.FunSym) : Prop :=
  ∀ N : GTerm TSig → GTerm TSig, (∀ t, Canon R.top (N t)) →
    (∀ g, R.isOpaque g = false → ∀ args, N (.func g args) = R.top g (args.map N)) →
    (∀ t, N (N t) = N t) →
    ∀ β : GTerm TSig → GTerm TSig,
      (∀ g, R.isOpaque g = false → ∀ args, β (.func g args) = .func g (args.map β)) →
      ∀ args : List (GTerm TSig), (∀ a ∈ args, N a = a) →
        N (β (N (.func f args))) = N (.func f (args.map β))

/-- **Each symbol of the theory has its swap law**, in local form or as a union. -/
def RTheory.SwapAtEach (R : RTheory TSig) : Prop :=
  ∀ f, R.isOpaque f = false → R.LocalSwapAt f ∨ R.UnionAt f

/-- **The local swap law survives a destructor layer.** -/
theorem RTheory.withDestructors_localSwapAt (R : RTheory TSig) (D : DestructorRules TSig)
    (hc : R.Composable) (hd : D.DisjointFrom R) {f : TSig.FunSym} (h : R.LocalSwapAt f) :
    (RTheory.withDestructors R D hc hd).LocalSwapAt f := by
  intro N hN hT hI β hβ args hargs
  change ∀ t, Canon (destrTop R D) (N t) at hN
  change ∀ g, destrOpaque R D g = false → ∀ args, N (.func g args) = destrTop R D g (args.map N)
    at hT
  change ∀ g, destrOpaque R D g = false → ∀ args, β (.func g args) = .func g (args.map β) at hβ
  refine h N (fun t => canon_c_to_r R D hd (hN t)) (fun g hg args => ?_) hI β
    (fun g hg => hβ g (by simp [destrOpaque, hg])) args hargs
  rw [hT g (by simp [destrOpaque, hg]), destrTop_of_none R D (ruleFor_of_inTheory R D hd hg)]

/-- **The swap's theory law of a theory's own normalizer**, at a symbol with the local law. -/
theorem RTheory.swap_of_localSwapAt (R : RTheory TSig) (htop : TopCanon R.top) {f : TSig.FunSym}
    (h : R.LocalSwapAt f) (β : GTerm TSig → GTerm TSig)
    (hβ : ∀ g, R.isOpaque g = false → ∀ args, β (.func g args) = .func g (args.map β))
    (args : List (GTerm TSig)) (hargs : ∀ a ∈ args, norm R.top a = a) :
    norm R.top (β (norm R.top (.func f args))) = norm R.top (.func f (args.map β)) :=
  h (norm R.top) (canon_norm htop) (fun g _ args => norm_func R.top g args)
    (norm_idempotent_of_topCanon htop) β hβ args hargs

/-- **The swap's theory law at the carrier of a destructor layer**, from the base's local law:
maps need commute only with the base's symbols, as `GTheory.SwapLaw.theory` asks. -/
theorem RTheory.withDestructors_swap (R : RTheory TSig) (D : DestructorRules TSig)
    (hc : R.Composable) (hd : D.DisjointFrom R) {f : TSig.FunSym} (h : R.LocalSwapAt f)
    (β : GTerm TSig → GTerm TSig)
    (hβ : ∀ g, R.isOpaque g = false → ∀ args, β (.func g args) = .func g (args.map β))
    (args : List (GTerm TSig)) (hargs : ∀ a ∈ args, norm (destrTop R D) a = a) :
    norm (destrTop R D) (β (norm (destrTop R D) (.func f args))) =
      norm (destrTop R D) (.func f (args.map β)) :=
  h (norm (destrTop R D))
    (fun t => canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) t))
    (fun g hg args => by rw [norm_func, destrTop_of_none R D (ruleFor_of_inTheory R D hd hg)])
    (norm_idempotent_of_topCanon (destrTop_topCanon R D hc hd)) β hβ args hargs

end Tamalean.Engine
