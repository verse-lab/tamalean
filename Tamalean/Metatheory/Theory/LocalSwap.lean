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

**The law needs no proof of a theory's own** (`RTheory.swapAtEach_of_inTheory`): it follows from
the certificate when the equations mention the theory's symbols only.  Replace each maximal subterm
not headed by a symbol of the theory by a variable named after its normal form (`abstr`): a proof
of equality modulo the equations stays one (`abstr_eq`), since an equation's instance stays an
instance and two equal subterms get one variable.  So `top f args`, equal to `f(args)`, stays equal
to it at every value of the variables, in particular at `N ∘ β` of the subterms, where both sides
normalize to the two sides of the law.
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

/-! ## The law from the certificate -/

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

section Abstraction

variable (n : GTerm TSig → GTerm TSig) (th : TSig.FunSym → Bool) {isOpaque : TSig.FunSym → Bool}

mutual

/-- **The term with each maximal subterm not headed by a symbol of `th` replaced by a variable**,
the subterm's image under `n` (its normal form). -/
def abstr : GTerm TSig → GTerm TSig (GTerm TSig)
  | .func f args => if th f = true then .func f (abstrList args) else .metaVar (n (.func f args))
  | t => .metaVar (n t)

/-- `abstr` of every element. -/
def abstrList : List (GTerm TSig) → List (GTerm TSig (GTerm TSig))
  | [] => []
  | t :: ts => abstr t :: abstrList ts

end

variable {n th}

theorem abstrList_eq : ∀ ts : List (GTerm TSig), abstrList n th ts = ts.map (abstr n th)
  | [] => rfl
  | t :: ts => by rw [abstrList, abstrList_eq ts]; rfl

theorem abstr_in {f : TSig.FunSym} (hf : th f = true) (args : List (GTerm TSig)) :
    abstr n th (.func f args) = .func f (args.map (abstr n th)) := by
  simp [abstr, hf, abstrList_eq]

theorem abstr_out {f : TSig.FunSym} (hf : th f = false) (args : List (GTerm TSig)) :
    abstr n th (.func f args) = .metaVar (n (.func f args)) := by
  simp [abstr, hf]

/-- An instance of a pattern over `th`'s symbols is abstracted pointwise. -/
theorem abstr_eval (htn : ∀ f, th f = !isOpaque f) :
    ∀ (p : GTermPattern TSig), patInTheory isOpaque p = true → ∀ tv : TermValuation TSig,
      abstr n th (p.eval tv) = p.eval fun x => abstr n th (tv x)
  | .metaVar _, _, _ => rfl
  | .fresh _, h, _ => by simp [patInTheory] at h
  | .const _, h, _ => by simp [patInTheory] at h
  | .func f ps, h, tv => by
      simp only [patInTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      have hps : ∀ q ∈ ps, patInTheory isOpaque q = true := by
        have := h.2
        clear h
        induction ps with
        | nil => simp
        | cons q qs ih =>
            simp only [patInTheoryList, Bool.and_eq_true] at this
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact this.1
            · exact ih this.2 r hr
      rw [GTermPattern.eval_func, abstr_in (by rw [htn, h.1]; rfl), GTermPattern.eval_func,
        List.map_map]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      exact abstr_eval htn q (hps q hq) tv

end Abstraction

variable {E : Equations TSig}

/-- **Abstracting keeps a proof of equality modulo `E`**, at every value of the variables, for
equations over `th`'s symbols and a normalizer `n` that is faithful to `E`. -/
theorem abstr_eq {n : GTerm TSig → GTerm TSig} {th : TSig.FunSym → Bool}
    {isOpaque : TSig.FunSym → Bool} (htn : ∀ f, th f = !isOpaque f)
    (hE : ∀ e ∈ E, patInTheory isOpaque e.1 = true ∧ patInTheory isOpaque e.2 = true)
    (hn : IsNormalizingFor E n) {s t : GTerm TSig} (h : EquationalEq E s t)
    (τ : GTerm TSig → GTerm TSig) :
    EquationalEq E ((abstr n th s).eval τ) ((abstr n th t).eval τ) := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ => EquationalEqList E ((as.map (abstr n th)).map (·.eval τ))
      ((bs.map (abstr n th)).map (·.eval τ))) with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | @congr f as bs hl ih =>
      cases hf : th f with
      | true =>
          rw [abstr_in hf, abstr_in hf, GTermPattern.eval_func, GTermPattern.eval_func]
          exact .congr ih
      | false =>
          rw [abstr_out hf, abstr_out hf, (hn _ _).mp (.congr hl)]
          exact .refl _
  | equation hmem tv =>
      obtain ⟨h₁, h₂⟩ := hE _ hmem
      rw [abstr_eval htn _ h₁, abstr_eval htn _ h₂, GTermPattern.eval_eval,
        GTermPattern.eval_eval]
      exact .equation hmem _
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

/-- **The swap law at a symbol of the theory, from the certificate**, for a theory whose equations
mention its symbols only. -/
theorem RTheory.localSwapAt_of_inTheory (R : RTheory TSig)
    (hE : ∀ e ∈ R.equations,
      patInTheory R.isOpaque e.1 = true ∧ patInTheory R.isOpaque e.2 = true)
    {f : TSig.FunSym} (hf : R.isOpaque f = false) : R.LocalSwapAt f := by
  intro N hN hT hI β hβ args hargs
  have hn := isNormalizingFor R.cert
  let th : TSig.FunSym → Bool := fun g => !R.isOpaque g
  have htn : ∀ g, th g = !R.isOpaque g := fun _ => rfl
  have hM : ∀ g, R.isOpaque g = false → ∀ ts : List (GTerm TSig),
      N (β (.func g ts)) = R.top g (ts.map fun t => N (β t)) := by
    intro g hg ts
    rw [hβ g hg, hT g hg, List.map_map]
    rfl
  -- `N ∘ β` of a canonical term normalizes its abstraction at `N ∘ β`
  have hA : ∀ u : GTerm TSig, Canon R.top u →
      N (β u) = norm R.top ((abstr (norm R.top) th u).eval fun v => N (β v)) := by
    intro u
    induction u using GTerm.inductionOn with
    | fresh k => intro _; exact (canon_norm_eq (hN _)).symm
    | const s => intro _; exact (canon_norm_eq (hN _)).symm
    | func g us ih =>
        intro hu
        cases hg : R.isOpaque g with
        | false =>
            rw [abstr_in (by simp [th, hg]), GTermPattern.eval_func, norm_func, hM g hg,
              List.map_map, List.map_map]
            congr 1
            exact List.map_congr_left fun u hu' => ih u hu' (canon_args hu u hu')
        | true =>
            rw [abstr_out (by simp [th, hg]), GTermPattern.eval_metaVar, canon_norm_eq hu]
            exact (canon_norm_eq (hN _)).symm
  have hcanon : ∀ a ∈ args, Canon R.top a := fun a ha => hargs a ha ▸ hN a
  have hmap : args.map N = args :=
    (List.map_congr_left hargs).trans (List.map_id _)
  have htop : N (.func f args) = R.top f args := by rw [hT f hf, hmap]
  rw [htop, hT f hf, List.map_map]
  have heq := (hn _ _).mp (abstr_eq htn hE hn (R.cert.stays_equal f args) fun v => N (β v))
  have ht : Canon R.top (R.top f args) := htop ▸ hN _
  rw [hA _ ht, ← heq, abstr_in (by simp [th, hf]), GTermPattern.eval_func, norm_func, List.map_map,
    List.map_map]
  congr 1
  exact List.map_congr_left fun a ha => (hA a (hcanon a ha)).symm

/-- **Each symbol of a theory whose equations mention its symbols only has its swap law.** -/
theorem RTheory.swapAtEach_of_inTheory (R : RTheory TSig)
    (hE : ∀ e ∈ R.equations,
      patInTheory R.isOpaque e.1 = true ∧ patInTheory R.isOpaque e.2 = true) :
    R.SwapAtEach :=
  fun _ hf => .inl (R.localSwapAt_of_inTheory hE hf)

/-- **A composable theory has its swap law.** -/
theorem RTheory.Composable.swapAtEach {R : RTheory TSig} (hc : R.Composable) : R.SwapAtEach :=
  R.swapAtEach_of_inTheory hc.equations_inTheory

end Tamalean.Engine
