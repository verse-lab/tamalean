module

public import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.Theory.FreshSubst
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.FreshSubstSound

/-!
# Weights of terms, and normalizing constructors that make no term heavier

A **weight** of terms (`TermWeight`) counts an application as two, one per argument, and its
arguments' weights, and an atom as anything.  The size of the pattern a term encodes
(`GTermPattern.decode`), under an instance of its metavariables, is one
(`TermWeight.decodeSubst`): it is the measure of the progress proof's induction on equations
(`equation_of_noMove`), which reads that the carrier's normalization makes no pattern without
destructors larger under any instance.  A normalizing constructor that makes no application
heavier for every weight (`NoHeavier`) gives it.  Free constructors have one (`NoHeavier.of_id`),
and so has Diffie–Hellman (`DHGroup.top_noHeavier`): a product's normal form has at most the atoms
of its signed bag, combed with one `mult` fewer than atoms and at most one `inv`, and an
exponentiation of an exponentiation is one exponentiation of a product.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Normalization
open Tamalean.Engine Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-- **A weight of terms**: an application weighs two, one per argument, and its arguments'
weights; an atom weighs anything. -/
def TermWeight (w : GTerm TSig → Nat) : Prop :=
  ∀ f args, w (.func f args) = args.length + 2 + (args.map w).sum

/-- **A normalizing constructor that makes no application heavier**, for every weight. -/
def NoHeavier (top : NormConstructor TSig) : Prop :=
  ∀ w : GTerm TSig → Nat, TermWeight w → ∀ f args, w (top f args) ≤ w (.func f args)

/-- A constructor that keeps every application makes none heavier. -/
theorem NoHeavier.of_id {top : NormConstructor TSig} (h : ∀ f args, top f args = .func f args) :
    NoHeavier top :=
  fun _ _ f args => by rw [h]; exact Nat.le_refl _

/-- A member of a list of numbers is at most their sum. -/
theorem le_sum_of_mem_nat : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | y :: l, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have := le_sum_of_mem_nat h
        simp only [List.sum_cons]
        omega

/-- Sums of two maps compare as their terms do. -/
theorem sum_map_le_sum_map {α : Type} {g h : α → Nat} :
    ∀ {l : List α}, (∀ a ∈ l, g a ≤ h a) → (l.map g).sum ≤ (l.map h).sum
  | [], _ => Nat.le_refl _
  | a :: l, hle => by
      have h₁ := hle a List.mem_cons_self
      have h₂ := sum_map_le_sum_map (l := l) fun b hb => hle b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A list weighs one, one per member, and its members' sizes. -/
theorem sizeOf_list_eq {β : Type} [SizeOf β] :
    ∀ l : List β, sizeOf l = l.length + 1 + (l.map sizeOf).sum
  | [] => rfl
  | b :: l => by
      simp only [List.cons.sizeOf_spec, List.length_cons, List.map_cons, List.sum_cons,
        sizeOf_list_eq l]
      omega

/-- **The size of the pattern a term encodes, under an instance of its metavariables, is a
weight.** -/
theorem TermWeight.decodeSubst (θ : TermMetaId → GTermPattern TSig) :
    TermWeight fun u : GTerm TSig => sizeOf ((GTermPattern.decode u).subst θ) := by
  intro f args
  show sizeOf ((GTermPattern.decode (.func f args)).subst θ) = _
  rw [GTermPattern.decode_func, GTermPattern.subst_func, GTerm.func.sizeOf_spec,
    sizeOf_list_eq]
  simp only [List.map_map, List.length_map]
  have hf : sizeOf f = 0 := rfl
  rw [hf]
  have : (sizeOf ∘ GTerm.subst θ ∘ GTermPattern.decode) =
      fun u : GTerm TSig => sizeOf ((GTermPattern.decode u).subst θ) := rfl
  rw [this]
  omega

/-- An application weighs two at least. -/
theorem TermWeight.two_le {w : GTerm TSig → Nat} (hw : TermWeight w) (f : TSig.FunSym)
    (args : List (GTerm TSig)) : 2 ≤ w (.func f args) := by
  rw [hw]
  omega

/-- An argument of an application weighs less than it. -/
theorem TermWeight.lt_of_mem {w : GTerm TSig → Nat} (hw : TermWeight w) {f : TSig.FunSym}
    {args : List (GTerm TSig)} {a : GTerm TSig} (ha : a ∈ args) : w a < w (.func f args) := by
  rw [hw]
  have := le_sum_of_mem_nat (List.mem_map_of_mem (f := w) ha)
  omega

/-- **An application of arguments no heavier than another's arguments is no heavier.** -/
theorem TermWeight.func_le {w : GTerm TSig → Nat} (hw : TermWeight w) (f : TSig.FunSym)
    {g h : GTerm TSig → GTerm TSig} :
    ∀ {args : List (GTerm TSig)}, (∀ a ∈ args, w (g a) ≤ w (h a)) →
      w (.func f (args.map g)) ≤ w (.func f (args.map h)) := by
  intro args hle
  rw [hw, hw, List.length_map, List.length_map, List.map_map, List.map_map]
  have : ((args.map (w ∘ g)).sum ≤ (args.map (w ∘ h)).sum) :=
    sum_map_le_sum_map fun a ha => hle a ha
  omega

/-- **Normalization with a constructor that makes no application heavier makes no term
heavier.** -/
theorem NoHeavier.norm_le {top : NormConstructor TSig} (h : NoHeavier top)
    {w : GTerm TSig → Nat} (hw : TermWeight w) : ∀ t : GTerm TSig, w (norm top t) ≤ w t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => exact Nat.le_refl _
  | const s => exact Nat.le_refl _
  | func f args ih =>
      rw [norm_func]
      refine Nat.le_trans (h w hw f _) ?_
      have := hw.func_le f (g := norm top) (h := id) (args := args) ih
      simpa using this

end Tamalean.Metatheory.Normalization
