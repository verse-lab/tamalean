module

public import Tamalean.Engine.Proof.Constraints.OccursCheck
public import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound

/-!
# The occurs check: the proofs

The soundness of the occurs-check closer: below symbols at which the carrier normalizes
argument-wise, and below applications the context says are irreducible, the value of a
metavariable is a proper subterm of the value of an application that has it inside, so the two
are of different sizes.  At both kinds of application the normal form is the head over the
arguments' normal forms: by the carrier's law `argwise_sound`, or by the condition
(`irreducibleApps_res`).  The code it is about is in `OccursCheck.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

@[simp] theorem occursBelowList_eq {TSig : GTermSignature} (argwise : TSig.FunSym → Bool)
    (x : TermMetaId) (ps : List (GTermPattern TSig)) :
    occursBelowList argwise x ps = ps.any (occursBelow argwise x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [occursBelowList, ih]

@[simp] theorem occursInsideList_eq {TSig : GTermSignature} (argwise : TSig.FunSym → Bool)
    (irrs : List (GTermPattern TSig)) (x : TermMetaId) (ps : List (GTermPattern TSig)) :
    occursInsideList argwise irrs x ps = ps.any (occursInside argwise irrs x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [occursInsideList, ih]

/-- An occurrence below argument-wise symbols is one below them and the applications `irrs`. -/
theorem occursInside_of_occursBelow {TSig : GTermSignature} (argwise : TSig.FunSym → Bool)
    (irrs : List (GTermPattern TSig)) (x : TermMetaId) :
    ∀ p : GTermPattern TSig, p.occursBelow argwise x = true →
      p.occursInside argwise irrs x = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar y => intro h; simpa [occursBelow, occursInside] using h
  | fresh _ | const _ => intro h; simp [occursBelow] at h
  | func f args ih =>
      intro h
      simp only [occursBelow, occursBelowList_eq, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨hf, q, hq, hocc⟩ := h
      simp only [occursInside, occursInsideList_eq, hf, Bool.true_or, Bool.true_and,
        List.any_eq_true]
      exact ⟨q, hq, ih q hq hocc⟩

end GTermPattern

/-- An argument is smaller than the application. -/
theorem GTerm.sizeOf_lt_of_mem_args {TSig : GTermSignature} {f : TSig.FunSym}
    {args : List (GTerm TSig)} {a : GTerm TSig} (h : a ∈ args) :
    sizeOf a < sizeOf (GTerm.func f args) := by
  have := List.sizeOf_lt_of_mem h
  rw [GTerm.func.sizeOf_spec]
  omega

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The applications the closer looks inside**: their normal form is their head over their
arguments' normal forms. -/
def HeadOverArgs (T : GTheory Sig) (tv : Sig.TermValuation) (irrs : List Sig.GTermPattern) :
    Prop :=
  ∀ f args, (T.argwise f || irrs.contains (.func f args)) = true →
    T.normTerm ((GTermPattern.func f args).eval tv) =
      .func f (args.map fun a => T.normTerm (a.eval tv))

/-- At an argument-wise symbol, by the carrier's law, whatever the applications `irrs`. -/
theorem HeadOverArgs.of_irrs {T : GTheory Sig} {tv : Sig.TermValuation}
    {irrs : List Sig.GTermPattern}
    (h : ∀ q ∈ irrs, ∀ f args, q = .func f args →
      T.normTerm (q.eval tv) = .func f (args.map fun a => T.normTerm (a.eval tv))) :
    HeadOverArgs T tv irrs := by
  intro f args hsee
  rcases Bool.or_eq_true_iff.mp hsee with hf | hi
  · rw [GTermPattern.eval_func, T.argwise_sound f hf, List.map_map]
    rfl
  · exact h _ (List.contains_iff_mem.mp hi) f args rfl

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Below the applications the closer looks inside, the normal form of a pattern's value has the
normal form of the value of a metavariable that occurs there as a subterm: it is at least as
large. -/
theorem GTermPattern.sizeOf_le_of_occursInside {T : GTheory Sig} {tv : Sig.TermValuation}
    {irrs : List Sig.GTermPattern} (hsee : HeadOverArgs T tv irrs) (x : TermMetaId) :
    ∀ p : Sig.GTermPattern, p.occursInside T.argwise irrs x = true →
      sizeOf (T.normTerm (tv x)) ≤ sizeOf (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      have hy : y = x := by simpa [GTermPattern.occursInside] using h
      rw [hy, GTermPattern.eval_metaVar]
  | fresh _ | const _ => intro h; simp [GTermPattern.occursInside] at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.occursInside, GTermPattern.occursInsideList_eq, Bool.and_eq_true,
        List.any_eq_true] at h
      obtain ⟨hf, q, hq, hocc⟩ := h
      rw [hsee f args hf]
      have hmem : T.normTerm (q.eval tv) ∈ args.map fun a => T.normTerm (a.eval tv) :=
        List.mem_map.mpr ⟨q, hq, rfl⟩
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih q hq hocc) (GTerm.sizeOf_lt_of_mem_args hmem))

end Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A metavariable strictly inside an application, below the applications the closer looks
inside only: the application's value is the larger one modulo the theory. -/
private theorem occurs_strict {T : GTheory Sig} {tv : Sig.TermValuation}
    {irrs : List Sig.GTermPattern} (hsee : HeadOverArgs T tv irrs) {x : TermMetaId}
    {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : ((T.argwise f || irrs.contains (.func f args)) &&
      GTermPattern.occursInsideList T.argwise irrs x args) = true) :
    sizeOf (T.normTerm (tv x)) < sizeOf (T.normTerm ((GTermPattern.func f args).eval tv)) := by
  simp only [GTermPattern.occursInsideList_eq, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hf, q, hq, hocc⟩ := h
  rw [hsee f args hf]
  have hmem : T.normTerm (q.eval tv) ∈ args.map fun a => T.normTerm (a.eval tv) :=
    List.mem_map.mpr ⟨q, hq, rfl⟩
  exact Nat.lt_of_le_of_lt (GTermPattern.sizeOf_le_of_occursInside hsee x q hocc)
    (GTerm.sizeOf_lt_of_mem_args hmem)

/-- The two sides of an equation `occursPairIn` accepts differ modulo the theory, at a valuation
under which the applications it looks inside have their head over their arguments' normal forms
for normal form. -/
theorem occursPairIn_sound {T : GTheory Sig} {tv : Sig.TermValuation}
    {irrs : List Sig.GTermPattern} (hsee : HeadOverArgs T tv irrs) {l r : Sig.GTermPattern}
    (h : occursPairIn T.argwise irrs l r = true) :
    T.normTerm (l.eval tv) ≠ T.normTerm (r.eval tv) := by
  intro heq
  have hsize := congrArg sizeOf heq
  cases l with
  | metaVar x =>
      cases r with
      | func f args =>
          have := occurs_strict hsee (x := x) (f := f) (args := args) h
          rw [GTermPattern.eval_metaVar] at hsize
          omega
      | metaVar _ | fresh _ | const _ => simp [occursPairIn] at h
  | func f args =>
      cases r with
      | metaVar x =>
          have := occurs_strict hsee (x := x) (f := f) (args := args) h
          rw [GTermPattern.eval_metaVar] at hsize
          omega
      | func _ _ | fresh _ | const _ => simp [occursPairIn] at h
  | fresh _ | const _ => cases r <;> simp [occursPairIn] at h

/-- An equation `occursPair` accepts is one `occursPairIn` accepts, whatever the applications it
looks inside besides. -/
theorem occursPairIn_of_occursPair {argwise : Sig.FunSym → Bool} {irrs : List Sig.GTermPattern}
    {l r : Sig.GTermPattern} (h : occursPair argwise l r = true) :
    occursPairIn argwise irrs l r = true := by
  have key : ∀ (f : Sig.FunSym) (args : List Sig.GTermPattern) (x : TermMetaId),
      (argwise f && GTermPattern.occursBelowList argwise x args) = true →
      ((argwise f || irrs.contains (.func f args)) &&
        GTermPattern.occursInsideList argwise irrs x args) = true := by
    intro f args x hx
    simp only [GTermPattern.occursBelowList_eq, Bool.and_eq_true, List.any_eq_true] at hx
    obtain ⟨hf, q, hq, hocc⟩ := hx
    simp only [GTermPattern.occursInsideList_eq, hf, Bool.true_or, Bool.true_and,
      List.any_eq_true]
    exact ⟨q, hq, GTermPattern.occursInside_of_occursBelow argwise irrs x q hocc⟩
  cases l with
  | metaVar x =>
      cases r with
      | func f args => exact key f args x h
      | metaVar _ | fresh _ | const _ => simp [occursPair] at h
  | func f args =>
      cases r with
      | metaVar x => exact key f args x h
      | func _ _ | fresh _ | const _ => simp [occursPair] at h
  | fresh _ | const _ => cases r <;> simp [occursPair] at h

/-- **The irreducible applications of a realized context, after its definitions, have their head
over their arguments' normal forms for normal form** (`irreducibleApps_res`), and so do the
argument-wise applications. -/
theorem headOverArgs_irreducibleApps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    HeadOverArgs registry.theory tv ((irreducibleApps ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1))) :=
  HeadOverArgs.of_irrs fun q hq f args hqf => by
    obtain ⟨f', args', hq', hn⟩ := irreducibleApps_res registry henv hq
    subst hqf
    cases hq'
    exact hn

/-- **Soundness of the occurs-check closer.**  A context it accepts has no realization. -/
theorem occursClash_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : occursClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  simp only [occursClash, Bool.and_eq_true, List.any_eq_true, List.mem_filter] at hchk
  obtain ⟨-, p, ⟨hp, -⟩, hocc⟩ := hchk
  have hdefs := ctxDefs_sound registry henv
  have heq := ctxEqPairs_sound registry henv p hp
  rw [← resolveN_sound registry.theory tv hdefs _ p.1,
    ← resolveN_sound registry.theory tv hdefs _ p.2] at heq
  exact occursPairIn_sound (headOverArgs_irreducibleApps registry henv) hocc heq

end Tamalean.Metatheory.Refutation.Checker
