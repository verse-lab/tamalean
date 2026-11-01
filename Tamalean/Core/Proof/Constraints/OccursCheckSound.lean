module

public import Tamalean.Engine.Proof.Constraints.OccursCheck
public import Tamalean.Core.Proof.Constraints.OpenEqualitySound

/-!
# The occurs check: the proofs

The soundness of the occurs-check closer: below symbols at which the carrier normalizes
argument-wise, the value of a metavariable is a proper subterm of the value of an application that
has it inside, so the two are of different sizes.  The code it is about is in `OccursCheck.lean`.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

namespace GTermPattern

@[simp] theorem occursBelowList_eq {TSig : GTermSignature} (argwise : TSig.FunSym → Bool)
    (x : TermMetaId) (ps : List (GTermPattern TSig)) :
    occursBelowList argwise x ps = ps.any (occursBelow argwise x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [occursBelowList, ih]

end GTermPattern

/-- An argument is smaller than the application. -/
private theorem sizeOf_lt_func {TSig : GTermSignature} {f : TSig.FunSym}
    {args : List (GTerm TSig)} {a : GTerm TSig} (h : a ∈ args) :
    sizeOf a < sizeOf (GTerm.func f args) := by
  have := List.sizeOf_lt_of_mem h
  rw [GTerm.func.sizeOf_spec]
  omega

/-- Below argument-wise symbols, the normal form of a pattern's value has the normal form of
the value of a metavariable that occurs there as a subterm: it is at least as large. -/
theorem GTermPattern.sizeOf_le_of_occursBelow (T : GTheory Sig) (tv : Sig.TermValuation)
    (x : TermMetaId) :
    ∀ p : Sig.GTermPattern, p.occursBelow T.argwise x = true →
      sizeOf (T.normTerm (tv x)) ≤ sizeOf (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      have hy : y = x := by simpa [GTermPattern.occursBelow] using h
      rw [hy, GTermPattern.eval_metaVar]
  | fresh _ | const _ => intro h; simp [GTermPattern.occursBelow] at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.occursBelow, GTermPattern.occursBelowList_eq, Bool.and_eq_true,
        List.any_eq_true] at h
      obtain ⟨hf, q, hq, hocc⟩ := h
      rw [GTermPattern.eval_func, T.argwise_sound f hf]
      have hmem : T.normTerm (q.eval tv) ∈ (args.map (·.eval tv)).map T.normTerm := by
        simp only [List.map_map, List.mem_map, Function.comp_apply]
        exact ⟨q, hq, rfl⟩
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih q hq hocc) (sizeOf_lt_func hmem))

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- A metavariable strictly inside an application, below argument-wise symbols only: the
application's value is the larger one modulo the theory. -/
private theorem occurs_strict (T : GTheory Sig) (tv : Sig.TermValuation) {x : TermMetaId}
    {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : (T.argwise f && GTermPattern.occursBelowList T.argwise x args) = true) :
    sizeOf (T.normTerm (tv x)) < sizeOf (T.normTerm ((GTermPattern.func f args).eval tv)) := by
  simp only [GTermPattern.occursBelowList_eq, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hf, q, hq, hocc⟩ := h
  rw [GTermPattern.eval_func, T.argwise_sound f hf]
  have hmem : T.normTerm (q.eval tv) ∈ (args.map (·.eval tv)).map T.normTerm := by
    simp only [List.map_map, List.mem_map, Function.comp_apply]
    exact ⟨q, hq, rfl⟩
  exact Nat.lt_of_le_of_lt (GTermPattern.sizeOf_le_of_occursBelow T tv x q hocc)
    (sizeOf_lt_func hmem)

/-- The two sides of an equation `occursPair` accepts differ modulo the theory, at every
valuation. -/
theorem occursPair_sound (T : GTheory Sig) (tv : Sig.TermValuation) {l r : Sig.GTermPattern}
    (h : occursPair T.argwise l r = true) :
    T.normTerm (l.eval tv) ≠ T.normTerm (r.eval tv) := by
  intro heq
  have hsize := congrArg sizeOf heq
  cases l with
  | metaVar x =>
      cases r with
      | func f args =>
          have := occurs_strict T tv (x := x) (f := f) (args := args) h
          rw [GTermPattern.eval_metaVar] at hsize
          omega
      | metaVar _ | fresh _ | const _ => simp [occursPair] at h
  | func f args =>
      cases r with
      | metaVar x =>
          have := occurs_strict T tv (x := x) (f := f) (args := args) h
          rw [GTermPattern.eval_metaVar] at hsize
          omega
      | func _ _ | fresh _ | const _ => simp [occursPair] at h
  | fresh _ | const _ => cases r <;> simp [occursPair] at h

/-- **Soundness of the occurs-check closer.**  A context it accepts has no realization. -/
theorem occursClash_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : occursClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  simp only [occursClash, Bool.and_eq_true, List.any_eq_true, List.mem_filter] at hchk
  obtain ⟨-, p, ⟨hp, -⟩, hocc⟩ := hchk
  have hdefs := ctxDefs_sound registry henv
  have heq := ctxEqPairs_sound registry henv p hp
  rw [← resolveN_sound registry.theory tv hdefs _ p.1,
    ← resolveN_sound registry.theory tv hdefs _ p.2] at heq
  exact occursPair_sound registry.theory tv hocc heq

end Tamalean.Core.Refutation.Checker
