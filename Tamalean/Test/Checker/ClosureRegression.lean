module

public import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
public import Tamalean.Metatheory.Proof.Checker.SyntacticCloserSound
public import Tamalean.Engine.Search.LeafHints
import Tamalean.Metatheory

/-!
# Regression: why two closer disjuncts are gated by `freshSafe`

Two of the syntactic closer's contradiction disjuncts (4 and 7) rest on the law "a function
application never normalizes to a fresh atom" (`NormFuncNotFresh`).  That law is false for
every theory with a unit, nilpotence or destructor equation — `~n ⊕ 0 = ~n`,
`extract(sign(~n, k)) = ~n` — so the checker conjoins those two disjuncts with the
theory's `freshSafe` flag (`checkCloserF`).

This file is the **witness that the gate is necessary**, kept in the repo so that a future
refactor cannot quietly drop it.  It builds a `freshSafe = false` carrier from the
destructor `extract(sign(m, k)) = m` and a context

    [ isFresh ?0,  ?0 = extract(sign(?1, "k")) ]

that is *genuinely satisfiable* (`?0, ?1 ↦ ~0`, on the empty trace), and shows:

* `ungated_closes` — the ungated closer (`checkCloserF true`) closes it (disjunct 4);
* `gated_declines`, `checkerT_declines`, `checkPlan_declines` — the gated closer, the
  registry-aware closer and the search's plan judgement all decline;
* `leafHint_none`, `checkLeafPlan_keeps` — the search gives the leaf no hint, and the plan
  checker keeps it as an obligation;
* `old_closer_unsound` — hence the *soundness statement* of the ungated closer, stripped
  of its `FreshSafe` hypothesis, is refutable outright;
* `law_needed` — and the statement with the hypothesis (`checkCloser_contra_sound`) shows
  that this carrier lacks the law.

The kernel runs none of these closers any more: they are the search's judgement of which leaves
are closed.  A judgement as wrong as the ungated closer's would send this leaf to Lean's context,
where `grind` cannot close it, since it is satisfiable: a reported gap, and no unsound proof.
The gate keeps the search from making that report.

Nothing here depends on a protocol: the signature has just `sign/2` and `extract/1`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.ClosureRegression

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

/-- Two symbols: a constructor and its destructor. -/
inductive Fun | sign | extract
  deriving DecidableEq

@[expose] def sig : GProtocolSignature where
  FunSym := Fun
  funArity | .sign => 2 | .extract => 1
  funName | .sign => "sign" | .extract => "extract"
  funSymbols := [.sign, .extract]
  FactSym := Empty
  ActionSym := Empty
  factArity := fun f => f.elim
  actionArity := fun a => a.elim
  persistent := fun f => f.elim
  factName := fun f => f.elim
  actionName := fun a => a.elim

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors sig.toGTermSignature := .none _

abbrev T := sig.GTerm

/-- The normalizing constructor: `extract(sign(m, k)) ↦ m`, everything else stays. -/
def top : Fun → List T → T
  | .extract, [.func .sign [m, _k]] => m
  | f, as => .func f as

/-- The normalizer: `top`, bottom-up. -/
def nrm : T → T := Normalization.norm top

theorem nrm_func (f : Fun) (args : List T) : nrm (.func f args) = top f (args.map nrm) := by
  unfold nrm; exact Normalization.norm_func (TSig := sig.toGTermSignature) top f args

theorem top_normalizes (f : Fun) (args : List T) (h : ∀ a ∈ args, nrm a = a) :
    nrm (top f args) = top f args := by
  unfold top
  split
  · next m k =>
      have hs := h (.func .sign [m, k]) (by simp)
      rw [nrm_func] at hs
      simp only [List.map_cons, List.map_nil, top] at hs
      injection hs with _ hl
      injection hl with hm
  · rw [nrm_func]
    have : args.map nrm = args := by
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left h
    rw [this]
    unfold top
    split
    · rename_i hne; exact (hne _ _ rfl rfl).elim
    · rfl

theorem nrm_idempotent (t : T) : nrm (nrm t) = nrm t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      rw [nrm_func f]
      refine top_normalizes f _ ?_
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact ih q hq

theorem nrm_congr (f : Fun) (as bs : List T) (h : as.map nrm = bs.map nrm) :
    nrm (.func f as) = nrm (.func f bs) := by
  rw [nrm_func, nrm_func, h]

/-- The **weak** freshness law holds: normalization may expose a fresh atom that was
already sitting in an argument, never invent one. -/
theorem nrm_weak : NormFreshOccurs nrm := by
  intro f args n hn
  rw [nrm_func f] at hn
  unfold top at hn
  split at hn
  · next m k heq =>
      subst hn
      match args, heq with
      | [a], heq =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
          refine ⟨a, by simp, ?_⟩
          rw [heq]
          exact .of_mem (by simp)
      | [], heq => simp at heq
      | _ :: _ :: _, heq => simp at heq
  · exact absurd hn (by simp)

/-- The **strong** law fails: `extract(sign(~0, "k"))` normalizes to `~0`. -/
theorem nrm_not_strong : ¬ NormFuncNotFresh nrm := by
  intro h
  exact h Fun.extract [.func Fun.sign [.fresh 0, .const "k"]] (by decide)

/-- `top` rewrites `extract(sign(m, k))` to `m`, and keeps everything else. -/
theorem top_cases (f : Fun) (bs : List T) :
    (∃ m k, f = .extract ∧ bs = [.func .sign [m, k]] ∧ top f bs = m) ∨ top f bs = .func f bs := by
  unfold top
  split
  · exact .inl ⟨_, _, rfl, rfl, rfl⟩
  · exact .inr rfl

/-- Normalizing commutes with replacing fresh atoms, up to normalizing again: the rule
`extract(sign(m, k)) ↦ m` mentions no fresh atom. -/
theorem nrm_top_substFresh (σ : Nat → T) (f : sig.FunSym) (bs : List T) :
    nrm ((top f bs).substFresh σ) = top f (bs.map fun b => nrm (b.substFresh σ)) := by
  rcases top_cases f bs with ⟨m, k, rfl, rfl, h⟩ | h
  · rw [h]
    rfl
  · rw [h, GTerm.substFresh_func, nrm_func f, List.map_map]
    rfl

theorem nrm_substFresh (σ : Nat → T) (s : T) :
    nrm (s.substFresh σ) = nrm ((nrm s).substFresh σ) := by
  have nrm_func' (g : sig.FunSym) (args : List T) : nrm (.func g args) = top g (args.map nrm) :=
    nrm_func g args
  induction s using GTerm.inductionOn with
  | fresh n => rfl
  | const c => rfl
  | func f args ih =>
      rw [GTerm.substFresh_func, nrm_func', nrm_func' f args, nrm_top_substFresh, List.map_map,
        List.map_map]
      exact congrArg (top f) (List.map_congr_left fun a ha => ih a ha)

/-- **The open-comparison law** holds: the one equation mentions no fresh name. -/
theorem nrm_freshSubstStable : FreshSubstStable nrm := by
  intro σ s t h
  rw [nrm_substFresh σ s, nrm_substFresh σ t, h]

/-- `top` sends canonical arguments to a canonical result. -/
theorem top_topCanon : TopCanon (TSig := sig.toGTermSignature) top := by
  intro f args hargs
  have hc := canonList_iff.mp hargs
  rcases top_cases f args with ⟨m, k, rfl, rfl, h⟩ | h
  · rw [h]
    exact canon_args (hc _ (List.mem_singleton_self _)) m (by simp)
  · rw [h]
    exact canon_func.mpr ⟨hc, h⟩

/-- **The subterm law** (`SubtermNormal`): a subterm of a normal form is a normal form. -/
theorem nrm_subtermNormal : SubtermNormal nrm :=
  fun _ _ ht hsub => isNormalized_of_subterm top_topCanon hsub ht

/-- The carrier: a weak theory, so `freshSafe = false`. -/
def weakTheory : GTheory sig :=
  GTheory.ofNormalizerWeak nrm nrm_idempotent nrm_weak nrm_congr nrm_freshSubstStable
    ⟨fun _ => rfl, fun _ => rfl⟩ nrm_subtermNormal

def weakReg : GRuleRegistry sig := { rules := [] }

instance : RegistryCarrier weakReg := ⟨weakTheory⟩

example : weakReg.theory.freshSafe = false := rfl

theorem weakReg_not_freshSafe : ¬ weakReg.theory.FreshSafe := nrm_not_strong

/-! ## The context: satisfiable, yet closed by the ungated closer -/

def freshPat : sig.GTermPattern := .metaVar ⟨0⟩

def destructorPat : sig.GTermPattern :=
  .func Fun.extract [.func Fun.sign [.metaVar ⟨1⟩, .const "k"]]

/-- `[ isFresh ?0, ?0 = extract(sign(?1, "k")) ]`. -/
def ctx : Ctx sig :=
  [.termCondition (.isFresh freshPat), Constraint.eqTerm freshPat destructorPat]

/-- (1) The UNGATED closer closes this branch (disjunct 4: a fresh atom cannot equal a
function application). -/
theorem ungated_closes : checkCloserF true ctx .contra = true := by decide

/-- (2) The gated closer declines, because the theory is not `freshSafe`. -/
theorem gated_declines : checkCloserF weakReg.theory.freshSafe ctx .contra = false := by decide

/-- …so does the registry-aware closer (there is no clash either). -/
theorem checkerT_declines : checkCloserT weakReg ctx .contra = false := by decide

/-- …and the plan checker refuses `close contra`. -/
theorem checkPlan_declines : checkPlan weakReg ctx (.close .contra) = false := by decide

/-- …so the search judges the leaf closed by none of its closers (no hint), and a plan given by
hand that ends there leaves it to Lean's context, where the plan checker returns it as an
obligation. -/
theorem leafHint_none : Refutation.Search.leafHint weakReg {} ctx = none := by decide

theorem checkLeafPlan_keeps : checkLeafPlan weakReg {} ctx (.leaf .lean) = some [ctx] := by
  decide

/-! ## The context really is satisfiable -/

/-- `?0, ?1 ↦ ~0`: then `extract(sign(~0, "k"))` normalizes to the fresh atom `~0`. -/
def tv : sig.TermValuation := fun _ => .fresh 0

theorem tv_fresh : (nrm (freshPat.eval tv)).IsFresh := by decide
theorem tv_eq : nrm (freshPat.eval tv) = nrm (destructorPat.eval tv) := by decide

theorem ctx_realized : CtxRealized weakReg [] ctx := by
  refine CtxRealized.of_trace ⟨_, .refl _⟩ tv (fun _ => 0) fun _ => ?_
  intro c hc
  simp only [ctx, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact tv_fresh
  · exact tv_eq

theorem empty_trace_valid : weakReg.DetailedTraces [] := ⟨_, .refl _⟩

/-- **The regression.**  (1) + (3): the ungated closer's soundness statement, stripped of
the `FreshSafe` hypothesis the gate now supplies, is FALSE.  Any refactor that lets the
checker reach disjunct 4 or 7 without the flag reintroduces this unsoundness. -/
theorem old_closer_unsound :
    ¬ (∀ (dt : GDetailedTrace sig) (c : Ctx sig),
        checkCloserF true c .contra = true → CtxRealized weakReg dt c → False) :=
  fun h => h [] ctx ungated_closes ctx_realized

/-- With the law the gate stands for, the ungated closer is sound (`checkCloserF_contra_sound'`):
on this satisfiable context it fires, so the carrier lacks the law. -/
theorem law_needed : ¬ weakReg.theory.FreshSafe :=
  fun hfs => checkCloserF_contra_sound' weakReg ctx true false (fun _ => hfs) (by simp)
    ungated_closes ctx_realized

end Tamalean.Test.Checker.ClosureRegression
