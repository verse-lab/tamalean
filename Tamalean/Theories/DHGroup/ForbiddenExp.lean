module

public import Tamalean.Theories.DHGroup.ProductSplit
public import Tamalean.Core.Proof.Checker.RedundancyForbidden
public import Tamalean.Core.Proof.Constraints.GroupSplitSound
import Tamalean.Core.Normalized.NodeNormalSound

/-!
# Forbidden exponentiation: the forbidden pattern, and the requirements with it

Diffie–Hellman forbids an exponentiation the attacker could replace by constructions
(`forbiddenExp`, `DeductionOrder.lean`, Tamarin's `hasForbiddenExp`,
`Theory/Constraint/Solver/Contradictions.hs:359-379`): a `d_exp_0` step that reads `KU(e)` and
concludes `KD(g^c)`, with `g` without a fresh name and every atom of `c` an atom of `e`.  The
built-in criteria rule it out (`DeductionOrder.forbiddenStep`).  This file has the forbidden
pattern that reads it off a refutation context (`forbiddenExpPattern`), which closes a leaf in
the search and while a table of sources is computed, and the requirements of the criteria with
it (`DeductionRequirements.order`).

**The pattern** (`forbiddenExpNode`): a node of `d_exp_0` whose conclusion, read after the
context's definitions and normalized as a pattern, is `g^c` with `g` a public name, where every
atom written in `c` is an atom in every instance (`patternAtomsOk`), and each one with a non-zero
count is an atom the product split reads off the exponent the step reads as `KU`
(`splitPatternAtoms`: it survives in every instance that realizes the context).  A pattern stands
for the normal forms of its instances, so the atoms of the exponent are read only where the
context tells them apart, as Tamarin's terms, normal in every instance (N1), are.

**Its soundness** (`forbiddenExpPattern`): at a realizing valuation, the step's conclusion is the
normal form of `g^c`.  Where the exponent normalizes to `one` the step concludes `KD(g)`, which
the fresh-names criterion rules out; otherwise it concludes `g^c` for the normal form `c` of the
exponent, every atom of which has a non-zero coefficient (its bag is reduced), so comes from a
written atom (`patternAtoms_cover`), which is an atom of the step's exponent: the step is
forbidden.
-/

@[expose] public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization
open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The group of exponents at the symbols. -/
abbrev exponentGroup (S : Symbols Sig.toGTermSignature) : SymbolGroup Sig.toGTermSignature :=
  ⟨S.mult, some S.inv, S.one⟩

/-! ## The pattern -/

/-- **A forbidden exponentiation, read off a node**: the node is of `d_exp_0`, its conclusion,
after the context's definitions and normalized, is `g^c` with `g` a public name, every atom
written in `c` is an atom in every instance, and each with a non-zero count survives, as the
product split reads it, in the exponent the node reads as `KU`. -/
def forbiddenExpNode (registry : GRuleRegistry Sig) (S : Symbols Sig.toGTermSignature)
    (inT : Sig.FunSym → Bool) (ctx : Ctx Sig) (n : Node Sig) : Bool :=
  decide (theoryDeconstruction? inT n.rule.rule = some (S.exp, 0)) &&
    match resolveNorm registry.theory (ctxDefs registry.theory ctx)
        (.func S.exp [n.σ ⟨0⟩, n.σ ⟨1⟩]) with
    | .func f [.const _, cp] =>
        decide (f = S.exp) && patternAtomsOk registry (exponentGroup S) ctx cp &&
          ((exponentGroup S).atomsP cp).all fun q =>
            decide (patCoeff (exponentGroup S) q cp = 0) ||
              (splitPatternAtoms registry (exponentGroup S) ctx
                (resolveNorm registry.theory (ctxDefs registry.theory ctx) (n.σ ⟨1⟩))).contains q
    | _ => false

/-- What `forbiddenExpNode` says. -/
theorem forbiddenExpNode_spec {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
    {inT : Sig.FunSym → Bool} {ctx : Ctx Sig} {n : Node Sig}
    (h : forbiddenExpNode registry S inT ctx n = true) :
    theoryDeconstruction? inT n.rule.rule = some (S.exp, 0) ∧
      ∃ g cp, resolveNorm registry.theory (ctxDefs registry.theory ctx)
          (.func S.exp [n.σ ⟨0⟩, n.σ ⟨1⟩]) = .func S.exp [.const g, cp] ∧
        patternAtomsOk registry (exponentGroup S) ctx cp = true ∧
        ∀ q ∈ (exponentGroup S).atomsP cp, patCoeff (exponentGroup S) q cp ≠ 0 →
          q ∈ splitPatternAtoms registry (exponentGroup S) ctx
            (resolveNorm registry.theory (ctxDefs registry.theory ctx) (n.σ ⟨1⟩)) := by
  unfold forbiddenExpNode at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hm⟩ := h
  refine ⟨hd, ?_⟩
  split at hm
  · next f g cp heq =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        List.contains_iff_mem] at hm
      obtain ⟨⟨rfl, hok⟩, hall⟩ := hm
      exact ⟨g, cp, heq, hok, fun q hq hc => (hall q hq).resolve_left hc⟩
  · cases hm

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S)

/-- **The forbidden pattern `forbiddenExp`**: a context with a node of a forbidden exponentiation
(`forbiddenExpNode`).  No trace that meets fresh names and has no forbidden exponentiation
realizes one. -/
def forbiddenExpPattern : ForbiddenPattern registry fun dt =>
    freshNamesCriterion dt ∧ ∀ st ∈ dt, forbiddenExp S C.tests.inT st = false where
  name := "forbiddenExp"
  check ctx := ctx.any fun c => match c with
    | .node _ n => forbiddenExpNode registry S C.tests.inT ctx n
    | _ => false
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, -, henv⟩ := hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        simp only at hb
        obtain ⟨hlt, hrule, hparams⟩ := henv _ hc
        have hst : dt[iv j] ∈ dt := List.getElem_mem hlt
        generalize dt[iv j] = st at hst hrule hparams
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory st hst
        obtain ⟨hd, g, cp, hR, hok, hsurv⟩ := forbiddenExpNode_spec hb
        obtain ⟨-, -, hr⟩ := theoryDeconstruction?_eq_some hd
        have hr' : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.exp 0 := by
          rw [hrule]; exact hr
        have har := C.ok.arity_exp
        have hparam : ∀ k < 2, registry.theory.normTerm (st.valuation ⟨k⟩) =
            registry.theory.normTerm ((n.σ ⟨k⟩).eval tv) := by
          intro k hk
          refine hparams _ ?_
          rw [hr]
          simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range, har]
          exact ⟨k, hk, rfl⟩
        have hidem := registry.theory.normTerm_idempotent
        have hres : ∀ p, registry.theory.normTerm ((resolveNorm registry.theory
            (ctxDefs registry.theory ctx) p).eval tv) = registry.theory.normTerm (p.eval tv) :=
          normTerm_eval_resolveNorm registry.theory (resolveN_sound registry.theory tv
            (ctxDefs_sound registry henv) _)
        have hdh := C.dh
        -- the step's conclusion is the normal form of `g^c`
        generalize hce : registry.theory.normTerm (cp.eval tv) = cn
        have hcn : registry.theory.normTerm cn = cn := by rw [← hce, hidem]
        have hgn : registry.theory.normTerm (.const g : Sig.GTerm) = .const g :=
          registry.theory.atomsFixed.2 g
        have hconc : st.theory.normTerm (.func S.exp (constructionArgs st.valuation S.exp)) =
            registry.theory.normTerm (.func S.exp [.const g, cn]) := by
          have hargs : constructionArgs st.valuation S.exp =
              [st.valuation ⟨0⟩, st.valuation ⟨1⟩] := by
            simp [constructionArgs, har, List.range_succ]
          rw [hth, hargs]
          have h1 : registry.theory.normTerm (.func S.exp [st.valuation ⟨0⟩, st.valuation ⟨1⟩]) =
              registry.theory.normTerm (.func S.exp [(n.σ ⟨0⟩).eval tv, (n.σ ⟨1⟩).eval tv]) :=
            registry.theory.normFunc_congr S.exp _ _ (by
              simp [hparam 0 (by omega), hparam 1 (by omega)])
          have h2 := hres (.func S.exp [n.σ ⟨0⟩, n.σ ⟨1⟩])
          rw [hR] at h2
          simp only [GTermPattern.eval, GTermPattern.evalList_eq, List.map_cons,
            List.map_nil] at h2
          rw [h1]
          refine h2.symm.trans (registry.theory.normFunc_congr S.exp _ _ ?_)
          simp [hgn, hce, hcn]
        have hKD : GFact.KD (st.theory.normTerm (.func S.exp (constructionArgs st.valuation S.exp)))
            ∈ st.conclusion := (deconstruction_mem_conclusion hr').mpr rfl
        by_cases h1 : cn = .func S.one []
        · -- the exponent normalizes to `one`: the step concludes `KD(g)`, without a fresh name
          rw [hconc, h1, dh_exp_one hdh, hgn] at hKD
          have := hn.1 st hst _ hKD
          simp [GTerm.freshFree] at this
        · -- the step concludes `g^c`, and it is forbidden
          have hexp : registry.theory.normTerm (.func S.exp [.const g, cn]) =
              .func S.exp [.const g, cn] :=
            hdh.normal_exp hgn hcn (by simp [expNormal, isExp, h1])
          have hforb : forbiddenExp S C.tests.inT st = true := by
            simp only [forbiddenExp, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨by rw [hrule]; exact hd, ?_⟩
            rw [hconc, hexp]
            simp only [forbiddenConclusion, decide_true, Bool.true_and, Bool.and_eq_true,
              List.all_eq_true, decide_eq_true_eq]
            refine ⟨rfl, fun u hu => ?_⟩
            -- an atom of the exponent's normal form comes from a written atom, which survives in
            -- the step's exponent
            have hc0 : (exponentGroup S).coeff u cn ≠ 0 := by
              rw [coeff_eq_gcoef]
              exact gcoef_ne_zero (hdh.normal_bag hcn).1 (inBag_iff_mem_leaves.mpr hu)
            rw [← hce] at hc0
            obtain ⟨q, hq, hqc, hqu⟩ := patternAtoms_cover registry henv
              hdh.degreeLaw.coeffLaw rfl hok hc0
            have hsp := splitPatternAtoms_sound registry henv hdh.degreeLaw.coeffLaw rfl
              (hsurv q hq hqc)
            rw [hres, ← hparam 1 (by omega), hqu] at hsp
            rw [hth]
            exact (mem_atomsT_iff _).mp
              (SymbolGroup.mem_atomsT_of_coeff _ (SymbolGroup.mem_splitAtoms.mp hsp).2)
          rw [hn.2 st hst] at hforb
          cases hforb
    | _ => simp at hb

/-- **The requirements of deconstruction before construction for a registry over the DH
group**: those of normal deduction, those of the commutative criterion, the check that the
carrier's commutative symbols are the group's, which the kernel decides, the group's block and
its forbidden exponentiations (`orderClosure`), with their pattern (`forbiddenExpPattern`), and
its group for the product split (`splitClosure`), for the transparent heads `heads`. -/
def order (hc : CommutativeDeconstruction.Requirements registry)
    (hcomm : registry.theory.commutative.all C.normal.inT = true)
    (heads : List (TransparentHead registry)) : DeductionOrder.Requirements registry heads where
  deduction := C.requirements
  commutative := hc
  commutativeTheory := hcomm
  closure := { C.orderClosure heads with patterns := [C.forbiddenExpPattern] }
  split := C.splitClosure heads

end DeductionRequirements

end Tamalean.Theories.DHGroup
