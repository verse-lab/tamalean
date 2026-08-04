import TamaleanCore.AcceptedCipher

/-!
# Checked constructor guards

An immediate `kuApply` source for a constructor application consumes
construction knowledge of each constructor argument.  This module packages the
small syntactic check needed by `AcceptedCipher.AnalysisCertificate`'s
`constructorSource` callback: a designated guard pattern must be one particular
argument of a well-formed outer constructor application.

The soundness theorem accounts for the two valuations involved.  The carrier
and guard are evaluated with the query valuation, while the generated
`kuApply` rule uses the firing step's valuation.  Equality of the concrete
constructor conclusion pins the selected rule parameter to the selected query
argument, yielding the actual `KU` premise.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

namespace ConstructorGuard

/-- The designated constructor-argument position. -/
structure Cert where
  argumentIdx : Nat
  deriving DecidableEq, Repr

/-- Validate that `carrier` is a correctly applied constructor and that the
certificate's designated argument is exactly `guard`. -/
def check (carrier guard : Sig.GTermPattern) (cert : Cert) : Bool :=
  match carrier with
  | .func f args =>
      decide (args.length = Sig.funArity f) &&
        !Sig.isDestructor f &&
        decide (args[cert.argumentIdx]? = some guard)
  | .metaVar _ | .concrete _ => false

/-! ## Untrusted certificate synthesis -/

/-- Find a matching argument position, then retain it only when the trusted
checker accepts the complete constructor discipline. -/
def synthesize? (carrier guard : Sig.GTermPattern) : Option Cert :=
  match carrier with
  | .func _ args =>
      match (List.range args.length).find? fun idx =>
          decide (args[idx]? = some guard) with
      | none => none
      | some idx =>
          let cert : Cert := ⟨idx⟩
          if check carrier guard cert then some cert else none
  | .metaVar _ | .concrete _ => none

/-! ## Soundness -/

/-- The proposition decoded from a successful constructor-guard check. -/
theorem check_sound (carrier guard : Sig.GTermPattern) (cert : Cert)
    (hcheck : check carrier guard cert = true) :
    ∃ f args,
      carrier = .func f args ∧
      args.length = Sig.funArity f ∧
      Sig.isDestructor f = false ∧
      args[cert.argumentIdx]? = some guard := by
  cases carrier with
  | metaVar id => simp [check] at hcheck
  | concrete term => simp [check] at hcheck
  | func f args =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      have hconstructor : Sig.isDestructor f = false := by
        cases hdest : Sig.isDestructor f
        · rfl
        · simp [hdest] at hcheck
      exact ⟨f, args, rfl, hcheck.1.1, hconstructor, hcheck.2⟩

/-- A checked carrier pattern evaluates to a ground constructed term. -/
def constructedTerm (carrier guard : Sig.GTermPattern) (cert : Cert)
    (hcheck : check carrier guard cert = true)
    (queryValuation : Sig.TermValuation) :
    AcceptedCipher.ConstructedTerm (carrier.eval queryValuation) := by
  cases carrier with
  | metaVar id => simp [check] at hcheck
  | concrete term => simp [check] at hcheck
  | func f args =>
      exact
        { head := f
          args := args.map (GTermPattern.eval · queryValuation)
          term_eq := by simp }

/-- Any generated `kuApply` step producing the checked carrier instance has
construction knowledge of the checked guard instance in its actual premise.

The conclusion is intentionally about `step.premise`, not just the symbolic
rule premise, so it can be passed directly to
`AcceptedCipher.AnalysisCertificate.constructorSource`. -/
theorem producer_guard_premise
    (carrier guard : Sig.GTermPattern) (cert : Cert)
    (hcheck : check carrier guard cert = true)
    (queryValuation : Sig.TermValuation)
    {step : GStep Sig}
    (hsource : step.lawfulRule ∈ AttackerRules.kuApplyRules Sig)
    (hconcl : GFact.KU (carrier.eval queryValuation) ∈ step.conclusion) :
    GFact.KU (guard.eval queryValuation) ∈ step.premise := by
  obtain ⟨carrierHead, carrierArgs, hcarrier, harity, _hconstructor, hguardAt⟩ :=
    check_sound carrier guard cert hcheck
  subst carrier
  obtain ⟨producerHead, hkuApply⟩ :=
    FreshSecrecy.kuApplyRule_of_mem hsource
  have hproduced :
      GTerm.func carrierHead
          (carrierArgs.map (GTermPattern.eval · queryValuation)) =
        GTerm.func producerHead
          ((List.range (Sig.funArity producerHead)).map fun idx =>
            step.valuation ⟨idx⟩) := by
    rw [GStep.conclusion, hkuApply] at hconcl
    simpa only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_singleton, GFactPattern.eval,
      GTermPattern.eval_func, GFact.KU.injEq, List.map_map,
      Function.comp_apply, GTermPattern.eval_metaVar] using hconcl
  have hhead : carrierHead = producerHead := by
    injection hproduced
  subst producerHead
  have hargs :
      carrierArgs.map (GTermPattern.eval · queryValuation) =
        (List.range (Sig.funArity carrierHead)).map fun idx =>
          step.valuation ⟨idx⟩ := by
    injection hproduced
  have hidx : cert.argumentIdx < carrierArgs.length :=
    (List.getElem?_eq_some_iff.mp hguardAt).1
  have hguardGet : carrierArgs[cert.argumentIdx]'hidx = guard :=
    (List.getElem?_eq_some_iff.mp hguardAt).2
  have hidxArity : cert.argumentIdx < Sig.funArity carrierHead := by
    simpa [harity] using hidx
  have hselected := congrArg (fun terms => terms[cert.argumentIdx]?) hargs
  have hqueryAt :
      (carrierArgs.map (GTermPattern.eval · queryValuation))[cert.argumentIdx]? =
        some (guard.eval queryValuation) := by
    rw [List.getElem?_eq_getElem (by simpa using hidx), List.getElem_map,
      hguardGet]
  have hproducerAt :
      ((List.range (Sig.funArity carrierHead)).map fun idx =>
        step.valuation ⟨idx⟩)[cert.argumentIdx]? =
          some (step.valuation ⟨cert.argumentIdx⟩) := by
    rw [List.getElem?_eq_getElem (by simpa using hidxArity),
      List.getElem_map, List.getElem_range]
  have hguardEval :
      guard.eval queryValuation = step.valuation ⟨cert.argumentIdx⟩ := by
    change
      (carrierArgs.map (GTermPattern.eval · queryValuation))[cert.argumentIdx]? =
        ((List.range (Sig.funArity carrierHead)).map fun idx =>
          step.valuation ⟨idx⟩)[cert.argumentIdx]? at hselected
    rw [hqueryAt, hproducerAt] at hselected
    exact Option.some.inj hselected
  rw [GStep.mem_premise]
  refine ⟨.KU (.metaVar ⟨cert.argumentIdx⟩), ?_, ?_⟩
  · rw [hkuApply]
    simp [AttackerRules.kuApplyRule, hidxArity]
  · simp [GFactPattern.eval, hguardEval]

end ConstructorGuard

end TamaleanCore
