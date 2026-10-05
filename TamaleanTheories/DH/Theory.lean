import TamaleanTheories.DH.Clash
import TamaleanCore.Theory.Theory
import TamaleanCore.Normalized.ModuloTheory

open TamaleanCore

/-!
# The DH theory carrier

`TamaleanTheories.DH.theory Sig exp` is the engine's AC/tower carrier
`GTheory.ofACSpec` at the one-tower-symbol spec `AC.towerSpec₁ exp`: exponent
commutativity `exp(exp(b,x),y) = exp(exp(b,y),x)`, decided by the certified `dhNorm`
(`DH.dhNorm_isNormalizingFor`).  This is the exponent-tower commutativity fragment
needed by the current DH example, not the full Tamarin DH algebra with exponent
multiplication, inverse, and unit laws; other function symbols remain opaque.

The second half lifts the routing criterion of `DeterminateMatch.lean` from terms to
facts and actions, which is the form a source refinement would use: steer the search to
positions passing `DeterminateFact`, and there inversion pins the valuation exactly as
it does today (`evalT_determinesFact`).
-/

namespace TamaleanTheories.DH

variable {Sig : GProtocolSignature}

/-- **The DH theory**: exponent commutativity, the instance `AC.towerSpec₁ exp`. -/
def theory (Sig : GProtocolSignature) (exp : Sig.FunSym) : GTheory Sig :=
  GTheory.ofACSpec (AC.towerSpec₁ exp)

theorem theory_normTerm (exp : Sig.FunSym) (t : Sig.GTerm) :
    (theory Sig exp).normTerm t = dhNorm exp t := rfl

/-- The DH carrier represents precisely the certified exponent-commutativity
closure from `DH/NormalizeSpec.lean`. -/
theorem theory_termEq_iff (exp : Sig.FunSym) (s t : Sig.GTerm) :
    (theory Sig exp).TermEq s t ↔
      Normalization.EquationalEq (dhEq exp) s t := by
  exact GTheory.ofACSpec_termEq_iff (AC.towerSpec₁ exp) s t

/-! ## The routing criterion, lifted to facts and actions

This is the form the checker would consume: a source refinement steers the search to
fact positions that pass `DeterminateFact`, and there inversion still pins the
valuation exactly as it does today. -/


/-- `Determinate`, at a fact pattern. -/
def DeterminateFact (exp : Sig.FunSym) : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => Determinate exp t
  | .ProtoFact _ args => DeterminateList exp args

/-- `Determinate`, at an action pattern. -/
def DeterminateAction (exp : Sig.FunSym) : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => Determinate exp t
  | .ProtoAction _ args => DeterminateList exp args

private theorem det_of_list {exp : Sig.FunSym} {args : List Sig.GTermPattern}
    {v₁ v₂ : Sig.TermValuation}
    (h₁ : ∀ id, dhNorm exp (v₁ id) = v₁ id) (h₂ : ∀ id, dhNorm exp (v₂ id) = v₂ id)
    (hdet : DeterminateList exp args = true)
    (heq : (args.map (GTermPattern.eval · v₁)).map (dhNorm exp)
      = (args.map (GTermPattern.eval · v₂)).map (dhNorm exp)) :
    ∀ id ∈ args.flatMap GTermPattern.metas, v₁ id = v₂ id := by
  intro id hid
  simp only [List.mem_flatMap] at hid
  obtain ⟨q, hq, hqid⟩ := hid
  refine evalN_determines exp h₁ h₂ q (determinateList_mem exp hdet q hq) ?_ id hqid
  simp only [List.map_map] at heq
  exact map_eq_pointwise args heq q hq

/-- **Fact-level determinacy modulo DH.**  At a fact position the criterion accepts,
two runs explaining the same (normalized) fact agree on its metavariables — which is
exactly what a backward search needs in order to invert there. -/
theorem evalT_determinesFact (exp : Sig.FunSym) {v₁ v₂ : Sig.TermValuation}
    (h₁ : ∀ id, dhNorm exp (v₁ id) = v₁ id) (h₂ : ∀ id, dhNorm exp (v₂ id) = v₂ id)
    (F : GFactPattern Sig) (hdet : DeterminateFact exp F = true)
    (heq : F.evalT (theory Sig exp) v₁ = F.evalT (theory Sig exp) v₂) :
    ∀ id ∈ F.metas, v₁ id = v₂ id := by
  cases F with
  | In t | Out t | Fr t | KD t | KU t =>
      simp only [GFactPattern.evalT, theory, GTheory.ofACSpec, GFact.mapTerms, GFactPattern.eval] at heq
      injection heq with heq
      exact evalN_determines exp h₁ h₂ t hdet heq
  | ProtoFact s args =>
      simp only [GFactPattern.evalT, theory, GTheory.ofACSpec, GFact.mapTerms, GFactPattern.eval] at heq
      injection heq with _ heq
      exact det_of_list h₁ h₂ hdet heq



/-- The exponent-commutation fragment, as a `ModuloTheory`: what a model over this carrier
states its theorems modulo. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig) {exp : Sig.FunSym}
    (hth : registry.theory = theory Sig exp) : ModuloTheory registry :=
  ModuloTheory.ofCarrier registry (dhEq exp) _ hth
    (fun s t => (theory_termEq_iff exp s t).symm) (fun _ => rfl) (fun _ => rfl)

end TamaleanTheories.DH
