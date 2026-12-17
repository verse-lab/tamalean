module

public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Engine.Syntax.Deconstruction
public import Tamalean.Engine.Normalized.RegistryEvidence
import Tamalean.Metatheory.Normalized.Origination
public import Tamalean.Metatheory.Normalized.Providers

/-!
# Chains of deconstruction steps

Tamarin answers "how did the attacker extract this message?" with a *chain*: the `KD` fact that
the reception of an output concludes, and deconstruction steps from it, each reading the `KD`
that the step before it concluded, down to the `KD` asked for (`ChainG`, and `solvePremise` and
`solveChain` in `lib/theory/src/Theory/Constraint/Solver/Goals.hs`).

* `DeconPath dt π i k j l` is that relation on a trace, by positions, under the trace's provider
  assignment `π` (`Providers`): conclusion `k` of the step at `i` reaches premise `l` of the step
  at `j` through edges and steps of deconstruction rules (`GProtocolRule.isDeconstruction`).  It
  is what the constraint `Constraint.chain` means.
* `GRuleRegistry.kdFromOutputs` is the fact about a registry that makes every `KD` premise the
  end of such a chain: only the rule that receives an output (`AttackerRules.irecv`) and
  deconstruction rules conclude `KD` (`RegistryEvidence.lean`, with its decidable form).
* `deconPath_of_premise` is the consequence: on a trace of such a registry, a `KD` premise is
  reached so from the conclusion of a step of `irecv`, walking back along `π`.  The walk back
  from the premise that Tamarin's solver never makes (it does not end as a search) is made here
  once, in the proof, by induction on the position.

The lemmas on the destruction shape of a rule (`DeconstructionFirst.destruction?`,
`Deconstruction.lean`) are here too.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The destruction shape of a rule -/

namespace DeconstructionFirst
open Tamalean.Engine.DeconstructionFirst

theorem kdArg?_eq_some {P : GFactPattern Sig} {p : Sig.GTermPattern} :
    kdArg? P = some p ↔ P = .KD p := by
  cases P <;> simp [kdArg?]

theorem kuArg?_eq_some {P : GFactPattern Sig} {p : Sig.GTermPattern} :
    kuArg? P = some p ↔ P = .KU p := by
  cases P <;> simp [kuArg?]

/-- **What the destruction shape gives**: no action, no side condition, the one conclusion
`KD ρ`, the `KD` premise `c`, and every other premise a `KU` of one of `keys`. -/
theorem destruction?_spec {r : GProtocolRule Sig} {c ρ : Sig.GTermPattern}
    {keys : List Sig.GTermPattern} (h : destruction? r = some (c, keys, ρ)) :
    r.actions = [] ∧ r.sideConditions = [] ∧ r.conclusions = [.KD ρ] ∧
      GFactPattern.KD c ∈ r.premises ∧
      (∀ P ∈ r.premises, P = .KD c ∨ ∃ k ∈ keys, P = .KU k) ∧
      ∀ k ∈ keys, GFactPattern.KU k ∈ r.premises := by
  unfold destruction? at h
  split at h
  · rename_i hif
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.or_eq_true] at hif
    obtain ⟨⟨ha, hs⟩, hp⟩ := hif
    split at h
    · rename_i ρ' c' hc hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hcm : c' ∈ r.premises.filterMap kdArg? := by rw [hk]; exact List.mem_singleton_self _
      obtain ⟨P₀, hP₀, hPc⟩ := List.mem_filterMap.mp hcm
      refine ⟨ha, hs, hc, kdArg?_eq_some.mp hPc ▸ hP₀, fun P hP => ?_, fun k hk' => ?_⟩
      · rcases hp P hP with hd | hu
        · obtain ⟨p, hpP⟩ := Option.isSome_iff_exists.mp hd
          have : p ∈ r.premises.filterMap kdArg? := List.mem_filterMap.mpr ⟨P, hP, hpP⟩
          rw [hk, List.mem_singleton] at this
          subst this
          exact .inl (kdArg?_eq_some.mp hpP)
        · obtain ⟨k, hkP⟩ := Option.isSome_iff_exists.mp hu
          exact .inr ⟨k, List.mem_filterMap.mpr ⟨P, hP, hkP⟩, kuArg?_eq_some.mp hkP⟩
      · obtain ⟨P, hP, hkP⟩ := List.mem_filterMap.mp hk'
        exact kuArg?_eq_some.mp hkP ▸ hP
    · cases h
  · cases h

end DeconstructionFirst

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A fact pattern whose instance is a `KD` fact is a `KD` pattern, of a pattern with that
value. -/
theorem GFactPattern.eq_KD_of_evalT {T : GTheory Sig} {F : GFactPattern Sig}
    {ρ : Sig.TermValuation} {u : Sig.GTerm} (h : F.evalT T ρ = GFact.KD u) :
    ∃ p, F = .KD p ∧ T.normTerm (p.eval ρ) = u := by
  cases F with
  | KD p =>
      refine ⟨p, rfl, ?_⟩
      simpa [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms] using h
  | In _ | Out _ | Fr _ | KU _ | K _ | ProtoFact _ _ =>
      simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms] at h

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A step of a deconstruction rule** reads `KD` of its carrier's value, and that `KD` only,
and concludes `KD` of its conclusion's value, and that `KD` only. -/
theorem GStep.kd_of_destruction {st : GStep Sig} {c ρ : Sig.GTermPattern}
    {keys : List Sig.GTermPattern}
    (hd : DeconstructionFirst.destruction? st.lawfulRule.rule = some (c, keys, ρ))
    (t : Sig.GTerm) :
    (GFact.KD t ∈ st.premise ↔ st.theory.normTerm (c.eval st.valuation) = t) ∧
      (GFact.KD t ∈ st.conclusion ↔ st.theory.normTerm (ρ.eval st.valuation) = t) := by
  obtain ⟨-, -, hconc, hmem, hprems, -⟩ := DeconstructionFirst.destruction?_spec hd
  have hKD : ∀ p : Sig.GTermPattern, (GFactPattern.KD p).evalT st.theory st.valuation =
      GFact.KD (st.theory.normTerm (p.eval st.valuation)) := fun p => by
    simp [GFactPattern.evalT, st.theory.normFact_eq, GFact.eval, GFact.mapTerms]
  constructor
  · rw [GStep.mem_premise]
    constructor
    · rintro ⟨P, hP, hev⟩
      obtain ⟨p, rfl, hp⟩ := GFactPattern.eq_KD_of_evalT hev
      rcases hprems _ hP with h | ⟨k, -, h⟩
      · cases h
        exact hp
      · cases h
    · rintro rfl
      exact ⟨_, hmem, hKD c⟩
  · rw [GStep.mem_conclusion, hconc]
    constructor
    · rintro ⟨P, hP, hev⟩
      rw [List.mem_singleton] at hP
      subst hP
      rw [hKD] at hev
      exact GFact.KD.inj hev
    · rintro rfl
      exact ⟨_, List.mem_singleton_self _, hKD ρ⟩

/-! ## The chain, by positions -/

/-- **A chain of deconstruction steps, by positions**, on the trace `dt` under its provider
assignment `π`: conclusion `k` of the step at `i` reaches premise `l` of the step at `j` through
edges, each as `π` says, and deconstruction steps.  It supplies that premise (`here`: an edge),
or it supplies the `KD` premise `kd` of a later step `d` of a deconstruction rule, and the chain
goes on from that step's one conclusion (`step`).  Tamarin's chain goal `(i, k) ~~> (j, l)`,
solved: a path of edges through deconstruction nodes. -/
inductive DeconPath (dt : GDetailedTrace Sig) (π : Nat → Nat → Option (Nat × Nat)) :
    Nat → Nat → Nat → Nat → Prop
  | here {i k j l : Nat} {f : GFact Sig} (hlt : i < j) (hπ : π j l = some (i, k))
      (hc : dt.conclusion? i k = some f) (hp : dt.premise? j l = some f) :
      DeconPath dt π i k j l
  | step {i k d kd j l : Nat} {m : Sig.GTerm} (hlt : i < d) (hπ : π d kd = some (i, k))
      (hc : dt.conclusion? i k = some (.KD m)) (hp : dt.premise? d kd = some (.KD m))
      (hd : d < dt.length) (hdec : (dt[d]'hd).lawfulRule.rule.isDeconstruction = true)
      (rest : DeconPath dt π d 0 j l) : DeconPath dt π i k j l

namespace DeconPath

variable {dt : GDetailedTrace Sig} {π : Nat → Nat → Option (Nat × Nat)} {i k j l : Nat}

/-- A chain orders its two ends. -/
theorem lt (h : DeconPath dt π i k j l) : i < j := by
  induction h with
  | here hlt => exact hlt
  | step hlt _ _ _ _ _ _ ih => exact Nat.lt_trans hlt ih

/-- **A chain is extended at its end** by a later deconstruction step, the end being that step's
`KD` premise: the edge from the step's conclusion to a premise of a later step. -/
theorem snoc (h : DeconPath dt π i k j l) {m : Sig.GTerm}
    (hpj : dt.premise? j l = some (.KD m)) (hj : j < dt.length)
    (hdec : (dt[j]'hj).lawfulRule.rule.isDeconstruction = true) {j' l' : Nat} {f : GFact Sig}
    (hlt : j < j') (hπ : π j' l' = some (j, 0)) (hc : dt.conclusion? j 0 = some f)
    (hp : dt.premise? j' l' = some f) : DeconPath dt π i k j' l' := by
  induction h with
  | here hlt' hπ' hc' hp' =>
      rw [hpj] at hp'
      cases hp'
      exact .step hlt' hπ' hc' hpj hj hdec (.here hlt hπ hc hp)
  | step hlt' hπ' hc' hp' hd' hdec' _ ih =>
      exact .step hlt' hπ' hc' hp' hd' hdec' (ih hpj hj hdec hlt hπ hc)

end DeconPath

/-- **A `KD` premise is reached from a received output**: on a trace of a registry in which only
`irecv` and deconstruction rules conclude `KD` (`kdFromOutputs`), with a provider assignment `π`,
a `KD` premise of a step is the end of a chain, by positions, from the one conclusion of an
earlier step of `irecv`.  The walk follows `π` back: the premise's provider concludes `KD`, so it
is a step of `irecv`, where the walk stops, or of a deconstruction rule, whose `KD` premise has a
provider in turn. -/
theorem deconPath_of_premise {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hB : registry.kdFromOutputs)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π) :
    ∀ (j : Nat) {l : Nat} {u : Sig.GTerm}, dt.premise? j l = some (.KD u) →
      ∃ r, ∃ hr : r < dt.length, (dt[r]'hr).lawfulRule = AttackerRules.irecv Sig ∧
        DeconPath dt π r 0 j l := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro l u hp
    -- the premise's provider
    obtain ⟨i, k, hπik, hij, hc⟩ := hπ.supplies hp
    obtain ⟨hi, hck⟩ := GDetailedTrace.conclusion?_eq_some.mp hc
    simp only [GStep.conclusion?, Option.map_eq_some_iff] at hck
    obtain ⟨C, hCk, hev⟩ := hck
    obtain ⟨p, rfl, -⟩ := GFactPattern.eq_KD_of_evalT hev
    have hkd : DeconstructionFirst.concludesKD (dt[i]'hi).lawfulRule.rule = true :=
      List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hCk, rfl⟩
    obtain ⟨_, hsteps⟩ := id htr
    obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hi
    rcases hB _ htrans.rule_mem hkd with hir | hdec
    · -- a step of `irecv`, whose one conclusion it is
      have hk : k = 0 := by
        rw [hir] at hCk
        simp only [AttackerRules.irecv] at hCk
        cases k with
        | zero => rfl
        | succ k => simp at hCk
      subst hk
      exact ⟨i, hi, hir, .here hij hπik hc hp⟩
    · -- a deconstruction step, whose `KD` premise has a provider in turn
      obtain ⟨⟨c, keys, ρ⟩, hd⟩ := Option.isSome_iff_exists.mp hdec
      obtain ⟨-, -, hconc, hmem, -, -⟩ := DeconstructionFirst.destruction?_spec hd
      have hk : k = 0 := by
        rw [hconc] at hCk
        cases k with
        | zero => rfl
        | succ k => simp at hCk
      subst hk
      obtain ⟨kd, hkd⟩ := List.mem_iff_getElem?.mp hmem
      have hpkd : dt.premise? i kd =
          some (.KD ((dt[i]'hi).theory.normTerm (c.eval (dt[i]'hi).valuation))) := by
        refine GDetailedTrace.premise?_eq_some.mpr ⟨hi, ?_⟩
        simp [GStep.premise?, hkd, GFactPattern.evalT, (dt[i]'hi).theory.normFact_eq,
          GFact.eval, GFact.mapTerms]
      obtain ⟨r, hr, hirr, hpath⟩ := ih i hij hpkd
      exact ⟨r, hr, hirr, hpath.snoc hpkd hi hdec hij hπik hc hp⟩

end Tamalean.Metatheory
