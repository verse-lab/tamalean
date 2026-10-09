import Tamalean.Engine.Proof.Checker.RedundancyPatterns
import Tamalean.Core.NonRedundant.Redundancy
import Tamalean.Core.Normalized.Origination
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Normalized.NodeSound

/-!
# Forbidden patterns for the three criterion shapes

A criterion contributes forbidden patterns to the checker over non-redundant traces
(`RedundancyCriteria.patterns`, used by `checkCloserR`): decidable properties of a refutation
context that no trace meeting the criteria realizes.  Their soundness is a statement about
realized contexts; the constructors here reduce it to a statement about steps, in the shapes the
criteria come in (`TraceSurgery.lean`):

* `ForbiddenPattern.ofStep`, for a criterion on single steps (`StepLocal`): the context names a
  step (`ruleAt r j`) whose rule, with the premises and conclusions the context records at the
  same slot (`premiseAt P j`, `conclusionAt C j`), has a shape the criterion rules out;
  `ForbiddenPattern.ofStepResolved` is the same for a shape that reads terms after the context's
  definitions;
* `ForbiddenPattern.ofFact`, for a fact no reachable state of a non-redundant trace holds: the
  context places it in a state (`factInState F j`); `ForbiddenPattern.ofFactResolved`, for a fact
  no step of a non-redundant trace concludes: the context places it in a state or records it as
  a conclusion of a step (`conclusionAt F j`), and the shape reads the fact's terms after the
  context's definitions, with the context's public-sorted metavariables;
* `ForbiddenPattern.ofPair`, for a criterion on ordered pairs of steps (`PairwiseOrdered`): two
  named steps of shapes the criterion rules out, at slots the context orders (`ltIdx i j`).

Each takes a shape test `bad`, evaluated by the kernel, and the author's proof that no trace
meeting the criteria has a step (a fact, a pair of steps) of that shape.  `StepMatches` says what
"of that shape" means for a step.  Each reads the context's expansion (`Ctx.expand`), so a step a
node records is read as its loose record; on a valid trace a realized context realizes its
expansion (`Ctx.expand_holds`).

The definitions it is about are in `RedundancyPatterns.lean`.
-/

namespace Tamalean.Core

open Refutation.Checker

variable {Sig : GProtocolSignature} {registry : GRuleRegistry Sig}
variable {π : Nat → Nat → Option (Nat × Nat)}
  {NR : GDetailedTrace Sig → Prop}

namespace ForbiddenPattern

theorem mem_premisesAt {ctx : Ctx Sig} {j : TimeMetaId} {P : GFactPattern Sig}
    (h : P ∈ premisesAt ctx j) : Constraint.premiseAt P j ∈ ctx := by
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp h
  cases c <;> simp at he
  obtain ⟨rfl, rfl⟩ := he
  exact hc

theorem mem_conclusionsAt {ctx : Ctx Sig} {j : TimeMetaId} {C : GFactPattern Sig}
    (h : C ∈ conclusionsAt ctx j) : Constraint.conclusionAt C j ∈ ctx := by
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp h
  cases c <;> simp at he
  obtain ⟨rfl, rfl⟩ := he
  exact hc

/-- The step fires `r`, and has the premises `Ps` and the conclusions `Cs` under `tv`. -/
def StepMatches (registry : GRuleRegistry Sig) (st : GStep Sig) (tv : Sig.TermValuation)
    (r : GLawfulProtocolRule Sig) (Ps Cs : List (GFactPattern Sig)) : Prop :=
  st.lawfulRule = r ∧ (∀ P ∈ Ps, P.evalT registry.theory tv ∈ st.premise) ∧
    ∀ C ∈ Cs, C.evalT registry.theory tv ∈ st.conclusion

/-- A step a realized context names, with what the context records at its slot. -/
theorem stepMatches_of_holds {ctx : Ctx Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} (hreal : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {r : GLawfulProtocolRule Sig} {j : TimeMetaId} (hr : Constraint.ruleAt r j ∈ ctx) :
    ∃ h : iv j < dt.length,
      StepMatches registry dt[iv j] tv r (premisesAt ctx j) (conclusionsAt ctx j) := by
  obtain ⟨h, hrule⟩ := hreal _ hr
  refine ⟨h, hrule, fun P hP => ?_, fun C hC => ?_⟩
  · obtain ⟨_, hm⟩ := hreal _ (mem_premisesAt hP)
    exact hm
  · obtain ⟨_, hm⟩ := hreal _ (mem_conclusionsAt hC)
    exact hm

/-- **A forbidden step**, for a criterion on single steps: a context that names a step whose
shape `bad` accepts.  The author proves that no trace meeting the criteria has a step of such a
shape. -/
def ofStep (name : String) (bad : StepShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ st ∈ dt, ∀ tv r Ps Cs,
      bad r Ps Cs = true → StepMatches registry st tv r Ps Cs → False) :
    ForbiddenPattern registry NR where
  name := name
  check ctx := ctx.expand.any fun c => match c with
    | .ruleAt r j => bad r (premisesAt ctx.expand j) (conclusionsAt ctx.expand j)
    | _ => false
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    have hreal := Ctx.expand_holds hv.1 hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | ruleAt r j =>
        obtain ⟨h, hm⟩ := stepMatches_of_holds hreal hc
        exact sound hn _ (List.getElem_mem h) tv r _ _ hb hm
    | _ => simp at hb

/-- **A forbidden step, read after the context's definitions**, for a criterion on single steps:
as `ofStep`, with a shape test that is given the substitution of the context's definitions
(`resolvedStepCheck`).  The author proves that no trace meeting the criteria has a step of a shape
`bad` accepts under a substitution `res` that keeps the value of every pattern; the substitution
of a realized context's definitions does (`resolveN_sound`). -/
def ofStepResolved (name : String) (bad : ResolvedStepShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ st ∈ dt, ∀ tv res r Ps Cs,
      (∀ p : Sig.GTermPattern,
        registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv)) →
      bad res r Ps Cs = true → StepMatches registry st tv r Ps Cs → False) :
    ForbiddenPattern registry NR where
  name := name
  check := resolvedStepCheck registry.theory bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    have hreal := Ctx.expand_holds hv.1 hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | ruleAt r j =>
        obtain ⟨h, hm⟩ := stepMatches_of_holds hreal hc
        exact sound hn _ (List.getElem_mem h) tv _ r _ _
          (resolveN_sound registry.theory tv (ctxDefs_sound registry hreal) _) hb hm
    | _ => simp at hb

/-- **A forbidden fact**: a context that places in a state a fact `bad` accepts.  The author proves
that no state reached on a trace meeting the criteria holds such a fact. -/
def ofFact (name : String) (bad : GFactPattern Sig → Bool)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ F tv k s, bad F = true →
      GSteps registry initialState (dt.take k) s → F.evalT registry.theory tv ∈ s → False) :
    ForbiddenPattern registry NR where
  name := name
  check ctx := ctx.expand.any fun c => match c with
    | .factInState F _ => bad F
    | _ => false
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    have hreal := Ctx.expand_holds hv.1 hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | factInState F j =>
        obtain ⟨s, hs, hm⟩ := hreal _ hc
        exact sound hn F tv (iv j) s hb hs hm
    | _ => simp at hb

/-- A realization of a context values its public-sorted metavariables as public constants. -/
theorem constMetas_sound {ctx : Ctx Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} (hreal : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ m ∈ constMetas ctx, (registry.theory.normTerm (tv m)).IsConst := by
  intro m hm
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hm
  split at he
  · cases he
    exact hreal _ hc
  · simp at he

/-- **A forbidden fact, read after the context's definitions**: a context that places in a
state, or records as a conclusion of a step, a fact `bad` accepts; the shape test is given the
substitution of the context's definitions and the test of its public-sorted metavariables
(`resolvedFactCheck`).  The author proves that no step of a trace meeting the criteria concludes
a fact `bad` accepts under a substitution `res` that keeps the value of every pattern and a test
`isPub` of metavariables valued as public constants; those of a realized context are such
(`resolveN_sound`, `constMetas_sound`).  A fact in a state was concluded by a step
(`fact_origin`), so the statement about steps covers both. -/
def ofFactResolved (name : String) (bad : ResolvedFactShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ tv res isPub,
      (∀ p : Sig.GTermPattern,
        registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv)) →
      (∀ m, isPub m = true → (registry.theory.normTerm (tv m)).IsConst) →
      ∀ F, bad res isPub F = true → ∀ st ∈ dt, F.evalT registry.theory tv ∈ st.conclusion →
        False) :
    ForbiddenPattern registry NR where
  name := name
  check := resolvedFactCheck registry.theory bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    have hreal := Ctx.expand_holds hv.1 hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    have hdefs := ctxDefs_sound registry hreal
    have hpub : ∀ m, (closeUnderDefs (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) (constMetas ctx.expand)).contains m =
          true →
        (registry.theory.normTerm (tv m)).IsConst := fun m hmem =>
      closeUnderDefs_sound registry.theory tv hdefs _
        (fun a => (registry.theory.normTerm a).IsConst) (fun _ _ hab ha => hab ▸ ha)
        (constMetas_sound hreal) m (List.contains_iff_mem.mp hmem)
    cases c with
    | factInState F j =>
        obtain ⟨s, hs, hm⟩ := hreal _ hc
        obtain ⟨k, hk, -, hck, -, -⟩ := fact_origin hs hm
        exact sound hn tv _ _ (fun p => resolveN_sound registry.theory tv hdefs _ p) hpub F hb
          _ (List.getElem_mem hk) hck
    | conclusionAt F j =>
        obtain ⟨h, hm⟩ := hreal _ hc
        exact sound hn tv _ _ (fun p => resolveN_sound registry.theory tv hdefs _ p) hpub F hb
          _ (List.getElem_mem h) hm
    | _ => simp at hb

/-- **A forbidden pair of steps**, for a criterion on ordered pairs of steps: a context that names
two steps at slots it orders (`ltIdx i j`), whose shapes `bad` accepts together.  The author
proves that no trace meeting the criteria has an earlier and a later step of such shapes. -/
def ofPair (name : String)
    (bad : GLawfulProtocolRule Sig × List (GFactPattern Sig) × List (GFactPattern Sig) →
      GLawfulProtocolRule Sig × List (GFactPattern Sig) × List (GFactPattern Sig) → Bool)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ (k₁ k₂ : Nat) (h₁ : k₁ < dt.length)
      (h₂ : k₂ < dt.length), k₁ < k₂ → ∀ tv r₁ Ps₁ Cs₁ r₂ Ps₂ Cs₂,
      bad (r₁, Ps₁, Cs₁) (r₂, Ps₂, Cs₂) = true → StepMatches registry dt[k₁] tv r₁ Ps₁ Cs₁ →
        StepMatches registry dt[k₂] tv r₂ Ps₂ Cs₂ → False) :
    ForbiddenPattern registry NR where
  name := name
  check ctx := ctx.expand.any fun c => match c with
    | .formula (.atom true (.tLt i j)) => ctx.expand.any fun c₁ => match c₁ with
        | .ruleAt r₁ i' => i' == i && ctx.expand.any fun c₂ => match c₂ with
            | .ruleAt r₂ j' => j' == j &&
                bad (r₁, premisesAt ctx.expand i, conclusionsAt ctx.expand i)
                  (r₂, premisesAt ctx.expand j, conclusionsAt ctx.expand j)
            | _ => false
        | _ => false
    | _ => false
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    have hreal := Ctx.expand_holds hv.1 hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    rcases c with phi | _ | _ | _ | _ | _ | _ <;> try simp at hb
    rcases phi with _ | _ | ⟨_ | _, _ | ⟨i, j⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;> try simp at hb
    obtain ⟨c₁, hc₁, hb₁⟩ := hb
    rcases c₁ with _ | _ | _ | _ | _ | ⟨r₁, i'⟩ | _ <;> try simp at hb₁
    obtain ⟨rfl, c₂, hc₂, hb₂⟩ := hb₁
    rcases c₂ with _ | _ | _ | _ | _ | ⟨r₂, j'⟩ | _ <;> try simp at hb₂
    obtain ⟨rfl, hbad⟩ := hb₂
    have hlt : iv i' < iv j' := hreal _ hc
    obtain ⟨h₁, hm₁⟩ := stepMatches_of_holds hreal hc₁
    obtain ⟨h₂, hm₂⟩ := stepMatches_of_holds hreal hc₂
    exact sound hn _ _ h₁ h₂ hlt tv r₁ _ _ r₂ _ _ hbad hm₁ hm₂

end ForbiddenPattern

end Tamalean.Core
