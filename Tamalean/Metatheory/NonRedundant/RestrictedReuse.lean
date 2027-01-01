module

public import Tamalean.Metatheory.NonRedundant.Restrictions
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Instance
public import Tamalean.Metatheory.Textbook.Registry

/-!
# Reusing a lemma proved under restrictions

Through its model's bridge, a lemma of a model with restrictions is its formula under them, over
the normalized traces of the model's registry: `(ψ.restricted Rs).Holds registry`.  It holds on the
traces its restrictions admit, and not on every trace, so it has no certificate
`ReusableLemma.Holds` and is not seeded as the lemmas of `LemmaReuse.lean` are.  It is reused in the
proof of a lemma whose restrictions `Rs'` contain `Rs`, as Tamarin reuses a `[reuse]` lemma over the
traces its restrictions admit: every trace the goal ranges over is admitted by `Rs'`, hence by
`Rs`, and so satisfies `ψ`.  The goal's traces are then exactly those that `Rs'` and `ψ` admit
together, so the goal is the same statement under the restrictions `Rs' ++ [ψ]`
(`TraceFormula.Holds.reuse_restricted`): the tactics add `ψ` to the goal's restrictions, and from
there it is a formula of the seed that the search saturates, like every restriction (the formula
method, `Restrictions.lean`).  The proof uses `ψ` itself, a universal the search instantiates where
an action matches its guard, and not the implication from `Rs` to `ψ`.

The containment `Rs ⊆ Rs'` is decided by the kernel, syntactically, element by element
(`TraceFormula.restrictionsIn`, by `TraceFormula`'s decidable equality): a `.spthy` theory states
every lemma under the one list `NAME.restrictions`, so its lemmas' restrictions are equal.

The same holds over the traces some criteria keep
(`TraceFormula.HoldsNonRedundant.reuse_restricted`,
`TraceFormula.HoldsNonRedundantUnder.reuse_restricted`).  For a statement a trace proves (an
exists-trace lemma, the negation of a lemma), more restrictions only ask more of the trace
(`TraceFormula.Sat.of_admitted_append`, `TraceFormula.not_holds_of_restricted_append`): the kernel
checks that the trace satisfies `ψ` too, so the helper's proof is not even needed there.

`ReusableLemma.ofHoldsRestricted` makes such a lemma an element of a `with` clause, next to the
lemmas that hold on every trace; the tactics read the proof out of the constructor and add its
formula to the goal's restrictions.  The value it builds holds the formula only: it has no
certificate `ReusableLemma.Holds`, so no tactic seeds it into a refutation as a lemma over every
trace.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The containment of restrictions -/

/-- **The restrictions `Rs` are among `Rs'`**, each by `TraceFormula`'s decidable equality.  The
kernel decides it. -/
def TraceFormula.restrictionsIn (Rs Rs' : List (TraceFormula Sig)) : Bool :=
  Rs.all fun r => Rs'.contains r

theorem TraceFormula.mem_of_restrictionsIn {Rs Rs' : List (TraceFormula Sig)}
    (h : restrictionsIn Rs Rs' = true) : ∀ r ∈ Rs, r ∈ Rs' := by
  simpa [restrictionsIn] using h

end Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Restricted
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {Rs Rs' : List (TraceFormula Sig)} {ψ φ : TraceFormula Sig}

/-- A trace on which the restrictions `Rs'` hold satisfies a lemma proved under restrictions among
them. -/
theorem TraceFormula.evalT_of_restricted (h : (ψ.restricted Rs).Holds registry)
    (hin : TraceFormula.restrictionsIn Rs Rs' = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hr : ∀ r ∈ Rs', r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    ψ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV :=
  (TraceFormula.evalT_restricted _ _ _ _ Rs ψ).mp (h dt htr hfu)
    fun r hr' => hr r (TraceFormula.mem_of_restrictionsIn hin r hr')

/-- The restrictions `Rs'` and `ψ` hold on a trace where `Rs'` and `ψ` do. -/
private theorem TraceFormula.forall_append {dt : GDetailedTrace Sig}
    (hr : ∀ r ∈ Rs', r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV)
    (hψ : ψ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    ∀ r ∈ Rs' ++ [ψ],
      r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV := by
  intro r hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hr r hm
  · rw [List.mem_singleton.mp hm]; exact hψ

/-- **Reuse under restrictions, over normalized traces**: a lemma `ψ` proved under restrictions
among the goal's `Rs'` is one more restriction of the goal. -/
theorem TraceFormula.Holds.reuse_restricted (h : (ψ.restricted Rs).Holds registry)
    (hin : TraceFormula.restrictionsIn Rs Rs' = true)
    (hg : (φ.restricted (Rs' ++ [ψ])).Holds registry) : (φ.restricted Rs').Holds registry :=
  fun dt htr hfu => (TraceFormula.evalT_restricted _ _ _ _ _ φ).mpr fun hr =>
    (TraceFormula.evalT_restricted _ _ _ _ _ φ).mp (hg dt htr hfu)
      (TraceFormula.forall_append hr (TraceFormula.evalT_of_restricted h hin htr hfu hr))

/-- **Reuse under restrictions, over the traces the criteria `R` keep.** -/
theorem TraceFormula.HoldsNonRedundant.reuse_restricted {R : RedundancyCriteria registry}
    (h : (ψ.restricted Rs).Holds registry) (hin : TraceFormula.restrictionsIn Rs Rs' = true)
    (hg : (φ.restricted (Rs' ++ [ψ])).HoldsNonRedundant registry R) :
    (φ.restricted Rs').HoldsNonRedundant registry R :=
  fun dt hv hn => (TraceFormula.evalT_restricted _ _ _ _ _ φ).mpr fun hr =>
    (TraceFormula.evalT_restricted _ _ _ _ _ φ).mp (hg dt hv hn)
      (TraceFormula.forall_append hr (TraceFormula.evalT_of_restricted h hin hv.1 hv.2 hr))

/-- **Reuse under restrictions, over the admitted traces the criteria `R` keep.** -/
theorem TraceFormula.HoldsNonRedundantUnder.reuse_restricted {R : RedundancyCriteria registry}
    (h : (ψ.restricted Rs).Holds registry) (hin : TraceFormula.restrictionsIn Rs Rs' = true)
    (hg : φ.HoldsNonRedundantUnder registry R (Rs' ++ [ψ])) :
    φ.HoldsNonRedundantUnder registry R Rs' :=
  fun dt hd hn => hg dt ⟨hd.1, TraceFormula.forall_append hd.2
    (TraceFormula.evalT_of_restricted h hin hd.1.1 hd.1.2 hd.2)⟩ hn

/-- **A trace that more restrictions admit is one that fewer admit.** -/
theorem TraceFormula.Sat.of_admitted_append (hg : (φ.admitted (Rs' ++ [ψ])).Sat registry) :
    (φ.admitted Rs').Sat registry := by
  obtain ⟨dt, htr, hfu, hφ⟩ := hg
  obtain ⟨hr, hφ⟩ := (TraceFormula.evalT_admitted _ _ _ _ _ φ).mp hφ
  exact ⟨dt, htr, hfu, (TraceFormula.evalT_admitted _ _ _ _ _ φ).mpr
    ⟨fun r h => hr r (List.mem_append_left _ h), hφ⟩⟩

/-- **The negation of a lemma, by a trace that more restrictions admit.** -/
theorem TraceFormula.not_holds_of_restricted_append
    (hg : ¬ (φ.restricted (Rs' ++ [ψ])).Holds registry) : ¬ (φ.restricted Rs').Holds registry :=
  fun h => hg fun dt htr hfu => (TraceFormula.evalT_restricted _ _ _ _ _ φ).mpr fun hr =>
    (TraceFormula.evalT_restricted _ _ _ _ _ φ).mp (h dt htr hfu)
      fun r hm => hr r (List.mem_append_left _ hm)

end Restricted
end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The lemma of a proof of a model's lemma under its restrictions**, as its model's bridge gives
it, as an element of a `with` clause.  The tactics read the proof `h` out of it and add `ψ` to the
restrictions of a goal under restrictions that contain `Rs`
(`TraceFormula.Holds.reuse_restricted`); it has no certificate over every trace. -/
def ReusableLemma.ofHoldsRestricted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {Rs : List (TraceFormula Sig)} {ψ : TraceFormula Sig}
    (_h : (ψ.restricted Rs).Holds registry)
    (hc : (ψ.toNNF true).closed = true := by decide) : ReusableLemma registry where
  formula := ψ.toNNF true
  closed := hc

end Tamalean.Engine
