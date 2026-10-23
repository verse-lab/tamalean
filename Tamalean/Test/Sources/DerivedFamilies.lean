import Tamalean.Core
import Tamalean.Examples.Minimal.MinimalPSK

/-!
# The derived families of a model, registered for the tests that read them

Until graph PR 5a the `tamarin_theory` frontend derived the fact-form sources of every model without
an equational builtin whose registry checks pass (`RegistrySources.derivedDefaultSourcesStructural`)
and registered them as the model's `DefaultSources`.  Since then no tactic reads `DefaultSources`:
every tactic reads the model's graph sources and source tables, and a `using` clause adds sources
in front of them.  The tests of the derivations, and those that compare a search with the families
against one without them, register the families themselves, with this command.  MinimalPSK's
are registered here, for the tests that import this module.
-/

namespace Tamalean.Test.Sources.DerivedFamilies

open Lean Elab Command

/-- `derived_families registry rules heads` — the sources derived from `registry`, whose protocol
rules are `rules`, with the anchored heads `heads`
(`RegistrySources.derivedDefaultSourcesStructural`), registered as its `DefaultSources`, with
their certificates (`CertifiedSources`, `ExactSources`, `StepRecordingSources`,
`DestructorFreeSources`, `PrimeFreeSources`, `WellFormedSources`), after the theorem
`<registry>_sourcesCheck` that the registry checks pass, which the kernel decides.  The model's
`axioms` are those of the current namespace, as the frontend names them. -/
elab "derived_families " reg:ident rules:term:max heads:term:max : command => do
  let chk := mkIdent (reg.getId.appendAfter "_sourcesCheck")
  let ax := mkIdent `axioms
  let ns := `Tamalean.Core.RegistrySources
  let c (n : Name) : Ident := mkIdent (ns ++ n)
  elabCommand (← `(theorem $chk : $(c `structuralCheck) $reg $ax $rules $heads = true := by
    decide +kernel))
  let build ← `($(c `derivedDefaultSourcesStructural) $reg $ax $rules $heads rfl $chk)
  elabCommand (← `(instance (priority := mid) : Tamalean.Core.DefaultSources $reg := ⟨$build⟩))
  elabCommand (← `(instance : Tamalean.Core.CertifiedSources $build :=
    ⟨$(c `derivedDefaultSourcesStructural_sound) $reg $ax $rules $heads rfl $chk⟩))
  for (cls, thm) in [(`ExactSources, `derivedDefaultSourcesStructural_exact),
      (`StepRecordingSources, `derivedDefaultSourcesStructural_recordsSteps),
      (`DestructorFreeSources, `derivedDefaultSourcesStructural_destructorFree),
      (`PrimeFreeSources, `derivedDefaultSourcesStructural_primeFree),
      (`WellFormedSources, `derivedDefaultSourcesStructural_wellFormed)] do
    elabCommand (← `(instance : $(mkIdent (`Tamalean.Core ++ cls)) $build :=
      $(c thm) $reg $ax $rules $heads rfl $chk))

end Tamalean.Test.Sources.DerivedFamilies

namespace Tamalean.Examples.Minimal.MinimalPSK

-- MinimalPSK's derived families, as the frontend registered them, with `registry_sourcesCheck`
derived_families registry
  [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
  ([Fun.senc] : List Fun)

end Tamalean.Examples.Minimal.MinimalPSK
