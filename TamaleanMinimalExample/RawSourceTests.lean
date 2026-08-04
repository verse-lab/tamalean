import TamaleanCore.RefutationChecker
import TamaleanMinimalExample.Registry

/-!
# Raw-source preprocessing acceptance tests

These executable tests keep the Tamarin-style raw phase separate from the
MinimalPSK secrecy-certificate search.  They exercise exhaustive alternatives,
conditional two-sided constraints, conjunctive premises, explicit partial
leaves, dependency-graph loop breakers, and default no-refinement dispatch.
-/

namespace TamaleanMinimalExample.RawSourceTests

open TamaleanCore TamaleanCore.Refutation.Checker
  TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry

private def query : GFactPattern protocolSig := .KU (mv 0)
private def seed : Ctx protocolSig := [.factInState query ⟨0⟩]
private def database : RawSources.Database protocolSig := RawSources.precompute registry

example : database.check registry = true := by
  decide

example : RawSources.check registry (RawSources.immediate registry query) = true := by
  decide

/-- The open `KU(?x)` query has the six conservative immediate attacker
origins: coerce, public constants, attacker freshness, and three constructors. -/
example : (RawSources.immediate registry query).cases.length = 6 := by
  decide

private def isConditionalSencCase (ctx : Ctx protocolSig) : Bool :=
  ctx.contains (.factInState (.KU (mv 1)) ⟨1⟩) &&
    ctx.contains (.factInState (.KU (mv 2)) ⟨1⟩) &&
    ctx.contains (.eqTerm (sencP (mv 1) (mv 2)) (mv 0)) &&
    ctx.contains (.ltIdx ⟨1⟩ ⟨0⟩)

/-- `KU(senc(?m,?k))` cannot be projected onto `KU(?x)`.  Its case is retained
with `senc(?m,?k) = ?x`, both KU premises, and producer ordering. -/
example :
    (producerBranches registry [] seed query).any isConditionalSencCase = true := by
  decide

/-- One saturation step retains every alternative; the binary constructor
case records both unresolved premises rather than selecting one path. -/
example : (rawSourcePreprocess registry 1 seed query).length = 6 := by
  decide

example : rawSourcePreprocessWith registry database 1 seed query =
    rawSourcePreprocess registry 1 seed query := by
  decide

example :
    (rawSourcePreprocess registry 1 seed query).any
      (fun branch => branch.partials.length = 2) = true := by
  decide

/-- Exhausting the bound is conservative and explicit. -/
example : rawSourcePreprocess registry 0 seed query =
    [{ context := seed
       partials := [⟨query, .openKnowledge⟩] }] := by
  decide

/-- The registry dependency graph identifies attacker deconstruction as cyclic. -/
example :
    (RawSources.loopBreakerClasses registry).contains
      (.deconstructionKnowledge : RawSources.FactClass protocolSig) = true := by
  decide

/-- With no `SourceRefinement`, `producer` invokes bounded raw saturation. -/
example : checkProducerReduction registry [] seed query =
    some (rawSourceContexts registry RawSources.defaultFuel seed query) := by
  decide

end TamaleanMinimalExample.RawSourceTests
