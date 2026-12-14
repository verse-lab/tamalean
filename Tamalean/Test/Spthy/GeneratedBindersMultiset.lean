module

public import Tamalean.Core
public import Tamalean.Theories.Multiset
meta import Tamalean.Core
meta import Tamalean.Theories.Multiset

@[expose] public section

open Tamalean.Spec Tamalean.Spec.Syntax

tamarin_theory Tamalean.Test.Spthy.GeneratedBindersMultiset
/- **A model over multiset union with symbols named like the generated code's variables**, as in
`GeneratedBinders.lean`: the code generated for a model over multiset union binds variables over
its symbols in more places, and this model, with the symbols `f` and `u`, builds with no warning.
As there, Lean warns only where the variable's position in the generated text falls inside this
command's range in this file, so this block is the file's first command, and this comment makes
it long enough to cover them all. -/
builtins: multiset
functions: f/1, u/1
rule Send: [Fr(~k)] --[ Sent(~k) ]-> [Out(f(~k) + u(~k))]
end

namespace Tamalean.Test.Spthy.GeneratedBindersMultiset

/-! The declarations whose proofs bind such variables are there. -/

example : Tamalean.Core.FreshNames.Requirements registry := registryFreshNames
example : Tamalean.Core.Refutation.Search.SearchFacts registry := registry_searchFacts
example : registry.theory.FreshSafeOnConstructors := registry_freshSafeOnConstructors
example : Tamalean.Core.DestructorConstructions.Requirements registry :=
  registryDestructorConstructions
example : Tamalean.Core.TextbookRequirements registry := registryTextbook

end Tamalean.Test.Spthy.GeneratedBindersMultiset
