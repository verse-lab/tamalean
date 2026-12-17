module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory

@[expose] public section

open Tamalean.Spec

tamarin_theory Tamalean.Test.Spthy.GeneratedBinders
/- **A model with symbols named like the generated code's variables.**  The code the frontend
generates binds variables over a model's symbols.  It named them `f`, and `u` over multiset union,
so a model with a symbol `f` got Lean's warning "Local variable 'f' resembles constructor
'….Fun.f'", which fails a build with `--wfail`.  The variables are now hygienic
(`Frontend.hygienic`), and this model, with the symbols `f` and `u`, builds with no warning.
`GeneratedBindersMultiset.lean` has the same test over multiset union.

Lean warns only where the variable's position in the generated text falls inside this command's
range in this file.  The variables sit early in the generated text, so this block is the file's
first command, and this comment makes it long enough to cover them all.  Moved further down, or
with a short comment, the block would no longer test them. -/
functions: f/1, u/1
rule Send: [Fr(~k)] --[ Sent(~k) ]-> [Out(f(~k)), Out(u(~k))]
end

namespace Tamalean.Test.Spthy.GeneratedBinders

/-! The declarations whose proofs and computations bind such variables are there. -/

example : Tamalean.Metatheory.DestructorConstructions.Requirements registry :=
  registryDestructorConstructions
example : Tamalean.Metatheory.Refutation.Search.SearchFacts registry := registry_searchFacts
example : List (Tamalean.Engine.Exposure.ExposureEntry protocolSig) := registry_headTable

end Tamalean.Test.Spthy.GeneratedBinders
