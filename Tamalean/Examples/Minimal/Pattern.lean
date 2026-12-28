module

public import Tamalean.Engine.Syntax.Pattern
public import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Engine.Syntax.Pattern
meta import Tamalean.Examples.Minimal.MinimalPSK

/-!
# MinimalPSK: pattern helpers

Term patterns over the MinimalPSK signature, and the helpers the tests build them with, in
plans and contexts.  The smoke tests of the pattern layer are in
`Tamalean/Test/Semantics/Patterns.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Minimal.Pattern

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK

/-- Protocol term patterns. -/
abbrev TermPattern : Type := protocolSig.GTermPattern

-- Pattern-building helpers
def hashP (t : TermPattern) : TermPattern := .func Fun.h [t]
def sencP (m k : TermPattern) : TermPattern := .func Fun.senc [m, k]
def pairP (x y : TermPattern) : TermPattern := .func Fun.pair [x, y]
def mv (n : Nat) : TermPattern := .metaVar ⟨n⟩
def constP (s : String) : TermPattern := .const s

end Tamalean.Examples.Minimal.Pattern
