import TamaleanCore.Pattern
import TamaleanMinimalLoopExample.Signature

/-!
# LoopChannel: pattern helpers
-/

namespace TamaleanMinimalLoopExample.Pattern

open TamaleanCore TamaleanMinimalLoopExample.Signature

/-- Protocol term patterns. -/
abbrev TermPattern : Type := protocolSig.GTermPattern

def sencP (m k : TermPattern) : TermPattern := .func .senc [m, k]
def pairP (x y : TermPattern) : TermPattern := .func .pair [x, y]
def succP (n : TermPattern) : TermPattern := .func .succ [n]
def mv (n : Nat) : TermPattern := .metaVar ⟨n⟩
def constP (s : String) : TermPattern := .concrete (.const s)

/-- The zeroth sequence number, as a pattern. -/
def zeroP : TermPattern := .concrete (.const "0")

/-- The pattern for the `n`-th sequence number `s(s(… 0))`. -/
def seqP : Nat → TermPattern
  | 0 => zeroP
  | n + 1 => succP (seqP n)

end TamaleanMinimalLoopExample.Pattern
