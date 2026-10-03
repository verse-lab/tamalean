import Tamalean.Engine.Syntax.Pattern
import Tamalean.Examples.Minimal.MinimalPSK

/-!
# MinimalPSK: pattern smoke tests

Exercises the framework's pattern layer against the MinimalPSK signature: the
`i1Send` message `senc(<$1, ?n>, ?psk)` as a term pattern, evaluation,
substitution, meta accounting, and fact/action patterns.
-/

namespace Tamalean.Examples.Minimal.Pattern

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK

/-- Protocol term patterns. -/
abbrev TermPattern : Type := protocolSig.GTermPattern

-- Pattern-building helpers
def hashP (t : TermPattern) : TermPattern := .func .h [t]
def sencP (m k : TermPattern) : TermPattern := .func .senc [m, k]
def pairP (x y : TermPattern) : TermPattern := .func .pair [x, y]
def mv (n : Nat) : TermPattern := .metaVar ⟨n⟩
def constP (s : String) : TermPattern := .concrete (.const s)

private def nT : Term := .fresh 42
private def pskT : Term := .fresh 7

/-- The `i1Send` output message with the nonce and key as metas:
`senc(<$1, ?0>, ?1)`. -/
def msg1 : TermPattern := sencP (pairP (.concrete (.const "1")) (mv 0)) (mv 1)

private def val : protocolSig.TermValuation := fun id =>
  if id = ⟨0⟩ then nT else pskT

-- Evaluation plugs metas in and preserves structure
example : msg1.eval val = sencT (pairT (.const "1") nT) pskT := rfl

-- Meta accounting
example : msg1.metas = [⟨0⟩, ⟨1⟩] := rfl
example : msg1.metaLt ⟨2⟩ := by decide
example : ¬ msg1.metaLt ⟨1⟩ := by decide

-- Substitution: fix the nonce, keep the key meta
example :
    msg1.subst (fun id => if id = ⟨0⟩ then .concrete nT else .metaVar id) =
      sencP (pairP (.concrete (.const "1")) (.concrete nT)) (mv 1) := by
  decide

-- Well-formedness respects function arities
example : msg1.wellFormed = true := rfl
example : (GTermPattern.func (TSig := protocolSig.toGTermSignature) .h [mv 0, mv 1]).wellFormed
    = false := rfl

-- Fact patterns: the i1Send In-premise and a state-fact premise
example : (GFactPattern.In (Sig := protocolSig) msg1).eval val =
    .In (sencT (pairT (.const "1") nT) pskT) := rfl
example : (GFactPattern.ProtoFact (Sig := protocolSig) .Setup_I
      [mv 2, mv 3, mv 4, mv 5]).wellFormed = true := rfl

-- Embedding a concrete fact as a pattern and evaluating round-trips
example : (GFactPattern.ofFact (GFact.ProtoFact (Sig := protocolSig) .Psk [nT, pskT, nT])).eval val
    = .ProtoFact .Psk [nT, pskT, nT] := by simp

-- Action patterns: Running($R, $I, <<?2,?3>,?0>)
def runningPat : GActionPattern protocolSig :=
  .ProtoAction .Running
    [.concrete (.const "R"), .concrete (.const "I"), pairP (pairP (mv 2) (mv 3)) (mv 0)]

example : runningPat.wellFormed = true := rfl
example : runningPat.metas = [⟨2⟩, ⟨3⟩, ⟨0⟩] := rfl
example :
    runningPat.eval (fun _ => nT) =
      .ProtoAction .Running [.const "R", .const "I", pairT (pairT nT nT) nT] := rfl

-- Printing
example : msg1.toString = "senc(pair($1, ?0), ?1)" := rfl
example : runningPat.toString = "Running($R, $I, pair(pair(?2, ?3), ?0))" := rfl

end Tamalean.Examples.Minimal.Pattern
