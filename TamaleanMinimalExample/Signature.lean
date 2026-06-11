import TamaleanCore.Signature

/-!
# MinimalPSK: signature

The running example protocol, defined purely against the `TamaleanCore`
framework.  This file provides the protocol's vocabulary: function symbols
(`h`, `senc`, `pair`), state-fact symbols, and action-fact symbols, mirroring
the legacy `TamaleanMinimal` protocol.

Step instances (schemas) and the registry follow in later steps of the plan.
-/

namespace TamaleanMinimalExample.Signature

open TamaleanCore

-- ============================================================================
-- Symbols
-- ============================================================================

inductive Fun
  -- constructors
  | hash   -- h(x)
  | senc   -- senc(message, key)
  | pair   -- <x, y>
  -- destructors, interpreted by the rewrite rules in Registry.lean
  | fst    -- fst(<x,y>) → x
  | snd    -- snd(<x,y>) → y
  | sdec   -- sdec(senc(m,k),k) → m
  deriving DecidableEq

inductive Fact
  | psk      -- !Psk(A, B, k), persistent
  | setupI   -- Setup_I(I, sid, R, psk)
  | setupR   -- Setup_R(R, sid, I, psk)
  | stI1     -- St_I_1(I, sid, R, psk, n)
  | stR1     -- St_R_1(R, sid, I, psk, n)
  | stI2     -- St_I_2(I, sid, R, psk, n)
  | stR2     -- St_R_2(R, sid, I, psk, n)
  deriving DecidableEq

inductive Action
  | register   -- Register(A, B, k)
  | reveal     -- Reveal(k)
  | running    -- Running(role, role', <<A,B>,data>)
  | commit     -- Commit(role, role', <<A,B>,data>)
  | secret     -- Secret(A, B, s)
  | honest     -- Honest(X)
  | finish     -- Finish()
  deriving DecidableEq

-- ============================================================================
-- Signature
-- ============================================================================

def protocolSig : GProtocolSignature where
  FunSym := Fun
  funArity | .hash => 1 | .senc | .pair | .sdec => 2 | .fst | .snd => 1
  funName
    | .hash => "h" | .senc => "senc" | .pair => "pair"
    | .fst => "fst" | .snd => "snd" | .sdec => "sdec"
  funSymbols := [.hash, .senc, .pair, .fst, .snd, .sdec]
  -- funSymbols_complete is discharged by the default tactic
  isDestructor | .fst | .snd | .sdec => true | _ => false
  FactSym := Fact
  ActionSym := Action
  factArity
    | .psk => 3
    | .setupI | .setupR => 4
    | .stI1 | .stR1 | .stI2 | .stR2 => 5
  actionArity
    | .register | .running | .commit | .secret => 3
    | .reveal | .honest => 1
    | .finish => 0
  persistent | .psk => true | _ => false
  factName
    | .psk => "Psk"
    | .setupI => "Setup_I"
    | .setupR => "Setup_R"
    | .stI1 => "St_I_1"
    | .stR1 => "St_R_1"
    | .stI2 => "St_I_2"
    | .stR2 => "St_R_2"
  actionName
    | .register => "Register"
    | .reveal => "Reveal"
    | .running => "Running"
    | .commit => "Commit"
    | .secret => "Secret"
    | .honest => "Honest"
    | .finish => "Finish"

/-- Protocol terms. -/
abbrev Term : Type := protocolSig.GTerm

-- Term-building helpers
def hashT (t : Term) : Term := .func .hash [t]
def sencT (m k : Term) : Term := .func .senc [m, k]
def pairT (x y : Term) : Term := .func .pair [x, y]

-- ============================================================================
-- Smoke tests
-- ============================================================================

private def A : Term := .const "A"
private def B : Term := .const "B"
private def n : Term := .fresh 0
private def k : Term := .fresh 1

-- Terms: well-formedness respects declared arities
example : (sencT (pairT A n) k).wellFormed = true := rfl
example : (GTerm.func (TSig := protocolSig.toGTermSignature) .hash [A, B]).wellFormed = false := rfl

-- Facts: persistence from the signature, built-ins fixed
example : (GFact.ProtoFact (Sig := protocolSig) .psk [A, B, k]).isPersistent = true := rfl
example : (GFact.ProtoFact (Sig := protocolSig) .stI1 [A, n, B, k, n]).isPersistent = false := rfl
example : (GFact.KD (Sig := protocolSig) k).isPersistent = true := rfl
example : (GFact.Fr (Sig := protocolSig) n).isPersistent = false := rfl

-- Facts: well-formedness respects declared arities
example : (GFact.ProtoFact (Sig := protocolSig) .psk [A, B, k]).wellFormed = true := rfl
example : (GFact.ProtoFact (Sig := protocolSig) .psk [A, B]).wellFormed = false := rfl
example : (GFact.ProtoFact (Sig := protocolSig) .setupI [A, n, B, k]).wellFormed = true := rfl

-- Actions: well-formedness respects declared arities
example : (GAction.ProtoAction (Sig := protocolSig) .running [B, A, pairT (pairT A B) n]).wellFormed
    = true := rfl
example : (GAction.ProtoAction (Sig := protocolSig) .finish []).wellFormed = true := rfl
example : (GAction.ProtoAction (Sig := protocolSig) .finish [A]).wellFormed = false := rfl

-- Decidable equality
example : (GFact.ProtoFact (Sig := protocolSig) .psk [A, B, k]) = (GFact.ProtoFact Fact.psk [A, B, k]) := by
  decide
example : (GFact.ProtoFact (Sig := protocolSig) .psk [A, B, k]) ≠ (GFact.ProtoFact Fact.setupI [A, B, k]) := by
  decide
example : (GFact.In (Sig := protocolSig) n) ≠ .Out n := by decide

-- Printing uses the signature's names
example : (sencT (pairT A n) k).toString = "senc(pair($A, ~0), ~1)" := rfl
example : (GFact.ProtoFact (Sig := protocolSig) .psk [A, B, k]).toString = "Psk($A, $B, ~1)" := rfl
example : (GAction.ProtoAction (Sig := protocolSig) .finish []).toString = "Finish()" := rfl

end TamaleanMinimalExample.Signature
