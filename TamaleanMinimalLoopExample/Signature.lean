import TamaleanCore.Signature

/-!
# LoopChannel: signature

A deliberately *looping* example protocol: two parties share a symmetric key and
then exchange **unboundedly many** symmetrically-encrypted messages.  Each
session state carries a **sequence number** (`s(s(… z))`) that the send/receive
rules increment, so backward-chasing from sequence number `N` walks the loop `N`
times down to the zeroth iteration (the session setup).  The search depth — and
hence the fuel needed — therefore equals the iteration count in the property.

This is the example where the search's *fuel* bound is meaningful: the rule
graph has a genuine cycle (unlike `TamaleanMinimalExample`), but the counter
makes each backward step decrease a measure, so the search reaches a base case
in exactly `N` steps.
-/

namespace TamaleanMinimalLoopExample.Signature

open TamaleanCore

inductive Fun
  | senc   -- senc(message, key)   constructor
  | pair   -- ⟨x, y⟩               constructor
  | succ   -- s(n)                 constructor: sequence-number successor
  | sdec   -- sdec(senc(m,k),k) → m  destructor
  | fst    -- fst(⟨x,y⟩) → x         destructor
  | snd    -- snd(⟨x,y⟩) → y         destructor
  deriving DecidableEq

inductive Fact
  | key      -- !Key(A, B, k)        persistent shared key
  | stSend   -- St_Send(A, B, k, n)  sender's state at sequence number n
  | stRecv   -- St_Recv(B, A, k, n)  receiver's state at sequence number n
  deriving DecidableEq

inductive Action
  | setup    -- Setup(A, B, k)
  | send     -- Send(A, B, m, n)   message m at sequence number n
  | recv     -- Recv(B, A, m, n)
  | kreveal  -- KReveal(k)
  deriving DecidableEq

def protocolSig : GProtocolSignature where
  FunSym := Fun
  funArity | .senc | .pair | .sdec => 2 | .succ | .fst | .snd => 1
  funName
    | .senc => "senc" | .pair => "pair" | .succ => "s"
    | .sdec => "sdec" | .fst => "fst" | .snd => "snd"
  funSymbols := [.senc, .pair, .succ, .sdec, .fst, .snd]
  isDestructor | .sdec | .fst | .snd => true | _ => false
  FactSym := Fact
  ActionSym := Action
  factArity | .key => 3 | .stSend | .stRecv => 4
  actionArity | .setup => 3 | .send | .recv => 4 | .kreveal => 1
  persistent | .key => true | _ => false
  factName | .key => "Key" | .stSend => "St_Send" | .stRecv => "St_Recv"
  actionName | .setup => "Setup" | .send => "Send" | .recv => "Recv" | .kreveal => "KReveal"

/-- Protocol terms. -/
abbrev Term : Type := protocolSig.GTerm

def sencT (m k : Term) : Term := .func .senc [m, k]
def pairT (x y : Term) : Term := .func .pair [x, y]
def succT (n : Term) : Term := .func .succ [n]

/-- The zeroth sequence number. -/
def zeroT : Term := .const "0"

end TamaleanMinimalLoopExample.Signature
