import TamaleanCore.Registry
import TamaleanCore.Attacker
import TamaleanMinimalLoopExample.Pattern

/-!
# LoopChannel: rules and registry

Setup establishes a shared symmetric key; `send` and `recv` then loop
arbitrarily often, each consuming and re-producing its session state:

```
genKey:    Fr(k)                              ──▶ !Key(A,B,k)            ; Setup(A,B,k)
revealKey: !Key(A,B,k)                        ──▶ Out(k)                 ; KReveal(k)
initSend:  !Key(A,B,k)                        ──▶ St_Send(A,B,k)
initRecv:  !Key(A,B,k)                        ──▶ St_Recv(B,A,k)
send:      St_Send(A,B,k), Fr(m)              ──▶ St_Send(A,B,k), Out(senc(m,k)) ; Send(A,B,m)
recv:      St_Recv(B,A,k), In(senc(m,k))      ──▶ St_Recv(B,A,k)         ; Recv(B,A,m)
```

The `send`/`recv` rules form **cycles** in the rule graph (`St_Send`/`St_Recv`
appear in both premise and conclusion), so the backward search can chase them
indefinitely and the search depth is bounded only by the tactic's fuel.
-/

namespace TamaleanMinimalLoopExample.Registry

open TamaleanCore TamaleanMinimalLoopExample.Signature TamaleanMinimalLoopExample.Pattern

-- ============================================================================
-- Key setup and compromise
-- ============================================================================

/-- `genKey`: establish a shared symmetric key.  `?0 = A`, `?1 = B`, `?2 = k`. -/
def genKeyRule : GProtocolRule protocolSig where
  name := "genKey"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩]
  premises := [.Fr (mv 2)]
  actions := [.ProtoAction .setup [mv 0, mv 1, mv 2]]
  conclusions := [.ProtoFact .key [mv 0, mv 1, mv 2]]
  sideConditions := [.isFresh (mv 2), .isConst (mv 0), .isConst (mv 1)]
def genKey : GLawfulProtocolRule protocolSig where rule := genKeyRule

/-- `revealKey`: the attacker compromises the shared key. -/
def revealKeyRule : GProtocolRule protocolSig where
  name := "revealKey"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩]
  premises := [.ProtoFact .key [mv 0, mv 1, mv 2]]
  actions := [.ProtoAction .kreveal [mv 2]]
  conclusions := [.Out (mv 2)]
def revealKey : GLawfulProtocolRule protocolSig where rule := revealKeyRule

-- ============================================================================
-- Session initialisation
-- ============================================================================

/-- `initSend`: start a sender session at sequence number `0`. -/
def initSendRule : GProtocolRule protocolSig where
  name := "initSend"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩]
  premises := [.ProtoFact .key [mv 0, mv 1, mv 2]]
  actions := []
  conclusions := [.ProtoFact .stSend [mv 0, mv 1, mv 2, zeroP]]
def initSend : GLawfulProtocolRule protocolSig where rule := initSendRule

/-- `initRecv`: start a receiver session (roles swapped) at sequence number `0`. -/
def initRecvRule : GProtocolRule protocolSig where
  name := "initRecv"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩]
  premises := [.ProtoFact .key [mv 0, mv 1, mv 2]]
  actions := []
  conclusions := [.ProtoFact .stRecv [mv 1, mv 0, mv 2, zeroP]]
def initRecv : GLawfulProtocolRule protocolSig where rule := initRecvRule

-- ============================================================================
-- The counted send/receive loop
-- ============================================================================

/-- `send` (LOOP): send a fresh symmetrically-encrypted message and advance the
sequence number `n ↦ s(n)`, so the rule may fire again at the next number.
`?0 = A`, `?1 = B`, `?2 = k`, `?3 = n` (seq), `?4 = m`. -/
def sendRule : GProtocolRule protocolSig where
  name := "send"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises := [.ProtoFact .stSend [mv 0, mv 1, mv 2, mv 3], .Fr (mv 4)]
  actions := [.ProtoAction .send [mv 0, mv 1, mv 4, mv 3]]
  conclusions :=
    [.ProtoFact .stSend [mv 0, mv 1, mv 2, succP (mv 3)],
     .Out (sencP (mv 4) (mv 2))]
  sideConditions := [.isFresh (mv 4)]
def send : GLawfulProtocolRule protocolSig where rule := sendRule

/-- `recv` (LOOP): receive a symmetrically-encrypted message and advance the
sequence number.  `?0 = B`, `?1 = A`, `?2 = k`, `?3 = n` (seq), `?4 = m`. -/
def recvRule : GProtocolRule protocolSig where
  name := "recv"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises := [.ProtoFact .stRecv [mv 0, mv 1, mv 2, mv 3], .In (sencP (mv 4) (mv 2))]
  actions := [.ProtoAction .recv [mv 0, mv 1, mv 4, mv 3]]
  conclusions := [.ProtoFact .stRecv [mv 0, mv 1, mv 2, succP (mv 3)]]
def recv : GLawfulProtocolRule protocolSig where rule := recvRule

-- ============================================================================
-- Equational theory
-- ============================================================================

def sdecAxiom : GLawfulRewriteRule protocolSig.toGTermSignature where
  rule := { head := .sdec, args := [sencP (mv 0) (mv 1), mv 1], rhs := mv 0 }
def fstAxiom : GLawfulRewriteRule protocolSig.toGTermSignature where
  rule := { head := .fst, args := [pairP (mv 0) (mv 1)], rhs := mv 0 }
def sndAxiom : GLawfulRewriteRule protocolSig.toGTermSignature where
  rule := { head := .snd, args := [pairP (mv 0) (mv 1)], rhs := mv 1 }

def axioms : List (GLawfulRewriteRule protocolSig.toGTermSignature) :=
  [sdecAxiom, fstAxiom, sndAxiom]

-- ============================================================================
-- Registry
-- ============================================================================

def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [genKey, revealKey, initSend, initRecv, send, recv]

/-- The LoopChannel protocol: default attacker prepended to the protocol rules. -/
def registry : GRuleRegistry protocolSig where
  rules := defaultAttackerRules protocolSig axioms ++ protocolRules

example : registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv", "iequality",
     "ku_senc", "ku_pair", "ku_s", "kd_sdec", "kd_fst", "kd_snd",
     "genKey", "revealKey", "initSend", "initRecv", "send", "recv"] := rfl

end TamaleanMinimalLoopExample.Registry
