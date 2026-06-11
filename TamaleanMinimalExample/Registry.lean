import TamaleanCore.Registry
import TamaleanCore.Attacker
import TamaleanMinimalExample.Pattern

/-!
# MinimalPSK: protocol steps and registry

The complete protocol, as a protocol author writes it: one `GProtocolStep`
datum plus a `GLawfulProtocolStep` declaration per rule (validity checked by
`rfl`), the attacker's deduction rules for the declared function symbols
(`hash`, `senc`, `pair`), and the registry — the framework's default attacker
steps prepended to the protocol-specific steps.
-/

namespace TamaleanMinimalExample.Registry

open TamaleanCore TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern

private def constP (s : String) : Pattern := .concrete (.const s)

-- ============================================================================
-- Environment rules: PSK registration and compromise
-- ============================================================================

/-- `registerPsk`: register a pre-shared key between two agents.

Parameters: `?0 = A`, `?1 = B`, `?2 = psk`. -/
def registerPskSchema : GProtocolStep protocolSig where
  name := "registerPsk"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩]
  premises := [.Fr (mv 2)]
  actions := [.ProtoAction .register [mv 0, mv 1, mv 2]]
  conclusions := [.ProtoFact .psk [mv 0, mv 1, mv 2]]
  sideConditions := [.isFresh (mv 2), .isConst (mv 0), .isConst (mv 1)]

def registerPsk : GLawfulProtocolStep protocolSig where
  step := registerPskSchema

/-- `revealPsk`: the attacker compromises a pre-shared key.

Parameters: `?0 = A`, `?1 = B`, `?2 = psk`. -/
def revealPskSchema : GProtocolStep protocolSig where
  name := "revealPsk"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩]
  premises := [.ProtoFact .psk [mv 0, mv 1, mv 2]]
  actions := [.ProtoAction .reveal [mv 0], .ProtoAction .reveal [mv 1]]
  conclusions := [.Out (mv 2)]

def revealPsk : GLawfulProtocolStep protocolSig where
  step := revealPskSchema

-- ============================================================================
-- Setup rules
-- ============================================================================

/-- `initA`: initiator session setup.

Parameters: `?0 = I`, `?1 = sid`, `?2 = R`, `?3 = psk`. -/
def initASchema : GProtocolStep protocolSig where
  name := "initA"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩]
  premises := [.Fr (mv 1), .ProtoFact .psk [mv 0, mv 2, mv 3]]
  actions := []
  conclusions := [.ProtoFact .setupI [mv 0, mv 1, mv 2, mv 3]]
  sideConditions := [.isFresh (mv 1), .isConst (mv 0), .isConst (mv 2)]

def initA : GLawfulProtocolStep protocolSig where
  step := initASchema

/-- `initB`: responder session setup.

Parameters: `?0 = I`, `?1 = sid`, `?2 = R`, `?3 = psk`. -/
def initBSchema : GProtocolStep protocolSig where
  name := "initB"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩]
  premises := [.Fr (mv 1), .ProtoFact .psk [mv 0, mv 2, mv 3]]
  actions := []
  conclusions := [.ProtoFact .setupR [mv 2, mv 1, mv 0, mv 3]]
  sideConditions := [.isFresh (mv 1), .isConst (mv 0), .isConst (mv 2)]

def initB : GLawfulProtocolStep protocolSig where
  step := initBSchema

-- ============================================================================
-- Protocol message rules
-- ============================================================================

/-- `i1Send`: the initiator consumes its setup and a fresh nonce, emits
`Running`, stores its state, and sends `senc(<$1, n>, psk)`.

Parameters: `?0 = I`, `?1 = sid`, `?2 = R`, `?3 = psk`, `?4 = n`. -/
def i1SendSchema : GProtocolStep protocolSig where
  name := "i1Send"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises :=
    [.ProtoFact .setupI [mv 0, mv 1, mv 2, mv 3],
     .Fr (mv 4)]
  actions :=
    [.ProtoAction .running
      [constP "R", constP "I", pairP (pairP (mv 0) (mv 2)) (mv 4)]]
  conclusions :=
    [.ProtoFact .stI1 [mv 0, mv 1, mv 2, mv 3, mv 4],
     .Out (sencP (pairP (constP "1") (mv 4)) (mv 3))]
  sideConditions := [.isFresh (mv 4)]

/-- The lawful `i1Send` step: validity is discharged by the default `by rfl`. -/
def i1Send : GLawfulProtocolStep protocolSig where
  step := i1SendSchema

/-- `r1Receive`: the responder receives the first message.  The nonce `n` is
msg-sorted — the responder cannot inspect what it decrypts.

Parameters: `?0 = R`, `?1 = sid`, `?2 = I`, `?3 = psk`, `?4 = n`. -/
def r1ReceiveSchema : GProtocolStep protocolSig where
  name := "r1Receive"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises :=
    [.ProtoFact .setupR [mv 0, mv 1, mv 2, mv 3],
     .In (sencP (pairP (constP "1") (mv 4)) (mv 3))]
  actions := []
  conclusions := [.ProtoFact .stR1 [mv 0, mv 1, mv 2, mv 3, mv 4]]

def r1Receive : GLawfulProtocolStep protocolSig where
  step := r1ReceiveSchema

/-- `b2Send`: the responder commits and replies with `senc(<$2, h(n)>, psk)`.

Parameters: `?0 = R`, `?1 = sid`, `?2 = I`, `?3 = psk`, `?4 = n`. -/
def b2SendSchema : GProtocolStep protocolSig where
  name := "b2Send"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises := [.ProtoFact .stR1 [mv 0, mv 1, mv 2, mv 3, mv 4]]
  actions :=
    [.ProtoAction .secret [mv 0, mv 2, mv 4],
     .ProtoAction .running
       [constP "I", constP "R", pairP (pairP (mv 2) (mv 0)) (mv 4)],
     .ProtoAction .commit
       [constP "R", constP "I", pairP (pairP (mv 2) (mv 0)) (mv 4)],
     .ProtoAction .honest [mv 0],
     .ProtoAction .honest [mv 2]]
  conclusions :=
    [.ProtoFact .stR2 [mv 0, mv 1, mv 2, mv 3, mv 4],
     .Out (sencP (pairP (constP "2") (hashP (mv 4))) (mv 3))]

def b2Send : GLawfulProtocolStep protocolSig where
  step := b2SendSchema

/-- `a2Receive`: the initiator receives the confirmation and finishes.

Parameters: `?0 = I`, `?1 = sid`, `?2 = R`, `?3 = psk`, `?4 = n`. -/
def a2ReceiveSchema : GProtocolStep protocolSig where
  name := "a2Receive"
  params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
  premises :=
    [.ProtoFact .stI1 [mv 0, mv 1, mv 2, mv 3, mv 4],
     .In (sencP (pairP (constP "2") (hashP (mv 4))) (mv 3))]
  actions :=
    [.ProtoAction .finish [],
     .ProtoAction .secret [mv 0, mv 2, mv 4],
     .ProtoAction .commit
       [constP "I", constP "R", pairP (pairP (mv 0) (mv 2)) (mv 4)],
     .ProtoAction .honest [mv 0],
     .ProtoAction .honest [mv 2]]
  conclusions := [.ProtoFact .stI2 [mv 0, mv 1, mv 2, mv 3, mv 4]]
  sideConditions := [.isFresh (mv 4)]

def a2Receive : GLawfulProtocolStep protocolSig where
  step := a2ReceiveSchema

-- ============================================================================
-- Rewrite rules: interpretation of the destructor symbols
-- ============================================================================

-- The subterm-convergent axioms interpreting the destructor symbols, stored in
-- their canonical left-to-right orientation; the framework derives the
-- attacker's destruction steps (`kd_fst`, `kd_snd`, `kd_sdec`) from them.
-- Validity (head is a destructor, constructor-only sides, rhs a subterm of an
-- argument) is discharged by the default `rfl`.

/-- `fst(<x,y>) → x` -/
def fstAxiom : GLawfulRewriteRule protocolSig.toGTermSignature where
  rule := { head := .fst, args := [pairP (mv 0) (mv 1)], rhs := mv 0 }

/-- `snd(<x,y>) → y` -/
def sndAxiom : GLawfulRewriteRule protocolSig.toGTermSignature where
  rule := { head := .snd, args := [pairP (mv 0) (mv 1)], rhs := mv 1 }

/-- `sdec(senc(m,k),k) → m` -/
def sdecAxiom : GLawfulRewriteRule protocolSig.toGTermSignature where
  rule := { head := .sdec, args := [sencP (mv 0) (mv 1), mv 1], rhs := mv 0 }

/-- The protocol's equational theory. -/
def axioms : List (GLawfulRewriteRule protocolSig.toGTermSignature) :=
  [fstAxiom, sndAxiom, sdecAxiom]

-- ============================================================================
-- Registry
-- ============================================================================

/-- The protocol-specific steps. -/
def protocolSteps : List (GLawfulProtocolStep protocolSig) :=
  [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]

/-- The MinimalPSK protocol: the default attacker (including construction
steps for the declared constructors and destruction steps derived from the
axioms) prepended to the protocol-specific steps. -/
def registry : GProtocolStepRegistry protocolSig where
  steps := defaultAttackerSteps protocolSig axioms ++ protocolSteps

-- ============================================================================
-- Smoke tests
-- ============================================================================

example : registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv", "iequality",
     "ku_h", "ku_senc", "ku_pair", "kd_fst", "kd_snd", "kd_sdec",
     "registerPsk", "revealPsk", "initA", "initB", "i1Send", "r1Receive",
     "b2Send", "a2Receive"] := rfl

example : i1SendSchema.valid .protocol = true := rfl
example : i1SendSchema.wellScoped = true := rfl

-- Negative: a meta not listed in params is caught
private def badScopeSchema : GProtocolStep protocolSig :=
  { i1SendSchema with params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] }
example : badScopeSchema.wellScoped = false := rfl

-- Positive: Fr premises are the freshness resource and are allowed
example : i1SendSchema.premisesProtocolOnly = true := rfl

-- Negative: a protocol rule may not consume KD facts (intruder-internal)
private def badKDPremiseSchema : GProtocolStep protocolSig :=
  { i1SendSchema with premises := [.KD (mv 4)] }
example : badKDPremiseSchema.premisesProtocolOnly = false := rfl

-- Negative: a protocol rule may not produce Fr facts
private def badFrSchema : GProtocolStep protocolSig :=
  { i1SendSchema with conclusions := [.Fr (mv 4)] }
example : badFrSchema.conclusionsProtocolOnly = false := rfl

-- Negative: a protocol rule may not emit Fresh actions
private def badFreshSchema : GProtocolStep protocolSig :=
  { i1SendSchema with actions := [.Fresh (mv 4)] }
example : badFreshSchema.actionsProtocolOnly = false := rfl

-- Negative: arity violations are caught
private def badAritySchema : GProtocolStep protocolSig :=
  { i1SendSchema with premises := [.ProtoFact .setupI [mv 0, mv 1]] }
example : badAritySchema.wellFormed = false := rfl

-- Negative: protocol steps may not contain stuck terms (destructor symbols)
private def badStuckSchema : GProtocolStep protocolSig :=
  { i1SendSchema with conclusions := [.Out (.func .fst [mv 0])] }
example : badStuckSchema.constructorOnly = false := rfl

-- Negative: rewrite rules must be subterm convergent over a destructor head
example : (GRewriteRule.mk (TSig := protocolSig.toGTermSignature)
    .fst [pairP (mv 0) (mv 1)] (mv 2)).valid = false := rfl   -- rhs not a subterm
example : (GRewriteRule.mk (TSig := protocolSig.toGTermSignature)
    .pair [mv 0, mv 1] (mv 0)).valid = false := rfl           -- head not a destructor

-- Side conditions evaluate as expected
example : (GTermCondition.isFresh (mv 4)).eval (fun _ => .fresh 0) := by decide
example : ¬ (GTermCondition.isFresh (mv 4)).eval (fun _ => .const "A") := by decide

end TamaleanMinimalExample.Registry
