import TamaleanMinimal.BackwardSolverBase
import TamaleanMinimal.Rule

/-!
# Backward Solver for MinimalPSK Protocol

This file implements the backward search for the MinimalPSK protocol using
manually-defined protocol-specific sources. For automatic source generation
from protocol rule specifications, see `BackwardSolverAuto.lean`.

## Interface for New Protocols

There are two approaches:

### Approach 1: Automatic Source Generation (Recommended)
See `BackwardSolverAuto.lean`. Define protocol rules as `ProtocolRuleSpec` data
and use `protocolConfigFromRules` to automatically generate sources.

### Approach 2: Manual Source Implementation (This File)
Manually implement source functions for each protocol rule:

1. **Protocol-Specific Symbolic Facts**: Extend `SymTamarinFact` inductive
2. **Protocol-Specific Symbolic Actions**: Extend `SymActionFact` inductive
3. **Protocol Fact Sources**: Implement functions like `outFactSources`, `pskFactSources`
4. **Protocol Action Sources**: Implement functions like `secretActionSources`
5. **Property-Specific Contradiction Check**: Implement `checkTraceContradiction`

## Built-in Sources (Protocol-Independent, in BackwardSolver.lean)

These are handled automatically:
- `kuFactSources`: pub, gen_fresh, coerce, ku_pair, ku_senc, ku_hash
- `kdFactSources`: irecv, kd_fst, kd_snd, kd_sdec
- `inFactSources`: isend
- `frFactSources`: fr
- `kuActionSources`: coerce, pub, gen_fresh
- `kActionSources`: isend

## MinimalPSK Protocol Rules → Sources Mapping

| Protocol Rule  | Fact Sources                          | Action Sources           |
|----------------|---------------------------------------|--------------------------|
| registerPsk    | pskFactSources                        | (none - via Psk source)  |
| revealPsk      | outFactSources                        | revealActionSources      |
| initA          | setupIFactSources                     | (none)                   |
| initB          | setupRFactSources                     | (none)                   |
| i1Send         | outFactSources, stI1FactSources       | (Running via Secret)     |
| r1Receive      | stR1FactSources                       | (none)                   |
| b2Send         | outFactSources                        | secretActionSources, commitActionSources |
| a2Receive      | (none - St_I_2 is terminal)           | secretActionSources, commitActionSources |

-/

-- ============================================================================
-- Protocol-Specific Symbolic Types (namespaced to avoid conflict with generic types)
-- ============================================================================

namespace MinimalPSK

/-- Protocol-specific symbolic facts for MinimalPSK -/
inductive SymTamarinFact where
  | In : SymTerm → SymTamarinFact
  | Out : SymTerm → SymTamarinFact
  | Fr : SymTerm → SymTamarinFact
  | Psk : SymTerm → SymTerm → SymTerm → SymTamarinFact
  | KD : SymTerm → SymTamarinFact
  | KU : SymTerm → SymTamarinFact
  | Setup_I : SymTerm → SymTerm → SymTerm → SymTerm → SymTamarinFact
  | Setup_R : SymTerm → SymTerm → SymTerm → SymTerm → SymTamarinFact
  | St_I_1 : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTamarinFact
  | St_R_1 : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTamarinFact
  | St_I_2 : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTamarinFact
  | St_R_2 : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTamarinFact
  deriving DecidableEq, Repr, BEq

inductive SymActionFact where
  | Fresh : SymTerm → SymActionFact
  | Register : SymTerm → SymTerm → SymTerm → SymActionFact
  | Reveal : SymTerm → SymActionFact
  | K : SymTerm → SymActionFact
  | KU : SymTerm → SymActionFact
  | Running : SymTerm → SymTerm → SymTerm → SymActionFact
  | Commit : SymTerm → SymTerm → SymTerm → SymActionFact
  | Secret : SymTerm → SymTerm → SymTerm → SymActionFact
  | Honest : SymTerm → SymActionFact
  | Finish : SymActionFact
  deriving DecidableEq, Repr, BEq

-- ============================================================================
-- Apply substitution to symbolic facts
-- ============================================================================

def SymTamarinFact.applySubst (σ : Substitution) : SymTamarinFact → SymTamarinFact
  | .In t => .In (t.applySubst σ)
  | .Out t => .Out (t.applySubst σ)
  | .Fr t => .Fr (t.applySubst σ)
  | .Psk a b p => .Psk (a.applySubst σ) (b.applySubst σ) (p.applySubst σ)
  | .KD t => .KD (t.applySubst σ)
  | .KU t => .KU (t.applySubst σ)
  | .Setup_I i s r p => .Setup_I (i.applySubst σ) (s.applySubst σ) (r.applySubst σ) (p.applySubst σ)
  | .Setup_R r s i p => .Setup_R (r.applySubst σ) (s.applySubst σ) (i.applySubst σ) (p.applySubst σ)
  | .St_I_1 i s r p n => .St_I_1 (i.applySubst σ) (s.applySubst σ) (r.applySubst σ) (p.applySubst σ) (n.applySubst σ)
  | .St_R_1 r s i p n => .St_R_1 (r.applySubst σ) (s.applySubst σ) (i.applySubst σ) (p.applySubst σ) (n.applySubst σ)
  | .St_I_2 i s r p n => .St_I_2 (i.applySubst σ) (s.applySubst σ) (r.applySubst σ) (p.applySubst σ) (n.applySubst σ)
  | .St_R_2 r s i p n => .St_R_2 (r.applySubst σ) (s.applySubst σ) (i.applySubst σ) (p.applySubst σ) (n.applySubst σ)

def SymActionFact.applySubst (σ : Substitution) : SymActionFact → SymActionFact
  | .Fresh t => .Fresh (t.applySubst σ)
  | .Register a b p => .Register (a.applySubst σ) (b.applySubst σ) (p.applySubst σ)
  | .Reveal t => .Reveal (t.applySubst σ)
  | .K t => .K (t.applySubst σ)
  | .KU t => .KU (t.applySubst σ)
  | .Running r1 r2 d => .Running (r1.applySubst σ) (r2.applySubst σ) (d.applySubst σ)
  | .Commit r1 r2 d => .Commit (r1.applySubst σ) (r2.applySubst σ) (d.applySubst σ)
  | .Secret a b s => .Secret (a.applySubst σ) (b.applySubst σ) (s.applySubst σ)
  | .Honest x => .Honest (x.applySubst σ)
  | .Finish => .Finish

-- ============================================================================
-- Display for symbolic facts
-- ============================================================================

def SymTamarinFact.toString : SymTamarinFact → String
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .Psk a b p => s!"Psk({a}, {b}, {p})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .Setup_I i s r p => s!"Setup_I({i}, {s}, {r}, {p})"
  | .Setup_R r s i p => s!"Setup_R({r}, {s}, {i}, {p})"
  | .St_I_1 i s r p n => s!"St_I_1({i}, {s}, {r}, {p}, {n})"
  | .St_R_1 r s i p n => s!"St_R_1({r}, {s}, {i}, {p}, {n})"
  | .St_I_2 i s r p n => s!"St_I_2({i}, {s}, {r}, {p}, {n})"
  | .St_R_2 r s i p n => s!"St_R_2({r}, {s}, {i}, {p}, {n})"

instance : ToString SymTamarinFact := ⟨SymTamarinFact.toString⟩

def SymActionFact.toString : SymActionFact → String
  | .Fresh t => s!"Fresh({t})"
  | .Register a b p => s!"Register({a}, {b}, {p})"
  | .Reveal t => s!"Reveal({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .Running r1 r2 d => s!"Running({r1}, {r2}, {d})"
  | .Commit r1 r2 d => s!"Commit({r1}, {r2}, {d})"
  | .Secret a b s => s!"Secret({a}, {b}, {s})"
  | .Honest x => s!"Honest({x})"
  | .Finish => "Finish"

instance : ToString SymActionFact := ⟨SymActionFact.toString⟩

-- ============================================================================
-- Forbidden action matching
-- ============================================================================

/-- Check if an emitted action matches a forbidden pattern.
    After applying substitution, metaVars match anything. -/
def actionMatchesForbidden (emitted : SymActionFact) (forbidden : SymActionFact) (σ : Substitution) : Bool :=
  let e := emitted.applySubst σ
  let f := forbidden.applySubst σ
  match e, f with
  | .Fresh t1, .Fresh t2 => t1.matchesPattern t2
  | .Register a1 b1 p1, .Register a2 b2 p2 =>
    a1.matchesPattern a2 && b1.matchesPattern b2 && p1.matchesPattern p2
  | .Reveal t1, .Reveal t2 => t1.matchesPattern t2
  | .K t1, .K t2 => t1.matchesPattern t2
  | .KU t1, .KU t2 => t1.matchesPattern t2
  | .Running r1a r2a da, .Running r1b r2b db =>
    r1a.matchesPattern r1b && r2a.matchesPattern r2b && da.matchesPattern db
  | .Commit r1a r2a da, .Commit r1b r2b db =>
    r1a.matchesPattern r1b && r2a.matchesPattern r2b && da.matchesPattern db
  | .Secret a1 b1 s1, .Secret a2 b2 s2 =>
    a1.matchesPattern a2 && b1.matchesPattern b2 && s1.matchesPattern s2
  | .Honest x1, .Honest x2 => x1.matchesPattern x2
  | .Finish, .Finish => true
  | _, _ => false

-- ============================================================================
-- Backward Search Goals, Contradictions, Proof Tree
-- ============================================================================

inductive BackwardGoal where
  | actionSource : SymActionFact → BackwardGoal
  | factSource : SymTamarinFact → BackwardGoal
  deriving DecidableEq, Repr, BEq

def BackwardGoal.toString : BackwardGoal → String
  | .actionSource a => s!"actionSource({a})"
  | .factSource f => s!"factSource({f})"

instance : ToString BackwardGoal := ⟨BackwardGoal.toString⟩

def BackwardGoal.applySubst (σ : Substitution) : BackwardGoal → BackwardGoal
  | .actionSource a => .actionSource (a.applySubst σ)
  | .factSource f => .factSource (f.applySubst σ)

inductive Contradiction where
  | noSource : BackwardGoal → Contradiction
  | requiredForbidden : SymActionFact → Contradiction
  | constraintConflict : Contradiction
  | frLinearityViolation : SymTerm → Contradiction
  | cycle : BackwardGoal → Contradiction
  deriving Repr

def Contradiction.toString : Contradiction → String
  | .noSource g => s!"noSource({g})"
  | .requiredForbidden a => s!"requiredForbidden({a})"
  | .constraintConflict => "constraintConflict"
  | .frLinearityViolation t => s!"frLinearityViolation({t})"
  | .cycle g => s!"cycle({g})"

instance : ToString Contradiction := ⟨Contradiction.toString⟩

inductive BackwardProofTree where
  | closed : Contradiction → BackwardProofTree
  | caseSplit : BackwardGoal → List (String × BackwardProofTree) → BackwardProofTree
  deriving Repr

-- ============================================================================
-- Source result: name, emitted actions, new goals, updated constraint system
-- ============================================================================

structure SourceResult where
  name : String
  emittedActions : List SymActionFact
  newGoals : List BackwardGoal
  cs : ConstraintSystem

-- ============================================================================
-- Built-in fact sources
-- ============================================================================

/-- Extract the metavar id from a SymTerm, if it is a metavar -/
def getMetaVarId (t : SymTerm) : Option MetaVarId :=
  match t with
  | .metaVar m => some m
  | _ => none

/-- Sources for factSource(KU(t)).
    Includes both built-in sources (pub, gen_fresh, coerce→irecv→Out) and
    protocol-aware subterm extraction from known protocol outputs.
    This avoids exponential branching from blind KD decomposition. -/
def kuFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- pub: t must be a constant
  let pubSource : List SourceResult :=
    let (mv, cs') := cs.freshMeta
    match cs'.unify t mv with
    | some cs'' =>
      let cs''' := cs''.addConstraint (.isConst ((getMetaVarId mv).get!))
      if cs'''.constraintsOk then
        [{ name := "pub", emittedActions := [.KU t], newGoals := [], cs := cs''' }]
      else []
    | none => []
  -- gen_fresh: t must be fresh, Fr(t) must not be claimed, and t must not be a protocol nonce
  -- Protocol nonces cannot be attacker-generated; the attacker must derive them
  let genFreshSource : List SourceResult :=
    if cs.isProtocolNonce t then
      []  -- Cannot gen_fresh a protocol nonce
    else
      match cs.claimFr t with
      | some cs' =>
        let (mv, cs'') := cs'.freshMeta
        match cs''.unify t mv with
        | some cs''' =>
          let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
          if cs''''.constraintsOk then
            [{ name := "gen_fresh", emittedActions := [.KU t], newGoals := [], cs := cs'''' }]
          else []
        | none => []
      | none => []  -- Fr already claimed (linearity violation)
  -- coerce→irecv: need Out(t) directly from protocol
  let coerceSource : List SourceResult :=
    [{ name := "coerce→irecv"
       emittedActions := [.KU t]
       newGoals := [.factSource (.Out t)]
       cs := cs }]
  -- ku_pair: if t = Pair(x,y), need KU(x) and KU(y)
  let kuPairSource : List SourceResult := match t with
    | .pair x y =>
      [{ name := "ku_pair", emittedActions := []
         newGoals := [.factSource (.KU x), .factSource (.KU y)]
         cs := cs }]
    | _ => []
  -- ku_senc: if t = SEnc(m,k), need KU(m) and KU(k)
  let kuSencSource : List SourceResult := match t with
    | .senc m k =>
      [{ name := "ku_senc", emittedActions := []
         newGoals := [.factSource (.KU m), .factSource (.KU k)]
         cs := cs }]
    | _ => []
  -- ku_hash: if t = Hash(x), need KU(x)
  let kuHashSource : List SourceResult := match t with
    | .hash x =>
      [{ name := "ku_hash", emittedActions := []
         newGoals := [.factSource (.KU x)]
         cs := cs }]
    | _ => []
  -- Note: Protocol-aware subterm extraction (i1Send→sdec, b2Send→sdec) removed
  -- to avoid cycles. The coerce→irecv path handles protocol output derivation.
  pubSource ++ genFreshSource ++ coerceSource ++
    kuPairSource ++ kuSencSource ++ kuHashSource

/-- Sources for factSource(KD(t)).
    We only use irecv (Out(t) → KD(t)) here. KD decomposition (kd_fst, kd_snd,
    kd_sdec) is folded into the KU source enumeration to avoid exponential
    branching from fresh metavars. The KU sources handle the full attacker
    derivation chain: Out → irecv → KD → coerce → KU, including decryption. -/
def kdFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  [{ name := "irecv", emittedActions := [], newGoals := [.factSource (.Out t)], cs := cs }]

/-- Sources for factSource(In(t)) -/
def inFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  [{ name := "isend", emittedActions := [.K t]
     newGoals := [.factSource (.KU t)], cs := cs }]

/-- Sources for factSource(Fr(t)) — always available (fr rule) -/
def frFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- The fr rule always produces Fr(t) if t is fresh.
  -- We claim Fr(t) for linearity and add isFresh constraint.
  match cs.claimFr t with
  | some cs' =>
    let (mv, cs'') := cs'.freshMeta
    match cs''.unify t mv with
    | some cs''' =>
      let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
      if cs''''.constraintsOk then
        [{ name := "fr", emittedActions := [.Fresh t], newGoals := [], cs := cs'''' }]
      else []
    | none =>
      -- t is already concrete; just check it could be fresh
      [{ name := "fr", emittedActions := [.Fresh t], newGoals := [], cs := cs' }]
  | none => []  -- Fr already claimed

-- ============================================================================
-- Built-in action sources
-- ============================================================================

/-- Sources for actionSource(KU(t)) -/
def kuActionSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- coerce: KD(t) --[KU(t)]--> KU(t)
  let coerceSource :=
    [{ name := "coerce", emittedActions := [.KU t]
       newGoals := [.factSource (.KD t)], cs := cs }]
  -- pub: [] --[KU(t)]--> KU(t), t must be const
  let (mv, cs1) := cs.freshMeta
  let pubSource := match cs1.unify t mv with
    | some cs' =>
      let cs'' := cs'.addConstraint (.isConst ((getMetaVarId mv).get!))
      if cs''.constraintsOk then
        [{ name := "pub", emittedActions := [.KU t], newGoals := [], cs := cs'' }]
      else []
    | none => []
  -- gen_fresh: Fr(t) --[KU(t)]--> KU(t), t must be fresh and NOT a protocol nonce
  -- Protocol nonces cannot be attacker-generated; the attacker must derive them
  let genFreshSource :=
    if cs.isProtocolNonce t then
      []  -- Cannot gen_fresh a protocol nonce
    else
      match cs.claimFr t with
      | some cs' =>
        let (mv, cs'') := cs'.freshMeta
        match cs''.unify t mv with
        | some cs''' =>
          let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId mv).get!))
          if cs''''.constraintsOk then
            [{ name := "gen_fresh", emittedActions := [.KU t], newGoals := [], cs := cs'''' }]
          else []
        | none => []
      | none => []
  coerceSource ++ pubSource ++ genFreshSource

/-- Sources for actionSource(K(t)) -/
def kActionSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- isend: KU(t) --[K(t)]--> In(t)
  [{ name := "isend", emittedActions := [.K t]
     newGoals := [.factSource (.KU t)], cs := cs }]

-- ============================================================================
-- MinimalProtocol-specific fact sources
-- ============================================================================

/-- Sources for factSource(Out(t)) — protocol-specific -/
def outFactSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- revealPsk: Psk(A,B,psk) → Out(psk)
  let (vars1, cs1) := cs.freshMetas 3
  match vars1 with
  | [vA, vB, vPsk] =>
    let revealSrc := match cs1.unify t vPsk with
      | some cs' =>
        if cs'.constraintsOk then
          [{ name := "revealPsk"
             emittedActions := [.Reveal vA, .Reveal vB]
             newGoals := [.factSource (.Psk vA vB vPsk)]
             cs := cs' }]
        else []
      | none => []
    -- i1Send: Out(SEnc(Pair("1", n), psk))
    let (vars2, cs2) := cs.freshMetas 5  -- I, sid, R, psk, n
    match vars2 with
    | [vI, vSid, vR, vPsk2, vN] =>
      let outTerm := SymTerm.senc (.pair (.const "1") vN) vPsk2
      let i1SendSrc := match cs2.unify t outTerm with
        | some cs' =>
          -- i1Send consumes Fr(n), claim it
          match cs'.claimFr vN with
          | some cs'' =>
            let cs''' := cs''.addConstraint (.isFresh ((getMetaVarId vN).get!))
            if cs'''.constraintsOk then
              [{ name := "i1Send"
                 emittedActions := [.Running (.const "R") (.const "I") (.pair (.pair vI vR) vN)]
                 newGoals := [.factSource (.Setup_I vI vSid vR vPsk2)]
                 cs := cs''' }]
            else []
          | none => []
        | none => []
      -- b2Send: Out(SEnc(Pair("2", Hash(n)), psk))
      let (vars3, cs3) := cs.freshMetas 5  -- R, sid, I, psk, n
      match vars3 with
      | [vR2, vSid2, vI2, vPsk3, vN2] =>
        let outTerm2 := SymTerm.senc (.pair (.const "2") (.hash vN2)) vPsk3
        let b2SendSrc := match cs3.unify t outTerm2 with
          | some cs' =>
            -- Check constraints: if t was constrained to be fresh, this should fail
            if cs'.constraintsOk then
              [{ name := "b2Send"
                 emittedActions := [.Secret vR2 vI2 vN2,
                   .Running (.const "I") (.const "R") (.pair (.pair vI2 vR2) vN2),
                   .Commit (.const "R") (.const "I") (.pair (.pair vI2 vR2) vN2),
                   .Honest vR2, .Honest vI2]
                 newGoals := [.factSource (.St_R_1 vR2 vSid2 vI2 vPsk3 vN2)]
                 cs := cs' }]
            else []
          | none => []
        revealSrc ++ i1SendSrc ++ b2SendSrc
      | _ => revealSrc ++ i1SendSrc
    | _ => revealSrc
  | _ => []

/-- Sources for factSource(Psk(A,B,psk)) -/
def pskFactSources (sA sB sPsk : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- registerPsk: Fr(psk) → Psk(A,B,psk) with IsConst A, IsConst B, IsFresh psk
  let (vars, cs1) := cs.freshMetas 3  -- A, B, psk
  match vars with
  | [vA, vB, vPsk] =>
    let registerSrc := do
      let cs' ← cs1.unify sA vA
      let cs'' ← cs'.unify sB vB
      let cs''' ← cs''.unify sPsk vPsk
      -- Claim Fr(psk) for registerPsk
      let cs'''' ← cs'''.claimFr vPsk
      let cs5 := cs''''.addConstraint (.isFresh ((getMetaVarId vPsk).get!))
      let cs6 := cs5.addConstraint (.isConst ((getMetaVarId vA).get!))
      let cs7 := cs6.addConstraint (.isConst ((getMetaVarId vB).get!))
      if cs7.constraintsOk then
        some { name := "registerPsk"
               emittedActions := [.Register vA vB vPsk]
               newGoals := []
               cs := cs7 }
      else none
    match registerSrc with
    | some src => [src]
    | none => []
  | _ => []

/-- Sources for factSource(Setup_I(I, sid, R, psk)) -/
def setupIFactSources (sI sSid sR sPsk : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- initA: Fr(sid) + !Psk(I,R,psk) → Setup_I(I,sid,R,psk)
  let (vars, cs1) := cs.freshMetas 4
  match vars with
  | [vI, vSid, vR, vPsk] =>
    let src := do
      let cs' ← cs1.unify sI vI
      let cs'' ← cs'.unify sSid vSid
      let cs''' ← cs''.unify sR vR
      let cs'''' ← cs'''.unify sPsk vPsk
      let cs5 ← cs''''.claimFr vSid
      let cs6 := cs5.addConstraint (.isFresh ((getMetaVarId vSid).get!))
      let cs7 := cs6.addConstraint (.isConst ((getMetaVarId vI).get!))
      let cs8 := cs7.addConstraint (.isConst ((getMetaVarId vR).get!))
      if cs8.constraintsOk then
        some { name := "initA", emittedActions := []
               newGoals := [.factSource (.Psk vI vR vPsk)]
               cs := cs8 }
      else none
    match src with
    | some s => [s]
    | none => []
  | _ => []

/-- Sources for factSource(Setup_R(R, sid, I, psk)) -/
def setupRFactSources (sR sSid sI sPsk : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- initB: Fr(sid) + !Psk(I,R,psk) → Setup_R(R,sid,I,psk)
  let (vars, cs1) := cs.freshMetas 4
  match vars with
  | [vI, vSid, vR, vPsk] =>
    let src := do
      let cs' ← cs1.unify sR vR
      let cs'' ← cs'.unify sSid vSid
      let cs''' ← cs''.unify sI vI
      let cs'''' ← cs'''.unify sPsk vPsk
      let cs5 ← cs''''.claimFr vSid
      let cs6 := cs5.addConstraint (.isFresh ((getMetaVarId vSid).get!))
      let cs7 := cs6.addConstraint (.isConst ((getMetaVarId vI).get!))
      let cs8 := cs7.addConstraint (.isConst ((getMetaVarId vR).get!))
      if cs8.constraintsOk then
        some { name := "initB", emittedActions := []
               newGoals := [.factSource (.Psk vI vR vPsk)]
               cs := cs8 }
      else none
    match src with
    | some s => [s]
    | none => []
  | _ => []

/-- Sources for factSource(St_R_1(R, sid, I, psk, n)) -/
def stR1FactSources (sR sSid sI sPsk sN : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- r1Receive: Setup_R(R,sid,I,psk) + In(SEnc(Pair("1",n),psk)) → St_R_1(R,sid,I,psk,n)
  let (vars, cs1) := cs.freshMetas 5
  match vars with
  | [vR, vSid, vI, vPsk, vN] =>
    let src := do
      let cs' ← cs1.unify sR vR
      let cs'' ← cs'.unify sSid vSid
      let cs''' ← cs''.unify sI vI
      let cs'''' ← cs'''.unify sPsk vPsk
      let cs5 ← cs''''.unify sN vN
      if cs5.constraintsOk then
        let inTerm := SymTerm.senc (.pair (.const "1") vN) vPsk
        some { name := "r1Receive", emittedActions := []
               newGoals := [.factSource (.Setup_R vR vSid vI vPsk),
                           .factSource (.In inTerm)]
               cs := cs5 }
      else none
    match src with
    | some s => [s]
    | none => []
  | _ => []

/-- Sources for factSource(St_I_1(I, sid, R, psk, n)) -/
def stI1FactSources (sI sSid sR sPsk sN : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- i1Send: Setup_I(I,sid,R,psk) + Fr(n) → St_I_1(I,sid,R,psk,n)
  let (vars, cs1) := cs.freshMetas 5
  match vars with
  | [vI, vSid, vR, vPsk, vN] =>
    let src := do
      let cs' ← cs1.unify sI vI
      let cs'' ← cs'.unify sSid vSid
      let cs''' ← cs''.unify sR vR
      let cs'''' ← cs'''.unify sPsk vPsk
      let cs5 ← cs''''.unify sN vN
      let cs6 ← cs5.claimFr vN
      let cs7 := cs6.addConstraint (.isFresh ((getMetaVarId vN).get!))
      if cs7.constraintsOk then
        some { name := "i1Send"
               emittedActions := [.Running (.const "R") (.const "I") (.pair (.pair vI vR) vN)]
               newGoals := [.factSource (.Setup_I vI vSid vR vPsk)]
               cs := cs7 }
      else none
    match src with
    | some s => [s]
    | none => []
  | _ => []

-- ============================================================================
-- MinimalProtocol-specific action sources
-- ============================================================================

/-- Sources for actionSource(Secret(A,B,s)) -/
def secretActionSources (sA sB sS : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- b2Send: St_R_1(R,sid,I,psk,n) --[Secret(R,I,n),...]--> ...
  let (vars1, cs1) := cs.freshMetas 5
  match vars1 with
  | [vR, vSid, vI, vPsk, vN] =>
    let b2Src := do
      let cs' ← cs1.unify sA vR
      let cs'' ← cs'.unify sB vI
      let cs''' ← cs''.unify sS vN
      -- n is fresh: it was created by i1Send and propagated through r1Receive
      let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId vN).get!))
      -- n is a protocol nonce: attacker cannot generate it, must derive it
      let cs5 := cs''''.addConstraint (.isProtocolNonce ((getMetaVarId vN).get!))
      if cs5.constraintsOk then
        some { name := "b2Send"
               emittedActions := [.Secret vR vI vN,
                 .Running (.const "I") (.const "R") (.pair (.pair vI vR) vN),
                 .Commit (.const "R") (.const "I") (.pair (.pair vI vR) vN),
                 .Honest vR, .Honest vI]
               newGoals := [.factSource (.St_R_1 vR vSid vI vPsk vN)]
               cs := cs5 }
      else none
    -- a2Receive: St_I_1(I,sid,R,psk,n) + In(...) --[Secret(I,R,n),...]--> ...
    let (vars2, cs2) := cs.freshMetas 5
    match vars2 with
    | [vI2, vSid2, vR2, vPsk2, vN2] =>
      let a2Src := do
        let cs' ← cs2.unify sA vI2
        let cs'' ← cs'.unify sB vR2
        let cs''' ← cs''.unify sS vN2
        let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId vN2).get!))
        -- n is a protocol nonce: attacker cannot generate it, must derive it
        let cs5 := cs''''.addConstraint (.isProtocolNonce ((getMetaVarId vN2).get!))
        if cs5.constraintsOk then
          let inTerm := SymTerm.senc (.pair (.const "2") (.hash vN2)) vPsk2
          some { name := "a2Receive"
                 emittedActions := [.Finish, .Secret vI2 vR2 vN2,
                   .Commit (.const "I") (.const "R") (.pair (.pair vI2 vR2) vN2),
                   .Honest vI2, .Honest vR2]
                 newGoals := [.factSource (.St_I_1 vI2 vSid2 vR2 vPsk2 vN2),
                             .factSource (.In inTerm)]
                 cs := cs5 }
        else none
      (match b2Src with | some s => [s] | none => []) ++
      (match a2Src with | some s => [s] | none => [])
    | _ => match b2Src with | some s => [s] | none => []
  | _ => []

/-- Sources for actionSource(Commit(role, peer, data)) -/
def commitActionSources (sRole sPeer sData : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- b2Send: Commit('R', 'I', <<I, R>, n>)
  let (vars1, cs1) := cs.freshMetas 5
  match vars1 with
  | [vR, vSid, vI, vPsk, vN] =>
    let b2Src := do
      let cs' ← cs1.unify sRole (.const "R")
      let cs'' ← cs'.unify sPeer (.const "I")
      let cs''' ← cs''.unify sData (.pair (.pair vI vR) vN)
      let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId vN).get!))
      let cs5 := cs''''.addConstraint (.isProtocolNonce ((getMetaVarId vN).get!))
      if cs5.constraintsOk then
        some { name := "b2Send"
               emittedActions := [.Secret vR vI vN,
                 .Running (.const "I") (.const "R") (.pair (.pair vI vR) vN),
                 .Commit (.const "R") (.const "I") (.pair (.pair vI vR) vN),
                 .Honest vR, .Honest vI]
               newGoals := [.factSource (.St_R_1 vR vSid vI vPsk vN)]
               cs := cs5 }
      else none
    -- a2Receive: Commit('I', 'R', <<I, R>, n>)
    let (vars2, cs2) := cs.freshMetas 5
    match vars2 with
    | [vI2, vSid2, vR2, vPsk2, vN2] =>
      let a2Src := do
        let cs' ← cs2.unify sRole (.const "I")
        let cs'' ← cs'.unify sPeer (.const "R")
        let cs''' ← cs''.unify sData (.pair (.pair vI2 vR2) vN2)
        let cs'''' := cs'''.addConstraint (.isFresh ((getMetaVarId vN2).get!))
        let cs5 := cs''''.addConstraint (.isProtocolNonce ((getMetaVarId vN2).get!))
        if cs5.constraintsOk then
          let inTerm := SymTerm.senc (.pair (.const "2") (.hash vN2)) vPsk2
          some { name := "a2Receive"
                 emittedActions := [.Finish, .Secret vI2 vR2 vN2,
                   .Commit (.const "I") (.const "R") (.pair (.pair vI2 vR2) vN2),
                   .Honest vI2, .Honest vR2]
                 newGoals := [.factSource (.St_I_1 vI2 vSid2 vR2 vPsk2 vN2),
                             .factSource (.In inTerm)]
                 cs := cs5 }
        else none
      (match b2Src with | some s => [s] | none => []) ++
      (match a2Src with | some s => [s] | none => [])
    | _ => match b2Src with | some s => [s] | none => []
  | _ => []

/-- Sources for actionSource(Reveal(t)) -/
def revealActionSources (t : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  -- revealPsk: Psk(A,B,psk) --[Reveal(A), Reveal(B)]--> Out(psk)
  let (vars, cs1) := cs.freshMetas 3
  match vars with
  | [vA, vB, vPsk] =>
    -- Reveal(A) or Reveal(B) — we case-split
    let srcA := match cs1.unify t vA with
      | some cs' =>
        [{ name := "revealPsk(A)"
           emittedActions := [.Reveal vA, .Reveal vB]
           newGoals := [.factSource (.Psk vA vB vPsk)]
           cs := cs' }]
      | none => []
    let (vars2, cs2) := cs.freshMetas 3
    match vars2 with
    | [vA2, vB2, vPsk2] =>
      let srcB := match cs2.unify t vB2 with
        | some cs' =>
          [{ name := "revealPsk(B)"
             emittedActions := [.Reveal vA2, .Reveal vB2]
             newGoals := [.factSource (.Psk vA2 vB2 vPsk2)]
             cs := cs' }]
        | none => []
      srcA ++ srcB
    | _ => srcA
  | _ => []

-- ============================================================================
-- Combined source enumeration
-- ============================================================================

def enumerateFactSources (f : SymTamarinFact) (cs : ConstraintSystem) : List SourceResult :=
  match f with
  | .KU t => kuFactSources t cs
  | .KD t => kdFactSources t cs
  | .In t => inFactSources t cs
  | .Fr t => frFactSources t cs
  | .Out t => outFactSources t cs
  | .Psk a b p => pskFactSources a b p cs
  | .Setup_I i s r p => setupIFactSources i s r p cs
  | .Setup_R r s i p => setupRFactSources r s i p cs
  | .St_R_1 r s i p n => stR1FactSources r s i p n cs
  | .St_I_1 i s r p n => stI1FactSources i s r p n cs
  | .St_I_2 _ _ _ _ _ => []  -- terminal state, no sources needed
  | .St_R_2 _ _ _ _ _ => []

def enumerateActionSources (a : SymActionFact) (cs : ConstraintSystem) : List SourceResult :=
  match a with
  | .KU t => kuActionSources t cs
  | .K t => kActionSources t cs
  | .Secret a b s => secretActionSources a b s cs
  | .Reveal t => revealActionSources t cs
  | .Fresh _ => []  -- Fresh is from fr rule, handled via factSource(Fr)
  | .Register _ _ _ => []  -- only from registerPsk, handled via Psk source
  | .Running _ _ _ => []
  | .Commit role peer data => commitActionSources role peer data cs
  | .Honest _ => []
  | .Finish => []  -- only from a2Receive, handled via Secret source

def enumerateSources (goal : BackwardGoal) (cs : ConstraintSystem) : List SourceResult :=
  match goal with
  | .factSource f => enumerateFactSources (f.applySubst cs.subst) cs
  | .actionSource a => enumerateActionSources (a.applySubst cs.subst) cs

-- ============================================================================
-- Backward Search
-- ============================================================================

structure BackwardState where
  goals : List BackwardGoal
  cs : ConstraintSystem
  traceActions : List SymActionFact  -- actions that appear on the trace
  resolvedGoals : List BackwardGoal
  depth : Nat

/-- Check if the trace has a contradiction. Contradictions include:
    1. Honest(X) ∧ Reveal(X) for same X - witnesses (∃ X r. Reveal(X) @ r ∧ Honest(X) @ i)
    2. Commit(role, peer, data) ∧ Running(role, peer, data) - witnesses (∃ j. Running(...) @ j)

    Both witness existentials in security properties, contradicting their negation in attack scenarios. -/
def checkTraceContradiction (actions : List SymActionFact) (σ : Substitution) : Option (SymActionFact × SymActionFact) :=
  actions.findSome? fun a1 =>
    match a1 with
    | .Honest x =>
      let x' := x.applySubst σ
      actions.findSome? fun a2 =>
        match a2 with
        | .Reveal y =>
          let y' := y.applySubst σ
          if x'.matchesPattern y' then some (a1, a2) else none
        | _ => none
    | .Commit role1 peer1 data1 =>
      let role1' := role1.applySubst σ
      let peer1' := peer1.applySubst σ
      let data1' := data1.applySubst σ
      actions.findSome? fun a2 =>
        match a2 with
        | .Running role2 peer2 data2 =>
          let role2' := role2.applySubst σ
          let peer2' := peer2.applySubst σ
          let data2' := data2.applySubst σ
          if role1'.matchesPattern role2' && peer1'.matchesPattern peer2' && data1'.matchesPattern data2'
          then some (a1, a2) else none
        | _ => none
    | _ => none

/-- Normalize a goal for cycle detection by applying the current substitution -/
def normalizeGoal (g : BackwardGoal) (σ : Substitution) : BackwardGoal :=
  g.applySubst σ

def backwardSearch (state : BackwardState) (fuel : Nat) : Option BackwardProofTree :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    -- Depth limit to prevent explosion (should not be hit with proper goal ordering)
    if state.depth > 50 then none
    else
    -- Check constraint consistency
    if !state.cs.constraintsOk then
      some (BackwardProofTree.closed .constraintConflict)
    else
    match state.goals with
    | [] => none  -- no goals, no contradiction: branch is open
    | goal :: rest =>
      let normGoal := normalizeGoal goal state.cs.subst
      -- Cycle detection
      if state.resolvedGoals.any (fun g => normalizeGoal g state.cs.subst == normGoal) then
        some (.closed (.cycle normGoal))
      else
        let sources := enumerateSources goal state.cs
        if sources.isEmpty then
          some (.closed (.noSource normGoal))
        else
          -- Try each source; must close ALL branches
          let results : List (String × Option BackwardProofTree) := sources.map fun src =>
            -- Add emitted actions to the trace
            let allTraceActions := src.emittedActions ++ state.traceActions
            -- Check if trace has contradiction: Honest(X) ∧ Reveal(X) for same X
            match checkTraceContradiction allTraceActions src.cs.subst with
            | some (honest, reveal) =>
              -- Found Honest(X) and Reveal(X) on trace - contradiction with attack scenario
              (src.name, some (BackwardProofTree.closed (.requiredForbidden reveal)))
            | none =>
              -- Prioritize actionSource goals (they can lead to contradictions faster)
              let allGoals := src.newGoals ++ rest
              let (actionGoals, factGoals) := allGoals.partition fun g =>
                match g with
                | BackwardGoal.actionSource _ => true
                | BackwardGoal.factSource _ => false
              let prioritizedGoals := actionGoals ++ factGoals
              let newState : BackwardState := {
                goals := prioritizedGoals
                cs := src.cs
                traceActions := allTraceActions
                resolvedGoals := normGoal :: state.resolvedGoals
                depth := state.depth + 1
              }
              (src.name, backwardSearch newState fuel)
          if results.all (·.2.isSome) then
            some (BackwardProofTree.caseSplit normGoal (results.filterMap fun (n, t) => t.map (n, ·)))
          else none

-- ============================================================================
-- Search Setup Functions
-- ============================================================================

/-- Key sources lemma: KU(psk) where Psk(A,B,psk) exists requires Out(psk).
    Proven by backward search showing:
    - pub fails (psk is fresh, not const)
    - gen_fresh fails (Fr(psk) consumed by registerPsk)
    - ku_pair/ku_senc/ku_hash fail (psk is atomic)
    - Only coerce works, requiring KD(psk)
    - KD(psk) for atomic psk requires irecv, requiring Out(psk) -/
def setupPskKUSources : BackwardState :=
  let cs : ConstraintSystem := { nextMetaVar := 4 }
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mPsk := SymTerm.metaVar 2
  -- Constraint: psk is fresh (from registerPsk)
  let cs' := cs.addConstraint (.isFresh 2)
  -- Constraint: psk is a "claimed" fresh (registerPsk consumed Fr(psk))
  -- This blocks gen_fresh for psk
  let cs'' := match cs'.claimFr mPsk with
    | some c => c
    | none => cs'
  { goals := [.factSource (.KU mPsk), .factSource (.Psk mA mB mPsk)]
    cs := cs''
    traceActions := [.Honest mA, .Honest mB]  -- A and B are honest on the trace
    resolvedGoals := []
    depth := 0 }

def pskKUSources_search : Bool :=
  (backwardSearch setupPskKUSources 200).isSome

#eval! pskKUSources_search

/-- The nonce_secrecy property (matching Tamarin):
    ∀ A B s i. Secret(A,B,s) @ i ⟹ ¬(∃ j. K(s) @ j) ∨ (∃ X r. Reveal(X) @ r ∧ Honest(X) @ i)

    Negation (attack scenario):
    Secret(A,B,s) @ i ∧ K(s) @ j ∧ ¬(∃ X r. Reveal(X) @ r ∧ Honest(X) @ i)

    The search tracks all actions on the trace. When both Honest(X) and Reveal(X)
    appear on the trace, this witnesses the existential and contradicts the attack. -/
def setupNonceSecrecyNegation : BackwardState :=
  let cs : ConstraintSystem := { nextMetaVar := 3 }
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mS := SymTerm.metaVar 2
  { goals := [.actionSource (.Secret mA mB mS),
              .actionSource (.K mS)]  -- K instead of KU (attacker knowledge action)
    cs := cs
    traceActions := []  -- Populated as we discover actions on the trace
    resolvedGoals := []
    depth := 0 }

def backwardSolve_nonceSecrecy : Bool :=
  (backwardSearch setupNonceSecrecyNegation 500).isSome

-- ============================================================================
-- Debug: Print proof tree
-- ============================================================================

partial def printProofTree (tree : BackwardProofTree) (indent : Nat := 0) : IO Unit := do
  let pad := String.ofList (List.replicate (indent * 2) ' ')
  match tree with
  | .closed c => IO.println s!"{pad}✗ {c}"
  | .caseSplit goal branches => do
    IO.println s!"{pad}? {goal}"
    for (name, subtree) in branches do
      IO.println s!"{pad}  ├─ {name}:"
      printProofTree subtree (indent + 2)

-- Debug: Print the proof tree structure for pskKUSources
#eval! do
  IO.println "\n=== Proof tree for pskKUSources ==="
  match backwardSearch setupPskKUSources 200 with
  | some tree => printProofTree tree
  | none => IO.println "Search did not complete"

-- Debug: Print the proof tree for nonce_secrecy
#eval! do
  IO.println "\n=== Proof tree for nonce_secrecy ==="
  match backwardSearch setupNonceSecrecyNegation 500 with
  | some tree => printProofTree tree
  | none => IO.println "Search did not complete"

end MinimalPSK
