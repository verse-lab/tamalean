import TamaleanMinimal.Term
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Finset.Basic

/-!
# Fact

Defines `TamarinFact` (protocol state facts: In, Out, Fr, KD, KU, and MinimalPSK-specific state
facts) and `ActionFact` (trace labels: Fresh, KU, K, Secret, Honest, Reveal, etc.). Includes
persistence classification, multiset filter helpers (`filterLinear`, `filterPersistent`), and
`ToString` / `Repr` instances.
-/

inductive TamarinFact
  | In : Term → TamarinFact
  | Out : Term → TamarinFact
  | Fr : Term → TamarinFact
  | Psk : Term → Term → Term → TamarinFact
  | KD : Term → TamarinFact
  | KU : Term → TamarinFact
  -- Protocol state facts
  | Setup_I : Term → Term → Term → Term → TamarinFact   -- (I, id, R, psk)
  | Setup_R : Term → Term → Term → Term → TamarinFact   -- (R, id, I, psk)
  | St_I_1 : Term → Term → Term → Term → Term → TamarinFact  -- (I, id, R, psk, n)
  | St_R_1 : Term → Term → Term → Term → Term → TamarinFact  -- (R, id, I, psk, n)
  | St_I_2 : Term → Term → Term → Term → Term → TamarinFact  -- (I, id, R, psk, n)
  | St_R_2 : Term → Term → Term → Term → Term → TamarinFact  -- (R, id, I, psk, n)
  deriving DecidableEq, Repr, Ord, Hashable

/-- Predicate for persistent facts (Tamarin's ! prefix).
    Persistent facts are only checked (not consumed) in premises,
    and have multiplicity at most 1 in the state. -/
def TamarinFact.isPersistent : TamarinFact → Bool
  | .Psk _ _ _ => true  -- Pre-shared keys persist
  | .KD _ => true       -- Attacker knowledge (down) persists
  | .KU _ => true       -- Attacker knowledge (up) persists
  | _ => false          -- All other facts are linear

/-- Filter persistent facts from a multiset, returning a Finset.
    Since persistent facts have multiplicity at most 1, a Finset is the natural type. -/
def Multiset.filterPersistent (s : Multiset TamarinFact) : Finset TamarinFact :=
  (Multiset.filter (fun f => f.isPersistent = true) s).toFinset

/-- Filter linear (non-persistent) facts from a multiset -/
def Multiset.filterLinear (s : Multiset TamarinFact) : Multiset TamarinFact :=
  Multiset.filter (fun f => f.isPersistent = false) s

-- Helper lemmas for filtering singletons
@[simp] lemma filterLinear_singleton_linear {f : TamarinFact} (h : f.isPersistent = false) :
    ({f} : Multiset TamarinFact).filterLinear = {f} := by
  simp [Multiset.filterLinear, h]

@[simp] lemma filterLinear_singleton_persistent {f : TamarinFact} (h : f.isPersistent = true) :
    ({f} : Multiset TamarinFact).filterLinear = 0 := by
  simp [Multiset.filterLinear, h]

@[simp] lemma filterPersistent_singleton_linear {f : TamarinFact} (h : f.isPersistent = false) :
    ({f} : Multiset TamarinFact).filterPersistent = ∅ := by
  simp [Multiset.filterPersistent, h]

@[simp] lemma filterPersistent_singleton_persistent {f : TamarinFact} (h : f.isPersistent = true) :
    ({f} : Multiset TamarinFact).filterPersistent = {f} := by
  simp [Multiset.filterPersistent, h]

-- Specific facts
@[simp] lemma KD_isPersistent (x : Term) : (TamarinFact.KD x).isPersistent = true := rfl
@[simp] lemma KU_isPersistent (x : Term) : (TamarinFact.KU x).isPersistent = true := rfl
@[simp] lemma Psk_isPersistent (a b c : Term) : (TamarinFact.Psk a b c).isPersistent = true := rfl
@[simp] lemma Fr_isPersistent (x : Term) : (TamarinFact.Fr x).isPersistent = false := rfl
@[simp] lemma Out_isPersistent (x : Term) : (TamarinFact.Out x).isPersistent = false := rfl
@[simp] lemma In_isPersistent (x : Term) : (TamarinFact.In x).isPersistent = false := rfl

inductive ActionFact
  | Fresh : Term → ActionFact
  | Register : Term → Term → Term → ActionFact
  | Reveal : Term → ActionFact
  | K : Term → ActionFact
  | KU : Term → ActionFact
  -- Protocol action facts
  | Running : Term → Term → Term → ActionFact   -- (role, role', <A,B,data>)
  | Commit : Term → Term → Term → ActionFact    -- (role, role', <A,B,data>)
  | Secret : Term → Term → Term → ActionFact    -- (A, B, s)
  | Honest : Term → ActionFact                  -- (X)
  | Finish : ActionFact                         -- ()
  deriving DecidableEq, Repr, Ord, Hashable

instance : ToString ActionFact where
  toString
    | .Fresh t => s!"Fresh({t})"
    | .Register a b psk => s!"Register({a}, {b}, {psk})"
    | .Reveal t => s!"Reveal({t})"
    | .K t => s!"K({t})"
    | .KU t => s!"KU({t})"
    | .Running r1 r2 d => s!"Running({r1}, {r2}, {d})"
    | .Commit r1 r2 d => s!"Commit({r1}, {r2}, {d})"
    | .Secret a b s => s!"Secret({a}, {b}, {s})"
    | .Honest x => s!"Honest({x})"
    | .Finish => "Finish"

-- ============================================================================
-- Fact extraction helpers
-- ============================================================================

def extractFr (stateList : List TamarinFact) : List Term :=
  stateList.filterMap fun
    | TamarinFact.Fr t => some t
    | _ => none

def extractKD (stateList : List TamarinFact) : List Term :=
  stateList.filterMap fun
    | TamarinFact.KD t => some t
    | _ => none

def extractKU (stateList : List TamarinFact) : List Term :=
  stateList.filterMap fun
    | TamarinFact.KU t => some t
    | _ => none

def extractOut (stateList : List TamarinFact) : List Term :=
  stateList.filterMap fun
    | TamarinFact.Out t => some t
    | _ => none

structure PskTriple where
  A : Term
  B : Term
  psk : Term

def extractPsk (stateList : List TamarinFact) : List PskTriple :=
  stateList.filterMap fun
    | TamarinFact.Psk A B psk => some ⟨A, B, psk⟩
    | _ => none

structure SetupIQuad where
  I : Term
  sid : Term
  R : Term
  psk : Term

def extractSetupI (stateList : List TamarinFact) : List SetupIQuad :=
  stateList.filterMap fun
    | TamarinFact.Setup_I I sid R psk => some ⟨I, sid, R, psk⟩
    | _ => none

structure SetupRQuad where
  R : Term
  sid : Term
  I : Term
  psk : Term

def extractSetupR (stateList : List TamarinFact) : List SetupRQuad :=
  stateList.filterMap fun
    | TamarinFact.Setup_R R sid I psk => some ⟨R, sid, I, psk⟩
    | _ => none

structure StI1Quint where
  I : Term
  sid : Term
  R : Term
  psk : Term
  n : Term

def extractStI1 (stateList : List TamarinFact) : List StI1Quint :=
  stateList.filterMap fun
    | TamarinFact.St_I_1 I sid R psk n => some ⟨I, sid, R, psk, n⟩
    | _ => none

structure StR1Quint where
  R : Term
  sid : Term
  I : Term
  psk : Term
  n : Term

def extractStR1 (stateList : List TamarinFact) : List StR1Quint :=
  stateList.filterMap fun
    | TamarinFact.St_R_1 R sid I psk n => some ⟨R, sid, I, psk, n⟩
    | _ => none
