import TamaleanMinimal.Term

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
