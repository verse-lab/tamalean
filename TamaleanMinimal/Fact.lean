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
  deriving DecidableEq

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
  deriving DecidableEq
