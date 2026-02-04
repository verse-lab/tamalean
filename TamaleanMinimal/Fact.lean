import TamaleanMinimal.Term

inductive TamarinFact
  | In : Term → TamarinFact
  | Out : Term → TamarinFact
  | Fr : Term → TamarinFact
  | Psk : Term → Term → Term → TamarinFact
  | KD : Term → TamarinFact
  | KU : Term → TamarinFact
  deriving DecidableEq, Repr, Ord, Hashable

inductive ActionFact
  | Fresh : Term → ActionFact
  | Register : Term → Term → Term → ActionFact
  | Reveal : Term → ActionFact
  | K : Term → ActionFact
  | KU : Term → ActionFact
  deriving DecidableEq, Repr, Ord, Hashable
